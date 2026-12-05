module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Wang, Shi-Hao Li, Kang-Ya Lu,
   Jian-Qing Sun, "Discrete non-commutative hungry Toda lattice and its application in matrix
   computation", arXiv:2404.13492, https://arxiv.org/abs/2404.13492. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2404.13492/README.md.
-/

public import Papers.arxiv_2404_13492.AdjacentToda

/-!
# Discrete Non-Commutative Hungry Toda Lattices and Spectral Transformations

This module formalizes Sections 3.2, 3.3, and Remarks 3.4 & 3.7 of `arXiv:2404.13492v1`:
- Christoffel and Geronimus spectral transformations for adjacent families of matrix-valued
  `θ`-deformed biorthogonal polynomials `{P_n^(α)}` and `{Q_n^(α)}`, together with a direct
  quasi-determinant Jacobi and homological proof for `{P_n^(α)}`.
- Semi-infinite `RcfMatrix ℕ R` Lax operators `𝒜^(α)`, `ℬ^(α)`, `ℛ^(α)`, `ℒ^(α)`, the
  discrete non-commutative hungry Toda-I and Toda-II systems, their exact Lax compatibility
  equivalences, and realization from Hankel quasi-determinants `{H_n^(α)}`.
- The repaired non-commutative bilinear `τ`-equation shared by both Toda-I and Toda-II.

## Main declarations

- `christoffelOmega`, `geronimusEps`, `christoffelQ`, `geronimusE`,
  `christoffel_P`, `quasiDet_christoffel_P`, `geronimus_P_zero`, `geronimus_P_succ`,
  `christoffel_Q`, `geronimus_Q_zero`, `geronimus_Q_succ`: adjacent spectral transformations.
- `RcfMatrix`, `todaIA`, `todaIB`, `todaIIR`, `todaIIL`, `rcfMulPoly`, `IsHungryTodaI`,
  `IsHungryTodaII`,
  `todaIA_mul_todaIB_iff`, `todaIIR_mul_todaIIL_iff`, `isHungryToda_of_isThetaBiorthogonal`:
  semi-infinite `RcfMatrix` Lax operators, equivalences, and biorthogonal realization.
- `IsNoncommTauFunction`, `isHungryTodaI_iff_isNoncommTauFunction`,
  `isHungryTodaII_iff_isNoncommTauFunction`, `tau_bilinear_of_unit_H`: repaired non-commutative
  bilinear `τ`-equation.

## Source correspondence

- Section 3.2 (`\label{3}`, `\eqref{1p}`, `\eqref{2p}`, `\eqref{i}`–`\eqref{3q}`, `\eqref{be}`):
  `christoffelOmega`, `geronimusEps`, `christoffel_P`, `quasiDet_christoffel_P`,
  `geronimus_P_zero`, `geronimus_P_succ`, `todaIA`, `todaIB`, `IsHungryTodaI`,
  `todaIA_mul_todaIB_iff`, `tau_bilinear_of_unit_H`.
- Section 3.3 (`\label{h}`, `\label{2q}`, `\eqref{k}`–`\eqref{3p}`): `christoffelQ`,
  `geronimusE`, `christoffel_Q`, `geronimus_Q_zero`, `geronimus_Q_succ`, `todaIIR`, `todaIIL`,
  `IsHungryTodaII`, `todaIIR_mul_todaIIL_iff`, `isHungryTodaII_iff_isNoncommTauFunction`,
  `isHungryToda_of_isThetaBiorthogonal`.

## Formalization notes

- In Remark 3.4, eq. (3.17) of `arXiv:2404.13492v1`, the outer factors `H_n^(α+θ)` and
  `H_n^(α+1)` are transposed relative to non-commutative matrix multiplication; the exact identity
  shared by both Toda-I and Toda-II is formalized in `IsNoncommTauFunction`,
  `isHungryTodaI_iff_isNoncommTauFunction`, `isHungryTodaII_iff_isNoncommTauFunction`, and
  `tau_bilinear_of_unit_H`.
-/

public section

namespace Papers.arxiv_2404_13492

open Matrix Polynomial MeasureTheory

/-! ### Spectral transformations for `{P_n^(α)}` and `{Q_n^(α)}` -/

section SpectralTransformations

/-- Christoffel coefficient `ω_{n+1}^(α) = H_n^(α+1) (H_n^(α))⁻¹`. -/
noncomputable def christoffelOmega {R : Type*} [Ring R] (H : ℤ → ℕ → R) (α : ℤ) (n : ℕ) : R :=
  H (α + 1) n * Ring.inverse (H α n)

/-- Definitional expansion of `christoffelOmega`. -/
theorem christoffelOmega_def {R : Type*} [Ring R] (H : ℤ → ℕ → R) (α : ℤ) (n : ℕ) :
    christoffelOmega H α n = H (α + 1) n * Ring.inverse (H α n) := by rfl

/-- Geronimus coefficient `ε_{n+1}^(α) = H_{n+1}^(α) (H_n^(α+θ))⁻¹`. -/
noncomputable def geronimusEps {R : Type*} [Ring R] (θ : ℤ) (H : ℤ → ℕ → R) (α : ℤ) (n : ℕ) : R :=
  H α (n + 1) * Ring.inverse (H (α + θ) n)

/-- Definitional expansion of `geronimusEps`. -/
theorem geronimusEps_def {R : Type*} [Ring R] (θ : ℤ) (H : ℤ → ℕ → R) (α : ℤ) (n : ℕ) :
    geronimusEps θ H α n = H α (n + 1) * Ring.inverse (H (α + θ) n) := by rfl

/-- Christoffel coefficient `q_{n+1}^(α)` for `{Q_n^(α)}`, satisfying
`(q_{n+1}^(α))ᵀ = (H_n^(α))⁻¹ H_n^(α+θ)`. -/
noncomputable def christoffelQ {p : ℕ} {𝕜 : Type*} [CommRing 𝕜] (θ : ℤ)
    (H : ℤ → ℕ → Matrix (Fin p) (Fin p) 𝕜) (α : ℤ) (n : ℕ) : Matrix (Fin p) (Fin p) 𝕜 :=
  (Ring.inverse (H α n) * H (α + θ) n)ᵀ

/-- Definitional expansion of `christoffelQ`. -/
theorem christoffelQ_def {p : ℕ} {𝕜 : Type*} [CommRing 𝕜] (θ : ℤ)
    (H : ℤ → ℕ → Matrix (Fin p) (Fin p) 𝕜) (α : ℤ) (n : ℕ) :
    christoffelQ θ H α n = (Ring.inverse (H α n) * H (α + θ) n)ᵀ := by rfl

/-- Transpose identity `(q_{n+1}^(α))ᵀ = (H_n^(α))⁻¹ H_n^(α+θ)`. -/
@[simp, grind =]
theorem transpose_christoffelQ {p : ℕ} {𝕜 : Type*} [CommRing 𝕜] (θ : ℤ)
    (H : ℤ → ℕ → Matrix (Fin p) (Fin p) 𝕜) (α : ℤ) (n : ℕ) :
    (christoffelQ θ H α n)ᵀ = Ring.inverse (H α n) * H (α + θ) n :=
  transpose_transpose _

/-- Geronimus coefficient `e_{n+1}^(α)` for `{Q_n^(α)}`, satisfying
`(e_{n+1}^(α))ᵀ = (H_n^(α+1))⁻¹ H_{n+1}^(α)`. -/
noncomputable def geronimusE {p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H : ℤ → ℕ → Matrix (Fin p) (Fin p) 𝕜) (α : ℤ) (n : ℕ) : Matrix (Fin p) (Fin p) 𝕜 :=
  (Ring.inverse (H (α + 1) n) * H α (n + 1))ᵀ

/-- Definitional expansion of `geronimusE`. -/
theorem geronimusE_def {p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H : ℤ → ℕ → Matrix (Fin p) (Fin p) 𝕜) (α : ℤ) (n : ℕ) :
    geronimusE H α n = (Ring.inverse (H (α + 1) n) * H α (n + 1))ᵀ := by rfl

/-- Transpose identity `(e_{n+1}^(α))ᵀ = (H_n^(α+1))⁻¹ H_{n+1}^(α)`. -/
@[simp, grind =]
theorem transpose_geronimusE {p : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (H : ℤ → ℕ → Matrix (Fin p) (Fin p) 𝕜) (α : ℤ) (n : ℕ) :
    (geronimusE H α n)ᵀ = Ring.inverse (H (α + 1) n) * H α (n + 1) :=
  transpose_transpose _

section BiorthogonalSpectral

variable {p : ℕ}

private lemma adjBilin_sum_left' {ι : Type*} (s : Finset ι) {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableZMoments W) (θ : ℕ) (α : ℤ)
    (f : ι → (Matrix (Fin p) (Fin p) ℝ)[X]) (g : (Matrix (Fin p) (Fin p) ℝ)[X]) :
    adjacentThetaBilinearForm W θ α (∑ i ∈ s, f i) g =
      ∑ i ∈ s, adjacentThetaBilinearForm W θ α (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [adjacentThetaBilinearForm_def, thetaBilinearForm_def]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, adjacentThetaBilinearForm_def,
        thetaBilinearForm_left_add (hW.hasIntegrableMoments_adjacentWeight α)]
      simp only [← adjacentThetaBilinearForm_def, ih, Finset.sum_insert ha]

private lemma adjBilin_sum_right' {ι : Type*} (s : Finset ι) {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableZMoments W) (θ : ℕ) (α : ℤ)
    (f : (Matrix (Fin p) (Fin p) ℝ)[X]) (g : ι → (Matrix (Fin p) (Fin p) ℝ)[X]) :
    adjacentThetaBilinearForm W θ α f (∑ j ∈ s, g j) =
      ∑ j ∈ s, adjacentThetaBilinearForm W θ α f (g j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [adjacentThetaBilinearForm_def, thetaBilinearForm_def]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, adjacentThetaBilinearForm_def,
        thetaBilinearForm_right_add (hW.hasIntegrableMoments_adjacentWeight α)]
      simp only [← adjacentThetaBilinearForm_def, ih, Finset.sum_insert ha]

private lemma adjBilin_sub_left' {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableZMoments W) (θ : ℕ) (α : ℤ)
    (f₁ f₂ g : (Matrix (Fin p) (Fin p) ℝ)[X]) :
    adjacentThetaBilinearForm W θ α (f₁ - f₂) g =
      adjacentThetaBilinearForm W θ α f₁ g - adjacentThetaBilinearForm W θ α f₂ g := by
  apply eq_sub_of_add_eq
  rw [adjacentThetaBilinearForm_def, adjacentThetaBilinearForm_def, ← thetaBilinearForm_left_add
    (hW.hasIntegrableMoments_adjacentWeight α), sub_add_cancel, ← adjacentThetaBilinearForm_def]

private lemma adjBilin_sub_right' {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableZMoments W) (θ : ℕ) (α : ℤ)
    (f g₁ g₂ : (Matrix (Fin p) (Fin p) ℝ)[X]) :
    adjacentThetaBilinearForm W θ α f (g₁ - g₂) =
      adjacentThetaBilinearForm W θ α f g₁ - adjacentThetaBilinearForm W θ α f g₂ := by
  apply eq_sub_of_add_eq
  rw [adjacentThetaBilinearForm_def, adjacentThetaBilinearForm_def, ← thetaBilinearForm_right_add
    (hW.hasIntegrableMoments_adjacentWeight α), sub_add_cancel, ← adjacentThetaBilinearForm_def]

private lemma deg_X_mul_sub_succ_le {R : Type*} [Ring R]
    (f g : R[X]) (n : ℕ) (hf : f.Monic) (hfd : f.natDegree = n)
    (hg : g.Monic) (hgd : g.natDegree = n + 1) :
    (X * f - g).natDegree ≤ n := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  by_cases hkn : k = n + 1
  · subst hkn
    have h1 : (X * f).coeff (n + 1) = 1 := by
      rw [Polynomial.coeff_X_mul]
      have := hf.leadingCoeff; rwa [Polynomial.leadingCoeff, hfd] at this
    have h2 : g.coeff (n + 1) = 1 := by
      have := hg.leadingCoeff; rwa [Polynomial.leadingCoeff, hgd] at this
    simp [h1, h2]
  · have h1 : (X * f).coeff k = 0 := by
      cases k with
      | zero => omega
      | succ k' =>
          rw [Polynomial.coeff_X_mul]
          exact Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hfd]; omega)
    have h2 : g.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hgd]; omega)
    simp [h1, h2]

private lemma deg_sub_same_monic_le {R : Type*} [Ring R]
    (f g : R[X]) (n : ℕ) (hf : f.Monic) (hfd : f.natDegree = n + 1)
    (hg : g.Monic) (hgd : g.natDegree = n + 1) :
    (f - g).natDegree ≤ n := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
  by_cases hkn : k = n + 1
  · subst hkn
    have h1 : f.coeff (n + 1) = 1 := by
      have := hf.leadingCoeff; rwa [Polynomial.leadingCoeff, hfd] at this
    have h2 : g.coeff (n + 1) = 1 := by
      have := hg.leadingCoeff; rwa [Polynomial.leadingCoeff, hgd] at this
    simp [h1, h2]
  · have h1 : f.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hfd]; omega)
    have h2 : g.coeff k = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hgd]; omega)
    simp [h1, h2]

private lemma monic_natDegree_zero_eq_one {R : Type*} [Semiring R]
    (f : R[X]) (hf : f.Monic) (hfd : f.natDegree = 0) : f = 1 := by
  have h1 := Polynomial.eq_C_of_natDegree_eq_zero hfd
  have hc : f.coeff 0 = 1 := by
    have := hf.leadingCoeff; rwa [Polynomial.leadingCoeff, hfd] at this
  rw [h1, hc, map_one]

private lemma biorthogonal_deg_and_monomial [NeZero p] {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableZMoments W) (θ : ℕ)
    {P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]} {H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hPQ : ∀ α, IsThetaBiorthogonal (adjacentWeight W α) θ (P α) (Q α) (H α))
    (hPmon : ∀ α n, (P α n).Monic) (hQmon : ∀ α n, (Q α n).Monic) :
    (∀ β k, (P β k).natDegree = k) ∧
      (∀ β k, (Q β k).natDegree = k) ∧
      (∀ β, (∀ n, IsUnit (H β n)) ∧
        (∀ n i, i < n → thetaBilinearForm (adjacentWeight W β) θ (P β n) (X ^ i) = 0) ∧
        (∀ n, thetaBilinearForm (adjacentWeight W β) θ (P β n) (X ^ n) = H β n) ∧
        (∀ n i, i < n → thetaBilinearForm (adjacentWeight W β) θ (X ^ i) (Q β n) = 0)) := by
  have hPdeg : ∀ β k, (P β k).natDegree = k := fun β k ↦
    Polynomial.natDegree_eq_of_degree_eq_some ((hPQ β).1 k).1
  have hQdeg : ∀ β k, (Q β k).natDegree = k := fun β k ↦
    Polynomial.natDegree_eq_of_degree_eq_some ((hPQ β).1 k).2
  exact ⟨hPdeg, hQdeg, fun β ↦ (isThetaBiorthogonal_iff_monomial
    (hW.hasIntegrableMoments_adjacentWeight β) θ
    (hPmon β) (hPdeg β) (hQmon β) (hQdeg β) (H β)).mp (hPQ β)⟩

/-- Christoffel transformation for `{P_n^(α)}`:
`x P_n^(α+1)(x) = P_{n+1}^(α)(x) + ω_{n+1}^(α) P_n^(α)(x)` where
`ω_{n+1}^(α) = H_n^(α+1) (H_n^(α))⁻¹`. -/
theorem christoffel_P [NeZero p] {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableZMoments W) (θ : ℕ)
    {P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]} {H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hPQ : ∀ α, IsThetaBiorthogonal (adjacentWeight W α) θ (P α) (Q α) (H α))
    (hPmon : ∀ α n, (P α n).Monic) (hQmon : ∀ α n, (Q α n).Monic) (α : ℤ) (n : ℕ) :
    X * P (α + 1) n = P α (n + 1) + C (christoffelOmega H α n) * P α n := by
  obtain ⟨hPdeg, hQdeg, hMono⟩ := biorthogonal_deg_and_monomial hW θ hPQ hPmon hQmon
  let D := X * P (α + 1) n - P α (n + 1)
  have hDdeg : D.natDegree ≤ n :=
    deg_X_mul_sub_succ_le _ _ n (hPmon (α + 1) n) (hPdeg (α + 1) n)
      (hPmon α (n + 1)) (hPdeg α (n + 1))
  obtain ⟨c, hc⟩ := exists_monic_seq_coeff (hPmon α) (hPdeg α) n D hDdeg
  have hc_eval : ∀ k ≤ n,
      c k * H α k = adjacentThetaBilinearForm W θ (α + 1) (P (α + 1) n) (Q α k) := by
    intro k hk
    have hpair := congrArg (fun f ↦ adjacentThetaBilinearForm W θ α f (Q α k)) hc
    rw [adjBilin_sub_left' hW, adjacentThetaBilinearForm_X_mul,
      adjacentThetaBilinearForm_def W θ α (P α (n + 1)),
      (hPQ α).2.2 (n + 1) k, ite_eq_right (by omega), sub_zero,
      adjBilin_sum_left' _ hW] at hpair
    have hsum : ∑ j ∈ Finset.range (n + 1),
        adjacentThetaBilinearForm W θ α (C (c j) * P α j) (Q α k) = c k * H α k := by
      rw [Finset.sum_eq_single k]
      · rw [adjacentThetaBilinearForm_def,
          thetaBilinearForm_C_mul_left (hW.hasIntegrableMoments_adjacentWeight α),
          (hPQ α).2.2 k k, ite_eq_left rfl]
      · intro j _ hjk
        rw [adjacentThetaBilinearForm_def,
          thetaBilinearForm_C_mul_left (hW.hasIntegrableMoments_adjacentWeight α),
          (hPQ α).2.2 j k, ite_eq_right hjk, mul_zero]
      · intro hk'; exact (hk' (Finset.mem_range.mpr (by omega))).elim
    rw [hsum] at hpair
    exact hpair.symm
  have hc_zero : ∀ k < n, c k = 0 := by
    intro k hk
    have h1 := hc_eval k (by omega)
    rw [Polynomial.as_sum_range' (Q α k) (n := k + 1) (by rw [hQdeg α k]; omega),
      adjBilin_sum_right' _ hW] at h1
    have h0 : ∑ i ∈ Finset.range (k + 1),
        adjacentThetaBilinearForm W θ (α + 1) (P (α + 1) n) (monomial i ((Q α k).coeff i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [← C_mul_X_pow_eq_monomial, adjacentThetaBilinearForm_def,
        thetaBilinearForm_C_mul_right (hW.hasIntegrableMoments_adjacentWeight (α + 1)),
        (hMono (α + 1)).2.1 n i (by omega), zero_mul]
    rw [h0] at h1
    exact ((hPQ α).2.1 k).mul_left_eq_zero.mp h1
  have hcn : c n = christoffelOmega H α n := by
    have h1 := hc_eval n (le_refl n)
    have hQeq : adjacentThetaBilinearForm W θ (α + 1) (P (α + 1) n) (Q α n) = H (α + 1) n := by
      have hsub : Q α n = Q (α + 1) n + (Q α n - Q (α + 1) n) := (add_sub_cancel _ _).symm
      rw [hsub, adjacentThetaBilinearForm_def,
        thetaBilinearForm_right_add (hW.hasIntegrableMoments_adjacentWeight (α + 1)),
        (hPQ (α + 1)).2.2 n n, ite_eq_left rfl, ← adjacentThetaBilinearForm_def]
      suffices hz : adjacentThetaBilinearForm W θ (α + 1) (P (α + 1) n) (Q α n - Q (α + 1) n) = 0 by
        rw [hz, add_zero]
      cases n with
      | zero =>
          rw [monic_natDegree_zero_eq_one _ (hQmon α 0) (hQdeg α 0),
            monic_natDegree_zero_eq_one _ (hQmon (α + 1) 0) (hQdeg (α + 1) 0), sub_self]
          simp [adjacentThetaBilinearForm_def, thetaBilinearForm_def]
      | succ m =>
          have hdiffDeg : (Q α (m + 1) - Q (α + 1) (m + 1)).natDegree ≤ m :=
            deg_sub_same_monic_le _ _ m (hQmon α (m + 1)) (hQdeg α (m + 1))
              (hQmon (α + 1) (m + 1)) (hQdeg (α + 1) (m + 1))
          rw [Polynomial.as_sum_range' (Q α (m + 1) - Q (α + 1) (m + 1)) (n := m + 1) (by omega),
            adjBilin_sum_right' _ hW]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          rw [← C_mul_X_pow_eq_monomial, adjacentThetaBilinearForm_def,
            thetaBilinearForm_C_mul_right (hW.hasIntegrableMoments_adjacentWeight (α + 1)),
            (hMono (α + 1)).2.1 (m + 1) i (by omega), zero_mul]
    rw [hQeq] at h1
    calc
      c n = (c n * H α n) * Ring.inverse (H α n) := by
            rw [Matrix.mul_assoc, Ring.mul_inverse_cancel _ ((hPQ α).2.1 n), mul_one]
      _ = christoffelOmega H α n := by rw [h1, christoffelOmega_def]
  have hD_eq : D = C (christoffelOmega H α n) * P α n := by
    rw [hc, Finset.sum_eq_single n]
    · rw [hcn]
    · intro j hj hjn
      rw [Finset.mem_range] at hj
      rw [hc_zero j (by omega), map_zero, zero_mul]
    · intro hn; exact (hn (Finset.mem_range.mpr (by omega))).elim
  exact (eq_add_of_sub_eq hD_eq).trans (add_comm _ _)

/-- Direct quasi-determinant proof of the Christoffel transformation for `quasiDetPolyP` via the
non-commutative Jacobi identity (`quasiDet_jacobi_fin_zero_last`) and last-column pivot shift
(`ringInverse_quasiDet_mul_quasiDet_col_shift`). -/
theorem quasiDet_christoffel_P {𝕜 : Type*} [CommRing 𝕜]
    (m : ℤ → Matrix (Fin p) (Fin p) 𝕜) (θ : ℕ) (α : ℤ) (n : ℕ)
    (hMn : IsUnit (deformedMomentMatrix m θ α n))
    (hM1n : IsUnit (deformedMomentMatrix m θ (α + 1) n))
    (hH0 : IsUnit (quasiDetNormH m θ α n))
    (hPiv : IsUnit (quasiDet (deformedMomentMatrix m θ α (n + 1)) 0 (Fin.last n))) :
    X * quasiDetPolyP m θ (α + 1) n =
      quasiDetPolyP m θ α (n + 1) +
        C (christoffelOmega (quasiDetNormH m θ) α n) * quasiDetPolyP m θ α n := by
  let K (β : ℤ) (k : ℕ) : Matrix (Fin (k + 1)) (Fin k) (Matrix (Fin p) (Fin p) 𝕜) :=
    Matrix.of fun i j ↦ m (β + (i.val : ℤ) + (j.val : ℤ) * (θ : ℤ))
  let v (k : ℕ) : Fin (k + 1) → (Matrix (Fin p) (Fin p) 𝕜)[X] := fun i ↦ monomial i.val 1
  let colMat (β : ℤ) (k : ℕ) :
      Matrix (Fin (k + 1)) (Fin (k + 1)) (Matrix (Fin p) (Fin p) 𝕜)[X] :=
    borderLastCol ((K β k).map C) (v k)
  have hColEq : ∀ β k, colMat β k = borderedPolyMatrixP m θ β k := by
    intro β k
    ext i j : 2
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [colMat, v]
    · simp [colMat, K]
  let u : Fin (n + 1) → Matrix (Fin p) (Fin p) 𝕜 :=
    fun i ↦ m (α + (i.val : ℤ) + (n : ℤ) * (θ : ℤ))
  have hBorderU : borderLastCol (K α n) u = deformedMomentMatrix m θ α (n + 1) := by
    ext i j : 2
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [u]
    · simp [K]
  have hSub0 : IsUnit (deletedSubmatrix (borderLastCol (K α n) u) 0 (Fin.last n)) := by
    rw [isUnit_deletedSubmatrix_borderLastCol_iff]
    have hEq : (K α n).submatrix (0 : Fin (n + 1)).succAbove id =
        deformedMomentMatrix m θ (α + 1) n := by
      ext i j a b; simp [K]; ring_nf
    rwa [hEq]
  have hSubL : IsUnit (deletedSubmatrix (borderLastCol (K α n) u) (Fin.last n) (Fin.last n)) := by
    rw [isUnit_deletedSubmatrix_borderLastCol_iff]
    have hEq : (K α n).submatrix (Fin.last n).succAbove id = deformedMomentMatrix m θ α n := by
      ext i j a b; simp [K]
    rwa [hEq]
  have hDel0 : IsUnit (deletedSubmatrix (deformedMomentMatrix m θ α (n + 1)) 0 (Fin.last n)) := by
    rwa [← hBorderU]
  let u1 : Fin (n + 1) → Matrix (Fin p) (Fin p) 𝕜 :=
    fun i ↦ m (α + 1 + (i.val : ℤ) + (n : ℤ) * (θ : ℤ))
  have hBorderU1 : borderLastCol (K (α + 1) n) u1 = deformedMomentMatrix m θ (α + 1) (n + 1) := by
    ext i j : 2
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp [u1]
    · simp [K]
  have hDel1 : IsUnit (deletedSubmatrix (deformedMomentMatrix m θ (α + 1) (n + 1))
      (Fin.last n) (Fin.last n)) := by
    rw [← hBorderU1, isUnit_deletedSubmatrix_borderLastCol_iff]
    have hEq : (K (α + 1) n).submatrix (Fin.last n).succAbove id =
        deformedMomentMatrix m θ (α + 1) n := by
      ext i j a b; simp [K]
    rwa [hEq]
  have hCore : IsUnit ((colMat α (n + 1)).submatrix (Fin.succ ∘ Fin.castSucc)
      (Fin.castSucc ∘ Fin.castSucc)) := by
    obtain ⟨U, hU⟩ := hM1n
    have hEq : (colMat α (n + 1)).submatrix (Fin.succ ∘ Fin.castSucc)
        (Fin.castSucc ∘ Fin.castSucc) = (deformedMomentMatrix m θ (α + 1) n).map C := by
      ext i j : 2
      simp [colMat, K]
      ring_nf
    rw [hEq, ← hU]
    refine ⟨⟨U.val.map C, U.inv.map C, ?_, ?_⟩, rfl⟩
    · rw [← Matrix.map_mul, U.val_inv, Matrix.map_one C (map_zero C) (map_one C)]
    · rw [← Matrix.map_mul, U.inv_val, Matrix.map_one C (map_zero C) (map_one C)]
  have hSubCast : (colMat α (n + 1)).submatrix Fin.castSucc Fin.castSucc =
      (deformedMomentMatrix m θ α (n + 1)).map C := by
    ext i j : 2; simp [colMat, K]
  have hPivotPoly : IsUnit (quasiDet ((colMat α (n + 1)).submatrix Fin.castSucc Fin.castSucc)
      0 (Fin.last n)) := by
    rw [hSubCast, quasiDet_map_ringHom C _ _ _ hDel0]
    exact hPiv.map C
  have hJac := quasiDet_jacobi_fin_zero_last (colMat α (n + 1)) hCore hPivotPoly
  have hT1 : quasiDet ((colMat α (n + 1)).submatrix Fin.succ ((Fin.last n).castSucc).succAbove)
      (Fin.last n) (Fin.last n) = X * quasiDetPolyP m θ (α + 1) n := by
    rw [quasiDetPolyP_def, ← hColEq (α + 1) n, quasiDet_fin_last, quasiDet_fin_last]
    have hjSucc : ∀ j : Fin n,
        ((Fin.last n).castSucc).succAbove j.castSucc = j.castSucc.castSucc := fun _ ↦
      Fin.ext (by simp [Fin.succAbove])
    have hSub : ((colMat α (n + 1)).submatrix Fin.succ ((Fin.last n).castSucc).succAbove).submatrix
        Fin.castSucc Fin.castSucc = (colMat (α + 1) n).submatrix Fin.castSucc Fin.castSucc := by
      ext i j : 2
      simp [colMat, K, hjSucc j]
      ring_nf
    have hCastLast : ((Fin.last n).castSucc).succAbove (Fin.last n) = Fin.last (n + 1) :=
      Fin.ext (by simp [Fin.succAbove])
    rw [hSub]
    simp only [submatrix_apply, Fin.succ_last, hCastLast]
    simp only [colMat, hjSucc, borderLastCol_apply_last, borderLastCol_apply_castSucc,
      Matrix.mul_apply, of_apply, map_apply]
    have hMonoSucc : ∀ k : ℕ,
        monomial (k + 1) (1 : Matrix (Fin p) (Fin p) 𝕜) = X * monomial k 1 := fun k ↦ by
      rw [← C_mul_X_pow_eq_monomial, ← C_mul_X_pow_eq_monomial, map_one, one_mul, one_mul,
        pow_succ']
    have hLastV : v (n + 1) (Fin.last (n + 1)) = X * v n (Fin.last n) := by
      simp only [v, Fin.val_last, hMonoSucc]
    have hRowV : ∀ i : Fin n, v (n + 1) i.castSucc.succ = X * v n i.castSucc := fun i ↦ by
      simp only [v, Fin.val_succ, Fin.val_castSucc, hMonoSucc]
    have hKlast : ∀ j_1 : Fin n,
        K α (n + 1) (Fin.last (n + 1)) j_1.castSucc = K (α + 1) n (Fin.last n) j_1 := fun j_1 ↦ by
      simp only [K, of_apply, Fin.val_last, Fin.val_castSucc]
      congr 1; push_cast; ring
    have hXcomm : ∀ f : (Matrix (Fin p) (Fin p) 𝕜)[X], f * X = X * f := fun f ↦ by
      rw [Polynomial.as_sum_range f, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← C_mul_X_pow_eq_monomial, mul_assoc, ← pow_succ, pow_succ', ← mul_assoc, ← X_mul_C,
        mul_assoc]
    rw [hLastV, mul_sub]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j_1 _ ↦ ?_
    rw [hRowV j, hKlast j_1]
    simp only [← mul_assoc]
    congr 1
    rw [hXcomm, ← mul_assoc]
  have hT2 : quasiDet ((colMat α (n + 1)).submatrix Fin.succ Fin.castSucc)
      (Fin.last n) (Fin.last n) = C (quasiDetNormH m θ (α + 1) n) := by
    have hEq : (colMat α (n + 1)).submatrix Fin.succ Fin.castSucc =
        (deformedMomentMatrix m θ (α + 1) (n + 1)).map C := by
      ext i j : 2
      simp [colMat, K]
      ring_nf
    rw [hEq, quasiDet_map_ringHom C _ _ _ hDel1, quasiDetNormH_def]
  have hT4 : (colMat α (n + 1)).submatrix Fin.castSucc ((Fin.last n).castSucc).succAbove =
      colMat α n := by
    ext i j : 2
    refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · have hCastLast : ((Fin.last n).castSucc).succAbove (Fin.last n) = Fin.last (n + 1) :=
        Fin.ext (by simp [Fin.succAbove])
      simp [colMat, v, hCastLast]
    · have hj : ((Fin.last n).castSucc).succAbove j'.castSucc = j'.castSucc.castSucc :=
        Fin.ext (by simp [Fin.succAbove])
      simp [colMat, K, hj]
  have hShift := ringInverse_quasiDet_mul_quasiDet_col_shift (K α n) u C (v n) 0 (Fin.last n)
    hSub0 hSubL (by rwa [hBorderU]) (by rwa [hBorderU, ← quasiDetNormH_def])
  change C (Ring.inverse (quasiDet (borderLastCol (K α n) u) 0 (Fin.last n))) *
      quasiDet (colMat α n) 0 (Fin.last n) =
      C (Ring.inverse (quasiDet (borderLastCol (K α n) u) (Fin.last n) (Fin.last n))) *
      quasiDet (colMat α n) (Fin.last n) (Fin.last n) at hShift
  rw [hBorderU, ← quasiDetNormH_def, hColEq α n, ← quasiDetPolyP_def] at hShift
  have hCinv : Ring.inverse (C (quasiDet (deformedMomentMatrix m θ α (n + 1)) 0 (Fin.last n))) =
      C (Ring.inverse (quasiDet (deformedMomentMatrix m θ α (n + 1)) 0 (Fin.last n))) := by
    apply (hPiv.map C).mul_left_inj.mp
    rw [Ring.inverse_mul_cancel _ (hPiv.map C), ← map_mul, Ring.inverse_mul_cancel _ hPiv, map_one]
  rw [hT1, hT2, hT4, hSubCast, hColEq α (n + 1), hColEq α n, ← quasiDetPolyP_def,
    quasiDet_map_ringHom C _ _ _ hDel0, hCinv] at hJac
  rw [hJac, mul_assoc, hShift, ← mul_assoc, ← map_mul, ← christoffelOmega_def, sub_add_cancel]

/-- Geronimus transformation at `n = 0` for `{P_n^(α)}`: `P_0^(α)(x) = P_0^(α+θ)(x)`. -/
theorem geronimus_P_zero {W : ℝ → Matrix (Fin p) (Fin p) ℝ} (θ : ℕ)
    {P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]} {H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hPQ : ∀ α, IsThetaBiorthogonal (adjacentWeight W α) θ (P α) (Q α) (H α))
    (hPmon : ∀ α n, (P α n).Monic) (α : ℤ) :
    P α 0 = P (α + (θ : ℤ)) 0 := by
  have hPdeg : ∀ β k, (P β k).natDegree = k := fun β k ↦
    Polynomial.natDegree_eq_of_degree_eq_some ((hPQ β).1 k).1
  rw [monic_natDegree_zero_eq_one _ (hPmon α 0) (hPdeg α 0),
    monic_natDegree_zero_eq_one _ (hPmon (α + (θ : ℤ)) 0) (hPdeg (α + (θ : ℤ)) 0)]

/-- Geronimus transformation for `{P_n^(α)}`:
`P_{n+1}^(α)(x) = P_{n+1}^(α+θ)(x) + ε_{n+1}^(α) P_n^(α+θ)(x)` where
`ε_{n+1}^(α) = H_{n+1}^(α) (H_n^(α+θ))⁻¹`. -/
theorem geronimus_P_succ [NeZero p] {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableZMoments W) (θ : ℕ)
    {P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]} {H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hPQ : ∀ α, IsThetaBiorthogonal (adjacentWeight W α) θ (P α) (Q α) (H α))
    (hPmon : ∀ α n, (P α n).Monic) (hQmon : ∀ α n, (Q α n).Monic) (α : ℤ) (n : ℕ) :
    P α (n + 1) = P (α + (θ : ℤ)) (n + 1) +
      C (geronimusEps (θ : ℤ) H α n) * P (α + (θ : ℤ)) n := by
  obtain ⟨hPdeg, hQdeg, hMono⟩ := biorthogonal_deg_and_monomial hW θ hPQ hPmon hQmon
  let β := α + (θ : ℤ)
  let D := P α (n + 1) - P β (n + 1)
  have hDdeg : D.natDegree ≤ n :=
    deg_sub_same_monic_le _ _ n (hPmon α (n + 1)) (hPdeg α (n + 1))
      (hPmon β (n + 1)) (hPdeg β (n + 1))
  obtain ⟨c, hc⟩ := exists_monic_seq_coeff (hPmon β) (hPdeg β) n D hDdeg
  have hc_eval : ∀ k ≤ n,
      c k * H β k = adjacentThetaBilinearForm W θ α (P α (n + 1)) (X * Q β k) := by
    intro k hk
    have hpair := congrArg (fun f ↦ adjacentThetaBilinearForm W θ β f (Q β k)) hc
    rw [adjBilin_sub_left' hW, adjacentThetaBilinearForm_def W θ β (P β (n + 1)),
      (hPQ β).2.2 (n + 1) k, ite_eq_right (by omega), sub_zero,
      ← adjacentThetaBilinearForm_shift_right, adjBilin_sum_left' _ hW] at hpair
    have hsum : ∑ j ∈ Finset.range (n + 1),
        adjacentThetaBilinearForm W θ β (C (c j) * P β j) (Q β k) = c k * H β k := by
      rw [Finset.sum_eq_single k]
      · rw [adjacentThetaBilinearForm_def,
          thetaBilinearForm_C_mul_left (hW.hasIntegrableMoments_adjacentWeight β),
          (hPQ β).2.2 k k, ite_eq_left rfl]
      · intro j _ hjk
        rw [adjacentThetaBilinearForm_def,
          thetaBilinearForm_C_mul_left (hW.hasIntegrableMoments_adjacentWeight β),
          (hPQ β).2.2 j k, ite_eq_right hjk, mul_zero]
      · intro hk'; exact (hk' (Finset.mem_range.mpr (by omega))).elim
    rw [hsum] at hpair
    exact hpair.symm
  have hc_zero : ∀ k < n, c k = 0 := by
    intro k hk
    have h1 := hc_eval k (by omega)
    have hdegXQ : (X * Q β k).natDegree ≤ k + 1 :=
      le_trans Polynomial.natDegree_mul_le (by simp [hQdeg β k]; omega)
    rw [Polynomial.as_sum_range' (X * Q β k) (n := k + 2) (by omega),
      adjBilin_sum_right' _ hW] at h1
    have h0 : ∑ i ∈ Finset.range (k + 2),
        adjacentThetaBilinearForm W θ α (P α (n + 1)) (monomial i ((X * Q β k).coeff i)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [← C_mul_X_pow_eq_monomial, adjacentThetaBilinearForm_def,
        thetaBilinearForm_C_mul_right (hW.hasIntegrableMoments_adjacentWeight α),
        (hMono α).2.1 (n + 1) i (by omega), zero_mul]
    rw [h0] at h1
    exact ((hPQ β).2.1 k).mul_left_eq_zero.mp h1
  have hcn : c n = geronimusEps (θ : ℤ) H α n := by
    have h1 := hc_eval n (le_refl n)
    have hdiffDeg : (X * Q β n - Q α (n + 1)).natDegree ≤ n :=
      deg_X_mul_sub_succ_le _ _ n (hQmon β n) (hQdeg β n) (hQmon α (n + 1)) (hQdeg α (n + 1))
    have hQeq : adjacentThetaBilinearForm W θ α (P α (n + 1)) (X * Q β n) = H α (n + 1) := by
      have hsub : X * Q β n = Q α (n + 1) + (X * Q β n - Q α (n + 1)) := (add_sub_cancel _ _).symm
      rw [hsub, adjacentThetaBilinearForm_def,
        thetaBilinearForm_right_add (hW.hasIntegrableMoments_adjacentWeight α),
        (hPQ α).2.2 (n + 1) (n + 1), ite_eq_left rfl, ← adjacentThetaBilinearForm_def]
      suffices hz : adjacentThetaBilinearForm W θ α (P α (n + 1)) (X * Q β n - Q α (n + 1)) = 0 by
        rw [hz, add_zero]
      rw [Polynomial.as_sum_range' (X * Q β n - Q α (n + 1)) (n := n + 1) (by omega),
        adjBilin_sum_right' _ hW]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [← C_mul_X_pow_eq_monomial, adjacentThetaBilinearForm_def,
        thetaBilinearForm_C_mul_right (hW.hasIntegrableMoments_adjacentWeight α),
        (hMono α).2.1 (n + 1) i (by omega), zero_mul]
    rw [hQeq] at h1
    calc
      c n = (c n * H β n) * Ring.inverse (H β n) := by
            rw [Matrix.mul_assoc, Ring.mul_inverse_cancel _ ((hPQ β).2.1 n), mul_one]
      _ = geronimusEps (θ : ℤ) H α n := by rw [h1, geronimusEps_def]
  have hD_eq : D = C (geronimusEps (θ : ℤ) H α n) * P β n := by
    rw [hc, Finset.sum_eq_single n]
    · rw [hcn]
    · intro j hj hjn
      rw [Finset.mem_range] at hj
      rw [hc_zero j (by omega), map_zero, zero_mul]
    · intro hn; exact (hn (Finset.mem_range.mpr (by omega))).elim
  exact (eq_add_of_sub_eq hD_eq).trans (add_comm _ _)

/-- Christoffel transformation for `{Q_n^(α)}`:
`x Q_n^(α+θ)(x) = Q_{n+1}^(α)(x) + q_{n+1}^(α) Q_n^(α)(x)` where
`(q_{n+1}^(α))ᵀ = (H_n^(α))⁻¹ H_n^(α+θ)`. -/
theorem christoffel_Q [NeZero p] {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableZMoments W) (θ : ℕ)
    {P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]} {H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hPQ : ∀ α, IsThetaBiorthogonal (adjacentWeight W α) θ (P α) (Q α) (H α))
    (hPmon : ∀ α n, (P α n).Monic) (hQmon : ∀ α n, (Q α n).Monic) (α : ℤ) (n : ℕ) :
    X * Q (α + (θ : ℤ)) n = Q α (n + 1) + C (christoffelQ (θ : ℤ) H α n) * Q α n := by
  obtain ⟨hPdeg, hQdeg, hMono⟩ := biorthogonal_deg_and_monomial hW θ hPQ hPmon hQmon
  let β := α + (θ : ℤ)
  let D := X * Q β n - Q α (n + 1)
  have hDdeg : D.natDegree ≤ n :=
    deg_X_mul_sub_succ_le _ _ n (hQmon β n) (hQdeg β n) (hQmon α (n + 1)) (hQdeg α (n + 1))
  obtain ⟨c, hc⟩ := exists_monic_seq_coeff (hQmon α) (hQdeg α) n D hDdeg
  have hc_eval : ∀ k ≤ n, H α k * (c k)ᵀ = adjacentThetaBilinearForm W θ β (P α k) (Q β n) := by
    intro k hk
    have hpair := congrArg (fun g ↦ adjacentThetaBilinearForm W θ α (P α k) g) hc
    rw [adjBilin_sub_right' hW, adjacentThetaBilinearForm_shift_right,
      adjacentThetaBilinearForm_def W θ α (P α k) (Q α (n + 1)),
      (hPQ α).2.2 k (n + 1), ite_eq_right (by omega), sub_zero,
      adjBilin_sum_right' _ hW] at hpair
    have hsum : ∑ j ∈ Finset.range (n + 1),
        adjacentThetaBilinearForm W θ α (P α k) (C (c j) * Q α j) = H α k * (c k)ᵀ := by
      rw [Finset.sum_eq_single k]
      · rw [adjacentThetaBilinearForm_def,
          thetaBilinearForm_C_mul_right (hW.hasIntegrableMoments_adjacentWeight α),
          (hPQ α).2.2 k k, ite_eq_left rfl]
      · intro j _ hjk
        rw [adjacentThetaBilinearForm_def,
          thetaBilinearForm_C_mul_right (hW.hasIntegrableMoments_adjacentWeight α),
          (hPQ α).2.2 k j, ite_eq_right hjk.symm, zero_mul]
      · intro hk'; exact (hk' (Finset.mem_range.mpr (by omega))).elim
    rw [hsum] at hpair
    exact hpair.symm
  have hc_zero : ∀ k < n, c k = 0 := by
    intro k hk
    have h1 := hc_eval k (by omega)
    rw [Polynomial.as_sum_range' (P α k) (n := k + 1) (by rw [hPdeg α k]; omega),
      adjBilin_sum_left' _ hW] at h1
    have h0 : ∑ i ∈ Finset.range (k + 1),
        adjacentThetaBilinearForm W θ β (monomial i ((P α k).coeff i)) (Q β n) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [← C_mul_X_pow_eq_monomial, adjacentThetaBilinearForm_def,
        thetaBilinearForm_C_mul_left (hW.hasIntegrableMoments_adjacentWeight β),
        (hMono β).2.2.2 n i (by omega), mul_zero]
    rw [h0] at h1
    have hct : (c k)ᵀ = 0 := ((hPQ α).2.1 k).mul_right_eq_zero.mp h1
    simpa using congrArg Matrix.transpose hct
  have hcn : c n = christoffelQ (θ : ℤ) H α n := by
    have h1 := hc_eval n (le_refl n)
    have hPeq : adjacentThetaBilinearForm W θ β (P α n) (Q β n) = H β n := by
      have hsub : P α n = P β n + (P α n - P β n) := (add_sub_cancel _ _).symm
      rw [hsub, adjacentThetaBilinearForm_def,
        thetaBilinearForm_left_add (hW.hasIntegrableMoments_adjacentWeight β),
        (hPQ β).2.2 n n, ite_eq_left rfl, ← adjacentThetaBilinearForm_def]
      suffices hz : adjacentThetaBilinearForm W θ β (P α n - P β n) (Q β n) = 0 by
        rw [hz, add_zero]
      cases n with
      | zero =>
          rw [monic_natDegree_zero_eq_one _ (hPmon α 0) (hPdeg α 0),
            monic_natDegree_zero_eq_one _ (hPmon β 0) (hPdeg β 0), sub_self]
          simp [adjacentThetaBilinearForm_def, thetaBilinearForm_def]
      | succ m =>
          have hdiffDeg : (P α (m + 1) - P β (m + 1)).natDegree ≤ m :=
            deg_sub_same_monic_le _ _ m (hPmon α (m + 1)) (hPdeg α (m + 1))
              (hPmon β (m + 1)) (hPdeg β (m + 1))
          rw [Polynomial.as_sum_range' (P α (m + 1) - P β (m + 1)) (n := m + 1) (by omega),
            adjBilin_sum_left' _ hW]
          refine Finset.sum_eq_zero fun i hi ↦ ?_
          rw [Finset.mem_range] at hi
          rw [← C_mul_X_pow_eq_monomial, adjacentThetaBilinearForm_def,
            thetaBilinearForm_C_mul_left (hW.hasIntegrableMoments_adjacentWeight β),
            (hMono β).2.2.2 (m + 1) i (by omega), mul_zero]
    rw [hPeq] at h1
    have hct : (c n)ᵀ = Ring.inverse (H α n) * H β n := by
      calc
        (c n)ᵀ = (Ring.inverse (H α n) * H α n) * (c n)ᵀ := by
              rw [Ring.inverse_mul_cancel _ ((hPQ α).2.1 n), one_mul]
        _ = Ring.inverse (H α n) * (H α n * (c n)ᵀ) := by rw [Matrix.mul_assoc]
        _ = Ring.inverse (H α n) * H β n := by rw [h1]
    simpa [christoffelQ_def] using congrArg Matrix.transpose hct
  have hD_eq : D = C (christoffelQ (θ : ℤ) H α n) * Q α n := by
    rw [hc, Finset.sum_eq_single n]
    · rw [hcn]
    · intro j hj hjn
      rw [Finset.mem_range] at hj
      rw [hc_zero j (by omega), map_zero, zero_mul]
    · intro hn; exact (hn (Finset.mem_range.mpr (by omega))).elim
  exact (eq_add_of_sub_eq hD_eq).trans (add_comm _ _)

/-- Geronimus transformation at `n = 0` for `{Q_n^(α)}`: `Q_0^(α)(x) = Q_0^(α+1)(x)`. -/
theorem geronimus_Q_zero {W : ℝ → Matrix (Fin p) (Fin p) ℝ} (θ : ℕ)
    {P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]} {H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hPQ : ∀ α, IsThetaBiorthogonal (adjacentWeight W α) θ (P α) (Q α) (H α))
    (hQmon : ∀ α n, (Q α n).Monic) (α : ℤ) :
    Q α 0 = Q (α + 1) 0 := by
  have hQdeg : ∀ β k, (Q β k).natDegree = k := fun β k ↦
    Polynomial.natDegree_eq_of_degree_eq_some ((hPQ β).1 k).2
  rw [monic_natDegree_zero_eq_one _ (hQmon α 0) (hQdeg α 0),
    monic_natDegree_zero_eq_one _ (hQmon (α + 1) 0) (hQdeg (α + 1) 0)]

/-- Geronimus transformation for `{Q_n^(α)}`:
`Q_{n+1}^(α)(x) = Q_{n+1}^(α+1)(x) + e_{n+1}^(α) Q_n^(α+1)(x)` where
`(e_{n+1}^(α))ᵀ = (H_n^(α+1))⁻¹ H_{n+1}^(α)`. -/
theorem geronimus_Q_succ [NeZero p] {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableZMoments W) (θ : ℕ)
    {P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]} {H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hPQ : ∀ α, IsThetaBiorthogonal (adjacentWeight W α) θ (P α) (Q α) (H α))
    (hPmon : ∀ α n, (P α n).Monic) (hQmon : ∀ α n, (Q α n).Monic) (α : ℤ) (n : ℕ) :
    Q α (n + 1) = Q (α + 1) (n + 1) + C (geronimusE H α n) * Q (α + 1) n := by
  obtain ⟨hPdeg, hQdeg, hMono⟩ := biorthogonal_deg_and_monomial hW θ hPQ hPmon hQmon
  let D := Q α (n + 1) - Q (α + 1) (n + 1)
  have hDdeg : D.natDegree ≤ n :=
    deg_sub_same_monic_le _ _ n (hQmon α (n + 1)) (hQdeg α (n + 1))
      (hQmon (α + 1) (n + 1)) (hQdeg (α + 1) (n + 1))
  obtain ⟨c, hc⟩ := exists_monic_seq_coeff (hQmon (α + 1)) (hQdeg (α + 1)) n D hDdeg
  have hc_eval : ∀ k ≤ n,
      H (α + 1) k * (c k)ᵀ = adjacentThetaBilinearForm W θ α (X * P (α + 1) k) (Q α (n + 1)) := by
    intro k hk
    have hpair := congrArg (fun g ↦ adjacentThetaBilinearForm W θ (α + 1) (P (α + 1) k) g) hc
    rw [adjBilin_sub_right' hW, ← adjacentThetaBilinearForm_X_mul,
      adjacentThetaBilinearForm_def W θ (α + 1) (P (α + 1) k) (Q (α + 1) (n + 1)),
      (hPQ (α + 1)).2.2 k (n + 1), ite_eq_right (by omega), sub_zero,
      adjBilin_sum_right' _ hW] at hpair
    have hsum : ∑ j ∈ Finset.range (n + 1),
        adjacentThetaBilinearForm W θ (α + 1) (P (α + 1) k) (C (c j) * Q (α + 1) j) =
          H (α + 1) k * (c k)ᵀ := by
      rw [Finset.sum_eq_single k]
      · rw [adjacentThetaBilinearForm_def,
          thetaBilinearForm_C_mul_right (hW.hasIntegrableMoments_adjacentWeight (α + 1)),
          (hPQ (α + 1)).2.2 k k, ite_eq_left rfl]
      · intro j _ hjk
        rw [adjacentThetaBilinearForm_def,
          thetaBilinearForm_C_mul_right (hW.hasIntegrableMoments_adjacentWeight (α + 1)),
          (hPQ (α + 1)).2.2 k j, ite_eq_right hjk.symm, zero_mul]
      · intro hk'; exact (hk' (Finset.mem_range.mpr (by omega))).elim
    rw [hsum] at hpair
    exact hpair.symm
  have hc_zero : ∀ k < n, c k = 0 := by
    intro k hk
    have h1 := hc_eval k (by omega)
    have hdegXP : (X * P (α + 1) k).natDegree ≤ k + 1 :=
      le_trans Polynomial.natDegree_mul_le (by simp [hPdeg (α + 1) k]; omega)
    rw [Polynomial.as_sum_range' (X * P (α + 1) k) (n := k + 2) (by omega),
      adjBilin_sum_left' _ hW] at h1
    have h0 : ∑ i ∈ Finset.range (k + 2),
        adjacentThetaBilinearForm W θ α (monomial i ((X * P (α + 1) k).coeff i))
          (Q α (n + 1)) = 0 := by
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [← C_mul_X_pow_eq_monomial, adjacentThetaBilinearForm_def,
        thetaBilinearForm_C_mul_left (hW.hasIntegrableMoments_adjacentWeight α),
        (hMono α).2.2.2 (n + 1) i (by omega), mul_zero]
    rw [h0] at h1
    have hct : (c k)ᵀ = 0 := ((hPQ (α + 1)).2.1 k).mul_right_eq_zero.mp h1
    simpa using congrArg Matrix.transpose hct
  have hcn : c n = geronimusE H α n := by
    have h1 := hc_eval n (le_refl n)
    have hdiffDeg : (X * P (α + 1) n - P α (n + 1)).natDegree ≤ n :=
      deg_X_mul_sub_succ_le _ _ n (hPmon (α + 1) n) (hPdeg (α + 1) n)
        (hPmon α (n + 1)) (hPdeg α (n + 1))
    have hPeq : adjacentThetaBilinearForm W θ α (X * P (α + 1) n) (Q α (n + 1)) = H α (n + 1) := by
      have hsub : X * P (α + 1) n = P α (n + 1) + (X * P (α + 1) n - P α (n + 1)) :=
        (add_sub_cancel _ _).symm
      rw [hsub, adjacentThetaBilinearForm_def,
        thetaBilinearForm_left_add (hW.hasIntegrableMoments_adjacentWeight α),
        (hPQ α).2.2 (n + 1) (n + 1), ite_eq_left rfl, ← adjacentThetaBilinearForm_def]
      suffices hz :
          adjacentThetaBilinearForm W θ α (X * P (α + 1) n - P α (n + 1)) (Q α (n + 1)) = 0 by
        rw [hz, add_zero]
      rw [Polynomial.as_sum_range' (X * P (α + 1) n - P α (n + 1)) (n := n + 1) (by omega),
        adjBilin_sum_left' _ hW]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [← C_mul_X_pow_eq_monomial, adjacentThetaBilinearForm_def,
        thetaBilinearForm_C_mul_left (hW.hasIntegrableMoments_adjacentWeight α),
        (hMono α).2.2.2 (n + 1) i (by omega), mul_zero]
    rw [hPeq] at h1
    have hct : (c n)ᵀ = Ring.inverse (H (α + 1) n) * H α (n + 1) := by
      calc
        (c n)ᵀ = (Ring.inverse (H (α + 1) n) * H (α + 1) n) * (c n)ᵀ := by
              rw [Ring.inverse_mul_cancel _ ((hPQ (α + 1)).2.1 n), one_mul]
        _ = Ring.inverse (H (α + 1) n) * (H (α + 1) n * (c n)ᵀ) := by rw [Matrix.mul_assoc]
        _ = Ring.inverse (H (α + 1) n) * H α (n + 1) := by rw [h1]
    simpa [geronimusE_def] using congrArg Matrix.transpose hct
  have hD_eq : D = C (geronimusE H α n) * Q (α + 1) n := by
    rw [hc, Finset.sum_eq_single n]
    · rw [hcn]
    · intro j hj hjn
      rw [Finset.mem_range] at hj
      rw [hc_zero j (by omega), map_zero, zero_mul]
    · intro hn; exact (hn (Finset.mem_range.mpr (by omega))).elim
  exact (eq_add_of_sub_eq hD_eq).trans (add_comm _ _)

end BiorthogonalSpectral

end SpectralTransformations

/-! ### Row- and column-finite semi-infinite matrices -/

section RcfMatrix

/-- Row- and column-finite matrices indexed by `ι` with entries in `R`. -/
@[ext]
structure RcfMatrix (ι R : Type*) [Zero R] where
  entry : ι → ι → R
  finite_row : ∀ i, {j | entry i j ≠ 0}.Finite
  finite_col : ∀ j, {i | entry i j ≠ 0}.Finite

/-- The finite set of column indices `j` where row `i` of `M` is nonzero. -/
noncomputable def RcfMatrix.rowSupport {ι R : Type*} [Zero R] (M : RcfMatrix ι R) (i : ι) :
    Finset ι :=
  (M.finite_row i).toFinset

/-- Membership in `M.rowSupport i` characterizes nonzero entries in row `i`. -/
theorem RcfMatrix.mem_rowSupport_iff {ι R : Type*} [Zero R] (M : RcfMatrix ι R) {i j : ι} :
    j ∈ M.rowSupport i ↔ M.entry i j ≠ 0 := by
  simp [RcfMatrix.rowSupport]

private noncomputable def RcfMatrix.colSupport {ι R : Type*} [Zero R] (M : RcfMatrix ι R)
    (j : ι) : Finset ι :=
  (M.finite_col j).toFinset

private lemma RcfMatrix.mem_colSupport_iff {ι R : Type*} [Zero R] (M : RcfMatrix ι R) {i j : ι} :
    i ∈ M.colSupport j ↔ M.entry i j ≠ 0 := by
  simp [RcfMatrix.colSupport]

/-- Product of two row- and column-finite matrices over a semiring `R`. -/
noncomputable instance instMulRcfMatrix {ι R : Type*} [Semiring R] : Mul (RcfMatrix ι R) where
  mul M N :=
    { entry := fun i j ↦ ∑ k ∈ M.rowSupport i, M.entry i k * N.entry k j
      finite_row := fun i ↦ by
        classical
        refine Set.Finite.subset (Finset.finite_toSet ((M.rowSupport i).biUnion N.rowSupport))
          fun j hj ↦ ?_
        simp only [Set.mem_ofPred_eq] at hj
        obtain ⟨k, hkM, hkj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hj
        simp only [Finset.mem_coe, Finset.mem_biUnion]
        exact ⟨k, hkM, N.mem_rowSupport_iff.mpr fun h0 ↦ hkj (by simp [h0])⟩
      finite_col := fun j ↦ by
        classical
        refine Set.Finite.subset (Finset.finite_toSet ((N.colSupport j).biUnion M.colSupport))
          fun i hi ↦ ?_
        simp only [Set.mem_ofPred_eq] at hi
        obtain ⟨k, hkM, hkj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hi
        simp only [Finset.mem_coe, Finset.mem_biUnion]
        exact ⟨k, N.mem_colSupport_iff.mpr fun h0 ↦ hkj (by simp [h0]),
          M.mem_colSupport_iff.mpr (M.mem_rowSupport_iff.mp hkM)⟩ }

/-- Entrywise expansion of `RcfMatrix` multiplication over `M.rowSupport i`. -/
theorem RcfMatrix.entry_mul_eq_sum_rowSupport {ι R : Type*} [Semiring R]
    (M N : RcfMatrix ι R) (i j : ι) :
    (M * N).entry i j = ∑ k ∈ M.rowSupport i, M.entry i k * N.entry k j := by rfl

/-- Entrywise expansion of `RcfMatrix` multiplication over any finite superset `F` of row `i`'s
nonzero entries. -/
theorem RcfMatrix.entry_mul_eq_sum_of_subset {ι R : Type*} [Semiring R]
    {M N : RcfMatrix ι R} {i j : ι} {F : Finset ι}
    (hF : ∀ z, M.entry i z ≠ 0 → z ∈ F) :
    (M * N).entry i j = ∑ z ∈ F, M.entry i z * N.entry z j := by
  rw [RcfMatrix.entry_mul_eq_sum_rowSupport]
  refine Finset.sum_subset (fun z hz ↦ hF z (M.mem_rowSupport_iff.mp hz)) fun z _ hnot ↦ ?_
  have h0 : M.entry i z = 0 := by
    by_contra hne
    exact hnot (M.mem_rowSupport_iff.mpr hne)
  simp [h0]

end RcfMatrix

/-! ### Semi-infinite `RcfMatrix` Lax operators and Toda-I / Toda-II systems -/

section LaxOperators

variable {R : Type*} [Ring R]

/-- Semi-infinite upper-bidiagonal spectral operator `𝒜^(α)` on `ℕ` over `R`, with diagonal `ω` and
superdiagonal `1`. -/
def todaIA (ω : ℕ → R) : RcfMatrix ℕ R where
  entry i j := if i = j then ω i else if j = i + 1 then 1 else 0
  finite_row i := by
    refine Set.Finite.subset (Finset.finite_toSet {i, i + 1}) fun j hj ↦ ?_
    simp only [Set.mem_ofPred_eq, ne_eq] at hj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases h1 : i = j
    · exact Or.inl h1.symm
    · by_cases h2 : j = i + 1
      · exact Or.inr h2
      · simp [h1, h2] at hj
  finite_col j := by
    refine Set.Finite.subset (Finset.finite_toSet {j, j - 1}) fun i hi ↦ ?_
    simp only [Set.mem_ofPred_eq, ne_eq] at hi
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases h1 : i = j
    · exact Or.inl h1
    · by_cases h2 : j = i + 1
      · exact Or.inr (by omega)
      · simp [h1, h2] at hi

/-- Entrywise evaluation of `todaIA ω`. -/
@[simp, grind =]
theorem todaIA_entry (ω : ℕ → R) (i j : ℕ) :
    (todaIA ω).entry i j = if i = j then ω i else if j = i + 1 then 1 else 0 := by rfl

/-- Semi-infinite unit lower-bidiagonal spectral operator `ℬ^(α)` on `ℕ` over `R`, with diagonal
`1` and subdiagonal `ε`. -/
def todaIB (ε : ℕ → R) : RcfMatrix ℕ R where
  entry i j := if i = j then 1 else if i = j + 1 then ε j else 0
  finite_row i := by
    refine Set.Finite.subset (Finset.finite_toSet {i, i - 1}) fun j hj ↦ ?_
    simp only [Set.mem_ofPred_eq, ne_eq] at hj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases h1 : i = j
    · exact Or.inl h1.symm
    · by_cases h2 : i = j + 1
      · exact Or.inr (by omega)
      · simp [h1, h2] at hj
  finite_col j := by
    refine Set.Finite.subset (Finset.finite_toSet {j, j + 1}) fun i hi ↦ ?_
    simp only [Set.mem_ofPred_eq, ne_eq] at hi
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases h1 : i = j
    · exact Or.inl h1
    · by_cases h2 : i = j + 1
      · exact Or.inr h2
      · simp [h1, h2] at hi

/-- Entrywise evaluation of `todaIB ε`. -/
@[simp, grind =]
theorem todaIB_entry (ε : ℕ → R) (i j : ℕ) :
    (todaIB ε).entry i j = if i = j then 1 else if i = j + 1 then ε j else 0 := by rfl

/-- Semi-infinite upper-bidiagonal spectral operator `ℛ^(α)` for Toda-II. -/
def todaIIR (q : ℕ → R) : RcfMatrix ℕ R := todaIA q

/-- Entrywise evaluation of `todaIIR q`. -/
@[simp, grind =]
theorem todaIIR_entry (q : ℕ → R) (i j : ℕ) :
    (todaIIR q).entry i j = if i = j then q i else if j = i + 1 then 1 else 0 := by rfl

/-- Semi-infinite unit lower-bidiagonal spectral operator `ℒ^(α)` for Toda-II. -/
def todaIIL (e : ℕ → R) : RcfMatrix ℕ R := todaIB e

/-- Entrywise evaluation of `todaIIL e`. -/
@[simp, grind =]
theorem todaIIL_entry (e : ℕ → R) (i j : ℕ) :
    (todaIIL e).entry i j = if i = j then 1 else if i = j + 1 then e j else 0 := by rfl

/-- Left action of a row-column-finite matrix `M : RcfMatrix ℕ R` on a semi-infinite
polynomial sequence `Φ : ℕ → R[X]`. -/
noncomputable def rcfMulPoly (M : RcfMatrix ℕ R) (Φ : ℕ → R[X]) (i : ℕ) : R[X] :=
  ∑ j ∈ M.rowSupport i, C (M.entry i j) * Φ j

/-- Definitional expansion of `rcfMulPoly`. -/
theorem rcfMulPoly_def (M : RcfMatrix ℕ R) (Φ : ℕ → R[X]) (i : ℕ) :
    rcfMulPoly M Φ i = ∑ j ∈ M.rowSupport i, C (M.entry i j) * Φ j := by rfl

/-- Summing `rcfMulPoly M Φ i` over any finite superset `F` of row `i`'s nonzero entries. -/
theorem rcfMulPoly_eq_sum_of_subset (M : RcfMatrix ℕ R) (Φ : ℕ → R[X]) (i : ℕ)
    (F : Finset ℕ) (hF : ∀ j, M.entry i j ≠ 0 → j ∈ F) :
    rcfMulPoly M Φ i = ∑ j ∈ F, C (M.entry i j) * Φ j := by
  rw [rcfMulPoly_def]
  refine Finset.sum_subset (fun j hj ↦ hF j (M.mem_rowSupport_iff.mp hj)) fun j _ hnot ↦ ?_
  have h0 : M.entry i j = 0 := by
    by_contra hne
    exact hnot (M.mem_rowSupport_iff.mpr hne)
  simp [h0]

/-- Associativity `rcfMulPoly (M * N) Φ = rcfMulPoly M (rcfMulPoly N Φ)` of semi-infinite operator
action. -/
theorem rcfMulPoly_mul (M N : RcfMatrix ℕ R) (Φ : ℕ → R[X]) :
    rcfMulPoly (M * N) Φ = rcfMulPoly M (rcfMulPoly N Φ) := by
  ext i : 1
  let F : Finset ℕ := (M.rowSupport i).biUnion N.rowSupport
  rw [rcfMulPoly_eq_sum_of_subset (M * N) Φ i F (fun k hk ↦ by
    rw [RcfMatrix.entry_mul_eq_sum_rowSupport] at hk
    obtain ⟨j, hjM, hjk⟩ := Finset.exists_ne_zero_of_sum_ne_zero hk
    refine Finset.mem_biUnion.mpr ⟨j, hjM, N.mem_rowSupport_iff.mpr fun h0 ↦ hjk (by simp [h0])⟩)]
  simp_rw [RcfMatrix.entry_mul_eq_sum_rowSupport, map_sum, map_mul, Finset.sum_mul,
    mul_assoc]
  rw [Finset.sum_comm]
  change ∑ j ∈ M.rowSupport i, ∑ k ∈ F, C (M.entry i j) * (C (N.entry j k) * Φ k) =
    ∑ j ∈ M.rowSupport i, C (M.entry i j) * rcfMulPoly N Φ j
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [rcfMulPoly_def, Finset.mul_sum]
  refine (Finset.sum_subset (fun k hk ↦ Finset.mem_biUnion.mpr ⟨j, hj, hk⟩) fun k _ hnot ↦ ?_).symm
  have h0 : N.entry j k = 0 := by
    by_contra hne
    exact hnot (N.mem_rowSupport_iff.mpr hne)
  simp [h0]

section PolyOperators

variable {p : ℕ}

/-- Semi-infinite operator form of the Christoffel transformation for `{P_n^(α)}`. -/
theorem todaIA_mul_P [NeZero p] {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableZMoments W) (θ : ℕ)
    {P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]} {H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hPQ : ∀ α, IsThetaBiorthogonal (adjacentWeight W α) θ (P α) (Q α) (H α))
    (hPmon : ∀ α n, (P α n).Monic) (hQmon : ∀ α n, (Q α n).Monic) (α : ℤ) (n : ℕ) :
    X * P (α + 1) n = rcfMulPoly (todaIA (christoffelOmega H α)) (P α) n := by
  rw [christoffel_P hW θ hPQ hPmon hQmon α n,
    rcfMulPoly_eq_sum_of_subset _ _ n {n, n + 1} (fun j hj ↦ by
      simp only [todaIA_entry, ne_eq] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : n = j
      · exact Or.inl h1.symm
      · by_cases h2 : j = n + 1
        · exact Or.inr h2
        · simp [h1, h2] at hj)]
  rw [Finset.sum_pair (by omega)]
  simp [add_comm]

/-- Semi-infinite operator form of the Geronimus transformation for `{P_n^(α)}`. -/
theorem todaIB_mul_P [NeZero p] {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableZMoments W) (θ : ℕ)
    {P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]} {H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hPQ : ∀ α, IsThetaBiorthogonal (adjacentWeight W α) θ (P α) (Q α) (H α))
    (hPmon : ∀ α n, (P α n).Monic) (hQmon : ∀ α n, (Q α n).Monic) (α : ℤ) (n : ℕ) :
    P α n = rcfMulPoly (todaIB (geronimusEps (θ : ℤ) H α)) (P (α + (θ : ℤ))) n := by
  cases n with
  | zero =>
      rw [geronimus_P_zero θ hPQ hPmon α,
        rcfMulPoly_eq_sum_of_subset _ _ 0 {0} (fun j hj ↦ by
          simp only [todaIB_entry, ne_eq] at hj
          simp only [Finset.mem_singleton]
          by_cases h1 : 0 = j
          · exact h1.symm
          · simp [h1] at hj)]
      simp
  | succ m =>
      rw [geronimus_P_succ hW θ hPQ hPmon hQmon α m,
        rcfMulPoly_eq_sum_of_subset _ _ (m + 1) {m, m + 1} (fun j hj ↦ by
          simp only [todaIB_entry, ne_eq] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases h1 : m + 1 = j
          · exact Or.inr h1.symm
          · by_cases h2 : m + 1 = j + 1
            · exact Or.inl (by omega)
            · rw [ite_eq_right h1, ite_eq_right h2] at hj; exact (hj rfl).elim)]
      rw [Finset.sum_pair (by omega)]
      simp [add_comm]

/-- Semi-infinite operator form of the Christoffel transformation for `{Q_n^(α)}`. -/
theorem todaIIR_mul_Q [NeZero p] {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableZMoments W) (θ : ℕ)
    {P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]} {H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hPQ : ∀ α, IsThetaBiorthogonal (adjacentWeight W α) θ (P α) (Q α) (H α))
    (hPmon : ∀ α n, (P α n).Monic) (hQmon : ∀ α n, (Q α n).Monic) (α : ℤ) (n : ℕ) :
    X * Q (α + (θ : ℤ)) n = rcfMulPoly (todaIIR (christoffelQ (θ : ℤ) H α)) (Q α) n := by
  rw [christoffel_Q hW θ hPQ hPmon hQmon α n,
    rcfMulPoly_eq_sum_of_subset _ _ n {n, n + 1} (fun j hj ↦ by
      simp only [todaIIR_entry, ne_eq] at hj
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_cases h1 : n = j
      · exact Or.inl h1.symm
      · by_cases h2 : j = n + 1
        · exact Or.inr h2
        · simp [h1, h2] at hj)]
  rw [Finset.sum_pair (by omega)]
  simp [add_comm]

/-- Semi-infinite operator form of the Geronimus transformation for `{Q_n^(α)}`. -/
theorem todaIIL_mul_Q [NeZero p] {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableZMoments W) (θ : ℕ)
    {P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]} {H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hPQ : ∀ α, IsThetaBiorthogonal (adjacentWeight W α) θ (P α) (Q α) (H α))
    (hPmon : ∀ α n, (P α n).Monic) (hQmon : ∀ α n, (Q α n).Monic) (α : ℤ) (n : ℕ) :
    Q α n = rcfMulPoly (todaIIL (geronimusE H α)) (Q (α + 1)) n := by
  cases n with
  | zero =>
      rw [geronimus_Q_zero θ hPQ hQmon α,
        rcfMulPoly_eq_sum_of_subset _ _ 0 {0} (fun j hj ↦ by
          simp only [todaIIL_entry, ne_eq] at hj
          simp only [Finset.mem_singleton]
          by_cases h1 : 0 = j
          · exact h1.symm
          · simp [h1] at hj)]
      simp
  | succ m =>
      rw [geronimus_Q_succ hW θ hPQ hPmon hQmon α m,
        rcfMulPoly_eq_sum_of_subset _ _ (m + 1) {m, m + 1} (fun j hj ↦ by
          simp only [todaIIL_entry, ne_eq] at hj
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_cases h1 : m + 1 = j
          · exact Or.inr h1.symm
          · by_cases h2 : m + 1 = j + 1
            · exact Or.inl (by omega)
            · rw [ite_eq_right h1, ite_eq_right h2] at hj; exact (hj rfl).elim)]
      rw [Finset.sum_pair (by omega)]
      simp [add_comm]

end PolyOperators

/-- The semi-infinite discrete non-commutative hungry Toda-I lattice:
`ω_{n+1}^(α) ε_n^(α) = ε_n^(α+1) ω_n^(α+θ)` and
`ω_n^(α+θ) + ε_{n-1}^(α+1) = ω_n^(α) + ε_n^(α)` (with `ε_0^(α) = 0`). -/
def IsHungryTodaI (θ : ℤ) (ω ε : ℤ → ℕ → R) : Prop :=
  (∀ α : ℤ, ω (α + θ) 0 = ω α 0 + ε α 0) ∧
    (∀ (α : ℤ) (k : ℕ), ω (α + θ) (k + 1) + ε (α + 1) k = ω α (k + 1) + ε α (k + 1)) ∧
    (∀ (α : ℤ) (k : ℕ), ω α (k + 1) * ε α k = ε (α + 1) k * ω (α + θ) k)

/-- Definitional expansion of `IsHungryTodaI`. -/
theorem isHungryTodaI_def (θ : ℤ) (ω ε : ℤ → ℕ → R) :
    IsHungryTodaI θ ω ε ↔
      (∀ α : ℤ, ω (α + θ) 0 = ω α 0 + ε α 0) ∧
        (∀ (α : ℤ) (k : ℕ), ω (α + θ) (k + 1) + ε (α + 1) k = ω α (k + 1) + ε α (k + 1)) ∧
        (∀ (α : ℤ) (k : ℕ), ω α (k + 1) * ε α k = ε (α + 1) k * ω (α + θ) k) := by rfl

/-- The semi-infinite discrete non-commutative hungry Toda-II lattice:
`q_{n+1}^(α) e_n^(α) = e_n^(α+θ) q_n^(α+1)` and
`q_n^(α+1) + e_{n-1}^(α+θ) = q_n^(α) + e_n^(α)` (with `e_0^(α) = 0`). -/
def IsHungryTodaII (θ : ℤ) (q e : ℤ → ℕ → R) : Prop :=
  (∀ α : ℤ, q (α + 1) 0 = q α 0 + e α 0) ∧
    (∀ (α : ℤ) (k : ℕ), q (α + 1) (k + 1) + e (α + θ) k = q α (k + 1) + e α (k + 1)) ∧
    (∀ (α : ℤ) (k : ℕ), q α (k + 1) * e α k = e (α + θ) k * q (α + 1) k)

/-- Definitional expansion of `IsHungryTodaII`. -/
theorem isHungryTodaII_def (θ : ℤ) (q e : ℤ → ℕ → R) :
    IsHungryTodaII θ q e ↔
      (∀ α : ℤ, q (α + 1) 0 = q α 0 + e α 0) ∧
        (∀ (α : ℤ) (k : ℕ), q (α + 1) (k + 1) + e (α + θ) k = q α (k + 1) + e α (k + 1)) ∧
        (∀ (α : ℤ) (k : ℕ), q α (k + 1) * e α k = e (α + θ) k * q (α + 1) k) := by rfl

private lemma prod_todaIA_todaIB_entry (ω ε : ℕ → R) (i j : ℕ) :
    (todaIA ω * todaIB ε).entry i j =
      if i = j then ω i + ε i
      else if j = i + 1 then 1
      else if i = j + 1 then ω i * ε j
      else 0 := by
  rw [RcfMatrix.entry_mul_eq_sum_of_subset (F := {i, i + 1}) (fun z hz ↦ by
    simp only [todaIA_entry, ne_eq] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : i = z
    · exact Or.inl h1.symm
    · by_cases h2 : z = i + 1
      · exact Or.inr h2
      · simp [h1, h2] at hz)]
  rw [Finset.sum_pair (by omega)]
  simp only [todaIA_entry, todaIB_entry]
  split_ifs <;> first | omega | (subst_vars; simp)

private lemma prod_todaIB_todaIA_entry (ε' ω' : ℕ → R) (i j : ℕ) :
    (todaIB ε' * todaIA ω').entry i j =
      if i = j then (if i = 0 then ω' 0 else ω' i + ε' (i - 1))
      else if j = i + 1 then 1
      else if i = j + 1 then ε' j * ω' j
      else 0 := by
  rw [RcfMatrix.entry_mul_eq_sum_of_subset (F := {i, i - 1}) (fun z hz ↦ by
    simp only [todaIB_entry, ne_eq] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : i = z
    · exact Or.inl h1.symm
    · by_cases h2 : i = z + 1
      · exact Or.inr (by omega)
      · simp [h1, h2] at hz)]
  cases i with
  | zero =>
      simp only [Nat.zero_sub, Finset.pair_eq_singleton, Finset.sum_singleton, todaIB_entry,
        ↓reduceIte, one_mul, todaIA_entry]
      have hnot : ¬(0 = j + 1) := by omega
      rw [ite_eq_right hnot]
  | succ m =>
      rw [Finset.sum_pair (by omega)]
      simp only [Nat.add_sub_cancel, todaIB_entry, todaIA_entry, Nat.add_eq_zero_iff, one_ne_zero,
        and_false, ↓reduceIte]
      split_ifs <;> first | omega | (subst_vars; simp [add_comm])

/-- Lax compatibility equivalence for the discrete non-commutative hungry Toda-I lattice. -/
theorem todaIA_mul_todaIB_iff (θ : ℤ) (ω ε : ℤ → ℕ → R) :
    (∀ α : ℤ, todaIA (ω α) * todaIB (ε α) = todaIB (ε (α + 1)) * todaIA (ω (α + θ))) ↔
      IsHungryTodaI θ ω ε := by
  constructor
  · intro hLax
    refine ⟨fun α ↦ ?_, fun α k ↦ ?_, fun α k ↦ ?_⟩
    · have h0 := congrArg (fun M ↦ M.entry 0 0) (hLax α)
      rw [prod_todaIA_todaIB_entry, prod_todaIB_todaIA_entry] at h0
      simpa using h0.symm
    · have hk := congrArg (fun M ↦ M.entry (k + 1) (k + 1)) (hLax α)
      rw [prod_todaIA_todaIB_entry, prod_todaIB_todaIA_entry] at hk
      simpa using hk.symm
    · have hsub := congrArg (fun M ↦ M.entry (k + 1) k) (hLax α)
      rw [prod_todaIA_todaIB_entry, prod_todaIB_todaIA_entry] at hsub
      have hne1 : k + 1 ≠ k := by omega
      have hne2 : k ≠ k + 2 := by omega
      simpa [hne1, hne2] using hsub
  · rintro ⟨h0, hdiag, hsub⟩ α
    ext i j
    rw [prod_todaIA_todaIB_entry, prod_todaIB_todaIA_entry]
    by_cases hij : i = j
    · subst hij
      cases i with
      | zero => simpa using (h0 α).symm
      | succ k => simpa using (hdiag α k).symm
    · rw [ite_eq_right hij, ite_eq_right hij]
      by_cases hsup : j = i + 1
      · simp [hsup]
      · rw [ite_eq_right hsup, ite_eq_right hsup]
        by_cases hsub' : i = j + 1
        · subst hsub'
          simpa using hsub α j
        · simp [hsub']

/-- Lax compatibility equivalence for the discrete non-commutative hungry Toda-II lattice. -/
theorem todaIIR_mul_todaIIL_iff (θ : ℤ) (q e : ℤ → ℕ → R) :
    (∀ α : ℤ, todaIIR (q α) * todaIIL (e α) = todaIIL (e (α + θ)) * todaIIR (q (α + 1))) ↔
      IsHungryTodaII θ q e := by
  constructor
  · intro hLax
    refine ⟨fun α ↦ ?_, fun α k ↦ ?_, fun α k ↦ ?_⟩
    · have h0 := congrArg (fun M ↦ M.entry 0 0) (hLax α)
      simp only [todaIIR, todaIIL] at h0
      rw [prod_todaIA_todaIB_entry, prod_todaIB_todaIA_entry] at h0
      simpa using h0.symm
    · have hk := congrArg (fun M ↦ M.entry (k + 1) (k + 1)) (hLax α)
      simp only [todaIIR, todaIIL] at hk
      rw [prod_todaIA_todaIB_entry, prod_todaIB_todaIA_entry] at hk
      simpa using hk.symm
    · have hsub := congrArg (fun M ↦ M.entry (k + 1) k) (hLax α)
      simp only [todaIIR, todaIIL] at hsub
      rw [prod_todaIA_todaIB_entry, prod_todaIB_todaIA_entry] at hsub
      have hne1 : k + 1 ≠ k := by omega
      have hne2 : k ≠ k + 2 := by omega
      simpa [hne1, hne2] using hsub
  · rintro ⟨h0, hdiag, hsub⟩ α
    ext i j
    simp only [todaIIR, todaIIL]
    rw [prod_todaIA_todaIB_entry, prod_todaIB_todaIA_entry]
    by_cases hij : i = j
    · subst hij
      cases i with
      | zero => simpa using (h0 α).symm
      | succ k => simpa using (hdiag α k).symm
    · rw [ite_eq_right hij, ite_eq_right hij]
      by_cases hsup : j = i + 1
      · simp [hsup]
      · rw [ite_eq_right hsup, ite_eq_right hsup]
        by_cases hsub' : i = j + 1
        · subst hsub'
          simpa using hsub α j
        · simp [hsub']

/-- Non-commutative bilinear `τ`-function recurrence: base identity at `n = 0` and three-point
bilinear recurrence for all `n : ℕ`. -/
def IsNoncommTauFunction (θ : ℤ) (H : ℤ → ℕ → R) : Prop :=
  (∀ α : ℤ, H α 1 = H (α + θ + 1) 0 - H (α + 1) 0 * Ring.inverse (H α 0) * H (α + θ) 0) ∧
    (∀ (α : ℤ) (n : ℕ),
      H α (n + 2) =
        H (α + θ + 1) (n + 1) +
          H (α + 1) (n + 1) *
            (Ring.inverse (H (α + θ + 1) n) - Ring.inverse (H α (n + 1))) *
            H (α + θ) (n + 1))

/-- Definitional expansion of `IsNoncommTauFunction`. -/
theorem isNoncommTauFunction_def (θ : ℤ) (H : ℤ → ℕ → R) :
    IsNoncommTauFunction θ H ↔
      (∀ α : ℤ, H α 1 = H (α + θ + 1) 0 - H (α + 1) 0 * Ring.inverse (H α 0) * H (α + θ) 0) ∧
        (∀ (α : ℤ) (n : ℕ),
          H α (n + 2) =
            H (α + θ + 1) (n + 1) +
              H (α + 1) (n + 1) *
                (Ring.inverse (H (α + θ + 1) n) - Ring.inverse (H α (n + 1))) *
                H (α + θ) (n + 1)) := by rfl

/-- Equivalence between `IsHungryTodaI` for `(christoffelOmega H, geronimusEps θ H)` and the
repaired non-commutative bilinear `τ`-equation. -/
theorem isHungryTodaI_iff_isNoncommTauFunction (θ : ℤ) (H : ℤ → ℕ → R)
    (hH : ∀ α n, IsUnit (H α n)) :
    IsHungryTodaI θ (christoffelOmega H) (geronimusEps θ H) ↔ IsNoncommTauFunction θ H := by
  have hMult : ∀ (α : ℤ) (k : ℕ),
      christoffelOmega H α (k + 1) * geronimusEps θ H α k =
        geronimusEps θ H (α + 1) k * christoffelOmega H (α + θ) k := by
    intro α k
    have hShift : α + 1 + θ = α + θ + 1 := by ring
    calc
      christoffelOmega H α (k + 1) * geronimusEps θ H α k
          = H (α + 1) (k + 1) * (Ring.inverse (H α (k + 1)) * H α (k + 1)) *
              Ring.inverse (H (α + θ) k) := by
                simp only [christoffelOmega_def, geronimusEps_def, mul_assoc]
      _ = H (α + 1) (k + 1) * Ring.inverse (H (α + θ) k) := by
            rw [Ring.inverse_mul_cancel _ (hH α (k + 1)), mul_one]
      _ = H (α + 1) (k + 1) * (Ring.inverse (H (α + θ + 1) k) * H (α + θ + 1) k) *
            Ring.inverse (H (α + θ) k) := by
            rw [Ring.inverse_mul_cancel _ (hH (α + θ + 1) k), mul_one]
      _ = geronimusEps θ H (α + 1) k * christoffelOmega H (α + θ) k := by
            simp only [geronimusEps_def, christoffelOmega_def, hShift, mul_assoc]
  rw [isHungryTodaI_def, isNoncommTauFunction_def]
  refine ⟨fun ⟨h0, hdiag, _⟩ ↦ ⟨fun α ↦ ?_, fun α n ↦ ?_⟩,
    fun ⟨ht0, htn⟩ ↦ ⟨fun α ↦ ?_, fun α n ↦ ?_, hMult⟩⟩
  · have h := congrArg (· * H (α + θ) 0) (h0 α)
    simp only [christoffelOmega_def, geronimusEps_def, add_mul, mul_assoc,
      Ring.inverse_mul_cancel _ (hH (α + θ) 0), mul_one, zero_add] at h
    rw [← mul_assoc] at h
    exact eq_sub_of_add_eq' h.symm
  · have h := congrArg (· * H (α + θ) (n + 1)) (hdiag α n)
    have hShift : α + 1 + θ = α + θ + 1 := by ring
    simp only [christoffelOmega_def, geronimusEps_def, hShift, add_mul, mul_assoc,
      Ring.inverse_mul_cancel _ (hH (α + θ) (n + 1)), mul_one] at h
    simp only [← mul_assoc] at h
    rw [mul_sub, sub_mul]
    have h0 := sub_eq_zero.mpr h.symm
    exact sub_eq_zero.mp (by rw [← h0]; abel)
  · have h := congrArg (· * Ring.inverse (H (α + θ) 0)) (ht0 α)
    simp only [sub_mul, mul_assoc, Ring.mul_inverse_cancel _ (hH (α + θ) 0), mul_one] at h
    simp only [christoffelOmega_def, geronimusEps_def, zero_add]
    have h0 := sub_eq_zero.mpr h.symm
    exact sub_eq_zero.mp (by rw [← h0]; abel)
  · have h := congrArg (· * Ring.inverse (H (α + θ) (n + 1))) (htn α n)
    have hShift : α + 1 + θ = α + θ + 1 := by ring
    simp only [add_mul, mul_sub, sub_mul, mul_assoc,
      Ring.mul_inverse_cancel _ (hH (α + θ) (n + 1)), mul_one] at h
    simp only [christoffelOmega_def, geronimusEps_def, hShift]
    have h0 := sub_eq_zero.mpr h.symm
    exact sub_eq_zero.mp (by rw [← h0]; abel)

/-- Any solution of `IsHungryTodaI` generated by `christoffelOmega H` and `geronimusEps θ H` over a
unit family `H` satisfies the repaired non-commutative bilinear `τ`-equation. -/
theorem tau_bilinear_of_unit_H (θ : ℤ) (H : ℤ → ℕ → R) (hH : ∀ α n, IsUnit (H α n))
    (hToda : IsHungryTodaI θ (christoffelOmega H) (geronimusEps θ H)) (α : ℤ) (n : ℕ) :
    H α (n + 2) =
      H (α + θ + 1) (n + 1) +
        H (α + 1) (n + 1) *
          (Ring.inverse (H (α + θ + 1) n) - Ring.inverse (H α (n + 1))) *
          H (α + θ) (n + 1) :=
  ((isHungryTodaI_iff_isNoncommTauFunction θ H hH).mp hToda).2 α n

end LaxOperators

/-! ### Toda-II bilinear `τ`-equivalence -/

section TodaIITau

variable {p : ℕ} {𝕜 : Type*} [CommRing 𝕜]

/-- Equivalence between `IsHungryTodaII` for `(christoffelQ θ H, geronimusE H)` and the identical
non-commutative bilinear `τ`-equation `IsNoncommTauFunction θ H`. -/
theorem isHungryTodaII_iff_isNoncommTauFunction (θ : ℤ)
    (H : ℤ → ℕ → Matrix (Fin p) (Fin p) 𝕜) (hH : ∀ α n, IsUnit (H α n)) :
    IsHungryTodaII θ (christoffelQ θ H) (geronimusE H) ↔ IsNoncommTauFunction θ H := by
  have hMult : ∀ (α : ℤ) (k : ℕ),
      christoffelQ θ H α (k + 1) * geronimusE H α k =
        geronimusE H (α + θ) k * christoffelQ θ H (α + 1) k := by
    intro α k
    have hShift : α + θ + 1 = α + 1 + θ := by ring
    apply transpose_injective
    simp only [transpose_mul, transpose_christoffelQ, transpose_geronimusE]
    calc
      (Ring.inverse (H (α + 1) k) * H α (k + 1)) * (Ring.inverse (H α (k + 1)) * H (α + θ) (k + 1))
          = Ring.inverse (H (α + 1) k) * (H α (k + 1) * Ring.inverse (H α (k + 1))) *
              H (α + θ) (k + 1) := by simp only [Matrix.mul_assoc]
      _ = Ring.inverse (H (α + 1) k) * H (α + θ) (k + 1) := by
            rw [Ring.mul_inverse_cancel _ (hH α (k + 1)), mul_one]
      _ = Ring.inverse (H (α + 1) k) * (H (α + 1 + θ) k * Ring.inverse (H (α + 1 + θ) k)) *
            H (α + θ) (k + 1) := by
            rw [Ring.mul_inverse_cancel _ (hH (α + 1 + θ) k), mul_one]
      _ = (Ring.inverse (H (α + 1) k) * H (α + 1 + θ) k) *
            (Ring.inverse (H (α + θ + 1) k) * H (α + θ) (k + 1)) := by
            simp only [hShift, Matrix.mul_assoc]
  rw [isHungryTodaII_def, isNoncommTauFunction_def]
  refine ⟨fun ⟨h0, hdiag, _⟩ ↦ ⟨fun α ↦ ?_, fun α n ↦ ?_⟩,
    fun ⟨ht0, htn⟩ ↦ ⟨fun α ↦ ?_, fun α n ↦ ?_, hMult⟩⟩
  · have h := congrArg (H (α + 1) 0 * ·) (congrArg Matrix.transpose (h0 α))
    have hShift : α + 1 + θ = α + θ + 1 := by ring
    simp only [transpose_add, transpose_christoffelQ, transpose_geronimusE, mul_add,
      ← Matrix.mul_assoc, Ring.mul_inverse_cancel _ (hH (α + 1) 0), one_mul, zero_add, hShift] at h
    exact eq_sub_of_add_eq' h.symm
  · have h := congrArg (H (α + 1) (n + 1) * ·) (congrArg Matrix.transpose (hdiag α n))
    have hShift : α + 1 + θ = α + θ + 1 := by ring
    simp only [transpose_add, transpose_christoffelQ, transpose_geronimusE, hShift, mul_add,
      ← Matrix.mul_assoc, Ring.mul_inverse_cancel _ (hH (α + 1) (n + 1)), one_mul] at h
    rw [mul_sub, sub_mul]
    have h0 := sub_eq_zero.mpr h.symm
    exact sub_eq_zero.mp (by rw [← h0]; abel)
  · apply transpose_injective
    have h := congrArg (Ring.inverse (H (α + 1) 0) * ·) (ht0 α)
    have hShift : α + θ + 1 = α + 1 + θ := by ring
    simp only [mul_sub, ← Matrix.mul_assoc, Ring.inverse_mul_cancel _ (hH (α + 1) 0), one_mul,
      hShift] at h
    simp only [transpose_add, transpose_christoffelQ, transpose_geronimusE, zero_add]
    have h0 := sub_eq_zero.mpr h.symm
    exact sub_eq_zero.mp (by rw [← h0]; abel)
  · apply transpose_injective
    have h := congrArg (Ring.inverse (H (α + 1) (n + 1)) * ·) (htn α n)
    have hShift : α + θ + 1 = α + 1 + θ := by ring
    simp only [mul_add, mul_sub, sub_mul, ← Matrix.mul_assoc,
      Ring.inverse_mul_cancel _ (hH (α + 1) (n + 1)), one_mul, hShift] at h
    simp only [transpose_add, transpose_christoffelQ, transpose_geronimusE, hShift]
    have h0 := sub_eq_zero.mpr h.symm
    exact sub_eq_zero.mp (by rw [← h0]; abel)

/-- Realization of `IsNoncommTauFunction`, `IsHungryTodaI`, and `IsHungryTodaII` from any
monic `θ`-biorthogonal family `{P_n^(α), Q_n^(α), H_n^(α)}`. -/
theorem isHungryToda_of_isThetaBiorthogonal [NeZero p] {W : ℝ → Matrix (Fin p) (Fin p) ℝ}
    (hW : HasIntegrableZMoments W) (θ : ℕ)
    {P Q : ℤ → ℕ → (Matrix (Fin p) (Fin p) ℝ)[X]} {H : ℤ → ℕ → Matrix (Fin p) (Fin p) ℝ}
    (hPQ : ∀ α, IsThetaBiorthogonal (adjacentWeight W α) θ (P α) (Q α) (H α))
    (hPmon : ∀ α n, (P α n).Monic) (hQmon : ∀ α n, (Q α n).Monic) :
    IsHungryTodaI (θ : ℤ) (christoffelOmega H) (geronimusEps (θ : ℤ) H) ∧
      IsHungryTodaII (θ : ℤ) (christoffelQ (θ : ℤ) H) (geronimusE H) ∧
      IsNoncommTauFunction (θ : ℤ) H := by
  have hPdeg : ∀ β k, (P β k).natDegree = k := fun β k ↦
    Polynomial.natDegree_eq_of_degree_eq_some ((hPQ β).1 k).1
  have hH : ∀ α n, IsUnit (H α n) := fun α n ↦ (hPQ α).2.1 n
  have hMult : ∀ (α : ℤ) (k : ℕ),
      christoffelOmega H α (k + 1) * geronimusEps (θ : ℤ) H α k =
        geronimusEps (θ : ℤ) H (α + 1) k * christoffelOmega H (α + (θ : ℤ)) k := by
    intro α k
    have hShift : α + 1 + (θ : ℤ) = α + (θ : ℤ) + 1 := by ring
    calc
      christoffelOmega H α (k + 1) * geronimusEps (θ : ℤ) H α k
          = H (α + 1) (k + 1) * (Ring.inverse (H α (k + 1)) * H α (k + 1)) *
              Ring.inverse (H (α + (θ : ℤ)) k) := by
            simp only [christoffelOmega_def, geronimusEps_def, Matrix.mul_assoc]
      _ = H (α + 1) (k + 1) * Ring.inverse (H (α + (θ : ℤ)) k) := by
            rw [Ring.inverse_mul_cancel _ (hH α (k + 1)), mul_one]
      _ = H (α + 1) (k + 1) *
            (Ring.inverse (H (α + (θ : ℤ) + 1) k) * H (α + (θ : ℤ) + 1) k) *
            Ring.inverse (H (α + (θ : ℤ)) k) := by
            rw [Ring.inverse_mul_cancel _ (hH (α + (θ : ℤ) + 1) k), mul_one]
      _ = geronimusEps (θ : ℤ) H (α + 1) k * christoffelOmega H (α + (θ : ℤ)) k := by
            simp only [geronimusEps_def, christoffelOmega_def, hShift, Matrix.mul_assoc]
  have hTodaI : IsHungryTodaI (θ : ℤ) (christoffelOmega H) (geronimusEps (θ : ℤ) H) := by
    refine ⟨fun α ↦ ?_, fun α n ↦ ?_, hMult⟩
    · have h1 := christoffel_P hW θ hPQ hPmon hQmon (α + (θ : ℤ)) 0
      have h2 := geronimus_P_zero θ hPQ hPmon (α + 1)
      have h3 := christoffel_P hW θ hPQ hPmon hQmon α 0
      have h4 := geronimus_P_succ hW θ hPQ hPmon hQmon α 0
      have hShift : α + 1 + (θ : ℤ) = α + (θ : ℤ) + 1 := by ring
      rw [hShift] at h2
      rw [← h2, h3, h4, geronimus_P_zero θ hPQ hPmon α] at h1
      have hdiff : C (christoffelOmega H (α + (θ : ℤ)) 0 -
          (christoffelOmega H α 0 + geronimusEps (θ : ℤ) H α 0)) * P (α + (θ : ℤ)) 0 = 0 := by
        rw [map_sub, map_add, sub_mul, add_mul]
        have h0 := sub_eq_zero.mpr h1.symm
        exact sub_eq_zero.mpr (sub_eq_zero.mp (by rw [← h0]; abel))
      rw [monic_natDegree_zero_eq_one _ (hPmon (α + (θ : ℤ)) 0) (hPdeg (α + (θ : ℤ)) 0),
        mul_one, C_eq_zero] at hdiff
      exact sub_eq_zero.mp hdiff
    · have h1 := christoffel_P hW θ hPQ hPmon hQmon (α + (θ : ℤ)) (n + 1)
      have h2 := geronimus_P_succ hW θ hPQ hPmon hQmon (α + 1) n
      have h3 := christoffel_P hW θ hPQ hPmon hQmon α (n + 1)
      have h4 := geronimus_P_succ hW θ hPQ hPmon hQmon α (n + 1)
      have h5 := geronimus_P_succ hW θ hPQ hPmon hQmon α n
      have hShift : α + 1 + (θ : ℤ) = α + (θ : ℤ) + 1 := by ring
      rw [hShift] at h2
      have h2sub : P (α + (θ : ℤ) + 1) (n + 1) =
          P (α + 1) (n + 1) - C (geronimusEps (θ : ℤ) H (α + 1) n) * P (α + (θ : ℤ) + 1) n :=
        eq_sub_of_add_eq h2.symm
      rw [h2sub, mul_sub, h3, h4, h5] at h1
      have hDeg0 : (P (α + (θ : ℤ)) n).coeff (n + 1) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by rw [hPdeg (α + (θ : ℤ)) n]; omega)
      have hLead1 : (P (α + (θ : ℤ)) (n + 1)).coeff (n + 1) = 1 := by
        have := (hPmon (α + (θ : ℤ)) (n + 1)).leadingCoeff
        rwa [Polynomial.leadingCoeff, hPdeg (α + (θ : ℤ)) (n + 1)] at this
      have hXLead : (X * P (α + (θ : ℤ) + 1) n).coeff (n + 1) = 1 := by
        rw [Polynomial.coeff_X_mul]
        have := (hPmon (α + (θ : ℤ) + 1) n).leadingCoeff
        rwa [Polynomial.leadingCoeff, hPdeg (α + (θ : ℤ) + 1) n] at this
      have hXC : (X * (C (geronimusEps (θ : ℤ) H (α + 1) n) * P (α + (θ : ℤ) + 1) n)).coeff
          (n + 1) = geronimusEps (θ : ℤ) H (α + 1) n := by
        rw [← mul_assoc, X_mul_C, mul_assoc, coeff_C_mul, hXLead, mul_one]
      have hCoeff' := congrArg (fun f : (Matrix (Fin p) (Fin p) ℝ)[X] ↦ f.coeff (n + 1)) h1
      simp only [coeff_sub, coeff_add, coeff_C_mul, hDeg0, hLead1, hXC, mul_zero,
        mul_one, add_zero] at hCoeff'
      have h0 := sub_eq_zero.mpr hCoeff'.symm
      exact sub_eq_zero.mp (by rw [← h0]; abel)
  have hTau := (isHungryTodaI_iff_isNoncommTauFunction (θ : ℤ) H hH).mp hTodaI
  exact ⟨hTodaI, (isHungryTodaII_iff_isNoncommTauFunction (θ : ℤ) H hH).mpr hTau, hTau⟩

end TodaIITau

end Papers.arxiv_2404_13492
