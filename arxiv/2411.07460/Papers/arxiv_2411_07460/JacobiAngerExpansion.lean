module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Won-Kwang Park, "Application of MUSIC
   algorithm in real-world microwave imaging of unknown anomalies from scattering matrix",
   arXiv:2411.07460, https://arxiv.org/abs/2411.07460v1, DOI:
   https://doi.org/10.1016/j.ymssp.2020.107501. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2411_07460.ForwardScattering
public import Papers.arxiv_2411_07460.SubspaceMusic

/-!
# Jacobi–Anger Expansion and Asymptotic Structure of Zero-Diagonal MUSIC Imaging

This module connects the two-dimensional cylindrical dipole forward-scattering model of
`Papers.arxiv_2411_07460.ForwardScattering` with the subspace MUSIC and zero-diagonal singular
value theory of `Papers.arxiv_2411_07460.SubspaceMusic`, and establishes the exact Jacobi–Anger
Bessel-series expansion and inner-product / noise-projection identities governing single-anomaly
imaging without diagonal scattering-matrix elements (all declarations reside in
`namespace Papers.arxiv_2411_07460`):

1. **Concrete 2D Hankel illuminating vectors, normalized test vectors, and scattering matrices**:
   the `N`-antenna Hankel illuminating vector `illuminatingVec`, unit-normalized test vector
   `normalizedTestVec`, concrete MUSIC imaging functional `traditionalMusicImaging` with universal
   lower bound `≥ 1`, single-anomaly rank-one Born matrix `smallAnomalyScatteringMatrix`, and its
   zero-diagonal truncation `diagMissingScatteringMatrix`.
2. **Circular antenna array geometry, polar displacement angle, and plane-wave steering vectors**:
   planar unit direction `unitDir2D`, circular array coordinates `circularAntenna`, polar
   displacement angle `dispAngle` satisfying
   `r - rStar = ‖r - rStar‖ • unitDir2D (dispAngle r rStar)` unconditionally (including at
   `r = rStar`), far-field plane-wave phase `planeWavePhase`, and normalized far-field steering
   vector `asympSteeringVec`.
3. **Jacobi–Anger nonzero-mode series, residual `imagingResidualE`, and exact radicand identities**:
   individual integer-order modes `jacobiAngerMode` and `conjJacobiAngerMode`, unconditional `ℓ¹`
   summability on `ℤ`, nonzero-mode residual `jacobiAngerResidual`, exact cosine Jacobi–Anger
   expansion `hasSum_jacobiAnger_cos` and zero-mode splittings, the imaging residual
   `imagingResidualE` and asymptotic radicand `asympImagingRadicand`, exact inner-product and
   noise-projection identities `norm_sq_inner_asympSteeringVec_eq` and
   `norm_sq_noiseProj_asympSteeringVec_eq`, universal bounds
   `0 ≤ asympImagingRadicand k θ r rStar ≤ 1`, and the repaired cross-term and quadratic-term
   identities of the hollow-surrogate derivation.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2411_07460`:

* `illuminatingVec`, `normalizedTestVec`, `traditionalMusicImaging`,
  `smallAnomalyScatteringMatrix`, `diagMissingScatteringMatrix`: 2D Hankel illuminating and test
  vectors, MUSIC imaging functional, and full vs. zero-diagonal small-anomaly scattering matrices.
* `unitDir2D`, `circularAntenna`, `dispAngle`, `sub_eq_norm_smul_unitDir2D_dispAngle`,
  `planeWavePhase`, `asympSteeringVec`, `inner_asympSteeringVec_eq`: circular antenna geometry,
  unconditional polar displacement decomposition, and far-field plane-wave steering vectors.
* `jacobiAngerMode`, `conjJacobiAngerMode`, `summable_norm_jacobiAngerMode`,
  `jacobiAngerResidual`, `hasSum_jacobiAnger_cos`,
  `exp_I_mul_cos_eq_besselJ_zero_add_jacobiAngerResidual`: Jacobi–Anger cosine series and
  nonzero-mode residual.
* `imagingResidualE`, `asympImagingRadicand`, `norm_sq_inner_asympSteeringVec_eq`,
  `norm_sq_noiseProj_asympSteeringVec_eq`, `asympImagingRadicand_nonneg`,
  `asympImagingRadicand_le_one`, `asympImagingRadicand_eq_one_sub_norm_sum_sq`: exact Bessel-series
  decomposition and `[0, 1]` bounds of the asymptotic noise-subspace projection norm squared.
* `appendixPhi1`, `appendixPhi2`, `sum_appendixPhi1_add_star_div_eq`,
  `sum_appendixPhi2_mul_star_div_sq_eq`, `appendix_radicand_combination_eq`,
  `inv_norm_one_sub_hollowSurrogateMatrix_asympSteeringVec_eq`: repaired hollow-surrogate
  cross-term and quadratic-term identities yielding the `(N - 1) / N` imaging formula.

## Source correspondence

* Section 2.2–2.3 of
  `arXiv:2411.07460v1`: `illuminatingVec`, `normalizedTestVec`, `traditionalMusicImaging`,
  `one_le_traditionalMusicImaging`, `smallAnomalyScatteringMatrix`, and
  `diagMissingScatteringMatrix`.
* Section 3 of `arXiv:2411.07460v1`: `unitDir2D`, `circularAntenna`,
  `dispAngle`, `imagingResidualE`, `imagingResidualE_self`, `asympImagingRadicand`,
  `asympImagingRadicand_self`, `asympImagingRadicand_nonneg`, and
  `inv_norm_one_sub_hollowSurrogateMatrix_asympSteeringVec_eq`.
* Appendix A of
  `arXiv:2411.07460v1`: `planeWavePhase`, `asympSteeringVec`, `inner_asympSteeringVec_eq`,
  `hasSum_jacobiAnger_cos`, `exp_I_mul_cos_eq_besselJ_zero_add_jacobiAngerResidual`,
  `exp_neg_I_mul_cos_eq_besselJ_zero_add_star_jacobiAngerResidual`,
  `norm_sq_inner_asympSteeringVec_eq`, `norm_sq_noiseProj_asympSteeringVec_eq`,
  `sum_appendixPhi1_add_star_div_eq`, `sum_appendixPhi2_mul_star_div_sq_eq`, and
  `appendix_radicand_combination_eq`.

## Formalization Notes

* **Nonzero-integer index set notation**: Section 3 writes
  `\mathbb{Z}^* = \mathbb{Z} \cup \{+\infty, -\infty\} \setminus \{0\}` when indexing the doubly
  infinite nonzero integer Bessel modes `\nu \in \mathbb{Z}^*`; in standard mathematical usage the
  index domain is `{ν : ℤ // ν ≠ 0}`, on which `jacobiAngerMode` is unconditionally summable
  (`summable_jacobiAngerMode_nonzero`).
* **Polar angle sign in `ϑ_n · (r_⋆ - r)` and algebraic coefficients in `\label{term1}`, and the
  final Appendix A display**: Section 3 defines `φ_⋆` via
  `r - r_⋆ = ‖r - r_⋆‖ [cos φ_⋆, sin φ_⋆]^T`, so `ϑ_n · (r_⋆ - r) = -‖r_⋆ - r‖ cos(θ_n - φ_⋆)`
  (`inner_unitDir2D_rStar_sub_eq`) and `exp(i k ϑ_n · (r_⋆ - r)) = J_0(x) + conj(R_n)` rather than
  `J_0(x) + R_n` (`exp_neg_I_mul_cos_eq_besselJ_zero_add_star_jacobiAngerResidual`). Furthermore,
  in Appendix A, `\label{term1}` writes coefficient `1 / N` instead of `2 / N` on the quadratic
  residual term, `\label{term2}` writes `N J_0(k ‖r_⋆ - r‖)` instead of `N J_0(k ‖r_⋆ - r‖)^2`,
  and the penultimate display writes `+ 2 J_0 Re(...) + (1 / N) Re(...)` in place of `-`. The
  repaired identities `sum_appendixPhi1_add_star_div_eq`, `sum_appendixPhi2_mul_star_div_sq_eq`,
  and `appendix_radicand_combination_eq` restore `2 / N` and `N J_0^2`, confirming that their
  combination equals `N (1 - J_0(k ‖r_⋆ - r‖)^2 - N⁻¹ Re(E(r, r_⋆)))` as stated in
  `\label{StructureImagingFunction}`, and that `asympImagingRadicand k θ r rStar ≥ 0` holds
  unconditionally (`asympImagingRadicand_nonneg`).
-/

public section

namespace Papers.arxiv_2411_07460

open scoped InnerProductSpace Matrix Real Topology

/-! ### 1. Concrete 2D Hankel Illuminating Vector, Test Vector, and Scattering Matrices -/

section ConcreteHankelMusic

/-- Concrete two-dimensional `N`-antenna illuminating vector
`W(r) = [E_inc^(z)(a_1, r), …, E_inc^(z)(a_N, r)]^T` in `EuclideanSpace ℂ (Fin N)`. -/
noncomputable def illuminatingVec {N : ℕ} (k : ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (r : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 (fun n ↦ incidentField2D k (a n) r)

/-- Definitional unfolding of `illuminatingVec`. -/
theorem illuminatingVec_def {N : ℕ} (k : ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (r : EuclideanSpace ℝ (Fin 2)) :
    illuminatingVec k a r = WithLp.toLp 2 (fun n ↦ incidentField2D k (a n) r) := by
  rfl

@[simp, grind =]
theorem illuminatingVec_apply {N : ℕ} (k : ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (r : EuclideanSpace ℝ (Fin 2)) (n : Fin N) :
    illuminatingVec k a r n = incidentField2D k (a n) r := by
  rfl

/-- For `0 < k`, `illuminatingVec k a r` is nonzero whenever `r` differs from at least one antenna
position `a n`. -/
theorem illuminatingVec_ne_zero_of_exists {N : ℕ} {k : ℝ} (hk : 0 < k)
    {a : Fin N → EuclideanSpace ℝ (Fin 2)} {r : EuclideanSpace ℝ (Fin 2)}
    (hr : ∃ n : Fin N, r ≠ a n) :
    illuminatingVec k a r ≠ 0 := by
  rcases hr with ⟨n, hn⟩
  intro h0
  have hn0 : illuminatingVec k a r n = 0 := by rw [h0]; rfl
  rw [illuminatingVec_apply] at hn0
  exact incidentField2D_ne_zero hk hn.symm hn0

/-- For `0 < k`, a nonempty antenna array `[NeZero N]`, and any point `r` distinct from all
antennas `a n`, `illuminatingVec k a r` is nonzero. -/
theorem illuminatingVec_ne_zero {N : ℕ} [NeZero N] {k : ℝ} (hk : 0 < k)
    {a : Fin N → EuclideanSpace ℝ (Fin 2)} {r : EuclideanSpace ℝ (Fin 2)}
    (hr : ∀ n : Fin N, r ≠ a n) :
    illuminatingVec k a r ≠ 0 :=
  illuminatingVec_ne_zero_of_exists hk ⟨0, hr 0⟩

/-- Unit-normalized two-dimensional test vector `f(r) = W(r) / ‖W(r)‖` in
`EuclideanSpace ℂ (Fin N)`. -/
noncomputable def normalizedTestVec {N : ℕ} (k : ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (r : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin N) :=
  normalizeVec (illuminatingVec k a r)

/-- Definitional unfolding of `normalizedTestVec`. -/
theorem normalizedTestVec_def {N : ℕ} (k : ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (r : EuclideanSpace ℝ (Fin 2)) :
    normalizedTestVec k a r = normalizeVec (illuminatingVec k a r) := by
  rfl

/-- For `0 < k` and `∃ n, r ≠ a n`, the normalized test vector `normalizedTestVec k a r` has unit
Euclidean norm. -/
theorem norm_normalizedTestVec {N : ℕ} {k : ℝ} (hk : 0 < k)
    {a : Fin N → EuclideanSpace ℝ (Fin 2)} {r : EuclideanSpace ℝ (Fin 2)}
    (hr : ∃ n : Fin N, r ≠ a n) :
    ‖normalizedTestVec k a r‖ = 1 := by
  rw [normalizedTestVec_def]
  exact norm_normalizeVec (illuminatingVec_ne_zero_of_exists hk hr)

/-- Concrete two-dimensional MUSIC imaging functional
`r ↦ ‖noiseProj U (normalizedTestVec k a r)‖⁻¹` associated with signal basis vectors `U` and
antenna positions `a`. -/
noncomputable def traditionalMusicImaging {N M : ℕ}
    (U : Fin M → EuclideanSpace ℂ (Fin N)) (k : ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (r : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  musicFunctional U (illuminatingVec k a r)

/-- Definitional unfolding of `traditionalMusicImaging`. -/
theorem traditionalMusicImaging_def {N M : ℕ}
    (U : Fin M → EuclideanSpace ℂ (Fin N)) (k : ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (r : EuclideanSpace ℝ (Fin 2)) :
    traditionalMusicImaging U k a r = musicFunctional U (illuminatingVec k a r) := by
  rfl

/-- Representation of `traditionalMusicImaging` directly in terms of `normalizedTestVec`. -/
theorem traditionalMusicImaging_eq_inv_norm {N M : ℕ}
    (U : Fin M → EuclideanSpace ℂ (Fin N)) (k : ℝ)
    (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (r : EuclideanSpace ℝ (Fin 2)) :
    traditionalMusicImaging U k a r = (‖noiseProj U (normalizedTestVec k a r)‖)⁻¹ := by
  rw [traditionalMusicImaging_def, musicFunctional_def, normalizedTestVec_def]

/-- Whenever `U` is orthonormal and `0 < ‖noiseProj U (normalizedTestVec k a r)‖`, the normalized
2D MUSIC imaging functional satisfies `1 ≤ traditionalMusicImaging U k a r`. -/
theorem one_le_traditionalMusicImaging {N M : ℕ}
    {U : Fin M → EuclideanSpace ℂ (Fin N)} (hU : Orthonormal ℂ U) {k : ℝ}
    {a : Fin N → EuclideanSpace ℝ (Fin 2)} {r : EuclideanSpace ℝ (Fin 2)}
    (hpos : 0 < ‖noiseProj U (normalizedTestVec k a r)‖) :
    1 ≤ traditionalMusicImaging U k a r := by
  rw [traditionalMusicImaging_def]
  rw [normalizedTestVec_def] at hpos
  exact one_le_musicFunctional hU hpos

/-- Single-anomaly rank-one 2D Born scattering matrix with `(m, n)` entry
`η * E_inc^(z)(a_n, rStar) * E_inc^(z)(a_m, rStar)`. -/
noncomputable def smallAnomalyScatteringMatrix {N : ℕ} (k : ℝ) (η : ℂ)
    (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (rStar : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun m n ↦ η * incidentField2D k (a n) rStar * incidentField2D k (a m) rStar

/-- Definitional unfolding of `smallAnomalyScatteringMatrix`. -/
theorem smallAnomalyScatteringMatrix_def {N : ℕ} (k : ℝ) (η : ℂ)
    (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (rStar : EuclideanSpace ℝ (Fin 2)) :
    smallAnomalyScatteringMatrix k η a rStar =
      Matrix.of fun m n ↦
        η * incidentField2D k (a n) rStar * incidentField2D k (a m) rStar := by
  rfl

@[simp, grind =]
theorem smallAnomalyScatteringMatrix_apply {N : ℕ} (k : ℝ) (η : ℂ)
    (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (rStar : EuclideanSpace ℝ (Fin 2)) (m n : Fin N) :
    smallAnomalyScatteringMatrix k η a rStar m n =
      η * incidentField2D k (a n) rStar * incidentField2D k (a m) rStar := by
  rfl

/-- `smallAnomalyScatteringMatrix` coincides with the one-anomaly specialization of
`bornScatteringMatrix` generated by `illuminatingVec k a rStar`. -/
theorem smallAnomalyScatteringMatrix_eq_bornScatteringMatrix {N : ℕ} (k : ℝ) (η : ℂ)
    (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (rStar : EuclideanSpace ℝ (Fin 2)) :
    smallAnomalyScatteringMatrix k η a rStar =
      bornScatteringMatrix (fun _ : Fin 1 ↦ η) (fun _ ↦ illuminatingVec k a rStar) := by
  ext m n
  simp only [smallAnomalyScatteringMatrix_apply, bornScatteringMatrix_apply, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, illuminatingVec_apply]
  ring

/-- Bridge identifying `smallAnomalyScatteringMatrix` at the physical Born prefactor with the matrix
of `smallAnomalySParam2D` entries across the array `a`. -/
theorem smallAnomalyScatteringMatrix_eq_of_smallAnomalySParam2D {N : ℕ}
    (k angFreq μB εStar σStar εB σB : ℝ)
    (Γ : Set (EuclideanSpace ℝ (Fin 2)))
    (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (rStar : EuclideanSpace ℝ (Fin 2)) :
    smallAnomalyScatteringMatrix k
        ((Complex.I * (k : ℂ) ^ 2 * (MeasureTheory.volume.real Γ : ℂ) /
            (4 * (angFreq : ℂ) * (μB : ℂ))) *
          dielectricContrastValue εStar σStar εB σB angFreq)
        a rStar =
      Matrix.of fun m n ↦
        smallAnomalySParam2D k angFreq μB εStar σStar εB σB Γ rStar (a m) (a n) := by
  ext m n
  rw [smallAnomalyScatteringMatrix_apply, Matrix.of_apply, smallAnomalySParam2D_def]

/-- Zero-diagonal single-anomaly scattering matrix `D = zeroDiagMat K` obtained when monostatic
diagonal entries `S_scat(n, n)` are unmeasured and replaced by zero. -/
noncomputable def diagMissingScatteringMatrix {N : ℕ} (k : ℝ) (η : ℂ)
    (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (rStar : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin N) (Fin N) ℂ :=
  zeroDiagMat (smallAnomalyScatteringMatrix k η a rStar)

/-- Definitional unfolding of `diagMissingScatteringMatrix`. -/
theorem diagMissingScatteringMatrix_def {N : ℕ} (k : ℝ) (η : ℂ)
    (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (rStar : EuclideanSpace ℝ (Fin 2)) :
    diagMissingScatteringMatrix k η a rStar =
      zeroDiagMat (smallAnomalyScatteringMatrix k η a rStar) := by
  rfl

@[simp, grind =]
theorem diagMissingScatteringMatrix_apply {N : ℕ} (k : ℝ) (η : ℂ)
    (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (rStar : EuclideanSpace ℝ (Fin 2)) (m n : Fin N) :
    diagMissingScatteringMatrix k η a rStar m n =
      if m = n then 0
      else η * incidentField2D k (a n) rStar * incidentField2D k (a m) rStar := by
  rw [diagMissingScatteringMatrix_def, zeroDiagMat_apply, smallAnomalyScatteringMatrix_apply]

@[simp]
theorem diagMissingScatteringMatrix_diag {N : ℕ} (k : ℝ) (η : ℂ)
    (a : Fin N → EuclideanSpace ℝ (Fin 2))
    (rStar : EuclideanSpace ℝ (Fin 2)) :
    (diagMissingScatteringMatrix k η a rStar).diag = 0 := by
  rw [diagMissingScatteringMatrix_def, zeroDiagMat_diag]

end ConcreteHankelMusic

/-! ### 2. Circular Antenna Geometry, Polar Displacement Angle, and Asymptotic Steering Vector -/

section CircularGeometryAndSteering

/-- Planar unit direction vector `[cos θ, sin θ]^T` in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitDir2D (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]

/-- Definitional unfolding of `unitDir2D`. -/
theorem unitDir2D_def (θ : ℝ) :
    unitDir2D θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by
  rfl

@[simp, grind =]
theorem unitDir2D_zero (θ : ℝ) : unitDir2D θ 0 = Real.cos θ := by
  rfl

@[simp, grind =]
theorem unitDir2D_one (θ : ℝ) : unitDir2D θ 1 = Real.sin θ := by
  rfl

@[simp, grind =]
theorem norm_unitDir2D (θ : ℝ) : ‖unitDir2D θ‖ = 1 := by
  have hsq : ‖unitDir2D θ‖ ^ 2 = 1 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [Real.cos_sq_add_sin_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp hsq

/-- `unitDir2D θ` is never the zero vector. -/
theorem unitDir2D_ne_zero (θ : ℝ) : unitDir2D θ ≠ 0 := by
  intro h
  have h1 : ‖unitDir2D θ‖ = 1 := norm_unitDir2D θ
  rw [h, norm_zero] at h1
  exact zero_ne_one h1

/-- Inner product identity `⟪unitDir2D θ, unitDir2D φ⟫_ℝ = cos(θ - φ)`. -/
theorem inner_unitDir2D_unitDir2D (θ φ : ℝ) :
    ⟪unitDir2D θ, unitDir2D φ⟫_ℝ = Real.cos (θ - φ) := by
  rw [PiLp.inner_apply, Fin.sum_univ_two, Real.cos_sub]
  simp only [unitDir2D_zero, unitDir2D_one, RCLike.inner_apply, conj_trivial]
  ring

/-- Shifting the angle by `π` negates `unitDir2D`. -/
theorem unitDir2D_add_pi (θ : ℝ) : unitDir2D (θ + Real.pi) = -unitDir2D θ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_pi, Real.sin_add_pi]

/-- `unitDir2D` is `2π`-periodic. -/
theorem unitDir2D_add_two_pi (θ : ℝ) : unitDir2D (θ + 2 * Real.pi) = unitDir2D θ := by
  ext i
  fin_cases i <;> simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- Position `R • unitDir2D θ` of an antenna at radius `R` and angle `θ` on a circular array. -/
noncomputable def circularAntenna (R θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  R • unitDir2D θ

/-- Definitional unfolding of `circularAntenna`. -/
theorem circularAntenna_def (R θ : ℝ) :
    circularAntenna R θ = R • unitDir2D θ := by
  rfl

@[simp, grind =]
theorem circularAntenna_zero (R θ : ℝ) :
    circularAntenna R θ 0 = R * Real.cos θ := by
  simp [circularAntenna_def]

@[simp, grind =]
theorem circularAntenna_one (R θ : ℝ) :
    circularAntenna R θ 1 = R * Real.sin θ := by
  simp [circularAntenna_def]

@[simp]
theorem norm_circularAntenna_of_nonneg {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    ‖circularAntenna R θ‖ = R := by
  rw [circularAntenna_def, norm_smul, Real.norm_eq_abs, abs_of_nonneg hR, norm_unitDir2D, mul_one]

/-- Normalizing `circularAntenna R θ` for `0 < R` recovers `unitDir2D θ`. -/
theorem norm_inv_smul_circularAntenna {R : ℝ} (hR : 0 < R) (θ : ℝ) :
    ‖circularAntenna R θ‖⁻¹ • circularAntenna R θ = unitDir2D θ := by
  rw [norm_circularAntenna_of_nonneg hR.le, circularAntenna_def, smul_smul,
    inv_mul_cancel₀ hR.ne', one_smul]

/-- Polar angle `φ_⋆ ∈ (-π, π]` of the planar displacement vector `r - rStar`, defined via
`Complex.arg ((r_0 - rStar_0) + i (r_1 - rStar_1))` (evaluating to `0` at `r = rStar`). -/
noncomputable def dispAngle (r rStar : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Complex.arg (((r 0 - rStar 0 : ℝ) : ℂ) + Complex.I * ((r 1 - rStar 1 : ℝ) : ℂ))

/-- Definitional unfolding of `dispAngle`. -/
theorem dispAngle_def (r rStar : EuclideanSpace ℝ (Fin 2)) :
    dispAngle r rStar =
      Complex.arg (((r 0 - rStar 0 : ℝ) : ℂ) + Complex.I * ((r 1 - rStar 1 : ℝ) : ℂ)) := by
  rfl

@[simp, grind =]
theorem dispAngle_self (r : EuclideanSpace ℝ (Fin 2)) : dispAngle r r = 0 := by
  simp [dispAngle_def]

private theorem norm_dispComplex_eq (r rStar : EuclideanSpace ℝ (Fin 2)) :
    ‖(((r 0 - rStar 0 : ℝ) : ℂ) + Complex.I * ((r 1 - rStar 1 : ℝ) : ℂ))‖ = ‖r - rStar‖ := by
  set z : ℂ := ((r 0 - rStar 0 : ℝ) : ℂ) + Complex.I * ((r 1 - rStar 1 : ℝ) : ℂ)
  have hz_re : z.re = r 0 - rStar 0 := by simp [z]
  have hz_im : z.im = r 1 - rStar 1 := by simp [z]
  have hsq : ‖z‖ ^ 2 = ‖r - rStar‖ ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hz_re, hz_im,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Unconditional polar decomposition `r - rStar = ‖r - rStar‖ • unitDir2D (dispAngle r rStar)`,
valid for all `r, rStar ∈ ℝ^2` including `r = rStar`. -/
theorem sub_eq_norm_smul_unitDir2D_dispAngle (r rStar : EuclideanSpace ℝ (Fin 2)) :
    r - rStar = ‖r - rStar‖ • unitDir2D (dispAngle r rStar) := by
  set z : ℂ := ((r 0 - rStar 0 : ℝ) : ℂ) + Complex.I * ((r 1 - rStar 1 : ℝ) : ℂ)
  have hnorm : ‖r - rStar‖ = ‖z‖ := (norm_dispComplex_eq r rStar).symm
  ext i
  fin_cases i
  · simp only [PiLp.sub_apply, Fin.zero_eta, PiLp.smul_apply, unitDir2D_zero, smul_eq_mul,
      dispAngle_def, hnorm]
    simp [z]
  · simp only [PiLp.sub_apply, Fin.mk_one, PiLp.smul_apply, unitDir2D_one, smul_eq_mul,
      dispAngle_def, hnorm]
    simp [z]

/-- Cosine projection `⟪unitDir2D θ, r - rStar⟫_ℝ = ‖r - rStar‖ * cos(θ - dispAngle r rStar)`
for all `r, rStar ∈ ℝ^2`. -/
theorem inner_unitDir2D_sub_eq (θ : ℝ) (r rStar : EuclideanSpace ℝ (Fin 2)) :
    ⟪unitDir2D θ, r - rStar⟫_ℝ = ‖r - rStar‖ * Real.cos (θ - dispAngle r rStar) := by
  conv_lhs => rw [sub_eq_norm_smul_unitDir2D_dispAngle r rStar]
  rw [inner_smul_right, inner_unitDir2D_unitDir2D]

/-- Reversed-displacement projection
`⟪unitDir2D θ, rStar - r⟫_ℝ = -‖rStar - r‖ * cos(θ - dispAngle r rStar)` for all
`r, rStar ∈ ℝ^2`. -/
theorem inner_unitDir2D_rStar_sub_eq (θ : ℝ) (r rStar : EuclideanSpace ℝ (Fin 2)) :
    ⟪unitDir2D θ, rStar - r⟫_ℝ = -‖rStar - r‖ * Real.cos (θ - dispAngle r rStar) := by
  conv_lhs => rw [← neg_sub r rStar]
  rw [inner_neg_right, inner_unitDir2D_sub_eq, norm_sub_rev r rStar, neg_mul]

/-- Far-field unit-modulus plane-wave phase `exp(-i k ⟪unitDir2D θ, r⟫_ℝ)`. -/
noncomputable def planeWavePhase (k θ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  Complex.exp (-Complex.I * ((k * ⟪unitDir2D θ, r⟫_ℝ : ℝ) : ℂ))

/-- Definitional unfolding of `planeWavePhase`. -/
theorem planeWavePhase_def (k θ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    planeWavePhase k θ r =
      Complex.exp (-Complex.I * ((k * ⟪unitDir2D θ, r⟫_ℝ : ℝ) : ℂ)) := by
  rfl

@[simp, grind =]
theorem norm_planeWavePhase (k θ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    ‖planeWavePhase k θ r‖ = 1 := by
  rw [planeWavePhase_def,
    show -Complex.I * ((k * ⟪unitDir2D θ, r⟫_ℝ : ℝ) : ℂ) =
      ((-(k * ⟪unitDir2D θ, r⟫_ℝ) : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I]

/-- `planeWavePhase k θ r` is always nonzero. -/
theorem planeWavePhase_ne_zero (k θ : ℝ) (r : EuclideanSpace ℝ (Fin 2)) :
    planeWavePhase k θ r ≠ 0 := by
  rw [planeWavePhase_def]
  exact Complex.exp_ne_zero _

/-- Conjugate phase product
`star (planeWavePhase k θ rStar) * planeWavePhase k θ r = exp(i k ⟪unitDir2D θ, rStar - r⟫_ℝ)`. -/
theorem star_planeWavePhase_mul_planeWavePhase (k θ : ℝ)
    (rStar r : EuclideanSpace ℝ (Fin 2)) :
    star (planeWavePhase k θ rStar) * planeWavePhase k θ r =
      Complex.exp (Complex.I * ((k * ⟪unitDir2D θ, rStar - r⟫_ℝ : ℝ) : ℂ)) := by
  rw [planeWavePhase_def, planeWavePhase_def, RCLike.star_def, ← Complex.exp_conj,
    ← Complex.exp_add]
  congr 1
  simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal, neg_neg, inner_sub_right]
  push_cast
  ring

/-- Normalized `N`-antenna far-field plane-wave steering vector
`(1 / √N) [e^{-i k ϑ_1 · r}, …, e^{-i k ϑ_N · r}]^T` in `EuclideanSpace ℂ (Fin N)`. -/
noncomputable def asympSteeringVec {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℂ (Fin N) :=
  unitPhaseSteeringVec (fun n ↦ planeWavePhase k (θ n) r)

/-- Definitional unfolding of `asympSteeringVec`. -/
theorem asympSteeringVec_def {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    asympSteeringVec k θ r = unitPhaseSteeringVec (fun n ↦ planeWavePhase k (θ n) r) := by
  rfl

@[simp, grind =]
theorem asympSteeringVec_apply {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) (n : Fin N) :
    asympSteeringVec k θ r n = ((Real.sqrt N : ℝ) : ℂ)⁻¹ * planeWavePhase k (θ n) r := by
  rw [asympSteeringVec_def, unitPhaseSteeringVec_apply]

@[simp]
theorem norm_asympSteeringVec {N : ℕ} (hN : 1 ≤ N) (k : ℝ) (θ : Fin N → ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    ‖asympSteeringVec k θ r‖ = 1 := by
  rw [asympSteeringVec_def]
  exact norm_unitPhaseSteeringVec hN fun n ↦ norm_planeWavePhase k (θ n) r

/-- Exact inner product of two asymptotic plane-wave steering vectors:
`⟪asympSteeringVec k θ rStar, asympSteeringVec k θ r⟫_ℂ` equals
`N⁻¹ ∑_n exp(i k ⟪unitDir2D (θ n), rStar - r⟫_ℝ)`. -/
theorem inner_asympSteeringVec_eq {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (rStar r : EuclideanSpace ℝ (Fin 2)) :
    ⟪asympSteeringVec k θ rStar, asympSteeringVec k θ r⟫_ℂ =
      ((N : ℂ))⁻¹ *
        ∑ n : Fin N, Complex.exp (Complex.I * ((k * ⟪unitDir2D (θ n), rStar - r⟫_ℝ : ℝ) : ℂ)) := by
  have hsqrt_sq : ((Real.sqrt N : ℝ) : ℂ)⁻¹ * ((Real.sqrt N : ℝ) : ℂ)⁻¹ = ((N : ℂ))⁻¹ := by
    rw [← mul_inv]
    congr 1
    exact_mod_cast Real.mul_self_sqrt (Nat.cast_nonneg N)
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [RCLike.inner_apply', asympSteeringVec_apply, asympSteeringVec_apply, map_mul, map_inv₀,
    Complex.conj_ofReal, ← RCLike.star_def]
  calc (((Real.sqrt N : ℝ) : ℂ)⁻¹ * star (planeWavePhase k (θ n) rStar)) *
        (((Real.sqrt N : ℝ) : ℂ)⁻¹ * planeWavePhase k (θ n) r)
      = (((Real.sqrt N : ℝ) : ℂ)⁻¹ * ((Real.sqrt N : ℝ) : ℂ)⁻¹) *
          (star (planeWavePhase k (θ n) rStar) * planeWavePhase k (θ n) r) := by ring
    _ = ((N : ℂ))⁻¹ *
          Complex.exp (Complex.I * ((k * ⟪unitDir2D (θ n), rStar - r⟫_ℝ : ℝ) : ℂ)) := by
        rw [hsqrt_sq, star_planeWavePhase_mul_planeWavePhase]

end CircularGeometryAndSteering

/-! ### 3. Jacobi–Anger Nonzero-Mode Series, `imagingResidualE`, and Exact Expansion Identities -/

section JacobiAngerAndResidual

/-- Integer-order Jacobi–Anger mode `i^ν J_ν(x) exp(i ν α)`. -/
noncomputable def jacobiAngerMode (ν : ℤ) (x α : ℝ) : ℂ :=
  Complex.I ^ ν * (Real.besselJ (ν : ℝ) x : ℂ) *
    Complex.exp (Complex.I * (ν : ℂ) * (α : ℂ))

/-- Definitional unfolding of `jacobiAngerMode`. -/
theorem jacobiAngerMode_def (ν : ℤ) (x α : ℝ) :
    jacobiAngerMode ν x α =
      Complex.I ^ ν * (Real.besselJ (ν : ℝ) x : ℂ) *
        Complex.exp (Complex.I * (ν : ℂ) * (α : ℂ)) := by
  rfl

/-- Conjugated integer-order Jacobi–Anger mode `(-i)^ν J_ν(x) exp(-i ν α)`. -/
noncomputable def conjJacobiAngerMode (ν : ℤ) (x α : ℝ) : ℂ :=
  (-Complex.I) ^ ν * (Real.besselJ (ν : ℝ) x : ℂ) *
    Complex.exp (-Complex.I * (ν : ℂ) * (α : ℂ))

/-- Definitional unfolding of `conjJacobiAngerMode`. -/
theorem conjJacobiAngerMode_def (ν : ℤ) (x α : ℝ) :
    conjJacobiAngerMode ν x α =
      (-Complex.I) ^ ν * (Real.besselJ (ν : ℝ) x : ℂ) *
        Complex.exp (-Complex.I * (ν : ℂ) * (α : ℂ)) := by
  rfl

@[simp, grind =]
theorem jacobiAngerMode_zero_order (x α : ℝ) :
    jacobiAngerMode 0 x α = (Real.besselJ 0 x : ℂ) := by
  simp [jacobiAngerMode_def]

@[simp, grind =]
theorem jacobiAngerMode_zero_arg {ν : ℤ} (hν : ν ≠ 0) (α : ℝ) :
    jacobiAngerMode ν 0 α = 0 := by
  have hν_real : (ν : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hν
  simp [jacobiAngerMode_def, hν_real]

/-- Complex conjugation maps `jacobiAngerMode ν x α` to `conjJacobiAngerMode ν x α`. -/
theorem star_jacobiAngerMode (ν : ℤ) (x α : ℝ) :
    star (jacobiAngerMode ν x α) = conjJacobiAngerMode ν x α := by
  rw [jacobiAngerMode_def, conjJacobiAngerMode_def, RCLike.star_def, map_mul, map_mul,
    map_zpow₀, Complex.conj_I, Complex.conj_ofReal, ← Complex.exp_conj]
  congr 1
  rw [map_mul, map_mul, Complex.conj_I, map_intCast, Complex.conj_ofReal]

@[simp, grind =]
theorem norm_jacobiAngerMode (ν : ℤ) (x α : ℝ) :
    ‖jacobiAngerMode ν x α‖ = |Real.besselJ (ν : ℝ) x| := by
  rw [jacobiAngerMode_def, norm_mul, norm_mul, norm_zpow, Complex.norm_I, one_zpow, one_mul,
    Complex.norm_real, Real.norm_eq_abs,
    show Complex.I * (ν : ℂ) * (α : ℂ) = (((ν : ℝ) * α : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

private theorem abs_besselJ_nat_le_pow_div_factorial (m : ℕ) (x : ℝ) :
    |Real.besselJ (m : ℝ) x| ≤ (|x| / 2) ^ m / m.factorial := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    · simp [hm.ne']
  · have hx_pos : 0 < |x| := abs_pos.mpr hx0
    have habs : |Real.besselJ (m : ℝ) x| = |Real.besselJ (m : ℝ) (|x|)| := by
      rcases le_or_gt 0 x with hx | hx
      · rw [abs_of_nonneg hx]
      · rw [abs_of_neg hx, Real.besselJ_natCast_neg, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          one_mul]
    rw [habs]
    have hm_gt : (-1 : ℝ) / 2 < (m : ℝ) := by
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      linarith
    have hgam := Real.abs_besselJ_le_div_Gamma hm_gt hx_pos
    rwa [Real.rpow_natCast, Real.Gamma_nat_eq_factorial] at hgam

/-- Unconditional `ℓ¹` summability of `jacobiAngerMode ν x α` over `ν : ℤ`. -/
theorem summable_norm_jacobiAngerMode (x α : ℝ) :
    Summable (fun ν : ℤ ↦ ‖jacobiAngerMode ν x α‖) := by
  simp_rw [norm_jacobiAngerMode]
  have hnat : Summable (fun m : ℕ ↦ |Real.besselJ (m : ℝ) x|) :=
    Summable.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
      (fun m ↦ abs_besselJ_nat_le_pow_div_factorial m x)
      (Real.summable_pow_div_factorial (|x| / 2))
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨hnat, hnat.congr fun m ↦ ?_⟩
  rw [Real.besselJ_neg_int (m : ℤ) x, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul,
    Int.cast_natCast]

/-- Unconditional summability of `jacobiAngerMode ν x α` over `ν : ℤ`. -/
theorem summable_jacobiAngerMode (x α : ℝ) :
    Summable (fun ν : ℤ ↦ jacobiAngerMode ν x α) :=
  (summable_norm_jacobiAngerMode x α).of_norm

/-- Unconditional summability of `jacobiAngerMode` restricted to nonzero integer modes
`{ν : ℤ // ν ≠ 0}`. -/
theorem summable_jacobiAngerMode_nonzero (x α : ℝ) :
    Summable (fun ν : {ν : ℤ // ν ≠ 0} ↦ jacobiAngerMode ν.val x α) :=
  (summable_jacobiAngerMode x α).subtype _

/-- Nonzero-mode Jacobi–Anger series `R(x, α) = ∑_{ν ≠ 0} i^ν J_ν(x) exp(i ν α)`. -/
noncomputable def jacobiAngerResidual (x α : ℝ) : ℂ :=
  ∑' ν : {ν : ℤ // ν ≠ 0}, jacobiAngerMode ν.val x α

/-- Definitional unfolding of `jacobiAngerResidual`. -/
theorem jacobiAngerResidual_def (x α : ℝ) :
    jacobiAngerResidual x α = ∑' ν : {ν : ℤ // ν ≠ 0}, jacobiAngerMode ν.val x α := by
  rfl

@[simp, grind =]
theorem jacobiAngerResidual_zero_left (α : ℝ) :
    jacobiAngerResidual 0 α = 0 := by
  have hzero (ν : {ν : ℤ // ν ≠ 0}) : jacobiAngerMode ν.val 0 α = 0 :=
    jacobiAngerMode_zero_arg ν.property α
  simp [jacobiAngerResidual_def, hzero]

/-- Complex conjugation of `jacobiAngerResidual` acts termwise on the nonzero modes. -/
theorem star_jacobiAngerResidual (x α : ℝ) :
    star (jacobiAngerResidual x α) =
      ∑' ν : {ν : ℤ // ν ≠ 0}, conjJacobiAngerMode ν.val x α := by
  rw [jacobiAngerResidual_def, RCLike.star_def, Complex.conj_tsum]
  refine tsum_congr fun ν ↦ ?_
  rw [← RCLike.star_def, star_jacobiAngerMode]

/-- **Cosine Jacobi–Anger expansion**: `∑_{ν ∈ ℤ} i^ν J_ν(x) exp(i ν α) = exp(i x cos α)`. -/
theorem hasSum_jacobiAnger_cos (x α : ℝ) :
    HasSum (fun ν : ℤ ↦ jacobiAngerMode ν x α)
      (Complex.exp (Complex.I * ((x * Real.cos α : ℝ) : ℂ))) := by
  have hpi2 : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I]
    have harg : ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) := rfl
    rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]
    simp
  have hexp (ν : ℤ) :
      Complex.exp (Complex.I * (ν : ℂ) * ((α + Real.pi / 2 : ℝ) : ℂ)) =
        Complex.I ^ ν * Complex.exp (Complex.I * (ν : ℂ) * (α : ℂ)) := by
    have hsplit :
        Complex.I * (ν : ℂ) * ((α + Real.pi / 2 : ℝ) : ℂ) =
          (ν : ℂ) * (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) +
            Complex.I * (ν : ℂ) * (α : ℂ) := by
      push_cast; ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul, hpi2]
  have hja := Complex.hasSum_jacobiAnger (x : ℂ) (α + Real.pi / 2)
  rw [Real.sin_add_pi_div_two,
    show Complex.I * (x : ℂ) * (Real.cos α : ℂ) =
      Complex.I * ((x * Real.cos α : ℝ) : ℂ) by push_cast; ring] at hja
  refine hja.congr_fun fun ν ↦ ?_
  rw [← Real.ofReal_besselJ_intCast ν x, hexp ν, jacobiAngerMode_def]
  ring

private def optionNonzeroIntEquiv : Option {ν : ℤ // ν ≠ 0} ≃ ℤ where
  toFun
    | none => 0
    | some ν => ν.val
  invFun ν := if h : ν = 0 then none else some ⟨ν, h⟩
  left_inv
    | none => by simp
    | some ⟨ν, hν⟩ => by simp [hν]
  right_inv ν := by by_cases h : ν = 0 <;> simp [h]

/-- Zero-mode splitting of the cosine Jacobi–Anger expansion:
`exp(i x cos α) = J_0(x) + jacobiAngerResidual x α`. -/
theorem exp_I_mul_cos_eq_besselJ_zero_add_jacobiAngerResidual (x α : ℝ) :
    Complex.exp (Complex.I * ((x * Real.cos α : ℝ) : ℂ)) =
      (Real.besselJ 0 x : ℂ) + jacobiAngerResidual x α := by
  let g1 : Option {ν : ℤ // ν ≠ 0} → ℂ :=
    fun o ↦ if o = none then (Real.besselJ 0 x : ℂ) else 0
  let g2 : Option {ν : ℤ // ν ≠ 0} → ℂ :=
    fun o ↦ Option.elim o 0 (fun ν ↦ jacobiAngerMode ν.val x α)
  have hg1 : HasSum g1 (Real.besselJ 0 x : ℂ) := hasSum_ite_eq none (Real.besselJ 0 x : ℂ)
  have hg2 : HasSum g2 (jacobiAngerResidual x α) := by
    refine ((Option.some_injective {ν : ℤ // ν ≠ 0}).hasSum_iff ?_).mp ?_
    · rintro (_ | ν) hmem
      · rfl
      · exact False.elim (hmem ⟨ν, rfl⟩)
    · rw [jacobiAngerResidual_def]
      exact (summable_jacobiAngerMode_nonzero x α).hasSum
  have hopt : HasSum (fun o ↦ jacobiAngerMode (optionNonzeroIntEquiv o) x α)
      ((Real.besselJ 0 x : ℂ) + jacobiAngerResidual x α) := by
    refine (hg1.add hg2).congr_fun ?_
    rintro (_ | ν) <;> simp [g1, g2, optionNonzeroIntEquiv]
  exact (hasSum_jacobiAnger_cos x α).unique (optionNonzeroIntEquiv.hasSum_iff.mp hopt)

/-- Conjugated zero-mode splitting of the cosine Jacobi–Anger expansion:
`exp(-i x cos α) = J_0(x) + star (jacobiAngerResidual x α)`. -/
theorem exp_neg_I_mul_cos_eq_besselJ_zero_add_star_jacobiAngerResidual (x α : ℝ) :
    Complex.exp (-Complex.I * ((x * Real.cos α : ℝ) : ℂ)) =
      (Real.besselJ 0 x : ℂ) + star (jacobiAngerResidual x α) := by
  have h := congrArg star (exp_I_mul_cos_eq_besselJ_zero_add_jacobiAngerResidual x α)
  simpa only [RCLike.star_def, ← Complex.exp_conj, map_add, map_mul, Complex.conj_I,
    Complex.conj_ofReal] using h

/-- Nonzero-mode Bessel residual `E(r, rStar)` governing the asymptotic structure of the
zero-diagonal MUSIC imaging functional. -/
noncomputable def imagingResidualE {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) : ℂ :=
  let x := k * ‖rStar - r‖
  let φStar := dispAngle r rStar
  2 * (Real.besselJ 0 x : ℂ) *
      (∑ n : Fin N, ∑' ν : {ν : ℤ // ν ≠ 0}, jacobiAngerMode ν.val x (θ n - φStar)) +
    ((N : ℂ))⁻¹ *
      (∑ n : Fin N, ∑' ν : {ν : ℤ // ν ≠ 0}, jacobiAngerMode ν.val x (θ n - φStar)) *
      (∑ n : Fin N, ∑' ν : {ν : ℤ // ν ≠ 0}, conjJacobiAngerMode ν.val x (θ n - φStar))

/-- Definitional unfolding of `imagingResidualE`. -/
theorem imagingResidualE_def {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    imagingResidualE k θ r rStar =
      let x := k * ‖rStar - r‖
      let φStar := dispAngle r rStar
      2 * (Real.besselJ 0 x : ℂ) *
          (∑ n : Fin N, ∑' ν : {ν : ℤ // ν ≠ 0}, jacobiAngerMode ν.val x (θ n - φStar)) +
        ((N : ℂ))⁻¹ *
          (∑ n : Fin N, ∑' ν : {ν : ℤ // ν ≠ 0}, jacobiAngerMode ν.val x (θ n - φStar)) *
          (∑ n : Fin N, ∑' ν : {ν : ℤ // ν ≠ 0}, conjJacobiAngerMode ν.val x (θ n - φStar)) := by
  rfl

/-- Algebraic expression of `imagingResidualE` in terms of `jacobiAngerResidual` and its conjugate
sum. -/
theorem imagingResidualE_eq_jacobiAngerResidual {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    imagingResidualE k θ r rStar =
      2 * (Real.besselJ 0 (k * ‖rStar - r‖) : ℂ) *
          (∑ n : Fin N, jacobiAngerResidual (k * ‖rStar - r‖) (θ n - dispAngle r rStar)) +
        ((N : ℂ))⁻¹ *
          (∑ n : Fin N, jacobiAngerResidual (k * ‖rStar - r‖) (θ n - dispAngle r rStar)) *
          star (∑ n : Fin N, jacobiAngerResidual (k * ‖rStar - r‖) (θ n - dispAngle r rStar)) := by
  rw [imagingResidualE_def, star_sum]
  simp_rw [← jacobiAngerResidual_def, ← star_jacobiAngerResidual]

@[simp, grind =]
theorem imagingResidualE_self {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (rStar : EuclideanSpace ℝ (Fin 2)) :
    imagingResidualE k θ rStar rStar = 0 := by
  rw [imagingResidualE_eq_jacobiAngerResidual]
  simp

/-- Exact real-part formula for `imagingResidualE`:
`Re(E(r, rStar)) = 2 J_0(k ‖rStar - r‖) Re(∑_n R_n) + N⁻¹ ‖∑_n R_n‖²`. -/
theorem re_imagingResidualE_eq {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    (imagingResidualE k θ r rStar).re =
      2 * Real.besselJ 0 (k * ‖rStar - r‖) *
          (∑ n : Fin N, jacobiAngerResidual (k * ‖rStar - r‖) (θ n - dispAngle r rStar)).re +
        (N : ℝ)⁻¹ *
          ‖∑ n : Fin N, jacobiAngerResidual (k * ‖rStar - r‖) (θ n - dispAngle r rStar)‖ ^ 2 := by
  set x := k * ‖rStar - r‖
  set S : ℂ := ∑ n : Fin N, jacobiAngerResidual x (θ n - dispAngle r rStar)
  have hS_sq : S * star S = ((‖S‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hquad : ((N : ℂ))⁻¹ * S * star S = (((N : ℝ)⁻¹ * ‖S‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_assoc, hS_sq]
    push_cast
    rfl
  have hlin : 2 * (Real.besselJ 0 x : ℂ) * S = ((2 * Real.besselJ 0 x : ℝ) : ℂ) * S := by
    push_cast; ring
  rw [imagingResidualE_eq_jacobiAngerResidual]
  change (2 * (Real.besselJ 0 x : ℂ) * S + ((N : ℂ))⁻¹ * S * star S).re = _
  rw [hlin, hquad, Complex.add_re, Complex.re_ofReal_mul, Complex.ofReal_re]

/-- Asymptotic radicand `1 - J_0(k ‖rStar - r‖)^2 - N⁻¹ Re(E(r, rStar))` inside the inverse
square-root of the zero-diagonal MUSIC imaging structure formula. -/
noncomputable def asympImagingRadicand {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - Real.besselJ 0 (k * ‖rStar - r‖) ^ 2 - (N : ℝ)⁻¹ * (imagingResidualE k θ r rStar).re

/-- Definitional unfolding of `asympImagingRadicand`. -/
theorem asympImagingRadicand_def {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    asympImagingRadicand k θ r rStar =
      1 - Real.besselJ 0 (k * ‖rStar - r‖) ^ 2 - (N : ℝ)⁻¹ * (imagingResidualE k θ r rStar).re := by
  rfl

@[simp, grind =]
theorem asympImagingRadicand_self {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (rStar : EuclideanSpace ℝ (Fin 2)) :
    asympImagingRadicand k θ rStar rStar = 0 := by
  rw [asympImagingRadicand_def]
  simp

private theorem planeWave_sum_eq_besselJ_zero_add_star_residual {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    (∑ n : Fin N, Complex.exp (Complex.I * ((k * ⟪unitDir2D (θ n), rStar - r⟫_ℝ : ℝ) : ℂ))) =
      (N : ℂ) * (Real.besselJ 0 (k * ‖rStar - r‖) : ℂ) +
        star (∑ n : Fin N, jacobiAngerResidual (k * ‖rStar - r‖) (θ n - dispAngle r rStar)) := by
  have hterm (n : Fin N) :
      Complex.exp (Complex.I * ((k * ⟪unitDir2D (θ n), rStar - r⟫_ℝ : ℝ) : ℂ)) =
        (Real.besselJ 0 (k * ‖rStar - r‖) : ℂ) +
          star (jacobiAngerResidual (k * ‖rStar - r‖) (θ n - dispAngle r rStar)) := by
    rw [inner_unitDir2D_rStar_sub_eq,
      show Complex.I * ((k * (-‖rStar - r‖ * Real.cos (θ n - dispAngle r rStar)) : ℝ) : ℂ) =
        -Complex.I * (((k * ‖rStar - r‖) * Real.cos (θ n - dispAngle r rStar) : ℝ) : ℂ) by
          push_cast; ring,
      exp_neg_I_mul_cos_eq_besselJ_zero_add_star_jacobiAngerResidual]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    star_sum]

private theorem norm_sq_ofReal_add (a : ℝ) (z : ℂ) :
    ‖(a : ℂ) + z‖ ^ 2 = a ^ 2 + 2 * a * z.re + ‖z‖ ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.add_re, Complex.ofReal_re, Complex.add_im,
    Complex.ofReal_im, zero_add]
  ring

/-- **Fundamental inner-product Bessel identity**: for `1 ≤ N`,
`‖⟪asympSteeringVec k θ rStar, asympSteeringVec k θ r⟫_ℂ‖²` equals
`J_0(k ‖rStar - r‖)² + N⁻¹ Re(E(r, rStar))`. -/
theorem norm_sq_inner_asympSteeringVec_eq {N : ℕ} (hN : 1 ≤ N) (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    ‖⟪asympSteeringVec k θ rStar, asympSteeringVec k θ r⟫_ℂ‖ ^ 2 =
      Real.besselJ 0 (k * ‖rStar - r‖) ^ 2 + (N : ℝ)⁻¹ * (imagingResidualE k θ r rStar).re := by
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hN_ne : (N : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN_pos.ne'
  set x := k * ‖rStar - r‖
  set S : ℂ := ∑ n : Fin N, jacobiAngerResidual x (θ n - dispAngle r rStar)
  rw [inner_asympSteeringVec_eq, planeWave_sum_eq_besselJ_zero_add_star_residual]
  have hstar_eq :
      ((N : ℂ))⁻¹ * ((N : ℂ) * (Real.besselJ 0 x : ℂ) + star S) =
        star ((Real.besselJ 0 x : ℂ) + (((N : ℝ)⁻¹ : ℝ) : ℂ) * S) := by
    rw [RCLike.star_def, map_add, map_mul, Complex.conj_ofReal, Complex.conj_ofReal,
      mul_add, inv_mul_cancel_left₀ hN_ne]
    push_cast
    rfl
  rw [hstar_eq, norm_star, norm_sq_ofReal_add, Complex.re_ofReal_mul, norm_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr hN_pos.le),
    re_imagingResidualE_eq]
  change Real.besselJ 0 x ^ 2 + 2 * Real.besselJ 0 x * ((N : ℝ)⁻¹ * S.re) +
      ((N : ℝ)⁻¹ * ‖S‖) ^ 2 =
    Real.besselJ 0 x ^ 2 + (N : ℝ)⁻¹ * (2 * Real.besselJ 0 x * S.re + (N : ℝ)⁻¹ * ‖S‖ ^ 2)
  ring

/-- **Fundamental noise-projection Bessel identity**: for `1 ≤ N`, the squared norm of the
rank-one noise-subspace projection of `asympSteeringVec k θ r` away from
`asympSteeringVec k θ rStar` equals `asympImagingRadicand k θ r rStar`. -/
theorem norm_sq_noiseProj_asympSteeringVec_eq {N : ℕ} (hN : 1 ≤ N) (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    ‖noiseProj (fun _ : Fin 1 ↦ asympSteeringVec k θ rStar) (asympSteeringVec k θ r)‖ ^ 2 =
      asympImagingRadicand k θ r rStar := by
  have hu_orth : Orthonormal ℂ (fun _ : Fin 1 ↦ asympSteeringVec k θ rStar) := by
    rw [orthonormal_iff_ite]
    intro i j
    have hij : i = j := Subsingleton.elim i j
    simp [hij, inner_self_eq_norm_sq_to_K, norm_asympSteeringVec hN]
  rw [norm_sq_noiseProj hu_orth, norm_asympSteeringVec hN, one_pow, Finset.univ_unique,
    Fin.default_eq_zero, Finset.sum_singleton, norm_sq_inner_asympSteeringVec_eq hN,
    asympImagingRadicand_def]
  ring

/-- For `1 ≤ N`, `asympImagingRadicand k θ r rStar` is unconditionally nonnegative. -/
theorem asympImagingRadicand_nonneg {N : ℕ} (hN : 1 ≤ N) (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ asympImagingRadicand k θ r rStar := by
  rw [← norm_sq_noiseProj_asympSteeringVec_eq hN]
  exact sq_nonneg _

/-- For `1 ≤ N`, `asympImagingRadicand k θ r rStar ≤ 1`. -/
theorem asympImagingRadicand_le_one {N : ℕ} (hN : 1 ≤ N) (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    asympImagingRadicand k θ r rStar ≤ 1 := by
  have hid : asympImagingRadicand k θ r rStar =
      1 - ‖⟪asympSteeringVec k θ rStar, asympSteeringVec k θ r⟫_ℂ‖ ^ 2 := by
    rw [asympImagingRadicand_def, ← sub_add_eq_sub_sub,
      ← norm_sq_inner_asympSteeringVec_eq hN]
  rw [hid]
  linarith [sq_nonneg ‖⟪asympSteeringVec k θ rStar, asympSteeringVec k θ r⟫_ℂ‖]

@[simp]
theorem abs_asympImagingRadicand_of_one_le {N : ℕ} (hN : 1 ≤ N) (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    |asympImagingRadicand k θ r rStar| = asympImagingRadicand k θ r rStar :=
  abs_of_nonneg (asympImagingRadicand_nonneg hN k θ r rStar)

/-- Closed plane-wave exponential sum representation of `asympImagingRadicand`:
`asympImagingRadicand k θ r rStar = 1 - (N⁻¹ ‖∑_n exp(i k ⟪unitDir2D (θ n), rStar - r⟫_ℝ)‖)²`. -/
theorem asympImagingRadicand_eq_one_sub_norm_sum_sq {N : ℕ} (hN : 1 ≤ N) (k : ℝ)
    (θ : Fin N → ℝ) (r rStar : EuclideanSpace ℝ (Fin 2)) :
    asympImagingRadicand k θ r rStar =
      1 - ((N : ℝ)⁻¹ *
        ‖∑ n : Fin N,
          Complex.exp (Complex.I * ((k * ⟪unitDir2D (θ n), rStar - r⟫_ℝ : ℝ) : ℂ))‖) ^ 2 := by
  rw [asympImagingRadicand_def, ← sub_add_eq_sub_sub, ← norm_sq_inner_asympSteeringVec_eq hN,
    inner_asympSteeringVec_eq, norm_mul, norm_inv, Complex.norm_natCast]

/-! ### 4. Repaired Hollow-Surrogate Cross/Quadratic Sums and `(N - 1) / N` Structure Formula -/

/-- Cross-term `Φ_{1,m} = exp(i k ⟪unitDir2D (θ m), rStar - r⟫_ℝ) * ∑_n (J_0(x) + R_n)` in the
squared-norm expansion of the hollow-surrogate projection vector. -/
noncomputable def appendixPhi1 {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) (m : Fin N) : ℂ :=
  Complex.exp (Complex.I * ((k * ⟪unitDir2D (θ m), rStar - r⟫_ℝ : ℝ) : ℂ)) *
    ∑ n : Fin N,
      ((Real.besselJ 0 (k * ‖rStar - r‖) : ℂ) +
        jacobiAngerResidual (k * ‖rStar - r‖) (θ n - dispAngle r rStar))

/-- Definitional unfolding of `appendixPhi1`. -/
theorem appendixPhi1_def {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) (m : Fin N) :
    appendixPhi1 k θ r rStar m =
      Complex.exp (Complex.I * ((k * ⟪unitDir2D (θ m), rStar - r⟫_ℝ : ℝ) : ℂ)) *
        ∑ n : Fin N,
          ((Real.besselJ 0 (k * ‖rStar - r‖) : ℂ) +
            jacobiAngerResidual (k * ‖rStar - r‖) (θ n - dispAngle r rStar)) := by
  rfl

/-- Signal-component term `Φ_{2,m} = planeWavePhase k (θ m) rStar * ∑_n (J_0(x) + conj(R_n))` in
the hollow-surrogate projection vector. -/
noncomputable def appendixPhi2 {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) (m : Fin N) : ℂ :=
  planeWavePhase k (θ m) rStar *
    ∑ n : Fin N,
      ((Real.besselJ 0 (k * ‖rStar - r‖) : ℂ) +
        star (jacobiAngerResidual (k * ‖rStar - r‖) (θ n - dispAngle r rStar)))

/-- Definitional unfolding of `appendixPhi2`. -/
theorem appendixPhi2_def {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) (m : Fin N) :
    appendixPhi2 k θ r rStar m =
      planeWavePhase k (θ m) rStar *
        ∑ n : Fin N,
          ((Real.besselJ 0 (k * ‖rStar - r‖) : ℂ) +
            star (jacobiAngerResidual (k * ‖rStar - r‖) (θ n - dispAngle r rStar))) := by
  rfl

/-- Exact cross-product relation `planeWavePhase k (θ m) r * star (appendixPhi2 k θ r rStar m) =
appendixPhi1 k θ r rStar m`. -/
theorem planeWavePhase_mul_star_appendixPhi2_eq_appendixPhi1 {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) (m : Fin N) :
    planeWavePhase k (θ m) r * star (appendixPhi2 k θ r rStar m) =
      appendixPhi1 k θ r rStar m := by
  rw [appendixPhi2_def, appendixPhi1_def, RCLike.star_def, map_mul, map_sum, ← RCLike.star_def,
    ← mul_assoc, mul_comm (planeWavePhase k (θ m) r), star_planeWavePhase_mul_planeWavePhase]
  congr 1
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [star_add, star_star, RCLike.star_def, Complex.conj_ofReal]

private theorem norm_sq_nat_mul_bessel_add_residual {N : ℕ} (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    let x := k * ‖rStar - r‖
    let S : ℂ := ∑ n : Fin N, jacobiAngerResidual x (θ n - dispAngle r rStar)
    ((N : ℂ) * (Real.besselJ 0 x : ℂ) + star S) * ((N : ℂ) * (Real.besselJ 0 x : ℂ) + S) =
      (((N : ℝ) ^ 2 * Real.besselJ 0 x ^ 2 + 2 * (N : ℝ) * Real.besselJ 0 x * S.re +
        ‖S‖ ^ 2 : ℝ) : ℂ) := by
  intro x S
  have hcast : (N : ℂ) * (Real.besselJ 0 x : ℂ) = (((N : ℝ) * Real.besselJ 0 x : ℝ) : ℂ) := by
    push_cast; rfl
  have hconj : ((N : ℂ) * (Real.besselJ 0 x : ℂ) + star S) =
      star ((N : ℂ) * (Real.besselJ 0 x : ℂ) + S) := by
    rw [hcast, star_add, RCLike.star_def, Complex.conj_ofReal, ← RCLike.star_def]
  rw [hconj, mul_comm, RCLike.star_def, Complex.mul_conj', hcast, ← Complex.ofReal_pow,
    norm_sq_ofReal_add]
  congr 1
  ring

/-- **Repaired cross-term identity**: for `1 ≤ N`,
`N⁻¹ ∑_m (Φ_{1,m} + conj(Φ_{1,m})) = 2 N J_0(x)² + 4 J_0(x) Re(∑_n R_n) + (2 / N) ‖∑_n R_n‖²`
(establishing the exact `2 / N` coefficient on `‖∑_n R_n‖²`). -/
theorem sum_appendixPhi1_add_star_div_eq {N : ℕ} (hN : 1 ≤ N) (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    ((N : ℂ))⁻¹ *
        ∑ m : Fin N, (appendixPhi1 k θ r rStar m + star (appendixPhi1 k θ r rStar m)) =
      ((2 * (N : ℝ) * Real.besselJ 0 (k * ‖rStar - r‖) ^ 2 +
        4 * Real.besselJ 0 (k * ‖rStar - r‖) *
          (∑ n : Fin N,
            jacobiAngerResidual (k * ‖rStar - r‖) (θ n - dispAngle r rStar)).re +
        (2 / (N : ℝ)) *
          ‖∑ n : Fin N,
            jacobiAngerResidual (k * ‖rStar - r‖) (θ n - dispAngle r rStar)‖ ^ 2 : ℝ) : ℂ) := by
  have hN_ne : (N : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  set x := k * ‖rStar - r‖
  set S : ℂ := ∑ n : Fin N, jacobiAngerResidual x (θ n - dispAngle r rStar)
  have hinner_sum :
      (∑ n : Fin N, ((Real.besselJ 0 x : ℂ) +
        jacobiAngerResidual x (θ n - dispAngle r rStar))) =
        (N : ℂ) * (Real.besselJ 0 x : ℂ) + S := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hsum_phi1 : (∑ m : Fin N, appendixPhi1 k θ r rStar m) =
      (((N : ℝ) ^ 2 * Real.besselJ 0 x ^ 2 + 2 * (N : ℝ) * Real.besselJ 0 x * S.re +
        ‖S‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [appendixPhi1_def]
    rw [← Finset.sum_mul, planeWave_sum_eq_besselJ_zero_add_star_residual, hinner_sum]
    exact norm_sq_nat_mul_bessel_add_residual k θ r rStar
  rw [Finset.sum_add_distrib, ← star_sum, hsum_phi1, RCLike.star_def, Complex.conj_ofReal]
  have hreal : (N : ℝ)⁻¹ *
      (2 * ((N : ℝ) ^ 2 * Real.besselJ 0 x ^ 2 + 2 * (N : ℝ) * Real.besselJ 0 x * S.re +
        ‖S‖ ^ 2)) =
      2 * (N : ℝ) * Real.besselJ 0 x ^ 2 + 4 * Real.besselJ 0 x * S.re +
        (2 / (N : ℝ)) * ‖S‖ ^ 2 := by
    field_simp [hN_ne]
    ring
  rw [← two_mul, show ((N : ℂ))⁻¹ * (2 * (((N : ℝ) ^ 2 * Real.besselJ 0 x ^ 2 +
      2 * (N : ℝ) * Real.besselJ 0 x * S.re + ‖S‖ ^ 2 : ℝ) : ℂ)) =
    (((N : ℝ)⁻¹ * (2 * ((N : ℝ) ^ 2 * Real.besselJ 0 x ^ 2 +
      2 * (N : ℝ) * Real.besselJ 0 x * S.re + ‖S‖ ^ 2)) : ℝ) : ℂ) by push_cast; ring, hreal]

/-- **Repaired quadratic-term identity**: for `1 ≤ N`,
`N⁻² ∑_m Φ_{2,m} conj(Φ_{2,m}) = N J_0(x)² + 2 J_0(x) Re(∑_n R_n) + N⁻¹ ‖∑_n R_n‖²`
(restoring the square on `J_0(k ‖rStar - r‖)²`). -/
theorem sum_appendixPhi2_mul_star_div_sq_eq {N : ℕ} (hN : 1 ≤ N) (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    (((N : ℂ)) ^ 2)⁻¹ *
        ∑ m : Fin N, appendixPhi2 k θ r rStar m * star (appendixPhi2 k θ r rStar m) =
      (((N : ℝ) * Real.besselJ 0 (k * ‖rStar - r‖) ^ 2 +
        2 * Real.besselJ 0 (k * ‖rStar - r‖) *
          (∑ n : Fin N,
            jacobiAngerResidual (k * ‖rStar - r‖) (θ n - dispAngle r rStar)).re +
        (N : ℝ)⁻¹ *
          ‖∑ n : Fin N,
            jacobiAngerResidual (k * ‖rStar - r‖) (θ n - dispAngle r rStar)‖ ^ 2 : ℝ) : ℂ) := by
  have hN_ne : (N : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  set x := k * ‖rStar - r‖
  set S : ℂ := ∑ n : Fin N, jacobiAngerResidual x (θ n - dispAngle r rStar)
  have hterm (m : Fin N) :
      appendixPhi2 k θ r rStar m * star (appendixPhi2 k θ r rStar m) =
        (((N : ℝ) ^ 2 * Real.besselJ 0 x ^ 2 + 2 * (N : ℝ) * Real.besselJ 0 x * S.re +
          ‖S‖ ^ 2 : ℝ) : ℂ) := by
    have hp : planeWavePhase k (θ m) rStar * star (planeWavePhase k (θ m) rStar) = 1 := by
      rw [RCLike.star_def, Complex.mul_conj', norm_planeWavePhase, Complex.ofReal_one, one_pow]
    have hsum_Z : (∑ n : Fin N, ((Real.besselJ 0 x : ℂ) +
        star (jacobiAngerResidual x (θ n - dispAngle r rStar)))) =
        (N : ℂ) * (Real.besselJ 0 x : ℂ) + star S := by
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, star_sum]
    have hsum_Zc : star ((N : ℂ) * (Real.besselJ 0 x : ℂ) + star S) =
        (N : ℂ) * (Real.besselJ 0 x : ℂ) + S := by
      rw [RCLike.star_def, map_add, map_mul, Complex.conj_natCast, Complex.conj_ofReal,
        ← RCLike.star_def, star_star]
    rw [appendixPhi2_def, RCLike.star_def, map_mul, ← RCLike.star_def, hsum_Z, hsum_Zc]
    calc planeWavePhase k (θ m) rStar * ((N : ℂ) * (Real.besselJ 0 x : ℂ) + star S) *
          (star (planeWavePhase k (θ m) rStar) * ((N : ℂ) * (Real.besselJ 0 x : ℂ) + S))
        = (planeWavePhase k (θ m) rStar * star (planeWavePhase k (θ m) rStar)) *
            (((N : ℂ) * (Real.besselJ 0 x : ℂ) + star S) *
              ((N : ℂ) * (Real.besselJ 0 x : ℂ) + S)) := by ring
      _ = (((N : ℝ) ^ 2 * Real.besselJ 0 x ^ 2 + 2 * (N : ℝ) * Real.besselJ 0 x * S.re +
            ‖S‖ ^ 2 : ℝ) : ℂ) := by
          rw [hp, one_mul]
          exact norm_sq_nat_mul_bessel_add_residual k θ r rStar
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hreal : ((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) *
      ((N : ℝ) ^ 2 * Real.besselJ 0 x ^ 2 + 2 * (N : ℝ) * Real.besselJ 0 x * S.re + ‖S‖ ^ 2)) =
      (N : ℝ) * Real.besselJ 0 x ^ 2 + 2 * Real.besselJ 0 x * S.re + (N : ℝ)⁻¹ * ‖S‖ ^ 2 := by
    field_simp [hN_ne]
  rw [show (((N : ℂ)) ^ 2)⁻¹ * ((N : ℂ) *
      (((N : ℝ) ^ 2 * Real.besselJ 0 x ^ 2 + 2 * (N : ℝ) * Real.besselJ 0 x * S.re +
        ‖S‖ ^ 2 : ℝ) : ℂ)) =
    ((((N : ℝ) ^ 2)⁻¹ * ((N : ℝ) *
      ((N : ℝ) ^ 2 * Real.besselJ 0 x ^ 2 + 2 * (N : ℝ) * Real.besselJ 0 x * S.re +
        ‖S‖ ^ 2)) : ℝ) : ℂ) by push_cast; ring, hreal]

/-- Combining the repaired cross and quadratic sums yields
`N - N⁻¹ ∑_m (Φ_{1,m} + conj(Φ_{1,m})) + N⁻² ∑_m Φ_{2,m} conj(Φ_{2,m})` equal to
`N * asympImagingRadicand k θ r rStar`. -/
theorem appendix_radicand_combination_eq {N : ℕ} (hN : 1 ≤ N) (k : ℝ) (θ : Fin N → ℝ)
    (r rStar : EuclideanSpace ℝ (Fin 2)) :
    (N : ℂ) -
        ((N : ℂ))⁻¹ *
          ∑ m : Fin N, (appendixPhi1 k θ r rStar m + star (appendixPhi1 k θ r rStar m)) +
        (((N : ℂ)) ^ 2)⁻¹ *
          ∑ m : Fin N, appendixPhi2 k θ r rStar m * star (appendixPhi2 k θ r rStar m) =
      (((N : ℝ) * asympImagingRadicand k θ r rStar : ℝ) : ℂ) := by
  have hN_ne : (N : ℝ) ≠ 0 := by
    have : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  rw [sum_appendixPhi1_add_star_div_eq hN, sum_appendixPhi2_mul_star_div_sq_eq hN,
    asympImagingRadicand_def, re_imagingResidualE_eq]
  set x := k * ‖rStar - r‖
  set S : ℂ := ∑ n : Fin N, jacobiAngerResidual x (θ n - dispAngle r rStar)
  have hreal : (N : ℝ) -
      (2 * (N : ℝ) * Real.besselJ 0 x ^ 2 + 4 * Real.besselJ 0 x * S.re +
        (2 / (N : ℝ)) * ‖S‖ ^ 2) +
      ((N : ℝ) * Real.besselJ 0 x ^ 2 + 2 * Real.besselJ 0 x * S.re + (N : ℝ)⁻¹ * ‖S‖ ^ 2) =
      (N : ℝ) * (1 - Real.besselJ 0 x ^ 2 -
        (N : ℝ)⁻¹ * (2 * Real.besselJ 0 x * S.re + (N : ℝ)⁻¹ * ‖S‖ ^ 2)) := by
    field_simp [hN_ne]
    ring
  exact_mod_cast hreal

/-- Exact Euclidean norm of `(1 - hollowSurrogateMatrix (asympSteeringVec k θ rStar))` acting on
`asympSteeringVec k θ r` for `2 ≤ N`. -/
theorem norm_one_sub_hollowSurrogateMatrix_asympSteeringVec_eq {N : ℕ} (hN : 2 ≤ N) (k : ℝ)
    (θ : Fin N → ℝ) (r rStar : EuclideanSpace ℝ (Fin 2)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        (1 - hollowSurrogateMatrix (asympSteeringVec k θ rStar))
        (asympSteeringVec k θ r)‖ =
      ((N : ℝ) / ((N : ℝ) - 1)) * Real.sqrt (asympImagingRadicand k θ r rStar) := by
  have hN1 : 1 ≤ N := by omega
  have hN_ge2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hratio_nonneg : 0 ≤ (N : ℝ) / ((N : ℝ) - 1) :=
    div_nonneg (by linarith) (by linarith)
  have hu_mod : ∀ p : Fin N, ‖asympSteeringVec k θ rStar p‖ ^ 2 = (N : ℝ)⁻¹ := by
    intro p
    rw [asympSteeringVec_apply, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _), norm_planeWavePhase, mul_one, inv_pow,
      Real.sq_sqrt (Nat.cast_nonneg N)]
  rw [one_sub_hollowSurrogateMatrix_eq_smul_noiseProjMatrix hN hu_mod, map_smul,
    toEuclideanCLM_noiseProjMatrix, smul_apply, norm_smul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hratio_nonneg]
  congr 1
  rw [← norm_sq_noiseProj_asympSteeringVec_eq hN1, Real.sqrt_sq (norm_nonneg _)]

/-- **Exact hollow-surrogate imaging formula**: for `2 ≤ N`, the reciprocal Euclidean norm of
`(1 - hollowSurrogateMatrix (asympSteeringVec k θ rStar))` applied to `asympSteeringVec k θ r`
equals `((N - 1) / N) * (√(asympImagingRadicand k θ r rStar))⁻¹`. -/
theorem inv_norm_one_sub_hollowSurrogateMatrix_asympSteeringVec_eq {N : ℕ} (hN : 2 ≤ N) (k : ℝ)
    (θ : Fin N → ℝ) (r rStar : EuclideanSpace ℝ (Fin 2)) :
    (‖Matrix.toEuclideanCLM (𝕜 := ℂ)
        (1 - hollowSurrogateMatrix (asympSteeringVec k θ rStar))
        (asympSteeringVec k θ r)‖)⁻¹ =
      (((N : ℝ) - 1) / (N : ℝ)) * (Real.sqrt (asympImagingRadicand k θ r rStar))⁻¹ := by
  rw [norm_one_sub_hollowSurrogateMatrix_asympSteeringVec_eq hN, mul_inv, inv_div]

/-- Explicit witness (`x = 1`, `α = 0`) confirming that `jacobiAngerResidual x α` can be strictly
nonzero (`Im(jacobiAngerResidual 1 0) = sin 1 > 0`), so the repaired `2 / N` coefficient in
`sum_appendixPhi1_add_star_div_eq` strictly differs from `1 / N` on nondegenerate configurations. -/
theorem im_jacobiAngerResidual_zero_angle (x : ℝ) :
    (jacobiAngerResidual x 0).im = Real.sin x := by
  have h := congrArg Complex.im (exp_I_mul_cos_eq_besselJ_zero_add_jacobiAngerResidual x 0)
  rw [Real.cos_zero, mul_one, mul_comm, Complex.exp_ofReal_mul_I_im, Complex.add_im,
    Complex.ofReal_im, zero_add] at h
  exact h.symm

end JacobiAngerAndResidual

end Papers.arxiv_2411_07460
