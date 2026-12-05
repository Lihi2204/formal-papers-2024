module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Soumitra Ghara, Surjit Kumar, and Shailesh
Trivedi, "A short note on similarity of operator-valued multishifts", arXiv:2401.12144 (v1),
https://arxiv.org/abs/2401.12144. Original paper copyright (c) 2024 Soumitra Ghara, Surjit Kumar,
and Shailesh Trivedi, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2401_12144/README.md.
-/

public import Papers.arxiv_2401_12144.HolomorphicRKHS
public import Papers.arxiv_2401_12144.Similarity

/-!
# Homogeneous Matrix-Valued Diagonal Kernels on the Unit Ball

Similarity characterization for commuting coordinate multiplication tuples $\mathscr{M}_z$ on
reproducing kernel Hilbert spaces determined by $\mathcal{U}(d)$-homogeneous $n \times n$
matrix-valued diagonal kernels $\kappa(z, w) = \sum_{m \in \mathbb{N}} A_m \langle z, w\rangle^m$
on the open unit ball $\mathbb{B}_d$, corresponding to Section 3 (Proposition 3.3) of
Ghara–Kumar–Trivedi (`arXiv:2401.12144v1`).

## Main declarations

* **$\mathcal{U}(d)$-homogeneous matrix-valued diagonal kernels (`RKHS`)**:
  - `RKHS.homogeneousBallKernel`, `RKHS.homogeneousBallWeights`,
    `RKHS.diagonalKernel_homogeneousBallWeights_eq`,
    `RKHS.homogeneousBallKernel_isUnitaryHomogeneous`,
    `RKHS.homogeneousBallKernel_areSimilarTuple_iff`: $\mathcal{U}(d)$-homogeneity and similarity
    iff $m_1 C^* A_m C \le \tilde{A}_m \le m_2 C^* A_m C$ for all $m \in \mathbb{N}$ ($d \ge 1$).
  - `RKHS.homogeneousBallKernel_witness`: explicit non-vacuity witness ($d = 2$, $n = 2$) on
    `DiagonalHolomorphicRKHS`.

## Source correspondence

* `main.tex` (`arXiv:2401.12144v1`, Section 3, Proposition 3.3, lines 493–515):
  `RKHS.homogeneousBallKernel`, `RKHS.homogeneousBallKernel_isUnitaryHomogeneous`,
  `RKHS.homogeneousBallKernel_areSimilarTuple_iff`.
-/

public section

noncomputable section

open Filter Finset
open scoped ComplexConjugate ComplexOrder ENNReal InnerProductSpace MatrixOrder Topology

namespace Papers.arxiv_2401_12144

open Papers.arxiv_2401_12144.InnerProductSpace

namespace RKHS

section HomogeneousBall

private lemma smul_real_le_smul_real_iff' {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] {c : ℝ} (hc : 0 < c) {T₁ T₂ : E →L[ℂ] E} :
    c • T₁ ≤ c • T₂ ↔ T₁ ≤ T₂ := by
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.le_def,
    ContinuousLinearMap.isPositive_iff_complex, ContinuousLinearMap.isPositive_iff_complex]
  have hclm : c • T₂ - c • T₁ = (c : ℂ) • (T₂ - T₁) := by
    ext y; simp [smul_sub]
  have hinner : ∀ x : E,
      ⟪(c • T₂ - c • T₁) x, x⟫_ℂ = (c : ℂ) * ⟪(T₂ - T₁) x, x⟫_ℂ := fun x ↦ by
    rw [hclm, smul_apply, inner_smul_left, Complex.conj_ofReal]
  have hre : ∀ x : E,
      RCLike.re ⟪(c • T₂ - c • T₁) x, x⟫_ℂ = c * RCLike.re ⟪(T₂ - T₁) x, x⟫_ℂ := fun x ↦ by
    rw [hinner x]
    exact Complex.re_ofReal_mul c ⟪(T₂ - T₁) x, x⟫_ℂ
  constructor
  · intro h x
    obtain ⟨h1, h2⟩ := h x
    refine ⟨?_, (mul_nonneg_iff_of_pos_left hc).mp (hre x ▸ h2)⟩
    have hmul : (c : ℂ) * ((RCLike.re ⟪(T₂ - T₁) x, x⟫_ℂ : ℝ) : ℂ) =
        (c : ℂ) * ⟪(T₂ - T₁) x, x⟫_ℂ := by
      calc (c : ℂ) * ((RCLike.re ⟪(T₂ - T₁) x, x⟫_ℂ : ℝ) : ℂ)
          = ((c * RCLike.re ⟪(T₂ - T₁) x, x⟫_ℂ : ℝ) : ℂ) := by norm_cast
        _ = ((RCLike.re ⟪(c • T₂ - c • T₁) x, x⟫_ℂ : ℝ) : ℂ) := by rw [hre x]
        _ = ⟪(c • T₂ - c • T₁) x, x⟫_ℂ := h1
        _ = (c : ℂ) * ⟪(T₂ - T₁) x, x⟫_ℂ := hinner x
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hc.ne') hmul
  · intro h x
    obtain ⟨h1, h2⟩ := h x
    refine ⟨?_, ?_⟩
    · rw [hre x, hinner x, Complex.ofReal_mul, h1]
    · rw [hre x]
      exact mul_nonneg hc.le h2

/-- Matrix-valued $\mathcal{U}(d)$-invariant diagonal kernel
$\kappa(z, w) = \sum_{m \in \mathbb{N}} A_m \langle z, w\rangle^m$ on $\mathbb{B}_d$. -/
@[expose]
def homogeneousBallKernel (d n : ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℂ) :
    Matrix (↥(unitBall d)) (↥(unitBall d))
      (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
  Matrix.of fun z w ↦
    ∑' m : ℕ, ((⟪w.1, z.1⟫_ℂ) ^ m) • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (A m)

/-- Definitional unfolding of `RKHS.homogeneousBallKernel`. -/
theorem homogeneousBallKernel_def (d n : ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (z w : ↥(unitBall d)) :
    homogeneousBallKernel d n A z w =
      ∑' m : ℕ, ((⟪w.1, z.1⟫_ℂ) ^ m) • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (A m) :=
  rfl

@[simp]
theorem homogeneousBallKernel_apply (d n : ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (z w : ↥(unitBall d)) :
    homogeneousBallKernel d n A z w =
      ∑' m : ℕ, ((⟪w.1, z.1⟫_ℂ) ^ m) • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (A m) :=
  rfl

/-- Positive invertible operator coefficients
$C_\alpha = \frac{|\alpha|!}{\alpha!} A_{|\alpha|}$ for `homogeneousBallKernel d n A`. -/
@[expose]
def homogeneousBallWeights (d n : ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (hApos : ∀ m, (A m).PosDef) :
    (Fin d → ℕ) → (EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n)) :=
  fun α ↦
    Matrix.toEuclideanCLE
      ((((multiIndexDeg α).factorial : ℝ) / (multiIndexFactorial α : ℝ)) • A (multiIndexDeg α))
      (((hApos (multiIndexDeg α)).smul (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (Nat.cast_pos.mpr (multiIndexFactorial_pos α)))).det_pos.ne')

private lemma coe_homogeneousBallWeights (d n : ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (hApos : ∀ m, (A m).PosDef) (α : Fin d → ℕ) :
    (homogeneousBallWeights d n A hApos α :
        EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) =
      (((multiIndexDeg α).factorial : ℝ) / (multiIndexFactorial α : ℝ)) •
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (A (multiIndexDeg α)) := by
  rw [homogeneousBallWeights, Matrix.coe_toEuclideanCLE, Matrix.toEuclideanCLM_smul_real]

/-- Positivity of `homogeneousBallWeights d n A hApos`. -/
theorem isPositive_homogeneousBallWeights (d n : ℕ) (A : ℕ → Matrix (Fin n) (Fin n) ℂ)
    (hApos : ∀ m, (A m).PosDef) (α : Fin d → ℕ) :
    (homogeneousBallWeights d n A hApos α :
      EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)).IsPositive := by
  rw [coe_homogeneousBallWeights, ← Matrix.toEuclideanCLM_smul_real,
    Matrix.isPositive_toEuclideanCLM_iff]
  exact ((hApos (multiIndexDeg α)).smul (div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
    (Nat.cast_pos.mpr (multiIndexFactorial_pos α)))).posSemidef

private lemma hasSum_homogeneousBallDiagSeries {d : ℕ} [NeZero d] (n : ℕ)
    (A : ℕ → Matrix (Fin n) (Fin n) ℂ) (hApos : ∀ m, (A m).PosDef)
    (hAconv : ∀ z ∈ unitBall d, ∀ w ∈ unitBall d,
      Summable fun m : ℕ ↦ ((⟪w, z⟫_ℂ) ^ m) • A m)
    {z w : EuclideanSpace ℂ (Fin d)} (hz : z ∈ unitBall d) (hw : w ∈ unitBall d) :
    HasSum
      (fun α : Fin d → ℕ ↦
        (multiIndexMonomial z α * star (multiIndexMonomial w α)) •
          (homogeneousBallWeights d n A hApos α :
            EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))
      (∑' m : ℕ, ((⟪w, z⟫_ℂ) ^ m) •
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (A m)) := by
  have hBall : ∀ u ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1,
      ∀ v ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1,
        Summable fun m : ℕ ↦
          ((⟪v, u⟫_ℂ) ^ m) • Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (A m) := by
    intro u hu v hv
    have hu' : u ∈ unitBall d := by simpa [unitBall_def] using hu
    have hv' : v ∈ unitBall d := by simpa [unitBall_def] using hv
    have hs := (hAconv u hu' v hv').hasSum.map
      (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)).toAddMonoidHom
      Matrix.continuous_toEuclideanCLM
    refine hs.summable.congr fun m ↦ ?_
    change ((Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)) (((⟪v, u⟫_ℂ) ^ m) • A m)) = _
    rw [map_smul]
  have hz' : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 := by simpa [unitBall_def] using hz
  have hw' : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin d)) 1 := by simpa [unitBall_def] using hw
  refine (hasSum_homogeneousBallKernel
    (fun m ↦ Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (A m)) hBall hz' hw').congr_fun
    fun α ↦ ?_
  rw [coe_homogeneousBallWeights]
  have hsmul : (((multiIndexDeg α).factorial : ℝ) / (multiIndexFactorial α : ℝ)) •
      Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (A (multiIndexDeg α)) =
      ((((multiIndexDeg α).factorial : ℂ) / (multiIndexFactorial α : ℂ))) •
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (A (multiIndexDeg α)) := by
    ext x i; simp [Complex.real_smul]
  rw [hsmul, smul_smul]
  congr 1
  ring

/-- Convergence of the diagonal series for `homogeneousBallWeights d n A hApos` on `unitBall d`. -/
theorem isConvergentDiagonalKernel_homogeneousBallWeights {d : ℕ} [NeZero d] (n : ℕ)
    (A : ℕ → Matrix (Fin n) (Fin n) ℂ) (hApos : ∀ m, (A m).PosDef)
    (hAconv : ∀ z ∈ unitBall d, ∀ w ∈ unitBall d,
      Summable fun m : ℕ ↦ ((⟪w, z⟫_ℂ) ^ m) • A m) :
    IsConvergentDiagonalKernel (unitBall d) (homogeneousBallWeights d n A hApos) :=
  fun _ hz _ hw ↦ (hasSum_homogeneousBallDiagSeries n A hApos hAconv hz hw).summable

/-- Identification `diagonalKernel (unitBall d) (homogeneousBallWeights d n A hApos) =
homogeneousBallKernel d n A`. -/
@[simp]
theorem diagonalKernel_homogeneousBallWeights_eq {d : ℕ} [NeZero d] (n : ℕ)
    (A : ℕ → Matrix (Fin n) (Fin n) ℂ) (hApos : ∀ m, (A m).PosDef)
    (hAconv : ∀ z ∈ unitBall d, ∀ w ∈ unitBall d,
      Summable fun m : ℕ ↦ ((⟪w, z⟫_ℂ) ^ m) • A m) :
    diagonalKernel (unitBall d) (homogeneousBallWeights d n A hApos) =
      homogeneousBallKernel d n A := by
  refine Matrix.ext fun z w ↦ ?_
  rw [diagonalKernel_apply, homogeneousBallKernel_apply]
  exact (hasSum_homogeneousBallDiagSeries n A hApos hAconv z.2 w.2).tsum_eq

/-- The kernel `homogeneousBallKernel d n A` is $\mathcal{U}(d)$-invariant (hence
quasi-invariant with $J_u = I$). -/
theorem homogeneousBallKernel_isUnitaryQuasiInvariant (d n : ℕ)
    (A : ℕ → Matrix (Fin n) (Fin n) ℂ) :
    IsUnitaryQuasiInvariantKernel (homogeneousBallKernel d n A) := by
  intro u
  refine ⟨LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin n)), fun z w ↦ ?_⟩
  have hid : ((LinearIsometryEquiv.refl ℂ (EuclideanSpace ℂ (Fin n)) :
      EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) =
      ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) := rfl
  rw [hid, ContinuousLinearMap.adjoint_id, ContinuousLinearMap.comp_id,
    ContinuousLinearMap.id_comp, homogeneousBallKernel_apply, homogeneousBallKernel_apply]
  congr 1
  funext m
  rw [inner_unitaryBallAct u w z]

/-- If $\mathscr{M}_z$ is bounded on an `RKHS` over `↥(unitBall d)` with kernel
`homogeneousBallKernel d n A`, then $\mathscr{M}_z$ is $\mathcal{U}(d)$-homogeneous. -/
theorem homogeneousBallKernel_isUnitaryHomogeneous {d n : ℕ}
    {A : ℕ → Matrix (Fin n) (Fin n) ℂ}
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [RKHS ℂ H (↥(unitBall d)) (EuclideanSpace ℂ (Fin n))]
    (hK : RKHS.kernel H = homogeneousBallKernel d n A)
    (hH : HasBoundedCoordMul (Ω := unitBall d) H) :
    IsUnitaryHomogeneous (coordMulTuple (Ω := unitBall d) H hH) :=
  isUnitaryHomogeneous_of_isUnitaryQuasiInvariantKernel hH
    (hK ▸ homogeneousBallKernel_isUnitaryQuasiInvariant d n A)

/-- For $d \ge 1$ and sequences $\{A_m\}_{m \in \mathbb{N}}$, $\{\tilde{A}_m\}_{m \in \mathbb{N}}$
of $n \times n$ positive definite matrices whose homogeneous kernels $\kappa(z, w) =
\sum_{m \in \mathbb{N}} A_m \langle z, w\rangle^m$ and $\tilde{\kappa}(z, w) =
\sum_{m \in \mathbb{N}} \tilde{A}_m \langle z, w\rangle^m$ converge on $\mathbb{B}_d$ and carry
bounded coordinate multiplication tuples $\mathscr{M}_z$, the tuples $\mathscr{M}_z$ on
$\mathcal{H}(\kappa)$ and $\mathcal{H}(\tilde{\kappa})$ are similar if and only if there exist
positive constants $m_1, m_2 > 0$ and an invertible $n \times n$ matrix $C$ such that
$m_1 C^* A_m C \le \tilde{A}_m \le m_2 C^* A_m C$ for all $m \in \mathbb{N}$. -/
theorem homogeneousBallKernel_areSimilarTuple_iff {d : ℕ} [NeZero d] (n : ℕ)
    {A A' : ℕ → Matrix (Fin n) (Fin n) ℂ}
    (hApos : ∀ m, (A m).PosDef) (hA'pos : ∀ m, (A' m).PosDef)
    (hAconv : ∀ z ∈ unitBall d, ∀ w ∈ unitBall d,
      Summable fun m : ℕ ↦ ((⟪w, z⟫_ℂ) ^ m) • A m)
    (hA'conv : ∀ z ∈ unitBall d, ∀ w ∈ unitBall d,
      Summable fun m : ℕ ↦ ((⟪w, z⟫_ℂ) ^ m) • A' m)
    {H H' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup H'] [InnerProductSpace ℂ H'] [CompleteSpace H']
    [RKHS ℂ H (↥(unitBall d)) (EuclideanSpace ℂ (Fin n))]
    [RKHS ℂ H' (↥(unitBall d)) (EuclideanSpace ℂ (Fin n))]
    (hK : RKHS.kernel H = homogeneousBallKernel d n A)
    (hK' : RKHS.kernel H' = homogeneousBallKernel d n A')
    (hH : HasBoundedCoordMul (Ω := unitBall d) H)
    (hH' : HasBoundedCoordMul (Ω := unitBall d) H') :
    ContinuousLinearMap.AreSimilarTuple
      (coordMulTuple (Ω := unitBall d) H hH) (coordMulTuple (Ω := unitBall d) H' hH') ↔
      ∃ C : Matrix (Fin n) (Fin n) ℂ, IsUnit C ∧ ∃ m₁ > (0 : ℝ), ∃ m₂ > (0 : ℝ), ∀ m : ℕ,
        (m₁ : ℂ) • (C.conjTranspose * A m * C) ≤ A' m ∧
          A' m ≤ (m₂ : ℂ) • (C.conjTranspose * A m * C) := by
  have hK_diag :
      RKHS.kernel H = diagonalKernel (unitBall d) (homogeneousBallWeights d n A hApos) :=
    hK.trans (diagonalKernel_homogeneousBallWeights_eq n A hApos hAconv).symm
  have hK'_diag :
      RKHS.kernel H' = diagonalKernel (unitBall d) (homogeneousBallWeights d n A' hA'pos) :=
    hK'.trans (diagonalKernel_homogeneousBallWeights_eq n A' hA'pos hA'conv).symm
  have hconv := isConvergentDiagonalKernel_homogeneousBallWeights n A hApos hAconv
  have hconv' := isConvergentDiagonalKernel_homogeneousBallWeights n A' hA'pos hA'conv
  have hpos := isPositive_homogeneousBallWeights d n A hApos
  have hpos' := isPositive_homogeneousBallWeights d n A' hA'pos
  have hu := areUnitarilyEquivalentTuple_coordMulTuple_diagonalKernel hK_diag (isOpen_unitBall d)
    (zero_mem_unitBall d) hconv hpos hH
  have hu' := areUnitarilyEquivalentTuple_coordMulTuple_diagonalKernel hK'_diag (isOpen_unitBall d)
    (zero_mem_unitBall d) hconv' hpos' hH'
  rw [hu.areSimilarTuple_iff hu', coordMulTuple_areSimilar_iff]
  let Aop : ℕ → (EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n)) := fun m ↦
    Matrix.toEuclideanCLE (A m) (hApos m).det_pos.ne'
  let A'op : ℕ → (EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n)) := fun m ↦
    Matrix.toEuclideanCLE (A' m) (hA'pos m).det_pos.ne'
  have hAop_nonneg : ∀ m, 0 ≤ (Aop m : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
    fun m ↦ by
      dsimp only [Aop]
      rw [Matrix.coe_toEuclideanCLE, Matrix.toEuclideanCLM_nonneg_iff]
      exact (hApos m).posSemidef.nonneg
  have hA'op_nonneg :
      ∀ m, 0 ≤ (A'op m : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
    fun m ↦ by
      dsimp only [A'op]
      rw [Matrix.coe_toEuclideanCLE, Matrix.toEuclideanCLM_nonneg_iff]
      exact (hA'pos m).posSemidef.nonneg
  have hgram : ∀ {M : ℕ → Matrix (Fin n) (Fin n) ℂ} (hM : ∀ m, (M m).PosDef)
      (α : Fin d → ℕ),
      (invSqrtWeights (homogeneousBallWeights d n M hM)
          (isPositive_homogeneousBallWeights d n M hM) α :
          EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)).adjoint ∘L
        (invSqrtWeights (homogeneousBallWeights d n M hM)
          (isPositive_homogeneousBallWeights d n M hM) α :
          EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) =
        ((multiIndexFactorial α : ℝ) / ((multiIndexDeg α).factorial : ℝ)) •
          ((Matrix.toEuclideanCLE (M (multiIndexDeg α))
              (hM (multiIndexDeg α)).det_pos.ne').symm :
            EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := by
    intro M hM α
    rw [adjoint_invSqrtWeights_comp_self]
    let c : ℝ := ((multiIndexDeg α).factorial : ℝ) / (multiIndexFactorial α : ℝ)
    have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
      (Nat.cast_pos.mpr (multiIndexFactorial_pos α))
    have hcoeff_inv : c⁻¹ = (multiIndexFactorial α : ℝ) / ((multiIndexDeg α).factorial : ℝ) := by
      simp [c, inv_div]
    let Wcle := homogeneousBallWeights d n M hM α
    let Mcle := Matrix.toEuclideanCLE (M (multiIndexDeg α)) (hM (multiIndexDeg α)).det_pos.ne'
    have hW_coe : (Wcle : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) =
        c • (Mcle : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := by
      dsimp only [Wcle, Mcle]
      rw [coe_homogeneousBallWeights, Matrix.coe_toEuclideanCLE]
    have hinv_eq : (Wcle.symm : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) =
        c⁻¹ • (Mcle.symm : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := by
      have hleft :
          (Wcle : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ∘L
            (c⁻¹ • (Mcle.symm : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) =
            ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin n)) := by
        rw [hW_coe, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
          mul_inv_cancel₀ hc_pos.ne', one_smul]
        ext x
        simp
      refine ContinuousLinearMap.ext fun x ↦ ?_
      have hx := DFunLike.congr_fun hleft x
      have hx' := congrArg (fun y ↦ Wcle.symm y) hx
      change Wcle.symm (Wcle (c⁻¹ • Mcle.symm x)) = Wcle.symm x at hx'
      rw [Wcle.symm_apply_apply] at hx'
      exact hx'.symm
    change (Wcle.symm : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) = _
    rw [hinv_eq, hcoeff_inv]
  have hgram1 : ∀ α : Fin d → ℕ,
      (invSqrtWeights (homogeneousBallWeights d n A hApos) hpos α :
          EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)).adjoint ∘L
        (invSqrtWeights (homogeneousBallWeights d n A hApos) hpos α :
          EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) =
        ((multiIndexFactorial α : ℝ) / ((multiIndexDeg α).factorial : ℝ)) •
          ((Aop (multiIndexDeg α)).symm :
            EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
    hgram hApos
  have hgram2 : ∀ α : Fin d → ℕ,
      (invSqrtWeights (homogeneousBallWeights d n A' hA'pos) hpos' α :
          EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)).adjoint ∘L
        (invSqrtWeights (homogeneousBallWeights d n A' hA'pos) hpos' α :
          EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) =
        ((multiIndexFactorial α : ℝ) / ((multiIndexDeg α).factorial : ℝ)) •
          ((A'op (multiIndexDeg α)).symm :
            EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :=
    hgram hA'pos
  have hstep1 :
      (∃ C : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n),
        ∃ m₁ > (0 : ℝ), ∃ m₂ > (0 : ℝ), ∀ α : Fin d → ℕ,
          m₁ • ((C : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)).adjoint ∘L
            (invSqrtWeights (homogeneousBallWeights d n A hApos) hpos α :
              EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)).adjoint ∘L
            (invSqrtWeights (homogeneousBallWeights d n A hApos) hpos α :
              EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ∘L
            (C : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) ≤
            (invSqrtWeights (homogeneousBallWeights d n A' hA'pos) hpos' α :
              EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)).adjoint ∘L
              (invSqrtWeights (homogeneousBallWeights d n A' hA'pos) hpos' α :
                EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ∧
          (invSqrtWeights (homogeneousBallWeights d n A' hA'pos) hpos' α :
            EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)).adjoint ∘L
            (invSqrtWeights (homogeneousBallWeights d n A' hA'pos) hpos' α :
              EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ≤
            m₂ • ((C : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)).adjoint ∘L
              (invSqrtWeights (homogeneousBallWeights d n A hApos) hpos α :
                EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)).adjoint ∘L
              (invSqrtWeights (homogeneousBallWeights d n A hApos) hpos α :
                EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ∘L
              (C : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))) ↔
      (∃ K : EuclideanSpace ℂ (Fin n) ≃L[ℂ] EuclideanSpace ℂ (Fin n),
        ∃ m₁ > (0 : ℝ), ∃ m₂ > (0 : ℝ), ∀ m : ℕ,
          m₁ • (star (K : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) *
            ((Aop m).symm : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) *
            (K : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) ≤
            ((A'op m).symm : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ∧
          ((A'op m).symm : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ≤
            m₂ • (star (K : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) *
              ((Aop m).symm : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) *
              (K : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)))) := by
    constructor
    · rintro ⟨K, m₁, hm₁, m₂, hm₂, hbound⟩
      refine ⟨K, m₁, hm₁, m₂, hm₂, fun m ↦ ?_⟩
      obtain ⟨α, rfl⟩ := multiIndexDeg_surjective (d := d) m
      have hscal : (0 : ℝ) < (multiIndexFactorial α : ℝ) / ((multiIndexDeg α).factorial : ℝ) :=
        div_pos (Nat.cast_pos.mpr (multiIndexFactorial_pos α))
          (Nat.cast_pos.mpr (Nat.factorial_pos _))
      obtain ⟨hb1, hb2⟩ := hbound α
      have hb1_mid : m₁ • ((K : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)).adjoint ∘L
          ((invSqrtWeights (homogeneousBallWeights d n A hApos) hpos α :
              EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)).adjoint ∘L
            (invSqrtWeights (homogeneousBallWeights d n A hApos) hpos α :
              EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) ∘L
          (K : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) ≤
          (invSqrtWeights (homogeneousBallWeights d n A' hA'pos) hpos' α :
            EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)).adjoint ∘L
            (invSqrtWeights (homogeneousBallWeights d n A' hA'pos) hpos' α :
              EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := by
        simpa only [ContinuousLinearMap.comp_assoc] using hb1
      have hb2_mid : (invSqrtWeights (homogeneousBallWeights d n A' hA'pos) hpos' α :
            EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)).adjoint ∘L
            (invSqrtWeights (homogeneousBallWeights d n A' hA'pos) hpos' α :
              EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ≤
          m₂ • ((K : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)).adjoint ∘L
            ((invSqrtWeights (homogeneousBallWeights d n A hApos) hpos α :
                EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)).adjoint ∘L
              (invSqrtWeights (homogeneousBallWeights d n A hApos) hpos α :
                EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) ∘L
            (K : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) := by
        simpa only [ContinuousLinearMap.comp_assoc] using hb2
      rw [hgram1 α, hgram2 α] at hb1_mid hb2_mid
      let Kclm : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) := K
      have hb1' : ((multiIndexFactorial α : ℝ) / ((multiIndexDeg α).factorial : ℝ)) •
          (m₁ • (star Kclm * ((Aop (multiIndexDeg α)).symm :
            EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) * Kclm)) ≤
          ((multiIndexFactorial α : ℝ) / ((multiIndexDeg α).factorial : ℝ)) •
            ((A'op (multiIndexDeg α)).symm :
              EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) := by
        simpa only [Kclm, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          ContinuousLinearMap.mul_def, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.comp_assoc, smul_comm m₁] using hb1_mid
      have hb2' : ((multiIndexFactorial α : ℝ) / ((multiIndexDeg α).factorial : ℝ)) •
          ((A'op (multiIndexDeg α)).symm :
            EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) ≤
          ((multiIndexFactorial α : ℝ) / ((multiIndexDeg α).factorial : ℝ)) •
            (m₂ • (star Kclm * ((Aop (multiIndexDeg α)).symm :
              EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) * Kclm)) := by
        simpa only [Kclm, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
          ContinuousLinearMap.mul_def, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.comp_assoc, smul_comm m₂] using hb2_mid
      rw [smul_real_le_smul_real_iff' hscal] at hb1' hb2'
      exact ⟨hb1', hb2'⟩
    · rintro ⟨K, m₁, hm₁, m₂, hm₂, hbound⟩
      refine ⟨K, m₁, hm₁, m₂, hm₂, fun α ↦ ?_⟩
      have hscal : (0 : ℝ) < (multiIndexFactorial α : ℝ) / ((multiIndexDeg α).factorial : ℝ) :=
        div_pos (Nat.cast_pos.mpr (multiIndexFactorial_pos α))
          (Nat.cast_pos.mpr (Nat.factorial_pos _))
      obtain ⟨hb1, hb2⟩ := hbound (multiIndexDeg α)
      have hb1' := (smul_real_le_smul_real_iff' hscal).mpr hb1
      have hb2' := (smul_real_le_smul_real_iff' hscal).mpr hb2
      let Kclm : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) := K
      have hmid1 : ((multiIndexFactorial α : ℝ) / ((multiIndexDeg α).factorial : ℝ)) •
          (m₁ • (star Kclm * ((Aop (multiIndexDeg α)).symm :
            EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) * Kclm)) =
          m₁ • (Kclm.adjoint ∘L
            ((invSqrtWeights (homogeneousBallWeights d n A hApos) hpos α :
                EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)).adjoint ∘L
              (invSqrtWeights (homogeneousBallWeights d n A hApos) hpos α :
                EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) ∘L Kclm) := by
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.comp_assoc, hgram1 α, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_smul, smul_comm m₁]
      have hmid2 : ((multiIndexFactorial α : ℝ) / ((multiIndexDeg α).factorial : ℝ)) •
          (m₂ • (star Kclm * ((Aop (multiIndexDeg α)).symm :
            EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) * Kclm)) =
          m₂ • (Kclm.adjoint ∘L
            ((invSqrtWeights (homogeneousBallWeights d n A hApos) hpos α :
                EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)).adjoint ∘L
              (invSqrtWeights (homogeneousBallWeights d n A hApos) hpos α :
                EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) ∘L Kclm) := by
        simp only [ContinuousLinearMap.mul_def, ContinuousLinearMap.star_eq_adjoint,
          ContinuousLinearMap.comp_assoc, hgram1 α, ContinuousLinearMap.smul_comp,
          ContinuousLinearMap.comp_smul, smul_comm m₂]
      rw [hmid1, ← hgram2 α] at hb1'
      rw [hmid2, ← hgram2 α] at hb2'
      refine ⟨?_, ?_⟩
      · simpa only [Kclm, ContinuousLinearMap.comp_assoc] using hb1'
      · simpa only [Kclm, ContinuousLinearMap.comp_assoc] using hb2'
  rw [hstep1, ContinuousLinearEquiv.exists_loewner_conj_symm_iff hAop_nonneg hA'op_nonneg]
  have hsmul_real : ∀ (r : ℝ) (M : Matrix (Fin n) (Fin n) ℂ), (r : ℂ) • M = r • M :=
    fun r M ↦ by ext i j; simp [Complex.real_smul]
  constructor
  · rintro ⟨K, m₁, hm₁, m₂, hm₂, hbound⟩
    let uK := Matrix.GeneralLinearGroup.ofEuclideanCLE K
    refine ⟨(uK : Matrix (Fin n) (Fin n) ℂ), uK.isUnit, m₁, hm₁, m₂, hm₂, fun m ↦ ?_⟩
    have hKcoe : (K : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) =
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (uK : Matrix (Fin n) (Fin n) ℂ) :=
      (Matrix.GeneralLinearGroup.toEuclideanCLM_ofEuclideanCLE K).symm
    obtain ⟨hb1, hb2⟩ := hbound m
    have hb1' : m₁ • (star (K : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) *
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (A m) *
        (K : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) ≤
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (A' m) := by
      simpa only [Aop, A'op, Matrix.coe_toEuclideanCLE] using hb1
    have hb2' : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (A' m) ≤
        m₂ • (star (K : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) *
          Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) (A m) *
          (K : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))) := by
      simpa only [Aop, A'op, Matrix.coe_toEuclideanCLE] using hb2
    have hstar : star (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
        (uK : Matrix (Fin n) (Fin n) ℂ)) =
        Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)
          (uK : Matrix (Fin n) (Fin n) ℂ).conjTranspose := by
      rw [ContinuousLinearMap.star_eq_adjoint, Matrix.toEuclideanCLM_conjTranspose]
    rw [hKcoe, hstar,
      ← map_mul (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)),
      ← map_mul (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)),
      ← Matrix.toEuclideanCLM_smul_real,
      Matrix.toEuclideanCLM_le_iff, ← hsmul_real] at hb1' hb2'
    exact ⟨hb1', hb2'⟩
  · rintro ⟨C, hC, m₁, hm₁, m₂, hm₂, hbound⟩
    have hCdet : C.det ≠ 0 := (Matrix.isUnit_iff_isUnit_det C).mp hC |>.ne_zero
    let K := Matrix.toEuclideanCLE C hCdet
    refine ⟨K, m₁, hm₁, m₂, hm₂, fun m ↦ ?_⟩
    obtain ⟨hb1, hb2⟩ := hbound m
    have hstar : Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) C.conjTranspose =
        star (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ) C) := by
      rw [Matrix.toEuclideanCLM_conjTranspose, ContinuousLinearMap.star_eq_adjoint]
    rw [hsmul_real, ← Matrix.toEuclideanCLM_le_iff, Matrix.toEuclideanCLM_smul_real,
      map_mul (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)),
      map_mul (Matrix.toEuclideanCLM (n := Fin n) (𝕜 := ℂ)),
      hstar, ← Matrix.coe_toEuclideanCLE C hCdet] at hb1 hb2
    simpa only [Aop, A'op, Matrix.coe_toEuclideanCLE] using ⟨hb1, hb2⟩

/-- Constant $2 \times 2$ identity matrix sequence on $\mathbb{N}$. -/
@[expose]
def witnessHomogA : ℕ → Matrix (Fin 2) (Fin 2) ℂ := fun _ ↦ 1

/-- Constant $2 \times 2$ diagonal matrix sequence $\mathrm{diag}(2, 3)$ on $\mathbb{N}$. -/
@[expose]
def witnessHomogA' : ℕ → Matrix (Fin 2) (Fin 2) ℂ :=
  fun _ ↦ Matrix.diagonal ![(2 : ℂ), (3 : ℂ)]

/-- Positive definiteness of `witnessHomogA`. -/
theorem witnessHomogA_posDef (m : ℕ) : (witnessHomogA m).PosDef :=
  Matrix.PosDef.one

/-- Positive definiteness of `witnessHomogA'`. -/
theorem witnessHomogA'_posDef (m : ℕ) : (witnessHomogA' m).PosDef := by
  rw [witnessHomogA', Matrix.posDef_diagonal_iff]
  intro i
  fin_cases i <;> simp

/-- Convergence of the constant-matrix ball kernel series on `unitBall 2`. -/
theorem witnessHomog_conv (M : Matrix (Fin 2) (Fin 2) ℂ) :
    ∀ z ∈ unitBall 2, ∀ w ∈ unitBall 2,
      Summable fun m : ℕ ↦ ((⟪w, z⟫_ℂ) ^ m) • M := by
  intro z hz w hw
  have hz' : z ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1 := by simpa [unitBall_def] using hz
  have hw' : w ∈ Metric.ball (0 : EuclideanSpace ℂ (Fin 2)) 1 := by simpa [unitBall_def] using hw
  have hlt : ‖⟪w, z⟫_ℂ‖ < 1 := norm_inner_lt_one hz' hw'
  have hgeom := summable_geometric_of_lt_one (norm_nonneg _) hlt
  change Summable fun (m : ℕ) (i : Fin 2) (j : Fin 2) ↦ (((⟪w, z⟫_ℂ) ^ m) • M) i j
  rw [Pi.summable]
  intro i
  rw [Pi.summable]
  intro j
  refine Summable.of_norm_bounded (hgeom.mul_right ‖M i j‖) fun m ↦ ?_
  simp [norm_pow]

private lemma witnessHomog_hasBoundedCoordMul {M : ℕ → Matrix (Fin 2) (Fin 2) ℂ}
    (hconst : ∀ m, M m = M 0) (hMpos : ∀ m, (M m).PosDef)
    (hMconv : ∀ z ∈ unitBall 2, ∀ w ∈ unitBall 2, Summable fun m : ℕ ↦ ((⟪w, z⟫_ℂ) ^ m) • M m) :
    HasBoundedCoordMul (Ω := unitBall 2)
      (DiagonalHolomorphicRKHS (unitBall 2) (homogeneousBallWeights 2 2 M hMpos)
        (isConvergentDiagonalKernel_homogeneousBallWeights 2 M hMpos hMconv)
        (isPositive_homogeneousBallWeights 2 2 M hMpos)) := by
  have hK := (kernel_diagonalHolomorphicRKHS (unitBall 2) (homogeneousBallWeights 2 2 M hMpos)
    (isConvergentDiagonalKernel_homogeneousBallWeights 2 M hMpos hMconv)
    (isPositive_homogeneousBallWeights 2 2 M hMpos))
  rw [hasBoundedCoordMul_iff_isBoundedCoordMul hK (isOpen_unitBall 2) (zero_mem_unitBall 2)
    (isConvergentDiagonalKernel_homogeneousBallWeights 2 M hMpos hMconv)
    (isPositive_homogeneousBallWeights 2 2 M hMpos), isBoundedCoordMul_iff_bddAbove]
  let B := invSqrtWeights (homogeneousBallWeights 2 2 M hMpos)
    (isPositive_homogeneousBallWeights 2 2 M hMpos)
  intro j
  refine ⟨1, ?_⟩
  rintro _ ⟨α, rfl⟩
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  let y := (B α).symm x
  have hBx : (B α : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) y = x :=
    ContinuousLinearEquiv.apply_symm_apply (B α) x
  have hnorm_y : ‖x‖ ^ 2 = RCLike.re
      ⟪((B α : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
        (B α : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) y, y⟫_ℂ := by
    rw [← hBx, ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq_to_K]
    change RCLike.re ((‖(B α : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) y‖ ^ 2 :
      ℝ) : ℂ) = _
    simp
  have hnorm_lhs :
      ‖(B (α + Pi.single j 1) :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ((B α).symm x)‖ ^ 2 =
        RCLike.re ⟪((B (α + Pi.single j 1) :
            EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
          (B (α + Pi.single j 1) :
            EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) y, y⟫_ℂ := by
    change ‖(B (α + Pi.single j 1) :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) y‖ ^ 2 = _
    rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_left,
      inner_self_eq_norm_sq_to_K]
    change RCLike.re ((‖(B (α + Pi.single j 1) :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) y‖ ^ 2 : ℝ) : ℂ) = _
    simp
  have hle_op :
      ((B (α + Pi.single j 1) :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
        (B (α + Pi.single j 1) :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) ≤
      (1 : ℝ) • ((B α : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
        (B α : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) := by
    rw [adjoint_invSqrtWeights_comp_self, adjoint_invSqrtWeights_comp_self, one_smul]
    have hsymm : ∀ γ : Fin 2 → ℕ,
        ((homogeneousBallWeights 2 2 M hMpos γ).symm :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
          (((multiIndexFactorial γ : ℝ) / ((multiIndexDeg γ).factorial : ℝ)) •
            Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) (M 0)⁻¹) := fun γ ↦ by
      let c : ℝ := ((multiIndexDeg γ).factorial : ℝ) / (multiIndexFactorial γ : ℝ)
      have hc_pos : 0 < c := div_pos (Nat.cast_pos.mpr (Nat.factorial_pos _))
        (Nat.cast_pos.mpr (multiIndexFactorial_pos γ))
      let Wcle := homogeneousBallWeights 2 2 M hMpos γ
      let Mcle := Matrix.toEuclideanCLE (M 0) (hMpos 0).det_pos.ne'
      have hW_coe : (Wcle : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
          c • (Mcle : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
        dsimp only [Wcle, Mcle]
        rw [coe_homogeneousBallWeights, hconst (multiIndexDeg γ), Matrix.coe_toEuclideanCLE]
      have hleft :
          (Wcle : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ∘L
            (c⁻¹ • (Mcle.symm : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) =
            ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2)) := by
        rw [hW_coe, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul, smul_smul,
          mul_inv_cancel₀ hc_pos.ne', one_smul]
        ext v
        simp
      have hWsymm_eq : (Wcle.symm : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) =
          c⁻¹ • (Mcle.symm : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) := by
        refine ContinuousLinearMap.ext fun v ↦ ?_
        have hv := DFunLike.congr_fun hleft v
        have hv' := congrArg (fun y ↦ Wcle.symm y) hv
        change Wcle.symm (Wcle (c⁻¹ • Mcle.symm v)) = Wcle.symm v at hv'
        rw [Wcle.symm_apply_apply] at hv'
        exact hv'.symm
      change (Wcle.symm : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) = _
      rw [hWsymm_eq]
      dsimp only [Mcle]
      rw [Matrix.coe_toEuclideanCLE_symm]
      simp [c, inv_div]
    rw [hsymm (α + Pi.single j 1), hsymm α, ← Matrix.toEuclideanCLM_smul_real,
      ← Matrix.toEuclideanCLM_smul_real, Matrix.toEuclideanCLM_le_iff, Matrix.le_iff]
    have hcoeff_le :
        ((multiIndexFactorial (α + Pi.single j 1) : ℝ) /
          ((multiIndexDeg (α + Pi.single j 1)).factorial : ℝ)) ≤
          ((multiIndexFactorial α : ℝ) / ((multiIndexDeg α).factorial : ℝ)) := by
      rw [multiIndexFactorial_add_single, multiIndexDeg_add, multiIndexDeg_single,
        Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
      have hle_num : (α j + 1 : ℝ) ≤ (multiIndexDeg α + 1 : ℝ) := by
        have h : α j ≤ multiIndexDeg α := by
          rw [multiIndexDeg_def]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        exact_mod_cast Nat.add_le_add_right h 1
      have hfac1 : (0 : ℝ) < (multiIndexDeg α : ℝ) + 1 := by positivity
      have hfac2 : (0 : ℝ) < ((multiIndexDeg α).factorial : ℝ) := by positivity
      push_cast
      calc ((α j : ℝ) + 1) * (multiIndexFactorial α : ℝ) /
            (((multiIndexDeg α : ℝ) + 1) * ((multiIndexDeg α).factorial : ℝ))
          ≤ ((multiIndexDeg α : ℝ) + 1) * (multiIndexFactorial α : ℝ) /
            (((multiIndexDeg α : ℝ) + 1) * ((multiIndexDeg α).factorial : ℝ)) := by
            gcongr
        _ = (multiIndexFactorial α : ℝ) / ((multiIndexDeg α).factorial : ℝ) := by
            field_simp [hfac1.ne', hfac2.ne']
    have hsub : ((multiIndexFactorial α : ℝ) / ((multiIndexDeg α).factorial : ℝ)) • (M 0)⁻¹ -
        ((multiIndexFactorial (α + Pi.single j 1) : ℝ) /
          ((multiIndexDeg (α + Pi.single j 1)).factorial : ℝ)) • (M 0)⁻¹ =
        (((multiIndexFactorial α : ℝ) / ((multiIndexDeg α).factorial : ℝ)) -
          ((multiIndexFactorial (α + Pi.single j 1) : ℝ) /
            ((multiIndexDeg (α + Pi.single j 1)).factorial : ℝ))) • (M 0)⁻¹ := by
      ext a b; simp [Complex.real_smul]; ring
    rw [hsub]
    have hpsd0 : (M 0)⁻¹.PosSemidef := by
      have hinv : ((M 0)⁻¹).PosDef := (hMpos 0).inv
      exact hinv.posSemidef
    exact hpsd0.smul (sub_nonneg.mpr hcoeff_le)
  have hsq_le :
      ‖(B (α + Pi.single j 1) :
        EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ((B α).symm x)‖ ^ 2 ≤
        ‖x‖ ^ 2 := by
    have hdiff := ContinuousLinearMap.le_def.mp hle_op
    have hy_nn := ((ContinuousLinearMap.isPositive_iff_complex _).mp hdiff y).2
    have hre : RCLike.re ⟪((1 : ℝ) •
        ((B α : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
          (B α : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))) -
        ((B (α + Pi.single j 1) :
            EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)).adjoint ∘L
          (B (α + Pi.single j 1) :
            EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)))) y, y⟫_ℂ =
        ‖x‖ ^ 2 - ‖(B (α + Pi.single j 1) :
          EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ((B α).symm x)‖ ^ 2 := by
      rw [one_smul, sub_apply, inner_sub_left, map_sub, hnorm_y, hnorm_lhs]
    rw [hre] at hy_nn
    linarith
  have hsqrt := Real.sqrt_le_sqrt hsq_le
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at hsqrt
  change ‖(B (α + Pi.single j 1) :
      EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2)) ((B α).symm x)‖ ≤ 1 * ‖x‖
  rw [one_mul]
  exact hsqrt

/-- Non-vacuity witness (`d = 2`, `n = 2`) on `DiagonalHolomorphicRKHS` over $\mathbb{B}_2$. -/
theorem homogeneousBallKernel_witness :
    let H := DiagonalHolomorphicRKHS (unitBall 2)
      (homogeneousBallWeights 2 2 witnessHomogA witnessHomogA_posDef)
      (isConvergentDiagonalKernel_homogeneousBallWeights 2 witnessHomogA witnessHomogA_posDef
        (witnessHomog_conv 1))
      (isPositive_homogeneousBallWeights 2 2 witnessHomogA witnessHomogA_posDef)
    let H' := DiagonalHolomorphicRKHS (unitBall 2)
      (homogeneousBallWeights 2 2 witnessHomogA' witnessHomogA'_posDef)
      (isConvergentDiagonalKernel_homogeneousBallWeights 2 witnessHomogA' witnessHomogA'_posDef
        (witnessHomog_conv (Matrix.diagonal ![(2 : ℂ), (3 : ℂ)])))
      (isPositive_homogeneousBallWeights 2 2 witnessHomogA' witnessHomogA'_posDef)
    ∃ (hH : HasBoundedCoordMul (Ω := unitBall 2) H)
      (hH' : HasBoundedCoordMul (Ω := unitBall 2) H'),
      IsUnitaryHomogeneous (coordMulTuple (Ω := unitBall 2) H hH) ∧
      ContinuousLinearMap.AreSimilarTuple
        (coordMulTuple (Ω := unitBall 2) H hH)
        (coordMulTuple (Ω := unitBall 2) H' hH') := by
  have hH := witnessHomog_hasBoundedCoordMul (M := witnessHomogA) (fun _ ↦ rfl)
    witnessHomogA_posDef (witnessHomog_conv 1)
  have hH' := witnessHomog_hasBoundedCoordMul (M := witnessHomogA') (fun _ ↦ rfl)
    witnessHomogA'_posDef (witnessHomog_conv (Matrix.diagonal ![(2 : ℂ), (3 : ℂ)]))
  have hK := (kernel_diagonalHolomorphicRKHS (unitBall 2)
    (homogeneousBallWeights 2 2 witnessHomogA witnessHomogA_posDef)
    (isConvergentDiagonalKernel_homogeneousBallWeights 2 witnessHomogA witnessHomogA_posDef
      (witnessHomog_conv 1))
    (isPositive_homogeneousBallWeights 2 2 witnessHomogA witnessHomogA_posDef)).trans
    (diagonalKernel_homogeneousBallWeights_eq 2 witnessHomogA witnessHomogA_posDef
      (witnessHomog_conv 1))
  have hK' := (kernel_diagonalHolomorphicRKHS (unitBall 2)
    (homogeneousBallWeights 2 2 witnessHomogA' witnessHomogA'_posDef)
    (isConvergentDiagonalKernel_homogeneousBallWeights 2 witnessHomogA' witnessHomogA'_posDef
      (witnessHomog_conv (Matrix.diagonal ![(2 : ℂ), (3 : ℂ)])))
    (isPositive_homogeneousBallWeights 2 2 witnessHomogA' witnessHomogA'_posDef)).trans
    (diagonalKernel_homogeneousBallWeights_eq 2 witnessHomogA' witnessHomogA'_posDef
      (witnessHomog_conv (Matrix.diagonal ![(2 : ℂ), (3 : ℂ)])))
  refine ⟨hH, hH', homogeneousBallKernel_isUnitaryHomogeneous hK hH, ?_⟩
  rw [homogeneousBallKernel_areSimilarTuple_iff 2 witnessHomogA_posDef witnessHomogA'_posDef
    (witnessHomog_conv 1) (witnessHomog_conv (Matrix.diagonal ![(2 : ℂ), (3 : ℂ)]))
    hK hK' hH hH']
  refine ⟨1, isUnit_one, 1, one_pos, 3, by norm_num, fun m ↦ ?_⟩
  simp only [Matrix.conjTranspose_one, Matrix.mul_one, witnessHomogA, witnessHomogA']
  refine ⟨?_, ?_⟩
  · have hsub : Matrix.diagonal ![(2 : ℂ), (3 : ℂ)] -
        ((1 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = Matrix.diagonal ![1, 2] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp <;> norm_num
    rw [Matrix.le_iff, hsub, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp
  · have hsub : ((3 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) -
        Matrix.diagonal ![(2 : ℂ), (3 : ℂ)] = Matrix.diagonal ![1, 0] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp; norm_num
    rw [Matrix.le_iff, hsub, Matrix.posSemidef_diagonal_iff]
    intro i; fin_cases i <;> simp

end HomogeneousBall

end RKHS

end Papers.arxiv_2401_12144
