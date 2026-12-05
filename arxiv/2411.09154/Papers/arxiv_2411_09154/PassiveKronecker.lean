module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yuan Liu, Ruichen Zhang, Ruihong Jiang, Yongdong Zhu, Huimin Hu, Qiang Ni, Zesong Fei, and
Dusit Niyato, "STAR-RIS Enabled ISAC Systems: Joint Rate Splitting and Beamforming
Optimization", arXiv:2411.09154 (v1), https://arxiv.org/abs/2411.09154v1. Original paper
copyright (c) 2024 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2411_09154.ActiveBeamforming
public import PaperLib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.Analysis.Matrix.Order

/-!
# Passive STAR-RIS Channel Lifting, Kronecker Quartic Identities, and MM Majorizer

Formalization of the $(M+1)$-dimensional STAR-RIS transmission/reflection lifting, Kronecker-product
quartic-to-quadratic reformulation of the sensing SINR Dinkelbach objective, real-valued block
lifting, matrix un-vectorization identity, and Hermitian majorant spectral conditions from Section
III-B of `arXiv:2411.09154v1`, built over `Mathlib.LinearAlgebra.Matrix.Vec` (`Matrix.vec`) and
`PaperLib.Optimization.MajorizationMinimization.Quadratic` (`Matrix.hermQuadForm`).

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_09154.starRisTransVec`,
  `Papers.arxiv_2411_09154.starRisReflVec`,
  `Papers.arxiv_2411_09154.starRisTransMat`,
  `Papers.arxiv_2411_09154.starRisReflMat`,
  `Papers.arxiv_2411_09154.channelLiftMatrix`: $(M+1)$-dimensional lifted STAR-RIS vectors,
  rank-one outer products, and effective channel factorizations.
- `Papers.arxiv_2411_09154.passiveA1`,
  `Papers.arxiv_2411_09154.passiveB1`,
  `Papers.arxiv_2411_09154.passiveAi1`,
  `Papers.arxiv_2411_09154.passiveBi1`,
  `Papers.arxiv_2411_09154.trace_mul_hermitian_mul_eq_kronecker`,
  `Papers.arxiv_2411_09154.trace_targetSensingMatrix_eq_quartic`,
  `Papers.arxiv_2411_09154.dinkelbachObj_eq_kroneckerQuad`: repaired quartic sensing matrices and
  Kronecker quadratic identity via `Matrix.vec`.
- `Papers.arxiv_2411_09154.realLiftVec`,
  `Papers.arxiv_2411_09154.realLiftMatrix`,
  `Papers.arxiv_2411_09154.re_dotProduct_mulVec_eq_realLift`,
  `Papers.arxiv_2411_09154.unvecFirstOrderMatrix`,
  `Papers.arxiv_2411_09154.trace_mul_unvecFirstOrderMatrix_add_conjTranspose`,
  `Papers.arxiv_2411_09154.passiveClutterKroneckerMatrix`,
  `Papers.arxiv_2411_09154.isHermitian_passiveKroneckerMatrix`,
  `Papers.arxiv_2411_09154.isHermitian_passiveClutterKroneckerMatrix`,
  `Papers.arxiv_2411_09154.posSemidef_passiveClutterKronecker_sub`: real-valued lifting, matrix
  un-vectorization, and Hermitian / Loewner majorization conditions for
  `Matrix.IsHermitian.isMajorizerOn_quadMajorant_iff`.

## Source correspondence

- Channel lifting, quartic/Kronecker identities, and passive sensing matrices `(25)`–`(28)`
  (`\label{At_sense}`,
  `TCCN-double_column.tex:1098-1167`): `starRisTransVec`, `channelLiftMatrix`, `passiveA1`,
  `passiveB1`, `passiveAi1`, `passiveBi1`, `trace_targetSensingMatrix_eq_quartic`,
  `dinkelbachObj_eq_kroneckerQuad`.
- Real-valued lifting, un-vectorization, and MM surrogate `(29)`–`(33)`
  (`\label{objectvie_sense_first_order}`, `TCCN-double_column.tex:1168-1237`): `realLiftVec`,
  `realLiftMatrix`, `unvecFirstOrderMatrix`, `passiveClutterKroneckerMatrix`,
  `posSemidef_passiveClutterKronecker_sub`.

## Source notes

- Display `\label{A1B1}` (`TCCN-double_column.tex:1118-1146`) omits $\mathbf{A}(\theta_0)$ and
  $\mathbf{A}(\theta_i)$ around $\mathbf{Q}$; `passiveB1` and `passiveBi1` restore
  $\mathbf{A}(\theta_0)\mathbf{Q}\mathbf{A}(\theta_0)^H$ and
  $\mathbf{A}(\theta_i)\mathbf{Q}\mathbf{A}(\theta_i)^H$.
- Display `\label{objectvie_sense_first_order}` (`TCCN-double_column.tex:1170-1179`) applies
  un-augmented first-order Taylor linearization to an indefinite difference-of-convex Kronecker
  matrix; `passiveClutterKroneckerMatrix` supplies the Hermitian majorizing matrix for
  `Matrix.IsHermitian.isMajorizerOn_quadMajorant_iff`. See `PassiveErrata.lean`.
-/

public section

namespace Papers.arxiv_2411_09154

open scoped Matrix ComplexConjugate ComplexOrder Kronecker

/-! ### 1. Lifted STAR-RIS Vectors, Outer Products, and Effective Channel Factorizations -/

section ChannelLifting

variable {N M K I : ℕ}

/-- Lifted $(M+1)$-dimensional STAR-RIS transmission vector
$\bm{\nu}_t = [\sqrt{\beta_1^{\mathrm{t}}}e^{j\theta_1^{\mathrm{t}}}, \dots,
\sqrt{\beta_M^{\mathrm{t}}}e^{j\theta_M^{\mathrm{t}}}, 1]^T$. -/
noncomputable def starRisTransVec (Φ : StarRisElements M) : Fin (M + 1) → ℂ :=
  Fin.snoc Φ.transDiag 1

/-- Lifted $(M+1)$-dimensional STAR-RIS reflection vector
$\bm{\nu}_r = [\sqrt{\beta_1^{\mathrm{r}}}e^{j\theta_1^{\mathrm{r}}}, \dots,
\sqrt{\beta_M^{\mathrm{r}}}e^{j\theta_M^{\mathrm{r}}}, 1]^T$. -/
noncomputable def starRisReflVec (Φ : StarRisElements M) : Fin (M + 1) → ℂ :=
  Fin.snoc Φ.reflDiag 1

lemma starRisTransVec_def (Φ : StarRisElements M) :
    starRisTransVec Φ = Fin.snoc Φ.transDiag 1 := by
  rfl

lemma starRisReflVec_def (Φ : StarRisElements M) :
    starRisReflVec Φ = Fin.snoc Φ.reflDiag 1 := by
  rfl

@[simp, grind =] lemma starRisTransVec_castSucc (Φ : StarRisElements M) (m : Fin M) :
    starRisTransVec Φ (Fin.castSucc m) = Φ.transDiag m := by
  simp [starRisTransVec_def]

@[simp, grind =] lemma starRisTransVec_last (Φ : StarRisElements M) :
    starRisTransVec Φ (Fin.last M) = 1 := by
  simp [starRisTransVec_def]

@[simp, grind =] lemma starRisReflVec_castSucc (Φ : StarRisElements M) (m : Fin M) :
    starRisReflVec Φ (Fin.castSucc m) = Φ.reflDiag m := by
  simp [starRisReflVec_def]

@[simp, grind =] lemma starRisReflVec_last (Φ : StarRisElements M) :
    starRisReflVec Φ (Fin.last M) = 1 := by
  simp [starRisReflVec_def]

/-- Rank-one lifted STAR-RIS transmission covariance $\mathbf{V}_{\mathrm{t}} =
\bm{\nu}_t \bm{\nu}_t^H \in \mathbb{C}^{(M+1) \times (M+1)}$. -/
noncomputable def starRisTransMat (Φ : StarRisElements M) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  Matrix.vecMulVec (starRisTransVec Φ) (star (starRisTransVec Φ))

/-- Rank-one lifted STAR-RIS reflection covariance $\mathbf{V}_{\mathrm{r}} =
\bm{\nu}_r \bm{\nu}_r^H \in \mathbb{C}^{(M+1) \times (M+1)}$. -/
noncomputable def starRisReflMat (Φ : StarRisElements M) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  Matrix.vecMulVec (starRisReflVec Φ) (star (starRisReflVec Φ))

lemma starRisTransMat_def (Φ : StarRisElements M) :
    starRisTransMat Φ = Matrix.vecMulVec (starRisTransVec Φ) (star (starRisTransVec Φ)) := by
  rfl

lemma starRisReflMat_def (Φ : StarRisElements M) :
    starRisReflMat Φ = Matrix.vecMulVec (starRisReflVec Φ) (star (starRisReflVec Φ)) := by
  rfl

@[simp, grind =] lemma starRisTransMat_apply (Φ : StarRisElements M) (i j : Fin (M + 1)) :
    starRisTransMat Φ i j = starRisTransVec Φ i * star (starRisTransVec Φ j) := by
  rfl

@[simp, grind =] lemma starRisReflMat_apply (Φ : StarRisElements M) (i j : Fin (M + 1)) :
    starRisReflMat Φ i j = starRisReflVec Φ i * star (starRisReflVec Φ j) := by
  rfl

/-- `starRisTransMat Φ` is positive semidefinite. -/
theorem posSemidef_starRisTransMat (Φ : StarRisElements M) :
    (starRisTransMat Φ).PosSemidef := by
  rw [starRisTransMat_def]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- `starRisReflMat Φ` is positive semidefinite. -/
theorem posSemidef_starRisReflMat (Φ : StarRisElements M) :
    (starRisReflMat Φ).PosSemidef := by
  rw [starRisReflMat_def]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- `starRisTransMat Φ` is nonzero (its `(Fin.last M, Fin.last M)` entry equals `1`). -/
theorem starRisTransMat_ne_zero (Φ : StarRisElements M) : starRisTransMat Φ ≠ 0 := by
  intro h
  have h1 : starRisTransMat Φ (Fin.last M) (Fin.last M) = 1 := by
    simp [starRisTransMat_apply]
  rw [h] at h1
  simp at h1

/-- `starRisReflMat Φ` is nonzero (its `(Fin.last M, Fin.last M)` entry equals `1`). -/
theorem starRisReflMat_ne_zero (Φ : StarRisElements M) : starRisReflMat Φ ≠ 0 := by
  intro h
  have h1 : starRisReflMat Φ (Fin.last M) (Fin.last M) = 1 := by
    simp [starRisReflMat_apply]
  rw [h] at h1
  simp at h1

/-- `starRisTransMat Φ` has rank `1`. -/
theorem rank_starRisTransMat (Φ : StarRisElements M) : (starRisTransMat Φ).rank = 1 := by
  rw [starRisTransMat_def]
  refine rank_vecMulVec_self_star_eq_one fun h ↦ ?_
  have h1 : starRisTransVec Φ (Fin.last M) = 0 := congrFun h (Fin.last M)
  simp at h1

/-- `starRisReflMat Φ` has rank `1`. -/
theorem rank_starRisReflMat (Φ : StarRisElements M) : (starRisReflMat Φ).rank = 1 := by
  rw [starRisReflMat_def]
  refine rank_vecMulVec_self_star_eq_one fun h ↦ ?_
  have h1 : starRisReflVec Φ (Fin.last M) = 0 := congrFun h (Fin.last M)
  simp at h1

/-- Augmented channel matrix $[\mathbf{H}_{\mathrm{br}} \mathrm{diag}(\mathbf{h}_R),
\mathbf{h}_B] \in \mathbb{C}^{N \times (M+1)}$. -/
noncomputable def channelLiftMatrix (Hbr : Matrix (Fin N) (Fin M) ℂ) (hR : Fin M → ℂ)
    (hB : Fin N → ℂ) : Matrix (Fin N) (Fin (M + 1)) ℂ :=
  Matrix.of fun n j ↦ Fin.lastCases (hB n) (fun m ↦ Hbr n m * hR m) j

lemma channelLiftMatrix_def (Hbr : Matrix (Fin N) (Fin M) ℂ) (hR : Fin M → ℂ) (hB : Fin N → ℂ) :
    channelLiftMatrix Hbr hR hB =
      Matrix.of fun n j ↦ Fin.lastCases (hB n) (fun m ↦ Hbr n m * hR m) j := by
  rfl

@[simp, grind =] lemma channelLiftMatrix_castSucc (Hbr : Matrix (Fin N) (Fin M) ℂ) (hR : Fin M → ℂ)
    (hB : Fin N → ℂ) (n : Fin N) (m : Fin M) :
    channelLiftMatrix Hbr hR hB n (Fin.castSucc m) = Hbr n m * hR m := by
  simp [channelLiftMatrix_def]

@[simp, grind =] lemma channelLiftMatrix_last (Hbr : Matrix (Fin N) (Fin M) ℂ) (hR : Fin M → ℂ)
    (hB : Fin N → ℂ) (n : Fin N) :
    channelLiftMatrix Hbr hR hB n (Fin.last M) = hB n := by
  simp [channelLiftMatrix_def]

/-- Multiplying `channelLiftMatrix Hbr hR hB` by `Fin.snoc d 1` recovers
$\mathbf{h}_B + \mathbf{H}_{\mathrm{br}} \mathrm{diag}(\mathbf{d}) \mathbf{h}_R$. -/
theorem channelLiftMatrix_mulVec_snoc (Hbr : Matrix (Fin N) (Fin M) ℂ) (hR : Fin M → ℂ)
    (hB : Fin N → ℂ) (d : Fin M → ℂ) :
    channelLiftMatrix Hbr hR hB *ᵥ Fin.snoc d 1 = hB + Hbr *ᵥ (Matrix.diagonal d *ᵥ hR) := by
  ext n
  simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
  rw [Fin.sum_univ_castSucc]
  simp only [channelLiftMatrix_castSucc, channelLiftMatrix_last, Fin.snoc_castSucc,
    Fin.snoc_last, mul_one]
  rw [add_comm]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  simp [Matrix.diagonal_apply]
  ring

/-- Effective target channel factorization:
$\mathbf{h}_{\mathrm{t}} = [\mathbf{H}_{\mathrm{br}}\mathrm{diag}(\mathbf{h}_{\mathrm{rt}}),
\mathbf{h}_{\mathrm{bt}}] \bm{\nu}_t$. -/
theorem effectiveTargetChannel_eq_channelLiftMatrix_mulVec (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) :
    effectiveTargetChannel net Φ =
      channelLiftMatrix net.Hbr net.hRt net.hBt *ᵥ starRisTransVec Φ := by
  rw [effectiveTargetChannel_def, starRisTransVec_def, StarRisElements.transMatrix_def,
    channelLiftMatrix_mulVec_snoc]

/-- Effective scatterer channel factorization:
$\mathbf{h}_i = [\mathbf{H}_{\mathrm{br}}\mathrm{diag}(\mathbf{h}_{\mathrm{ri}}),
\mathbf{h}_{\mathrm{bi}}] \bm{\nu}_t$. -/
theorem effectiveScatterChannel_eq_channelLiftMatrix_mulVec (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (i : Fin I) :
    effectiveScatterChannel net Φ i =
      channelLiftMatrix net.Hbr (net.hRi i) (net.hBi i) *ᵥ starRisTransVec Φ := by
  rw [effectiveScatterChannel_def, starRisTransVec_def, StarRisElements.transMatrix_def,
    channelLiftMatrix_mulVec_snoc]

/-- Effective GT channel factorization:
$\mathbf{h}_k = [\mathbf{H}_{\mathrm{br}}\mathrm{diag}(\mathbf{h}_{\mathrm{r}k}),
\mathbf{h}_{\mathrm{b}k}] \bm{\nu}_r$. -/
theorem effectiveGtChannel_eq_channelLiftMatrix_mulVec (net : IsacNetwork N M K I)
    (Φ : StarRisElements M) (k : Fin K) :
    effectiveGtChannel net Φ k =
      channelLiftMatrix net.Hbr (net.hRk k) (net.hBk k) *ᵥ starRisReflVec Φ := by
  rw [effectiveGtChannel_def, starRisReflVec_def, StarRisElements.reflMatrix_def,
    channelLiftMatrix_mulVec_snoc]

end ChannelLifting

/-! ### 2. Repaired Passive Sensing Matrices, Quartic Form, and Kronecker Identities -/

section PassiveKronecker

variable {N M K I : ℕ}

/-- Target norm Gram matrix $\mathbf{A}_1 \in \mathbb{C}^{(M+1) \times (M+1)}$. -/
noncomputable def passiveA1 (net : IsacNetwork N M K I) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  let Gt := channelLiftMatrix net.Hbr net.hRt net.hBt
  Gtᴴ * Gt

lemma passiveA1_def (net : IsacNetwork N M K I) :
    passiveA1 net =
      (channelLiftMatrix net.Hbr net.hRt net.hBt)ᴴ *
        channelLiftMatrix net.Hbr net.hRt net.hBt := by
  rfl

/-- Repaired target radar response Gram matrix $\mathbf{B}_1 \in \mathbb{C}^{(M+1) \times (M+1)}$,
including $\mathbf{A}(\theta_0)\mathbf{Q}\mathbf{A}(\theta_0)^H$. -/
noncomputable def passiveB1 (net : IsacNetwork N M K I) (Q : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  let Gt := channelLiftMatrix net.Hbr net.hRt net.hBt
  let A0 := targetResponse N net.beta0 net.theta0
  Gtᴴ * (A0 * Q * A0ᴴ) * Gt

lemma passiveB1_def (net : IsacNetwork N M K I) (Q : Matrix (Fin N) (Fin N) ℂ) :
    passiveB1 net Q =
      (channelLiftMatrix net.Hbr net.hRt net.hBt)ᴴ *
        (targetResponse N net.beta0 net.theta0 * Q * (targetResponse N net.beta0 net.theta0)ᴴ) *
        channelLiftMatrix net.Hbr net.hRt net.hBt := by
  rfl

/-- Scatterer norm Gram matrix $\mathbf{A}_{i1} \in \mathbb{C}^{(M+1) \times (M+1)}$. -/
noncomputable def passiveAi1 (net : IsacNetwork N M K I) (i : Fin I) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  let Gi := channelLiftMatrix net.Hbr (net.hRi i) (net.hBi i)
  Giᴴ * Gi

lemma passiveAi1_def (net : IsacNetwork N M K I) (i : Fin I) :
    passiveAi1 net i =
      (channelLiftMatrix net.Hbr (net.hRi i) (net.hBi i))ᴴ *
        channelLiftMatrix net.Hbr (net.hRi i) (net.hBi i) := by
  rfl

/-- Repaired scatterer radar response Gram matrix $\mathbf{B}_{i1} \in
\mathbb{C}^{(M+1) \times (M+1)}$, including $\mathbf{A}(\theta_i)\mathbf{Q}\mathbf{A}(\theta_i)^H$.
-/
noncomputable def passiveBi1 (net : IsacNetwork N M K I) (Q : Matrix (Fin N) (Fin N) ℂ)
    (i : Fin I) : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  let Gi := channelLiftMatrix net.Hbr (net.hRi i) (net.hBi i)
  let Ai := targetResponse N (net.betaI i) (net.thetaI i)
  Giᴴ * (Ai * Q * Aiᴴ) * Gi

lemma passiveBi1_def (net : IsacNetwork N M K I) (Q : Matrix (Fin N) (Fin N) ℂ) (i : Fin I) :
    passiveBi1 net Q i =
      (channelLiftMatrix net.Hbr (net.hRi i) (net.hBi i))ᴴ *
        (targetResponse N (net.betaI i) (net.thetaI i) * Q *
          (targetResponse N (net.betaI i) (net.thetaI i))ᴴ) *
        channelLiftMatrix net.Hbr (net.hRi i) (net.hBi i) := by
  rfl

/-- `passiveA1 net` is positive semidefinite. -/
theorem passiveA1_posSemidef (net : IsacNetwork N M K I) : (passiveA1 net).PosSemidef := by
  rw [passiveA1_def]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- `passiveB1 net Q` is positive semidefinite whenever `Q.PosSemidef`. -/
theorem passiveB1_posSemidef (net : IsacNetwork N M K I) {Q : Matrix (Fin N) (Fin N) ℂ}
    (hQ : Q.PosSemidef) : (passiveB1 net Q).PosSemidef := by
  rw [passiveB1_def]
  exact (hQ.mul_mul_conjTranspose_same _).conjTranspose_mul_mul_same _

/-- `passiveAi1 net i` is positive semidefinite. -/
theorem passiveAi1_posSemidef (net : IsacNetwork N M K I) (i : Fin I) :
    (passiveAi1 net i).PosSemidef := by
  rw [passiveAi1_def]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- `passiveBi1 net Q i` is positive semidefinite whenever `Q.PosSemidef`. -/
theorem passiveBi1_posSemidef (net : IsacNetwork N M K I) {Q : Matrix (Fin N) (Fin N) ℂ}
    (hQ : Q.PosSemidef) (i : Fin I) : (passiveBi1 net Q i).PosSemidef := by
  rw [passiveBi1_def]
  exact (hQ.mul_mul_conjTranspose_same _).conjTranspose_mul_mul_same _

/-- Quadratic form identity `(star v) ⬝ᵥ ((Gᴴ * M * G) *ᵥ v) = (star (G *ᵥ v)) ⬝ᵥ (M *ᵥ (G *ᵥ v))`.
-/
theorem quad_conjTranspose_mul_mul {m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix m n ℂ) (M : Matrix m m ℂ) (v : n → ℂ) :
    star v ⬝ᵥ ((Gᴴ * M * G) *ᵥ v) = star (G *ᵥ v) ⬝ᵥ (M *ᵥ (G *ᵥ v)) := by
  rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec]
  congr 1
  ext j
  simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply,
    star_sum, star_mul']
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

private lemma quad_conjTranspose_mul_self {m n : Type*} [Fintype m] [Fintype n]
    (G : Matrix m n ℂ) (v : n → ℂ) :
    star v ⬝ᵥ ((Gᴴ * G) *ᵥ v) = ((∑ i : m, Complex.normSq ((G *ᵥ v) i) : ℝ) : ℂ) := by
  classical
  have h := quad_conjTranspose_mul_mul G (1 : Matrix m m ℂ) v
  rw [Matrix.mul_one, Matrix.one_mulVec] at h
  rw [h]
  simp only [dotProduct, Pi.star_apply, RCLike.star_def, mul_comm, Complex.mul_conj,
    Complex.ofReal_sum]

private lemma vecMulVec_mulVec {n : Type*} [Fintype n] (ν w x : n → ℂ) :
    Matrix.vecMulVec ν w *ᵥ x = (w ⬝ᵥ x) • ν := by
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Pi.smul_apply, smul_eq_mul,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma trace_smul_real_re {n : Type*} [Fintype n] (r : ℝ) (M : Matrix n n ℂ) :
    (((r : ℂ) • M).trace).re = r * (M.trace).re := by
  rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

private lemma trace_sensingTerm_re (σSqr : ℝ) (h : Fin N → ℂ) (A Q : Matrix (Fin N) (Fin N) ℂ) :
    ((((1 / σSqr : ℝ) : ℂ) •
      (Matrix.vecMulVec h (star h) * Matrix.vecMulVec h (star h) * (A * Q * Aᴴ))).trace).re =
      (1 / σSqr) * ((∑ n : Fin N, Complex.normSq (h n)) *
        ((Matrix.vecMulVec h (star h) * (A * Q * Aᴴ)).trace).re) := by
  have hsq : Matrix.vecMulVec h (star h) * Matrix.vecMulVec h (star h) =
      ((∑ n : Fin N, Complex.normSq (h n) : ℝ) : ℂ) • Matrix.vecMulVec h (star h) := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply, Matrix.smul_apply,
      smul_eq_mul, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hk : star (h k) * h k = (Complex.normSq (h k) : ℂ) := by
      rw [RCLike.star_def, mul_comm, Complex.mul_conj]
    calc h i * star (h k) * (h k * star (h j))
        = (star (h k) * h k) * (h i * star (h j)) := by ring
      _ = (Complex.normSq (h k) : ℂ) * (h i * star (h j)) := by rw [hk]
  rw [hsq, smul_mul_assoc, trace_smul_real_re, trace_smul_real_re, mul_assoc]

/-- Trace of `vecMulVec h (star h) * M` over any finite index type `n`. -/
theorem trace_vecMulVec_mul_gen {n : Type*} [Fintype n] (h : n → ℂ) (M : Matrix n n ℂ) :
    (Matrix.vecMulVec h (star h) * M).trace = star h ⬝ᵥ (M *ᵥ h) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.vecMulVec_apply,
    Pi.star_apply, dotProduct, Matrix.mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private lemma trace_gram_rankOne_mul_gram_rankOne {n : Type*} [Fintype n]
    (A B : Matrix n n ℂ) (ν : n → ℂ) :
    let V := Matrix.vecMulVec ν (star ν)
    (A * V * B * V).trace = (star ν ⬝ᵥ (A *ᵥ ν)) * (star ν ⬝ᵥ (B *ᵥ ν)) := by
  intro V
  rw [Matrix.trace_mul_comm (A * V * B) V]
  dsimp only [V]
  rw [trace_vecMulVec_mul_gen, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, vecMulVec_mulVec,
    Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul, mul_comm]

lemma trace_mul_hermitian_mul_eq_kronecker_right {n : Type*} [Fintype n]
    (E Y F X : Matrix n n ℂ) (hX : X.IsHermitian) :
    (E * Y * F * X).trace = star (Matrix.vec X) ⬝ᵥ ((Fᵀ ⊗ₖ E) *ᵥ Matrix.vec Y) := by
  rw [Matrix.kronecker_mulVec_vec, Matrix.transpose_transpose, Matrix.star_vec_dotProduct_vec,
    hX.eq, Matrix.trace_mul_comm]

/-- Kronecker-product trace identity: for any Hermitian matrix $\mathbf{X} \in
\mathbb{C}^{n \times n}$ and $\mathbf{E}, \mathbf{F} \in \mathbb{C}^{n \times n}$,
$\mathrm{Tr}(\mathbf{E} \mathbf{X} \mathbf{F} \mathbf{X}) =
\mathrm{vec}(\mathbf{X})^H (\mathbf{F}^T \otimes \mathbf{E}) \mathrm{vec}(\mathbf{X})$. -/
theorem trace_mul_hermitian_mul_eq_kronecker {n : Type*} [Fintype n]
    (E X F : Matrix n n ℂ) (hX : X.IsHermitian) :
    (E * X * F * X).trace = star (Matrix.vec X) ⬝ᵥ ((Fᵀ ⊗ₖ E) *ᵥ Matrix.vec X) :=
  trace_mul_hermitian_mul_eq_kronecker_right E X F X hX

/-- Quartic and Kronecker identities for target sensing power $\mathrm{Tr}(\mathbf{A}_t)$. -/
theorem trace_targetSensingMatrix_eq_quartic (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (Q : Matrix (Fin N) (Fin N) ℂ) :
    let Vt := starRisTransMat Φ
    ((targetSensingMatrix net Φ Q).trace).re =
      (1 / net.sigmaSqr) *
        ((passiveA1 net * Vt * passiveB1 net Q * Vt).trace).re ∧
    ((targetSensingMatrix net Φ Q).trace).re =
      (1 / net.sigmaSqr) *
        (star (Matrix.vec Vt) ⬝ᵥ
          (((passiveB1 net Q)ᵀ ⊗ₖ passiveA1 net) *ᵥ Matrix.vec Vt)).re := by
  intro Vt
  have hquartic : ((targetSensingMatrix net Φ Q).trace).re =
      (1 / net.sigmaSqr) * ((passiveA1 net * Vt * passiveB1 net Q * Vt).trace).re := by
    dsimp only [Vt]
    rw [targetSensingMatrix_def, starRisTransMat_def, trace_sensingTerm_re]
    congr 1
    rw [trace_gram_rankOne_mul_gram_rankOne, effectiveTargetChannel_eq_channelLiftMatrix_mulVec]
    rw [passiveA1_def, quad_conjTranspose_mul_self, passiveB1_def, quad_conjTranspose_mul_mul,
      trace_vecMulVec_mul, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  refine ⟨hquartic, ?_⟩
  rw [hquartic, trace_mul_hermitian_mul_eq_kronecker _ _ _
    (posSemidef_starRisTransMat Φ).isHermitian]

/-- Kronecker-product matrix $\mathbf{F} = \sum_{i=1}^I \frac{\omega}{\sigma_s^2}
(\mathbf{B}_{i1}^T \otimes \mathbf{A}_{i1}) - \frac{1}{\sigma_s^2}
(\mathbf{B}_1^T \otimes \mathbf{A}_1)$. -/
noncomputable def passiveKroneckerMatrix (net : IsacNetwork N M K I) (ω : ℝ)
    (Q : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (M + 1) × Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℂ :=
  (∑ i : Fin I, ((ω / net.sigmaSqr : ℝ) : ℂ) •
      ((passiveBi1 net Q i)ᵀ ⊗ₖ passiveAi1 net i)) -
    ((1 / net.sigmaSqr : ℝ) : ℂ) • ((passiveB1 net Q)ᵀ ⊗ₖ passiveA1 net)

lemma passiveKroneckerMatrix_def (net : IsacNetwork N M K I) (ω : ℝ)
    (Q : Matrix (Fin N) (Fin N) ℂ) :
    passiveKroneckerMatrix net ω Q =
      (∑ i : Fin I, ((ω / net.sigmaSqr : ℝ) : ℂ) •
          ((passiveBi1 net Q i)ᵀ ⊗ₖ passiveAi1 net i)) -
        ((1 / net.sigmaSqr : ℝ) : ℂ) • ((passiveB1 net Q)ᵀ ⊗ₖ passiveA1 net) := by
  rfl

private lemma dotProduct_smul_real_re {α : Type*} [Fintype α] (r : ℝ) (u : α → ℂ)
    (M : Matrix α α ℂ) (v : α → ℂ) :
    (star u ⬝ᵥ (((r : ℂ) • M) *ᵥ v)).re = r * (star u ⬝ᵥ (M *ᵥ v)).re := by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

/-- Exact Kronecker quadratic reformulation of the Dinkelbach objective:
$f_{\mathrm{Dink}}(\omega, \mathbf{Q}, \mathbf{\Phi}_{\mathrm{t}}) =
\Re(\widehat{\boldsymbol{\nu}}_t^H \mathbf{F} \widehat{\boldsymbol{\nu}}_t) + \omega N$. -/
theorem dinkelbachObj_eq_kroneckerQuad (net : IsacNetwork N M K I) (Φ : StarRisElements M)
    (ω : ℝ) (Q : Matrix (Fin N) (Fin N) ℂ) :
    let vHat := Matrix.vec (starRisTransMat Φ)
    dinkelbachObj net Φ ω Q =
      (star vHat ⬝ᵥ (passiveKroneckerMatrix net ω Q *ᵥ vHat)).re + ω * (N : ℝ) := by
  intro vHat
  have hAt := (trace_targetSensingMatrix_eq_quartic net Φ Q).2
  have hBt :
      ((clutterSensingMatrix net Φ Q + 1).trace).re =
        (∑ i : Fin I, (1 / net.sigmaSqr) *
          (star vHat ⬝ᵥ (((passiveBi1 net Q i)ᵀ ⊗ₖ passiveAi1 net i) *ᵥ vHat)).re) + (N : ℝ) := by
    rw [clutterSensingMatrix_def, Matrix.trace_add, Matrix.trace_sum, Complex.add_re,
      Complex.re_sum]
    have h1 : ((1 : Matrix (Fin N) (Fin N) ℂ).trace).re = (N : ℝ) := by simp
    rw [h1]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [vHat]
    rw [← trace_mul_hermitian_mul_eq_kronecker (passiveAi1 net i) (starRisTransMat Φ)
      (passiveBi1 net Q i) (posSemidef_starRisTransMat Φ).isHermitian]
    rw [starRisTransMat_def, trace_sensingTerm_re, trace_gram_rankOne_mul_gram_rankOne,
      effectiveScatterChannel_eq_channelLiftMatrix_mulVec, passiveAi1_def,
      quad_conjTranspose_mul_self, passiveBi1_def, quad_conjTranspose_mul_mul, trace_vecMulVec_mul,
      Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [dinkelbachObj_def, hAt, hBt, passiveKroneckerMatrix_def, Matrix.sub_mulVec,
    dotProduct_sub, Complex.sub_re, dotProduct_smul_real_re]
  have hsum_kron :
      (star vHat ⬝ᵥ ((∑ i : Fin I, ((ω / net.sigmaSqr : ℝ) : ℂ) •
        ((passiveBi1 net Q i)ᵀ ⊗ₖ passiveAi1 net i)) *ᵥ vHat)).re =
        ω * ∑ i : Fin I, (1 / net.sigmaSqr) *
          (star vHat ⬝ᵥ (((passiveBi1 net Q i)ᵀ ⊗ₖ passiveAi1 net i) *ᵥ vHat)).re := by
    simp only [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum, dotProduct_smul_real_re,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum_kron]
  ring

end PassiveKronecker

/-! ### 3. Real-Valued Lifting, Un-Vectorization, and MM Majorization -/

section RealLiftAndMM

variable {N M K I : ℕ}

/-- Real-valued vector lifting: $\overrightarrow{\mathbf{v}} =
[\Re(\mathbf{v})^T, \Im(\mathbf{v})^T]^T$. -/
def realLiftVec {α : Type*} (v : α → ℂ) : α ⊕ α → ℝ :=
  Sum.elim (fun i ↦ (v i).re) (fun i ↦ (v i).im)

lemma realLiftVec_def {α : Type*} (v : α → ℂ) :
    realLiftVec v = Sum.elim (fun i ↦ (v i).re) (fun i ↦ (v i).im) := by
  rfl

@[simp, grind =] lemma realLiftVec_inl {α : Type*} (v : α → ℂ) (i : α) :
    realLiftVec v (Sum.inl i) = (v i).re := by
  rfl

@[simp, grind =] lemma realLiftVec_inr {α : Type*} (v : α → ℂ) (i : α) :
    realLiftVec v (Sum.inr i) = (v i).im := by
  rfl

/-- Real-valued block matrix lifting:
$\overrightarrow{\mathbf{F}} = \begin{bmatrix} \Re(\mathbf{F}) & -\Im(\mathbf{F}) \\
\Im(\mathbf{F}) & \Re(\mathbf{F}) \end{bmatrix}$. -/
def realLiftMatrix {α : Type*} (F : Matrix α α ℂ) : Matrix (α ⊕ α) (α ⊕ α) ℝ :=
  Matrix.fromBlocks (F.map Complex.re) (-F.map Complex.im)
    (F.map Complex.im) (F.map Complex.re)

lemma realLiftMatrix_def {α : Type*} (F : Matrix α α ℂ) :
    realLiftMatrix F =
      Matrix.fromBlocks (F.map Complex.re) (-F.map Complex.im)
        (F.map Complex.im) (F.map Complex.re) := by
  rfl

/-- Real quadratic equivalence:
$\Re(\mathbf{v}^H \mathbf{F} \mathbf{w}) =
\overrightarrow{\mathbf{v}}^T \overrightarrow{\mathbf{F}} \overrightarrow{\mathbf{w}}$. -/
theorem re_dotProduct_mulVec_eq_realLift {α : Type*} [Fintype α] (v w : α → ℂ)
    (F : Matrix α α ℂ) :
    (star v ⬝ᵥ (F *ᵥ w)).re = realLiftVec v ⬝ᵥ (realLiftMatrix F *ᵥ realLiftVec w) := by
  simp only [dotProduct, Matrix.mulVec, Complex.re_sum, Fintype.sum_sum_type, realLiftVec_inl,
    realLiftVec_inr, realLiftMatrix_def, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
    Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.map_apply, Matrix.neg_apply,
    Pi.star_apply, RCLike.star_def, Complex.mul_re, Complex.mul_im, Complex.conj_re,
    Complex.conj_im, Complex.im_sum, sub_eq_add_neg, neg_neg, Finset.sum_add_distrib, neg_mul]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ congrArg ((v x).im * ·) (add_comm _ _)

/-- Un-vectorized matrix $\triangle(\boldsymbol{\psi})$ around rank-one $\mathbf{V}_t^{(l)}$:
$\triangle(\boldsymbol{\psi}) = \sum_{i=1}^I \frac{\omega}{\sigma_s^2}
\mathbf{B}_{i1}\mathbf{V}_t^{(l)}\mathbf{A}_{i1} - \frac{1}{\sigma_s^2}
\mathbf{B}_1\mathbf{V}_t^{(l)}\mathbf{A}_1$. -/
noncomputable def unvecFirstOrderMatrix (net : IsacNetwork N M K I) (ω : ℝ)
    (Q : Matrix (Fin N) (Fin N) ℂ) (Vt0 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  (∑ i : Fin I, ((ω / net.sigmaSqr : ℝ) : ℂ) • (passiveBi1 net Q i * Vt0 * passiveAi1 net i)) -
    ((1 / net.sigmaSqr : ℝ) : ℂ) • (passiveB1 net Q * Vt0 * passiveA1 net)

lemma unvecFirstOrderMatrix_def (net : IsacNetwork N M K I) (ω : ℝ)
    (Q : Matrix (Fin N) (Fin N) ℂ) (Vt0 : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) :
    unvecFirstOrderMatrix net ω Q Vt0 =
      (∑ i : Fin I, ((ω / net.sigmaSqr : ℝ) : ℂ) •
          (passiveBi1 net Q i * Vt0 * passiveAi1 net i)) -
        ((1 / net.sigmaSqr : ℝ) : ℂ) • (passiveB1 net Q * Vt0 * passiveA1 net) := by
  rfl

private lemma trace_rankOne_mul_unvec_term (A B : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) (ν ν0 : Fin (M + 1) → ℂ) :
    let Vt := Matrix.vecMulVec ν (star ν)
    let Vt0 := Matrix.vecMulVec ν0 (star ν0)
    ((Vt * (B * Vt0 * A + (B * Vt0 * A)ᴴ)).trace).re =
      2 * (star (Matrix.vec Vt0) ⬝ᵥ ((Bᵀ ⊗ₖ A) *ᵥ Matrix.vec Vt)).re := by
  intro Vt Vt0
  have hconj : (B * Vt0 * A)ᴴ = A * Vt0 * B := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq, hB.eq,
      (Matrix.posSemidef_vecMulVec_self_star ν0).1.eq, Matrix.mul_assoc]
  rw [hconj, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  have h1 : (Vt * (B * Vt0 * A)).trace =
      star (Matrix.vec Vt0) ⬝ᵥ ((Bᵀ ⊗ₖ A) *ᵥ Matrix.vec Vt) := by
    rw [← trace_mul_hermitian_mul_eq_kronecker_right A Vt B Vt0
      (Matrix.posSemidef_vecMulVec_self_star _).1]
    rw [← Matrix.mul_assoc Vt (B * Vt0) A, Matrix.trace_mul_cycle Vt (B * Vt0) A]
    simp only [Matrix.mul_assoc]
  have h2 : (Vt * (A * Vt0 * B)).trace =
      star (star (Matrix.vec Vt0) ⬝ᵥ ((Bᵀ ⊗ₖ A) *ᵥ Matrix.vec Vt)) := by
    rw [← h1]
    have htr : ((Vt * (B * Vt0 * A))ᴴ).trace = (Vt * (A * Vt0 * B)).trace := by
      rw [Matrix.conjTranspose_mul, (Matrix.posSemidef_vecMulVec_self_star ν).1.eq, hconj,
        Matrix.trace_mul_comm]
    rw [← htr, Matrix.trace_conjTranspose, RCLike.star_def]
  rw [h1, h2, RCLike.star_def, Complex.conj_re]
  ring

/-- Matrix un-vectorization identity: for rank-one $\mathbf{V}_t = \bm{\nu}_t \bm{\nu}_t^H$ and
$\mathbf{V}_t^{(l)} = \bm{\nu}_t^{(l)} (\bm{\nu}_t^{(l)})^H$ and Hermitian $\mathbf{Q}$,
$\Re(\mathrm{Tr}(\mathbf{V}_t (\triangle(\boldsymbol{\psi}) + \triangle(\boldsymbol{\psi})^H))) =
2 \Re((\widehat{\boldsymbol{\nu}}_t^{(l)})^H \mathbf{F} \widehat{\boldsymbol{\nu}}_t)$. -/
theorem trace_mul_unvecFirstOrderMatrix_add_conjTranspose (net : IsacNetwork N M K I)
    (ω : ℝ) {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : Q.IsHermitian)
    (ν ν0 : Fin (M + 1) → ℂ) :
    let Vt := Matrix.vecMulVec ν (star ν)
    let Vt0 := Matrix.vecMulVec ν0 (star ν0)
    let Δψ := unvecFirstOrderMatrix net ω Q Vt0
    ((Vt * (Δψ + Δψᴴ)).trace).re =
      2 * (star (Matrix.vec Vt0) ⬝ᵥ (passiveKroneckerMatrix net ω Q *ᵥ Matrix.vec Vt)).re := by
  intro Vt Vt0 Δψ
  have hA1 : (passiveA1 net).IsHermitian := (passiveA1_posSemidef net).isHermitian
  have hB1 : (passiveB1 net Q).IsHermitian := by
    rw [passiveB1_def]
    exact Matrix.isHermitian_conjTranspose_mul_mul _
      (Matrix.isHermitian_mul_mul_conjTranspose _ hQ)
  have hAi1 : ∀ i, (passiveAi1 net i).IsHermitian := fun i ↦
    (passiveAi1_posSemidef net i).isHermitian
  have hBi1 : ∀ i, (passiveBi1 net Q i).IsHermitian := fun i ↦ by
    rw [passiveBi1_def]
    exact Matrix.isHermitian_conjTranspose_mul_mul _
      (Matrix.isHermitian_mul_mul_conjTranspose _ hQ)
  have hconj : Δψᴴ =
      (∑ i : Fin I, ((ω / net.sigmaSqr : ℝ) : ℂ) •
        (passiveBi1 net Q i * Vt0 * passiveAi1 net i)ᴴ) -
      ((1 / net.sigmaSqr : ℝ) : ℂ) • (passiveB1 net Q * Vt0 * passiveA1 net)ᴴ := by
    simp [Δψ, unvecFirstOrderMatrix_def, Matrix.conjTranspose_sub, Matrix.conjTranspose_sum,
      Matrix.conjTranspose_smul]
  rw [hconj]
  simp only [Δψ, unvecFirstOrderMatrix_def, passiveKroneckerMatrix_def]
  rw [sub_add_sub_comm, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
    Complex.sub_re, Complex.add_re]
  simp only [← Finset.sum_add_distrib, Matrix.mul_sum, Matrix.trace_sum,
    Complex.re_sum, Matrix.mul_smul, trace_smul_real_re,
    Matrix.sub_mulVec, Matrix.sum_mulVec, dotProduct_sub, dotProduct_sum,
    dotProduct_smul_real_re, Complex.sub_re, Complex.re_sum]
  rw [mul_sub]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi := trace_rankOne_mul_unvec_term (passiveAi1 net i) (passiveBi1 net Q i)
      (hAi1 i) (hBi1 i) ν ν0
    dsimp only at hi
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re] at hi
    dsimp only [Vt, Vt0]
    rw [← mul_add, hi]
    ring
  · have h0 := trace_rankOne_mul_unvec_term (passiveA1 net) (passiveB1 net Q) hA1 hB1 ν ν0
    dsimp only at h0
    dsimp only [Vt, Vt0]
    rw [← smul_add, Matrix.mul_smul, trace_smul_real_re, h0]
    ring

/-- Clutter Kronecker upper-bound matrix $\mathbf{M} = \sum_{i=1}^I \frac{\omega}{\sigma_s^2}
(\mathbf{B}_{i1}^T \otimes \mathbf{A}_{i1})$, which majorizes `passiveKroneckerMatrix net ω Q`
whenever $\mathbf{Q} \succeq 0$ and $\sigma_s^2 > 0$. -/
noncomputable def passiveClutterKroneckerMatrix (net : IsacNetwork N M K I) (ω : ℝ)
    (Q : Matrix (Fin N) (Fin N) ℂ) :
    Matrix (Fin (M + 1) × Fin (M + 1)) (Fin (M + 1) × Fin (M + 1)) ℂ :=
  ∑ i : Fin I, ((ω / net.sigmaSqr : ℝ) : ℂ) • ((passiveBi1 net Q i)ᵀ ⊗ₖ passiveAi1 net i)

lemma passiveClutterKroneckerMatrix_def (net : IsacNetwork N M K I) (ω : ℝ)
    (Q : Matrix (Fin N) (Fin N) ℂ) :
    passiveClutterKroneckerMatrix net ω Q =
      ∑ i : Fin I, ((ω / net.sigmaSqr : ℝ) : ℂ) •
        ((passiveBi1 net Q i)ᵀ ⊗ₖ passiveAi1 net i) := by
  rfl

/-- `passiveClutterKroneckerMatrix net ω Q` is Hermitian whenever `Q.IsHermitian`. -/
theorem isHermitian_passiveClutterKroneckerMatrix (net : IsacNetwork N M K I) (ω : ℝ)
    {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : Q.IsHermitian) :
    (passiveClutterKroneckerMatrix net ω Q).IsHermitian := by
  rw [passiveClutterKroneckerMatrix_def]
  refine Finset.sum_induction _ Matrix.IsHermitian
    (fun _ _ h1 h2 ↦ h1.add h2) Matrix.isHermitian_zero fun i _ ↦ ?_
  have hBi : (passiveBi1 net Q i).IsHermitian := by
    rw [passiveBi1_def]
    exact Matrix.isHermitian_conjTranspose_mul_mul _
      (Matrix.isHermitian_mul_mul_conjTranspose _ hQ)
  have hAi : (passiveAi1 net i).IsHermitian := (passiveAi1_posSemidef net i).isHermitian
  exact (hBi.transpose.kronecker hAi).smul (Complex.conj_ofReal _)

/-- `passiveKroneckerMatrix net ω Q` is Hermitian whenever `Q.IsHermitian`. -/
theorem isHermitian_passiveKroneckerMatrix (net : IsacNetwork N M K I) (ω : ℝ)
    {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : Q.IsHermitian) :
    (passiveKroneckerMatrix net ω Q).IsHermitian := by
  have hsplit : passiveKroneckerMatrix net ω Q =
      passiveClutterKroneckerMatrix net ω Q -
        ((1 / net.sigmaSqr : ℝ) : ℂ) • ((passiveB1 net Q)ᵀ ⊗ₖ passiveA1 net) := by
    rw [passiveKroneckerMatrix_def, passiveClutterKroneckerMatrix_def]
  rw [hsplit]
  have hB1 : (passiveB1 net Q).IsHermitian := by
    rw [passiveB1_def]
    exact Matrix.isHermitian_conjTranspose_mul_mul _
      (Matrix.isHermitian_mul_mul_conjTranspose _ hQ)
  have hA1 : (passiveA1 net).IsHermitian := (passiveA1_posSemidef net).isHermitian
  exact (isHermitian_passiveClutterKroneckerMatrix net ω hQ).sub
    ((hB1.transpose.kronecker hA1).smul (Complex.conj_ofReal _))

/-- `passiveClutterKroneckerMatrix net ω Q - passiveKroneckerMatrix net ω Q` is positive
semidefinite whenever `Q.PosSemidef` and `0 < net.sigmaSqr`. -/
theorem posSemidef_passiveClutterKronecker_sub (net : IsacNetwork N M K I) (ω : ℝ)
    {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : Q.PosSemidef) (hσ : 0 < net.sigmaSqr) :
    (passiveClutterKroneckerMatrix net ω Q - passiveKroneckerMatrix net ω Q).PosSemidef := by
  have hdiff : passiveClutterKroneckerMatrix net ω Q - passiveKroneckerMatrix net ω Q =
      ((1 / net.sigmaSqr : ℝ) : ℂ) • ((passiveB1 net Q)ᵀ ⊗ₖ passiveA1 net) := by
    rw [passiveClutterKroneckerMatrix_def, passiveKroneckerMatrix_def, sub_sub_cancel]
  rw [hdiff]
  refine Matrix.PosSemidef.smul ?_ (by exact_mod_cast (one_div_nonneg.mpr hσ.le))
  exact (passiveB1_posSemidef net hQ).transpose.kronecker (passiveA1_posSemidef net)

end RealLiftAndMM

end Papers.arxiv_2411_09154
