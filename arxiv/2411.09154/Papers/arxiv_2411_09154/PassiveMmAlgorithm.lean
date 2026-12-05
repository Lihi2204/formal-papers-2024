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

public import Papers.arxiv_2411_09154.PassiveBeamforming

/-!
# Matrix-Trace MM Surrogate and Passive STAR-RIS SROCR Algorithm (`Algorithm 2`)

Formalization of the matrix-trace quadratic majorization-minimization (MM) surrogate for passive
STAR-RIS beamforming (bridged to `Optimization.IsMajorizerOn`), the passive STAR-RIS SROCR state,
the relaxed SDP feasible set $\mathbf{P_{B2}}$, self-feasibility of initialization, step
transitions (`Alg2Step`), Kronecker quadratic descent, sensing SINR monotonicity, and rank-one
STAR-RIS reconstruction from Section III-B (Algorithm 2) of `arXiv:2411.09154v1`.

All declarations in this module are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2411_09154.passiveClutterUnvecMatrix`,
  `Papers.arxiv_2411_09154.passiveMmObj`,
  `Papers.arxiv_2411_09154.passiveMmObj_eq_quadMajorant_hermitian`,
  `Papers.arxiv_2411_09154.passiveMmObj_eq_quadMajorant`,
  `Papers.arxiv_2411_09154.isMajorizerOn_passiveMmObj_hermitian`,
  `Papers.arxiv_2411_09154.isMajorizerOn_passiveMmObj`,
  `Papers.arxiv_2411_09154.alg2Step_sensingSinr_mono`: matrix-trace convex quadratic MM majorizer
  for passive STAR-RIS optimization and per-step sensing SINR monotonicity.
- `Papers.arxiv_2411_09154.Alg2State`,
  `Papers.arxiv_2411_09154.Alg2State.init`,
  `Papers.arxiv_2411_09154.pb2SubproblemSet`,
  `Papers.arxiv_2411_09154.Alg2State.init_mem_pb2SubproblemSet`,
  `Papers.arxiv_2411_09154.Alg2Step`,
  `Papers.arxiv_2411_09154.alg2Converged`,
  `Papers.arxiv_2411_09154.Alg2Step.mem_pb2SubproblemSet_next_of_delta_zero`,
  `Papers.arxiv_2411_09154.Alg2Step.kroneckerQuad_mono`,
  `Papers.arxiv_2411_09154.Alg2Step.chain_kroneckerQuad_mono`,
  `Papers.arxiv_2411_09154.Alg2Step.sensingSinr_mono`,
  `Papers.arxiv_2411_09154.Alg2Step.exists_starRisElements_of_rankOne`: passive STAR-RIS and
  SROCR update step over $\mathbf{P_{B2}}$ with monotone Kronecker/SINR progression and rank-one
  reconstruction.

## Source correspondence

- Convex quadratic MM surrogate and passive SINR descent `(28)`–`(33)`
  (`TCCN-double_column.tex:1162-1237`): `passiveClutterUnvecMatrix`, `passiveMmObj`,
  `passiveMmObj_eq_quadMajorant_hermitian`, `passiveMmObj_eq_quadMajorant`,
  `alg2Step_sensingSinr_mono`.
- Algorithm 2 (`\label{alg:pa2}`, `TCCN-double_column.tex:1312-1346`): `Alg2State`,
  `pb2SubproblemSet`, `Alg2Step`, `alg2Converged`, `Alg2Step.kroneckerQuad_mono`,
  `Alg2Step.sensingSinr_mono`, `Alg2Step.exists_starRisElements_of_rankOne`.

## Source notes

None in this module (backtracking when `pb2SubproblemSet` is empty is modeled explicitly in
`Alg2Step`, and the corrected MM surrogate retains the clutter quadratic form).
-/

public section

namespace Papers.arxiv_2411_09154

open PaperLib
open scoped Matrix ComplexConjugate ComplexOrder Kronecker

/-! ### 1. Matrix-Trace MM Quadratic Surrogate and Passive SINR Descent -/

section PassiveMmBridge

variable {N M K I : ℕ}

/-- Clutter un-vectorized operator $\sum_{i=1}^I \frac{\omega}{\sigma_s^2}
\mathbf{B}_{i1} \mathbf{V}_{\mathrm{t}} \mathbf{A}_{i1}$ on $(M+1) \times (M+1)$ matrices. -/
noncomputable def passiveClutterUnvecMatrix (net : IsacNetwork N M K I) (ω : ℝ)
    (Q : Matrix (Fin N) (Fin N) ℂ) (Vt : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) :
    Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ :=
  ∑ i : Fin I, ((ω / net.sigmaSqr : ℝ) : ℂ) • (passiveBi1 net Q i * Vt * passiveAi1 net i)

lemma passiveClutterUnvecMatrix_def (net : IsacNetwork N M K I) (ω : ℝ)
    (Q : Matrix (Fin N) (Fin N) ℂ) (Vt : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) :
    passiveClutterUnvecMatrix net ω Q Vt =
      ∑ i : Fin I, ((ω / net.sigmaSqr : ℝ) : ℂ) •
        (passiveBi1 net Q i * Vt * passiveAi1 net i) := by
  rfl

/-- Convex quadratic MM surrogate objective on $(M+1) \times (M+1)$ transmission matrices
$\mathbf{V}_{\mathrm{t}}$ expanded at $\mathbf{V}_{\mathrm{t}}^{(0)}$:
$g_{\mathrm{MM}}(\mathbf{V}_{\mathrm{t}} \mid \mathbf{V}_{\mathrm{t}}^{(0)}) =
\Re(\mathrm{Tr}(\mathbf{V}_{\mathrm{t}} \mathcal{M}(\mathbf{V}_{\mathrm{t}}))) -
\frac{2}{\sigma_s^2}\Re(\mathrm{Tr}(\mathbf{V}_{\mathrm{t}}
\mathbf{B}_1 \mathbf{V}_{\mathrm{t}}^{(0)} \mathbf{A}_1)) +
\frac{1}{\sigma_s^2}\Re(\mathrm{Tr}(\mathbf{V}_{\mathrm{t}}^{(0)}
\mathbf{B}_1 \mathbf{V}_{\mathrm{t}}^{(0)} \mathbf{A}_1))$. -/
noncomputable def passiveMmObj (net : IsacNetwork N M K I) (ω : ℝ)
    (Q : Matrix (Fin N) (Fin N) ℂ)
    (Vt0 Vt : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) : ℝ :=
  ((Vt * passiveClutterUnvecMatrix net ω Q Vt).trace).re -
    (2 / net.sigmaSqr) * ((Vt * (passiveB1 net Q * Vt0 * passiveA1 net)).trace).re +
    (1 / net.sigmaSqr) * ((Vt0 * (passiveB1 net Q * Vt0 * passiveA1 net)).trace).re

lemma passiveMmObj_def (net : IsacNetwork N M K I) (ω : ℝ) (Q : Matrix (Fin N) (Fin N) ℂ)
    (Vt0 Vt : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) :
    passiveMmObj net ω Q Vt0 Vt =
      ((Vt * passiveClutterUnvecMatrix net ω Q Vt).trace).re -
        (2 / net.sigmaSqr) * ((Vt * (passiveB1 net Q * Vt0 * passiveA1 net)).trace).re +
        (1 / net.sigmaSqr) * ((Vt0 * (passiveB1 net Q * Vt0 * passiveA1 net)).trace).re := by
  rfl

private lemma trace_smul_re {n : Type*} [Fintype n] (r : ℝ) (M : Matrix n n ℂ) :
    (((r : ℂ) • M).trace).re = r * (M.trace).re := by
  rw [Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

private lemma dotProduct_smul_re {α : Type*} [Fintype α] (r : ℝ) (u : α → ℂ)
    (M : Matrix α α ℂ) (v : α → ℂ) :
    (star u ⬝ᵥ (((r : ℂ) • M) *ᵥ v)).re = r * (star u ⬝ᵥ (M *ᵥ v)).re := by
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]

private lemma trace_mul_cycle_kronecker {n : Type*} [Fintype n]
    (A Y B X : Matrix n n ℂ) (hX : X.IsHermitian) :
    (Y * (B * X * A)).trace = star (Matrix.vec X) ⬝ᵥ ((Bᵀ ⊗ₖ A) *ᵥ Matrix.vec Y) := by
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_comm (Y * B * X) A,
    ← Matrix.mul_assoc, ← Matrix.mul_assoc,
    trace_mul_hermitian_mul_eq_kronecker_right A Y B X hX]

/-- Exact equivalence between `passiveMmObj` on Hermitian matrices and the canonical
Song–Babu–Palomar Hermitian quadratic majorant (`Matrix.hermQuadForm`) from
`PaperLib.Optimization.MajorizationMinimization.Quadratic`. -/
theorem passiveMmObj_eq_quadMajorant_hermitian (net : IsacNetwork N M K I) (ω : ℝ)
    {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : Q.IsHermitian)
    {Vt0 Vt : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ}
    (hVt0 : Vt0.IsHermitian) (hVt : Vt.IsHermitian) :
    passiveMmObj net ω Q Vt0 Vt =
      Matrix.hermQuadForm (passiveClutterKroneckerMatrix net ω Q) (Matrix.vec Vt) +
        2 * RCLike.re (star (Matrix.vec Vt) ⬝ᵥ
          ((passiveKroneckerMatrix net ω Q - passiveClutterKroneckerMatrix net ω Q) *ᵥ
            Matrix.vec Vt0)) +
        Matrix.hermQuadForm
          (passiveClutterKroneckerMatrix net ω Q - passiveKroneckerMatrix net ω Q)
          (Matrix.vec Vt0) := by
  set v0 := Matrix.vec Vt0
  set v := Matrix.vec Vt
  have hM_quad : ((Vt * passiveClutterUnvecMatrix net ω Q Vt).trace).re =
      Matrix.hermQuadForm (passiveClutterKroneckerMatrix net ω Q) v := by
    rw [Matrix.hermQuadForm_def, passiveClutterUnvecMatrix_def, passiveClutterKroneckerMatrix_def]
    simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Matrix.mul_smul, trace_smul_re,
      Matrix.sum_mulVec, dotProduct_sum, dotProduct_smul_re, RCLike.re_to_complex]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [trace_mul_cycle_kronecker (passiveAi1 net i) Vt (passiveBi1 net Q i) Vt hVt]
  have hHM : passiveKroneckerMatrix net ω Q - passiveClutterKroneckerMatrix net ω Q =
      -(((1 / net.sigmaSqr : ℝ) : ℂ) • ((passiveB1 net Q)ᵀ ⊗ₖ passiveA1 net)) := by
    rw [passiveKroneckerMatrix_def, passiveClutterKroneckerMatrix_def, sub_sub_cancel_left]
  have hMH : passiveClutterKroneckerMatrix net ω Q - passiveKroneckerMatrix net ω Q =
      ((1 / net.sigmaSqr : ℝ) : ℂ) • ((passiveB1 net Q)ᵀ ⊗ₖ passiveA1 net) := by
    rw [passiveClutterKroneckerMatrix_def, passiveKroneckerMatrix_def, sub_sub_cancel]
  have hLM_herm :
      (passiveKroneckerMatrix net ω Q - passiveClutterKroneckerMatrix net ω Q).IsHermitian :=
    (isHermitian_passiveKroneckerMatrix net ω hQ).sub
      (isHermitian_passiveClutterKroneckerMatrix net ω hQ)
  have hcross_comm :
      RCLike.re (star v ⬝ᵥ
          ((passiveKroneckerMatrix net ω Q - passiveClutterKroneckerMatrix net ω Q) *ᵥ v0)) =
        (star v0 ⬝ᵥ
          ((passiveKroneckerMatrix net ω Q - passiveClutterKroneckerMatrix net ω Q) *ᵥ v)).re := by
    have hs := hLM_herm.star_dotProduct_mulVec_comm v v0
    calc RCLike.re (star v ⬝ᵥ
          ((passiveKroneckerMatrix net ω Q - passiveClutterKroneckerMatrix net ω Q) *ᵥ v0))
        = (star (star v ⬝ᵥ ((passiveKroneckerMatrix net ω Q -
            passiveClutterKroneckerMatrix net ω Q) *ᵥ v0))).re :=
          (Complex.conj_re _).symm
      _ = (star v0 ⬝ᵥ ((passiveKroneckerMatrix net ω Q -
            passiveClutterKroneckerMatrix net ω Q) *ᵥ v)).re := by rw [hs]
  have hcross :
      RCLike.re (star v ⬝ᵥ ((passiveKroneckerMatrix net ω Q -
          passiveClutterKroneckerMatrix net ω Q) *ᵥ v0)) =
        -(1 / net.sigmaSqr) * ((Vt * (passiveB1 net Q * Vt0 * passiveA1 net)).trace).re := by
    rw [hcross_comm, hHM, Matrix.neg_mulVec, dotProduct_neg, Complex.neg_re, dotProduct_smul_re,
      trace_mul_cycle_kronecker (passiveA1 net) Vt (passiveB1 net Q) Vt0 hVt0]
    ring
  have hself :
      Matrix.hermQuadForm
          (passiveClutterKroneckerMatrix net ω Q - passiveKroneckerMatrix net ω Q) v0 =
        (1 / net.sigmaSqr) * ((Vt0 * (passiveB1 net Q * Vt0 * passiveA1 net)).trace).re := by
    rw [Matrix.hermQuadForm_def, hMH, RCLike.re_to_complex, dotProduct_smul_re,
      trace_mul_cycle_kronecker (passiveA1 net) Vt0 (passiveB1 net Q) Vt0 hVt0]
  rw [passiveMmObj_def, hM_quad, hcross, hself]
  ring

/-- Exact equivalence between `passiveMmObj` on rank-one STAR-RIS matrices and the canonical
Hermitian quadratic majorant (`Matrix.hermQuadForm`) on vectorized Kronecker forms. -/
theorem passiveMmObj_eq_quadMajorant (net : IsacNetwork N M K I) (ω : ℝ)
    {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : Q.IsHermitian) (Φ0 Φ : StarRisElements M) :
    passiveMmObj net ω Q (starRisTransMat Φ0) (starRisTransMat Φ) =
      Matrix.hermQuadForm (passiveClutterKroneckerMatrix net ω Q)
          (Matrix.vec (starRisTransMat Φ)) +
        2 * RCLike.re (star (Matrix.vec (starRisTransMat Φ)) ⬝ᵥ
          ((passiveKroneckerMatrix net ω Q - passiveClutterKroneckerMatrix net ω Q) *ᵥ
            Matrix.vec (starRisTransMat Φ0))) +
        Matrix.hermQuadForm
          (passiveClutterKroneckerMatrix net ω Q - passiveKroneckerMatrix net ω Q)
          (Matrix.vec (starRisTransMat Φ0)) :=
  passiveMmObj_eq_quadMajorant_hermitian net ω hQ
    (posSemidef_starRisTransMat Φ0).isHermitian (posSemidef_starRisTransMat Φ).isHermitian

/-- For any positive semidefinite `Q` and `0 < net.sigmaSqr`,
`fun Vt' Vt0 ↦ passiveMmObj net ω Q Vt0 Vt'` is a canonical `Optimization.IsMajorizerOn`
surrogate of the Kronecker quadratic form over the set of Hermitian matrices. -/
theorem isMajorizerOn_passiveMmObj_hermitian (net : IsacNetwork N M K I) (ω : ℝ)
    {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : Q.PosSemidef) (hσ : 0 < net.sigmaSqr) :
    Optimization.IsMajorizerOn
      (fun Vt : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ ↦
        Matrix.hermQuadForm (passiveKroneckerMatrix net ω Q) (Matrix.vec Vt))
      (fun Vt' Vt0 ↦ passiveMmObj net ω Q Vt0 Vt')
      {Vt | Vt.IsHermitian} := by
  have hm :=
    (PaperLib.Matrix.IsHermitian.isMajorizerOn_quadMajorant_iff
      (isHermitian_passiveKroneckerMatrix net ω hQ.isHermitian)
      (isHermitian_passiveClutterKroneckerMatrix net ω hQ.isHermitian)).mpr
      (posSemidef_passiveClutterKronecker_sub net ω hQ hσ)
  rw [Optimization.isMajorizerOn_iff] at hm ⊢
  intro Vt0 hVt0
  refine ⟨?_, fun Vt' hVt' ↦ ?_⟩
  · rw [passiveMmObj_eq_quadMajorant_hermitian net ω hQ.isHermitian hVt0 hVt0]
    exact (hm (Matrix.vec Vt0) (Set.mem_univ _)).1
  · rw [passiveMmObj_eq_quadMajorant_hermitian net ω hQ.isHermitian hVt0 hVt']
    exact (hm (Matrix.vec Vt0) (Set.mem_univ _)).2 (Matrix.vec Vt') (Set.mem_univ _)

/-- For any positive semidefinite `Q` and `0 < net.sigmaSqr`,
`fun Φ' Φ0 ↦ passiveMmObj net ω Q (starRisTransMat Φ0) (starRisTransMat Φ') + ω * N` is a
canonical `Optimization.IsMajorizerOn` surrogate of `fun Φ ↦ dinkelbachObj net Φ ω Q` on
`Set.univ`. -/
theorem isMajorizerOn_passiveMmObj (net : IsacNetwork N M K I) (ω : ℝ)
    {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : Q.PosSemidef) (hσ : 0 < net.sigmaSqr) :
    Optimization.IsMajorizerOn (fun Φ : StarRisElements M ↦ dinkelbachObj net Φ ω Q)
      (fun Φ' Φ0 ↦
        passiveMmObj net ω Q (starRisTransMat Φ0) (starRisTransMat Φ') + ω * (N : ℝ))
      Set.univ := by
  have hm := isMajorizerOn_passiveMmObj_hermitian net ω hQ hσ
  rw [Optimization.isMajorizerOn_iff] at hm ⊢
  intro Φ0 _
  have h0 : (starRisTransMat Φ0).IsHermitian := (posSemidef_starRisTransMat Φ0).isHermitian
  refine ⟨?_, fun Φ' _ ↦ ?_⟩
  · rw [dinkelbachObj_eq_kroneckerQuad]
    have hself := (hm (starRisTransMat Φ0) h0).1
    rw [Matrix.hermQuadForm_def, RCLike.re_to_complex] at hself
    rw [hself]
  · have hmaj := (hm (starRisTransMat Φ0) h0).2 (starRisTransMat Φ')
      (posSemidef_starRisTransMat Φ').isHermitian
    rw [dinkelbachObj_eq_kroneckerQuad]
    rw [Matrix.hermQuadForm_def, RCLike.re_to_complex] at hmaj
    linarith

/-- Per-step sensing SINR monotonicity for passive STAR-RIS optimization: whenever `Q.PosSemidef`,
`0 < N`, `0 < net.sigmaSqr`, and `ΦNext` decreases `passiveMmObj` relative to `ΦPrev` at
$\omega = \gamma_{\mathrm{bs}}(\mathbf{\Phi}_{\mathrm{prev}}, \mathbf{Q})$, the output sensing SINR
does not decrease:
$\gamma_{\mathrm{bs}}(\mathbf{\Phi}_{\mathrm{prev}}, \mathbf{Q}) \le
\gamma_{\mathrm{bs}}(\mathbf{\Phi}_{\mathrm{next}}, \mathbf{Q})$. -/
theorem alg2Step_sensingSinr_mono (net : IsacNetwork N M K I)
    {Q : Matrix (Fin N) (Fin N) ℂ} (hQ : Q.PosSemidef) (hN : 0 < N) (hσ : 0 < net.sigmaSqr)
    {ΦPrev ΦNext : StarRisElements M}
    (hmm : passiveMmObj net (sensingSinrCov net ΦPrev Q) Q
        (starRisTransMat ΦPrev) (starRisTransMat ΦNext) ≤
      passiveMmObj net (sensingSinrCov net ΦPrev Q) Q
        (starRisTransMat ΦPrev) (starRisTransMat ΦPrev)) :
    sensingSinrCov net ΦPrev Q ≤ sensingSinrCov net ΦNext Q := by
  set ω := sensingSinrCov net ΦPrev Q
  have hdink : dinkelbachObj net ΦNext ω Q ≤ dinkelbachObj net ΦPrev ω Q :=
    (isMajorizerOn_passiveMmObj net ω hQ hσ).le_of_le (Set.mem_univ ΦPrev) (Set.mem_univ ΦNext)
      (add_le_add_left hmm (ω * (N : ℝ)))
  rw [dinkelbachObj_self net ΦPrev hQ hN hσ] at hdink
  exact sensingSinrCov_ge_of_dinkelbachObj_nonpos net ΦNext hQ hN hσ hdink

end PassiveMmBridge

/-! ### 2. Inner Passive STAR-RIS SROCR Algorithm -/

section InnerPassiveAlgorithm

variable {N M K I : ℕ}

/-- Inner iterate state of the passive STAR-RIS SROCR procedure at fixed active precoder `sdr`,
retaining the relaxed $(M+1) \times (M+1)$ positive semidefinite matrices $(\mathbf{V}_{\mathrm{t}},
\mathbf{V}_{\mathrm{r}})$. -/
structure Alg2State (net : IsacNetwork N M K I) (sdr : SdrPrecoders N K) where
  /-- Current relaxed $(M+1) \times (M+1)$ transmission matrix $\mathbf{V}_{\mathrm{t}}^{(l)}$. -/
  Vt : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ
  /-- Current relaxed $(M+1) \times (M+1)$ reflection matrix $\mathbf{V}_{\mathrm{r}}^{(l)}$. -/
  Vr : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ
  /-- Positive semidefiniteness of $\mathbf{V}_{\mathrm{t}}^{(l)}$. -/
  vt_posSemidef : Vt.PosSemidef
  /-- Positive semidefiniteness of $\mathbf{V}_{\mathrm{r}}^{(l)}$. -/
  vr_posSemidef : Vr.PosSemidef
  /-- Unit $(M+1, M+1)$ homogeneous coordinate entry of $\mathbf{V}_{\mathrm{t}}^{(l)}$. -/
  vt_last : Vt (Fin.last M) (Fin.last M) = 1
  /-- Unit $(M+1, M+1)$ homogeneous coordinate entry of $\mathbf{V}_{\mathrm{r}}^{(l)}$. -/
  vr_last : Vr (Fin.last M) (Fin.last M) = 1
  /-- SROCR rank-one relaxation threshold $\tau_t^{(l)}$ for $\mathbf{V}_{\mathrm{t}}$. -/
  tauT : ℝ
  /-- SROCR rank-one relaxation threshold $\tau_r^{(l)}$ for $\mathbf{V}_{\mathrm{r}}$. -/
  tauR : ℝ
  /-- SROCR step size $\delta_t^{(l)}$ for $\mathbf{V}_{\mathrm{t}}$. -/
  deltaT : ℝ
  /-- SROCR step size $\delta_r^{(l)}$ for $\mathbf{V}_{\mathrm{r}}$. -/
  deltaR : ℝ

lemma Alg2State.vt_ne_zero {net : IsacNetwork N M K I} {sdr : SdrPrecoders N K}
    (st : Alg2State net sdr) : st.Vt ≠ 0 := fun h ↦ by
  have h1 := st.vt_last
  rw [h, Matrix.zero_apply] at h1
  exact zero_ne_one h1

lemma Alg2State.vr_ne_zero {net : IsacNetwork N M K I} {sdr : SdrPrecoders N K}
    (st : Alg2State net sdr) : st.Vr ≠ 0 := fun h ↦ by
  have h1 := st.vr_last
  rw [h, Matrix.zero_apply] at h1
  exact zero_ne_one h1

/-- Construct a rank-one `Alg2State` from STAR-RIS elements `Φ`. -/
noncomputable def Alg2State.ofStarRis {net : IsacNetwork N M K I} {sdr : SdrPrecoders N K}
    (Φ : StarRisElements M) (tauT tauR deltaT deltaR : ℝ) : Alg2State net sdr where
  Vt := starRisTransMat Φ
  Vr := starRisReflMat Φ
  vt_posSemidef := posSemidef_starRisTransMat Φ
  vr_posSemidef := posSemidef_starRisReflMat Φ
  vt_last := by simp
  vr_last := by simp
  tauT := tauT
  tauR := tauR
  deltaT := deltaT
  deltaR := deltaR

@[simp] lemma Alg2State.ofStarRis_Vt {net : IsacNetwork N M K I} {sdr : SdrPrecoders N K}
    (Φ : StarRisElements M) (tauT tauR deltaT deltaR : ℝ) :
    (Alg2State.ofStarRis Φ tauT tauR deltaT deltaR : Alg2State net sdr).Vt =
      starRisTransMat Φ := by rfl

@[simp] lemma Alg2State.ofStarRis_Vr {net : IsacNetwork N M K I} {sdr : SdrPrecoders N K}
    (Φ : StarRisElements M) (tauT tauR deltaT deltaR : ℝ) :
    (Alg2State.ofStarRis Φ tauT tauR deltaT deltaR : Alg2State net sdr).Vr =
      starRisReflMat Φ := by rfl

@[simp] lemma Alg2State.ofStarRis_tauT {net : IsacNetwork N M K I} {sdr : SdrPrecoders N K}
    (Φ : StarRisElements M) (tauT tauR deltaT deltaR : ℝ) :
    (Alg2State.ofStarRis Φ tauT tauR deltaT deltaR : Alg2State net sdr).tauT = tauT := by rfl

@[simp] lemma Alg2State.ofStarRis_tauR {net : IsacNetwork N M K I} {sdr : SdrPrecoders N K}
    (Φ : StarRisElements M) (tauT tauR deltaT deltaR : ℝ) :
    (Alg2State.ofStarRis Φ tauT tauR deltaT deltaR : Alg2State net sdr).tauR = tauR := by rfl

@[simp] lemma Alg2State.ofStarRis_deltaT {net : IsacNetwork N M K I} {sdr : SdrPrecoders N K}
    (Φ : StarRisElements M) (tauT tauR deltaT deltaR : ℝ) :
    (Alg2State.ofStarRis Φ tauT tauR deltaT deltaR : Alg2State net sdr).deltaT =
      deltaT := by rfl

@[simp] lemma Alg2State.ofStarRis_deltaR {net : IsacNetwork N M K I} {sdr : SdrPrecoders N K}
    (Φ : StarRisElements M) (tauT tauR deltaT deltaR : ℝ) :
    (Alg2State.ofStarRis Φ tauT tauR deltaT deltaR : Alg2State net sdr).deltaR =
      deltaR := by rfl

/-- Canonical initial passive SROCR state (`τ = 0`, `δ = 0`) anchored at `Φ : StarRisElements M`.
-/
noncomputable def Alg2State.init {net : IsacNetwork N M K I} {sdr : SdrPrecoders N K}
    (Φ : StarRisElements M) : Alg2State net sdr :=
  Alg2State.ofStarRis Φ 0 0 0 0

lemma Alg2State.init_eq_ofStarRis {net : IsacNetwork N M K I} {sdr : SdrPrecoders N K}
    (Φ : StarRisElements M) :
    (Alg2State.init Φ : Alg2State net sdr) = Alg2State.ofStarRis Φ 0 0 0 0 := by
  rfl

@[simp] lemma Alg2State.init_Vt {net : IsacNetwork N M K I} {sdr : SdrPrecoders N K}
    (Φ : StarRisElements M) :
    (Alg2State.init Φ : Alg2State net sdr).Vt = starRisTransMat Φ := by rfl

@[simp] lemma Alg2State.init_Vr {net : IsacNetwork N M K I} {sdr : SdrPrecoders N K}
    (Φ : StarRisElements M) :
    (Alg2State.init Φ : Alg2State net sdr).Vr = starRisReflMat Φ := by rfl

@[simp] lemma Alg2State.init_tauT {net : IsacNetwork N M K I} {sdr : SdrPrecoders N K}
    (Φ : StarRisElements M) :
    (Alg2State.init Φ : Alg2State net sdr).tauT = 0 := by rfl

@[simp] lemma Alg2State.init_tauR {net : IsacNetwork N M K I} {sdr : SdrPrecoders N K}
    (Φ : StarRisElements M) :
    (Alg2State.init Φ : Alg2State net sdr).tauR = 0 := by rfl

@[simp] lemma Alg2State.init_deltaT {net : IsacNetwork N M K I} {sdr : SdrPrecoders N K}
    (Φ : StarRisElements M) :
    (Alg2State.init Φ : Alg2State net sdr).deltaT = 0 := by rfl

@[simp] lemma Alg2State.init_deltaR {net : IsacNetwork N M K I} {sdr : SdrPrecoders N K}
    (Φ : StarRisElements M) :
    (Alg2State.init Φ : Alg2State net sdr).deltaR = 0 := by rfl

/-- Exact feasible SDP pair set of passive subproblem $\mathbf{P_{B2}}$ generated at
`st : Alg2State net sdr`. -/
noncomputable def pb2SubproblemSet (net : IsacNetwork N M K I) (sdr : SdrPrecoders N K)
    (st : Alg2State net sdr) :
    Set (Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ × Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) :=
  let uT := srocrMaxEigvec st.Vt st.vt_posSemidef.isHermitian
  let uR := srocrMaxEigvec st.Vr st.vr_posSemidef.isHermitian
  { p | FeasiblePB2 net sdr uT uR st.tauT st.tauR p.1 p.2 }

lemma pb2SubproblemSet_def (net : IsacNetwork N M K I) (sdr : SdrPrecoders N K)
    (st : Alg2State net sdr) :
    pb2SubproblemSet net sdr st =
      let uT := srocrMaxEigvec st.Vt st.vt_posSemidef.isHermitian
      let uR := srocrMaxEigvec st.Vr st.vr_posSemidef.isHermitian
      { p | FeasiblePB2 net sdr uT uR st.tauT st.tauR p.1 p.2 } := by
  rfl

@[simp] lemma mem_pb2SubproblemSet_iff (net : IsacNetwork N M K I) (sdr : SdrPrecoders N K)
    (st : Alg2State net sdr)
    (p : Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ × Matrix (Fin (M + 1)) (Fin (M + 1)) ℂ) :
    p ∈ pb2SubproblemSet net sdr st ↔
      let uT := srocrMaxEigvec st.Vt st.vt_posSemidef.isHermitian
      let uR := srocrMaxEigvec st.Vr st.vr_posSemidef.isHermitian
      FeasiblePB2 net sdr uT uR st.tauT st.tauR p.1 p.2 := by
  rfl

/-- Any energy-conserving STAR-RIS configuration `Φ` paired with an SDR-feasible active precoder
`sdr` (`sdr.w0 = 0`) places `Alg2State.init Φ` inside its own $\mathbf{P_{B2}}$ feasible set. -/
theorem Alg2State.init_mem_pb2SubproblemSet (net : IsacNetwork N M K I)
    (hσ : ∀ k : Fin K, 0 < net.sigmaSq k) {Φ : StarRisElements M} (hΦ : Φ.EnergyConserving)
    {sdr : SdrPrecoders N K} (hsdr : FeasiblePB1Sdr net Φ sdr) (hw0 : sdr.w0 = 0) :
    let st0 : Alg2State net sdr := Alg2State.init Φ
    (st0.Vt, st0.Vr) ∈ pb2SubproblemSet net sdr st0 := by
  intro st0
  have hself := feasiblePB2_self net hσ hΦ hsdr hw0
  rw [feasiblePB2_iff] at hself
  rw [mem_pb2SubproblemSet_iff, feasiblePB2_iff]
  rcases hself with ⟨hVtPsd, hVrPsd, hrates, hdiag, hVrLast, hVtLast, _, _⟩
  refine ⟨hVtPsd, hVrPsd, hrates, hdiag, hVrLast, hVtLast, ?_, ?_⟩
  · rw [srocrConstraint_iff]
    simpa [st0, Alg2State.init, Alg2State.ofStarRis] using hVtPsd.re_dotProduct_nonneg _
  · rw [srocrConstraint_iff]
    simpa [st0, Alg2State.init, Alg2State.ofStarRis] using hVrPsd.re_dotProduct_nonneg _

/-- One inner iteration transition `stPrev → stNext` of the passive STAR-RIS SROCR procedure for
fixed active precoder `sdr` and Dinkelbach parameter `ω`: either $\mathbf{P_{B2}}$ is solvable
and `(stNext.Vt, stNext.Vr)` minimizes the convex quadratic MM surrogate `passiveMmObj` over the
exact SDP feasible set `pb2SubproblemSet net sdr stPrev` while keeping `deltaT, deltaR` unchanged,
or `pb2SubproblemSet net sdr stPrev` is empty and `stNext` retains `(stPrev.Vt, stPrev.Vr)` while
halving `deltaT, deltaR`, updating `tauT, tauR` via `srocrRatioUpdate`. -/
def Alg2Step (net : IsacNetwork N M K I) (sdr : SdrPrecoders N K) (ω : ℝ)
    (stPrev stNext : Alg2State net sdr) : Prop :=
  let Q := sdr.transmitCov
  let uT := srocrMaxEigvec stPrev.Vt stPrev.vt_posSemidef.isHermitian
  let uR := srocrMaxEigvec stPrev.Vr stPrev.vr_posSemidef.isHermitian
  ((FeasiblePB2 net sdr uT uR stPrev.tauT stPrev.tauR stNext.Vt stNext.Vr ∧
    IsMinOn (fun p ↦ passiveMmObj net ω Q stPrev.Vt p.1)
      (pb2SubproblemSet net sdr stPrev) (stNext.Vt, stNext.Vr) ∧
    stNext.deltaT = stPrev.deltaT ∧
    stNext.deltaR = stPrev.deltaR) ∨
   (pb2SubproblemSet net sdr stPrev = ∅ ∧
    stNext.Vt = stPrev.Vt ∧
    stNext.Vr = stPrev.Vr ∧
    stNext.deltaT = stPrev.deltaT / 2 ∧
    stNext.deltaR = stPrev.deltaR / 2)) ∧
  stNext.tauT = srocrRatioUpdate
    (srocrMaxEigval stNext.Vt stNext.vt_posSemidef.isHermitian)
    (stNext.Vt.trace).re stNext.deltaT ∧
  stNext.tauR = srocrRatioUpdate
    (srocrMaxEigval stNext.Vr stNext.vr_posSemidef.isHermitian)
    (stNext.Vr.trace).re stNext.deltaR

@[simp] theorem alg2Step_iff (net : IsacNetwork N M K I) (sdr : SdrPrecoders N K) (ω : ℝ)
    (stPrev stNext : Alg2State net sdr) :
    Alg2Step net sdr ω stPrev stNext ↔
      let Q := sdr.transmitCov
      let uT := srocrMaxEigvec stPrev.Vt stPrev.vt_posSemidef.isHermitian
      let uR := srocrMaxEigvec stPrev.Vr stPrev.vr_posSemidef.isHermitian
      ((FeasiblePB2 net sdr uT uR stPrev.tauT stPrev.tauR stNext.Vt stNext.Vr ∧
        IsMinOn (fun p ↦ passiveMmObj net ω Q stPrev.Vt p.1)
          (pb2SubproblemSet net sdr stPrev) (stNext.Vt, stNext.Vr) ∧
        stNext.deltaT = stPrev.deltaT ∧
        stNext.deltaR = stPrev.deltaR) ∨
       (pb2SubproblemSet net sdr stPrev = ∅ ∧
        stNext.Vt = stPrev.Vt ∧
        stNext.Vr = stPrev.Vr ∧
        stNext.deltaT = stPrev.deltaT / 2 ∧
        stNext.deltaR = stPrev.deltaR / 2)) ∧
      stNext.tauT = srocrRatioUpdate
        (srocrMaxEigval stNext.Vt stNext.vt_posSemidef.isHermitian)
        (stNext.Vt.trace).re stNext.deltaT ∧
      stNext.tauR = srocrRatioUpdate
        (srocrMaxEigval stNext.Vr stNext.vr_posSemidef.isHermitian)
        (stNext.Vr.trace).re stNext.deltaR := by
  rfl

/-- Stopping criterion of the passive STAR-RIS SROCR procedure:
$|1 - \tau_t^{(l+1)}| \le \epsilon_1$, $|1 - \tau_r^{(l+1)}| \le \epsilon_1$, and adjacent MM
surrogate objective difference at most $\epsilon_2$. -/
def alg2Converged (net : IsacNetwork N M K I) (sdr : SdrPrecoders N K) (ω ε1 ε2 : ℝ)
    (stPrev stNext : Alg2State net sdr) : Prop :=
  let Q := sdr.transmitCov
  |1 - stNext.tauT| ≤ ε1 ∧
    |1 - stNext.tauR| ≤ ε1 ∧
    |passiveMmObj net ω Q stPrev.Vt stNext.Vt - passiveMmObj net ω Q stPrev.Vt stPrev.Vt| ≤ ε2

@[simp] theorem alg2Converged_iff (net : IsacNetwork N M K I) (sdr : SdrPrecoders N K)
    (ω ε1 ε2 : ℝ) (stPrev stNext : Alg2State net sdr) :
    alg2Converged net sdr ω ε1 ε2 stPrev stNext ↔
      let Q := sdr.transmitCov
      |1 - stNext.tauT| ≤ ε1 ∧
        |1 - stNext.tauR| ≤ ε1 ∧
        |passiveMmObj net ω Q stPrev.Vt stNext.Vt - passiveMmObj net ω Q stPrev.Vt stPrev.Vt| ≤
          ε2 := by
  rfl

/-- When a passive SROCR step runs from a self-feasible zero-step-size state (`deltaT = 0`,
`deltaR = 0`), the updated state `stNext` remains self-feasible in `pb2SubproblemSet net sdr stNext`
with `deltaT = 0, deltaR = 0`. -/
theorem Alg2Step.mem_pb2SubproblemSet_next_of_delta_zero {net : IsacNetwork N M K I}
    {sdr : SdrPrecoders N K} {ω : ℝ} {stPrev stNext : Alg2State net sdr}
    (hself : (stPrev.Vt, stPrev.Vr) ∈ pb2SubproblemSet net sdr stPrev)
    (hdT : stPrev.deltaT = 0) (hdR : stPrev.deltaR = 0)
    (hstep : Alg2Step net sdr ω stPrev stNext) :
    (stNext.Vt, stNext.Vr) ∈ pb2SubproblemSet net sdr stNext ∧
      stNext.deltaT = 0 ∧ stNext.deltaR = 0 := by
  rw [alg2Step_iff] at hstep
  rcases hstep with ⟨⟨hpb2, _, hdT_next, hdR_next⟩ | ⟨hempty, _⟩, hτT, hτR⟩
  · have hdT0 : stNext.deltaT = 0 := hdT_next.trans hdT
    have hdR0 : stNext.deltaR = 0 := hdR_next.trans hdR
    refine ⟨?_, hdT0, hdR0⟩
    rw [feasiblePB2_iff] at hpb2
    rw [mem_pb2SubproblemSet_iff, feasiblePB2_iff]
    rcases hpb2 with ⟨hVtPsd, hVrPsd, hrates, hdiag, hVrLast, hVtLast, _, _⟩
    refine ⟨hVtPsd, hVrPsd, hrates, hdiag, hVrLast, hVtLast, ?_, ?_⟩
    · rw [hτT, hdT0]
      exact srocrConstraint_self_of_delta_zero hVtPsd stNext.vt_ne_zero
    · rw [hτR, hdR0]
      exact srocrConstraint_self_of_delta_zero hVrPsd stNext.vr_ne_zero
  · exact absurd hself (by rw [hempty]; exact Set.notMem_empty _)

/-- Every inner iteration of the passive STAR-RIS SROCR procedure starting from a self-feasible
iterate `(stPrev.Vt, stPrev.Vr) ∈ pb2SubproblemSet net sdr stPrev` decreases the relaxed Kronecker
quadratic form whenever `sdr.IsPsd` and `0 < net.sigmaSqr`. -/
theorem Alg2Step.kroneckerQuad_mono {net : IsacNetwork N M K I} {sdr : SdrPrecoders N K} {ω : ℝ}
    (hpsd : sdr.IsPsd) (hσ : 0 < net.sigmaSqr) {stPrev stNext : Alg2State net sdr}
    (hself : (stPrev.Vt, stPrev.Vr) ∈ pb2SubproblemSet net sdr stPrev)
    (hstep : Alg2Step net sdr ω stPrev stNext) :
    (star (Matrix.vec stNext.Vt) ⬝ᵥ
        (passiveKroneckerMatrix net ω sdr.transmitCov *ᵥ Matrix.vec stNext.Vt)).re ≤
      (star (Matrix.vec stPrev.Vt) ⬝ᵥ
        (passiveKroneckerMatrix net ω sdr.transmitCov *ᵥ Matrix.vec stPrev.Vt)).re := by
  rw [alg2Step_iff] at hstep
  rcases hstep.1 with ⟨_, hmin, _, _⟩ | ⟨_, hVt, _⟩
  · have hmm := hmin hself
    rw [Set.mem_ofPred_eq] at hmm
    dsimp only at hmm
    have hmaj :=
      (isMajorizerOn_passiveMmObj_hermitian net ω hpsd.posSemidef_transmitCov hσ).le_of_le
        stPrev.vt_posSemidef.isHermitian stNext.vt_posSemidef.isHermitian hmm
    simpa only [Matrix.hermQuadForm_def, RCLike.re_to_complex] using hmaj
  · rw [hVt]

/-- Finite-chain passive SROCR descent: along any finite `Alg2Step` trajectory of self-feasible
relaxed SDP states, the vectorized Kronecker quadratic form is monotone non-increasing. -/
theorem Alg2Step.chain_kroneckerQuad_mono {net : IsacNetwork N M K I} {sdr : SdrPrecoders N K}
    {ω : ℝ} (hpsd : sdr.IsPsd) (hσ : 0 < net.sigmaSqr) {m : ℕ}
    (seq : Fin (m + 2) → Alg2State net sdr)
    (hstep : ∀ j : Fin (m + 1), Alg2Step net sdr ω (seq j.castSucc) (seq j.succ))
    (hself : ∀ j : Fin (m + 1),
      ((seq j.castSucc).Vt, (seq j.castSucc).Vr) ∈ pb2SubproblemSet net sdr (seq j.castSucc)) :
    (star (Matrix.vec (seq (Fin.last (m + 1))).Vt) ⬝ᵥ
        (passiveKroneckerMatrix net ω sdr.transmitCov *ᵥ
          Matrix.vec (seq (Fin.last (m + 1))).Vt)).re ≤
      (star (Matrix.vec (seq 0).Vt) ⬝ᵥ
        (passiveKroneckerMatrix net ω sdr.transmitCov *ᵥ Matrix.vec (seq 0).Vt)).re := by
  have hwalk : ∀ n : ℕ, (hn : n ≤ m + 1) →
      (star (Matrix.vec (seq ⟨n, Nat.lt_succ_of_le hn⟩).Vt) ⬝ᵥ
          (passiveKroneckerMatrix net ω sdr.transmitCov *ᵥ
            Matrix.vec (seq ⟨n, Nat.lt_succ_of_le hn⟩).Vt)).re ≤
        (star (Matrix.vec (seq 0).Vt) ⬝ᵥ
          (passiveKroneckerMatrix net ω sdr.transmitCov *ᵥ Matrix.vec (seq 0).Vt)).re := by
    intro n hn
    induction n with
    | zero => exact le_rfl
    | succ n ih =>
      have hn' : n ≤ m + 1 := Nat.le_of_succ_le hn
      have hlt : n < m + 1 := Nat.lt_of_succ_le hn
      exact ((hstep ⟨n, hlt⟩).kroneckerQuad_mono hpsd hσ (hself ⟨n, hlt⟩)).trans (ih hn')
  simpa [Fin.last] using hwalk (m + 1) le_rfl

/-- Every inner iteration of the passive STAR-RIS SROCR procedure between rank-one STAR-RIS
configurations `ΦPrev` and `ΦNext` at $\omega = \gamma_{\mathrm{bs}}(\mathbf{\Phi}_{\mathrm{prev}},
\mathbf{Q})$ is monotone non-decreasing in sensing SINR $\gamma_{\mathrm{bs}}$. -/
theorem Alg2Step.sensingSinr_mono {net : IsacNetwork N M K I} {sdr : SdrPrecoders N K}
    (hpsd : sdr.IsPsd) (hN : 0 < N) (hσ : 0 < net.sigmaSqr)
    {ΦPrev ΦNext : StarRisElements M} {stPrev stNext : Alg2State net sdr}
    (hVtPrev : stPrev.Vt = starRisTransMat ΦPrev) (hVtNext : stNext.Vt = starRisTransMat ΦNext)
    (hself : (stPrev.Vt, stPrev.Vr) ∈ pb2SubproblemSet net sdr stPrev)
    (hstep : Alg2Step net sdr (sensingSinrCov net ΦPrev sdr.transmitCov) stPrev stNext) :
    sensingSinrCov net ΦPrev sdr.transmitCov ≤ sensingSinrCov net ΦNext sdr.transmitCov := by
  set ω := sensingSinrCov net ΦPrev sdr.transmitCov
  have hkron := hstep.kroneckerQuad_mono hpsd hσ hself
  rw [hVtPrev, hVtNext] at hkron
  have hdink : dinkelbachObj net ΦNext ω sdr.transmitCov ≤
      dinkelbachObj net ΦPrev ω sdr.transmitCov := by
    rw [dinkelbachObj_eq_kroneckerQuad, dinkelbachObj_eq_kroneckerQuad]
    linarith
  rw [dinkelbachObj_self net ΦPrev hpsd.posSemidef_transmitCov hN hσ] at hdink
  exact sensingSinrCov_ge_of_dinkelbachObj_nonpos net ΦNext hpsd.posSemidef_transmitCov hN hσ hdink

/-- Rank-one recovery at termination of a finite `Alg2Step` chain starting at `Alg2State.init
ΦPrev`: if the terminal relaxed SDP matrices have rank at most `1`, they reconstruct an
energy-conserving STAR-RIS configuration `ΦNext` preserving `FeasiblePB1Sdr` and monotonically
improving sensing SINR. -/
theorem Alg2Step.exists_starRisElements_of_rankOne {net : IsacNetwork N M K I}
    {sdr : SdrPrecoders N K} (hp : sdr.totalPower ≤ net.pMax) (hpsd : sdr.IsPsd)
    (hw0 : sdr.w0 = 0) (hc0 : ∀ k : Fin K, 0 ≤ sdr.c k)
    (hσk : ∀ k : Fin K, 0 < net.sigmaSq k) (hN : 0 < N) (hσ : 0 < net.sigmaSqr)
    {ΦPrev : StarRisElements M}
    {m : ℕ} (seq : Fin (m + 2) → Alg2State net sdr) (hinit : seq 0 = Alg2State.init ΦPrev)
    (hstep : ∀ j : Fin (m + 1),
      Alg2Step net sdr (sensingSinrCov net ΦPrev sdr.transmitCov) (seq j.castSucc) (seq j.succ))
    (hself : ∀ j : Fin (m + 1),
      ((seq j.castSucc).Vt, (seq j.castSucc).Vr) ∈ pb2SubproblemSet net sdr (seq j.castSucc))
    (hVtRank : (seq (Fin.last (m + 1))).Vt.rank ≤ 1)
    (hVrRank : (seq (Fin.last (m + 1))).Vr.rank ≤ 1) :
    ∃ ΦNext : StarRisElements M,
      ΦNext.EnergyConserving ∧
      starRisTransMat ΦNext = (seq (Fin.last (m + 1))).Vt ∧
      starRisReflMat ΦNext = (seq (Fin.last (m + 1))).Vr ∧
      FeasiblePB1Sdr net ΦNext sdr ∧
      sensingSinrCov net ΦPrev sdr.transmitCov ≤ sensingSinrCov net ΦNext sdr.transmitCov := by
  let idx : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
  have hcast : idx.succ = Fin.last (m + 1) := by ext; simp [idx]
  have hlast_mem : ((seq (Fin.last (m + 1))).Vt, (seq (Fin.last (m + 1))).Vr) ∈
      pb2SubproblemSet net sdr (seq idx.castSucc) := by
    have hs := hstep idx
    have hm := hself idx
    rw [alg2Step_iff] at hs
    rcases hs.1 with ⟨hpb2, _⟩ | ⟨hempty, _⟩
    · rwa [mem_pb2SubproblemSet_iff, ← hcast]
    · exact absurd hm (by rw [hempty]; exact Set.notMem_empty _)
  rw [mem_pb2SubproblemSet_iff] at hlast_mem
  obtain ⟨ΦNext, hEc, hVt, hVr, hsdrNext⟩ :=
    feasiblePB1Sdr_of_rankOne_feasiblePB2 net hσk hp hpsd hw0 hc0 hlast_mem hVtRank hVrRank
  dsimp only at hVt hVr
  refine ⟨ΦNext, hEc, hVt, hVr, hsdrNext, ?_⟩
  set ω := sensingSinrCov net ΦPrev sdr.transmitCov
  have hkron := Alg2Step.chain_kroneckerQuad_mono (ω := ω) hpsd hσ seq hstep hself
  have hVt0 : (seq 0).Vt = starRisTransMat ΦPrev := by rw [hinit]; rfl
  rw [hVt0, ← hVt] at hkron
  have hdink : dinkelbachObj net ΦNext ω sdr.transmitCov ≤
      dinkelbachObj net ΦPrev ω sdr.transmitCov := by
    rw [dinkelbachObj_eq_kroneckerQuad, dinkelbachObj_eq_kroneckerQuad]
    linarith
  rw [dinkelbachObj_self net ΦPrev hpsd.posSemidef_transmitCov hN hσ] at hdink
  exact sensingSinrCov_ge_of_dinkelbachObj_nonpos net ΦNext hpsd.posSemidef_transmitCov hN hσ hdink

end InnerPassiveAlgorithm

end Papers.arxiv_2411_09154
