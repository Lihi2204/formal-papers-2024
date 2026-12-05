module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Esposito, Andersen Ang, "Chordal-NMF
   with Riemannian Multiplicative Update", arXiv:2405.12823, https://arxiv.org/abs/2405.12823.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Vec
public import TauCeti.Analysis.Matrix.Sqrt
public import Papers.arxiv_2405_12823.GradientTools
public import Papers.arxiv_2405_12823.RiemannianMU

/-!
# Matrix-Wise $W$-Subproblem, Twisted Spectrahedron, and EPG / RMU Updates

This module formalizes Section 3.2 (`sec:W`), Appendix C (`sec:W:subsect:singleW`), and
Appendix D (`sec:app:efficient_RgradW:n2`) of `arXiv:2405.12823`: the Frobenius inner-product
reformulation of the $W$-subproblem, the twisted spectrahedron shell $\mathcal{M}_j$, its
tangent space $T_{\mathbf{Z}}\mathcal{M}_j$, Proposition 7 (`prop:orth_projMatrixMan`) proving
that $\proj_{T_{\mathbf{Z}}\mathcal{M}_j}$ is the orthogonal projector, Proposition 8
(`prop:retract_Mj`) proving that $\mathcal{R}_{\mathbf{Z}}$ is a metric retraction, Lemma 5
(`RMU_W_n1`) for $n = 1$, Proposition 6 (`prop:gradient_W`) for the Frobenius gradient $\nabla
F(\mathbf{W})$ and Euclidean Projected Gradient (EPG) update, and the $n = 2$ product
spectrahedra $\mathcal{M}^{[2]}$ with Kronecker vectorization.

## Main declarations

* `Papers.«arxiv-2405.12823».wSubproblemObjective`,
  `Papers.«arxiv-2405.12823».wSubproblemObjective_eq_sum_ray`: Frobenius inner-product
  reformulation of `(W-subproblem)`.
* `Papers.«arxiv-2405.12823».twistedSpectrahedron`,
  `Papers.«arxiv-2405.12823».twistedTangentSpace`: twisted spectrahedron shell $\mathcal{M}_j$
  (`eq:matrix_man`) and tangent space $T_{\mathbf{Z}}\mathcal{M}_j$ (`def:TangentMatrixMan`).
* `Papers.«arxiv-2405.12823».projTwistedTangent`,
  `Papers.«arxiv-2405.12823».projTwistedTangent_unique`: Proposition 7
  (`prop:orth_projMatrixMan`) establishing range, idempotence, orthogonality, self-adjointness,
  and uniqueness of the orthogonal decomposition.
* `Papers.«arxiv-2405.12823».retractTwisted`, `Papers.«arxiv-2405.12823».retractTwisted_mem`,
  `Papers.«arxiv-2405.12823».hasDerivAt_retractTwisted_curve`: Proposition 8 (`prop:retract_Mj`).
* `Papers.«arxiv-2405.12823».rmuUpdateW1`,
  `Papers.«arxiv-2405.12823».rmuUpdateW1_isEntrywiseNonneg`,
  `Papers.«arxiv-2405.12823».rmuUpdateW1_mem_twistedSpectrahedron`: Lemma 5 (`RMU_W_n1`).
* `Papers.«arxiv-2405.12823».wSubproblemGrad`,
  `Papers.«arxiv-2405.12823».hasDerivAt_wSubproblemObjective`,
  `Papers.«arxiv-2405.12823».epgUpdateW`: Proposition 6 (`prop:gradient_W`) and EPG step.
* `Papers.«arxiv-2405.12823».spectrahedra2`, `Papers.«arxiv-2405.12823».spectrahedra2TangentSpace`,
  `Papers.«arxiv-2405.12823».vec_mul_linComb_eq_kronecker`,
  `Papers.«arxiv-2405.12823».projSpectrahedra2`: Appendix D ($n = 2$ product spectrahedra).

## Source correspondence

* Section 3.2 (`sec:W`, `main_final.tex`, lines 903–984)
* Lemma 5 (`RMU_W_n1`, `main_final.tex`, lines 932–950)
* Proposition 6 (`prop:gradient_W`, `main_final.tex`, lines 967–978)
* Appendix C (`sec:W:subsect:singleW`, `main_final.tex`, lines 1414–1520), including
  Proposition 7 (`prop:orth_projMatrixMan`) and Proposition 8 (`prop:retract_Mj`)
* Appendix D (`sec:app:efficient_RgradW:n2`, `main_final.tex`, lines 1527–1694)
-/

@[expose] public section

noncomputable section

open scoped RealInnerProductSpace Matrix Kronecker Matrix.Norms.Frobenius

namespace Papers.arxiv_2405_12823

section WSubproblemReformulation

variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]

/-- Frobenius inner product identity $\langle \mathbf{m}\mathbf{h}^\top, \mathbf{W}
\rangle_{\mathrm{F}} = \langle \mathbf{m}, \mathbf{W}\mathbf{h} \rangle$. -/
theorem frobenius_inner_vecMulVec_eq (mCol : m → ℝ) (hCol : r → ℝ) (W : Matrix m r ℝ) :
    ⟪Matrix.vecMulVec mCol hCol, W⟫ =
      ⟪WithLp.toLp 2 mCol, WithLp.toLp 2 (W *ᵥ hCol)⟫ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.vecMulVec_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
  calc
    ∑ i : m, ∑ j : r, mCol i * hCol j * W i j
        = ∑ i : m, (∑ j : r, W i j * hCol j) * mCol i := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          ring

/-- Frobenius inner product identity $\langle \mathbf{W}, \mathbf{W}(\mathbf{h}\mathbf{h}^\top)
\rangle_{\mathrm{F}} = \|\mathbf{W}\mathbf{h}\|_2^2$. -/
theorem frobenius_inner_mul_vecMulVec_eq (hCol : r → ℝ) (W : Matrix m r ℝ) :
    ⟪W, W * Matrix.vecMulVec hCol hCol⟫ = ‖WithLp.toLp 2 (W *ᵥ hCol)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply, Matrix.vecMulVec_apply,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mulVec, dotProduct]
  calc
    ∑ i : m, ∑ j : r, W i j * ∑ k : r, W i k * (hCol k * hCol j)
        = ∑ i : m, ∑ j : r, ∑ k : r, (W i j * hCol j) * (W i k * hCol k) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          ring
    _ = ∑ i : m, (∑ j : r, W i j * hCol j) * (∑ k : r, W i k * hCol k) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ (Finset.mul_sum _ _ _).symm

omit [Fintype m] [Fintype n] [Fintype r] in
/-- The rank-1 Gram matrix $\mathbf{A}_j = \mathbf{h}_{:j}\mathbf{h}_{:j}^\top$ is symmetric
positive semidefinite. -/
theorem posSemidef_vecMulVec_self [Finite r] (hCol : r → ℝ) :
    (Matrix.vecMulVec hCol hCol).PosSemidef := by
  cases nonempty_fintype r
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun x ↦ ?_⟩
  · ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]
  · simp only [star_trivial, dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply]
    have hsum : ∑ i : r, x i * ∑ j : r, (hCol i * hCol j) * x j =
        (∑ i : r, x i * hCol i) ^ 2 := by
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hsum]
    exact sq_nonneg _

open scoped Classical MatrixOrder in
/-- Appendix C identity (`sec:W:subsect:singleW`): for a positive semidefinite matrix
$\mathbf{A}_j$, $\langle \mathbf{W}, \mathbf{W}\mathbf{A}_j \rangle_{\mathrm{F}} =
\langle \mathbf{W}\mathbf{A}_j^{1/2}, \mathbf{W}\mathbf{A}_j^{1/2} \rangle_{\mathrm{F}}$. -/
theorem frobenius_inner_mul_self_eq_sqrt_mul {A : Matrix r r ℝ}
    (hA : A.PosSemidef) (W : Matrix m r ℝ) :
    ⟪W, W * A⟫ = ⟪W * CFC.sqrt A, W * CFC.sqrt A⟫ := by
  have hsq : CFC.sqrt A * (CFC.sqrt A)ᵀ = A := hA.sqrt_mul_transpose_sqrt
  rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
    Matrix.frobenius_inner_eq_trace_conjTranspose_mul, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
  calc
    (Wᵀ * (W * A)).trace
        = (Wᵀ * (W * (CFC.sqrt A * (CFC.sqrt A)ᵀ))).trace := by rw [hsq]
    _ = ((Wᵀ * (W * CFC.sqrt A)) * (CFC.sqrt A)ᵀ).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((CFC.sqrt A)ᵀ * (Wᵀ * (W * CFC.sqrt A))).trace :=
          Matrix.trace_mul_comm _ _
    _ = (((CFC.sqrt A)ᵀ * Wᵀ) * (W * CFC.sqrt A)).trace := by
          simp only [Matrix.mul_assoc]

/-- Frobenius inner-product objective for `(W-subproblem)`:
$$F(\mathbf{W}) = \sum_{j=1}^n \frac{\langle \mathbf{B}_j, \mathbf{W} \rangle_{\mathrm{F}}}
{\sqrt{\langle \mathbf{W}, \mathbf{W}\mathbf{A}_j \rangle_{\mathrm{F}}}}.$$ -/
def wSubproblemObjective (M : Matrix m n ℝ) (H : Matrix r n ℝ) (W : Matrix m r ℝ) : ℝ :=
  ∑ j : n, ⟪Matrix.vecMulVec (M.col j) (H.col j), W⟫ /
    Real.sqrt ⟪W, W * Matrix.vecMulVec (H.col j) (H.col j)⟫

/-- Equivalence between `(W-subproblem)` and the sum of ray cosines in Algorithm 1 (`alg:BCD`). -/
theorem wSubproblemObjective_eq_sum_ray (M : Matrix m n ℝ) (H : Matrix r n ℝ)
    (W : Matrix m r ℝ) :
    wSubproblemObjective M H W =
      ∑ j : n, ⟪WithLp.toLp 2 (M.col j), WithLp.toLp 2 ((W * H).col j)⟫ /
        ‖WithLp.toLp 2 ((W * H).col j)‖ := by
  simp only [wSubproblemObjective]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcol : W *ᵥ H.col j = (W * H).col j := by
    ext i; simp [Matrix.mulVec, dotProduct, Matrix.mul_apply]
  rw [frobenius_inner_vecMulVec_eq, frobenius_inner_mul_vecMulVec_eq,
    Real.sqrt_sq (norm_nonneg _), hcol]

end WSubproblemReformulation

section TwistedSpectrahedron

variable {m r : Type*} [Fintype m] [Fintype r]

private theorem frob_inner_smul_left (c : ℝ) (X Y : Matrix m r ℝ) :
    ⟪c • X, Y⟫ = c * ⟪X, Y⟫ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum, mul_assoc]

private theorem frob_inner_smul_right (c : ℝ) (X Y : Matrix m r ℝ) :
    ⟪X, c • Y⟫ = c * ⟪X, Y⟫ := by
  rw [real_inner_comm, frob_inner_smul_left, real_inner_comm]

private theorem frob_norm_smul_sq (c : ℝ) (X : Matrix m r ℝ) :
    ‖c • X‖ ^ 2 = c ^ 2 * ‖X‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
    frob_inner_smul_left, frob_inner_smul_right]
  ring

/-- Twisted quadratic form $\langle \mathbf{W}, \mathbf{W}\mathbf{A}_j \rangle_{\mathrm{F}}$. -/
def twistedNormSq (A : Matrix r r ℝ) (W : Matrix m r ℝ) : ℝ :=
  ⟪W, W * A⟫

/-- Twisted seminorm $\|\mathbf{W}\|_{\mathbf{A}_j^{1/2}} =
\sqrt{\langle \mathbf{W}, \mathbf{W}\mathbf{A}_j \rangle_{\mathrm{F}}}$. -/
def twistedNorm (A : Matrix r r ℝ) (W : Matrix m r ℝ) : ℝ :=
  Real.sqrt (twistedNormSq A W)

/-- Shell of a single twisted spectrahedron $\mathcal{M}_j =
\{ \mathbf{W} \in \mathbb{R}^{m \times r} \mid
\langle \mathbf{W}, \mathbf{W}\mathbf{A}_j \rangle_{\mathrm{F}} = 1 \}$
(`eq:matrix_man`). -/
def twistedSpectrahedron (A : Matrix r r ℝ) : Set (Matrix m r ℝ) :=
  { W | twistedNormSq A W = 1 }

/-- Tangent space $T_{\mathbf{Z}}\mathcal{M}_j = \{ \mathbf{W} \in \mathbb{R}^{m \times r}
\mid \langle \mathbf{Z}\mathbf{A}_j, \mathbf{W} \rangle_{\mathrm{F}} = 0 \}$
(`def:TangentMatrixMan`). -/
def twistedTangentSpace (A : Matrix r r ℝ) (Z : Matrix m r ℝ) :
    Submodule ℝ (Matrix m r ℝ) where
  carrier := { W | ⟪Z * A, W⟫ = 0 }
  add_mem' {X Y} hX hY := by
    change ⟪Z * A, X + Y⟫ = 0
    rw [inner_add_right, hX, hY, add_zero]
  zero_mem' := inner_zero_right (Z * A)
  smul_mem' c {X} hX := by
    change ⟪Z * A, c • X⟫ = 0
    rw [frob_inner_smul_right, hX, mul_zero]

@[simp]
theorem mem_twistedTangentSpace_iff (A : Matrix r r ℝ) (Z W : Matrix m r ℝ) :
    W ∈ twistedTangentSpace A Z ↔ ⟪Z * A, W⟫ = 0 :=
  Iff.rfl

/-- Adjoint differential $\mathrm{D}h(\mathbf{Z})^*[\alpha] = 2\alpha\mathbf{Z}\mathbf{A}_j$
in Appendix C. -/
def twistedDiffAdjoint (A : Matrix r r ℝ) (Z : Matrix m r ℝ) (α : ℝ) : Matrix m r ℝ :=
  (2 * α) • (Z * A)

/-- Least-squares covector $\overline{\alpha} = \frac{1}{2}
\frac{\langle \mathbf{Z}\mathbf{A}_j, \mathbf{W} \rangle_{\mathrm{F}}}
{\|\mathbf{Z}\mathbf{A}_j\|_{\mathrm{F}}^2}$ in Appendix C. -/
def twistedCovector (A : Matrix r r ℝ) (Z W : Matrix m r ℝ) : ℝ :=
  (1 / 2 : ℝ) * (⟪Z * A, W⟫ / ‖Z * A‖ ^ 2)

/-- $\overline{\alpha}$ minimizes $\alpha \mapsto \|\mathbf{W} -
\mathrm{D}h(\mathbf{Z})^*[\alpha]\|_{\mathrm{F}}^2$ over $\alpha \in \mathbb{R}$. -/
theorem isMinOn_twistedCovector (A : Matrix r r ℝ) (Z W : Matrix m r ℝ) (hne : Z * A ≠ 0) :
    IsMinOn (fun α : ℝ ↦ ‖W - twistedDiffAdjoint A Z α‖ ^ 2) Set.univ
      (twistedCovector A Z W) := by
  intro α _
  change ‖W - twistedDiffAdjoint A Z (twistedCovector A Z W)‖ ^ 2 ≤
    ‖W - twistedDiffAdjoint A Z α‖ ^ 2
  have hv0 : ‖Z * A‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  have hexpand : ∀ t : ℝ, ‖W - twistedDiffAdjoint A Z t‖ ^ 2 =
      ‖W‖ ^ 2 - 4 * t * ⟪Z * A, W⟫ + 4 * t ^ 2 * ‖Z * A‖ ^ 2 := by
    intro t
    simp only [twistedDiffAdjoint]
    rw [norm_sub_sq_real, frob_inner_smul_right, frob_norm_smul_sq, real_inner_comm]
    ring
  rw [hexpand (twistedCovector A Z W), hexpand α]
  have hdiff :
      (‖W‖ ^ 2 - 4 * α * ⟪Z * A, W⟫ + 4 * α ^ 2 * ‖Z * A‖ ^ 2) -
        (‖W‖ ^ 2 - 4 * twistedCovector A Z W * ⟪Z * A, W⟫ +
          4 * twistedCovector A Z W ^ 2 * ‖Z * A‖ ^ 2) =
      4 * ‖Z * A‖ ^ 2 * (α - twistedCovector A Z W) ^ 2 := by
    simp only [twistedCovector]
    field_simp [hv0]
    ring
  have hnonneg : 0 ≤ 4 * ‖Z * A‖ ^ 2 * (α - twistedCovector A Z W) ^ 2 := by positivity
  linarith

/-- Orthogonal projection $\proj_{T_{\mathbf{Z}}\mathcal{M}_j}(\mathbf{W}) =
\mathbf{W} - \frac{\langle \mathbf{Z}\mathbf{A}_j, \mathbf{W} \rangle_{\mathrm{F}}}
{\|\mathbf{Z}\mathbf{A}_j\|_{\mathrm{F}}^2} \mathbf{Z}\mathbf{A}_j$
(`prop:orth_projMatrixMan`). -/
def projTwistedTangent (A : Matrix r r ℝ) (Z W : Matrix m r ℝ) : Matrix m r ℝ :=
  W - (⟪Z * A, W⟫ / ‖Z * A‖ ^ 2) • (Z * A)

theorem projTwistedTangent_eq_sub_adjoint (A : Matrix r r ℝ) (Z W : Matrix m r ℝ) :
    projTwistedTangent A Z W = W - twistedDiffAdjoint A Z (twistedCovector A Z W) := by
  simp only [projTwistedTangent, twistedDiffAdjoint, twistedCovector]
  congr 1
  congr 1
  ring

/-- Proposition 7 (`prop:orth_projMatrixMan`, range): $\proj_{T_{\mathbf{Z}}\mathcal{M}_j}$
maps into $T_{\mathbf{Z}}\mathcal{M}_j$. -/
theorem projTwistedTangent_mem (A : Matrix r r ℝ) (Z W : Matrix m r ℝ) (hne : Z * A ≠ 0) :
    projTwistedTangent A Z W ∈ twistedTangentSpace A Z := by
  rw [mem_twistedTangentSpace_iff, projTwistedTangent, inner_sub_right,
    frob_inner_smul_right, real_inner_self_eq_norm_sq]
  have hv0 : ‖Z * A‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
  field_simp [hv0]
  ring

theorem projTwistedTangent_eq_self_iff (A : Matrix r r ℝ) (Z W : Matrix m r ℝ) (hne : Z * A ≠ 0) :
    projTwistedTangent A Z W = W ↔ W ∈ twistedTangentSpace A Z := by
  rw [mem_twistedTangentSpace_iff, projTwistedTangent, sub_eq_self]
  constructor
  · intro h
    have hv0 : ‖Z * A‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hne)
    have h0 : ⟪Z * A, (⟪Z * A, W⟫ / ‖Z * A‖ ^ 2) • (Z * A)⟫ = 0 := by
      rw [h, inner_zero_right]
    rw [frob_inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hv0] at h0
    exact h0
  · intro h
    rw [h, zero_div, zero_smul]

/-- Proposition 7 (`prop:orth_projMatrixMan`, idempotence):
$\proj_{T_{\mathbf{Z}}\mathcal{M}_j}^2 = \proj_{T_{\mathbf{Z}}\mathcal{M}_j}$. -/
theorem projTwistedTangent_idempotent (A : Matrix r r ℝ) (Z W : Matrix m r ℝ) (hne : Z * A ≠ 0) :
    projTwistedTangent A Z (projTwistedTangent A Z W) = projTwistedTangent A Z W :=
  (projTwistedTangent_eq_self_iff A Z (projTwistedTangent A Z W) hne).mpr
    (projTwistedTangent_mem A Z W hne)

/-- Proposition 7 (`prop:orth_projMatrixMan`, orthogonality):
$\langle \mathbf{W} - \proj_{T_{\mathbf{Z}}\mathcal{M}_j}(\mathbf{W}), \mathbf{Y}
\rangle_{\mathrm{F}} = 0$ for all $\mathbf{Y} \in T_{\mathbf{Z}}\mathcal{M}_j$. -/
theorem projTwistedTangent_orthogonal (A : Matrix r r ℝ) (Z W : Matrix m r ℝ)
    {Y : Matrix m r ℝ} (hY : Y ∈ twistedTangentSpace A Z) :
    ⟪W - projTwistedTangent A Z W, Y⟫ = 0 := by
  rw [mem_twistedTangentSpace_iff] at hY
  have hsub : W - projTwistedTangent A Z W = (⟪Z * A, W⟫ / ‖Z * A‖ ^ 2) • (Z * A) := by
    simp [projTwistedTangent]
  rw [hsub, frob_inner_smul_left, hY, mul_zero]

/-- Proposition 7 (`prop:orth_projMatrixMan`, self-adjointness):
$\langle \proj_{T_{\mathbf{Z}}\mathcal{M}_j}(\mathbf{U}), \mathbf{V} \rangle_{\mathrm{F}} =
\langle \mathbf{U}, \proj_{T_{\mathbf{Z}}\mathcal{M}_j}(\mathbf{V}) \rangle_{\mathrm{F}}$. -/
theorem projTwistedTangent_selfAdjoint (A : Matrix r r ℝ) (Z U V : Matrix m r ℝ) :
    ⟪projTwistedTangent A Z U, V⟫ = ⟪U, projTwistedTangent A Z V⟫ := by
  simp only [projTwistedTangent, inner_sub_left, inner_sub_right, frob_inner_smul_left,
    frob_inner_smul_right, real_inner_comm U (Z * A)]
  ring

/-- Proposition 7 (`prop:orth_projMatrixMan`, uniqueness of the orthogonal projection):
$\proj_{T_{\mathbf{Z}}\mathcal{M}_j}(\mathbf{W})$ is the unique $\mathbf{P} \in
T_{\mathbf{Z}}\mathcal{M}_j$ such that $\mathbf{W} - \mathbf{P}$ is Frobenius-orthogonal to
$T_{\mathbf{Z}}\mathcal{M}_j$. -/
theorem projTwistedTangent_unique (A : Matrix r r ℝ) (Z W P : Matrix m r ℝ)
    (hne : Z * A ≠ 0) (hP : P ∈ twistedTangentSpace A Z)
    (horth : ∀ Y ∈ twistedTangentSpace A Z, ⟪W - P, Y⟫ = 0) :
    P = projTwistedTangent A Z W := by
  have hmem : P - projTwistedTangent A Z W ∈ twistedTangentSpace A Z :=
    (twistedTangentSpace A Z).sub_mem hP (projTwistedTangent_mem A Z W hne)
  have hdiff : projTwistedTangent A Z W - P = (W - P) - (W - projTwistedTangent A Z W) := by
    abel
  have h0 : ⟪projTwistedTangent A Z W - P, P - projTwistedTangent A Z W⟫ = 0 := by
    rw [hdiff, inner_sub_left, horth _ hmem, projTwistedTangent_orthogonal A Z W hmem, sub_zero]
  have hnorm : ‖P - projTwistedTangent A Z W‖ ^ 2 = 0 := by
    have hneg : projTwistedTangent A Z W - P = -(P - projTwistedTangent A Z W) := by abel
    rw [hneg, inner_neg_left, real_inner_self_eq_norm_sq] at h0
    linarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm))

/-- Metric retraction $\mathcal{R}_{\mathbf{Z}}(\mathbf{W}) =
(\mathbf{Z} + \mathbf{W}) / \|\mathbf{Z} + \mathbf{W}\|_{\mathbf{A}_j^{1/2}}$ onto
$\mathcal{M}_j$ (`prop:retract_Mj`). -/
def retractTwisted (A : Matrix r r ℝ) (Z W : Matrix m r ℝ) : Matrix m r ℝ :=
  (1 / twistedNorm A (Z + W)) • (Z + W)

private theorem twistedNormSq_symm {A : Matrix r r ℝ} (hA : A.IsSymm)
    (X Y : Matrix m r ℝ) :
    ⟪X, Y * A⟫ = ⟪X * A, Y⟫ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.mul_apply]
  calc
    ∑ i : m, ∑ j : r, X i j * ∑ k : r, Y i k * A k j
        = ∑ i : m, ∑ j : r, ∑ k : r, X i j * (Y i k * A k j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]
    _ = ∑ i : m, ∑ k : r, ∑ j : r, X i j * (Y i k * A k j) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
    _ = ∑ i : m, ∑ k : r, (∑ j : r, X i j * A j k) * Y i k := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          have hjk : A k j = A j k := by
            have := congr_fun (congr_fun hA j) k
            simpa using this
          rw [hjk]
          ring

omit [Fintype m] in
private theorem smul_mul_mat (c : ℝ) (X : Matrix m r ℝ) (A : Matrix r r ℝ) :
    (c • X) * A = c • (X * A) := by
  ext i j
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

private theorem twistedNormSq_smul (A : Matrix r r ℝ) (c : ℝ) (X : Matrix m r ℝ) :
    twistedNormSq A (c • X) = c ^ 2 * twistedNormSq A X := by
  simp only [twistedNormSq, smul_mul_mat, frob_inner_smul_left, frob_inner_smul_right]
  ring

theorem twistedNormSq_add_of_mem_tangent {A : Matrix r r ℝ} (hA : A.IsSymm)
    {Z W : Matrix m r ℝ} (hZ : Z ∈ twistedSpectrahedron A)
    (hW : W ∈ twistedTangentSpace A Z) :
    twistedNormSq A (Z + W) = 1 + twistedNormSq A W := by
  simp only [twistedNormSq, Matrix.add_mul, inner_add_left, inner_add_right]
  have h1 : ⟪Z, Z * A⟫ = 1 := hZ
  have h2 : ⟪Z * A, W⟫ = 0 := (mem_twistedTangentSpace_iff A Z W).mp hW
  have h3 : ⟪Z, W * A⟫ = 0 := by
    rw [twistedNormSq_symm hA]
    exact h2
  have h4 : ⟪W, Z * A⟫ = 0 := by
    rw [real_inner_comm]
    exact h2
  linarith

/-- Equation `(def:proj_map_matrix_man)`: for $\mathbf{Z} \in \mathcal{M}_j$ and
$\mathbf{W} \in T_{\mathbf{Z}}\mathcal{M}_j$,
$\mathcal{R}_{\mathbf{Z}}(\mathbf{W}) =
(\mathbf{Z} + \mathbf{W}) / \sqrt{1 + \|\mathbf{W}\|_{\mathbf{A}_j^{1/2}}^2}$. -/
theorem retractTwisted_eq_div_sqrt {A : Matrix r r ℝ} (hA : A.IsSymm)
    {Z W : Matrix m r ℝ} (hWnn : 0 ≤ twistedNormSq A W)
    (hZ : Z ∈ twistedSpectrahedron A) (hW : W ∈ twistedTangentSpace A Z) :
    retractTwisted A Z W =
      (1 / Real.sqrt (1 + twistedNorm A W ^ 2)) • (Z + W) := by
  have hsq : twistedNorm A W ^ 2 = twistedNormSq A W := Real.sq_sqrt hWnn
  rw [retractTwisted, twistedNorm, twistedNormSq_add_of_mem_tangent hA hZ hW, hsq]

/-- Proposition 8 (`prop:retract_Mj`, range): $\mathcal{R}_{\mathbf{Z}}(\mathbf{W}) \in
\mathcal{M}_j$ for $\mathbf{Z} \in \mathcal{M}_j$ and
$\mathbf{W} \in T_{\mathbf{Z}}\mathcal{M}_j$ with $0 \le \langle \mathbf{W},
\mathbf{W}\mathbf{A}_j \rangle_{\mathrm{F}}$. -/
theorem retractTwisted_mem {A : Matrix r r ℝ} (hA : A.IsSymm)
    {Z W : Matrix m r ℝ} (hZ : Z ∈ twistedSpectrahedron A)
    (hW : W ∈ twistedTangentSpace A Z) (hWnn : 0 ≤ twistedNormSq A W) :
    retractTwisted A Z W ∈ twistedSpectrahedron A := by
  rw [retractTwisted_eq_div_sqrt hA hWnn hZ hW]
  have hpos : 0 < 1 + twistedNormSq A W := by linarith
  have hs0 : Real.sqrt (1 + twistedNormSq A W) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  change twistedNormSq A ((1 / Real.sqrt (1 + twistedNorm A W ^ 2)) • (Z + W)) = 1
  have hnsq : twistedNorm A W ^ 2 = twistedNormSq A W := Real.sq_sqrt hWnn
  rw [hnsq, twistedNormSq_smul, twistedNormSq_add_of_mem_tangent hA hZ hW]
  have hsq : Real.sqrt (1 + twistedNormSq A W) ^ 2 = 1 + twistedNormSq A W :=
    Real.sq_sqrt (le_of_lt hpos)
  field_simp [hs0]
  linarith [hsq]

/-- Proposition 8 (`prop:retract_Mj`, Appendix C curve derivative): for
$\mathbf{Z} \in \mathcal{M}_j$ and $\mathbf{W} \in T_{\mathbf{Z}}\mathcal{M}_j$ with
$0 \le \langle \mathbf{W}, \mathbf{W}\mathbf{A}_j \rangle_{\mathrm{F}}$, the curve
$c(t) = \mathcal{R}_{\mathbf{Z}}(t\mathbf{W})$ lies in $\mathcal{M}_j$ for all $t \in \mathbb{R}$
and satisfies $c(0) = \mathbf{Z}$ and $c'(0) = \mathbf{W}$. -/
theorem hasDerivAt_retractTwisted_curve {A : Matrix r r ℝ} (hA : A.IsSymm)
    {Z W : Matrix m r ℝ} (hZ : Z ∈ twistedSpectrahedron A)
    (hW : W ∈ twistedTangentSpace A Z) (hWnn : 0 ≤ twistedNormSq A W) :
    (∀ t : ℝ, retractTwisted A Z (t • W) ∈ twistedSpectrahedron A) ∧
      retractTwisted A Z ((0 : ℝ) • W) = Z ∧
      HasDerivAt (fun t : ℝ ↦ retractTwisted A Z (t • W)) W 0 := by
  have ht_tan : ∀ t : ℝ, t • W ∈ twistedTangentSpace A Z :=
    fun t ↦ (twistedTangentSpace A Z).smul_mem t hW
  have ht_nn : ∀ t : ℝ, 0 ≤ twistedNormSq A (t • W) := by
    intro t
    rw [twistedNormSq_smul]
    exact mul_nonneg (sq_nonneg t) hWnn
  have hnorm_t : ∀ t : ℝ, twistedNorm A (t • W) ^ 2 = t ^ 2 * twistedNormSq A W := by
    intro t
    rw [twistedNorm, Real.sq_sqrt (ht_nn t), twistedNormSq_smul]
  refine ⟨fun t ↦ retractTwisted_mem hA hZ (ht_tan t) (ht_nn t), ?_, ?_⟩
  · rw [retractTwisted_eq_div_sqrt hA (ht_nn 0) hZ (ht_tan 0)]
    simp [twistedNorm, twistedNormSq]
  · have hcurve : (fun t : ℝ ↦ retractTwisted A Z (t • W)) =
        fun t : ℝ ↦ (Real.sqrt (1 + t ^ 2 * twistedNormSq A W))⁻¹ • Z +
          ((Real.sqrt (1 + t ^ 2 * twistedNormSq A W))⁻¹ * t) • W := by
      ext t
      rw [retractTwisted_eq_div_sqrt hA (ht_nn t) hZ (ht_tan t), one_div, hnorm_t t,
        smul_add, mul_smul]
    rw [hcurve]
    let g : ℝ → ℝ := fun t ↦ (Real.sqrt (1 + t ^ 2 * twistedNormSq A W))⁻¹
    have hpoly : HasDerivAt (fun t : ℝ ↦ 1 + t ^ 2 * twistedNormSq A W)
        ((2 * 0) * twistedNormSq A W) 0 := by
      simpa using (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (twistedNormSq A W)).const_add (1 : ℝ))
    have hsqrt : HasDerivAt (fun t : ℝ ↦ Real.sqrt (1 + t ^ 2 * twistedNormSq A W))
        (((2 * (0 : ℝ)) * twistedNormSq A W) /
          (2 * Real.sqrt (1 + (0 : ℝ) ^ 2 * twistedNormSq A W))) 0 :=
      hpoly.sqrt (by norm_num)
    have hg : HasDerivAt g (0 : ℝ) 0 := by
      convert hsqrt.inv (by norm_num) using 1
      norm_num
    have hgt : HasDerivAt (fun t : ℝ ↦ g t * t) (1 : ℝ) 0 := by
      have hmul := hg.fun_mul (hasDerivAt_id' (0 : ℝ))
      simpa [g] using hmul
    refine hasDerivAt_pi.mpr fun i ↦ hasDerivAt_pi.mpr fun j ↦ ?_
    have hsum := (hg.mul_const (Z i j)).fun_add (hgt.mul_const (W i j))
    simpa [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, g] using hsum

end TwistedSpectrahedron

section Lemma1AndProposition5

variable {m n r : Type*} [Fintype m] [Fintype n] [Fintype r]

/-- Positive part $\grad^+ f_j(\mathbf{Z}) =
\frac{\langle \mathbf{Z}\mathbf{A}_j, \mathbf{B}_j \rangle_{\mathrm{F}}}
{\|\mathbf{Z}\mathbf{A}_j\|_{\mathrm{F}}^2} \mathbf{Z}\mathbf{A}_j$ in Lemma 5 (`RMU_W_n1`). -/
def riemannianGradW1Pos (B : Matrix m r ℝ) (A : Matrix r r ℝ) (Z : Matrix m r ℝ) :
    Matrix m r ℝ :=
  (⟪Z * A, B⟫ / ‖Z * A‖ ^ 2) • (Z * A)

theorem riemannianGradW1Pos_def (B : Matrix m r ℝ) (A : Matrix r r ℝ) (Z : Matrix m r ℝ) :
    riemannianGradW1Pos B A Z = (⟪Z * A, B⟫ / ‖Z * A‖ ^ 2) • (Z * A) :=
  rfl

/-- Negative part $\grad^- f_j(\mathbf{Z}) = \mathbf{B}_j$ in Lemma 5 (`RMU_W_n1`). -/
def riemannianGradW1Neg (B : Matrix m r ℝ) : Matrix m r ℝ :=
  B

omit [Fintype m] [Fintype r] in
theorem riemannianGradW1Neg_def (B : Matrix m r ℝ) :
    riemannianGradW1Neg B = B :=
  rfl

theorem riemannianGradW1_eq_sub (B : Matrix m r ℝ) (A : Matrix r r ℝ) (Z : Matrix m r ℝ) :
    projTwistedTangent A Z (-B) = riemannianGradW1Pos B A Z - riemannianGradW1Neg B := by
  simp only [projTwistedTangent, riemannianGradW1Pos, riemannianGradW1Neg, inner_neg_right,
    neg_div, neg_smul]
  abel

theorem riemannianGradW1Pos_isEntrywiseNonneg {B : Matrix m r ℝ} (hB : B.IsEntrywiseNonneg)
    {A : Matrix r r ℝ} (hA : A.IsEntrywiseNonneg) {Z : Matrix m r ℝ} (hZ : Z.IsEntrywiseNonneg) :
    (riemannianGradW1Pos B A Z).IsEntrywiseNonneg := by
  have hZA : (Z * A).IsEntrywiseNonneg := hZ.mul hA
  have hinner : 0 ≤ ⟪Z * A, B⟫ := by
    rw [Matrix.frobenius_real_inner_eq_sum_mul]
    exact Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      mul_nonneg (hZA i j) (hB i j)
  intro i j
  simp only [riemannianGradW1Pos, Matrix.smul_apply, smul_eq_mul]
  exact mul_nonneg (div_nonneg hinner (sq_nonneg _)) (hZA i j)

/-- Unnormalized multiplicative matrix ratio
$\mathbf{W} \odot \grad^- f_j(\mathbf{W}) \oslash \grad^+ f_j(\mathbf{W})$ in Lemma 5. -/
def rmuMatrixRatio (W GPos GNeg : Matrix m r ℝ) : Matrix m r ℝ :=
  Matrix.of fun i j ↦ W i j * GNeg i j / GPos i j

omit [Fintype m] [Fintype r] in
theorem rmuMatrixRatio_apply (W GPos GNeg : Matrix m r ℝ) (i : m) (j : r) :
    rmuMatrixRatio W GPos GNeg i j = W i j * GNeg i j / GPos i j :=
  rfl

/-- Lemma 5 (`RMU_W_n1`, Eq. `(updt:RMU_W_n1manifold)`): RMU update on $\mathbf{W}$ for $n = 1$:
$$\mathbf{W}_{k+1} =
\frac{\mathbf{W}_k \odot \grad^- f_j(\mathbf{W}_k) \oslash \grad^+ f_j(\mathbf{W}_k)}
{\|\mathbf{W}_k \odot \grad^- f_j(\mathbf{W}_k) \oslash \grad^+ f_j(\mathbf{W}_k)
\|_{\mathbf{A}_j^{1/2}}}.$$ -/
def rmuUpdateW1 (B : Matrix m r ℝ) (A : Matrix r r ℝ) (W : Matrix m r ℝ) : Matrix m r ℝ :=
  let num := rmuMatrixRatio W (riemannianGradW1Pos B A W) (riemannianGradW1Neg B)
  (1 / twistedNorm A num) • num

/-- Lemma 5 (`RMU_W_n1`, nonnegativity preservation): $\mathbf{W}_{k+1} \ge \mathbf{0}$
whenever $\mathbf{W}_k \ge \mathbf{0}$, $\mathbf{B}_j \ge \mathbf{0}$, and
$\mathbf{A}_j \ge \mathbf{0}$. -/
theorem rmuUpdateW1_isEntrywiseNonneg {B : Matrix m r ℝ} (hB : B.IsEntrywiseNonneg)
    {A : Matrix r r ℝ} (hA : A.IsEntrywiseNonneg) {W : Matrix m r ℝ} (hW : W.IsEntrywiseNonneg) :
    (rmuUpdateW1 B A W).IsEntrywiseNonneg := by
  intro i j
  simp only [rmuUpdateW1, rmuMatrixRatio, riemannianGradW1Neg, Matrix.smul_apply,
    Matrix.of_apply, smul_eq_mul]
  exact mul_nonneg (one_div_nonneg.mpr (Real.sqrt_nonneg _))
    (div_nonneg (mul_nonneg (hW i j) (hB i j))
      (riemannianGradW1Pos_isEntrywiseNonneg hB hA hW i j))

/-- Lemma 5 (`RMU_W_n1`, manifold membership): when the numerator matrix has positive
twisted norm, $\mathbf{W}_{k+1} \in \mathcal{M}_j$. -/
theorem rmuUpdateW1_mem_twistedSpectrahedron (B : Matrix m r ℝ) (A : Matrix r r ℝ)
    (W : Matrix m r ℝ)
    (hpos : 0 < twistedNormSq A
      (rmuMatrixRatio W (riemannianGradW1Pos B A W) (riemannianGradW1Neg B))) :
    rmuUpdateW1 B A W ∈ twistedSpectrahedron A := by
  set num := rmuMatrixRatio W (riemannianGradW1Pos B A W) (riemannianGradW1Neg B)
  have hs0 : twistedNorm A num ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hpos)
  change twistedNormSq A ((1 / twistedNorm A num) • num) = 1
  rw [twistedNormSq_smul]
  have hsq : twistedNorm A num ^ 2 = twistedNormSq A num := Real.sq_sqrt (le_of_lt hpos)
  field_simp [hs0]
  linarith [hsq]

/-- Single summand of the Euclidean/Frobenius gradient $\nabla F(\mathbf{W})$ in Proposition 6
(`prop:gradient_W`). -/
def wSubproblemGradTerm (B : Matrix m r ℝ) (A : Matrix r r ℝ) (W : Matrix m r ℝ) :
    Matrix m r ℝ :=
  (1 / Real.sqrt ⟪W, W * A⟫) • B -
    (⟪B, W⟫ / (⟪W, W * A⟫ * Real.sqrt ⟪W, W * A⟫)) • (W * A)

theorem wSubproblemGradTerm_def (B : Matrix m r ℝ) (A : Matrix r r ℝ) (W : Matrix m r ℝ) :
    wSubproblemGradTerm B A W =
      (1 / Real.sqrt ⟪W, W * A⟫) • B -
        (⟪B, W⟫ / (⟪W, W * A⟫ * Real.sqrt ⟪W, W * A⟫)) • (W * A) :=
  rfl

/-- Euclidean/Frobenius gradient $\nabla F(\mathbf{W})$ of the $W$-subproblem objective in
Proposition 6 (`prop:gradient_W`, Eq. `(gradient_W)`):
$$\nabla F(\mathbf{W}) = \sum_{j=1}^n \left(
\frac{\mathbf{B}_j}{\langle \mathbf{W}, \mathbf{W}\mathbf{A}_j \rangle_{\mathrm{F}}^{1/2}} -
\frac{\langle \mathbf{B}_j, \mathbf{W} \rangle_{\mathrm{F}} \mathbf{W}\mathbf{A}_j}
{\langle \mathbf{W}, \mathbf{W}\mathbf{A}_j \rangle_{\mathrm{F}}^{3/2}}\right).$$ -/
def wSubproblemGrad (M : Matrix m n ℝ) (H : Matrix r n ℝ) (W : Matrix m r ℝ) : Matrix m r ℝ :=
  ∑ j : n, wSubproblemGradTerm
    (Matrix.vecMulVec (M.col j) (H.col j)) (Matrix.vecMulVec (H.col j) (H.col j)) W

theorem wSubproblemGrad_def (M : Matrix m n ℝ) (H : Matrix r n ℝ) (W : Matrix m r ℝ) :
    wSubproblemGrad M H W =
      ∑ j : n, wSubproblemGradTerm
        (Matrix.vecMulVec (M.col j) (H.col j)) (Matrix.vecMulVec (H.col j) (H.col j)) W :=
  rfl

/-- Proposition 6 (`prop:gradient_W`): `wSubproblemGrad M H W` is the Frobenius gradient of
`wSubproblemObjective M H` at any $\mathbf{W}$ with
$\langle \mathbf{W}, \mathbf{W}\mathbf{A}_j \rangle_{\mathrm{F}} > 0$ for every $j$. -/
theorem hasDerivAt_wSubproblemObjective (M : Matrix m n ℝ) (H : Matrix r n ℝ)
    {W : Matrix m r ℝ}
    (hpos : ∀ j : n, 0 < ⟪W, W * Matrix.vecMulVec (H.col j) (H.col j)⟫)
    (V : Matrix m r ℝ) :
    HasDerivAt (fun t : ℝ ↦ wSubproblemObjective M H (W + t • V))
      ⟪wSubproblemGrad M H W, V⟫ 0 := by
  have hterm : ∀ j ∈ (Finset.univ : Finset n),
      HasDerivAt
        (fun t : ℝ ↦ ⟪Matrix.vecMulVec (M.col j) (H.col j), W + t • V⟫ /
          Real.sqrt ⟪W + t • V, (W + t • V) * Matrix.vecMulVec (H.col j) (H.col j)⟫)
        ⟪wSubproblemGradTerm
          (Matrix.vecMulVec (M.col j) (H.col j)) (Matrix.vecMulVec (H.col j) (H.col j)) W, V⟫
        0 := by
    intro j _
    have hsymm : (Matrix.vecMulVec (H.col j) (H.col j)).IsSymm := by
      ext a b
      simp [Matrix.vecMulVec_apply, mul_comm]
    exact hasDerivAt_frobenius_ray_term
      (Matrix.vecMulVec (M.col j) (H.col j)) hsymm (hpos j) V
  have hsum := HasDerivAt.fun_sum hterm
  have hinner :
      ∑ j : n, ⟪wSubproblemGradTerm
          (Matrix.vecMulVec (M.col j) (H.col j)) (Matrix.vecMulVec (H.col j) (H.col j)) W, V⟫ =
        ⟪wSubproblemGrad M H W, V⟫ := by
    simp only [wSubproblemGrad, Matrix.frobenius_real_inner_eq_sum_mul, Matrix.sum_apply,
      Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
  simpa only [wSubproblemObjective, hinner] using hsum

/-- Euclidean Projected Gradient (EPG) ascent update for maximizing $F(\mathbf{W})$ over
$\mathbf{W} \ge \mathbf{0}$: $\mathbf{W}_{k+1} = [\mathbf{W}_k + \eta \nabla F(\mathbf{W}_k)]_+$.
-/
def epgUpdateW (η : ℝ) (M : Matrix m n ℝ) (H : Matrix r n ℝ) (W : Matrix m r ℝ) :
    Matrix m r ℝ :=
  matPosPart (W + η • wSubproblemGrad M H W)

theorem epgUpdateW_def (η : ℝ) (M : Matrix m n ℝ) (H : Matrix r n ℝ) (W : Matrix m r ℝ) :
    epgUpdateW η M H W = matPosPart (W + η • wSubproblemGrad M H W) :=
  rfl

theorem epgUpdateW_isEntrywiseNonneg (η : ℝ) (M : Matrix m n ℝ) (H : Matrix r n ℝ)
    (W : Matrix m r ℝ) :
    (epgUpdateW η M H W).IsEntrywiseNonneg :=
  matPosPart_isEntrywiseNonneg _

end Lemma1AndProposition5

section AppendixDSpectrahedra2

variable {m r : Type*} [Fintype m] [Fintype r]

/-- Product spectrahedra manifold $\mathcal{M}^{[2]} = \{ \mathbf{W} \in \mathbb{R}^{m \times r}
\mid \langle \mathbf{W}, \mathbf{W}\mathbf{A}_1 \rangle_{\mathrm{F}} = 1 \land
\langle \mathbf{W}, \mathbf{W}\mathbf{A}_2 \rangle_{\mathrm{F}} = 1 \}$
in Appendix D (`eq:matrix_mantot`). -/
def spectrahedra2 (A₁ A₂ : Matrix r r ℝ) : Set (Matrix m r ℝ) :=
  twistedSpectrahedron A₁ ∩ twistedSpectrahedron A₂

/-- Tangent space $T_{\mathbf{Z}}\mathcal{M}^{[2]} = \{ \mathbf{W} \in \mathbb{R}^{m \times r}
\mid \langle \mathbf{W}\mathbf{A}_1, \mathbf{Z} \rangle_{\mathrm{F}} = 0 \land
\langle \mathbf{W}\mathbf{A}_2, \mathbf{Z} \rangle_{\mathrm{F}} = 0 \}$ in Appendix D. -/
def spectrahedra2TangentSpace (A₁ A₂ : Matrix r r ℝ) (Z : Matrix m r ℝ) :
    Submodule ℝ (Matrix m r ℝ) :=
  twistedTangentSpace A₁ Z ⊓ twistedTangentSpace A₂ Z

/-- Adjoint differential $\mathrm{D}h(\mathbf{W})^*[\boldsymbol{\alpha}] =
2\mathbf{W}(\alpha_1\mathbf{A}_1 + \alpha_2\mathbf{A}_2)$ in Appendix D. -/
def spectrahedra2DiffAdjoint (A₁ A₂ : Matrix r r ℝ) (W : Matrix m r ℝ) (α₁ α₂ : ℝ) :
    Matrix m r ℝ :=
  (2 : ℝ) • (W * (α₁ • A₁ + α₂ • A₂))

omit [Fintype m] in
/-- Kronecker-product vectorization identity in Appendix D:
$\mathrm{vec}\big(\mathbf{Z}(\alpha_1\mathbf{A}_1 + \alpha_2\mathbf{A}_2)\big) =
(\mathbf{I}_r \otimes_{\mathrm{K}} \mathbf{Z}) \,
\mathrm{vec}(\alpha_1\mathbf{A}_1 + \alpha_2\mathbf{A}_2)$. -/
theorem vec_mul_linComb_eq_kronecker [DecidableEq r] (A₁ A₂ : Matrix r r ℝ)
    (Z : Matrix m r ℝ) (α₁ α₂ : ℝ) :
    Matrix.vec (Z * (α₁ • A₁ + α₂ • A₂)) =
      ((1 : Matrix r r ℝ) ⊗ₖ Z) *ᵥ (α₁ • Matrix.vec A₁ + α₂ • Matrix.vec A₂) := by
  rw [Matrix.vec_mul_eq_mulVec, Matrix.vec_add, Matrix.vec_smul, Matrix.vec_smul]

/-- Orthogonal projection $\proj_{T_{\mathbf{Z}}\mathcal{M}^{[2]}}(\mathbf{W}) =
\mathbf{W} - 2\mathbf{Z}(\alpha_1^*\mathbf{A}_1 + \alpha_2^*\mathbf{A}_2)$
in Appendix D (`M2:proj`). -/
def projSpectrahedra2 (A₁ A₂ : Matrix r r ℝ) (Z : Matrix m r ℝ) (α₁ α₂ : ℝ)
    (W : Matrix m r ℝ) : Matrix m r ℝ :=
  W - (2 : ℝ) • (Z * (α₁ • A₁ + α₂ • A₂))

omit [Fintype m] in
theorem projSpectrahedra2_def (A₁ A₂ : Matrix r r ℝ) (Z : Matrix m r ℝ) (α₁ α₂ : ℝ)
    (W : Matrix m r ℝ) :
    projSpectrahedra2 A₁ A₂ Z α₁ α₂ W = W - (2 : ℝ) • (Z * (α₁ • A₁ + α₂ • A₂)) :=
  rfl

/-- When $(\alpha_1^*, \alpha_2^*)$ satisfies the normal equations
$\langle \mathbf{Z}\mathbf{A}_j, \mathbf{W} - 2\mathbf{Z}(\alpha_1^*\mathbf{A}_1 +
\alpha_2^*\mathbf{A}_2) \rangle_{\mathrm{F}} = 0$ ($j = 1, 2$),
`projSpectrahedra2` lands in $T_{\mathbf{Z}}\mathcal{M}^{[2]}$ and its residual is orthogonal
to $T_{\mathbf{Z}}\mathcal{M}^{[2]}$. -/
theorem projSpectrahedra2_mem_and_orthogonal (A₁ A₂ : Matrix r r ℝ) (Z W : Matrix m r ℝ)
    {α₁ α₂ : ℝ}
    (h1 : ⟪Z * A₁, projSpectrahedra2 A₁ A₂ Z α₁ α₂ W⟫ = 0)
    (h2 : ⟪Z * A₂, projSpectrahedra2 A₁ A₂ Z α₁ α₂ W⟫ = 0) :
    projSpectrahedra2 A₁ A₂ Z α₁ α₂ W ∈ spectrahedra2TangentSpace A₁ A₂ Z ∧
      ∀ Y ∈ spectrahedra2TangentSpace A₁ A₂ Z,
        ⟪W - projSpectrahedra2 A₁ A₂ Z α₁ α₂ W, Y⟫ = 0 := by
  refine ⟨⟨(mem_twistedTangentSpace_iff A₁ Z _).mpr h1,
    (mem_twistedTangentSpace_iff A₂ Z _).mpr h2⟩, ?_⟩
  intro Y hY
  have hY1 : ⟪Z * A₁, Y⟫ = 0 := (mem_twistedTangentSpace_iff A₁ Z Y).mp hY.1
  have hY2 : ⟪Z * A₂, Y⟫ = 0 := (mem_twistedTangentSpace_iff A₂ Z Y).mp hY.2
  have hres : W - projSpectrahedra2 A₁ A₂ Z α₁ α₂ W =
      (2 * α₁) • (Z * A₁) + (2 * α₂) • (Z * A₂) := by
    simp only [projSpectrahedra2, Matrix.mul_add, Matrix.mul_smul, smul_add, smul_smul,
      sub_sub_cancel]
  rw [hres, inner_add_left, frob_inner_smul_left, frob_inner_smul_left, hY1, hY2]
  ring

end AppendixDSpectrahedra2

end Papers.arxiv_2405_12823
