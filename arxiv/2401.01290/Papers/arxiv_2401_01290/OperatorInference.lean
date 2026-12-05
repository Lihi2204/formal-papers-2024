module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Padovan, Blaine Vollmer, Daniel J.
   Bodony, "Data-driven model reduction via non-intrusive optimization of projection operators
   and reduced-order dynamics", arXiv:2401.01290 (v1), https://arxiv.org/abs/2401.01290, DOI:
   https://doi.org/10.1137/24m1628414. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_01290.PolynomialDynamics

/-!
# Quadratic-Linear Operator Inference Least Squares and Moore–Penrose Minimizer

This module formalizes single-trajectory and weighted multi-trajectory Tikhonov-regularized
quadratic-linear Operator Inference least-squares objectives, normal-equation global optimality,
unique invertible closed-form solutions, and the unconditional Moore–Penrose (`Matrix.pinv`) global
least-squares minimizer from Sections 2.4 and 3 of `manuscript.tex`
(`arXiv:2401.01290v1`, Padovan, Vollmer, and Bodony) under standard Lean axioms.

## Main declarations

- **Quadratic-linear Operator Inference**:
  `OpInfManifold`, `opInfCost`, `opInfRegCost`, `opInfOperatorMatrix`, `opInfOperatorEquiv`,
  `opInfFeatureVec`, `opInfTargetMatrix`, `opInfFeatureMatrix`, `opInfWeightedTargetMatrix`,
  `opInfWeightedFeatureMatrix`, `opInfPenaltyDiag`, `opInfPenaltyMatrix`,
  `posSemidef_opInfPenaltyMatrix`, `posDef_opInfPenaltyMatrix`, `opInfCost_eq_trace`,
  `opInfRegCost_eq_trace_add_penalty`, `forall_le_opInfCost_iff`, `forall_le_opInfRegCost_iff`,
  `forall_le_opInfRegCost_iff_eq_inv`, `opInfPinvOperatorMatrix`, `opInfPinvParams`,
  `opInfCost_opInfPinvParams_le`.

## Source correspondence

- `manuscript.tex` (`arXiv:2401.01290v1`):
  - `\label{subsec:connection}`, `\eqref{eq:opt_problem_opinf}` (lines 352–366):
    `OpInfManifold`, `opInfCost`, `opInfOperatorMatrix`, `opInfOperatorEquiv`, `opInfFeatureVec`,
    `opInfTargetMatrix`, `opInfFeatureMatrix`, `opInfCost_eq_trace`, `forall_le_opInfCost_iff`,
    `opInfPinvOperatorMatrix`, `opInfPinvParams`, `opInfCost_opInfPinvParams_le`.
  - `\label{sec:toy_model}` regularized multi-trajectory Operator Inference (lines 453–461):
    `opInfRegCost`, `opInfWeightedTargetMatrix`, `opInfWeightedFeatureMatrix`,
    `opInfPenaltyMatrix`, `opInfRegCost_eq_trace_add_penalty`, `forall_le_opInfRegCost_iff`,
    `forall_le_opInfRegCost_iff_eq_inv`.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2401_01290

/-! ### 1. Quadratic-Linear Operator Inference -/

section QuadraticOperatorInference

/-- The parameter domain $\mathcal{M}_{\mathrm{OpInf}} = \mathbb{R}^{r \times r} \times
\mathbb{R}^{r \times r \times r} \times \mathbb{R}^{r \times m}$ of quadratic-linear Operator
Inference. -/
@[expose] def OpInfManifold (r m : ℕ) : Type :=
  Matrix (Fin r) (Fin r) ℝ × (Fin r → Fin r → Fin r → ℝ) × Matrix (Fin r) (Fin m) ℝ

/-- Definitional expansion of `OpInfManifold`. -/
theorem opInfManifold_def (r m : ℕ) :
    OpInfManifold r m =
      (Matrix (Fin r) (Fin r) ℝ × (Fin r → Fin r → Fin r → ℝ) × Matrix (Fin r) (Fin m) ℝ) := by
  rfl

/-- Unregularized single-trajectory quadratic-linear Operator Inference least-squares cost. -/
def opInfCost {r m : Type*} [Fintype r] [Fintype m] {N : ℕ}
    (zSnap zDot : Fin N → r → ℝ) (uSnap : Fin N → m → ℝ)
    (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) : ℝ :=
  ∑ i : Fin N, dotProduct (zDot i - quadReducedDrift Ar Hr Br (zSnap i) (uSnap i))
    (zDot i - quadReducedDrift Ar Hr Br (zSnap i) (uSnap i))

/-- Definitional expansion of `opInfCost`. -/
theorem opInfCost_def {r m : Type*} [Fintype r] [Fintype m] {N : ℕ}
    (zSnap zDot : Fin N → r → ℝ) (uSnap : Fin N → m → ℝ)
    (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) :
    opInfCost zSnap zDot uSnap Ar Hr Br = ∑ i : Fin N,
      dotProduct (zDot i - quadReducedDrift Ar Hr Br (zSnap i) (uSnap i))
        (zDot i - quadReducedDrift Ar Hr Br (zSnap i) (uSnap i)) := by rfl

@[simp, grind =] theorem opInfCost_zero_samples {r m : Type*} [Fintype r] [Fintype m]
    (zSnap zDot : Fin 0 → r → ℝ) (uSnap : Fin 0 → m → ℝ)
    (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) :
    opInfCost zSnap zDot uSnap Ar Hr Br = 0 := by
  rw [opInfCost_def, Finset.univ_eq_empty, Finset.sum_empty]

/-- Nonnegativity of `opInfCost`. -/
theorem opInfCost_nonneg {r m : Type*} [Fintype r] [Fintype m] {N : ℕ}
    (zSnap zDot : Fin N → r → ℝ) (uSnap : Fin N → m → ℝ)
    (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) :
    0 ≤ opInfCost zSnap zDot uSnap Ar Hr Br := by
  rw [opInfCost_def]
  exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ mul_self_nonneg _

/-- Weighted multi-trajectory Tikhonov-regularized quadratic-linear Operator Inference cost. -/
noncomputable def opInfRegCost {r m : Type*} [Fintype r] [Fintype m] {M N : ℕ} (α : Fin M → ℝ)
    (zSnap zDot : Fin M → Fin N → r → ℝ) (uSnap : Fin M → Fin N → m → ℝ)
    (lamA lamH lamB : ℝ) (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) : ℝ :=
  (∑ j : Fin M, (1 / α j) * opInfCost (zSnap j) (zDot j) (uSnap j) Ar Hr Br) +
    lamA * (Arᵀ * Ar).trace + lamH * ((tensor3Matricize Hr)ᵀ * tensor3Matricize Hr).trace +
    lamB * (Brᵀ * Br).trace

/-- Definitional expansion of `opInfRegCost`. -/
theorem opInfRegCost_def {r m : Type*} [Fintype r] [Fintype m] {M N : ℕ} (α : Fin M → ℝ)
    (zSnap zDot : Fin M → Fin N → r → ℝ) (uSnap : Fin M → Fin N → m → ℝ)
    (lamA lamH lamB : ℝ) (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) :
    opInfRegCost α zSnap zDot uSnap lamA lamH lamB Ar Hr Br =
      (∑ j : Fin M, (1 / α j) * opInfCost (zSnap j) (zDot j) (uSnap j) Ar Hr Br) +
        lamA * (Arᵀ * Ar).trace + lamH * ((tensor3Matricize Hr)ᵀ * tensor3Matricize Hr).trace +
        lamB * (Brᵀ * Br).trace := by rfl

/-- Nonnegativity of `opInfRegCost` for positive `α` and nonnegative `lamA, lamH, lamB`. -/
theorem opInfRegCost_nonneg {r m : Type*} [Fintype r] [Fintype m] {M N : ℕ} {α : Fin M → ℝ}
    (hα : ∀ j, 0 < α j) (zSnap zDot : Fin M → Fin N → r → ℝ) (uSnap : Fin M → Fin N → m → ℝ)
    {lamA lamH lamB : ℝ} (hA : 0 ≤ lamA) (hH : 0 ≤ lamH) (hB : 0 ≤ lamB)
    (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) :
    0 ≤ opInfRegCost α zSnap zDot uSnap lamA lamH lamB Ar Hr Br := by
  rw [opInfRegCost_def, trace_transpose_mul_self_eq_sum_sq Ar,
    trace_transpose_mul_self_eq_sum_sq (tensor3Matricize Hr), trace_transpose_mul_self_eq_sum_sq Br]
  have hs1 : 0 ≤ ∑ j : Fin M, (1 / α j) * opInfCost (zSnap j) (zDot j) (uSnap j) Ar Hr Br :=
    Finset.sum_nonneg fun j _ ↦
      mul_nonneg (one_div_nonneg.mpr (hα j).le) (opInfCost_nonneg _ _ _ _ _ _)
  have hsA : 0 ≤ ∑ i : r, ∑ j : r, (Ar i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsH : 0 ≤ ∑ i : r, ∑ j : r × r, (tensor3Matricize Hr i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsB : 0 ≤ ∑ i : r, ∑ j : m, (Br i j) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  nlinarith

/-- Assembled Operator Inference row-block matrix $[A_r \;\; \mathrm{Mat}(H_r) \;\; B_r]$. -/
def opInfOperatorMatrix {r m : Type*} (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ)
    (Br : Matrix r m ℝ) : Matrix r ((r ⊕ (r × r)) ⊕ m) ℝ :=
  Matrix.of fun a col ↦ match col with
    | Sum.inl (Sum.inl b) => Ar a b
    | Sum.inl (Sum.inr bc) => Hr a bc.1 bc.2
    | Sum.inr c => Br a c

/-- Definitional expansion of `opInfOperatorMatrix`. -/
theorem opInfOperatorMatrix_def {r m : Type*} (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ)
    (Br : Matrix r m ℝ) : opInfOperatorMatrix Ar Hr Br = Matrix.of fun a col ↦ match col with
      | Sum.inl (Sum.inl b) => Ar a b
      | Sum.inl (Sum.inr bc) => Hr a bc.1 bc.2
      | Sum.inr c => Br a c := by rfl

@[simp, grind =] theorem opInfOperatorMatrix_inl_inl {r m : Type*} (Ar : Matrix r r ℝ)
    (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) (a b : r) :
    opInfOperatorMatrix Ar Hr Br a (Sum.inl (Sum.inl b)) = Ar a b := by rfl

@[simp, grind =] theorem opInfOperatorMatrix_inl_inr {r m : Type*} (Ar : Matrix r r ℝ)
    (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) (a : r) (bc : r × r) :
    opInfOperatorMatrix Ar Hr Br a (Sum.inl (Sum.inr bc)) = Hr a bc.1 bc.2 := by rfl

@[simp, grind =] theorem opInfOperatorMatrix_inr {r m : Type*} (Ar : Matrix r r ℝ)
    (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) (a : r) (c : m) :
    opInfOperatorMatrix Ar Hr Br a (Sum.inr c) = Br a c := by rfl

/-- Linear isomorphism packaging `(Ar, Hr, Br)` as `Matrix r ((r ⊕ (r × r)) ⊕ m) ℝ`. -/
def opInfOperatorEquiv (r m : Type*) :
    (Matrix r r ℝ × (r → r → r → ℝ) × Matrix r m ℝ) ≃ₗ[ℝ]
      Matrix r ((r ⊕ (r × r)) ⊕ m) ℝ where
  toFun p := opInfOperatorMatrix p.1 p.2.1 p.2.2
  map_add' p q := by
    rcases p with ⟨A₁, H₁, B₁⟩; rcases q with ⟨A₂, H₂, B₂⟩
    ext a col; rcases col with ((b | bc) | c) <;> rfl
  map_smul' α p := by rcases p with ⟨A, H, B⟩; ext a col; rcases col with ((b | bc) | c) <;> rfl
  invFun O := (Matrix.of fun a b ↦ O a (Sum.inl (Sum.inl b)),
    fun a b c ↦ O a (Sum.inl (Sum.inr (b, c))), Matrix.of fun a c ↦ O a (Sum.inr c))
  left_inv p := by rcases p with ⟨A, H, B⟩; rfl
  right_inv O := by ext a col; rcases col with ((b | ⟨b, c⟩) | c) <;> rfl

@[simp, grind =] theorem opInfOperatorEquiv_apply {r m : Type*}
    (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) :
    opInfOperatorEquiv r m (Ar, Hr, Br) = opInfOperatorMatrix Ar Hr Br := by rfl

/-- Inverse action of `opInfOperatorEquiv` unpacking `(Ar, Hr, Br)`. -/
theorem opInfOperatorEquiv_symm_apply {r m : Type*} (O : Matrix r ((r ⊕ (r × r)) ⊕ m) ℝ) :
    (opInfOperatorEquiv r m).symm O =
      (Matrix.of fun a b ↦ O a (Sum.inl (Sum.inl b)),
        fun a b c ↦ O a (Sum.inl (Sum.inr (b, c))),
        Matrix.of fun a c ↦ O a (Sum.inr c)) := by rfl

@[simp, grind =] theorem opInfOperatorEquiv_symm_fst {r m : Type*}
    (O : Matrix r ((r ⊕ (r × r)) ⊕ m) ℝ) :
    ((opInfOperatorEquiv r m).symm O).1 = Matrix.of fun a b ↦ O a (Sum.inl (Sum.inl b)) := by rfl

@[simp, grind =] theorem opInfOperatorEquiv_symm_snd_fst {r m : Type*}
    (O : Matrix r ((r ⊕ (r × r)) ⊕ m) ℝ) (a b c : r) :
    ((opInfOperatorEquiv r m).symm O).2.1 a b c = O a (Sum.inl (Sum.inr (b, c))) := by rfl

@[simp, grind =] theorem opInfOperatorEquiv_symm_snd_snd {r m : Type*}
    (O : Matrix r ((r ⊕ (r × r)) ⊕ m) ℝ) :
    ((opInfOperatorEquiv r m).symm O).2.2 = Matrix.of fun a c ↦ O a (Sum.inr c) := by rfl

/-- Quadratic-linear Operator Inference feature vector $[z;\; z \otimes z;\; u]$. -/
def opInfFeatureVec {r m : Type*} (z : r → ℝ) (u : m → ℝ) : ((r ⊕ (r × r)) ⊕ m) → ℝ
  | Sum.inl (Sum.inl b) => z b
  | Sum.inl (Sum.inr bc) => z bc.1 * z bc.2
  | Sum.inr c => u c

/-- Definitional expansion of `opInfFeatureVec`. -/
theorem opInfFeatureVec_def {r m : Type*} (z : r → ℝ) (u : m → ℝ) :
    opInfFeatureVec z u = fun col ↦ match col with
      | Sum.inl (Sum.inl b) => z b
      | Sum.inl (Sum.inr bc) => z bc.1 * z bc.2
      | Sum.inr c => u c := by rfl

@[simp, grind =] theorem opInfFeatureVec_inl_inl {r m : Type*} (z : r → ℝ) (u : m → ℝ) (b : r) :
    opInfFeatureVec z u (Sum.inl (Sum.inl b)) = z b := by rfl

@[simp, grind =] theorem opInfFeatureVec_inl_inr {r m : Type*} (z : r → ℝ) (u : m → ℝ)
    (bc : r × r) : opInfFeatureVec z u (Sum.inl (Sum.inr bc)) = z bc.1 * z bc.2 := by rfl

@[simp, grind =] theorem opInfFeatureVec_inr {r m : Type*} (z : r → ℝ) (u : m → ℝ) (c : m) :
    opInfFeatureVec z u (Sum.inr c) = u c := by rfl

/-- Multiplying `opInfOperatorMatrix Ar Hr Br` by `opInfFeatureVec z u` evaluates
`quadReducedDrift Ar Hr Br z u`. -/
theorem opInfOperatorMatrix_mulVec_opInfFeatureVec {r m : Type*} [Fintype r] [Fintype m]
    (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) (z : r → ℝ) (u : m → ℝ) :
    opInfOperatorMatrix Ar Hr Br *ᵥ opInfFeatureVec z u = quadReducedDrift Ar Hr Br z u := by
  ext a; simp only [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Fintype.sum_prod_type,
    opInfOperatorMatrix_inl_inl, opInfOperatorMatrix_inl_inr, opInfOperatorMatrix_inr,
    opInfFeatureVec_inl_inl, opInfFeatureVec_inl_inr, opInfFeatureVec_inr,
    quadReducedDrift_apply, quadTensorContract_apply]
  have hq : ∑ b : r, ∑ c : r, Hr a b c * (z b * z c) = ∑ b : r, ∑ c : r, Hr a b c * z b * z c :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ (mul_assoc _ _ _).symm
  rw [hq]; ring

/-- Single-trajectory snapshot derivative target matrix $\dot{Z} \in \mathbb{R}^{r \times N}$. -/
def opInfTargetMatrix {r : Type*} {N : ℕ} (zDot : Fin N → r → ℝ) : Matrix r (Fin N) ℝ :=
  Matrix.of fun a i ↦ zDot i a

/-- Definitional expansion of `opInfTargetMatrix`. -/
theorem opInfTargetMatrix_def {r : Type*} {N : ℕ} (zDot : Fin N → r → ℝ) :
    opInfTargetMatrix zDot = Matrix.of fun a i ↦ zDot i a := by rfl

@[simp, grind =] theorem opInfTargetMatrix_apply {r : Type*} {N : ℕ} (zDot : Fin N → r → ℝ)
    (a : r) (i : Fin N) : opInfTargetMatrix zDot a i = zDot i a := by rfl

/-- Single-trajectory quadratic-linear Operator Inference feature snapshot matrix. -/
def opInfFeatureMatrix {r m : Type*} {N : ℕ} (zSnap : Fin N → r → ℝ) (uSnap : Fin N → m → ℝ) :
    Matrix ((r ⊕ (r × r)) ⊕ m) (Fin N) ℝ :=
  Matrix.of fun col i ↦ opInfFeatureVec (zSnap i) (uSnap i) col

/-- Definitional expansion of `opInfFeatureMatrix`. -/
theorem opInfFeatureMatrix_def {r m : Type*} {N : ℕ} (zSnap : Fin N → r → ℝ)
    (uSnap : Fin N → m → ℝ) : opInfFeatureMatrix zSnap uSnap =
      Matrix.of fun col i ↦ opInfFeatureVec (zSnap i) (uSnap i) col := by rfl

@[simp, grind =] theorem opInfFeatureMatrix_apply {r m : Type*} {N : ℕ} (zSnap : Fin N → r → ℝ)
    (uSnap : Fin N → m → ℝ) (col : (r ⊕ (r × r)) ⊕ m) (i : Fin N) :
    opInfFeatureMatrix zSnap uSnap col i = opInfFeatureVec (zSnap i) (uSnap i) col := by rfl

/-- Exact matrix-trace representation of unregularized `opInfCost`. -/
theorem opInfCost_eq_trace {r m : Type*} [Fintype r] [Fintype m] {N : ℕ}
    (zSnap zDot : Fin N → r → ℝ) (uSnap : Fin N → m → ℝ)
    (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) :
    opInfCost zSnap zDot uSnap Ar Hr Br =
      (((opInfTargetMatrix zDot - opInfOperatorMatrix Ar Hr Br * opInfFeatureMatrix zSnap uSnap)ᵀ *
        (opInfTargetMatrix zDot -
          opInfOperatorMatrix Ar Hr Br * opInfFeatureMatrix zSnap uSnap))).trace := by
  rw [opInfCost_def]; simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.sub_apply, opInfTargetMatrix_apply, dotProduct, Pi.sub_apply]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun a _ ↦ ?_
  have hcol : ∑ col, opInfOperatorMatrix Ar Hr Br a col * opInfFeatureMatrix zSnap uSnap col i =
      quadReducedDrift Ar Hr Br (zSnap i) (uSnap i) a := by
    simpa only [opInfFeatureMatrix_apply, Matrix.mulVec, dotProduct] using
      congr_fun (opInfOperatorMatrix_mulVec_opInfFeatureVec Ar Hr Br (zSnap i) (uSnap i)) a
  rw [hcol]

/-- Weighted multi-trajectory target matrix with column scaling $1 / \sqrt{\alpha_j}$. -/
noncomputable def opInfWeightedTargetMatrix {r : Type*} {M N : ℕ}
    (α : Fin M → ℝ) (zDot : Fin M → Fin N → r → ℝ) : Matrix r (Fin M × Fin N) ℝ :=
  Matrix.of fun a ji ↦ (1 / Real.sqrt (α ji.1)) * zDot ji.1 ji.2 a

/-- Definitional expansion of `opInfWeightedTargetMatrix`. -/
theorem opInfWeightedTargetMatrix_def {r : Type*} {M N : ℕ} (α : Fin M → ℝ)
    (zDot : Fin M → Fin N → r → ℝ) : opInfWeightedTargetMatrix α zDot =
      Matrix.of fun a ji ↦ (1 / Real.sqrt (α ji.1)) * zDot ji.1 ji.2 a := by rfl

@[simp, grind =] theorem opInfWeightedTargetMatrix_apply {r : Type*} {M N : ℕ}
    (α : Fin M → ℝ) (zDot : Fin M → Fin N → r → ℝ) (a : r) (ji : Fin M × Fin N) :
    opInfWeightedTargetMatrix α zDot a ji = (1 / Real.sqrt (α ji.1)) * zDot ji.1 ji.2 a := by rfl

/-- Weighted multi-trajectory quadratic-linear feature matrix with column scaling
$1 / \sqrt{\alpha_j}$. -/
noncomputable def opInfWeightedFeatureMatrix {r m : Type*} {M N : ℕ} (α : Fin M → ℝ)
    (zSnap : Fin M → Fin N → r → ℝ) (uSnap : Fin M → Fin N → m → ℝ) :
    Matrix ((r ⊕ (r × r)) ⊕ m) (Fin M × Fin N) ℝ :=
  Matrix.of fun col ji ↦
    (1 / Real.sqrt (α ji.1)) * opInfFeatureVec (zSnap ji.1 ji.2) (uSnap ji.1 ji.2) col

/-- Definitional expansion of `opInfWeightedFeatureMatrix`. -/
theorem opInfWeightedFeatureMatrix_def {r m : Type*} {M N : ℕ} (α : Fin M → ℝ)
    (zSnap : Fin M → Fin N → r → ℝ) (uSnap : Fin M → Fin N → m → ℝ) :
    opInfWeightedFeatureMatrix α zSnap uSnap = Matrix.of fun col ji ↦
      (1 / Real.sqrt (α ji.1)) * opInfFeatureVec (zSnap ji.1 ji.2) (uSnap ji.1 ji.2) col := by rfl

@[simp, grind =] theorem opInfWeightedFeatureMatrix_apply {r m : Type*} {M N : ℕ}
    (α : Fin M → ℝ) (zSnap : Fin M → Fin N → r → ℝ) (uSnap : Fin M → Fin N → m → ℝ)
    (col : (r ⊕ (r × r)) ⊕ m) (ji : Fin M × Fin N) :
    opInfWeightedFeatureMatrix α zSnap uSnap col ji =
      (1 / Real.sqrt (α ji.1)) * opInfFeatureVec (zSnap ji.1 ji.2) (uSnap ji.1 ji.2) col := by rfl

/-- Diagonal Tikhonov penalty vector assigning `(lamA, lamH, lamB)` across block columns. -/
def opInfPenaltyDiag {r m : Type*} (lamA lamH lamB : ℝ) : ((r ⊕ (r × r)) ⊕ m) → ℝ
  | Sum.inl (Sum.inl _) => lamA
  | Sum.inl (Sum.inr _) => lamH
  | Sum.inr _ => lamB

/-- Definitional expansion of `opInfPenaltyDiag`. -/
theorem opInfPenaltyDiag_def {r m : Type*} (lamA lamH lamB : ℝ) :
    opInfPenaltyDiag (r := r) (m := m) lamA lamH lamB = fun col ↦ match col with
      | Sum.inl (Sum.inl _) => lamA
      | Sum.inl (Sum.inr _) => lamH
      | Sum.inr _ => lamB := by rfl

@[simp, grind =] theorem opInfPenaltyDiag_inl_inl {r m : Type*} (lamA lamH lamB : ℝ) (b : r) :
    opInfPenaltyDiag (r := r) (m := m) lamA lamH lamB (Sum.inl (Sum.inl b)) = lamA := by rfl

@[simp, grind =] theorem opInfPenaltyDiag_inl_inr {r m : Type*} (lamA lamH lamB : ℝ) (bc : r × r) :
    opInfPenaltyDiag (r := r) (m := m) lamA lamH lamB (Sum.inl (Sum.inr bc)) = lamH := by rfl

@[simp, grind =] theorem opInfPenaltyDiag_inr {r m : Type*} (lamA lamH lamB : ℝ) (c : m) :
    opInfPenaltyDiag (r := r) (m := m) lamA lamH lamB (Sum.inr c) = lamB := by rfl

/-- Diagonal Tikhonov regularization matrix
$\Gamma = \mathrm{diag}(\lambda_A I_r, \lambda_H I_{r^2}, \lambda_B I_m)$. -/
def opInfPenaltyMatrix {r m : Type*} [DecidableEq r] [DecidableEq m] (lamA lamH lamB : ℝ) :
    Matrix ((r ⊕ (r × r)) ⊕ m) ((r ⊕ (r × r)) ⊕ m) ℝ :=
  Matrix.diagonal (opInfPenaltyDiag lamA lamH lamB)

/-- Definitional expansion of `opInfPenaltyMatrix`. -/
theorem opInfPenaltyMatrix_def {r m : Type*} [DecidableEq r] [DecidableEq m] (lamA lamH lamB : ℝ) :
    opInfPenaltyMatrix (r := r) (m := m) lamA lamH lamB =
      Matrix.diagonal (opInfPenaltyDiag lamA lamH lamB) := by rfl

/-- When `0 ≤ lamA`, `0 ≤ lamH`, and `0 ≤ lamB`, `opInfPenaltyMatrix` is positive semidefinite. -/
theorem posSemidef_opInfPenaltyMatrix {r m : Type*} [DecidableEq r] [DecidableEq m]
    {lamA lamH lamB : ℝ} (hA : 0 ≤ lamA) (hH : 0 ≤ lamH) (hB : 0 ≤ lamB) :
    (opInfPenaltyMatrix (r := r) (m := m) lamA lamH lamB).PosSemidef := by
  rw [opInfPenaltyMatrix_def, Matrix.posSemidef_diagonal_iff]; rintro ((_ | _) | _) <;> assumption

/-- When `0 < lamA`, `0 < lamH`, and `0 < lamB`, `opInfPenaltyMatrix` is positive definite. -/
theorem posDef_opInfPenaltyMatrix {r m : Type*} [DecidableEq r] [DecidableEq m]
    {lamA lamH lamB : ℝ} (hA : 0 < lamA) (hH : 0 < lamH) (hB : 0 < lamB) :
    (opInfPenaltyMatrix (r := r) (m := m) lamA lamH lamB).PosDef := by
  rw [opInfPenaltyMatrix_def, Matrix.posDef_diagonal_iff]; rintro ((_ | _) | _) <;> assumption

/-- Exact matrix-trace representation of weighted Tikhonov-regularized multi-trajectory
`opInfRegCost` for positive trajectory weights `α j > 0`. -/
theorem opInfRegCost_eq_trace_add_penalty {r m : Type*} [Fintype r] [Fintype m]
    [DecidableEq r] [DecidableEq m] {M N : ℕ} {α : Fin M → ℝ} (hα : ∀ j, 0 < α j)
    (zSnap zDot : Fin M → Fin N → r → ℝ) (uSnap : Fin M → Fin N → m → ℝ) (lamA lamH lamB : ℝ)
    (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) :
    opInfRegCost α zSnap zDot uSnap lamA lamH lamB Ar Hr Br =
      (((opInfWeightedTargetMatrix α zDot -
          opInfOperatorMatrix Ar Hr Br * opInfWeightedFeatureMatrix α zSnap uSnap)ᵀ *
        (opInfWeightedTargetMatrix α zDot -
          opInfOperatorMatrix Ar Hr Br * opInfWeightedFeatureMatrix α zSnap uSnap))).trace +
      (opInfOperatorMatrix Ar Hr Br * opInfPenaltyMatrix (r := r) (m := m) lamA lamH lamB *
        (opInfOperatorMatrix Ar Hr Br)ᵀ).trace := by
  let O := opInfOperatorMatrix Ar Hr Br
  let Zdot := opInfWeightedTargetMatrix α zDot
  let D := opInfWeightedFeatureMatrix α zSnap uSnap
  let Γ := opInfPenaltyMatrix (r := r) (m := m) lamA lamH lamB
  have hdata : (∑ j : Fin M, (1 / α j) * opInfCost (zSnap j) (zDot j) (uSnap j) Ar Hr Br) =
      ((Zdot - O * D)ᵀ * (Zdot - O * D)).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.sub_apply]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [opInfCost_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hOD : ∀ a : r, ∑ col, O a col * D col (j, i) =
        (1 / Real.sqrt (α j)) * quadReducedDrift Ar Hr Br (zSnap j i) (uSnap j i) a := fun a ↦ by
      have h1 := congr_fun (opInfOperatorMatrix_mulVec_opInfFeatureVec
        Ar Hr Br (zSnap j i) (uSnap j i)) a
      simp only [Matrix.mulVec, dotProduct] at h1
      let w := 1 / Real.sqrt (α j)
      calc ∑ col, O a col * (w * opInfFeatureVec (zSnap j i) (uSnap j i) col)
          = w * ∑ col, O a col * opInfFeatureVec (zSnap j i) (uSnap j i) col := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
        _ = w * quadReducedDrift Ar Hr Br (zSnap j i) (uSnap j i) a := by rw [h1]
    have hsq : (1 / Real.sqrt (α j)) ^ 2 = 1 / α j := by
      rw [div_pow, one_pow, Real.sq_sqrt (hα j).le]
    simp only [dotProduct, Pi.sub_apply, Zdot, opInfWeightedTargetMatrix_apply, hOD,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    calc (1 / α j) * ((zDot j i a - quadReducedDrift Ar Hr Br (zSnap j i) (uSnap j i) a) *
          (zDot j i a - quadReducedDrift Ar Hr Br (zSnap j i) (uSnap j i) a))
        = (1 / Real.sqrt (α j)) ^ 2 *
            (zDot j i a - quadReducedDrift Ar Hr Br (zSnap j i) (uSnap j i) a) ^ 2 := by
            rw [hsq]; ring
      _ = ((1 / Real.sqrt (α j)) * zDot j i a -
            (1 / Real.sqrt (α j)) * quadReducedDrift Ar Hr Br (zSnap j i) (uSnap j i) a) *
          ((1 / Real.sqrt (α j)) * zDot j i a -
            (1 / Real.sqrt (α j)) * quadReducedDrift Ar Hr Br (zSnap j i) (uSnap j i) a) := by
            ring
  have hpen : lamA * (Arᵀ * Ar).trace +
      lamH * ((tensor3Matricize Hr)ᵀ * tensor3Matricize Hr).trace +
      lamB * (Brᵀ * Br).trace = (O * Γ * Oᵀ).trace := by
    have hdiag : (O * Γ * Oᵀ).trace =
        ∑ a : r, ∑ col : (r ⊕ (r × r)) ⊕ m,
          opInfPenaltyDiag lamA lamH lamB col * (O a col) ^ 2 := by
      simp only [Γ, opInfPenaltyMatrix_def, Matrix.trace, Matrix.diag_apply]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.transpose_apply]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hdiag, trace_transpose_mul_self_eq_sum_sq Ar,
      trace_transpose_mul_self_eq_sum_sq (tensor3Matricize Hr),
      trace_transpose_mul_self_eq_sum_sq Br]
    simp only [Fintype.sum_sum_type, O, opInfOperatorMatrix_inl_inl,
      opInfOperatorMatrix_inl_inr, opInfOperatorMatrix_inr,
      opInfPenaltyDiag_inl_inl, opInfPenaltyDiag_inl_inr, opInfPenaltyDiag_inr,
      tensor3Matricize_apply, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [opInfRegCost_def, hdata, add_assoc, add_assoc, ← add_assoc (lamA * _), hpen]

/-- Global optimality characterization for unregularized `opInfCost` via normal equations. -/
theorem forall_le_opInfCost_iff {r m : Type*} [Fintype r] [Fintype m]
    {N : ℕ} (zSnap zDot : Fin N → r → ℝ) (uSnap : Fin N → m → ℝ)
    (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) :
    (∀ (Ar' : Matrix r r ℝ) (Hr' : r → r → r → ℝ) (Br' : Matrix r m ℝ),
      opInfCost zSnap zDot uSnap Ar Hr Br ≤ opInfCost zSnap zDot uSnap Ar' Hr' Br') ↔
      opInfOperatorMatrix Ar Hr Br *
        (opInfFeatureMatrix zSnap uSnap * (opInfFeatureMatrix zSnap uSnap)ᵀ) =
        opInfTargetMatrix zDot * (opInfFeatureMatrix zSnap uSnap)ᵀ := by
  have h0 := forall_le_trace_sub_mul_add_penalty_iff (opInfTargetMatrix zDot)
    (opInfFeatureMatrix zSnap uSnap)
    (Matrix.PosSemidef.zero (n := (r ⊕ (r × r)) ⊕ m) (R := ℝ))
    (opInfOperatorMatrix Ar Hr Br)
  simp only [Matrix.mul_zero, Matrix.zero_mul, Matrix.trace_zero, add_zero] at h0
  rw [← h0]
  refine ⟨fun h O' ↦ ?_, fun h Ar' Hr' Br' ↦ ?_⟩
  · obtain ⟨⟨Ar', Hr', Br'⟩, rfl⟩ := (opInfOperatorEquiv r m).surjective O'
    simpa only [opInfOperatorEquiv_apply, opInfCost_eq_trace] using h Ar' Hr' Br'
  · simpa only [opInfCost_eq_trace] using h (opInfOperatorMatrix Ar' Hr' Br')

/-- Global optimality characterization for weighted Tikhonov-regularized multi-trajectory
`opInfRegCost`. -/
theorem forall_le_opInfRegCost_iff {r m : Type*} [Fintype r] [Fintype m]
    [DecidableEq r] [DecidableEq m] {M N : ℕ} {α : Fin M → ℝ} (hα : ∀ j, 0 < α j)
    (zSnap zDot : Fin M → Fin N → r → ℝ) (uSnap : Fin M → Fin N → m → ℝ)
    {lamA lamH lamB : ℝ} (hA : 0 ≤ lamA) (hH : 0 ≤ lamH) (hB : 0 ≤ lamB)
    (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) :
    (∀ (Ar' : Matrix r r ℝ) (Hr' : r → r → r → ℝ) (Br' : Matrix r m ℝ),
      opInfRegCost α zSnap zDot uSnap lamA lamH lamB Ar Hr Br ≤
        opInfRegCost α zSnap zDot uSnap lamA lamH lamB Ar' Hr' Br') ↔
      opInfOperatorMatrix Ar Hr Br *
        (opInfWeightedFeatureMatrix α zSnap uSnap *
          (opInfWeightedFeatureMatrix α zSnap uSnap)ᵀ +
          opInfPenaltyMatrix (r := r) (m := m) lamA lamH lamB) =
        opInfWeightedTargetMatrix α zDot *
          (opInfWeightedFeatureMatrix α zSnap uSnap)ᵀ := by
  have hΓ := posSemidef_opInfPenaltyMatrix (r := r) (m := m) hA hH hB
  rw [← forall_le_trace_sub_mul_add_penalty_iff (opInfWeightedTargetMatrix α zDot)
    (opInfWeightedFeatureMatrix α zSnap uSnap) hΓ (opInfOperatorMatrix Ar Hr Br)]
  refine ⟨fun h O' ↦ ?_, fun h Ar' Hr' Br' ↦ ?_⟩
  · obtain ⟨⟨Ar', Hr', Br'⟩, rfl⟩ := (opInfOperatorEquiv r m).surjective O'
    simpa only [opInfOperatorEquiv_apply, opInfRegCost_eq_trace_add_penalty hα] using
      h Ar' Hr' Br'
  · simpa only [opInfRegCost_eq_trace_add_penalty hα] using h (opInfOperatorMatrix Ar' Hr' Br')

/-- Unique closed-form global minimizer of `opInfRegCost` when `D * Dᵀ + Γ` is invertible. -/
theorem forall_le_opInfRegCost_iff_eq_inv {r m : Type*} [Fintype r] [Fintype m]
    [DecidableEq r] [DecidableEq m] {M N : ℕ} {α : Fin M → ℝ} (hα : ∀ j, 0 < α j)
    (zSnap zDot : Fin M → Fin N → r → ℝ) (uSnap : Fin M → Fin N → m → ℝ)
    {lamA lamH lamB : ℝ} (hA : 0 ≤ lamA) (hH : 0 ≤ lamH) (hB : 0 ≤ lamB)
    (hUnit : IsUnit (opInfWeightedFeatureMatrix α zSnap uSnap *
      (opInfWeightedFeatureMatrix α zSnap uSnap)ᵀ +
      opInfPenaltyMatrix (r := r) (m := m) lamA lamH lamB))
    (Ar : Matrix r r ℝ) (Hr : r → r → r → ℝ) (Br : Matrix r m ℝ) :
    (∀ (Ar' : Matrix r r ℝ) (Hr' : r → r → r → ℝ) (Br' : Matrix r m ℝ),
      opInfRegCost α zSnap zDot uSnap lamA lamH lamB Ar Hr Br ≤
        opInfRegCost α zSnap zDot uSnap lamA lamH lamB Ar' Hr' Br') ↔
      opInfOperatorMatrix Ar Hr Br =
        opInfWeightedTargetMatrix α zDot * (opInfWeightedFeatureMatrix α zSnap uSnap)ᵀ *
          (opInfWeightedFeatureMatrix α zSnap uSnap *
            (opInfWeightedFeatureMatrix α zSnap uSnap)ᵀ +
            opInfPenaltyMatrix (r := r) (m := m) lamA lamH lamB)⁻¹ := by
  have hΓ := posSemidef_opInfPenaltyMatrix (r := r) (m := m) hA hH hB
  rw [forall_le_opInfRegCost_iff hα zSnap zDot uSnap hA hH hB Ar Hr Br,
    ← forall_le_trace_sub_mul_add_penalty_iff (opInfWeightedTargetMatrix α zDot)
      (opInfWeightedFeatureMatrix α zSnap uSnap) hΓ (opInfOperatorMatrix Ar Hr Br),
    forall_le_trace_sub_mul_add_penalty_iff_eq_inv (opInfWeightedTargetMatrix α zDot)
      (opInfWeightedFeatureMatrix α zSnap uSnap) hΓ hUnit (opInfOperatorMatrix Ar Hr Br)]

/-- Closed-form Moore–Penrose Operator Inference matrix $\hat{O} = \dot{Z} D^+$ solving the
unregularized Operator Inference least-squares problem without rank assumptions. -/
noncomputable def opInfPinvOperatorMatrix {r m : Type*} [Fintype r] [Fintype m] {N : ℕ}
    (zSnap zDot : Fin N → r → ℝ) (uSnap : Fin N → m → ℝ) :
    Matrix r ((r ⊕ (r × r)) ⊕ m) ℝ :=
  opInfTargetMatrix zDot * (opInfFeatureMatrix zSnap uSnap).pinv

/-- Definitional expansion of `opInfPinvOperatorMatrix`. -/
theorem opInfPinvOperatorMatrix_def {r m : Type*} [Fintype r] [Fintype m] {N : ℕ}
    (zSnap zDot : Fin N → r → ℝ) (uSnap : Fin N → m → ℝ) :
    opInfPinvOperatorMatrix zSnap zDot uSnap =
      opInfTargetMatrix zDot * (opInfFeatureMatrix zSnap uSnap).pinv := by rfl

@[simp, grind =] theorem opInfPinvOperatorMatrix_zero_target {r m : Type*} [Fintype r] [Fintype m]
    {N : ℕ} (zSnap : Fin N → r → ℝ) (uSnap : Fin N → m → ℝ) :
    opInfPinvOperatorMatrix zSnap (0 : Fin N → r → ℝ) uSnap = 0 := by
  have h0 : opInfTargetMatrix (0 : Fin N → r → ℝ) = 0 := by ext a i; simp
  rw [opInfPinvOperatorMatrix_def, h0, Matrix.zero_mul]

/-- Closed-form Moore–Penrose Operator Inference parameter tuple
$(\hat{A}_r, \hat{H}_r, \hat{B}_r)$ extracted via `(opInfOperatorEquiv r m).symm`. -/
noncomputable def opInfPinvParams {r m : Type*} [Fintype r] [Fintype m] {N : ℕ}
    (zSnap zDot : Fin N → r → ℝ) (uSnap : Fin N → m → ℝ) :
    Matrix r r ℝ × (r → r → r → ℝ) × Matrix r m ℝ :=
  (opInfOperatorEquiv r m).symm (opInfPinvOperatorMatrix zSnap zDot uSnap)

/-- Definitional expansion of `opInfPinvParams`. -/
theorem opInfPinvParams_def {r m : Type*} [Fintype r] [Fintype m] {N : ℕ}
    (zSnap zDot : Fin N → r → ℝ) (uSnap : Fin N → m → ℝ) :
    opInfPinvParams zSnap zDot uSnap =
      (opInfOperatorEquiv r m).symm (opInfPinvOperatorMatrix zSnap zDot uSnap) := by rfl

@[simp, grind =] theorem opInfOperatorEquiv_opInfPinvParams {r m : Type*} [Fintype r] [Fintype m]
    {N : ℕ} (zSnap zDot : Fin N → r → ℝ) (uSnap : Fin N → m → ℝ) :
    opInfOperatorEquiv r m (opInfPinvParams zSnap zDot uSnap) =
      opInfPinvOperatorMatrix zSnap zDot uSnap :=
  (opInfOperatorEquiv r m).apply_symm_apply _

/-- Reassembling the components of `opInfPinvParams` via `opInfOperatorMatrix` recovers
`opInfPinvOperatorMatrix`. -/
theorem opInfOperatorMatrix_opInfPinvParams {r m : Type*} [Fintype r] [Fintype m] {N : ℕ}
    (zSnap zDot : Fin N → r → ℝ) (uSnap : Fin N → m → ℝ) :
    opInfOperatorMatrix (opInfPinvParams zSnap zDot uSnap).1
        (opInfPinvParams zSnap zDot uSnap).2.1
        (opInfPinvParams zSnap zDot uSnap).2.2 =
      opInfPinvOperatorMatrix zSnap zDot uSnap :=
  (opInfOperatorEquiv r m).apply_symm_apply _

@[simp, grind =] theorem opInfPinvParams_zero_target {r m : Type*} [Fintype r] [Fintype m] {N : ℕ}
    (zSnap : Fin N → r → ℝ) (uSnap : Fin N → m → ℝ) :
    opInfPinvParams zSnap (0 : Fin N → r → ℝ) uSnap = 0 := by
  rw [opInfPinvParams_def, opInfPinvOperatorMatrix_zero_target, map_zero]

/-- Unconditional global optimality of the Moore–Penrose Operator Inference estimator
`opInfPinvParams zSnap zDot uSnap` for all snapshot datasets `(zSnap, zDot, uSnap)` without any
rank or invertibility assumptions. -/
theorem opInfCost_opInfPinvParams_le {r m : Type*} [Fintype r] [Fintype m] {N : ℕ}
    (zSnap zDot : Fin N → r → ℝ) (uSnap : Fin N → m → ℝ) :
    let p := opInfPinvParams zSnap zDot uSnap
    ∀ (Ar' : Matrix r r ℝ) (Hr' : r → r → r → ℝ) (Br' : Matrix r m ℝ),
      opInfCost zSnap zDot uSnap p.1 p.2.1 p.2.2 ≤
        opInfCost zSnap zDot uSnap Ar' Hr' Br' := by
  intro p Ar' Hr' Br'
  rw [opInfCost_eq_trace, opInfCost_eq_trace,
    show opInfOperatorMatrix p.1 p.2.1 p.2.2 =
      opInfTargetMatrix zDot * (opInfFeatureMatrix zSnap uSnap).pinv from
      opInfOperatorMatrix_opInfPinvParams zSnap zDot uSnap]
  exact trace_sub_mul_pinv_le (opInfTargetMatrix zDot)
    (opInfFeatureMatrix zSnap uSnap) (opInfOperatorMatrix Ar' Hr' Br')

end QuadraticOperatorInference

end Papers.arxiv_2401_01290
