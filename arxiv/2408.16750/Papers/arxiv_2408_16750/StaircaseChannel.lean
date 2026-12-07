module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alessandro Foligno, Bruno Bertini,
   "Entanglement of Disjoint Intervals in Dual-Unitary Circuits: Exact Results",
   arXiv:2408.16750 (v3), https://arxiv.org/abs/2408.16750, DOI:
   https://doi.org/10.22331/q-2025-03-26-1678. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.QuantumChannel.UnitalEntropy
public import Papers.arxiv_2408_16750.ChargedSectorProjection
public import Papers.arxiv_2408_16750.Defs
public import Papers.arxiv_2408_16750.GenericSpectrum
public import Papers.arxiv_2408_16750.LightconeReduction
import TauCeti.Analysis.Matrix.L2OpNorm

/-!
# Staircase Transfer Channels, Bipartite Norm Bounds, and Dephased Bell-Pair Entropy

This module connects the folded spatial transfer matrices `leftTransferMatrix` and
`rightTransferMatrix` to their explicit Stinespring staircase quantum channels, establishes
bipartite superoperator operator-norm perturbation bounds in folded space, and derives the exact
von Neumann entropy of dephased Bell-pair charge states from Appendix B (Eqs. (44)–(48)) of
`arXiv:2408.16750v3` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2408_16750.foldedToOp`, `Papers.arxiv_2408_16750.staircaseGate`,
  `Papers.arxiv_2408_16750.leftStaircaseUnitary`,
  `Papers.arxiv_2408_16750.leftTransferChannel`,
  `Papers.arxiv_2408_16750.rightTransferChannel`: inverse operator vectorization and Stinespring
  staircase realizations of the left and right spatial transfer channels.
* `Papers.arxiv_2408_16750.piBlockDephase`,
  `Papers.arxiv_2408_16750.piBlockDephase_leftTransferChannel`,
  `Papers.arxiv_2408_16750.piBlockDephase_rightTransferChannel`: tensor-power soliton charge
  block dephasing and its invariance under charged dual-unitary transfer channels.
* `Papers.arxiv_2408_16750.bipartiteMap`,
  `Papers.arxiv_2408_16750.norm_bipartiteMap_sub_le`,
  `Papers.arxiv_2408_16750.bipartiteMap_bulletProj_left`: bipartite folded superoperators,
  operator-norm perturbation bounds on density matrices, and maximally mixed projection reduction.
* `Papers.arxiv_2408_16750.bellChargeJointProb`,
  `Papers.arxiv_2408_16750.bellChargeMutualInfo`,
  `Papers.arxiv_2408_16750.dephasedPairState`,
  `Papers.arxiv_2408_16750.vonNeumannEntropy_dephasedPairState`,
  `Papers.arxiv_2408_16750.vonNeumannEntropy_dephasedTarget`: Bell-pair charge probabilities,
  mutual information, and exact von Neumann entropy of dephased Bell-pair product targets.

## Source correspondence

* Staircase transfer channels and bipartite contraction bounds:
  `\label{sec:entanglementchaotic}`, `\label{eq:T0final}`.
* Dephased Bell-pair charge states and target entropy: Appendix B,
  Eqs. (44)–(48) of `arXiv:2408.16750v3`.
-/

public section

namespace Papers.arxiv_2408_16750

open scoped ComplexOrder Kronecker Matrix Matrix.Norms.L2Operator

/-! ### 1. Operator Vectorization, Norms, and Staircase Transfer Channels -/

/-- Inverse of `opToFolded`: reconstructs a `z`-qudit matrix from a folded-space vector. -/
def foldedToOp {d z : ℕ} (v : (Fin z → FoldedSite d) → ℂ) :
    Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ :=
  Matrix.of fun σ τ ↦ v (fun a ↦ (σ a, τ a))
theorem foldedToOp_def {d z : ℕ} (v : (Fin z → FoldedSite d) → ℂ) :
    foldedToOp v = Matrix.of fun σ τ ↦ v (fun a ↦ (σ a, τ a)) := by rfl
@[simp] theorem foldedToOp_apply {d z : ℕ} (v : (Fin z → FoldedSite d) → ℂ)
    (σ τ : Fin z → Fin d) : foldedToOp v σ τ = v (fun a ↦ (σ a, τ a)) := by rfl
@[simp] theorem foldedToOp_opToFolded {d z : ℕ}
    (A : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) : foldedToOp (opToFolded A) = A := by
  ext σ τ; simp [opToFolded_apply]
@[simp] theorem opToFolded_foldedToOp {d z : ℕ} (v : (Fin z → FoldedSite d) → ℂ) :
    opToFolded (foldedToOp v) = v := by ext σ; simp [opToFolded_apply]
@[simp] theorem opToFolded_zero (d z : ℕ) :
    opToFolded (0 : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) = 0 := by
  ext σ; simp [opToFolded_apply]
@[simp] theorem opToFolded_add {d z : ℕ} (A B : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    opToFolded (A + B) = opToFolded A + opToFolded B := by ext σ; simp [opToFolded_apply]
@[simp] theorem opToFolded_sub {d z : ℕ} (A B : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    opToFolded (A - B) = opToFolded A - opToFolded B := by ext σ; simp [opToFolded_apply]
@[simp] theorem opToFolded_smul {d z : ℕ} (c : ℂ)
    (A : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    opToFolded (c • A) = c • opToFolded A := by ext σ; simp [opToFolded_apply]
@[simp] theorem foldedToOp_zero (d z : ℕ) :
    foldedToOp (0 : (Fin z → FoldedSite d) → ℂ) = 0 := by ext σ τ; rfl
@[simp] theorem foldedToOp_add {d z : ℕ} (u v : (Fin z → FoldedSite d) → ℂ) :
    foldedToOp (u + v) = foldedToOp u + foldedToOp v := by ext σ τ; rfl
@[simp] theorem foldedToOp_sub {d z : ℕ} (u v : (Fin z → FoldedSite d) → ℂ) :
    foldedToOp (u - v) = foldedToOp u - foldedToOp v := by ext σ τ; rfl
@[simp] theorem foldedToOp_smul {d z : ℕ} (c : ℂ) (v : (Fin z → FoldedSite d) → ℂ) :
    foldedToOp (c • v) = c • foldedToOp v := by ext σ τ; rfl

private lemma ofReal_inv_nat_mul_nat {d : ℕ} (hd : 1 ≤ d) :
    RCLike.ofReal (K := ℂ) (d : ℝ)⁻¹ * (d : ℂ) = 1 := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp [inv_mul_cancel₀ hd0]

private lemma norm_toLp_sq_eq_sum {ι : Type*} [Fintype ι] (v : ι → ℂ) :
    ‖WithLp.toLp 2 v‖ ^ 2 = ∑ i : ι, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]

private lemma re_trace_conjTranspose_mul_self {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    RCLike.re (Aᴴ * A).trace = ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rw [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow, RCLike.re_to_complex,
    Complex.ofReal_re]

private lemma l2OpNorm_le_sqrt_sum_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    ‖A‖ ≤ Real.sqrt (∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2) := by
  rw [Matrix.cstar_norm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x ↦ ?_
  have hsq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A x‖ ^ 2 ≤
      (∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2) * ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
      Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ ↦ le_trans (pow_le_pow_left₀ (norm_nonneg _)
      (le_trans (norm_sum_le _ _) (by simp_rw [norm_mul]; exact le_rfl)) 2)
      (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖A i j‖) (fun j ↦ ‖x.ofLp j‖))
  rw [← Real.sqrt_sq (norm_nonneg (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A x)),
    ← Real.sqrt_sq (norm_nonneg x),
    ← Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact Real.sqrt_le_sqrt hsq

private lemma sum_sq_norm_le_one_of_isDensityMatrix {ι : Type*} [Fintype ι]
    {σ : Matrix ι ι ℂ} (hσ : σ.IsDensityMatrix) :
    ∑ i : ι, ∑ j : ι, ‖σ i j‖ ^ 2 ≤ 1 := by
  classical
  rw [← re_trace_conjTranspose_mul_self, hσ.isHermitian.eq]
  let U := hσ.isHermitian.eigenvectorUnitary
  have hU1 : (U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ = 1 := Unitary.coe_mul_star_self U
  have hD : (U : Matrix ι ι ℂ)ᴴ * σ * (U : Matrix ι ι ℂ) =
      Matrix.diagonal (RCLike.ofReal ∘ hσ.isHermitian.eigenvalues) := by
    have h := hσ.isHermitian.conjStarAlgAut_star_eigenvectorUnitary
    rwa [Unitary.conjStarAlgAut_star_apply, ← Unitary.coe_star] at h
  have htr : (σ * σ).trace = Matrix.trace (Matrix.diagonal (RCLike.ofReal ∘
      hσ.isHermitian.eigenvalues) *
      Matrix.diagonal (RCLike.ofReal ∘ hσ.isHermitian.eigenvalues)) := by
    rw [← hD, show ((U : Matrix ι ι ℂ)ᴴ * σ * (U : Matrix ι ι ℂ)) *
        ((U : Matrix ι ι ℂ)ᴴ * σ * (U : Matrix ι ι ℂ)) = (U : Matrix ι ι ℂ)ᴴ *
        (σ * ((U : Matrix ι ι ℂ) * (U : Matrix ι ι ℂ)ᴴ) * σ) * (U : Matrix ι ι ℂ) by
          simp only [Matrix.mul_assoc],
      hU1, Matrix.mul_one, Matrix.trace_mul_cycle, hU1, Matrix.one_mul]
  rw [htr, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, map_sum]
  have hsum : ∑ i : ι, hσ.isHermitian.eigenvalues i = 1 := by
    simpa [hσ.isHermitian.trace_eq_sum_eigenvalues] using hσ.re_trace
  have hnn := hσ.posSemidef.eigenvalues_nonneg
  calc ∑ i : ι, RCLike.re (((hσ.isHermitian.eigenvalues i : ℝ) : ℂ) *
        ((hσ.isHermitian.eigenvalues i : ℝ) : ℂ))
      = ∑ i : ι, hσ.isHermitian.eigenvalues i * hσ.isHermitian.eigenvalues i :=
        Finset.sum_congr rfl fun i _ ↦ by
          rw [← Complex.ofReal_mul, RCLike.re_to_complex, Complex.ofReal_re]
    _ ≤ ∑ i : ι, hσ.isHermitian.eigenvalues i := Finset.sum_le_sum fun i _ ↦
        mul_le_of_le_one_right (hnn i) (hsum ▸ Finset.single_le_sum (fun j _ ↦ hnn j)
          (Finset.mem_univ i))
    _ = 1 := hsum

/-- The squared Euclidean norm of `opToFolded A` equals the squared Frobenius norm
$\mathrm{Re}\,\mathrm{tr}(A^\dagger A)$. -/
theorem norm_toLp_opToFolded_sq {d z : ℕ} (A : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    ‖WithLp.toLp 2 (opToFolded A)‖ ^ 2 = RCLike.re (Aᴴ * A).trace := by
  let e := Equiv.arrowProdEquivProdArrow (Fin z) (fun _ ↦ Fin d) (fun _ ↦ Fin d)
  rw [norm_toLp_sq_eq_sum, re_trace_conjTranspose_mul_self, ← e.symm.sum_comp,
    Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by simp [opToFolded_apply, e]

/-- The `L²` operator norm of `A` is bounded by the Euclidean norm of `opToFolded A`. -/
theorem norm_le_norm_toLp_opToFolded {d z : ℕ} (A : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    ‖A‖ ≤ ‖WithLp.toLp 2 (opToFolded A)‖ := by
  calc ‖A‖ ≤ Real.sqrt (∑ i, ∑ j, ‖A i j‖ ^ 2) := l2OpNorm_le_sqrt_sum_sq A
    _ = Real.sqrt (‖WithLp.toLp 2 (opToFolded A)‖ ^ 2) := by
        rw [norm_toLp_opToFolded_sq, re_trace_conjTranspose_mul_self]
    _ = ‖WithLp.toLp 2 (opToFolded A)‖ := Real.sqrt_sq (norm_nonneg _)

/-- Single staircase gate applying `U` to `(qudit a, ancilla)` with output legs
`(outL = qudit a, outR = ancilla)` and input legs `(inL = ancilla, inR = qudit a)`. -/
noncomputable def staircaseGate {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (z : ℕ) (a : Fin z) :
    Matrix ((Fin z → Fin d) × Fin d) ((Fin z → Fin d) × Fin d) ℂ :=
  Matrix.of fun p q ↦
    if ∀ b : Fin z, b ≠ a → p.1 b = q.1 b then U (p.1 a, p.2) (q.2, q.1 a) else 0
theorem staircaseGate_def {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (z : ℕ)
    (a : Fin z) : staircaseGate U z a = Matrix.of fun p q ↦
      if ∀ b : Fin z, b ≠ a → p.1 b = q.1 b then U (p.1 a, p.2) (q.2, q.1 a) else 0 := by rfl
@[simp] theorem staircaseGate_apply {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (z : ℕ) (a : Fin z) (p q : (Fin z → Fin d) × Fin d) : staircaseGate U z a p q =
      if ∀ b : Fin z, b ≠ a → p.1 b = q.1 b then U (p.1 a, p.2) (q.2, q.1 a) else 0 := by rfl

private def staircaseOutEquiv (d z : ℕ) (a : Fin z) :
    ((Fin z → Fin d) × Fin d) ≃ (({b : Fin z // b ≠ a} → Fin d) × (Fin d × Fin d)) where
  toFun p := (fun b ↦ p.1 b.1, (p.1 a, p.2))
  invFun r := (fun b ↦ if h : b = a then r.2.1 else r.1 ⟨b, h⟩, r.2.2)
  left_inv p := Prod.ext (funext fun b ↦ by by_cases h : b = a <;> simp [h]) rfl
  right_inv r := Prod.ext (funext fun b ↦ by simp [b.2]) (Prod.ext (by simp) rfl)

private def staircaseInEquiv (d z : ℕ) (a : Fin z) :
    ((Fin z → Fin d) × Fin d) ≃ (({b : Fin z // b ≠ a} → Fin d) × (Fin d × Fin d)) where
  toFun q := (fun b ↦ q.1 b.1, (q.2, q.1 a))
  invFun r := (fun b ↦ if h : b = a then r.2.2 else r.1 ⟨b, h⟩, r.2.1)
  left_inv q := Prod.ext (funext fun b ↦ by by_cases h : b = a <;> simp [h]) rfl
  right_inv r := Prod.ext (funext fun b ↦ by simp [b.2]) (Prod.ext rfl (by simp))

/-- Each local staircase gate is unitary when the two-qudit gate `U` is unitary. -/
theorem staircaseGate_mem_unitaryGroup {d : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (z : ℕ) (a : Fin z) :
    staircaseGate U z a ∈ Matrix.unitaryGroup ((Fin z → Fin d) × Fin d) ℂ := by
  have hsub : staircaseGate U z a =
      ((1 : Matrix ({b : Fin z // b ≠ a} → Fin d) _ ℂ) ⊗ₖ U).submatrix
        (staircaseOutEquiv d z a) (staircaseInEquiv d z a) := by
    ext p q
    simp only [staircaseGate_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply, staircaseOutEquiv, staircaseInEquiv, Equiv.coe_fn_mk]
    have hiff : (fun b : {b : Fin z // b ≠ a} ↦ p.1 b.1) = (fun b ↦ q.1 b.1) ↔
        ∀ b : Fin z, b ≠ a → p.1 b = q.1 b :=
      ⟨fun h b hb ↦ congr_fun h ⟨b, hb⟩, fun h ↦ funext fun b ↦ h b.1 b.2⟩
    by_cases h : ∀ b : Fin z, b ≠ a → p.1 b = q.1 b <;> simp [h, show _ ↔ _ from hiff]
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, hsub]
  have hUU : U * Uᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp hU
  have hconj : (((1 : Matrix ({b : Fin z // b ≠ a} → Fin d) _ ℂ) ⊗ₖ U).submatrix
      (staircaseOutEquiv d z a) (staircaseInEquiv d z a))ᴴ =
      ((1 : Matrix ({b : Fin z // b ≠ a} → Fin d) _ ℂ) ⊗ₖ Uᴴ).submatrix
        (staircaseInEquiv d z a) (staircaseOutEquiv d z a) := by
    ext p q
    simp only [Matrix.conjTranspose_apply, Matrix.submatrix_apply, Matrix.kroneckerMap_apply,
      Matrix.one_apply]
    by_cases h : (staircaseInEquiv d z a p).1 = (staircaseOutEquiv d z a q).1 <;>
      simp [h, eq_comm]
  rw [hconj, Matrix.submatrix_mul_equiv, ← Matrix.mul_kronecker_mul, Matrix.one_mul, hUU,
    Matrix.one_kronecker_one]
  ext p q; simp [Matrix.one_apply]

/-- Full left staircase unitary on `(Fin z → Fin d) × Fin d`, applying `staircaseGate U z` from
site `z - 1` down to `0` (`0` leftmost / applied last). -/
noncomputable def leftStaircaseUnitary {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (z : ℕ) : Matrix ((Fin z → Fin d) × Fin d) ((Fin z → Fin d) × Fin d) ℂ :=
  ((List.finRange z).map (staircaseGate U z)).prod
theorem leftStaircaseUnitary_def {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (z : ℕ) :
    leftStaircaseUnitary U z = ((List.finRange z).map (staircaseGate U z)).prod := by rfl

/-- The left staircase operator is unitary whenever `U` is unitary. -/
theorem leftStaircaseUnitary_mem_unitaryGroup {d : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (z : ℕ) :
    leftStaircaseUnitary U z ∈ Matrix.unitaryGroup ((Fin z → Fin d) × Fin d) ℂ := by
  rw [leftStaircaseUnitary_def]
  exact list_prod_mem fun M hM ↦ by
    rcases List.mem_map.mp hM with ⟨a, _, rfl⟩; exact staircaseGate_mem_unitaryGroup hU z a

private lemma prod_map_staircaseGate_succ {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (z : ℕ) (l : List (Fin z)) (p q : (Fin (z + 1) → Fin d) × Fin d) :
    (l.map fun a : Fin z ↦ staircaseGate U (z + 1) a.succ).prod p q =
      if p.1 0 = q.1 0 then
        (l.map (staircaseGate U z)).prod (p.1 ∘ Fin.succ, p.2) (q.1 ∘ Fin.succ, q.2)
      else 0 := by
  induction l generalizing p with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply]
    have hiff : p = q ↔ p.1 0 = q.1 0 ∧ (p.1 ∘ Fin.succ, p.2) = (q.1 ∘ Fin.succ, q.2) :=
      ⟨fun h ↦ h ▸ ⟨rfl, rfl⟩, fun ⟨h0, hs⟩ ↦
        Prod.ext (funext fun i ↦ Fin.cases h0 (fun j ↦ congr_fun (Prod.mk.inj hs).1 j) i)
          (Prod.mk.inj hs).2⟩
    by_cases h0 : p.1 0 = q.1 0 <;> by_cases hs : (p.1 ∘ Fin.succ, p.2) = (q.1 ∘ Fin.succ, q.2) <;>
      simp [hiff, h0, hs]
  | cons a l ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [ih]
    by_cases h0 : p.1 0 = q.1 0
    · simp only [h0, ↓reduceIte]
      rw [← (Fin.consEquiv fun _ : Fin (z + 1) ↦ Fin d).sum_comp,
        Fintype.sum_prod_type (α₁ := Fin d), Finset.sum_eq_single (q.1 0)
          (fun _ _ hr0 ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
            simp [Fin.consEquiv_apply, hr0]) (by simp)]
      refine Finset.sum_congr rfl fun r' _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      simp only [Fin.consEquiv_apply, Fin.cons_zero, ↓reduceIte, staircaseGate_apply,
        Function.comp_apply, Fin.cons_succ]
      have hcond : (∀ b : Fin (z + 1), b ≠ a.succ →
            p.1 b = Fin.cons (α := fun _ ↦ Fin d) (q.1 0) r' b) ↔
          (∀ b : Fin z, b ≠ a → p.1 b.succ = r' b) :=
        ⟨fun h b hb ↦ by
          simpa [Fin.cons_succ] using h b.succ (fun heq ↦ hb (Fin.succ_injective _ heq)),
         fun h b hb ↦ Fin.cases (fun _ ↦ h0) (fun j hj ↦ by
           simpa [Fin.cons_succ] using h j (fun heq ↦ hj (congr_arg Fin.succ heq))) b hb⟩
      have hsucc : (Fin.cons (α := fun _ ↦ Fin d) (q.1 0) r' ∘ Fin.succ) = r' := funext fun _ ↦ rfl
      rw [hsucc]; by_cases hc : ∀ b : Fin z, b ≠ a → p.1 b.succ = r' b <;> simp [hcond, hc]
    · simp only [h0, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ Finset.sum_eq_zero fun _ _ ↦ ?_
      by_cases hr0 : r 0 = q.1 0
      · simp [staircaseGate_apply, show ¬ (∀ b : Fin (z + 1), b ≠ a.succ → p.1 b = r b) from
          fun hall ↦ h0 ((hall 0 (Fin.succ_ne_zero a).symm).trans hr0)]
      · simp [hr0]

/-- Exact path-sum entry formula for `leftStaircaseUnitary U z`. -/
theorem leftStaircaseUnitary_apply {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (z : ℕ) (p q : (Fin z → Fin d) × Fin d) :
    leftStaircaseUnitary U z p q =
      ∑ w : Fin (z + 1) → Fin d,
        (if w 0 = p.2 then (1 : ℂ) else 0) *
          (∏ a : Fin z, U (p.1 a, w a.castSucc) (w a.succ, q.1 a)) *
          (if w (Fin.last z) = q.2 then 1 else 0) := by
  induction z with
  | zero =>
    let e0 : (Fin 1 → Fin d) ≃ Fin d :=
      ⟨fun w ↦ w 0, fun x _ ↦ x, fun w ↦ funext fun i ↦ by fin_cases i; rfl, fun _ ↦ rfl⟩
    rw [leftStaircaseUnitary_def, List.finRange_zero, List.map_nil, List.prod_nil,
      ← e0.symm.sum_comp]
    simp only [e0, Equiv.coe_fn_symm_mk, Fin.prod_univ_zero, mul_one, Matrix.one_apply]
    rw [Finset.sum_eq_single p.2 (fun x _ hx ↦ by simp [hx]) (by simp)]
    have hiff : p = q ↔ p.2 = q.2 :=
      ⟨congr_arg Prod.snd, fun h ↦ Prod.ext (Subsingleton.elim _ _) h⟩
    by_cases h2 : p.2 = q.2 <;> simp [hiff, h2]
  | succ z ih =>
    rw [leftStaircaseUnitary_def, List.finRange_succ, List.map_cons, List.prod_cons, List.map_map]
    simp only [Function.comp_def, Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [prod_map_staircaseGate_succ]
    let r₀ : Fin (z + 1) → Fin d := Fin.cons (q.1 0) (p.1 ∘ Fin.succ)
    rw [Finset.sum_eq_single r₀]
    · have hcond : ∀ b : Fin (z + 1), b ≠ 0 → p.1 b = r₀ b := fun b hb ↦
        Fin.cases (fun h ↦ absurd rfl h) (fun _ _ ↦ rfl) b hb
      simp only [staircaseGate_apply, show r₀ 0 = q.1 0 from rfl,
        show r₀ ∘ Fin.succ = p.1 ∘ Fin.succ from funext fun _ ↦ rfl, ↓reduceIte,
        ite_eq_left_iff.mpr (fun hc ↦ absurd hcond hc), ← leftStaircaseUnitary_def]
      simp_rw [ih, Finset.mul_sum]
      rw [Finset.sum_comm, ← (Fin.consEquiv fun _ : Fin (z + 2) ↦ Fin d).sum_comp,
        Fintype.sum_prod_type (α₁ := Fin d), Finset.sum_eq_single p.2
          (fun _ _ hw₀ ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [Fin.consEquiv_apply, hw₀])
          (by simp)]
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      rw [Finset.sum_eq_single (u 0) (fun _ _ hw₁ ↦ by simp [Ne.symm hw₁]) (by simp)]
      simp only [Fin.consEquiv_apply, Fin.cons_zero, ↓reduceIte, one_mul, Fin.prod_univ_succ,
        Fin.castSucc_zero, Fin.castSucc_succ, Fin.cons_succ, ← Fin.succ_last, Function.comp_apply,
        mul_assoc]
    · intro r _ hr
      refine Finset.sum_eq_zero fun _ _ ↦ ?_
      by_cases h0 : r 0 = q.1 0
      · simp [staircaseGate_apply, show ¬ (∀ b : Fin (z + 1), b ≠ 0 → p.1 b = r b) from
          fun hall ↦ hr (funext fun b ↦
            Fin.cases h0 (fun j ↦ (hall j.succ (Fin.succ_ne_zero j)).symm) b)]
      · simp [h0]
    · intro h; exact absurd (Finset.mem_univ _) h

/-- Stinespring staircase quantum channel corresponding to `(d : ℂ)⁻¹ • leftTransferMatrix U z`. -/
noncomputable def leftTransferChannel {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (z : ℕ) (X : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ :=
  Matrix.partialTraceRight
    (leftStaircaseUnitary U z * (X ⊗ₖ ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ))) *
      (leftStaircaseUnitary U z)ᴴ)
theorem leftTransferChannel_def {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (z : ℕ) (X : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    leftTransferChannel U z X = Matrix.partialTraceRight
      (leftStaircaseUnitary U z * (X ⊗ₖ ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ))) *
        (leftStaircaseUnitary U z)ᴴ) := by rfl

/-- Exact folded-matrix correspondence: `leftTransferChannel U z` acts on vectorized operators by
`(d : ℂ)⁻¹ • leftTransferMatrix U z`. -/
theorem opToFolded_leftTransferChannel {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (z : ℕ) (X : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    opToFolded (leftTransferChannel U z X) =
      ((d : ℂ)⁻¹ • leftTransferMatrix U z) *ᵥ opToFolded X := by
  let eZ := Equiv.arrowProdEquivProdArrow (Fin z) (fun _ ↦ Fin d) (fun _ ↦ Fin d)
  let eW := Equiv.arrowProdEquivProdArrow (Fin (z + 1)) (fun _ ↦ Fin d) (fun _ ↦ Fin d)
  ext σ; rw [opToFolded_apply]
  set p₁ : Fin z → Fin d := fun a ↦ (σ a).1
  set p₂ : Fin z → Fin d := fun a ↦ (σ a).2
  simp only [leftTransferChannel_def, Matrix.partialTraceRight_apply, Matrix.mul_apply,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply,
    Matrix.conjTranspose_apply, RCLike.real_smul_eq_coe_mul, Matrix.mulVec, dotProduct,
    smul_eq_mul, leftTransferMatrix_apply]
  have hd_coe : RCLike.ofReal (K := ℂ) (d : ℝ)⁻¹ = (d : ℂ)⁻¹ := by simp
  simp_rw [hd_coe]
  have hinner : ∀ x : Fin d,
      (∑ q₂, ∑ y₂, (∑ q₁, ∑ y₁, leftStaircaseUnitary U z (p₁, x) (q₁, y₁) *
          (X q₁ q₂ * ((d : ℂ)⁻¹ * if y₁ = y₂ then 1 else 0))) *
        star (leftStaircaseUnitary U z (p₂, x) (q₂, y₂))) =
      (d : ℂ)⁻¹ * ∑ q₁, ∑ q₂, ∑ y, leftStaircaseUnitary U z (p₁, x) (q₁, y) *
          star (leftStaircaseUnitary U z (p₂, x) (q₂, y)) * X q₁ q₂ := fun x ↦ by
    have h1 : ∀ q₂ y₂, (∑ q₁, ∑ y₁, leftStaircaseUnitary U z (p₁, x) (q₁, y₁) *
          (X q₁ q₂ * ((d : ℂ)⁻¹ * if y₁ = y₂ then 1 else 0))) =
        ∑ q₁, leftStaircaseUnitary U z (p₁, x) (q₁, y₂) * (X q₁ q₂ * (d : ℂ)⁻¹) := fun q₂ y₂ ↦
      Finset.sum_congr rfl fun q₁ _ ↦ by
        rw [Finset.sum_eq_single y₂ (fun _ _ hy ↦ by simp [hy]) (by simp)]; simp
    simp_rw [h1, Finset.sum_mul]; rw [Finset.mul_sum]
    conv_lhs => arg 2; ext q₂; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q₂ _ ↦ ?_
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
  simp_rw [hinner, ← Finset.mul_sum]
  rw [← eZ.symm.sum_comp, Fintype.sum_prod_type]
  conv_rhs =>
    rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by rw [mul_assoc]]
  simp_rw [← Finset.mul_sum]; congr 1
  rw [Finset.sum_comm]; conv_lhs => arg 2; ext q₁; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q₁ _ ↦ Finset.sum_congr rfl fun q₂ _ ↦ ?_
  have hfold : opToFolded X (eZ.symm (q₁, q₂)) = X q₁ q₂ := by simp [opToFolded_apply, eZ]
  rw [hfold]; simp_rw [← Finset.sum_mul]; congr 1
  simp_rw [leftStaircaseUnitary_apply, star_sum, star_mul', star_prod]
  rw [← eW.symm.sum_comp, Fintype.sum_prod_type]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  conv_lhs =>
    arg 2; ext x; rw [Finset.sum_comm]; arg 2; ext w₁; rw [Finset.sum_comm]
  rw [Finset.sum_comm]; conv_lhs => arg 2; ext w₁; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w₁ _ ↦ Finset.sum_congr rfl fun w₂ _ ↦ ?_
  have hdelta : ∀ i j : Fin d,
      (∑ x : Fin d, (if i = x then (1 : ℂ) else 0) * star (if j = x then 1 else 0)) =
        bulletVec d (i, j) := fun i j ↦ by
    rw [Finset.sum_eq_single i (fun _ _ hx ↦ by simp [Ne.symm hx]) (by simp)]
    by_cases h : i = j <;> simp [h, bulletVec_apply, eq_comm]
  have hfac : (∑ x : Fin d, ∑ y : Fin d,
      (if w₁ 0 = x then (1 : ℂ) else 0) *
        (∏ a : Fin z, U (p₁ a, w₁ a.castSucc) (w₁ a.succ, q₁ a)) *
        (if w₁ (Fin.last z) = y then 1 else 0) *
      ((star (if w₂ 0 = x then (1 : ℂ) else 0) *
          ∏ a : Fin z, star (U (p₂ a, w₂ a.castSucc) (w₂ a.succ, q₂ a))) *
        star (if w₂ (Fin.last z) = y then 1 else 0))) =
      (∑ x : Fin d, (if w₁ 0 = x then (1 : ℂ) else 0) * star (if w₂ 0 = x then 1 else 0)) *
        ((∏ a : Fin z, U (p₁ a, w₁ a.castSucc) (w₁ a.succ, q₁ a)) *
          ∏ a : Fin z, star (U (p₂ a, w₂ a.castSucc) (w₂ a.succ, q₂ a))) *
        (∑ y : Fin d, (if w₁ (Fin.last z) = y then (1 : ℂ) else 0) *
          star (if w₂ (Fin.last z) = y then 1 else 0)) := by
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hfac, hdelta (w₁ 0) (w₂ 0), hdelta (w₁ (Fin.last z)) (w₂ (Fin.last z)),
    ← Finset.prod_mul_distrib]
  simp only [eW, eZ, foldedGate_apply, Equiv.arrowProdEquivProdArrow_symm_apply]; rfl

/-- Iterating `leftTransferChannel U z` `p` times corresponds to multiplying by
`((d : ℂ)⁻¹ • leftTransferMatrix U z) ^ p` in folded space. -/
theorem opToFolded_leftTransferChannel_iterate {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (z p : ℕ)
    (X : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    opToFolded ((leftTransferChannel U z)^[p] X) =
      (((d : ℂ)⁻¹ • leftTransferMatrix U z) ^ p) *ᵥ opToFolded X := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Function.iterate_succ_apply', opToFolded_leftTransferChannel, ih, Matrix.mulVec_mulVec,
      ← pow_succ']

/-- `leftTransferChannel U z` is trace-preserving when `1 ≤ d` and `U` is unitary. -/
theorem trace_leftTransferChannel {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (z : ℕ)
    (X : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    (leftTransferChannel U z X).trace = X.trace := by
  have hV : (leftStaircaseUnitary U z)ᴴ * leftStaircaseUnitary U z = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff'.mp (leftStaircaseUnitary_mem_unitaryGroup hU z)
  rw [leftTransferChannel_def, Matrix.trace_partialTraceRight, Matrix.trace_mul_cycle, hV,
    Matrix.one_mul, Matrix.trace_kronecker, Matrix.trace_smul, Matrix.trace_one,
    Fintype.card_fin, RCLike.real_smul_eq_coe_mul, ofReal_inv_nat_mul_nat hd, mul_one]

/-- `leftTransferChannel U z` is unital when `1 ≤ d` and `U` is unitary. -/
theorem leftTransferChannel_one {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (z : ℕ) :
    leftTransferChannel U z 1 = 1 := by
  have hV : leftStaircaseUnitary U z * (leftStaircaseUnitary U z)ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp (leftStaircaseUnitary_mem_unitaryGroup hU z)
  rw [leftTransferChannel_def, Matrix.kronecker_smul, Matrix.one_kronecker_one,
    Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV, Matrix.partialTraceRight_smul,
    Matrix.partialTraceRight_one, Fintype.card_fin]
  ext p q
  simp only [Matrix.smul_apply, Matrix.one_apply, RCLike.real_smul_eq_coe_mul, smul_eq_mul]
  by_cases h : p = q
  · subst h; simpa using ofReal_inv_nat_mul_nat hd
  · simp [h]

/-- `leftTransferChannel U z` maps density matrices to density matrices when `1 ≤ d` and `U` is
unitary. -/
theorem isDensityMatrix_leftTransferChannel {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (z : ℕ)
    {X : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ} (hX : X.IsDensityMatrix) :
    (leftTransferChannel U z X).IsDensityMatrix := by
  have hanc : ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg d))
  exact Matrix.isDensityMatrix_iff.mpr
    ⟨by rw [leftTransferChannel_def]
        exact ((hX.posSemidef.kronecker hanc).mul_mul_conjTranspose_same _).partialTraceRight,
     (trace_leftTransferChannel hd hU z X).trans hX.trace⟩

/-- Right-arm staircase gate applying `U` with `(outL = ancilla, outR = qudit a)` and
`(inL = qudit a, inR = ancilla)`. -/
noncomputable def rightStaircaseGate {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (z : ℕ) (a : Fin z) :
    Matrix ((Fin z → Fin d) × Fin d) ((Fin z → Fin d) × Fin d) ℂ :=
  Matrix.of fun p q ↦
    if ∀ b : Fin z, b ≠ a → p.1 b = q.1 b then U (p.2, p.1 a) (q.1 a, q.2) else 0
theorem rightStaircaseGate_def {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (z : ℕ)
    (a : Fin z) : rightStaircaseGate U z a = Matrix.of fun p q ↦
      if ∀ b : Fin z, b ≠ a → p.1 b = q.1 b then U (p.2, p.1 a) (q.1 a, q.2) else 0 := by rfl
@[simp] theorem rightStaircaseGate_apply {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (z : ℕ) (a : Fin z) (p q : (Fin z → Fin d) × Fin d) : rightStaircaseGate U z a p q =
      if ∀ b : Fin z, b ≠ a → p.1 b = q.1 b then U (p.2, p.1 a) (q.1 a, q.2) else 0 := by rfl

/-- The right-arm staircase gate for `U` equals `staircaseGate` for the reflected gate
`swapGate d * U * swapGate d`. -/
theorem rightStaircaseGate_eq_staircaseGate_swap {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (z : ℕ) (a : Fin z) :
    rightStaircaseGate U z a = staircaseGate (swapGate d * U * swapGate d) z a := by
  ext p q
  simp [rightStaircaseGate_apply, staircaseGate_apply, mul_swapGate_apply, swapGate_mul_apply]

/-- Stinespring staircase quantum channel for `(d : ℂ)⁻¹ • rightTransferMatrix U z`. -/
noncomputable def rightTransferChannel {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (z : ℕ) (X : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ :=
  leftTransferChannel (swapGate d * U * swapGate d) z X
theorem rightTransferChannel_def {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (z : ℕ) (X : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    rightTransferChannel U z X = leftTransferChannel (swapGate d * U * swapGate d) z X := by rfl

private lemma swapGate_conj_unitary {d : ℕ} {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) :
    swapGate d * U * swapGate d ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ :=
  mul_mem (mul_mem (swapGate_mem_unitaryGroup d) hU) (swapGate_mem_unitaryGroup d)

theorem opToFolded_rightTransferChannel {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (z : ℕ) (X : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    opToFolded (rightTransferChannel U z X) =
      ((d : ℂ)⁻¹ • rightTransferMatrix U z) *ᵥ opToFolded X := by
  rw [rightTransferChannel_def, rightTransferMatrix_def, opToFolded_leftTransferChannel]

theorem opToFolded_rightTransferChannel_iterate {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (z p : ℕ)
    (X : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    opToFolded ((rightTransferChannel U z)^[p] X) =
      (((d : ℂ)⁻¹ • rightTransferMatrix U z) ^ p) *ᵥ opToFolded X := by
  rw [rightTransferMatrix_def]
  exact opToFolded_leftTransferChannel_iterate (swapGate d * U * swapGate d) z p X

theorem trace_rightTransferChannel {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (z : ℕ)
    (X : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    (rightTransferChannel U z X).trace = X.trace :=
  trace_leftTransferChannel hd (swapGate_conj_unitary hU) z X

theorem rightTransferChannel_one {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (z : ℕ) :
    rightTransferChannel U z 1 = 1 :=
  leftTransferChannel_one hd (swapGate_conj_unitary hU) z

theorem isDensityMatrix_rightTransferChannel {d : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (Fin d × Fin d) ℂ) (z : ℕ)
    {X : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ} (hX : X.IsDensityMatrix) :
    (rightTransferChannel U z X).IsDensityMatrix :=
  isDensityMatrix_leftTransferChannel hd (swapGate_conj_unitary hU) z hX

/-- Configuration reversal equivalence on `Fin z → Fin d` induced by `Fin.rev`. -/
def finRevConfigEquiv (d z : ℕ) : (Fin z → Fin d) ≃ (Fin z → Fin d) :=
  Equiv.arrowCongr Fin.revPerm (Equiv.refl (Fin d))
@[simp] theorem finRevConfigEquiv_apply (d z : ℕ) (p : Fin z → Fin d) (a : Fin z) :
    finRevConfigEquiv d z p a = p a.rev := by rfl
@[simp] theorem finRevConfigEquiv_symm (d z : ℕ) :
    (finRevConfigEquiv d z).symm = finRevConfigEquiv d z := by
  ext p a; simp [finRevConfigEquiv]

/-- Reversed-order left staircase unitary applying `staircaseGate U z` from `u = 0` first to
`u = z - 1` last. -/
noncomputable def revLeftStaircaseUnitary {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (z : ℕ) : Matrix ((Fin z → Fin d) × Fin d) ((Fin z → Fin d) × Fin d) ℂ :=
  ((List.finRange z).reverse.map (staircaseGate U z)).prod
theorem revLeftStaircaseUnitary_def {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (z : ℕ) :
    revLeftStaircaseUnitary U z = ((List.finRange z).reverse.map (staircaseGate U z)).prod := by rfl

/-- Reversed-order left staircase channel corresponding to the left lightcone arm. -/
noncomputable def revLeftTransferChannel {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (z : ℕ) (X : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ :=
  Matrix.partialTraceRight
    (revLeftStaircaseUnitary U z * (X ⊗ₖ ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ))) *
      (revLeftStaircaseUnitary U z)ᴴ)
theorem revLeftTransferChannel_def {d : ℕ} (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
    (z : ℕ) (X : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    revLeftTransferChannel U z X = Matrix.partialTraceRight
      (revLeftStaircaseUnitary U z * (X ⊗ₖ ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ))) *
        (revLeftStaircaseUnitary U z)ᴴ) := by rfl

/-- The reversed-order left staircase unitary is conjugate to `leftStaircaseUnitary U z` by
site reversal `finRevConfigEquiv d z`. -/
theorem revLeftStaircaseUnitary_eq_submatrix {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (z : ℕ) :
    revLeftStaircaseUnitary U z =
      (leftStaircaseUnitary U z).submatrix
        (Equiv.prodCongr (finRevConfigEquiv d z) (Equiv.refl (Fin d)))
        (Equiv.prodCongr (finRevConfigEquiv d z) (Equiv.refl (Fin d))) := by
  let e := Equiv.prodCongr (finRevConfigEquiv d z) (Equiv.refl (Fin d))
  have hrev_list : (List.finRange z).reverse.map Fin.rev = List.finRange z :=
    List.ext_getElem (by simp) fun i hi1 hi2 ↦ by
      simp only [List.length_map, List.length_reverse, List.length_finRange] at hi1 hi2
      simp only [List.getElem_map, List.getElem_reverse, List.getElem_finRange,
        List.length_finRange]; exact Fin.ext (by dsimp [Fin.rev]; omega)
  have hgate : ∀ a : Fin z, staircaseGate U z a = (staircaseGate U z a.rev).submatrix e e := by
    intro a; ext p q
    simp only [staircaseGate_apply, Matrix.submatrix_apply, e, Equiv.prodCongr_apply]
    have hiff : (∀ b : Fin z, b ≠ a → p.1 b = q.1 b) ↔
        (∀ b : Fin z, b ≠ a.rev → p.1 b.rev = q.1 b.rev) :=
      ⟨fun h b hb ↦ h b.rev (fun heq ↦ hb (by rw [← Fin.rev_rev b, heq])),
       fun h b hb ↦ by
         simpa [Fin.rev_rev] using
           h b.rev (fun heq ↦ hb (by rw [← Fin.rev_rev b, ← Fin.rev_rev a, heq]))⟩
    simp [hiff]
  have hprod : ∀ l : List (Fin z), (l.map (staircaseGate U z)).prod =
      ((l.map Fin.rev).map (staircaseGate U z)).prod.submatrix e e := fun l ↦ by
    induction l with
    | nil => ext p q; simp [Matrix.one_apply, e.injective.eq_iff]
    | cons a l ih => simp only [List.map_cons, List.prod_cons]; rw [hgate a, ih,
        Matrix.submatrix_mul_equiv]
  rw [revLeftStaircaseUnitary_def, hprod, hrev_list, leftStaircaseUnitary_def]

/-- The reversed-order left staircase channel is conjugate to `leftTransferChannel U z` by
site reversal `finRevConfigEquiv d z`. -/
theorem revLeftTransferChannel_eq_submatrix {d : ℕ}
    (U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ) (z : ℕ)
    (X : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    revLeftTransferChannel U z X =
      (leftTransferChannel U z
        (X.submatrix (finRevConfigEquiv d z) (finRevConfigEquiv d z))).submatrix
        (finRevConfigEquiv d z) (finRevConfigEquiv d z) := by
  let e := Equiv.prodCongr (finRevConfigEquiv d z) (Equiv.refl (Fin d))
  have hX : X ⊗ₖ ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      ((X.submatrix (finRevConfigEquiv d z) (finRevConfigEquiv d z)) ⊗ₖ
        ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ))).submatrix e e := by
    ext p q; have hinv : ∀ r, finRevConfigEquiv d z (finRevConfigEquiv d z r) = r :=
      fun r ↦ funext fun a ↦ by simp
    simp [Matrix.submatrix_apply, Matrix.kroneckerMap_apply, e, hinv]
  have hconj : (revLeftStaircaseUnitary U z)ᴴ = (leftStaircaseUnitary U z)ᴴ.submatrix e e := by
    rw [revLeftStaircaseUnitary_eq_submatrix]; ext p q; rfl
  rw [revLeftTransferChannel_def, hconj, revLeftStaircaseUnitary_eq_submatrix, hX,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  ext p q; simp [leftTransferChannel_def, Matrix.partialTraceRight_apply, e]

/-! ### 2. Tensor-Power Soliton Block Dephasing and Charged Channel Invariance -/

/-- `z`-qudit tensor-power block-dephasing channel associated with a single-qudit projector set
`P`. -/
noncomputable def piBlockDephase {d m : ℕ} (P : Fin m → Matrix (Fin d) (Fin d) ℂ) (z : ℕ)
    (X : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ :=
  Matrix.blockDephase (fun α : Fin z → Fin m ↦ Matrix.piKronecker fun a ↦ P (α a)) X
theorem piBlockDephase_def {d m : ℕ} (P : Fin m → Matrix (Fin d) (Fin d) ℂ) (z : ℕ)
    (X : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    piBlockDephase P z X =
      Matrix.blockDephase (fun α : Fin z → Fin m ↦ Matrix.piKronecker fun a ↦ P (α a)) X := by
  rfl

/-- Tensor powers of a complete orthogonal projector set form a
`Matrix.IsCompleteOrthProjFamily`. -/
theorem isCompleteOrthProjFamily_piKronecker {d m : ℕ}
    {P : Fin m → Matrix (Fin d) (Fin d) ℂ} (hP : IsCompleteProjSet P) (z : ℕ) :
    Matrix.IsCompleteOrthProjFamily
      (fun α : Fin z → Fin m ↦ Matrix.piKronecker fun a ↦ P (α a)) where
  isHermitian α := by
    change (Matrix.piKronecker fun a ↦ P (α a))ᴴ = _
    rw [Matrix.piKronecker_conjTranspose]; congr 1; funext a; exact hP.isHermitian (α a)
  mul_self α := by
    rw [Matrix.piKronecker_mul]; congr 1; funext a; exact hP.mul_self (α a)
  mul_eq_zero_of_ne {α β} hne := by
    obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hne
    rw [Matrix.piKronecker_mul]; ext σ τ
    simp only [Matrix.piKronecker_apply, Matrix.zero_apply]
    exact Finset.prod_eq_zero (Finset.mem_univ a₀) (by rw [hP.mul_eq_zero_of_ne ha₀]; rfl)
  sum_eq_one := by
    ext σ τ
    simp only [Matrix.sum_apply, Matrix.piKronecker_apply, Matrix.one_apply]
    rw [← Fintype.prod_sum (fun (a : Fin z) (j : Fin m) ↦ P j (σ a) (τ a))]
    have hsite : ∀ a : Fin z, (∑ j : Fin m, P j (σ a) (τ a)) = if σ a = τ a then 1 else 0 :=
      fun a ↦ by simpa [Matrix.sum_apply, Matrix.one_apply] using
        congr_fun (congr_fun hP.sum_eq_one (σ a)) (τ a)
    simp_rw [hsite]
    by_cases hστ : σ = τ
    · subst hστ; simp
    · obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp hστ
      simp only [hστ, ↓reduceIte]
      exact Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀])

private lemma piKronecker_foldedDephase_apply {d m : ℕ}
    (P : Fin m → Matrix (Fin d) (Fin d) ℂ) (z : ℕ) (σ τ : Fin z → FoldedSite d) :
    (Matrix.piKronecker fun _ : Fin z ↦ foldedDephase P) σ τ =
      ∑ α : Fin z → Fin m,
        let Q := Matrix.piKronecker fun a : Fin z ↦ P (α a)
        if Q.trace = 0 then (0 : ℂ) else Q.trace⁻¹ * (opToFolded Q σ * star (opToFolded Q τ)) := by
  simp only [Matrix.piKronecker_apply, foldedDephase_apply, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  set Q := Matrix.piKronecker fun a : Fin z ↦ P (α a)
  have htrQ : Q.trace = ∏ a : Fin z, (P (α a)).trace := Matrix.trace_piKronecker _
  by_cases h0 : Q.trace = 0
  · rw [htrQ, Finset.prod_eq_zero_iff] at h0
    obtain ⟨a₀, _, ha₀⟩ := h0
    rw [ite_eq_left_iff.mpr fun h ↦ absurd (htrQ ▸ Finset.prod_eq_zero (Finset.mem_univ a₀) ha₀) h]
    exact Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [ha₀])
  · have hall : ∀ a : Fin z, (P (α a)).trace ≠ 0 := fun a ha ↦
      h0 (htrQ ▸ Finset.prod_eq_zero (Finset.mem_univ a) ha)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0]
    simp only [hall, ↓reduceIte, htrQ, Finset.prod_mul_distrib, opToFolded_apply, Q,
      Matrix.piKronecker_apply, Finset.prod_inv_distrib, star_prod]

/-- Vectorization identity for `piBlockDephase`: applying `piBlockDephase P z` corresponds in
folded space to `Matrix.piKronecker (fun _ : Fin z ↦ foldedDephase P)`. -/
theorem opToFolded_piBlockDephase {d m : ℕ} {P : Fin m → Matrix (Fin d) (Fin d) ℂ}
    (hP : IsCompleteProjSet P) (z : ℕ) (X : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    opToFolded (piBlockDephase P z X) =
      (Matrix.piKronecker fun _ : Fin z ↦ foldedDephase P) *ᵥ opToFolded X := by
  let Q : (Fin z → Fin m) → Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ :=
    fun α ↦ Matrix.piKronecker fun a ↦ P (α a)
  have hQ : Matrix.IsCompleteOrthProjFamily Q := isCompleteOrthProjFamily_piKronecker hP z
  let e := Equiv.arrowProdEquivProdArrow (Fin z) (fun _ ↦ Fin d) (fun _ ↦ Fin d)
  ext σ; rw [opToFolded_apply]
  set p₁ : Fin z → Fin d := fun a ↦ (σ a).1
  set p₂ : Fin z → Fin d := fun a ↦ (σ a).2
  simp only [piBlockDephase_def, Matrix.blockDephase_def, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.mulVec, dotProduct, piKronecker_foldedDephase_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  change (if (Q α).trace = 0 then (0 : ℂ) else (Q α).trace⁻¹ * (Q α * X).trace) * Q α p₁ p₂ =
    ∑ x, (if (Q α).trace = 0 then (0 : ℂ) else (Q α).trace⁻¹ *
      (opToFolded (Q α) σ * star (opToFolded (Q α) x))) * opToFolded X x
  by_cases h0 : (Q α).trace = 0
  · simp [h0]
  · simp only [h0, ↓reduceIte]
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    have hhc : ∀ q₁ q₂ : Fin z → Fin d, star (Q α q₁ q₂) = Q α q₂ q₁ := fun q₁ q₂ ↦ by
      simpa [Matrix.conjTranspose_apply] using congr_fun (congr_fun (hQ.isHermitian α).eq q₂) q₁
    have htrQX : (Q α * X).trace = ∑ q₁, ∑ q₂, Q α q₂ q₁ * X q₁ q₂ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]; rw [Finset.sum_comm]
    have hterm : ∀ q₁ q₂ : Fin z → Fin d,
        (Q α).trace⁻¹ * (opToFolded (Q α) σ * star (opToFolded (Q α) (e.symm (q₁, q₂)))) *
          opToFolded X (e.symm (q₁, q₂)) =
        (Q α).trace⁻¹ * Q α p₁ p₂ * (Q α q₂ q₁ * X q₁ q₂) := fun q₁ q₂ ↦ by
      rw [opToFolded_apply, opToFolded_apply, opToFolded_apply]
      have h1 : (fun a ↦ (e.symm (q₁, q₂) a).1) = q₁ := rfl
      have h2 : (fun a ↦ (e.symm (q₁, q₂) a).2) = q₂ := rfl
      rw [h1, h2, hhc q₁ q₂]; ring
    simp_rw [hterm, ← Finset.mul_sum, ← htrQX]; ring

/-- Spatial reflection swaps the left- and right-moving soliton projector families of a charged
dual-unitary gate. -/
theorem IsChargedDualUnitary.swapGate_conj {d mL mR : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hC : IsChargedDualUnitary U PL PR) :
    IsChargedDualUnitary (swapGate d * U * swapGate d) PR PL where
  isDualUnitary := hC.isDualUnitary.swapGate_conj
  projLeft := hC.projRight
  projRight := hC.projLeft
  soliton_comm α β := by
    have h2 := swapGate_mul_kronecker_mul_swapGate (PL α) (PR β)
    calc (swapGate d * U * swapGate d) * (PL α ⊗ₖ PR β)
        = swapGate d * (U * (swapGate d * (PL α ⊗ₖ PR β) * swapGate d)) * swapGate d := by
          simp only [Matrix.mul_assoc, swapGate_mul_self, Matrix.mul_one]
      _ = swapGate d * (U * (PR β ⊗ₖ PL α)) * swapGate d := by rw [h2]
      _ = swapGate d * ((PL α ⊗ₖ PR β) * U) * swapGate d := by rw [hC.soliton_comm β α]
      _ = (swapGate d * (PL α ⊗ₖ PR β) * swapGate d) * (swapGate d * U * swapGate d) := by
          simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (swapGate d) (swapGate d),
            swapGate_mul_self, Matrix.one_mul]
      _ = (PR β ⊗ₖ PL α) * (swapGate d * U * swapGate d) := by rw [h2]

/-- General eigenprojector invariance of `leftTransferMatrix U z` on the `z`-fold soliton
dephasing projector `foldedDephase PL` for any charged dual-unitary gate. -/
theorem leftTransferMatrix_mul_piKronecker_foldedDephase {d mL mR : ℕ}
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hC : IsChargedDualUnitary U PL PR) (z : ℕ) :
    leftTransferMatrix U z * Matrix.piKronecker (fun _ : Fin z ↦ foldedDephase PL) =
        (d : ℂ) • Matrix.piKronecker (fun _ : Fin z ↦ foldedDephase PL) ∧
      Matrix.piKronecker (fun _ : Fin z ↦ foldedDephase PL) * leftTransferMatrix U z =
        (d : ℂ) • Matrix.piKronecker (fun _ : Fin z ↦ foldedDephase PL) := by
  let Q : (Fin z → Fin mL) → Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ :=
    fun β ↦ Matrix.piKronecker fun a ↦ PL (β a)
  let D : Matrix (Fin z → FoldedSite d) (Fin z → FoldedSite d) ℂ :=
    Matrix.piKronecker fun _ : Fin z ↦ foldedDephase PL
  have hQ_vec : ∀ β : Fin z → Fin mL,
      leftSectorStringProj PL β β *ᵥ bulletTensorVec d z = opToFolded (Q β) := fun β ↦ by
    ext σ
    simp only [Matrix.mulVec, dotProduct, leftSectorStringProj_apply, bulletTensorVec_apply,
      opToFolded_apply, Q, Matrix.piKronecker_apply]
    simp_rw [← Finset.prod_mul_distrib, ← foldedSingle_apply]
    rw [← Fintype.prod_sum (fun (a : Fin z) (r : FoldedSite d) ↦
      foldedSingle (PL (β a)) (σ a) r * bulletVec d r)]
    exact Finset.prod_congr rfl fun a _ ↦
      foldedSingle_proj_mulVec_bulletVec (hC.projLeft.isHermitian (β a))
        (hC.projLeft.mul_self (β a)) (σ a)
  have hcomm : ∀ β : Fin z → Fin mL,
      leftTransferMatrix U z * leftSectorStringProj PL β β =
        leftSectorStringProj PL β β * leftTransferMatrix U z := fun β ↦ by
    rw [leftTransferMatrix_eq_sum_leftSectorTransferMatrix U hC.projRight z,
      Matrix.sum_mul, Matrix.mul_sum]
    exact Finset.sum_congr rfl fun α _ ↦
      leftSectorTransferMatrix_mul_leftSectorStringProj hC α z β β
  have hU := hC.isDualUnitary.mem_unitaryGroup
  have hright : ∀ β : Fin z → Fin mL,
      leftTransferMatrix U z *ᵥ opToFolded (Q β) = (d : ℂ) • opToFolded (Q β) := fun β ↦ by
    rw [← hQ_vec β, Matrix.mulVec_mulVec, hcomm β, ← Matrix.mulVec_mulVec,
      leftTransferMatrix_mulVec_bulletTensorVec hU z, Matrix.mulVec_smul]
  have hleft : ∀ β : Fin z → Fin mL,
      (leftTransferMatrix U z)ᴴ *ᵥ opToFolded (Q β) = (d : ℂ) • opToFolded (Q β) := fun β ↦ by
    have hPh : (leftSectorStringProj PL β β)ᴴ = leftSectorStringProj PL β β := by
      rw [leftSectorStringProj_def, Matrix.piKronecker_conjTranspose]
      congr 1; funext a; rw [Matrix.conjTranspose_kronecker, (hC.projLeft.isHermitian (β a)).eq]
      congr 1; ext i j
      simpa [Matrix.conjTranspose_apply, Matrix.map_apply] using
        congr_arg star (congr_fun (congr_fun (hC.projLeft.isHermitian (β a)).eq i) j)
    have hcommH : (leftTransferMatrix U z)ᴴ * leftSectorStringProj PL β β =
        leftSectorStringProj PL β β * (leftTransferMatrix U z)ᴴ := by
      simpa only [Matrix.conjTranspose_mul, hPh] using
        (congr_arg Matrix.conjTranspose (hcomm β)).symm
    rw [← hQ_vec β, Matrix.mulVec_mulVec, hcommH, ← Matrix.mulVec_mulVec,
      conjTranspose_leftTransferMatrix_mulVec_bulletTensorVec hU z, Matrix.mulVec_smul]
  have hcol : ∀ τ : Fin z → FoldedSite d,
      (fun σ ↦ D σ τ) = ∑ β : Fin z → Fin mL,
        (if (Q β).trace = 0 then (0 : ℂ)
         else (Q β).trace⁻¹ * star (opToFolded (Q β) τ)) • opToFolded (Q β) := fun τ ↦ by
    ext σ; simp only [D, piKronecker_foldedDephase_apply, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul]
    refine Finset.sum_congr rfl fun β _ ↦ ?_
    by_cases h0 : (Q β).trace = 0
    · simp [Q, h0]
    · simp only [Q, h0, ↓reduceIte]; ring
  have hmul : ∀ M : Matrix (Fin z → FoldedSite d) (Fin z → FoldedSite d) ℂ,
      (∀ β, M *ᵥ opToFolded (Q β) = (d : ℂ) • opToFolded (Q β)) →
      M * D = (d : ℂ) • D := fun M hM ↦ by
    ext σ τ
    change (M *ᵥ fun r ↦ D r τ) σ = (d : ℂ) * D σ τ
    rw [hcol τ, Matrix.mulVec_sum]; simp_rw [Matrix.mulVec_smul, hM, smul_comm _ (d : ℂ),
      ← Finset.smul_sum, Pi.smul_apply, smul_eq_mul, ← hcol τ]
  refine ⟨hmul _ hright, ?_⟩
  have hst := congr_arg Matrix.conjTranspose (hmul _ hleft)
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_smul,
    RCLike.star_def, Complex.conj_natCast, (piKronecker_foldedDephase_proj hC.projLeft z).2] at hst
  exact hst

/-- Left-moving soliton block dephasing is invariant under `leftTransferChannel U z` for any
charged dual-unitary gate (`1 ≤ d`). -/
theorem piBlockDephase_leftTransferChannel {d mL mR : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hC : IsChargedDualUnitary U PL PR) (z : ℕ)
    (X : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    piBlockDephase PL z (leftTransferChannel U z X) = piBlockDephase PL z X := by
  have hfold : opToFolded (piBlockDephase PL z (leftTransferChannel U z X)) =
      opToFolded (piBlockDephase PL z X) := by
    rw [opToFolded_piBlockDephase hC.projLeft, opToFolded_leftTransferChannel,
      opToFolded_piBlockDephase hC.projLeft, Matrix.mulVec_mulVec, Matrix.mul_smul,
      (leftTransferMatrix_mul_piKronecker_foldedDephase hC z).2, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]
  simpa only [foldedToOp_opToFolded] using congr_arg foldedToOp hfold

/-- Iterated invariance of left-moving soliton block dephasing under
`(leftTransferChannel U z)^[p]`. -/
theorem piBlockDephase_leftTransferChannel_iterate {d mL mR : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hC : IsChargedDualUnitary U PL PR) (z p : ℕ)
    (X : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    piBlockDephase PL z ((leftTransferChannel U z)^[p] X) = piBlockDephase PL z X := by
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [Function.iterate_succ_apply', piBlockDephase_leftTransferChannel hd hC z, ih]

/-- Right-moving soliton block dephasing is invariant under `rightTransferChannel U z` for any
charged dual-unitary gate (`1 ≤ d`). -/
theorem piBlockDephase_rightTransferChannel {d mL mR : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hC : IsChargedDualUnitary U PL PR) (z : ℕ)
    (X : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    piBlockDephase PR z (rightTransferChannel U z X) = piBlockDephase PR z X :=
  piBlockDephase_leftTransferChannel hd hC.swapGate_conj z X

/-- Iterated invariance of right-moving soliton block dephasing under
`(rightTransferChannel U z)^[p]`. -/
theorem piBlockDephase_rightTransferChannel_iterate {d mL mR : ℕ} (hd : 1 ≤ d)
    {U : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hC : IsChargedDualUnitary U PL PR) (z p : ℕ)
    (X : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    piBlockDephase PR z ((rightTransferChannel U z)^[p] X) = piBlockDephase PR z X :=
  piBlockDephase_leftTransferChannel_iterate hd hC.swapGate_conj z p X

/-! ### 3. Bipartite Tensor-Product Channel Norm Bounds and Projection Reduction -/

/-- Bipartite operator vectorization into folded space. -/
def opToFoldedBip {d z : ℕ}
    (X : Matrix ((Fin z → Fin d) × (Fin z → Fin d)) ((Fin z → Fin d) × (Fin z → Fin d)) ℂ) :
    (Fin z → FoldedSite d) × (Fin z → FoldedSite d) → ℂ :=
  fun p ↦ X (fun a ↦ (p.1 a).1, fun a ↦ (p.2 a).1) (fun a ↦ (p.1 a).2, fun a ↦ (p.2 a).2)
theorem opToFoldedBip_def {d z : ℕ}
    (X : Matrix ((Fin z → Fin d) × (Fin z → Fin d)) ((Fin z → Fin d) × (Fin z → Fin d)) ℂ) :
    opToFoldedBip X =
      fun p ↦ X (fun a ↦ (p.1 a).1, fun a ↦ (p.2 a).1) (fun a ↦ (p.1 a).2, fun a ↦ (p.2 a).2) := by
  rfl
@[simp] theorem opToFoldedBip_apply {d z : ℕ}
    (X : Matrix ((Fin z → Fin d) × (Fin z → Fin d)) ((Fin z → Fin d) × (Fin z → Fin d)) ℂ)
    (p : (Fin z → FoldedSite d) × (Fin z → FoldedSite d)) :
    opToFoldedBip X p =
      X (fun a ↦ (p.1 a).1, fun a ↦ (p.2 a).1) (fun a ↦ (p.1 a).2, fun a ↦ (p.2 a).2) := by rfl

/-- Inverse of `opToFoldedBip`: reconstructs a bipartite `2z`-qudit matrix from a folded vector. -/
def foldedToOpBip {d z : ℕ} (v : (Fin z → FoldedSite d) × (Fin z → FoldedSite d) → ℂ) :
    Matrix ((Fin z → Fin d) × (Fin z → Fin d)) ((Fin z → Fin d) × (Fin z → Fin d)) ℂ :=
  Matrix.of fun p q ↦ v (fun a ↦ (p.1 a, q.1 a), fun a ↦ (p.2 a, q.2 a))
theorem foldedToOpBip_def {d z : ℕ} (v : (Fin z → FoldedSite d) × (Fin z → FoldedSite d) → ℂ) :
    foldedToOpBip v =
      Matrix.of fun p q ↦ v (fun a ↦ (p.1 a, q.1 a), fun a ↦ (p.2 a, q.2 a)) := by rfl
@[simp] theorem foldedToOpBip_apply {d z : ℕ}
    (v : (Fin z → FoldedSite d) × (Fin z → FoldedSite d) → ℂ)
    (p q : (Fin z → Fin d) × (Fin z → Fin d)) :
    foldedToOpBip v p q = v (fun a ↦ (p.1 a, q.1 a), fun a ↦ (p.2 a, q.2 a)) := by rfl
@[simp] theorem foldedToOpBip_opToFoldedBip {d z : ℕ}
    (X : Matrix ((Fin z → Fin d) × (Fin z → Fin d)) ((Fin z → Fin d) × (Fin z → Fin d)) ℂ) :
    foldedToOpBip (opToFoldedBip X) = X := by ext p q; rfl
@[simp] theorem opToFoldedBip_foldedToOpBip {d z : ℕ}
    (v : (Fin z → FoldedSite d) × (Fin z → FoldedSite d) → ℂ) :
    opToFoldedBip (foldedToOpBip v) = v := by ext p; rfl

/-- Bipartite superoperator acting by `M₁ ⊗ₖ M₂` in folded space. -/
noncomputable def bipartiteMap {d z : ℕ}
    (M₁ M₂ : Matrix (Fin z → FoldedSite d) (Fin z → FoldedSite d) ℂ)
    (X : Matrix ((Fin z → Fin d) × (Fin z → Fin d)) ((Fin z → Fin d) × (Fin z → Fin d)) ℂ) :
    Matrix ((Fin z → Fin d) × (Fin z → Fin d)) ((Fin z → Fin d) × (Fin z → Fin d)) ℂ :=
  foldedToOpBip ((M₁ ⊗ₖ M₂) *ᵥ opToFoldedBip X)
theorem bipartiteMap_def {d z : ℕ}
    (M₁ M₂ : Matrix (Fin z → FoldedSite d) (Fin z → FoldedSite d) ℂ)
    (X : Matrix ((Fin z → Fin d) × (Fin z → Fin d)) ((Fin z → Fin d) × (Fin z → Fin d)) ℂ) :
    bipartiteMap M₁ M₂ X = foldedToOpBip ((M₁ ⊗ₖ M₂) *ᵥ opToFoldedBip X) := by rfl
@[simp] theorem opToFoldedBip_bipartiteMap {d z : ℕ}
    (M₁ M₂ : Matrix (Fin z → FoldedSite d) (Fin z → FoldedSite d) ℂ)
    (X : Matrix ((Fin z → Fin d) × (Fin z → Fin d)) ((Fin z → Fin d) × (Fin z → Fin d)) ℂ) :
    opToFoldedBip (bipartiteMap M₁ M₂ X) = (M₁ ⊗ₖ M₂) *ᵥ opToFoldedBip X := by
  rw [bipartiteMap_def, opToFoldedBip_foldedToOpBip]

/-- Composition law for bipartite folded superoperators. -/
theorem bipartiteMap_comp {d z : ℕ}
    (M₁ N₁ M₂ N₂ : Matrix (Fin z → FoldedSite d) (Fin z → FoldedSite d) ℂ)
    (X : Matrix ((Fin z → Fin d) × (Fin z → Fin d)) ((Fin z → Fin d) × (Fin z → Fin d)) ℂ) :
    bipartiteMap (M₁ * N₁) (M₂ * N₂) X = bipartiteMap M₁ M₂ (bipartiteMap N₁ N₂ X) := by
  rw [bipartiteMap_def, bipartiteMap_def, opToFoldedBip_bipartiteMap, Matrix.mulVec_mulVec,
    ← Matrix.mul_kronecker_mul]

/-- Action of `bipartiteMap M₁ M₂` on a tensor product operator `A ⊗ₖ B`. -/
theorem bipartiteMap_kronecker {d z : ℕ}
    (M₁ M₂ : Matrix (Fin z → FoldedSite d) (Fin z → FoldedSite d) ℂ)
    (A B : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ) :
    bipartiteMap M₁ M₂ (A ⊗ₖ B) =
      foldedToOp (M₁ *ᵥ opToFolded A) ⊗ₖ foldedToOp (M₂ *ᵥ opToFolded B) := by
  ext p q
  simp only [bipartiteMap_def, foldedToOpBip_apply, Matrix.mulVec, dotProduct,
    Fintype.sum_prod_type, Matrix.kroneckerMap_apply, opToFoldedBip_apply, foldedToOp_apply,
    opToFolded_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun _ _ ↦ ?_
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma sum_sq_norm_mulVec_le {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℂ) (v : ι → ℂ) :
    ∑ i : ι, ‖(A *ᵥ v) i‖ ^ 2 ≤ ‖A‖ ^ 2 * ∑ i : ι, ‖v i‖ ^ 2 := by
  have hop : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (WithLp.toLp 2 v)‖ ≤
      ‖A‖ * ‖WithLp.toLp 2 v‖ := by
    rw [Matrix.cstar_norm_def]; exact (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_opNorm _
  have hsq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) A (WithLp.toLp 2 v)‖ ^ 2 ≤
      (‖A‖ * ‖WithLp.toLp 2 v‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hop 2
  rw [mul_pow, norm_toLp_sq_eq_sum, EuclideanSpace.norm_eq,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
  exact hsq

private lemma sum_sq_norm_one_kronecker_mulVec_le {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (M : Matrix β β ℂ) (w : α × β → ℂ) :
    ∑ p : α × β, ‖(((1 : Matrix α α ℂ) ⊗ₖ M) *ᵥ w) p‖ ^ 2 ≤
      ‖M‖ ^ 2 * ∑ p : α × β, ‖w p‖ ^ 2 := by
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hslice : ∀ j, (((1 : Matrix _ _ ℂ) ⊗ₖ M) *ᵥ w) (i, j) = (M *ᵥ fun k ↦ w (i, k)) j :=
    fun j ↦ by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply]
      rw [Finset.sum_eq_single i (fun _ _ hi ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [Ne.symm hi]) (by simp)]; simp
  simp_rw [hslice]; exact sum_sq_norm_mulVec_le M _

private lemma sum_sq_norm_kronecker_mulVec_le {ι₁ ι₂ : Type*} [Fintype ι₁] [DecidableEq ι₁]
    [Fintype ι₂] [DecidableEq ι₂] (A : Matrix ι₁ ι₁ ℂ) (B : Matrix ι₂ ι₂ ℂ)
    (v : ι₁ × ι₂ → ℂ) :
    ∑ p : ι₁ × ι₂, ‖((A ⊗ₖ B) *ᵥ v) p‖ ^ 2 ≤ ‖A‖ ^ 2 * ‖B‖ ^ 2 * ∑ p : ι₁ × ι₂, ‖v p‖ ^ 2 := by
  have hA1 : ∀ w : ι₁ × ι₂ → ℂ,
      ∑ p : ι₁ × ι₂, ‖((A ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) *ᵥ w) p‖ ^ 2 ≤
        ‖A‖ ^ 2 * ∑ p : ι₁ × ι₂, ‖w p‖ ^ 2 := fun w ↦ by
    have hsw := sum_sq_norm_one_kronecker_mulVec_le (α := ι₂) A (fun q ↦ w q.swap)
    rw [← (Equiv.prodComm ι₁ ι₂).sum_comp, ← (Equiv.prodComm ι₁ ι₂).sum_comp] at hsw
    have hL : ∀ p : ι₁ × ι₂, (((1 : Matrix ι₂ ι₂ ℂ) ⊗ₖ A) *ᵥ fun q ↦ w q.swap) p.swap =
        ((A ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) *ᵥ w) p := fun ⟨p₁, p₂⟩ ↦ by
      simp only [Matrix.mulVec, dotProduct, Matrix.kroneckerMap_apply]
      rw [← (Equiv.prodComm ι₁ ι₂).sum_comp]
      exact Finset.sum_congr rfl fun ⟨q₁, q₂⟩ _ ↦ by
        change (1 : Matrix ι₂ ι₂ ℂ) p₂ q₂ * A p₁ q₁ * w (q₁, q₂) =
          A p₁ q₁ * (1 : Matrix ι₂ ι₂ ℂ) p₂ q₂ * w (q₁, q₂); ring
    simpa only [Equiv.prodComm_apply, hL, Prod.swap_swap] using hsw
  rw [show A ⊗ₖ B = (A ⊗ₖ (1 : Matrix ι₂ ι₂ ℂ)) * ((1 : Matrix ι₁ ι₁ ℂ) ⊗ₖ B) by
      rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul],
    ← Matrix.mulVec_mulVec]
  exact le_trans (hA1 _) (by
    simpa [mul_assoc] using mul_le_mul_of_nonneg_left
      (sum_sq_norm_one_kronecker_mulVec_le B v) (sq_nonneg ‖A‖))

private lemma sum_sq_opToFoldedBip {d z : ℕ}
    (X : Matrix ((Fin z → Fin d) × (Fin z → Fin d)) ((Fin z → Fin d) × (Fin z → Fin d)) ℂ) :
    ∑ p, ‖opToFoldedBip X p‖ ^ 2 = ∑ p, ∑ q, ‖X p q‖ ^ 2 := by
  let e := Equiv.arrowProdEquivProdArrow (Fin z) (fun _ ↦ Fin d) (fun _ ↦ Fin d)
  let eBip : ((Fin z → FoldedSite d) × (Fin z → FoldedSite d)) ≃
      (((Fin z → Fin d) × (Fin z → Fin d)) × ((Fin z → Fin d) × (Fin z → Fin d))) :=
    (Equiv.prodCongr e e).trans
      ⟨fun r ↦ ((r.1.1, r.2.1), (r.1.2, r.2.2)), fun r ↦ ((r.1.1, r.2.1), (r.1.2, r.2.2)),
       fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← eBip.symm.sum_comp, Fintype.sum_prod_type]; rfl

/-- Every bipartite density matrix has vectorized Euclidean norm at most `1`. -/
theorem norm_toLp_opToFoldedBip_le_one {d z : ℕ}
    {σ : Matrix ((Fin z → Fin d) × (Fin z → Fin d)) ((Fin z → Fin d) × (Fin z → Fin d)) ℂ}
    (hσ : σ.IsDensityMatrix) : ‖WithLp.toLp 2 (opToFoldedBip σ)‖ ≤ 1 := by
  rw [← Real.sqrt_sq (norm_nonneg _), ← Real.sqrt_one, norm_toLp_sq_eq_sum, sum_sq_opToFoldedBip]
  exact Real.sqrt_le_sqrt (sum_sq_norm_le_one_of_isDensityMatrix hσ)

private lemma norm_bipartiteMap_le {d z : ℕ}
    (A B : Matrix (Fin z → FoldedSite d) (Fin z → FoldedSite d) ℂ)
    {σ : Matrix ((Fin z → Fin d) × (Fin z → Fin d)) ((Fin z → Fin d) × (Fin z → Fin d)) ℂ}
    (hσ : σ.IsDensityMatrix) : ‖bipartiteMap A B σ‖ ≤ ‖A‖ * ‖B‖ := by
  refine le_trans (l2OpNorm_le_sqrt_sum_sq _) ?_
  rw [← Real.sqrt_sq (mul_nonneg (norm_nonneg A) (norm_nonneg B))]
  refine Real.sqrt_le_sqrt ?_
  rw [← sum_sq_opToFoldedBip, opToFoldedBip_bipartiteMap, mul_pow]
  exact le_trans (sum_sq_norm_kronecker_mulVec_le A B _) (mul_le_of_le_one_right
    (mul_nonneg (sq_nonneg ‖A‖) (sq_nonneg ‖B‖))
    (sum_sq_opToFoldedBip σ ▸ sum_sq_norm_le_one_of_isDensityMatrix hσ))

/-- Operator-norm perturbation bound on the left factor of `bipartiteMap` acting on a density
matrix `σ`. -/
theorem norm_bipartiteMap_sub_le {d z : ℕ}
    (M₁ N₁ M₂ : Matrix (Fin z → FoldedSite d) (Fin z → FoldedSite d) ℂ)
    {σ : Matrix ((Fin z → Fin d) × (Fin z → Fin d)) ((Fin z → Fin d) × (Fin z → Fin d)) ℂ}
    (hσ : σ.IsDensityMatrix) :
    ‖bipartiteMap M₁ M₂ σ - bipartiteMap N₁ M₂ σ‖ ≤ ‖M₁ - N₁‖ * ‖M₂‖ := by
  have hsub : bipartiteMap M₁ M₂ σ - bipartiteMap N₁ M₂ σ = bipartiteMap (M₁ - N₁) M₂ σ := by
    ext p q
    simp only [Matrix.sub_apply, bipartiteMap_def, foldedToOpBip_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Matrix.kroneckerMap_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  exact hsub ▸ norm_bipartiteMap_le (M₁ - N₁) M₂ hσ

/-- Operator-norm perturbation bound on the right factor of `bipartiteMap` acting on a density
matrix `σ`. -/
theorem norm_bipartiteMap_sub_right_le {d z : ℕ}
    (M₁ M₂ N₂ : Matrix (Fin z → FoldedSite d) (Fin z → FoldedSite d) ℂ)
    {σ : Matrix ((Fin z → Fin d) × (Fin z → Fin d)) ((Fin z → Fin d) × (Fin z → Fin d)) ℂ}
    (hσ : σ.IsDensityMatrix) :
    ‖bipartiteMap M₁ M₂ σ - bipartiteMap M₁ N₂ σ‖ ≤ ‖M₁‖ * ‖M₂ - N₂‖ := by
  have hsub : bipartiteMap M₁ M₂ σ - bipartiteMap M₁ N₂ σ = bipartiteMap M₁ (M₂ - N₂) σ := by
    ext p q
    simp only [Matrix.sub_apply, bipartiteMap_def, foldedToOpBip_apply, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Matrix.kroneckerMap_apply, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  exact hsub ▸ norm_bipartiteMap_le M₁ (M₂ - N₂) hσ

private lemma inv_sqrt_pow_sq' (d z : ℕ) :
    ((((Real.sqrt d : ℝ) ^ z : ℝ) : ℂ)⁻¹) * ((((Real.sqrt d : ℝ) ^ z : ℝ) : ℂ)⁻¹) =
      ((d : ℂ) ^ z)⁻¹ := by
  have hsq : ((Real.sqrt d : ℝ) ^ z) ^ 2 = (d : ℝ) ^ z := by
    rw [← pow_mul, mul_comm z 2, pow_mul, Real.sq_sqrt (Nat.cast_nonneg d)]
  rw [← mul_inv, ← sq, ← Complex.ofReal_pow, hsq, Complex.ofReal_pow, Complex.ofReal_natCast]

/-- Replacing a trace-preserving left factor `M₁` by `bulletProj d z` factorizes the bipartite
output into the maximally mixed left state tensored with the right marginal `Y`. -/
theorem bipartiteMap_bulletProj_left {d z : ℕ}
    {M₁ M₂ : Matrix (Fin z → FoldedSite d) (Fin z → FoldedSite d) ℂ}
    {σ : Matrix ((Fin z → Fin d) × (Fin z → Fin d)) ((Fin z → Fin d) × (Fin z → Fin d)) ℂ}
    {Y : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ}
    (hY : Matrix.partialTraceLeft (bipartiteMap M₁ M₂ σ) = Y)
    (hM₁ : bulletTensorVec d z ᵥ* M₁ = bulletTensorVec d z) :
    bipartiteMap (bulletProj d z) M₂ σ =
      (((d : ℝ) ^ z)⁻¹ • (1 : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ)) ⊗ₖ Y := by
  let e := Equiv.arrowProdEquivProdArrow (Fin z) (fun _ ↦ Fin d) (fun _ ↦ Fin d)
  have hY_fold : ∀ ρ₂ : Fin z → FoldedSite d,
      opToFolded Y ρ₂ = ∑ τ₁ : Fin z → FoldedSite d, ∑ τ₂ : Fin z → FoldedSite d,
        bulletTensorVec d z τ₁ * M₂ ρ₂ τ₂ * opToFoldedBip σ (τ₁, τ₂) := fun ρ₂ ↦ by
    rw [← hY, opToFolded_apply, Matrix.partialTraceLeft_apply]
    have htr : (∑ r : Fin z → Fin d,
          bipartiteMap M₁ M₂ σ (r, fun a ↦ (ρ₂ a).1) (r, fun a ↦ (ρ₂ a).2)) =
        ∑ ρ₁, bulletTensorVec d z ρ₁ * opToFoldedBip (bipartiteMap M₁ M₂ σ) (ρ₁, ρ₂) := by
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r₁ _ ↦ ?_
      rw [Finset.sum_eq_single r₁ (fun r₂ _ hr ↦ by
        obtain ⟨a₀, ha₀⟩ := Function.ne_iff.mp (Ne.symm hr)
        rw [bulletTensorVec_apply,
          Finset.prod_eq_zero (Finset.mem_univ a₀) (by simp [e, bulletVec_apply, ha₀]), zero_mul])
        (by simp)]
      rw [bulletTensorVec_apply, Finset.prod_eq_one fun _ _ ↦ by simp [e, bulletVec_apply],
        one_mul]; rfl
    rw [htr]
    simp only [opToFoldedBip_bipartiteMap, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, Finset.mul_sum]
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
    have hstep := congr_fun hM₁ τ₁; simp only [Matrix.vecMul, dotProduct] at hstep
    rw [← hstep, Finset.sum_mul, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hfold : opToFoldedBip (bipartiteMap (bulletProj d z) M₂ σ) =
      opToFoldedBip ((((d : ℝ) ^ z)⁻¹ • (1 : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ)) ⊗ₖ Y) := by
    ext ⟨ρ₁, ρ₂⟩; rw [opToFoldedBip_bipartiteMap]
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
      bulletProj_apply, opToFoldedBip_apply, Matrix.smul_apply, RCLike.real_smul_eq_coe_mul]
    have h1 : (1 : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ)
        (fun a ↦ (ρ₁ a).1) (fun a ↦ (ρ₁ a).2) = bulletTensorVec d z ρ₁ := by
      simpa [opToFolded_apply] using congr_fun (opToFolded_one d z) ρ₁
    rw [h1, show RCLike.ofReal (K := ℂ) ((d : ℝ) ^ z)⁻¹ = ((d : ℂ) ^ z)⁻¹ by simp,
      show Y (fun a ↦ (ρ₂ a).1) (fun a ↦ (ρ₂ a).2) = opToFolded Y ρ₂ from
        (opToFolded_apply Y ρ₂).symm, hY_fold ρ₂, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ₁ _ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun τ₂ _ ↦ ?_
    rw [inv_sqrt_pow_sq', opToFoldedBip_apply]; ring
  simpa only [foldedToOpBip_opToFoldedBip] using congr_arg foldedToOpBip hfold

/-- Replacing a trace-preserving right factor `M₂` by `bulletProj d z` factorizes the bipartite
output into the left marginal `Y` tensored with the maximally mixed right state. -/
theorem bipartiteMap_bulletProj_right {d z : ℕ}
    {M₁ M₂ : Matrix (Fin z → FoldedSite d) (Fin z → FoldedSite d) ℂ}
    {σ : Matrix ((Fin z → Fin d) × (Fin z → Fin d)) ((Fin z → Fin d) × (Fin z → Fin d)) ℂ}
    {Y : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ}
    (hY : Matrix.partialTraceRight (bipartiteMap M₁ M₂ σ) = Y)
    (hM₂ : bulletTensorVec d z ᵥ* M₂ = bulletTensorVec d z) :
    bipartiteMap M₁ (bulletProj d z) σ =
      Y ⊗ₖ (((d : ℝ) ^ z)⁻¹ • (1 : Matrix (Fin z → Fin d) (Fin z → Fin d) ℂ)) := by
  let σ' := σ.submatrix Prod.swap Prod.swap
  have hswap : ∀ A B, (bipartiteMap B A σ').submatrix Prod.swap Prod.swap = bipartiteMap A B σ :=
    fun A B ↦ by
      ext ⟨p₁, p₂⟩ ⟨q₁, q₂⟩
      simp only [Matrix.submatrix_apply, bipartiteMap_def, foldedToOpBip_apply, Matrix.mulVec,
        dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply, opToFoldedBip_apply, σ',
        Prod.swap_prod_mk]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring
  have hY' : Matrix.partialTraceLeft (bipartiteMap M₂ M₁ σ') = Y := by
    rw [← hY]; ext i j
    simp only [Matrix.partialTraceLeft_apply, Matrix.partialTraceRight_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simpa [Matrix.submatrix_apply] using congr_fun (congr_fun (hswap M₁ M₂) (i, k)) (j, k)
  rw [← hswap M₁ (bulletProj d z), bipartiteMap_bulletProj_left hY' hM₂]
  ext p q; simp [Matrix.kroneckerMap_apply, mul_comm]

/-! ### 4. Bell-Pair Charge Distribution, Mutual Information, and Dephased Target Entropy -/

/-- Joint probability $c_{\alpha,\beta} = \mathrm{tr}((\Pi^{\mathrm{L}}_\alpha \otimes
\Pi^{\mathrm{R}}_\beta) |\psi_0\rangle\langle \psi_0|) = \mathrm{Re}\,\mathrm{tr}
(\Pi^{\mathrm{L}}_\alpha (\Pi^{\mathrm{R}}_\beta)^{\mathsf{T}}) / d$ of measuring soliton
charges $(\alpha, \beta)$ on a Bell pair (Appendix B, Eq. (45)). -/
noncomputable def bellChargeJointProb {d mL mR : ℕ}
    (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ) (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ)
    (α : Fin mL) (β : Fin mR) : ℝ :=
  chargeJointProb PL (fun b ↦ (PR b)ᵀ) α β
theorem bellChargeJointProb_def {d mL mR : ℕ}
    (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ) (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ)
    (α : Fin mL) (β : Fin mR) :
    bellChargeJointProb PL PR α β = chargeJointProb PL (fun b ↦ (PR b)ᵀ) α β := by rfl

/-- Classical mutual information $I_{\mathrm{L}:\mathrm{R}}$ of the Bell-pair charge distribution
`bellChargeJointProb PL PR` (Appendix B, Eq. (48)). -/
noncomputable def bellChargeMutualInfo {d mL mR : ℕ}
    (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ) (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  chargeMutualInfo PL (fun b ↦ (PR b)ᵀ)
theorem bellChargeMutualInfo_def {d mL mR : ℕ}
    (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ) (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ) :
    bellChargeMutualInfo PL PR = chargeMutualInfo PL (fun b ↦ (PR b)ᵀ) := by rfl

/-- Entrywise transposition preserves completeness and orthogonality of a Hermitian projector
set. -/
theorem isCompleteProjSet_transpose {d m : ℕ} {P : Fin m → Matrix (Fin d) (Fin d) ℂ}
    (hP : IsCompleteProjSet P) : IsCompleteProjSet (fun b ↦ (P b)ᵀ) where
  isHermitian b := by
    change ((P b)ᵀ)ᴴ = (P b)ᵀ; ext i j
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using
      congr_fun (congr_fun (hP.isHermitian b).eq j) i
  mul_self b := by rw [← Matrix.transpose_mul, hP.mul_self b]
  mul_eq_zero_of_ne {a b} hab := by
    rw [← Matrix.transpose_mul, hP.mul_eq_zero_of_ne hab.symm, Matrix.transpose_zero]
  sum_eq_one := by rw [← Matrix.transpose_sum, hP.sum_eq_one, Matrix.transpose_one]

@[simp] theorem chargeDim_transpose {d m : ℕ} (P : Fin m → Matrix (Fin d) (Fin d) ℂ) (b : Fin m) :
    chargeDim (fun k ↦ (P k)ᵀ) b = chargeDim P b := by simp [chargeDim_def]

@[simp] theorem chargeMarginal_transpose {d m : ℕ} (P : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (b : Fin m) : chargeMarginal (fun k ↦ (P k)ᵀ) b = chargeMarginal P b := by
  simp [chargeMarginal_def]

/-- When all right-moving projectors are symmetric (`(PR β)ᵀ = PR β`), `bellChargeMutualInfo`
coincides with `chargeMutualInfo`. -/
theorem bellChargeMutualInfo_eq_chargeMutualInfo_of_transpose_eq {d mL mR : ℕ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hPR : ∀ β : Fin mR, (PR β)ᵀ = PR β) :
    bellChargeMutualInfo PL PR = chargeMutualInfo PL PR := by
  simp only [bellChargeMutualInfo_def, hPR]

/-- Exact Bell-pair expectation value of the charge projector `PL α ⊗ₖ PR β`. -/
theorem bellChargeJointProb_eq_trace_bellPair {d mL mR : ℕ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hL : IsCompleteProjSet PL) (hR : IsCompleteProjSet PR) (α : Fin mL) (β : Fin mR) :
    ((PL α ⊗ₖ PR β) * bellPairState d).trace = (bellChargeJointProb PL PR α β : ℂ) := by
  have htr : ((PL α ⊗ₖ PR β) * bellPairState d).trace =
      (d : ℂ)⁻¹ * (PL α * (PR β)ᵀ).trace := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kroneckerMap_apply, bellPairState_eq_ite, Matrix.transpose_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_eq_single i₁
      (fun _ _ hi₂ ↦ Finset.sum_eq_zero fun _ _ ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [Ne.symm hi₂]) (by simp)]
    refine Finset.sum_congr rfl fun j₁ _ ↦ ?_
    rw [Finset.sum_eq_single j₁ (fun _ _ hj₂ ↦ by simp [Ne.symm hj₂]) (by simp)]; simp; ring
  have hpsd : ((PL α)ᴴ * (PR β)ᵀ * PL α).PosSemidef := by
    simpa [Matrix.mul_assoc] using
      ((isCompleteProjSet_transpose hR).posSemidef β).conjTranspose_mul_mul_same (PL α)
  have htr_eq : (PL α * (PR β)ᵀ).trace = ((PL α)ᴴ * (PR β)ᵀ * PL α).trace := by
    rw [(hL.isHermitian α).eq, Matrix.trace_mul_comm (PL α * (PR β)ᵀ) (PL α), ← Matrix.mul_assoc,
      hL.mul_self α]
  have him : ((PL α * (PR β)ᵀ).trace).im = 0 := by
    rw [htr_eq]; exact (Complex.le_def.mp hpsd.trace_nonneg).2.symm
  have hreal : (PL α * (PR β)ᵀ).trace = ((RCLike.re (PL α * (PR β)ᵀ).trace : ℝ) : ℂ) :=
    Complex.ext (by simp) (by simpa using him)
  rw [htr, hreal, bellChargeJointProb_def, chargeJointProb_def, Complex.ofReal_div,
    Complex.ofReal_natCast, div_eq_inv_mul]

theorem bellChargeJointProb_nonneg {d mL mR : ℕ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hL : IsCompleteProjSet PL) (hR : IsCompleteProjSet PR) (α : Fin mL) (β : Fin mR) :
    0 ≤ bellChargeJointProb PL PR α β :=
  chargeJointProb_nonneg hL (isCompleteProjSet_transpose hR) α β

theorem sum_bellChargeJointProb_right {d mL mR : ℕ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hR : IsCompleteProjSet PR) (α : Fin mL) :
    ∑ β : Fin mR, bellChargeJointProb PL PR α β = chargeMarginal PL α :=
  sum_chargeJointProb_right (isCompleteProjSet_transpose hR) α

theorem sum_bellChargeJointProb_left {d mL mR : ℕ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hL : IsCompleteProjSet PL) (β : Fin mR) :
    ∑ α : Fin mL, bellChargeJointProb PL PR α β = chargeMarginal PR β := by
  simpa only [bellChargeJointProb_def, chargeMarginal_transpose] using
    sum_chargeJointProb_left hL (PR := fun b ↦ (PR b)ᵀ) β

/-- Charge-dephased two-qudit Bell pair state $\rho_{\mathrm{deph}}$ (Appendix B, Eq. (46)). -/
noncomputable def dephasedPairState {d mL mR : ℕ}
    (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ) (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
  ∑ α : Fin mL, ∑ β : Fin mR,
    (if chargeDim PL α = 0 ∨ chargeDim PR β = 0 then (0 : ℝ)
     else bellChargeJointProb PL PR α β / (chargeDim PL α * chargeDim PR β)) •
      (PL α ⊗ₖ PR β)
theorem dephasedPairState_def {d mL mR : ℕ}
    (PL : Fin mL → Matrix (Fin d) (Fin d) ℂ) (PR : Fin mR → Matrix (Fin d) (Fin d) ℂ) :
    dephasedPairState PL PR = ∑ α : Fin mL, ∑ β : Fin mR,
      (if chargeDim PL α = 0 ∨ chargeDim PR β = 0 then (0 : ℝ)
       else bellChargeJointProb PL PR α β / (chargeDim PL α * chargeDim PR β)) •
        (PL α ⊗ₖ PR β) := by rfl

/-- Kronecker products of two complete orthogonal projector sets form a
`Matrix.IsCompleteOrthProjFamily`. -/
theorem isCompleteOrthProjFamily_kronecker {d mL mR : ℕ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hL : IsCompleteProjSet PL) (hR : IsCompleteProjSet PR) :
    Matrix.IsCompleteOrthProjFamily
      (fun ab : Fin mL × Fin mR ↦ PL ab.1 ⊗ₖ PR ab.2) where
  isHermitian ab := by
    change (PL ab.1 ⊗ₖ PR ab.2)ᴴ = _
    rw [Matrix.conjTranspose_kronecker, (hL.isHermitian ab.1).eq, (hR.isHermitian ab.2).eq]
  mul_self ab := by rw [← Matrix.mul_kronecker_mul, hL.mul_self ab.1, hR.mul_self ab.2]
  mul_eq_zero_of_ne {ab₁ ab₂} hne := by
    rw [← Matrix.mul_kronecker_mul]
    by_cases h1 : ab₁.1 = ab₂.1
    · rw [hR.mul_eq_zero_of_ne (fun h2 ↦ hne (Prod.ext h1 h2)), Matrix.kronecker_zero]
    · rw [hL.mul_eq_zero_of_ne h1, Matrix.zero_kronecker]
  sum_eq_one := by
    rw [Fintype.sum_prod_type]; ext p q
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    have h1 := congr_fun (congr_fun hL.sum_eq_one p.1) q.1
    have h2 := congr_fun (congr_fun hR.sum_eq_one p.2) q.2
    simp only [Matrix.sum_apply, Matrix.one_apply] at h1 h2
    rw [h1, h2]; rcases p with ⟨p₁, p₂⟩; rcases q with ⟨q₁, q₂⟩
    by_cases hp1 : p₁ = q₁ <;> by_cases hp2 : p₂ = q₂ <;> simp [hp1, hp2]

private lemma IsCompleteProjSet.toOrthProjFamily {d m : ℕ}
    {P : Fin m → Matrix (Fin d) (Fin d) ℂ} (hP : IsCompleteProjSet P) :
    Matrix.IsCompleteOrthProjFamily P :=
  ⟨hP.isHermitian, hP.mul_self, hP.mul_eq_zero_of_ne, hP.sum_eq_one⟩

/-- Block dephasing `bellPairState d` in the product charge basis `PL α ⊗ₖ PR β` equals
`dephasedPairState PL PR`. -/
theorem dephasedPairState_eq_blockDephase {d mL mR : ℕ}
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hL : IsCompleteProjSet PL) (hR : IsCompleteProjSet PR) :
    Matrix.blockDephase (fun ab : Fin mL × Fin mR ↦ PL ab.1 ⊗ₖ PR ab.2) (bellPairState d) =
      dephasedPairState PL PR := by
  rw [Matrix.blockDephase_def, Fintype.sum_prod_type, dephasedPairState_def]
  refine Finset.sum_congr rfl fun α _ ↦ Finset.sum_congr rfl fun β _ ↦ ?_
  dsimp only
  have htr : (PL α ⊗ₖ PR β).trace = ((chargeDim PL α * chargeDim PR β : ℝ) : ℂ) := by
    rw [Matrix.trace_kronecker, hL.toOrthProjFamily.trace_eq_ofReal_re α,
      hR.toOrthProjFamily.trace_eq_ofReal_re β, chargeDim_def, chargeDim_def, Complex.ofReal_mul]
  have hzero : (PL α ⊗ₖ PR β).trace = 0 ↔ chargeDim PL α = 0 ∨ chargeDim PR β = 0 := by
    rw [htr, Complex.ofReal_eq_zero, mul_eq_zero]
  by_cases h0 : chargeDim PL α = 0 ∨ chargeDim PR β = 0
  · simp [hzero.mpr h0, h0]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd (hzero.mp h) h0,
      ite_eq_right_iff.mpr fun h ↦ absurd h h0, htr,
      bellChargeJointProb_eq_trace_bellPair hL hR α β, ← Complex.ofReal_inv,
      ← Complex.ofReal_mul, ← div_eq_inv_mul]
    ext p q; simp [RCLike.real_smul_eq_coe_mul]

/-- `dephasedPairState PL PR` is a valid density matrix whenever `1 ≤ d` and `PL`, `PR` are
complete orthogonal projector sets. -/
theorem isDensityMatrix_dephasedPairState {d mL mR : ℕ} (hd : 1 ≤ d)
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hL : IsCompleteProjSet PL) (hR : IsCompleteProjSet PR) :
    (dephasedPairState PL PR).IsDensityMatrix := by
  have hQ := isCompleteOrthProjFamily_kronecker hL hR
  have hbell := isDensityMatrix_bellPairState hd
  rw [← dephasedPairState_eq_blockDephase hL hR]
  exact Matrix.isDensityMatrix_iff.mpr
    ⟨hQ.posSemidef_blockDephase hbell.posSemidef, (hQ.trace_blockDephase _).trans hbell.trace⟩

private lemma sum_chargeMarginal_mul_log_chargeDim {d m : ℕ} (hd : 1 ≤ d)
    {P : Fin m → Matrix (Fin d) (Fin d) ℂ} (hP : IsCompleteProjSet P) :
    (∑ α : Fin m, chargeMarginal P α * Real.log (chargeDim P α)) =
      (∑ α : Fin m, chargeMarginal P α * Real.log (chargeMarginal P α)) + Real.log d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_marg : ∑ α : Fin m, chargeMarginal P α = 1 := by
    simp only [chargeMarginal_def, chargeDim_def, ← Finset.sum_div, ← map_sum, ← Matrix.trace_sum,
      hP.sum_eq_one, Matrix.trace_one, Fintype.card_fin]
    simp [div_self hd_pos.ne']
  have hterm : ∀ α : Fin m,
      chargeMarginal P α * Real.log (chargeDim P α) =
        chargeMarginal P α * Real.log (chargeMarginal P α) + chargeMarginal P α * Real.log d :=
    fun α ↦ by
      by_cases h0 : chargeDim P α = 0
      · simp [chargeMarginal_def, h0]
      · rw [chargeMarginal_def, Real.log_div h0 hd_pos.ne']; ring
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, hsum_marg, one_mul]

/-- **Appendix B, Eqs. (46)–(48)**: the exact von Neumann entropy of `dephasedPairState PL PR`
equals `2 * Real.log d - bellChargeMutualInfo PL PR`. -/
theorem vonNeumannEntropy_dephasedPairState {d mL mR : ℕ} (hd : 1 ≤ d)
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hL : IsCompleteProjSet PL) (hR : IsCompleteProjSet PR) :
    (dephasedPairState PL PR).vonNeumannEntropy =
      2 * Real.log d - bellChargeMutualInfo PL PR := by
  let Q : Fin mL × Fin mR → Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ :=
    fun ab ↦ PL ab.1 ⊗ₖ PR ab.2
  have hQ : Matrix.IsCompleteOrthProjFamily Q := isCompleteOrthProjFamily_kronecker hL hR
  rw [← dephasedPairState_eq_blockDephase hL hR,
    hQ.vonNeumannEntropy_blockDephase (isDensityMatrix_bellPairState hd).posSemidef,
    Fintype.sum_prod_type]
  have hterm : ∀ (α : Fin mL) (β : Fin mR),
      (if Q (α, β) = 0 then (0 : ℝ)
       else RCLike.re (Q (α, β) * bellPairState d).trace *
         (Real.log (RCLike.re (Q (α, β)).trace) -
           Real.log (RCLike.re (Q (α, β) * bellPairState d).trace))) =
      bellChargeJointProb PL PR α β * Real.log (chargeDim PL α) +
        bellChargeJointProb PL PR α β * Real.log (chargeDim PR β) -
        bellChargeJointProb PL PR α β * Real.log (bellChargeJointProb PL PR α β) := fun α β ↦ by
    have hc : RCLike.re (Q (α, β) * bellPairState d).trace = bellChargeJointProb PL PR α β := by
      change RCLike.re ((PL α ⊗ₖ PR β) * bellPairState d).trace = _
      rw [bellChargeJointProb_eq_trace_bellPair hL hR α β, RCLike.re_to_complex, Complex.ofReal_re]
    have htr : RCLike.re (Q (α, β)).trace = chargeDim PL α * chargeDim PR β := by
      change RCLike.re (PL α ⊗ₖ PR β).trace = _
      rw [Matrix.trace_kronecker, hL.toOrthProjFamily.trace_eq_ofReal_re α,
        hR.toOrthProjFamily.trace_eq_ofReal_re β, ← Complex.ofReal_mul, RCLike.re_to_complex,
        Complex.ofReal_re, chargeDim_def, chargeDim_def]
    by_cases h0 : Q (α, β) = 0
    · simp [h0, show bellChargeJointProb PL PR α β = 0 by
        rw [← hc, h0, Matrix.zero_mul, Matrix.trace_zero, map_zero]]
    · have hne : chargeDim PL α * chargeDim PR β ≠ 0 := by
        rw [← htr]; exact mt (hQ.re_trace_eq_zero_iff (α, β)).mp h0
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h h0, hc, htr,
        Real.log_mul (left_ne_zero_of_mul hne) (right_ne_zero_of_mul hne)]; ring
  simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h1 : (∑ α : Fin mL, ∑ β : Fin mR,
      bellChargeJointProb PL PR α β * Real.log (chargeDim PL α)) =
      (∑ α : Fin mL, chargeMarginal PL α * Real.log (chargeMarginal PL α)) + Real.log d := by
    simp_rw [← Finset.sum_mul, sum_bellChargeJointProb_right hR]
    exact sum_chargeMarginal_mul_log_chargeDim hd hL
  have h2 : (∑ α : Fin mL, ∑ β : Fin mR,
      bellChargeJointProb PL PR α β * Real.log (chargeDim PR β)) =
      (∑ β : Fin mR, chargeMarginal PR β * Real.log (chargeMarginal PR β)) + Real.log d := by
    rw [Finset.sum_comm]; simp_rw [← Finset.sum_mul, sum_bellChargeJointProb_left hL]
    exact sum_chargeMarginal_mul_log_chargeDim hd hR
  rw [h1, h2, bellChargeMutualInfo_def, chargeMutualInfo_def]
  simp only [bellChargeJointProb_def, chargeMarginal_transpose]; ring

/-- Nonnegativity of the Bell-pair charge mutual information `bellChargeMutualInfo PL PR`. -/
theorem bellChargeMutualInfo_nonneg {d mL mR : ℕ} (hd : 1 ≤ d)
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hL : IsCompleteProjSet PL) (hR : IsCompleteProjSet PR) :
    0 ≤ bellChargeMutualInfo PL PR := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdens := isDensityMatrix_dephasedPairState hd hL hR
  have hle := hdens.posSemidef.vonNeumannEntropy_le_log_card hdens.trace
  rw [vonNeumannEntropy_dephasedPairState hd hL hR, Fintype.card_prod, Fintype.card_fin,
    Nat.cast_mul, Real.log_mul hd_pos.ne' hd_pos.ne'] at hle
  linarith

private lemma isDensityMatrix_inv_smul_one {d : ℕ} (hd : 1 ≤ d) :
    ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)).IsDensityMatrix := by
  refine Matrix.isDensityMatrix_iff.mpr
    ⟨Matrix.PosSemidef.one.smul (inv_nonneg.mpr (Nat.cast_nonneg d)), ?_⟩
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, RCLike.real_smul_eq_coe_mul,
    ofReal_inv_nat_mul_nat hd]

private lemma vonNeumannEntropy_inv_smul_one {d : ℕ} (hd : 1 ≤ d) :
    ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)).vonNeumannEntropy = Real.log d := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [Matrix.isHermitian_one.vonNeumannEntropy_smul, Matrix.vonNeumannEntropy_one, mul_zero,
    zero_add, Real.negMulLog, Real.log_inv, Matrix.trace_one, Fintype.card_fin]
  simp only [RCLike.re_to_complex, Complex.natCast_re]; field_simp [hd_pos.ne']

/-- Exact von Neumann entropy of the dephased target product state with `4 * l - 2 * k` maximally
mixed qudits and `k` dephased Bell pairs (Appendix B, Eq. (48)). -/
theorem vonNeumannEntropy_dephasedTarget {d mL mR : ℕ} (hd : 1 ≤ d)
    {PL : Fin mL → Matrix (Fin d) (Fin d) ℂ} {PR : Fin mR → Matrix (Fin d) (Fin d) ℂ}
    (hL : IsCompleteProjSet PL) (hR : IsCompleteProjSet PR) {l k : ℕ} (hk : k ≤ 2 * l) :
    ((Matrix.piKronecker fun _ : Fin (4 * l - 2 * k) ↦
        (d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)) ⊗ₖ
      (Matrix.piKronecker fun _ : Fin k ↦ dephasedPairState PL PR)).vonNeumannEntropy =
      4 * (l : ℝ) * Real.log d - (k : ℝ) * bellChargeMutualInfo PL PR := by
  have h1 : ∀ _ : Fin (4 * l - 2 * k),
      ((d : ℝ)⁻¹ • (1 : Matrix (Fin d) (Fin d) ℂ)).IsDensityMatrix := fun _ ↦
    isDensityMatrix_inv_smul_one hd
  have h2 : ∀ _ : Fin k, (dephasedPairState PL PR).IsDensityMatrix := fun _ ↦
    isDensityMatrix_dephasedPairState hd hL hR
  rw [vonNeumannEntropy_kronecker_of_isDensityMatrix (isDensityMatrix_piKronecker h1)
      (isDensityMatrix_piKronecker h2),
    vonNeumannEntropy_piKronecker_of_isDensityMatrix h1,
    vonNeumannEntropy_piKronecker_of_isDensityMatrix h2]
  simp only [vonNeumannEntropy_inv_smul_one hd, vonNeumannEntropy_dephasedPairState hd hL hR,
    Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
  rw [Nat.cast_sub (by omega : 2 * k ≤ 4 * l), Nat.cast_mul, Nat.cast_mul]
  push_cast; ring

end Papers.arxiv_2408_16750
