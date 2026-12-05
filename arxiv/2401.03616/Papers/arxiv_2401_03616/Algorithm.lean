module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunou Lee, Ojas Parekh, "An improved
   Quantum Max Cut approximation via matching", arXiv:2401.03616,
   https://arxiv.org/abs/2401.03616. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Verifier
public import Papers.arxiv_2401_03616.Defs
public import Papers.arxiv_2401_03616.GaussianRounding
public import Papers.arxiv_2401_03616.MatchingPolytope
public import Papers.arxiv_2401_03616.Monogamy
import CslibFrontier.Computability.Complexity.Classes.BQP.Classical
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Bool
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Algorithm 1, Main `0.595` Approximation Theorem, Bipartite `0.606` Bound, and Definition 2

Formalization of Algorithm 1, the main `0.595`-approximation theorem, the `0.606` bipartite graph
remark, and Definition 2 (quantum/classical optimization algorithms `(P, V)`) from Eunou Lee and
Ojas Parekh, *An improved Quantum Max Cut approximation via Maximum Matching*
(`arXiv:2401.03616`, `main.tex:121-131`, `main.tex:200-217`, `main.tex:362-432`).

## Main definitions

* `Papers.arxiv_2401_03616.blochState` and `Papers.arxiv_2401_03616.productDensityMatrix`:
  single-qubit Bloch states `(I + u_1 X + u_2 Y + u_3 Z) / 2` and their `n`-qubit tensor product
  `ρ₁` (`main.tex:209`).
* `Papers.arxiv_2401_03616.step1ProductState`: the rounded product state `ρ₁(R)` obtained by
  3D Gaussian rounding of the level-2 Lasserre Gharibian–Parekh vectors (`main.tex:203-210`).
* `Papers.arxiv_2401_03616.matchingDensityMatrix`: the matching state `ρ₂` placing the 2-qubit
  singlet `|ψ⁻⟩⟨ψ⁻| = (I - X⊗X - Y⊗Y - Z⊗Z) / 4` on each matched edge `e ∈ M` and the maximally
  mixed state `I / 2` on each unmatched qubit (`main.tex:211-215`).
* `Papers.arxiv_2401_03616.algorithmOutputState`: Step 3 of Algorithm 1 selecting whichever of
  `ρ₁(R)` and `ρ₂(M)` has greater QMC energy (`main.tex:216`).
* `Papers.arxiv_2401_03616.AlgorithmMode` and
  `Papers.arxiv_2401_03616.QuantumOptMaximizes`: Definition 2 (`main.tex:121-131`) for `cc`-,
  `qc`-, `cq`-, and `qq`-optimization algorithms on `Cslib.Quantum.UniformVerifierFamily`.

## Main results

* `Papers.arxiv_2401_03616.isDensityMatrix_productDensityMatrix` and
  `Papers.arxiv_2401_03616.expected_qmcEnergy_step1ProductState`: validity of `ρ₁(R)` and exact
  expected QMC energy `∑ w_e (1 - f_3(v_i · v_j)) / 4` (`\eqref{eq:energy_prod}`).
* `Papers.arxiv_2401_03616.isDensityMatrix_matchingDensityMatrix`,
  `Papers.arxiv_2401_03616.matchingDensityMatrix_eq_noncommProd`, and
  `Papers.arxiv_2401_03616.qmcEnergy_matchingDensityMatrix_ge`: validity, product formula
  (`main.tex:214`), and matching energy bound `\eqref{eq:energy_matching}`.
* `Papers.arxiv_2401_03616.main_theorem_sdp`, `Papers.arxiv_2401_03616.main_theorem`, and
  `Papers.arxiv_2401_03616.exists_densityMatrix_approx_595`: Algorithm 1 achieves a
  `0.595`-approximation for Quantum Max Cut on every weighted graph (`main.tex:362-428`).
* `Papers.arxiv_2401_03616.bipartite_approx_ratio_sdp` and
  `Papers.arxiv_2401_03616.bipartite_approx_ratio`: Algorithm 1 achieves a `0.606`-approximation
  on every weighted bipartite graph (`main.tex:430-432`).
* `Papers.arxiv_2401_03616.main_theorem_nonvacuity` and
  `Papers.arxiv_2401_03616.bipartite_approx_ratio_nonvacuity`: unconditional non-degenerate
  joint-hypothesis witnesses on `K_3` and `K_2`.
-/

public section

namespace Papers.arxiv_2401_03616

open scoped BigOperators RealInnerProductSpace ComplexOrder
open Finset Matrix MeasureTheory ProbabilityTheory

/-! ### Step 1: Product state `ρ₁` and expected QMC energy (`main.tex:203-210`, `373-387`) -/

section ProductState

/-- Single-qubit Bloch state `(I + u_0 X + u_1 Y + u_2 Z) / 2` (`main.tex:209`). -/
noncomputable def blochState (u : Fin 3 → ℝ) : Matrix Bool Bool ℂ :=
  (1 / 2 : ℂ) • (1 + (u 0 : ℂ) • Cslib.Quantum.pauliX +
    (u 1 : ℂ) • pauliY + (u 2 : ℂ) • Cslib.Quantum.pauliZ)

theorem blochState_apply (u : Fin 3 → ℝ) (a b : Bool) :
    blochState u a b =
      (1 / 2 : ℂ) * ((1 : Matrix Bool Bool ℂ) a b + (u 0 : ℂ) * Cslib.Quantum.pauliX a b +
        (u 1 : ℂ) * pauliY a b + (u 2 : ℂ) * Cslib.Quantum.pauliZ a b) := by
  simp [blochState]

theorem blochState_isHermitian (u : Fin 3 → ℝ) : (blochState u).IsHermitian := by
  ext a b
  cases a <;> cases b <;>
    simp [Matrix.conjTranspose_apply, blochState_apply, Cslib.Quantum.pauliX_apply,
      Cslib.Quantum.pauliZ_apply, pauliY_apply]

theorem trace_blochState (u : Fin 3 → ℝ) : (blochState u).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_bool, blochState_apply,
    Matrix.one_apply_eq, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply, pauliY_apply,
    Bool.not_true, Bool.not_false, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true]
  ring

theorem posSemidef_blochState {u : Fin 3 → ℝ} (hu : ∑ r : Fin 3, u r ^ 2 ≤ 1) :
    (blochState u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨blochState_isHermitian u, fun x ↦ ?_⟩
  rw [Complex.le_def]
  have hnorm : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 ≤ 1 := by
    simpa [Fin.sum_univ_three] using hu
  set a := x false
  set b := x true
  have hform : star x ⬝ᵥ (blochState u).mulVec x =
      ((1 / 2 : ℝ) * ((1 + u 2) * (a.re ^ 2 + a.im ^ 2) + (1 - u 2) * (b.re ^ 2 + b.im ^ 2) +
        2 * u 0 * (a.re * b.re + a.im * b.im) + 2 * u 1 * (a.re * b.im - a.im * b.re)) : ℝ) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_bool, Pi.star_apply, blochState_apply,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : true ≠ false),
      Matrix.one_apply_ne Bool.false_ne_true, Cslib.Quantum.pauliX_apply,
      Cslib.Quantum.pauliZ_apply, pauliY_apply, Bool.not_true, Bool.not_false,
      Bool.true_eq_false, Bool.false_eq_true, ↓reduceIte, Complex.star_def, a, b]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im, pow_two] <;> ring
  rw [hform, Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re, Complex.zero_im]
  refine ⟨?_, rfl⟩
  have h1 : 0 ≤ 1 + u 2 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have h2 : 0 ≤ 1 - u 2 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  by_cases hp : 1 + u 2 = 0
  · have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    rw [hp, hu0, hu1]
    nlinarith [sq_nonneg b.re, sq_nonneg b.im]
  · have hpos : 0 < 1 + u 2 := lt_of_le_of_ne h1 (Ne.symm hp)
    have hid : (1 + u 2) * ((1 + u 2) * (a.re ^ 2 + a.im ^ 2) +
          (1 - u 2) * (b.re ^ 2 + b.im ^ 2) +
          2 * u 0 * (a.re * b.re + a.im * b.im) +
          2 * u 1 * (a.re * b.im - a.im * b.re)) =
        ((1 + u 2) * a.re + u 0 * b.re + u 1 * b.im) ^ 2 +
        ((1 + u 2) * a.im + u 0 * b.im - u 1 * b.re) ^ 2 +
        (1 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)) * (b.re ^ 2 + b.im ^ 2) := by ring
    have hnn : 0 ≤ (1 + u 2) * ((1 + u 2) * (a.re ^ 2 + a.im ^ 2) +
        (1 - u 2) * (b.re ^ 2 + b.im ^ 2) +
        2 * u 0 * (a.re * b.re + a.im * b.im) +
        2 * u 1 * (a.re * b.im - a.im * b.re)) := by
      rw [hid]
      have hsq : 0 ≤ (1 - (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2)) * (b.re ^ 2 + b.im ^ 2) :=
        mul_nonneg (by linarith) (by positivity)
      positivity
    nlinarith

theorem isDensityMatrix_blochState {u : Fin 3 → ℝ} (hu : ∑ r : Fin 3, u r ^ 2 ≤ 1) :
    Cslib.Quantum.IsDensityMatrix (blochState u) :=
  ⟨posSemidef_blochState hu, trace_blochState u⟩

theorem trace_blochState_mul_singlePauli (u : Fin 3 → ℝ) (a : SinglePauli) :
    (blochState u * singlePauliMat a).trace =
      match a with
      | .I => 1
      | .X => (u 0 : ℂ)
      | .Y => (u 1 : ℂ)
      | .Z => (u 2 : ℂ) := by
  cases a <;>
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, blochState_apply,
      Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply, pauliY_apply]
  all_goals ring_nf
  simp [Complex.I_sq]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The `n`-qubit product state `ρ₁ = ⨂_{i ∈ V} (I + u_{i,0} X + u_{i,1} Y + u_{i,2} Z) / 2`
(`main.tex:209`). -/
noncomputable def productDensityMatrix (u : V → Fin 3 → ℝ) : Matrix (V → Bool) (V → Bool) ℂ :=
  tensorMat fun i ↦ blochState (u i)

theorem isDensityMatrix_productDensityMatrix {u : V → Fin 3 → ℝ}
    (hu : ∀ i : V, ∑ r : Fin 3, u i r ^ 2 ≤ 1) :
    Cslib.Quantum.IsDensityMatrix (productDensityMatrix u) :=
  isDensityMatrix_tensorMat fun i ↦ isDensityMatrix_blochState (hu i)

/-- Single-qubit factor `(I + u_{i,0} X_i + u_{i,1} Y_i + u_{i,2} Z_i) / 2` embedded in the
`n`-qubit Hilbert space (`main.tex:209`). -/
noncomputable def blochFactor (i : V) (u : Fin 3 → ℝ) : Matrix (V → Bool) (V → Bool) ℂ :=
  (1 / 2 : ℂ) • (1 + (u 0 : ℂ) • pauliMat (pauliSingle .X i (k := 2) (by decide)).1 +
    (u 1 : ℂ) • pauliMat (pauliSingle .Y i (k := 2) (by decide)).1 +
    (u 2 : ℂ) • pauliMat (pauliSingle .Z i (k := 2) (by decide)).1)

private theorem blochFactor_eq_tensorMat (i : V) (u : Fin 3 → ℝ) :
    blochFactor i u = tensorMat fun v ↦ if v = i then blochState u else 1 := by
  ext a b
  have hsingle : ∀ p : SinglePauli,
      pauliMat (pauliSingle p i (k := 2) (by decide)).1 a b =
        singlePauliMat p (a i) (b i) *
          ∏ v ∈ Finset.univ.erase i, (1 : Matrix Bool Bool ℂ) (a v) (b v) := fun p ↦ by
    rw [pauliMat_eq_tensorMat, tensorMat_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    congr 1
    · simp [pauliSingle_apply]
    · refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hvi : v ≠ i := (Finset.mem_erase.mp hv).1
      simp [pauliSingle_apply, hvi]
  have h1 : (1 : Matrix (V → Bool) (V → Bool) ℂ) a b =
      (1 : Matrix Bool Bool ℂ) (a i) (b i) *
        ∏ v ∈ Finset.univ.erase i, (1 : Matrix Bool Bool ℂ) (a v) (b v) := by
    rw [← tensorMat_one (V := V), tensorMat_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [tensorMat_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  have hrest : ∏ v ∈ Finset.univ.erase i, (if v = i then blochState u else 1) (a v) (b v) =
      ∏ v ∈ Finset.univ.erase i, (1 : Matrix Bool Bool ℂ) (a v) (b v) :=
    Finset.prod_congr rfl fun v hv ↦ by simp [(Finset.mem_erase.mp hv).1]
  rw [hrest]
  simp only [blochFactor, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul, ↓reduceIte,
    h1, hsingle .X, hsingle .Y, hsingle .Z, singlePauliMat_X, singlePauliMat_Y, singlePauliMat_Z,
    blochState_apply]
  ring

theorem blochFactor_comm (u : V → Fin 3 → ℝ) {i j : V} (hij : i ≠ j) :
    Commute (blochFactor i (u i)) (blochFactor j (u j)) := by
  change blochFactor i (u i) * blochFactor j (u j) = blochFactor j (u j) * blochFactor i (u i)
  rw [blochFactor_eq_tensorMat, blochFactor_eq_tensorMat, tensorMat_mul, tensorMat_mul]
  congr 1; funext v
  by_cases hvi : v = i
  · subst hvi; simp [hij]
  · by_cases hvj : v = j
    · subst hvj; simp [Ne.symm hij]
    · simp [hvi, hvj]

/-- Algebraic product identity matching `main.tex:209`:
`productDensityMatrix u = ∏_{i ∈ V} (I + u_{i,0} X_i + u_{i,1} Y_i + u_{i,2} Z_i) / 2`. -/
theorem productDensityMatrix_eq_noncommProd (u : V → Fin 3 → ℝ) :
    productDensityMatrix u =
      Finset.univ.noncommProd (fun i : V ↦ blochFactor i (u i))
        (fun _ _ _ _ hij ↦ blochFactor_comm u hij) := by
  have hcomm : ∀ S : Finset V,
      (S : Set V).Pairwise (Function.onFun Commute (fun i : V ↦ blochFactor i (u i))) :=
    fun _ _ _ _ _ hij ↦ blochFactor_comm u hij
  suffices hsub : ∀ S : Finset V,
      S.noncommProd (fun i : V ↦ blochFactor i (u i)) (hcomm S) =
        tensorMat fun v ↦ if v ∈ S then blochState (u v) else 1 by
    simpa [productDensityMatrix] using (hsub Finset.univ).symm
  intro S
  induction S using Finset.induction with
  | empty => simp [Finset.noncommProd_empty, tensorMat_one]
  | insert i S hi ih =>
    rw [Finset.noncommProd_insert_of_notMem S i _ (hcomm _) hi,
      ih, blochFactor_eq_tensorMat, tensorMat_mul]
    congr 1; funext v
    by_cases hvi : v = i
    · subst hvi; simp [hi]
    · by_cases hvS : v ∈ S <;> simp [hvi, hvS]

/-- Exact edge energy of `productDensityMatrix u` on `H_{ij}` (`main.tex:373-378`):
`Re Tr(ρ₁ H_{ij}) = (1 - u_i · u_j) / 4`. -/
theorem qmcEdgeEnergy_productDensityMatrix (u : V → Fin 3 → ℝ) {i j : V} (hij : i ≠ j) :
    (productDensityMatrix u * qmcEdgeH i j).trace.re =
      (1 - ∑ r : Fin 3, u i r * u j r) / 4 := by
  have hpair : ∀ a : SinglePauli, a ≠ .I →
      (productDensityMatrix u * pauliMat (pauliPair a i j (k := 2) (by decide)).1).trace =
        (blochState (u i) * singlePauliMat a).trace *
          (blochState (u j) * singlePauliMat a).trace := fun a _ ↦ by
    rw [productDensityMatrix, pauliMat_eq_tensorMat, tensorMat_mul, trace_tensorMat,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    have hrest : ∏ v ∈ (Finset.univ.erase i).erase j,
        (blochState (u v) * singlePauliMat ((pauliPair a i j (k := 2) (by decide)).1 v)).trace =
        1 := by
      refine Finset.prod_eq_one fun v hv ↦ ?_
      have hvj : v ≠ j := (Finset.mem_erase.mp hv).1
      have hvi : v ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      simp [pauliPair_apply, hij, hvi, hvj, trace_blochState]
    rw [hrest, mul_one]
    simp [pauliPair_apply, hij]
  have hI : (productDensityMatrix u * 1).trace = 1 := by
    rw [Matrix.mul_one, productDensityMatrix, trace_tensorMat]
    exact Finset.prod_eq_one fun v _ ↦ trace_blochState (u v)
  have hX := hpair .X (by decide)
  have hY := hpair .Y (by decide)
  have hZ := hpair .Z (by decide)
  simp only [trace_blochState_mul_singlePauli] at hX hY hZ
  rw [qmcEdgeH_eq]
  simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sub, Matrix.trace_sub,
    hI, hX, hY, hZ, Fin.sum_univ_three]
  norm_num
  ring

/-- Step 1 rounded product state `ρ₁(R)` for a level-2 Lasserre solution `v` and Gaussian matrix
`R` (`main.tex:203-210`). -/
noncomputable def step1ProductState (v : LasserreVec V 2)
    (R : Fin 3 → EuclideanSpace ℝ (Fin 3 × PauliLe V 2)) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  productDensityMatrix fun i ↦ roundedUnitVec R (gpVec v i)

theorem isDensityMatrix_step1ProductState (v : LasserreVec V 2)
    (R : Fin 3 → EuclideanSpace ℝ (Fin 3 × PauliLe V 2)) :
    Cslib.Quantum.IsDensityMatrix (step1ProductState v R) :=
  isDensityMatrix_productDensityMatrix fun i ↦ le_of_eq (roundedUnitVec_norm_sq R (gpVec v i))

/-- Edge inner product `v_i · v_j` of Gharibian–Parekh vectors lifted to `Sym2 V`. -/
noncomputable def gpInnerEdge (v : LasserreVec V 2) : Sym2 V → ℝ :=
  Sym2.lift ⟨fun i j ↦ ⟪gpVec v i, gpVec v j⟫, fun i j ↦ real_inner_comm (gpVec v j) (gpVec v i)⟩

@[simp] theorem gpInnerEdge_mk (v : LasserreVec V 2) (i j : V) :
    gpInnerEdge v s(i, j) = ⟪gpVec v i, gpVec v j⟫ := by
  simp [gpInnerEdge]

theorem qmcEnergy_step1ProductState_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (v : LasserreVec V 2)
    (R : Fin 3 → EuclideanSpace ℝ (Fin 3 × PauliLe V 2)) :
    qmcEnergy G w (step1ProductState v R) =
      ∑ e ∈ G.edgeFinset, w e *
        ((1 - Sym2.lift ⟨fun i j ↦ ∑ r : Fin 3, roundedUnitVec R (gpVec v i) r *
            roundedUnitVec R (gpVec v j) r,
          fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _⟩ e) / 4) := by
  rw [qmcEnergy_eq_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
    simp only [qmcSym2H_mk, step1ProductState, qmcEdgeEnergy_productDensityMatrix _ hij,
      Sym2.lift_mk]

theorem integrable_qmcEnergy_step1ProductState (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (v : LasserreVec V 2) :
    Integrable (fun R ↦ qmcEnergy G w (step1ProductState v R))
      (gaussianMatrixMeasure (Fin 3 × PauliLe V 2)) := by
  simp_rw [qmcEnergy_step1ProductState_eq]
  refine MeasureTheory.integrable_finsetSum G.edgeFinset fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ i j =>
    simp only [Sym2.lift_mk]
    have h1 : Integrable (fun _ : Fin 3 → EuclideanSpace ℝ (Fin 3 × PauliLe V 2) ↦ (1 : ℝ))
        (gaussianMatrixMeasure (Fin 3 × PauliLe V 2)) := integrable_const 1
    have h2 := integrable_dot_roundedUnitVec (gpVec v i) (gpVec v j)
    exact ((h1.sub h2).div_const 4).const_mul (w s(i, j))

/-- **Equation `\eqref{eq:energy_prod}`** (`main.tex:381`):
For any feasible level-2 Lasserre SDP solution `v`, the expected QMC energy of the Step 1 rounded
product state `ρ₁(R)` is `∑_{e ∈ E} w_e (1 - f_3(v_i · v_j)) / 4`. -/
theorem expected_qmcEnergy_step1ProductState (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) {v : LasserreVec V 2} (hv : IsLiteralLasserreFeasible 2 v) :
    ∫ R, qmcEnergy G w (step1ProductState v R)
        ∂gaussianMatrixMeasure (Fin 3 × PauliLe V 2) =
      ∑ e ∈ G.edgeFinset, w e * ((1 - f3 (gpInnerEdge v e)) / 4) := by
  simp_rw [qmcEnergy_step1ProductState_eq]
  rw [MeasureTheory.integral_finsetSum G.edgeFinset fun e _ ↦ by
    induction e using Sym2.ind with
    | _ i j =>
      simp only [Sym2.lift_mk]
      exact (((integrable_const (1 : ℝ)).sub
        (integrable_dot_roundedUnitVec (gpVec v i) (gpVec v j))).div_const 4).const_mul _]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  induction e using Sym2.ind with
  | _ i j =>
    simp only [Sym2.lift_mk, gpInnerEdge_mk]
    rw [integral_const_mul, integral_div,
      integral_sub (integrable_const (1 : ℝ))
        (integrable_dot_roundedUnitVec (gpVec v i) (gpVec v j)),
      integral_const, probReal_univ, one_smul,
      bov14_expected_dot_eq_f3 (norm_gpVec_eq_one hv i) (norm_gpVec_eq_one hv j)]

end ProductState

/-! ### Step 2: Matching state `ρ₂` and matching LP energy bound (`main.tex:211-215`, `389-404`) -/

section MatchingState

/-- The 2-qubit singlet ket `|ψ⁻⟩ = (|01⟩ - |10⟩) / √2` on `Bool × Bool`. -/
private noncomputable def singletKet (p : Bool × Bool) : ℂ :=
  if p.1 = p.2 then 0 else if p.1 then -((√2 : ℝ) : ℂ)⁻¹ else ((√2 : ℝ) : ℂ)⁻¹

/-- The 2-qubit singlet projector `|ψ⁻⟩⟨ψ⁻| = (I - X⊗X - Y⊗Y - Z⊗Z) / 4` on `Bool × Bool`. -/
noncomputable def singletMat : Matrix (Bool × Bool) (Bool × Bool) ℂ :=
  Matrix.of fun p q ↦
    if p.1 ≠ p.2 ∧ q.1 ≠ q.2 then (if p.1 = q.1 then (1 / 2 : ℂ) else -(1 / 2 : ℂ)) else 0

private theorem singletMat_eq_outer (p q : Bool × Bool) :
    singletMat p q = singletKet p * star (singletKet q) := by
  rcases p with ⟨a₁, a₂⟩; rcases q with ⟨b₁, b₂⟩
  have hsq : ((√2 : ℝ) : ℂ)⁻¹ * ((√2 : ℝ) : ℂ)⁻¹ = (1 / 2 : ℂ) := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    simp [singletMat, singletKet, hsq]

private theorem singletMat_symm (a₁ a₂ b₁ b₂ : Bool) :
    singletMat (a₁, a₂) (b₁, b₂) = singletMat (a₂, a₁) (b₂, b₁) := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> simp [singletMat]

private theorem singletMat_eq_pauli (p q : Bool × Bool) :
    singletMat p q = (1 / 4 : ℂ) *
      ((1 : Matrix Bool Bool ℂ) p.1 q.1 * (1 : Matrix Bool Bool ℂ) p.2 q.2 -
       Cslib.Quantum.pauliX p.1 q.1 * Cslib.Quantum.pauliX p.2 q.2 -
       pauliY p.1 q.1 * pauliY p.2 q.2 -
       Cslib.Quantum.pauliZ p.1 q.1 * Cslib.Quantum.pauliZ p.2 q.2) := by
  rcases p with ⟨a₁, a₂⟩; rcases q with ⟨b₁, b₂⟩
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    simp [singletMat, Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply, pauliY_apply] <;>
    norm_num

private theorem singlet_pauli_trace (a b : SinglePauli) :
    ∑ p : Bool × Bool, ∑ q : Bool × Bool,
        singletMat p q * (singlePauliMat a q.1 p.1 * singlePauliMat b q.2 p.2) =
      if a = .I ∧ b = .I then (1 : ℂ)
      else if a = b then (-1 : ℂ) else 0 := by
  cases a <;> cases b <;>
    simp [Fintype.sum_prod_type, singletMat,
      Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply, pauliY_apply] <;>
    norm_num

/-- Unordered-pair singlet matrix entry `singletMat (a i, a j) (b i, b j)` on `Sym2 V`. -/
noncomputable def singletEntry {V : Type*} (a b : V → Bool) : Sym2 V → ℂ :=
  Sym2.lift ⟨fun i j ↦ singletMat (a i, a j) (b i, b j), fun _ _ ↦ singletMat_symm _ _ _ _⟩

@[simp] theorem singletEntry_mk {V : Type*} (a b : V → Bool) (i j : V) :
    singletEntry a b s(i, j) = singletMat (a i, a j) (b i, b j) := by
  simp [singletEntry]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The set of vertices unmatched by a matching `M`. -/
def unmatchedVertices (M : Finset (Sym2 V)) : Finset V :=
  Finset.univ.filter fun v : V ↦ ∀ e ∈ M, v ∉ e

/-- The `n`-qubit matching density matrix `ρ₂` (`main.tex:214`), placing the 2-qubit singlet on
each matched edge `e ∈ M` and the maximally mixed 1-qubit state `I / 2` on each unmatched qubit. -/
noncomputable def matchingDensityMatrix (M : Finset (Sym2 V)) :
    Matrix (V → Bool) (V → Bool) ℂ :=
  Matrix.of fun a b ↦
    (∏ e ∈ M, singletEntry a b e) *
    (∏ v ∈ unmatchedVertices M, if a v = b v then (1 / 2 : ℂ) else 0)

/-- Partition of `V` into the endpoints of matched edges `M × Bool` and unmatched vertices. -/
private noncomputable def matchingIndexEquiv {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsEdgeMatching G M) : V ≃ ((M × Bool) ⊕ unmatchedVertices M) := by
  have ⟨hM_edge, hM_disj⟩ := (isEdgeMatching_iff G M).mp hM
  let inv : ((M × Bool) ⊕ unmatchedVertices M) → V := fun x ↦
    match x with
    | Sum.inl (e, false) => e.1.out.1
    | Sum.inl (e, true) => e.1.out.2
    | Sum.inr u => u.1
  have hout_eq : ∀ e : M, s(e.1.out.1, e.1.out.2) = e.1 := fun e ↦ Quot.out_eq e.1
  have hout_ne : ∀ e : M, e.1.out.1 ≠ e.1.out.2 := fun e ↦ by
    have hadj : G.Adj e.1.out.1 e.1.out.2 := by
      have hm := hM_edge e.1 e.2
      rw [← hout_eq e] at hm
      exact hm
    exact G.ne_of_adj hadj
  have hmem1 : ∀ e : M, e.1.out.1 ∈ e.1 := fun e ↦
    Eq.mp (congrArg (e.1.out.1 ∈ ·) (hout_eq e)) (Sym2.mem_mk_left _ _)
  have hmem2 : ∀ e : M, e.1.out.2 ∈ e.1 := fun e ↦
    Eq.mp (congrArg (e.1.out.2 ∈ ·) (hout_eq e)) (Sym2.mem_mk_right _ _)
  have hinj : Function.Injective inv := by
    intro x y hxy
    rcases x with ⟨e₁, b₁⟩ | u₁ <;> rcases y with ⟨e₂, b₂⟩ | u₂
    · have h1 : inv (Sum.inl (e₁, b₁)) ∈ e₁.1 := by cases b₁ <;> [exact hmem1 e₁; exact hmem2 e₁]
      have h2 : inv (Sum.inl (e₁, b₁)) ∈ e₂.1 := by
        rw [hxy]; cases b₂ <;> [exact hmem1 e₂; exact hmem2 e₂]
      have heEq : e₁ = e₂ := by
        by_contra hne
        exact hM_disj e₁.1 e₁.2 e₂.1 e₂.2 (fun h ↦ hne (Subtype.ext h)) _ ⟨h1, h2⟩
      subst heEq
      cases b₁ <;> cases b₂
      · rfl
      · exact absurd hxy (hout_ne e₁)
      · exact absurd hxy.symm (hout_ne e₁)
      · rfl
    · dsimp only [inv] at hxy
      have h1 : u₂.1 ∈ e₁.1 := by
        rw [← hxy]; cases b₁ <;> [exact hmem1 e₁; exact hmem2 e₁]
      exact absurd h1 ((Finset.mem_filter.mp u₂.2).2 e₁.1 e₁.2)
    · dsimp only [inv] at hxy
      have h2 : u₁.1 ∈ e₂.1 := by
        rw [hxy]; cases b₂ <;> [exact hmem1 e₂; exact hmem2 e₂]
      exact absurd h2 ((Finset.mem_filter.mp u₁.2).2 e₂.1 e₂.2)
    · exact congrArg Sum.inr (Subtype.ext hxy)
  have hsurj : Function.Surjective inv := fun v ↦ by
    by_cases hu : v ∈ unmatchedVertices M
    · exact ⟨Sum.inr ⟨v, hu⟩, rfl⟩
    · simp only [unmatchedVertices, Finset.mem_filter, Finset.mem_univ, true_and,
        not_forall, Classical.not_not] at hu
      obtain ⟨e, heM, hve⟩ := hu
      have he_out : s(e.out.1, e.out.2) = e := Quot.out_eq e
      have hmem : v ∈ s(e.out.1, e.out.2) := by rwa [he_out]
      rw [Sym2.mem_iff] at hmem
      rcases hmem with rfl | rfl
      · exact ⟨Sum.inl (⟨e, heM⟩, false), rfl⟩
      · exact ⟨Sum.inl (⟨e, heM⟩, true), rfl⟩
  exact (Equiv.ofBijective inv ⟨hinj, hsurj⟩).symm

/-- Induced bijection `(V → Bool) ≃ (M → Bool × Bool) × (U → Bool)` on basis assignments. -/
private noncomputable def matchingStateEquiv {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsEdgeMatching G M) :
    (V → Bool) ≃ ((M → Bool × Bool) × (unmatchedVertices M → Bool)) where
  toFun a := (fun e ↦ (a e.1.out.1, a e.1.out.2), fun u ↦ a u.1)
  invFun pq v :=
    match matchingIndexEquiv hM v with
    | Sum.inl (e, false) => (pq.1 e).1
    | Sum.inl (e, true) => (pq.1 e).2
    | Sum.inr u => pq.2 u
  left_inv a := by
    funext v
    dsimp only
    generalize h : matchingIndexEquiv hM v = idx
    have hv : (matchingIndexEquiv hM).symm idx = v := by rw [← h, Equiv.symm_apply_apply]
    rcases idx with ⟨e, b⟩ | u
    · cases b
      · change e.1.out.1 = v at hv; exact congrArg a hv
      · change e.1.out.2 = v at hv; exact congrArg a hv
    · change u.1 = v at hv; exact congrArg a hv
  right_inv pq := by
    rcases pq with ⟨p, q⟩
    ext e
    · have h : matchingIndexEquiv hM e.1.out.1 = Sum.inl (e, false) :=
        (matchingIndexEquiv hM).eq_symm_apply.mp rfl
      simp [h]
    · have h : matchingIndexEquiv hM e.1.out.2 = Sum.inl (e, true) :=
        (matchingIndexEquiv hM).eq_symm_apply.mp rfl
      simp [h]
    · have h : matchingIndexEquiv hM e.1 = Sum.inr e :=
        (matchingIndexEquiv hM).eq_symm_apply.mp rfl
      simp [h]

private theorem sum_block_factor {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsEdgeMatching G M)
    (A : M → Bool × Bool → Bool × Bool → ℂ) (B : unmatchedVertices M → Bool → Bool → ℂ) :
    ∑ x : V → Bool, ∑ y : V → Bool,
        ((∏ e : M, A e (x e.1.out.1, x e.1.out.2) (y e.1.out.1, y e.1.out.2)) *
         (∏ u : unmatchedVertices M, B u (x u.1) (y u.1))) =
      (∏ e : M, ∑ p : Bool × Bool, ∑ q : Bool × Bool, A e p q) *
      (∏ u : unmatchedVertices M, ∑ p : Bool, ∑ q : Bool, B u p q) := by
  let eS := matchingStateEquiv hM
  have hstep : ∀ x : V → Bool,
      ∑ y : V → Bool,
          ((∏ e : M, A e (x e.1.out.1, x e.1.out.2) (y e.1.out.1, y e.1.out.2)) *
           (∏ u : unmatchedVertices M, B u (x u.1) (y u.1))) =
        (∏ e : M, ∑ q : Bool × Bool, A e (x e.1.out.1, x e.1.out.2) q) *
        (∏ u : unmatchedVertices M, ∑ q : Bool, B u (x u.1) q) := fun x ↦ by
    trans ∑ pq : (M → Bool × Bool) × (unmatchedVertices M → Bool),
        (∏ e : M, A e (x e.1.out.1, x e.1.out.2) (pq.1 e)) *
        (∏ u : unmatchedVertices M, B u (x u.1) (pq.2 u))
    · exact Fintype.sum_equiv eS _ _ (fun _ ↦ rfl)
    · rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Fintype.prod_sum]
  simp_rw [hstep]
  trans ∑ pq : (M → Bool × Bool) × (unmatchedVertices M → Bool),
      (∏ e : M, ∑ q : Bool × Bool, A e (pq.1 e) q) *
      (∏ u : unmatchedVertices M, ∑ q : Bool, B u (pq.2 u) q)
  · exact Fintype.sum_equiv eS _ _ (fun _ ↦ rfl)
  · rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, ← Finset.sum_mul, Fintype.prod_sum]

private theorem posSemidef_rankOne {ι : Type*} [Finite ι] (f : ι → ℂ) :
    (Matrix.of fun a b ↦ f a * star (f b)).PosSemidef := by
  let _ := Fintype.ofFinite ι
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by ext a b; simp [Matrix.conjTranspose_apply]; ring, fun x ↦ ?_⟩
  have hsq : star x ⬝ᵥ (Matrix.of fun a b ↦ f a * star (f b)).mulVec x =
      star (∑ b : ι, star (f b) * x b) * (∑ b : ι, star (f b) * x b) := by
    rw [star_sum, Finset.sum_mul]
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_mul',
      star_star, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hsq]
  exact star_mul_self_nonneg _

theorem posSemidef_matchingDensityMatrix {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (_hM : IsEdgeMatching G M) : (matchingDensityMatrix M).PosSemidef := by
  let ketM : (unmatchedVertices M → Bool) → (V → Bool) → ℂ := fun c a ↦
    (∏ e : M, singletKet (a e.1.out.1, a e.1.out.2)) *
    (∏ u : unmatchedVertices M, if a u.1 = c u then (1 : ℂ) else 0)
  have hsum_eq : matchingDensityMatrix M =
      ((1 / 2 : ℝ) ^ (unmatchedVertices M).card) •
        ∑ c : unmatchedVertices M → Bool,
          Matrix.of fun a b ↦ ketM c a * star (ketM c b) := by
    ext a b
    simp only [matchingDensityMatrix, Matrix.of_apply, Matrix.smul_apply, Matrix.sum_apply,
      Complex.real_smul]
    have hprod_M : ∏ e ∈ M, singletEntry a b e =
        ∏ e : M, singletKet (a e.1.out.1, a e.1.out.2) *
          star (singletKet (b e.1.out.1, b e.1.out.2)) := by
      rw [← Finset.prod_coe_sort M (singletEntry a b)]
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      conv_lhs => rw [← Quot.out_eq e.1]
      rw [singletEntry_mk, singletMat_eq_outer]
    have hprod_U : ∏ v ∈ unmatchedVertices M, (if a v = b v then (1 / 2 : ℂ) else 0) =
        (((1 / 2 : ℝ) ^ (unmatchedVertices M).card : ℝ) : ℂ) *
          ∑ c : unmatchedVertices M → Bool,
            ∏ u : unmatchedVertices M,
              (if a u.1 = c u then (1 : ℂ) else 0) * star (if b u.1 = c u then (1 : ℂ) else 0) := by
      rw [← Finset.prod_coe_sort (unmatchedVertices M),
        ← Fintype.prod_sum (fun (u : unmatchedVertices M) (c : Bool) ↦
          (if a u.1 = c then (1 : ℂ) else 0) * star (if b u.1 = c then (1 : ℂ) else 0))]
      have hcard : (((1 / 2 : ℝ) ^ (unmatchedVertices M).card : ℝ) : ℂ) =
          ∏ _u : unmatchedVertices M, (1 / 2 : ℂ) := by
        simp [Finset.prod_const]
      rw [hcard, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun u _ ↦ ?_
      cases a u.1 <;> cases b u.1 <;> simp
    rw [hprod_M, hprod_U]
    have hpull : ∑ c : unmatchedVertices M → Bool, ketM c a * star (ketM c b) =
        (∏ e : M, singletKet (a e.1.out.1, a e.1.out.2) *
          star (singletKet (b e.1.out.1, b e.1.out.2))) *
        ∑ c : unmatchedVertices M → Bool,
          ∏ u : unmatchedVertices M,
            (if a u.1 = c u then (1 : ℂ) else 0) * star (if b u.1 = c u then (1 : ℂ) else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      dsimp only [ketM]
      rw [star_mul', star_prod, star_prod, mul_mul_mul_comm, ← Finset.prod_mul_distrib,
        ← Finset.prod_mul_distrib]
    rw [hpull]
    ring
  rw [hsum_eq]
  refine Matrix.PosSemidef.smul ?_ (by positivity)
  suffices hsum : ∀ S : Finset (unmatchedVertices M → Bool),
      (∑ c ∈ S, Matrix.of fun a b ↦ ketM c a * star (ketM c b)).PosSemidef from hsum Finset.univ
  intro S
  induction S using Finset.induction with
  | empty => simpa using Matrix.PosSemidef.zero
  | insert c S hc ih =>
    rw [Finset.sum_insert hc]
    exact Matrix.PosSemidef.add (posSemidef_rankOne (ketM c)) ih

/-- Trace of `matchingDensityMatrix M * pauliMat P` factored over the matching partition. -/
theorem trace_matchingDensityMatrix_mul_pauliMat {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsEdgeMatching G M) (P : PauliString V) :
    (matchingDensityMatrix M * pauliMat P).trace =
      (∏ e : M, if P e.1.out.1 = .I ∧ P e.1.out.2 = .I then (1 : ℂ)
        else if P e.1.out.1 = P e.1.out.2 then (-1 : ℂ) else 0) *
      (∏ u : unmatchedVertices M, if P u.1 = .I then (1 : ℂ) else 0) := by
  have hpauli : ∀ y x : V → Bool, pauliMat P y x =
      (∏ e : M, singlePauliMat (P e.1.out.1) (y e.1.out.1) (x e.1.out.1) *
        singlePauliMat (P e.1.out.2) (y e.1.out.2) (x e.1.out.2)) *
      (∏ u : unmatchedVertices M, singlePauliMat (P u.1) (y u.1) (x u.1)) := fun y x ↦ by
    rw [pauliMat_eq_tensorMat, tensorMat_apply,
      Fintype.prod_equiv (matchingIndexEquiv hM) _
        (fun idx ↦ singlePauliMat (P ((matchingIndexEquiv hM).symm idx))
          (y ((matchingIndexEquiv hM).symm idx)) (x ((matchingIndexEquiv hM).symm idx)))
        (fun v ↦ by simp),
      Fintype.prod_sum_type, Fintype.prod_prod_type]
    congr 1
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    rw [Fintype.prod_bool, mul_comm]; rfl
  have htr : (matchingDensityMatrix M * pauliMat P).trace =
      ∑ x : V → Bool, ∑ y : V → Bool,
        ((∏ e : M, singletMat (x e.1.out.1, x e.1.out.2) (y e.1.out.1, y e.1.out.2) *
            (singlePauliMat (P e.1.out.1) (y e.1.out.1) (x e.1.out.1) *
             singlePauliMat (P e.1.out.2) (y e.1.out.2) (x e.1.out.2))) *
         (∏ u : unmatchedVertices M, (if x u.1 = y u.1 then (1 / 2 : ℂ) else 0) *
            singlePauliMat (P u.1) (y u.1) (x u.1))) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, matchingDensityMatrix,
      Matrix.of_apply]
    refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hpauli y x, ← Finset.prod_coe_sort M (singletEntry x y),
      ← Finset.prod_coe_sort (unmatchedVertices M)]
    have hM_eq : ∏ e : M, singletEntry x y e.1 =
        ∏ e : M, singletMat (x e.1.out.1, x e.1.out.2) (y e.1.out.1, y e.1.out.2) :=
      Finset.prod_congr rfl fun e _ ↦ by
        conv_lhs => rw [← Quot.out_eq e.1]
        rw [singletEntry_mk]
    rw [hM_eq, mul_mul_mul_comm, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  rw [htr, sum_block_factor hM
    (A := fun e p q ↦ singletMat p q *
      (singlePauliMat (P e.1.out.1) q.1 p.1 * singlePauliMat (P e.1.out.2) q.2 p.2))
    (B := fun u p q ↦ (if p = q then (1 / 2 : ℂ) else 0) * singlePauliMat (P u.1) q p)]
  congr 1
  · refine Finset.prod_congr rfl fun e _ ↦ singlet_pauli_trace (P e.1.out.1) (P e.1.out.2)
  · refine Finset.prod_congr rfl fun u _ ↦ ?_
    cases P u.1 <;>
      simp [Cslib.Quantum.pauliX_apply, Cslib.Quantum.pauliZ_apply, pauliY_apply]

theorem trace_matchingDensityMatrix {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsEdgeMatching G M) : (matchingDensityMatrix M).trace = 1 := by
  have h := trace_matchingDensityMatrix_mul_pauliMat hM (pauliId V 2).1
  rw [pauliMat_id, Matrix.mul_one] at h
  simpa using h

theorem isDensityMatrix_matchingDensityMatrix {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsEdgeMatching G M) : Cslib.Quantum.IsDensityMatrix (matchingDensityMatrix M) :=
  ⟨posSemidef_matchingDensityMatrix hM, trace_matchingDensityMatrix hM⟩

private theorem qmcEdgeH_apply_of_ne {i j : V} (hij : i ≠ j) (a b : V → Bool) :
    qmcEdgeH i j a b = singletMat (a i, a j) (b i, b j) *
      ∏ v ∈ (Finset.univ.erase i).erase j, (1 : Matrix Bool Bool ℂ) (a v) (b v) := by
  have hpair : ∀ p : SinglePauli,
      pauliMat (pauliPair p i j (k := 2) (by decide)).1 a b =
        (singlePauliMat p (a i) (b i) * singlePauliMat p (a j) (b j)) *
          ∏ v ∈ (Finset.univ.erase i).erase j, (1 : Matrix Bool Bool ℂ) (a v) (b v) := fun p ↦ by
    rw [pauliMat_eq_tensorMat, tensorMat_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩)]
    have hrest : ∏ v ∈ (Finset.univ.erase i).erase j,
        singlePauliMat ((pauliPair p i j (k := 2) (by decide)).1 v) (a v) (b v) =
        ∏ v ∈ (Finset.univ.erase i).erase j, (1 : Matrix Bool Bool ℂ) (a v) (b v) := by
      refine Finset.prod_congr rfl fun v hv ↦ ?_
      have hvj : v ≠ j := (Finset.mem_erase.mp hv).1
      have hvi : v ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
      simp [pauliPair_apply, hij, hvi, hvj]
    rw [hrest, ← mul_assoc]
    simp [pauliPair_apply, hij]
  have h1 : (1 : Matrix (V → Bool) (V → Bool) ℂ) a b =
      ((1 : Matrix Bool Bool ℂ) (a i) (b i) * (1 : Matrix Bool Bool ℂ) (a j) (b j)) *
        ∏ v ∈ (Finset.univ.erase i).erase j, (1 : Matrix Bool Bool ℂ) (a v) (b v) := by
    rw [← tensorMat_one (V := V), tensorMat_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩),
      ← mul_assoc]
  simp only [qmcEdgeH_eq, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, h1,
    hpair .X, hpair .Y, hpair .Z, singlePauliMat_X, singlePauliMat_Y, singlePauliMat_Z,
    singletMat_eq_pauli]
  ring

theorem qmcSym2H_comm_of_disjoint {e₁ e₂ : Sym2 V} (h1 : ¬e₁.IsDiag) (h2 : ¬e₂.IsDiag)
    (hdisj : ∀ v : V, ¬(v ∈ e₁ ∧ v ∈ e₂)) :
    Commute (qmcSym2H e₁) (qmcSym2H e₂) := by
  change qmcSym2H e₁ * qmcSym2H e₂ = qmcSym2H e₂ * qmcSym2H e₁
  induction e₁ using Sym2.ind with
  | _ i₁ j₁ =>
    induction e₂ using Sym2.ind with
    | _ i₂ j₂ =>
      have hne1 : i₁ ≠ j₁ := Sym2.mk_isDiag_iff.not.mp h1
      have hne2 : i₂ ≠ j₂ := Sym2.mk_isDiag_iff.not.mp h2
      have h12 : i₁ ≠ i₂ := fun h ↦ hdisj i₁ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
      have h13 : i₁ ≠ j₂ := fun h ↦ hdisj i₁ ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_right _ _⟩
      have h22 : j₁ ≠ i₂ := fun h ↦ hdisj j₁ ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_left _ _⟩
      have h23 : j₁ ≠ j₂ := fun h ↦ hdisj j₁ ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_right _ _⟩
      have hpcomm : ∀ a b : SinglePauli,
          pauliMat (pauliPair a i₁ j₁ (k := 2) (by decide)).1 *
            pauliMat (pauliPair b i₂ j₂ (k := 2) (by decide)).1 =
          pauliMat (pauliPair b i₂ j₂ (k := 2) (by decide)).1 *
            pauliMat (pauliPair a i₁ j₁ (k := 2) (by decide)).1 := fun a b ↦ by
        rw [pauliMat_eq_tensorMat, pauliMat_eq_tensorMat, tensorMat_mul, tensorMat_mul]
        congr 1; funext v
        by_cases hv1 : v = i₁
        · subst hv1; simp [pauliPair_apply, hne1, hne2, h12, h13]
        · by_cases hv2 : v = j₁
          · subst hv2; simp [pauliPair_apply, hne1, hne2, h22, h23]
          · simp [pauliPair_apply, hne1, hne2, hv1, hv2]
      simp only [qmcSym2H_mk, qmcEdgeH_eq, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, smul_sub, hpcomm]
      abel

/-- Algebraic product identity matching `main.tex:214`:
`ρ₂ = (1/2)^|U| • ∏_{e ∈ M} (I - X_i X_j - Y_i Y_j - Z_i Z_j) / 4`. -/
theorem matchingDensityMatrix_eq_noncommProd {G : SimpleGraph V} {M : Finset (Sym2 V)}
    (hM : IsEdgeMatching G M) :
    matchingDensityMatrix M =
      ((1 / 2 : ℂ) ^ (unmatchedVertices M).card) •
        M.noncommProd qmcSym2H (fun e₁ he₁ e₂ he₂ hne ↦ by
          have ⟨hM_edge, hM_disj⟩ := (isEdgeMatching_iff G M).mp hM
          exact qmcSym2H_comm_of_disjoint (G.not_isDiag_of_mem_edgeSet (hM_edge e₁ he₁))
            (G.not_isDiag_of_mem_edgeSet (hM_edge e₂ he₂)) (hM_disj e₁ he₁ e₂ he₂ hne)) := by
  have ⟨hM_edge, hM_disj⟩ := (isEdgeMatching_iff G M).mp hM
  have hcomm : ∀ {S : Finset (Sym2 V)}, S ⊆ M →
      (S : Set (Sym2 V)).Pairwise (Function.onFun Commute qmcSym2H) := fun hS e₁ he₁ e₂ he₂ hne ↦
    qmcSym2H_comm_of_disjoint (G.not_isDiag_of_mem_edgeSet (hM_edge e₁ (hS he₁)))
      (G.not_isDiag_of_mem_edgeSet (hM_edge e₂ (hS he₂)))
      (hM_disj e₁ (hS he₁) e₂ (hS he₂) hne)
  have hsub : ∀ S : Finset (Sym2 V), (hS : S ⊆ M) →
      S.noncommProd qmcSym2H (hcomm hS) =
        Matrix.of fun a b ↦
          (∏ e ∈ S, singletEntry a b e) *
          (∏ v ∈ unmatchedVertices S, if a v = b v then (1 : ℂ) else 0) := by
    intro S
    induction S using Finset.induction with
    | empty =>
      intro _
      ext a b
      simp only [Finset.noncommProd_empty, Matrix.of_apply, Finset.prod_empty, one_mul,
        unmatchedVertices, Finset.notMem_empty, IsEmpty.forall_iff, implies_true,
        Finset.filter_true]
      by_cases hab : a = b
      · subst hab; simp
      · rw [Matrix.one_apply_ne hab]
        obtain ⟨v, hv⟩ := Function.ne_iff.mp hab
        exact (Finset.prod_eq_zero (Finset.mem_univ v) (by simp [hv])).symm
    | insert e₀ S he₀ ih =>
      intro hSub
      have hSsub : S ⊆ M := Finset.Subset.trans (Finset.subset_insert _ _) hSub
      have he₀M : e₀ ∈ M := hSub (Finset.mem_insert_self e₀ S)
      rw [Finset.noncommProd_insert_of_notMem S e₀ qmcSym2H (hcomm hSub) he₀, ih hSsub]
      induction e₀ using Sym2.ind with
      | _ i j =>
        have hij : i ≠ j := G.ne_of_adj (hM_edge s(i, j) he₀M)
        have hiU : i ∈ unmatchedVertices S := by
          rw [unmatchedVertices, Finset.mem_filter]
          refine ⟨Finset.mem_univ i, fun e heS hi_e ↦ ?_⟩
          have hne : s(i, j) ≠ e := fun h ↦ he₀ (h ▸ heS)
          exact hM_disj s(i, j) he₀M e (hSsub heS) hne i ⟨Sym2.mem_mk_left i j, hi_e⟩
        have hjU : j ∈ unmatchedVertices S := by
          rw [unmatchedVertices, Finset.mem_filter]
          refine ⟨Finset.mem_univ j, fun e heS hj_e ↦ ?_⟩
          have hne : s(i, j) ≠ e := fun h ↦ he₀ (h ▸ heS)
          exact hM_disj s(i, j) he₀M e (hSsub heS) hne j ⟨Sym2.mem_mk_right i j, hj_e⟩
        have hU_eq : unmatchedVertices (insert s(i, j) S) =
            ((unmatchedVertices S).erase i).erase j := by
          ext v
          simp only [unmatchedVertices, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ,
            true_and, Finset.mem_insert, forall_eq_or_imp, Sym2.mem_iff, not_or]
          tauto
        ext a b
        simp only [Matrix.mul_apply, qmcSym2H_mk, Matrix.of_apply,
          qmcEdgeH_apply_of_ne hij]
        let c₀ : V → Bool := fun v ↦ if v = i then b i else if v = j then b j else a v
        rw [Finset.sum_eq_single c₀]
        · have hc_rest : ∏ v ∈ (Finset.univ.erase i).erase j,
              (1 : Matrix Bool Bool ℂ) (a v) (c₀ v) = 1 :=
            Finset.prod_eq_one fun v hv ↦ by
              have hvj : v ≠ j := (Finset.mem_erase.mp hv).1
              have hvi : v ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
              have hc₀v : c₀ v = a v := by simp [c₀, hvi, hvj]
              rw [hc₀v, Matrix.one_apply_eq]
          have hc_S : ∏ e ∈ S, singletEntry c₀ b e = ∏ e ∈ S, singletEntry a b e := by
            refine Finset.prod_congr rfl fun e heS ↦ ?_
            induction e using Sym2.ind with
            | _ x y =>
              have hne : s(i, j) ≠ s(x, y) := fun h ↦ he₀ (h ▸ heS)
              have hxi : x ≠ i := fun h ↦ hM_disj s(i, j) he₀M s(x, y) (hSsub heS) hne i
                ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_left _ _⟩
              have hxj : x ≠ j := fun h ↦ hM_disj s(i, j) he₀M s(x, y) (hSsub heS) hne j
                ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_left _ _⟩
              have hyi : y ≠ i := fun h ↦ hM_disj s(i, j) he₀M s(x, y) (hSsub heS) hne i
                ⟨Sym2.mem_mk_left _ _, h ▸ Sym2.mem_mk_right _ _⟩
              have hyj : y ≠ j := fun h ↦ hM_disj s(i, j) he₀M s(x, y) (hSsub heS) hne j
                ⟨Sym2.mem_mk_right _ _, h ▸ Sym2.mem_mk_right _ _⟩
              simp [c₀, hxi, hxj, hyi, hyj]
          have hc_U : ∏ v ∈ unmatchedVertices S, (if c₀ v = b v then (1 : ℂ) else 0) =
              ∏ v ∈ unmatchedVertices (insert s(i, j) S), if a v = b v then (1 : ℂ) else 0 := by
            rw [← Finset.mul_prod_erase _ _ hiU,
              ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨Ne.symm hij, hjU⟩), ← hU_eq]
            have h1 : (if c₀ i = b i then (1 : ℂ) else 0) = 1 := by simp [c₀]
            have h2 : (if c₀ j = b j then (1 : ℂ) else 0) = 1 := by simp [c₀, Ne.symm hij]
            rw [h1, h2, one_mul, one_mul]
            refine Finset.prod_congr rfl fun v hv ↦ ?_
            rw [hU_eq] at hv
            have hvj : v ≠ j := (Finset.mem_erase.mp hv).1
            have hvi : v ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hv).2).1
            simp [c₀, hvi, hvj]
          rw [hc_rest, mul_one, hc_S, hc_U, Finset.prod_insert he₀, singletEntry_mk]
          have hci : c₀ i = b i := by simp [c₀]
          have hcj : c₀ j = b j := by simp [c₀, Ne.symm hij]
          rw [hci, hcj]; ring
        · intro c _ hcne
          obtain ⟨v, hv⟩ := Function.ne_iff.mp hcne
          by_cases hvi : v = i
          · subst hvi
            have hcb : c v ≠ b v := by simpa [c₀] using hv
            have hzero : ∏ u ∈ unmatchedVertices S, (if c u = b u then (1 : ℂ) else 0) = 0 :=
              Finset.prod_eq_zero hiU (by simp [hcb])
            rw [hzero, mul_zero, mul_zero]
          · by_cases hvj : v = j
            · subst hvj
              have hcb : c v ≠ b v := by simpa [c₀, Ne.symm hij] using hv
              have hzero : ∏ u ∈ unmatchedVertices S, (if c u = b u then (1 : ℂ) else 0) = 0 :=
                Finset.prod_eq_zero hjU (by simp [hcb])
              rw [hzero, mul_zero, mul_zero]
            · have hca : a v ≠ c v := by
                intro hEq; exact hv (by simp [c₀, hvi, hvj, hEq])
              have hzero : ∏ u ∈ (Finset.univ.erase i).erase j,
                  (1 : Matrix Bool Bool ℂ) (a u) (c u) = 0 :=
                Finset.prod_eq_zero
                  (Finset.mem_erase.mpr ⟨hvj, Finset.mem_erase.mpr ⟨hvi, Finset.mem_univ v⟩⟩)
                  (Matrix.one_apply_ne hca)
              rw [hzero, mul_zero, zero_mul]
        · intro h; exact absurd (Finset.mem_univ c₀) h
  rw [hsub M (Finset.Subset.refl M)]
  ext a b
  simp only [matchingDensityMatrix, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  have hpow : (1 / 2 : ℂ) ^ (unmatchedVertices M).card *
      ∏ v ∈ unmatchedVertices M, (if a v = b v then (1 : ℂ) else 0) =
      ∏ v ∈ unmatchedVertices M, if a v = b v then (1 / 2 : ℂ) else 0 := by
    rw [← Finset.prod_const (1 / 2 : ℂ), ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ by split_ifs <;> ring
  rw [← hpow]; ring

/-- **Exact edge energy of the matching state `ρ₂`** (`main.tex:390-391`):
`Re Tr(ρ₂ H_e) = 1/4 + (3/4) * 1_{e ∈ M}` for every edge `e ∈ E(G)`. -/
theorem qmcEdgeEnergy_matchingDensityMatrix {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M) {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    (matchingDensityMatrix M * qmcSym2H e).trace.re =
      1 / 4 + (3 / 4 : ℝ) * (if e ∈ M then 1 else 0) := by
  have ⟨hM_edge, hM_disj⟩ := (isEdgeMatching_iff G M).mp hM
  induction e using Sym2.ind with
  | _ i j =>
    have hij : i ≠ j := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
    have hpair : ∀ a : SinglePauli, a ≠ .I →
        (matchingDensityMatrix M * pauliMat (pauliPair a i j (k := 2) (by decide)).1).trace =
          if s(i, j) ∈ M then (-1 : ℂ) else 0 := fun a ha ↦ by
      rw [trace_matchingDensityMatrix_mul_pauliMat hM]
      by_cases hmem : s(i, j) ∈ M
      · simp only [hmem, ↓reduceIte]
        have hU : ∏ u : unmatchedVertices M,
            (if (pauliPair a i j (k := 2) (by decide)).1 u.1 = .I then (1 : ℂ) else 0) = 1 := by
          refine Finset.prod_eq_one fun u _ ↦ ?_
          have hu_not : u.1 ∉ s(i, j) := (Finset.mem_filter.mp u.2).2 s(i, j) hmem
          have hui : u.1 ≠ i := fun h ↦ hu_not (h ▸ Sym2.mem_mk_left i j)
          have huj : u.1 ≠ j := fun h ↦ hu_not (h ▸ Sym2.mem_mk_right i j)
          simp [pauliPair_apply, hij, hui, huj]
        rw [hU, mul_one]
        let e₀ : M := ⟨s(i, j), hmem⟩
        rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ e₀)]
        have hrest : ∏ e ∈ Finset.univ.erase e₀,
            (if (pauliPair a i j (k := 2) (by decide)).1 e.1.out.1 = .I ∧
                (pauliPair a i j (k := 2) (by decide)).1 e.1.out.2 = .I then (1 : ℂ)
              else if (pauliPair a i j (k := 2) (by decide)).1 e.1.out.1 =
                (pauliPair a i j (k := 2) (by decide)).1 e.1.out.2 then (-1 : ℂ) else 0) = 1 := by
          refine Finset.prod_eq_one fun e he' ↦ ?_
          have hne : e.1 ≠ s(i, j) := fun h ↦ (Finset.mem_erase.mp he').1 (Subtype.ext h)
          have hdisj := hM_disj e.1 e.2 s(i, j) hmem hne
          have h1m : e.1.out.1 ∈ e.1 :=
            Eq.mp (congrArg (e.1.out.1 ∈ ·) (Quot.out_eq e.1)) (Sym2.mem_mk_left _ _)
          have h2m : e.1.out.2 ∈ e.1 :=
            Eq.mp (congrArg (e.1.out.2 ∈ ·) (Quot.out_eq e.1)) (Sym2.mem_mk_right _ _)
          have h1i : e.1.out.1 ≠ i := fun h ↦ hdisj i ⟨h ▸ h1m, Sym2.mem_mk_left _ _⟩
          have h1j : e.1.out.1 ≠ j := fun h ↦ hdisj j ⟨h ▸ h1m, Sym2.mem_mk_right _ _⟩
          have h2i : e.1.out.2 ≠ i := fun h ↦ hdisj i ⟨h ▸ h2m, Sym2.mem_mk_left _ _⟩
          have h2j : e.1.out.2 ≠ j := fun h ↦ hdisj j ⟨h ▸ h2m, Sym2.mem_mk_right _ _⟩
          simp [pauliPair_apply, hij, h1i, h1j, h2i, h2j]
        rw [hrest, mul_one]
        have hout : s(e₀.1.out.1, e₀.1.out.2) = s(i, j) := Quot.out_eq s(i, j)
        rw [Sym2.eq_iff] at hout
        rcases hout with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> simp [pauliPair_apply, hij, h1, h2, ha]
      · simp only [hmem, ↓reduceIte]
        by_cases hiU : i ∈ unmatchedVertices M
        · have hzero : ∏ u : unmatchedVertices M,
              (if (pauliPair a i j (k := 2) (by decide)).1 u.1 = .I then (1 : ℂ) else 0) = 0 :=
            Finset.prod_eq_zero (Finset.mem_univ ⟨i, hiU⟩) (by simp [pauliPair_apply, hij, ha])
          rw [hzero, mul_zero]
        · simp only [unmatchedVertices, Finset.mem_filter, Finset.mem_univ, true_and,
            not_forall, Classical.not_not] at hiU
          obtain ⟨e', he'M, hie'⟩ := hiU
          have he'_out : s(e'.out.1, e'.out.2) = e' := Quot.out_eq e'
          have hje' : j ∉ e' := fun hje' ↦ by
            have hie'' : i ∈ s(e'.out.1, e'.out.2) := by rwa [he'_out]
            have hje'' : j ∈ s(e'.out.1, e'.out.2) := by rwa [he'_out]
            rw [Sym2.mem_iff] at hie'' hje''
            have hEq : e' = s(i, j) := by
              rw [← he'_out]
              rcases hie'' with h1 | h1 <;> rcases hje'' with h2 | h2
              · exact absurd (h1.trans h2.symm) hij
              · rw [← h1, ← h2]
              · rw [← h1, ← h2, Sym2.eq_swap]
              · exact absurd (h1.trans h2.symm) hij
            exact hmem (hEq ▸ he'M)
          have hzero : ∏ e : M,
              (if (pauliPair a i j (k := 2) (by decide)).1 e.1.out.1 = .I ∧
                  (pauliPair a i j (k := 2) (by decide)).1 e.1.out.2 = .I then (1 : ℂ)
                else if (pauliPair a i j (k := 2) (by decide)).1 e.1.out.1 =
                  (pauliPair a i j (k := 2) (by decide)).1 e.1.out.2 then (-1 : ℂ) else 0) = 0 := by
            refine Finset.prod_eq_zero (Finset.mem_univ ⟨e', he'M⟩) ?_
            have hmem_out : i ∈ s(e'.out.1, e'.out.2) := by rwa [he'_out]
            have hnot_out : j ∉ s(e'.out.1, e'.out.2) := by rwa [he'_out]
            have h1j : e'.out.1 ≠ j := fun h ↦ hnot_out (h ▸ Sym2.mem_mk_left _ _)
            have h2j : e'.out.2 ≠ j := fun h ↦ hnot_out (h ▸ Sym2.mem_mk_right _ _)
            have hne_out : e'.out.1 ≠ e'.out.2 := by
              have hd := G.not_isDiag_of_mem_edgeSet (hM_edge e' he'M)
              rw [← Quot.out_eq e'] at hd
              exact Sym2.mk_isDiag_iff.not.mp hd
            rw [Sym2.mem_iff] at hmem_out
            rcases hmem_out with h1 | h2
            · have h2i : e'.out.2 ≠ i := fun h ↦ hne_out (h1.symm.trans h.symm)
              simp [pauliPair_apply, hij, ← h1, h2i, h2j, ha]
            · have h1i : e'.out.1 ≠ i := fun h ↦ hne_out (h.trans h2)
              simp [pauliPair_apply, hij, ← h2, h1i, h1j, ha, Ne.symm ha]
          rw [hzero, zero_mul]
    have hI : (matchingDensityMatrix M * 1).trace = 1 := by
      rw [Matrix.mul_one]; exact trace_matchingDensityMatrix hM
    have hX := hpair .X (by decide)
    have hY := hpair .Y (by decide)
    have hZ := hpair .Z (by decide)
    simp only [qmcSym2H_mk, qmcEdgeH_eq, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.mul_sub, Matrix.trace_sub, hI, hX, hY, hZ]
    split_ifs <;> norm_num

/-- Total QMC energy of the matching state `ρ₂` (`main.tex:402-403`):
`Tr(ρ₂ H) = ∑_{e ∈ E} w_e / 4 + (3/4) * matchingWeight w M`. -/
theorem qmcEnergy_matchingDensityMatrix_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M) :
    qmcEnergy G w (matchingDensityMatrix M) =
      (∑ e ∈ G.edgeFinset, w e * (1 / 4 : ℝ)) + (3 / 4 : ℝ) * matchingWeight w M := by
  have ⟨hM_edge, _⟩ := (isEdgeMatching_iff G M).mp hM
  rw [qmcEnergy_eq_sum]
  have hsub : M ⊆ G.edgeFinset := fun e he ↦ SimpleGraph.mem_edgeFinset.mpr (hM_edge e he)
  have hsum_M : ∑ e ∈ G.edgeFinset, w e * ((3 / 4 : ℝ) * (if e ∈ M then 1 else 0)) =
      (3 / 4 : ℝ) * matchingWeight w M := by
    rw [matchingWeight_eq, Finset.mul_sum]
    have hfilt : ∑ e ∈ G.edgeFinset, (if e ∈ M then (3 / 4 : ℝ) * w e else 0) =
        ∑ e ∈ M, (3 / 4 : ℝ) * w e := by
      rw [← Finset.sum_filter]
      congr 1; ext e
      simp only [Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨hsub h, h⟩⟩
    rw [← hfilt]
    refine Finset.sum_congr rfl fun e _ ↦ by split_ifs <;> ring
  calc
    ∑ e ∈ G.edgeFinset, w e * (matchingDensityMatrix M * qmcSym2H e).trace.re
      = ∑ e ∈ G.edgeFinset, (w e * (1 / 4 : ℝ) +
          w e * ((3 / 4 : ℝ) * (if e ∈ M then 1 else 0))) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        rw [qmcEdgeEnergy_matchingDensityMatrix hM he]; ring
    _ = (∑ e ∈ G.edgeFinset, w e * (1 / 4 : ℝ)) +
        ∑ e ∈ G.edgeFinset, w e * ((3 / 4 : ℝ) * (if e ∈ M then 1 else 0)) :=
        Finset.sum_add_distrib
    _ = (∑ e ∈ G.edgeFinset, w e * (1 / 4 : ℝ)) + (3 / 4 : ℝ) * matchingWeight w M := by
        rw [hsum_M]

/-- **SDP fractional matching feasibility** (`main.tex:391-396`):
`(2 h⁺_e)_{e ∈ E}` is a fractional matching satisfying all triangle odd-set constraints. -/
theorem two_mul_sdpHPosEdge_isFractionalMatching (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : LasserreVec V 2} (hv : IsLasserreFeasible 2 v) :
    IsFractionalMatching G (fun e ↦ 2 * sdpHPosEdge v e) := by
  refine ⟨fun e _ ↦ mul_nonneg (by norm_num) (by
    induction e using Sym2.ind with
    | _ i j => simp only [sdpHPosEdge_mk, sdpHPos_eq]; exact le_max_right _ _), fun i ↦ ?_⟩
  rw [← Finset.mul_sum]
  have hstar := star_monogamy_pos G hv i
  simp only [sdpHPosEdge_mk]
  linarith

theorem two_mul_sdpHPosEdge_triangle_le (G : SimpleGraph V) [DecidableRel G.Adj]
    {v : LasserreVec V 2} (hv : IsLasserreFeasible 2 v) (S : Finset V) (hS : S.card = 3) :
    ∑ e ∈ inducedEdges G S, 2 * sdpHPosEdge v e ≤ 1 := by
  obtain ⟨i, j, k, hij, hik, hjk, rfl⟩ := Finset.card_eq_three.mp hS
  have hsub : inducedEdges G {i, j, k} ⊆ {s(i, j), s(j, k), s(i, k)} := by
    intro e he
    have he_edge := (mem_inducedEdges.mp he).1
    have he_sub := (mem_inducedEdges.mp he).2
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he_edge)
      have ha := he_sub a (Sym2.mem_mk_left a b)
      have hb := he_sub b (Sym2.mem_mk_right a b)
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb ⊢
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
      · exact absurd rfl hab
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl Sym2.eq_swap
      · exact absurd rfl hab
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr Sym2.eq_swap)
      · exact Or.inr (Or.inl Sym2.eq_swap)
      · exact absurd rfl hab
  have hnn : ∀ e ∈ ({s(i, j), s(j, k), s(i, k)} : Finset (Sym2 V)),
      0 ≤ 2 * sdpHPosEdge v e := fun e _ ↦ mul_nonneg (by norm_num) (by
    induction e using Sym2.ind with
    | _ a b => simp only [sdpHPosEdge_mk, sdpHPos_eq]; exact le_max_right _ _)
  have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub fun e he _ ↦ hnn e he
  have h12 : s(i, j) ≠ s(j, k) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hij h1; exact hik h1]
  have h13 : s(i, j) ≠ s(i, k) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨_, h2⟩ | ⟨h1, _⟩ <;> [exact hjk h2; exact hik h1]
  have h23 : s(j, k) ≠ s(i, k) := fun h ↦ by
    rcases Sym2.eq_iff.mp h with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact hij h1.symm; exact hjk h1]
  have hsum3 : ∑ e ∈ ({s(i, j), s(j, k), s(i, k)} : Finset (Sym2 V)), 2 * sdpHPosEdge v e =
      2 * (sdpHPos v i j + sdpHPos v j k + sdpHPos v i k) := by
    rw [Finset.sum_insert (by simp [h12, h13]), Finset.sum_insert (by simp [h23]),
      Finset.sum_singleton]
    simp only [sdpHPosEdge_mk]
    ring
  rw [hsum3] at hle
  linarith [triangle_bound hv hij hjk hik]

/-- **Equation `\eqref{eq:energy_matching}`** (`main.tex:401-404`):
For any weighted graph `(G, w)`, feasible level-2 Lasserre solution `v`, and maximum weight
matching `M` of `(G, w)`,
`Tr(ρ₂ H) ≥ ∑_{e ∈ E} w_e (1/4 + (6/5) h⁺_e)`. -/
theorem qmcEnergy_matchingDensityMatrix_ge (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) {v : LasserreVec V 2} (hv : IsLasserreFeasible 2 v)
    {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M)
    (hM_max : matchingWeight w M = maxMatchingWeight G w) :
    ∑ e ∈ G.edgeFinset, w e * (1 / 4 + (6 / 5 : ℝ) * sdpHPosEdge v e) ≤
      qmcEnergy G w (matchingDensityMatrix M) := by
  have hlp : IsMatchingLPFeasible G (fun e ↦ (4 / 5 : ℝ) * (2 * sdpHPosEdge v e)) :=
    matching_approx_four_fifths G (two_mul_sdpHPosEdge_isFractionalMatching G hv)
      (two_mul_sdpHPosEdge_triangle_le G hv)
  have hed := edmonds_matching_lp_le G w hlp
  rw [qmcEnergy_matchingDensityMatrix_eq G w hM, hM_max]
  have hsum : ∑ e ∈ G.edgeFinset, w e * (1 / 4 + (6 / 5 : ℝ) * sdpHPosEdge v e) =
      (∑ e ∈ G.edgeFinset, w e * (1 / 4 : ℝ)) +
        (3 / 4 : ℝ) * ∑ e ∈ G.edgeFinset, w e * ((4 / 5 : ℝ) * (2 * sdpHPosEdge v e)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hsum]
  linarith

/-- **Bipartite matching energy bound** (`main.tex:430-432`):
When `G` is bipartite, `Tr(ρ₂ H) ≥ ∑_{e ∈ E} w_e (1/4 + (3/2) h⁺_e)`. -/
theorem qmcEnergy_matchingDensityMatrix_ge_bipartite (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsBipartite) (w : Sym2 V → ℝ) {v : LasserreVec V 2} (hv : IsLasserreFeasible 2 v)
    {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M)
    (hM_max : matchingWeight w M = maxMatchingWeight G w) :
    ∑ e ∈ G.edgeFinset, w e * (1 / 4 + (3 / 2 : ℝ) * sdpHPosEdge v e) ≤
      qmcEnergy G w (matchingDensityMatrix M) := by
  have hfrac := two_mul_sdpHPosEdge_isFractionalMatching G hv
  have hbip := bipartite_fractionalMatching_le_maxMatchingWeight G hG w hfrac.nonneg hfrac.vertex_le
  rw [qmcEnergy_matchingDensityMatrix_eq G w hM, hM_max]
  have hsum : ∑ e ∈ G.edgeFinset, w e * (1 / 4 + (3 / 2 : ℝ) * sdpHPosEdge v e) =
      (∑ e ∈ G.edgeFinset, w e * (1 / 4 : ℝ)) +
        (3 / 4 : ℝ) * ∑ e ∈ G.edgeFinset, w e * (2 * sdpHPosEdge v e) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hsum]
  linarith

end MatchingState

/-! ### Step 3, Main Theorem (`0.595`), and Bipartite Remark (`0.606`) -/

section MainTheorem

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- **Algorithm 1 output state `σ`** (`main.tex:216`): chooses whichever of the rounded product
state `ρ₁(R)` and the matching state `ρ₂(M)` achieves greater QMC energy. -/
noncomputable def algorithmOutputState (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (v : LasserreVec V 2)
    (R : Fin 3 → EuclideanSpace ℝ (Fin 3 × PauliLe V 2))
    (M : Finset (Sym2 V)) : Matrix (V → Bool) (V → Bool) ℂ :=
  if qmcEnergy G w (matchingDensityMatrix M) ≤ qmcEnergy G w (step1ProductState v R)
  then step1ProductState v R
  else matchingDensityMatrix M

theorem isDensityMatrix_algorithmOutputState (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (v : LasserreVec V 2)
    (R : Fin 3 → EuclideanSpace ℝ (Fin 3 × PauliLe V 2))
    {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M) :
    Cslib.Quantum.IsDensityMatrix (algorithmOutputState G w v R M) := by
  unfold algorithmOutputState
  split_ifs
  · exact isDensityMatrix_step1ProductState v R
  · exact isDensityMatrix_matchingDensityMatrix hM

theorem qmcEnergy_algorithmOutputState (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (v : LasserreVec V 2)
    (R : Fin 3 → EuclideanSpace ℝ (Fin 3 × PauliLe V 2))
    (M : Finset (Sym2 V)) :
    qmcEnergy G w (algorithmOutputState G w v R M) =
      max (qmcEnergy G w (step1ProductState v R)) (qmcEnergy G w (matchingDensityMatrix M)) := by
  unfold algorithmOutputState
  split_ifs with h
  · exact (max_eq_left h).symm
  · exact (max_eq_right (le_of_lt (lt_of_not_ge h))).symm

theorem integrable_qmcEnergy_algorithmOutputState (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (v : LasserreVec V 2) (M : Finset (Sym2 V)) :
    Integrable (fun R ↦ qmcEnergy G w (algorithmOutputState G w v R M))
      (gaussianMatrixMeasure (Fin 3 × PauliLe V 2)) := by
  simp_rw [qmcEnergy_algorithmOutputState]
  exact (integrable_qmcEnergy_step1ProductState G w v).sup (integrable_const _)

private theorem convex_comb_le_expected_output (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (v : LasserreVec V 2) (M : Finset (Sym2 V))
    {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    p * (∫ R, qmcEnergy G w (step1ProductState v R)
          ∂gaussianMatrixMeasure (Fin 3 × PauliLe V 2)) +
      (1 - p) * qmcEnergy G w (matchingDensityMatrix M) ≤
    ∫ R, qmcEnergy G w (algorithmOutputState G w v R M)
      ∂gaussianMatrixMeasure (Fin 3 × PauliLe V 2) := by
  let μ := gaussianMatrixMeasure (Fin 3 × PauliLe V 2)
  have hf := integrable_qmcEnergy_step1ProductState G w v
  have hmax := integrable_qmcEnergy_algorithmOutputState G w v M
  have hconst : Integrable (fun _ : Fin 3 → EuclideanSpace ℝ (Fin 3 × PauliLe V 2) ↦
      (1 - p) * qmcEnergy G w (matchingDensityMatrix M)) μ := integrable_const _
  have hpt : ∀ R, p * qmcEnergy G w (step1ProductState v R) +
      (1 - p) * qmcEnergy G w (matchingDensityMatrix M) ≤
      qmcEnergy G w (algorithmOutputState G w v R M) := fun R ↦ by
    rw [qmcEnergy_algorithmOutputState]
    have h1 : qmcEnergy G w (step1ProductState v R) ≤
        max (qmcEnergy G w (step1ProductState v R)) (qmcEnergy G w (matchingDensityMatrix M)) :=
      le_max_left _ _
    have h2 : qmcEnergy G w (matchingDensityMatrix M) ≤
        max (qmcEnergy G w (step1ProductState v R)) (qmcEnergy G w (matchingDensityMatrix M)) :=
      le_max_right _ _
    nlinarith
  have hmono := MeasureTheory.integral_mono ((hf.const_mul p).add hconst) hmax hpt
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add (hf.const_mul p) hconst, integral_const_mul, integral_const,
    probReal_univ, one_smul] at hmono
  exact hmono

/-- **Main Theorem (SDP form)** (`main.tex:362-428`):
For any nonnegatively weighted graph `(G, w)`, any feasible level-2 Lasserre SDP solution `v`,
and any maximum weight matching `M` of `(G, w)`, the expected QMC energy of Algorithm 1 is at
least `0.595` times the level-2 Lasserre SDP objective `sdpObj G w v`. -/
theorem main_theorem_sdp (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e)
    {v : LasserreVec V 2} (hv : IsLasserreFeasible 2 v)
    {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M)
    (hM_max : matchingWeight w M = maxMatchingWeight G w) :
    (595 / 1000 : ℝ) * sdpObj G w v ≤
      ∫ R, qmcEnergy G w (algorithmOutputState G w v R M)
        ∂gaussianMatrixMeasure (Fin 3 × PauliLe V 2) := by
  have hcomb := convex_comb_le_expected_output G w v M (p := 674 / 1000)
    (by norm_num) (by norm_num)
  have hstep1 := expected_qmcEnergy_step1ProductState G w hv.toIsLiteralLasserreFeasible
  have hstep2 := qmcEnergy_matchingDensityMatrix_ge G w hv hM hM_max
  have hle_sum :
      ∑ e ∈ G.edgeFinset, w e * ((595 / 1000 : ℝ) * sdpGEdge v e) ≤
      (674 / 1000 : ℝ) * (∑ e ∈ G.edgeFinset, w e * ((1 - f3 (gpInnerEdge v e)) / 4)) +
      (326 / 1000 : ℝ) *
        (∑ e ∈ G.edgeFinset, w e * (1 / 4 + (6 / 5 : ℝ) * sdpHPosEdge v e)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
      have hbds := gpVec_inner_bounds hv hij
      have hpt := approx_ratio_pointwise_595 hbds.1 hbds.2
      simp only [sdpGEdge_mk, gpInnerEdge_mk, sdpHPosEdge_mk]
      rw [sdpG_eq_gpVec hv.toIsLiteralLasserreFeasible, sdpHPos_eq,
        sdpH_eq_gpVec hv.toIsLiteralLasserreFeasible, max_comm]
      have hwe := hw s(i, j) he
      nlinarith
  have hobj : (595 / 1000 : ℝ) * sdpObj G w v =
      ∑ e ∈ G.edgeFinset, w e * ((595 / 1000 : ℝ) * sdpGEdge v e) := by
    rw [sdpObj_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hobj]
  have h1m : (1 : ℝ) - 674 / 1000 = 326 / 1000 := by norm_num
  rw [hstep1, h1m] at hcomb
  linarith

/-- **Main Theorem** (`main.tex:362-428`):
Algorithm 1 gives a `0.595`-approximation to the maximum Quantum Max Cut energy `λ_max(H)` on
every nonnegatively weighted input graph `(G, w)`. -/
theorem main_theorem (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e)
    {v : LasserreVec V 2} (hv : IsLasserreFeasible 2 v)
    (hopt : ∀ v' : LasserreVec V 2, IsLasserreFeasible 2 v' → sdpObj G w v' ≤ sdpObj G w v)
    {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M)
    (hM_max : matchingWeight w M = maxMatchingWeight G w) :
    (595 / 1000 : ℝ) * qmcMaxEnergy G w ≤
      ∫ R, qmcEnergy G w (algorithmOutputState G w v R M)
        ∂gaussianMatrixMeasure (Fin 3 × PauliLe V 2) := by
  have hmax := qmcMaxEnergy_le_optimal_sdpObj G w hopt
  have hsdp := main_theorem_sdp G w hw hv hM hM_max
  linarith

/-- Deterministic existence consequence of the Main Theorem: every nonnegatively weighted graph
admits a valid density matrix `ρ` (an output of Algorithm 1) with QMC energy at least
`0.595 * qmcMaxEnergy G w`. -/
theorem exists_densityMatrix_approx_595 (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e) :
    ∃ ρ : Matrix (V → Bool) (V → Bool) ℂ, Cslib.Quantum.IsDensityMatrix ρ ∧
      (595 / 1000 : ℝ) * qmcMaxEnergy G w ≤ qmcEnergy G w ρ := by
  obtain ⟨v, hv, hopt⟩ := exists_optimal_lasserre G w
  obtain ⟨M, hM, hM_max, _⟩ := exists_maxWeightMatching G w
  have hexp := main_theorem G w hw hv hopt hM hM_max
  by_contra hnone
  push Not at hnone
  have hlt : ∀ R, qmcEnergy G w (algorithmOutputState G w v R M) <
      (595 / 1000 : ℝ) * qmcMaxEnergy G w := fun R ↦
    hnone _ (isDensityMatrix_algorithmOutputState G w v R hM)
  have hle : ∫ R, qmcEnergy G w (algorithmOutputState G w v R M)
        ∂gaussianMatrixMeasure (Fin 3 × PauliLe V 2) ≤
      (595 / 1000 : ℝ) * qmcMaxEnergy G w := by
    have hm := MeasureTheory.integral_mono (integrable_qmcEnergy_algorithmOutputState G w v M)
      (integrable_const ((595 / 1000 : ℝ) * qmcMaxEnergy G w)) (fun R ↦ le_of_lt (hlt R))
    simpa using hm
  have hdiff_int : Integrable (fun R ↦ (595 / 1000 : ℝ) * qmcMaxEnergy G w -
      qmcEnergy G w (algorithmOutputState G w v R M))
      (gaussianMatrixMeasure (Fin 3 × PauliLe V 2)) :=
    (integrable_const _).sub (integrable_qmcEnergy_algorithmOutputState G w v M)
  have hdiff_pos : 0 < ∫ R, ((595 / 1000 : ℝ) * qmcMaxEnergy G w -
      qmcEnergy G w (algorithmOutputState G w v R M))
      ∂gaussianMatrixMeasure (Fin 3 × PauliLe V 2) := by
    rw [integral_pos_iff_support_of_nonneg (fun R ↦ sub_nonneg.mpr (le_of_lt (hlt R))) hdiff_int]
    have hsupp : Function.support (fun R ↦ (595 / 1000 : ℝ) * qmcMaxEnergy G w -
        qmcEnergy G w (algorithmOutputState G w v R M)) = Set.univ := by
      ext R; simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact ne_of_gt (sub_pos.mpr (hlt R))
    rw [hsupp, measure_univ]
    exact zero_lt_one
  rw [integral_sub (integrable_const _) (integrable_qmcEnergy_algorithmOutputState G w v M),
    integral_const, probReal_univ, one_smul] at hdiff_pos
  linarith

/-- **Bipartite Remark (SDP form)** (`main.tex:430-432`):
When `G` is bipartite, Algorithm 1 achieves a `0.606`-approximation relative to the level-2
Lasserre SDP objective `sdpObj G w v`. -/
theorem bipartite_approx_ratio_sdp (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsBipartite) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e)
    {v : LasserreVec V 2} (hv : IsLasserreFeasible 2 v)
    {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M)
    (hM_max : matchingWeight w M = maxMatchingWeight G w) :
    (606 / 1000 : ℝ) * sdpObj G w v ≤
      ∫ R, qmcEnergy G w (algorithmOutputState G w v R M)
        ∂gaussianMatrixMeasure (Fin 3 × PauliLe V 2) := by
  have hcomb := convex_comb_le_expected_output G w v M (p := 744 / 1000)
    (by norm_num) (by norm_num)
  have hstep1 := expected_qmcEnergy_step1ProductState G w hv.toIsLiteralLasserreFeasible
  have hstep2 := qmcEnergy_matchingDensityMatrix_ge_bipartite G hG w hv hM hM_max
  have hle_sum :
      ∑ e ∈ G.edgeFinset, w e * ((606 / 1000 : ℝ) * sdpGEdge v e) ≤
      (744 / 1000 : ℝ) * (∑ e ∈ G.edgeFinset, w e * ((1 - f3 (gpInnerEdge v e)) / 4)) +
      (256 / 1000 : ℝ) *
        (∑ e ∈ G.edgeFinset, w e * (1 / 4 + (3 / 2 : ℝ) * sdpHPosEdge v e)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun e he ↦ ?_
    induction e using Sym2.ind with
    | _ i j =>
      have hij : i ≠ j := G.ne_of_adj (SimpleGraph.mem_edgeFinset.mp he)
      have hbds := gpVec_inner_bounds hv hij
      have hpt := approx_ratio_pointwise_606 hbds.1 hbds.2
      simp only [sdpGEdge_mk, gpInnerEdge_mk, sdpHPosEdge_mk]
      rw [sdpG_eq_gpVec hv.toIsLiteralLasserreFeasible, sdpHPos_eq,
        sdpH_eq_gpVec hv.toIsLiteralLasserreFeasible, max_comm]
      have hwe := hw s(i, j) he
      nlinarith
  have hobj : (606 / 1000 : ℝ) * sdpObj G w v =
      ∑ e ∈ G.edgeFinset, w e * ((606 / 1000 : ℝ) * sdpGEdge v e) := by
    rw [sdpObj_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ ↦ by ring
  rw [hobj]
  have h1m : (1 : ℝ) - 744 / 1000 = 256 / 1000 := by norm_num
  rw [hstep1, h1m] at hcomb
  linarith

/-- **Bipartite Remark** (`main.tex:430-432`):
When `G` is bipartite, Algorithm 1 gives a `0.606`-approximation to `λ_max(H)`. -/
theorem bipartite_approx_ratio (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsBipartite) (w : Sym2 V → ℝ) (hw : ∀ e ∈ G.edgeFinset, 0 ≤ w e)
    {v : LasserreVec V 2} (hv : IsLasserreFeasible 2 v)
    (hopt : ∀ v' : LasserreVec V 2, IsLasserreFeasible 2 v' → sdpObj G w v' ≤ sdpObj G w v)
    {M : Finset (Sym2 V)} (hM : IsEdgeMatching G M)
    (hM_max : matchingWeight w M = maxMatchingWeight G w) :
    (606 / 1000 : ℝ) * qmcMaxEnergy G w ≤
      ∫ R, qmcEnergy G w (algorithmOutputState G w v R M)
        ∂gaussianMatrixMeasure (Fin 3 × PauliLe V 2) := by
  have hmax := qmcMaxEnergy_le_optimal_sdpObj G w hopt
  have hsdp := bipartite_approx_ratio_sdp G hG w hw hv hM hM_max
  linarith

end MainTheorem

/-! ### Definition 2: Classical and quantum optimization algorithms (`main.tex:121-131`) -/

section Definition2

/-- Mode of the prover `P` or verifier `V` (`cc`, `qc`, `cq`, or `qq`, `main.tex:132`). -/
inductive AlgorithmMode : Type
  | classical
  | quantum
  deriving DecidableEq, Repr

/-- Valid witness states of `m` qubits: computational basis states `|z⟩` for classical mode, and
arbitrary unit quantum states `‖w‖ = 1` for quantum mode (`main.tex:126-132`). -/
def IsValidWitness (mode : AlgorithmMode) (m : ℕ) (w : Cslib.Quantum.Qubits m) : Prop :=
  match mode with
  | .classical => ∃ z : Fin m → Bool, w = Cslib.Quantum.ket z
  | .quantum => ‖w‖ = 1

/-- **Definition 2** (`main.tex:121-131`):
Given an objective function `f` mapping an `n`-qubit density matrix to a real number (with maximum
value `maxF = sSup { f ρ | IsDensityMatrix ρ }`), a pair `(P, V)` of polynomial-time classical or
quantum algorithms (`proverMode`, `verifierMode`) maximizes `f` on input encoding `x` of length
`n` to value `ν` with polynomial promise gap `1 / p(n)` if:
1(a) `maxF ≥ ν` implies existence of a valid witness `|w⟩` accepted by `V` with probability ≥ `2/3`;
1(b) `maxF ≤ ν - 1 / p(n)` implies every valid witness `|w⟩` is accepted with probability ≤ `1/3`;
2. `P` outputs a valid witness `|w'⟩` accepted by `V` with probability ≥ `2/3`. -/
structure QuantumOptMaximizes
    (proverMode verifierMode : AlgorithmMode)
    (n : ℕ) (x : List Bool)
    (f : Matrix (Fin n → Bool) (Fin n → Bool) ℂ → ℝ)
    (ν : ℝ) (p : Polynomial ℕ)
    (V : Cslib.Quantum.UniformVerifierFamily)
    (w_prover : Cslib.Quantum.Qubits (V.witnessLength x.length)) : Prop where
  /-- Positivity of the polynomial promise denominator `p(n)`. -/
  poly_pos : 0 < p.eval n
  /-- Completeness (1a): when `max f ≥ ν`, some valid witness is accepted with prob. ≥ 2/3. -/
  completeness :
    ν ≤ sSup { r : ℝ | ∃ ρ, Cslib.Quantum.IsDensityMatrix ρ ∧ f ρ = r } →
    ∃ w : Cslib.Quantum.Qubits (V.witnessLength x.length),
      IsValidWitness verifierMode (V.witnessLength x.length) w ∧
      (2 / 3 : ℝ) ≤ V.acceptProb x w
  /-- Soundness (1b): when `max f ≤ ν - 1 / p(n)`, every valid witness is accepted with
  prob. ≤ 1/3. -/
  soundness :
    sSup { r : ℝ | ∃ ρ, Cslib.Quantum.IsDensityMatrix ρ ∧ f ρ = r } ≤
      ν - ((p.eval n : ℕ) : ℝ)⁻¹ →
    ∀ w : Cslib.Quantum.Qubits (V.witnessLength x.length),
      IsValidWitness verifierMode (V.witnessLength x.length) w →
      V.acceptProb x w ≤ 1 / 3
  /-- Prover guarantee (2): `P` outputs a valid witness accepted with prob. ≥ 2/3. -/
  prover_valid : IsValidWitness proverMode (V.witnessLength x.length) w_prover
  prover_accepts : (2 / 3 : ℝ) ≤ V.acceptProb x w_prover

/-- Non-vacuity witness for Definition 2 (`QuantumOptMaximizes`): there exists a uniform verifier
family `V` realizing `QuantumOptMaximizes .classical .classical` on a 2-qubit QMC objective with
genuine positive maximum energy. -/
theorem quantumOptMaximizes_nonvacuity :
    ∃ (V : Cslib.Quantum.UniformVerifierFamily)
      (w_prover : Cslib.Quantum.Qubits (V.witnessLength 1)),
      QuantumOptMaximizes .classical .classical 2 [true]
        (qmcEnergy (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1))
        (1 / 2) (Polynomial.C 4) V w_prover := by
  obtain ⟨F, hF⟩ := Cslib.Complexity.exists_uniformCircuitFamily
    (enc := Turing.MultiTapeTM.encBool) (f := fun b : Bool ↦ b)
    Turing.MultiTapeTM.ComputableInPolyTime.id'
  let V := Cslib.Quantum.UniformVerifierFamily.ofCircuitFamily F
  have hx : Turing.MultiTapeTM.encBool true = [true] := Turing.MultiTapeTM.encBool_apply true
  have hacc : F.acceptProb [true] = 1 := by simpa [hx] using hF true
  let w₀ : Cslib.Quantum.Qubits (V.witnessLength [true].length) := Cslib.Quantum.ket default
  have hw₀_acc : V.acceptProb [true] w₀ = 1 := by
    change (Cslib.Quantum.UniformVerifierFamily.ofCircuitFamily F).acceptProb [true]
      (Cslib.Quantum.ket default) = 1
    rw [Cslib.Quantum.UniformVerifierFamily.acceptProb_ofCircuitFamily, Cslib.Quantum.norm_ket,
      one_pow, one_mul, hacc]
  have hmax_ge : (1 : ℝ) ≤ qmcMaxEnergy (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) := by
    let M : Finset (Sym2 (Fin 2)) := {s(0, 1)}
    have hM : IsEdgeMatching (⊤ : SimpleGraph (Fin 2)) M := by
      rw [isEdgeMatching_iff]
      refine ⟨fun e he ↦ ?_, fun e₁ he₁ e₂ he₂ hne ↦ ?_⟩
      · rw [Finset.mem_singleton.mp he]; decide
      · rw [Finset.mem_singleton.mp he₁, Finset.mem_singleton.mp he₂] at hne; exact absurd rfl hne
    have hene : qmcEnergy (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) (matchingDensityMatrix M) = 1 := by
      rw [qmcEnergy_matchingDensityMatrix_eq _ _ hM]
      have hedge : (⊤ : SimpleGraph (Fin 2)).edgeFinset = {s(0, 1)} := by
        ext e; induction e using Sym2.ind with
        | _ a b => fin_cases a <;> fin_cases b <;> decide
      simp [hedge, matchingWeight_eq, M]
      norm_num
    calc (1 : ℝ)
      _ = qmcEnergy (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) (matchingDensityMatrix M) := hene.symm
      _ ≤ qmcMaxEnergy (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) :=
        qmcEnergy_le_qmcMaxEnergy _ _ (isDensityMatrix_matchingDensityMatrix hM)
  refine ⟨V, w₀, ?_⟩
  refine ⟨by simp, fun _ ↦ ⟨w₀, ⟨default, rfl⟩, by linarith⟩, fun hle ↦ ?_,
    ⟨default, rfl⟩, by linarith⟩
  have hq : sSup { r : ℝ | ∃ ρ, Cslib.Quantum.IsDensityMatrix ρ ∧
      qmcEnergy (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) ρ = r } =
      qmcMaxEnergy (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) :=
    (qmcMaxEnergy_eq (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1)).symm
  rw [hq] at hle
  simp only [Polynomial.eval_C, Nat.cast_ofNat] at hle
  linarith

end Definition2

/-! ### Joint non-vacuity witnesses for the Main Theorem and Bipartite Remark -/

section NonVacuity

private theorem qmcMaxEnergy_pos_unit {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hne : G.edgeFinset.Nonempty) :
    0 < qmcMaxEnergy G (fun _ ↦ 1) := by
  have hge := qmcEnergy_le_qmcMaxEnergy G (fun _ ↦ 1)
    (isDensityMatrix_matchingDensityMatrix (isEdgeMatching_empty G))
  rw [qmcEnergy_matchingDensityMatrix_eq G (fun _ ↦ 1) (isEdgeMatching_empty G),
    matchingWeight_eq, Finset.sum_empty, mul_zero, add_zero] at hge
  have hsum_pos : 0 < ∑ _e ∈ G.edgeFinset, (1 : ℝ) * (1 / 4 : ℝ) :=
    Finset.sum_pos (fun _ _ ↦ by norm_num) hne
  linarith

/-- Unconditional joint-hypothesis non-vacuity witness for `main_theorem` on `K_3` (`Fin 3`)
with unit edge weights and strictly positive maximum QMC energy. -/
theorem main_theorem_nonvacuity :
    ∃ (v : LasserreVec (Fin 3) 2) (M : Finset (Sym2 (Fin 3))),
      IsLasserreFeasible 2 v ∧
      (∀ v' : LasserreVec (Fin 3) 2, IsLasserreFeasible 2 v' →
        sdpObj (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) v' ≤
          sdpObj (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) v) ∧
      IsEdgeMatching (⊤ : SimpleGraph (Fin 3)) M ∧
      matchingWeight (fun _ ↦ 1) M = maxMatchingWeight (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) ∧
      0 < qmcMaxEnergy (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) ∧
      (595 / 1000 : ℝ) * qmcMaxEnergy (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) ≤
        ∫ R, qmcEnergy (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1)
          (algorithmOutputState (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1) v R M)
          ∂gaussianMatrixMeasure (Fin 3 × PauliLe (Fin 3) 2) := by
  obtain ⟨v, hv, hopt⟩ := exists_optimal_lasserre (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1)
  obtain ⟨M, hM, hM_max, _⟩ := exists_maxWeightMatching (⊤ : SimpleGraph (Fin 3)) (fun _ ↦ 1)
  exact ⟨v, M, hv, hopt, hM, hM_max, qmcMaxEnergy_pos_unit _ ⟨s(0, 1), by simp⟩,
    main_theorem _ _ (fun _ _ ↦ by norm_num) hv hopt hM hM_max⟩

/-- Unconditional joint-hypothesis non-vacuity witness for `bipartite_approx_ratio` on `K_2`
(`Fin 2`) with unit edge weight, verified `IsBipartite`, and strictly positive maximum energy. -/
theorem bipartite_approx_ratio_nonvacuity :
    ∃ (v : LasserreVec (Fin 2) 2) (M : Finset (Sym2 (Fin 2))),
      (⊤ : SimpleGraph (Fin 2)).IsBipartite ∧
      IsLasserreFeasible 2 v ∧
      (∀ v' : LasserreVec (Fin 2) 2, IsLasserreFeasible 2 v' →
        sdpObj (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) v' ≤
          sdpObj (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) v) ∧
      IsEdgeMatching (⊤ : SimpleGraph (Fin 2)) M ∧
      matchingWeight (fun _ ↦ 1) M = maxMatchingWeight (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) ∧
      0 < qmcMaxEnergy (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) ∧
      (606 / 1000 : ℝ) * qmcMaxEnergy (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) ≤
        ∫ R, qmcEnergy (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1)
          (algorithmOutputState (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1) v R M)
          ∂gaussianMatrixMeasure (Fin 3 × PauliLe (Fin 2) 2) := by
  have hbip : (⊤ : SimpleGraph (Fin 2)).IsBipartite := ⟨⟨fun i ↦ i, fun hab ↦ hab⟩⟩
  obtain ⟨v, hv, hopt⟩ := exists_optimal_lasserre (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1)
  obtain ⟨M, hM, hM_max, _⟩ := exists_maxWeightMatching (⊤ : SimpleGraph (Fin 2)) (fun _ ↦ 1)
  exact ⟨v, M, hbip, hv, hopt, hM, hM_max, qmcMaxEnergy_pos_unit _ ⟨s(0, 1), by simp⟩,
    bipartite_approx_ratio _ hbip _ (fun _ _ ↦ by norm_num) hv hopt hM hM_max⟩

end NonVacuity

end Papers.arxiv_2401_03616
