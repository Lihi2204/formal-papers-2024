module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Massimiliano Berti, Alberto Maspero, Paolo
   Ventura, "First isola of modulational instability of Stokes waves in deep water",
   arXiv:2401.14689, https://arxiv.org/abs/2401.14689. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Data.Finset.NatAntidiagonal
public import Papers.arxiv_2401_14689.Defs
public import Papers.arxiv_2401_14689.OperatorJets
public import Papers.arxiv_2401_14689.EntanglementCoeffs
public import Papers.arxiv_2401_14689.EntanglementEvaluation
public import Papers.arxiv_2401_14689.ProjectorJets

/-!
# Symmetrized Hamiltonian Jets `kBJetOp` / `kBDegOp` and Fourier Harmonic Parity

Section 4 of Berti–Maspero–Ventura (`arXiv:2401.14689`, `PD7.tex` L1852–1950):
projected Hermitian symmetrization `symP0`, fourth-order Taylor jet operators
`\mathfrak{B}_{i,n}` (`kBInnerJetOp`, `kBJetOp`) and homogeneous degree-`k` jets `kBDegOp`
(`upto4exp`: `ordini012`, `ordine3`, `ordine4`), and Fourier harmonic parity (`P evodd`, `kB evodd`)
for the resolvent, contour operator `\mathcal{P}`, projector Taylor jets `PJetXY` / `PJetY`,
`symP0`, and `kBJetOp`. See `EntanglementEvaluation` (`lem:entexp`, `rem:res`) and
`ProjectorJets` (`remarkinoid`, `PJetXY`, `PDegXY`, `PJetY`, `PDegY`, `PJetModeXY`).
-/

public section

noncomputable section

namespace Papers.arxiv_2401_14689

open Complex Filter TauCeti
open scoped Topology ComplexConjugate Interval

/-! ### 1. Projected Hermitian symmetrization `symP0` -/

/-- Projected Hermitian symmetrization `P₀^* \mathbf{Sym}[M] P₀ : X →L[ℂ] X` (`upto4exp`). -/
def symP0 (p : ℕ) (r : ℝ) (M : YSpace →L[ℂ] XSpace) : XSpace →L[ℂ] XSpace :=
  let T := (inclYX.comp (calP p r [])).adjoint.comp (M.comp (calP p r []))
  (1 / 2 : ℂ) • (T + T.adjoint)

theorem symP0_def (p : ℕ) (r : ℝ) (M : YSpace →L[ℂ] XSpace) :
    symP0 p r M =
      let T := (inclYX.comp (calP p r [])).adjoint.comp (M.comp (calP p r []))
      (1 / 2 : ℂ) • (T + T.adjoint) := by
  rfl

@[simp] theorem symP0_zero (p : ℕ) (r : ℝ) :
    symP0 p r (0 : YSpace →L[ℂ] XSpace) = 0 := by
  simp [symP0_def]

theorem symP0_add (p : ℕ) (r : ℝ) (M₁ M₂ : YSpace →L[ℂ] XSpace) :
    symP0 p r (M₁ + M₂) = symP0 p r M₁ + symP0 p r M₂ := by
  simp only [symP0_def, ContinuousLinearMap.add_comp, ContinuousLinearMap.comp_add, map_add,
    smul_add]
  abel

theorem symP0_neg (p : ℕ) (r : ℝ) (M : YSpace →L[ℂ] XSpace) :
    symP0 p r (-M) = -symP0 p r M := by
  simp only [symP0_def, ContinuousLinearMap.neg_comp, ContinuousLinearMap.comp_neg, map_neg,
    ← neg_add, smul_neg]

theorem symP0_sub (p : ℕ) (r : ℝ) (M₁ M₂ : YSpace →L[ℂ] XSpace) :
    symP0 p r (M₁ - M₂) = symP0 p r M₁ - symP0 p r M₂ := by
  rw [sub_eq_add_neg, symP0_add, symP0_neg, ← sub_eq_add_neg]

theorem symP0_real_smul (p : ℕ) (r : ℝ) (c : ℝ) (M : YSpace →L[ℂ] XSpace) :
    symP0 p r ((c : ℂ) • M) = (c : ℂ) • symP0 p r M := by
  simp only [symP0_def, ContinuousLinearMap.smul_comp, ContinuousLinearMap.comp_smul,
    ContinuousLinearMap.adjoint.map_smulₛₗ, Complex.conj_ofReal]
  rw [← smul_add, smul_comm]

theorem symP0_real_sum {ι : Type*} (p : ℕ) (r : ℝ) (S : Finset ι) (c : ι → ℝ)
    (F : ι → YSpace →L[ℂ] XSpace) :
    symP0 p r (∑ x ∈ S, (c x : ℂ) • F x) = ∑ x ∈ S, (c x : ℂ) • symP0 p r (F x) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a S ha ih =>
    rw [Finset.sum_insert ha, symP0_add, symP0_real_smul, ih, Finset.sum_insert ha]

theorem symP0_eq_of_sesqForm_symm (p : ℕ) (r : ℝ) {M : YSpace →L[ℂ] XSpace}
    (hM : ∀ u v : YSpace, sesqForm (M u) (inclYX v) = sesqForm (inclYX u) (M v)) :
    symP0 p r M = (inclYX.comp (calP p r [])).adjoint.comp (M.comp (calP p r [])) := by
  let P0X := inclYX.comp (calP p r [])
  let T := P0X.adjoint.comp (M.comp (calP p r []))
  have hTadj : T.adjoint = T := by
    symm; rw [ContinuousLinearMap.eq_adjoint_iff]; intro x y
    change inner ℂ (P0X.adjoint (M (calP p r [] x))) y =
      inner ℂ x (P0X.adjoint (M (calP p r [] y)))
    rw [ContinuousLinearMap.adjoint_inner_left, ContinuousLinearMap.adjoint_inner_right]
    have h1 := hM (calP p r [] y) (calP p r [] x)
    simpa only [sesqForm_def, P0X, ContinuousLinearMap.comp_apply] using h1.symm
  change (1 / 2 : ℂ) • (T + T.adjoint) = T
  rw [hTadj, ← two_smul ℂ T, smul_smul]
  norm_num

/-- Evaluation of `(symP0 p r M u, v)` on `P₀`-invariant vectors `u, v \in Y`. -/
theorem sesqForm_symP0_fEig (p : ℕ) (r : ℝ) (M : YSpace →L[ℂ] XSpace) {u v : YSpace}
    (hu : P0_Y p r u = u) (hv : P0_Y p r v = v) :
    sesqForm (symP0 p r M (inclYX u)) (inclYX v) =
      (1 / 2 : ℂ) * sesqForm (M u) (inclYX v) +
        (1 / 2 : ℂ) * sesqForm (inclYX u) (M v) := by
  let P0X := inclYX.comp (calP p r [])
  let T := P0X.adjoint.comp (M.comp (calP p r []))
  have hval : ∀ {a b : YSpace}, P0_Y p r a = a → P0_Y p r b = b →
      sesqForm (T (inclYX a)) (inclYX b) = sesqForm (M a) (inclYX b) := by
    intro a b ha hb
    have ha' : calP p r [] (inclYX a) = a := by
      simpa only [P0_Y_def, ContinuousLinearMap.comp_apply] using ha
    have hb' : P0X (inclYX b) = inclYX b := by
      change inclYX (calP p r [] (inclYX b)) = inclYX b
      simpa only [P0_Y_def, ContinuousLinearMap.comp_apply] using congrArg inclYX hb
    rw [sesqForm_def]
    change inner ℂ (inclYX b) (P0X.adjoint (M (calP p r [] (inclYX a)))) = _
    rw [ContinuousLinearMap.adjoint_inner_right, ha', hb', ← sesqForm_def]
  have hadj : sesqForm (T.adjoint (inclYX u)) (inclYX v) = sesqForm (inclYX u) (M v) := by
    rw [sesqForm_def, ContinuousLinearMap.adjoint_inner_right, ← sesqForm_def,
      sesqForm_symm, hval hv hu, sesqForm_symm, star_star]
  change sesqForm (((1 / 2 : ℂ) • (T + T.adjoint)) (inclYX u)) (inclYX v) = _
  rw [smul_apply, add_apply, sesqForm_smul_left, sesqForm_add_left, hval hu hv, hadj, mul_add]

/-! ### 2. Symmetrized Hamiltonian jets `kBJetOp` and `kBDegOp` (`upto4exp`) -/

/-- Unsymmetrized bivariate `(i, n)` jet operator inside `\mathbf{Sym}[\dots]` in `(upto4exp)`
(`ordini012`, `ordine3`, `ordine4`) for `i + n ≤ 4` (`0` for `i + n > 4`). -/
def kBInnerJetOp (p : ℕ) (r : ℝ) (i n : ℕ) : YSpace →L[ℂ] XSpace :=
  let Q1P (i' n' : ℕ) : YSpace →L[ℂ] YSpace := (1 - P0_Y p r).comp (PJetY p r i' n')
  let P0P (i' n' : ℕ) : YSpace →L[ℂ] YSpace := (P0_Y p r).comp (PJetY p r i' n')
  match i + n with
  | 0 => BJetOp p i n
  | 1 => BJetOp p i n
  | 2 => BJetOp p i n + bivCompSum 1 (BJetOp p) (PJetY p r) i n
  | 3 =>
    BJetOp p i n + bivCompSum 2 (BJetOp p) (PJetY p r) i n +
      bivCompSum 1 (BJetOp p) Q1P i n
  | 4 =>
    BJetOp p i n + bivCompSum 3 (BJetOp p) (PJetY p r) i n +
      bivCompSum 2 (BJetOp p) Q1P i n + bivCompSum 1 (BJetOp p) Q1P i n -
      bivCompSum 1 (BJetOp p) (bivCompSum 1 (PJetY p r) P0P) i n
  | _ + 5 => 0

theorem kBInnerJetOp_def (p : ℕ) (r : ℝ) (i n : ℕ) :
    kBInnerJetOp p r i n =
      let Q1P (i' n' : ℕ) : YSpace →L[ℂ] YSpace := (1 - P0_Y p r).comp (PJetY p r i' n')
      let P0P (i' n' : ℕ) : YSpace →L[ℂ] YSpace := (P0_Y p r).comp (PJetY p r i' n')
      match i + n with
      | 0 => BJetOp p i n
      | 1 => BJetOp p i n
      | 2 => BJetOp p i n + bivCompSum 1 (BJetOp p) (PJetY p r) i n
      | 3 =>
        BJetOp p i n + bivCompSum 2 (BJetOp p) (PJetY p r) i n +
          bivCompSum 1 (BJetOp p) Q1P i n
      | 4 =>
        BJetOp p i n + bivCompSum 3 (BJetOp p) (PJetY p r) i n +
          bivCompSum 2 (BJetOp p) Q1P i n + bivCompSum 1 (BJetOp p) Q1P i n -
          bivCompSum 1 (BJetOp p) (bivCompSum 1 (PJetY p r) P0P) i n
      | _ + 5 => 0 := by
  rfl

/-- Pure bivariate `(i, n)` Taylor jet `\mathfrak{B}_{i,n} : X →L[ℂ] X` of `\mathfrak{B}(\mu,
\varepsilon)` (`upto4exp`: `ordini012`, `ordine3`, `ordine4`), without `\delta^i \varepsilon^n`. -/
def kBJetOp (p : ℕ) (r : ℝ) (i n : ℕ) : XSpace →L[ℂ] XSpace :=
  symP0 p r (kBInnerJetOp p r i n)

theorem kBJetOp_def (p : ℕ) (r : ℝ) (i n : ℕ) :
    kBJetOp p r i n = symP0 p r (kBInnerJetOp p r i n) := by rfl

/-- Homogeneous degree-`k` jet `\mathfrak{B}_k(\delta, \varepsilon) : X →L[ℂ] X` (`upto4exp`). -/
def kBDegOp (p : ℕ) (r : ℝ) (k : ℕ) (δ ε : ℝ) : XSpace →L[ℂ] XSpace :=
  ∑ ij ∈ Finset.antidiagonal k, ((δ ^ ij.1 * ε ^ ij.2 : ℝ) : ℂ) • kBJetOp p r ij.1 ij.2

theorem kBDegOp_def (p : ℕ) (r : ℝ) (k : ℕ) (δ ε : ℝ) :
    kBDegOp p r k δ ε =
      ∑ ij ∈ Finset.antidiagonal k, ((δ ^ ij.1 * ε ^ ij.2 : ℝ) : ℂ) • kBJetOp p r ij.1 ij.2 := by
  rfl

theorem kBJetOp_zero_zero (p : ℕ) (r : ℝ) :
    kBJetOp p r 0 0 = symP0 p r (B0 (muBar p)) := by
  rw [kBJetOp_def, kBInnerJetOp, BJetOp_zero_zero]

theorem kBJetOp_zero_one (p : ℕ) (r : ℝ) :
    kBJetOp p r 0 1 = symP0 p r (BJetOp p 0 1) := by rfl

theorem kBJetOp_one_zero (p : ℕ) (r : ℝ) :
    kBJetOp p r 1 0 = symP0 p r (BJetOp p 1 0) := by rfl

theorem kBJetOp_zero_two (p : ℕ) (r : ℝ) :
    kBJetOp p r 0 2 =
      symP0 p r (BJetOp p 0 2 + (BJetOp p 0 1).comp (PJetY p r 0 1)) := by
  have hS : (Finset.antidiagonal 0 ×ˢ Finset.antidiagonal 2).filter
      (fun pq ↦ pq.1.1 + pq.2.1 = 1) = {((0, 0), (1, 1))} := by decide
  rw [kBJetOp_def, kBInnerJetOp]
  change symP0 p r (BJetOp p 0 2 + bivCompSum 1 (BJetOp p) (PJetY p r) 0 2) = _
  rw [bivCompSum_def, hS, Finset.sum_singleton]

theorem kBJetOp_one_one (p : ℕ) (r : ℝ) :
    kBJetOp p r 1 1 =
      symP0 p r (BJetOp p 1 1 + (BJetOp p 0 1).comp (PJetY p r 1 0) +
        (BJetOp p 1 0).comp (PJetY p r 0 1)) := by
  have hS : (Finset.antidiagonal 1 ×ˢ Finset.antidiagonal 1).filter
      (fun pq ↦ pq.1.1 + pq.2.1 = 1) = {((0, 1), (1, 0)), ((1, 0), (0, 1))} := by decide
  rw [kBJetOp_def, kBInnerJetOp]
  change symP0 p r (BJetOp p 1 1 + bivCompSum 1 (BJetOp p) (PJetY p r) 1 1) = _
  rw [bivCompSum_def, hS, Finset.sum_pair (by decide), add_assoc]

theorem kBJetOp_two_zero (p : ℕ) (r : ℝ) :
    kBJetOp p r 2 0 = symP0 p r ((BJetOp p 1 0).comp (PJetY p r 1 0)) := by
  have hS : (Finset.antidiagonal 2 ×ˢ Finset.antidiagonal 0).filter
      (fun pq ↦ pq.1.1 + pq.2.1 = 1) = {((1, 1), (0, 0))} := by decide
  rw [kBJetOp_def, kBInnerJetOp]
  change symP0 p r (BJetOp p 2 0 + bivCompSum 1 (BJetOp p) (PJetY p r) 2 0) = _
  rw [BJetOp_add_two, zero_add, bivCompSum_def, hS, Finset.sum_singleton]

theorem kBJetOp_zero_three (p : ℕ) (r : ℝ) :
    kBJetOp p r 0 3 =
      symP0 p r (BJetOp p 0 3 + (BJetOp p 0 2).comp (PJetY p r 0 1) +
        (BJetOp p 0 1).comp ((1 - P0_Y p r).comp (PJetY p r 0 2))) := by
  have hS2 : (Finset.antidiagonal 0 ×ˢ Finset.antidiagonal 3).filter
      (fun pq ↦ pq.1.1 + pq.2.1 = 2) = {((0, 0), (2, 1))} := by decide
  have hS1 : (Finset.antidiagonal 0 ×ˢ Finset.antidiagonal 3).filter
      (fun pq ↦ pq.1.1 + pq.2.1 = 1) = {((0, 0), (1, 2))} := by decide
  rw [kBJetOp_def, kBInnerJetOp]
  change symP0 p r (BJetOp p 0 3 + bivCompSum 2 (BJetOp p) (PJetY p r) 0 3 +
    bivCompSum 1 (BJetOp p) (fun i' n' ↦ (1 - P0_Y p r).comp (PJetY p r i' n')) 0 3) = _
  rw [bivCompSum_def, hS2, Finset.sum_singleton, bivCompSum_def, hS1, Finset.sum_singleton]

theorem kBJetOp_one_two (p : ℕ) (r : ℝ) :
    kBJetOp p r 1 2 =
      symP0 p r (BJetOp p 1 2 +
        ((BJetOp p 0 2).comp (PJetY p r 1 0) + (BJetOp p 1 1).comp (PJetY p r 0 1)) +
        ((BJetOp p 0 1).comp ((1 - P0_Y p r).comp (PJetY p r 1 1)) +
          (BJetOp p 1 0).comp ((1 - P0_Y p r).comp (PJetY p r 0 2)))) := by
  have hS2 : (Finset.antidiagonal 1 ×ˢ Finset.antidiagonal 2).filter
      (fun pq ↦ pq.1.1 + pq.2.1 = 2) = {((0, 1), (2, 0)), ((1, 0), (1, 1))} := by decide
  have hS1 : (Finset.antidiagonal 1 ×ˢ Finset.antidiagonal 2).filter
      (fun pq ↦ pq.1.1 + pq.2.1 = 1) = {((0, 1), (1, 1)), ((1, 0), (0, 2))} := by decide
  rw [kBJetOp_def, kBInnerJetOp]
  change symP0 p r (BJetOp p 1 2 + bivCompSum 2 (BJetOp p) (PJetY p r) 1 2 +
    bivCompSum 1 (BJetOp p) (fun i' n' ↦ (1 - P0_Y p r).comp (PJetY p r i' n')) 1 2) = _
  rw [bivCompSum_def, hS2, Finset.sum_pair (by decide),
    bivCompSum_def, hS1, Finset.sum_pair (by decide)]

theorem kBJetOp_zero_four (p : ℕ) (r : ℝ) :
    kBJetOp p r 0 4 =
      symP0 p r (BJetOp p 0 4 + (BJetOp p 0 3).comp (PJetY p r 0 1) +
        (BJetOp p 0 2).comp ((1 - P0_Y p r).comp (PJetY p r 0 2)) +
        (BJetOp p 0 1).comp ((1 - P0_Y p r).comp (PJetY p r 0 3)) -
        (BJetOp p 0 1).comp ((PJetY p r 0 1).comp ((P0_Y p r).comp (PJetY p r 0 2)))) := by
  have hS3 : (Finset.antidiagonal 0 ×ˢ Finset.antidiagonal 4).filter
      (fun pq ↦ pq.1.1 + pq.2.1 = 3) = {((0, 0), (3, 1))} := by decide
  have hS2 : (Finset.antidiagonal 0 ×ˢ Finset.antidiagonal 4).filter
      (fun pq ↦ pq.1.1 + pq.2.1 = 2) = {((0, 0), (2, 2))} := by decide
  have hS1 : (Finset.antidiagonal 0 ×ˢ Finset.antidiagonal 4).filter
      (fun pq ↦ pq.1.1 + pq.2.1 = 1) = {((0, 0), (1, 3))} := by decide
  have hS13 : (Finset.antidiagonal 0 ×ˢ Finset.antidiagonal 3).filter
      (fun pq ↦ pq.1.1 + pq.2.1 = 1) = {((0, 0), (1, 2))} := by decide
  rw [kBJetOp_def, kBInnerJetOp]
  change symP0 p r (BJetOp p 0 4 + bivCompSum 3 (BJetOp p) (PJetY p r) 0 4 +
    bivCompSum 2 (BJetOp p) (fun i' n' ↦ (1 - P0_Y p r).comp (PJetY p r i' n')) 0 4 +
    bivCompSum 1 (BJetOp p) (fun i' n' ↦ (1 - P0_Y p r).comp (PJetY p r i' n')) 0 4 -
    bivCompSum 1 (BJetOp p)
      (bivCompSum 1 (PJetY p r) (fun i' n' ↦ (P0_Y p r).comp (PJetY p r i' n'))) 0 4) = _
  rw [bivCompSum_def, hS3, Finset.sum_singleton, bivCompSum_def, hS2, Finset.sum_singleton,
    bivCompSum_def, hS1, Finset.sum_singleton, bivCompSum_def, hS1, Finset.sum_singleton]
  simp only [bivCompSum_def, hS13, Finset.sum_singleton]

/-- Lemma 3.2 (`ordini012`, degree `0`): `\mathfrak{B}_0 = P_0^* \mathcal{B}_0 P_0`. -/
theorem kBDegOp_zero (p : ℕ) (r : ℝ) (δ ε : ℝ) :
    kBDegOp p r 0 δ ε = symP0 p r (BDegOp p 0 δ ε) := by
  have hS : Finset.antidiagonal 0 = {(0, 0)} := by decide
  rw [kBDegOp_def, hS, Finset.sum_singleton, BDegOp_zero, kBJetOp_zero_zero]
  simp

/-- Lemma 3.2 (`ordini012`, degree `1`): `\mathfrak{B}_1 = P_0^* \mathcal{B}_1 P_0`. -/
theorem kBDegOp_one (p : ℕ) (r : ℝ) (δ ε : ℝ) :
    kBDegOp p r 1 δ ε = symP0 p r (BDegOp p 1 δ ε) := by
  rw [kBDegOp_def, BDegOp_def]
  simp only [kBJetOp_def]
  rw [← symP0_real_sum]
  congr 1
  refine Finset.sum_congr rfl fun ij hij ↦ ?_
  have hij1 : ij.1 + ij.2 = 1 := Finset.mem_antidiagonal.1 hij
  rw [BJet_def]; congr 1
  dsimp only [kBInnerJetOp]
  rw [hij1]

/-- Lemma 3.2 (`ordini012`, degree `2`):
`\mathfrak{B}_2 = P_0^* \mathbf{Sym}[\mathcal{B}_2 + \mathcal{B}_1 P_1] P_0`. -/
theorem kBDegOp_two (p : ℕ) (r : ℝ) (δ ε : ℝ) :
    kBDegOp p r 2 δ ε =
      symP0 p r (BDegOp p 2 δ ε + (BDegOp p 1 δ ε).comp (PDegY p r 1 δ ε)) := by
  rw [kBDegOp_def]
  simp only [kBJetOp_def]
  rw [← symP0_real_sum]
  congr 1
  have h1 : ∀ ij ∈ Finset.antidiagonal 2,
      kBInnerJetOp p r ij.1 ij.2 =
        BJetOp p ij.1 ij.2 + bivCompSum 1 (BJetOp p) (PJetY p r) ij.1 ij.2 := by
    intro ij hij
    have hij2 : ij.1 + ij.2 = 2 := Finset.mem_antidiagonal.1 hij
    dsimp only [kBInnerJetOp]; rw [hij2]
  rw [Finset.sum_congr rfl fun ij hij ↦ by rw [h1 ij hij, smul_add], Finset.sum_add_distrib]
  congr 1
  · simp only [BDegOp_def, BJet_def]
  · rw [sum_antidiagonal_bivCompSum 1 1 (BJetOp p) (PJetY p r) δ ε,
      BDegOp_def, PDegY_eq_sum]
    simp only [BJet_def]

/-- Lemma 3.2 (`ordine3`, degree `3`):
`\mathfrak{B}_3 = P_0^* \mathbf{Sym}[\mathcal{B}_3 + \mathcal{B}_2 P_1 +
\mathcal{B}_1 (1 - P_0) P_2] P_0`. -/
theorem kBDegOp_three (p : ℕ) (r : ℝ) (δ ε : ℝ) :
    kBDegOp p r 3 δ ε =
      symP0 p r (BDegOp p 3 δ ε + (BDegOp p 2 δ ε).comp (PDegY p r 1 δ ε) +
        (BDegOp p 1 δ ε).comp ((1 - P0_Y p r).comp (PDegY p r 2 δ ε))) := by
  let Q1P (i' n' : ℕ) : YSpace →L[ℂ] YSpace := (1 - P0_Y p r).comp (PJetY p r i' n')
  have hQ1P (k : ℕ) : (∑ ij ∈ Finset.antidiagonal k,
      ((δ ^ ij.1 * ε ^ ij.2 : ℝ) : ℂ) • Q1P ij.1 ij.2) =
      (1 - P0_Y p r).comp (PDegY p r k δ ε) := by
    rw [PDegY_eq_sum, clm_comp_sum]
    exact Finset.sum_congr rfl fun ij _ ↦ (ContinuousLinearMap.comp_smul _ _ _).symm
  rw [kBDegOp_def]
  simp only [kBJetOp_def]
  rw [← symP0_real_sum]
  congr 1
  have h1 : ∀ ij ∈ Finset.antidiagonal 3,
      kBInnerJetOp p r ij.1 ij.2 =
        BJetOp p ij.1 ij.2 + bivCompSum 2 (BJetOp p) (PJetY p r) ij.1 ij.2 +
          bivCompSum 1 (BJetOp p) Q1P ij.1 ij.2 := by
    intro ij hij
    have hij3 : ij.1 + ij.2 = 3 := Finset.mem_antidiagonal.1 hij
    dsimp only [kBInnerJetOp, Q1P]; rw [hij3]
  rw [Finset.sum_congr rfl fun ij hij ↦ by rw [h1 ij hij, smul_add, smul_add],
    Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · simp only [BDegOp_def, BJet_def]
    · rw [sum_antidiagonal_bivCompSum 2 1 (BJetOp p) (PJetY p r) δ ε,
        BDegOp_def, PDegY_eq_sum]
      simp only [BJet_def]
  · rw [sum_antidiagonal_bivCompSum 1 2 (BJetOp p) Q1P δ ε, hQ1P 2, BDegOp_def]
    simp only [BJet_def]

/-- Lemma 3.2 (`ordine4`, degree `4`):
`\mathfrak{B}_4 = P_0^* \mathbf{Sym}[\mathcal{B}_4 + \mathcal{B}_3 P_1 +
\mathcal{B}_2 (1 - P_0) P_2 + \mathcal{B}_1 (1 - P_0) P_3 - \mathcal{B}_1 P_1 P_0 P_2] P_0`. -/
theorem kBDegOp_four (p : ℕ) (r : ℝ) (δ ε : ℝ) :
    kBDegOp p r 4 δ ε =
      symP0 p r (BDegOp p 4 δ ε + (BDegOp p 3 δ ε).comp (PDegY p r 1 δ ε) +
        (BDegOp p 2 δ ε).comp ((1 - P0_Y p r).comp (PDegY p r 2 δ ε)) +
        (BDegOp p 1 δ ε).comp ((1 - P0_Y p r).comp (PDegY p r 3 δ ε)) -
        (BDegOp p 1 δ ε).comp
          ((PDegY p r 1 δ ε).comp ((P0_Y p r).comp (PDegY p r 2 δ ε)))) := by
  let Q1P (i' n' : ℕ) : YSpace →L[ℂ] YSpace := (1 - P0_Y p r).comp (PJetY p r i' n')
  let P0P (i' n' : ℕ) : YSpace →L[ℂ] YSpace := (P0_Y p r).comp (PJetY p r i' n')
  have hQ1P (k : ℕ) : (∑ ij ∈ Finset.antidiagonal k,
      ((δ ^ ij.1 * ε ^ ij.2 : ℝ) : ℂ) • Q1P ij.1 ij.2) =
      (1 - P0_Y p r).comp (PDegY p r k δ ε) := by
    rw [PDegY_eq_sum, clm_comp_sum]
    exact Finset.sum_congr rfl fun ij _ ↦ (ContinuousLinearMap.comp_smul _ _ _).symm
  have hP0P : (∑ ij ∈ Finset.antidiagonal 2,
      ((δ ^ ij.1 * ε ^ ij.2 : ℝ) : ℂ) • P0P ij.1 ij.2) =
      (P0_Y p r).comp (PDegY p r 2 δ ε) := by
    rw [PDegY_eq_sum, clm_comp_sum]
    exact Finset.sum_congr rfl fun ij _ ↦ (ContinuousLinearMap.comp_smul _ _ _).symm
  rw [kBDegOp_def]
  simp only [kBJetOp_def]
  rw [← symP0_real_sum]
  congr 1
  have h1 : ∀ ij ∈ Finset.antidiagonal 4,
      kBInnerJetOp p r ij.1 ij.2 =
        BJetOp p ij.1 ij.2 + bivCompSum 3 (BJetOp p) (PJetY p r) ij.1 ij.2 +
          bivCompSum 2 (BJetOp p) Q1P ij.1 ij.2 + bivCompSum 1 (BJetOp p) Q1P ij.1 ij.2 -
          bivCompSum 1 (BJetOp p) (bivCompSum 1 (PJetY p r) P0P) ij.1 ij.2 := by
    intro ij hij
    have hij4 : ij.1 + ij.2 = 4 := Finset.mem_antidiagonal.1 hij
    dsimp only [kBInnerJetOp, Q1P, P0P]; rw [hij4]
  rw [Finset.sum_congr rfl fun ij hij ↦ by
      rw [h1 ij hij, smul_sub, smul_add, smul_add, smul_add],
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · simp only [BDegOp_def, BJet_def]
        · rw [sum_antidiagonal_bivCompSum 3 1 (BJetOp p) (PJetY p r) δ ε,
            BDegOp_def, PDegY_eq_sum]
          simp only [BJet_def]
      · rw [sum_antidiagonal_bivCompSum 2 2 (BJetOp p) Q1P δ ε, hQ1P 2, BDegOp_def]
        simp only [BJet_def]
    · rw [sum_antidiagonal_bivCompSum 1 3 (BJetOp p) Q1P δ ε, hQ1P 3, BDegOp_def]
      simp only [BJet_def]
  · rw [sum_antidiagonal_bivCompSum 1 3 (BJetOp p) (bivCompSum 1 (PJetY p r) P0P) δ ε,
      sum_antidiagonal_bivCompSum 1 2 (PJetY p r) P0P δ ε, hP0P]
    simp only [BDegOp_def, PDegY_eq_sum, BJet_def]

/-! ### 3. Fourier harmonic parity (`P evodd`, `kB evodd`) -/

theorem hasFourierParity_R0_XY {μ : ℝ} {lam : ℂ}
    (hlam : ∀ j : ℤ, ∀ σ : Sign, lam ≠ I * (omegaVal j σ μ : ℂ)) :
    HasFourierParity 0 (R0_XY μ lam) := by
  simp only [hasFourierParity_def, Even.zero, ↓reduceIte]
  ext f : 1
  refine CircleSobolev.ext <| funext fun j ↦ ?_
  simp only [ContinuousLinearMap.comp_apply, coeff_projEven]
  by_cases hj : Even j
  · simp only [hj, ↓reduceIte]
    exact ext_E2 (by simp [coeff_R0_XY_zero hlam, hj]) (by simp [coeff_R0_XY_one hlam, hj])
  · simp only [hj, ↓reduceIte]
    exact coeff_R0_XY_eq_zero_of_zero hlam (by simp [hj])

private theorem hasFourierParity_resChain {μ : ℝ} {lam : ℂ}
    (hlam : ∀ j : ℤ, ∀ σ : Sign, lam ≠ I * (omegaVal j σ μ : ℂ)) :
    ∀ {ns : List ℕ} {As : List (YSpace →L[ℂ] XSpace)},
      List.Forall₂ HasFourierParity ns As →
        HasFourierParity ns.sum (resChain μ lam As)
  | _, _, .nil => by simpa only [List.sum_nil, resChain_nil] using hasFourierParity_R0_XY hlam
  | n :: ns, A :: As, .cons hA hAs => by
    have h1 := hA.comp (hasFourierParity_resChain hlam hAs)
    have h2 : HasFourierParity (n + ns.sum) (cJX.comp (A.comp (resChain μ lam As))) := by
      simpa only [zero_add] using hasFourierParity_cJX.comp h1
    simpa only [List.sum_cons, zero_add, resChain_cons] using
      (hasFourierParity_R0_XY hlam).comp h2

/-- Contour integral `\mathcal{P}[A_1, \dots, A_k]` inherits the summed Fourier parity of its
slots when `r` is a separating radius. -/
theorem hasFourierParity_calP {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r)
    {ns : List ℕ} {As : List (YSpace →L[ℂ] XSpace)}
    (hAs : List.Forall₂ HasFourierParity ns As) :
    HasFourierParity ns.sum (calP p r As) := by
  let c : ℂ := I * (omegaStar p : ℂ)
  have hlam (θ : ℝ) : ∀ k : ℤ, ∀ τ : Sign,
      circleMap c r θ ≠ I * (omegaVal k τ (muBar p) : ℂ) := fun k τ h ↦
    hr.not_mem_trace k τ (by
      rw [← h, TauCeti.Contour.Cycle.trace_circleCycle]
      exact circleMap_mem_sphere' c r θ)
  have hcont_x (x : XSpace) : Continuous fun θ : ℝ ↦
      deriv (circleMap c r) θ • resChain (muBar p) (circleMap c r θ) As x := by
    have hderiv : Continuous (deriv (circleMap c r)) := by
      rw [funext (deriv_circleMap c r)]
      exact (continuous_circleMap 0 r).mul continuous_const
    have hres : Continuous fun θ : ℝ ↦ resChain (muBar p) (circleMap c r θ) As x := by
      have h1 : Continuous fun θ : ℝ ↦ resChain (muBar p) (circleMap c r θ) As :=
        (continuousOn_resChain hr As).comp_continuous (continuous_circleMap c r) fun θ ↦ by
          rw [TauCeti.Contour.Cycle.trace_circleCycle]
          exact circleMap_mem_sphere' c r θ
      exact ((ContinuousLinearMap.apply ℂ YSpace x).continuous).comp h1
    exact hderiv.smul hres
  rw [hasFourierParity_def]
  by_cases he : Even ns.sum
  · simp only [he, ↓reduceIte]
    ext x : 1
    simp only [ContinuousLinearMap.comp_apply, calP_apply_eq_intervalIntegral hr As, map_smul]
    congr 1
    rw [← (projEven : YSpace →L[ℂ] YSpace).intervalIntegral_comp_comm
      ((hcont_x x).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hθ := (hasFourierParity_resChain (hlam θ) hAs).comp_projEven_of_even he
    rw [map_smul]
    exact congrArg _ (congrArg (· x) hθ)
  · have ho : Odd ns.sum := Nat.not_even_iff_odd.1 he
    simp only [he, ↓reduceIte]
    ext x : 1
    simp only [ContinuousLinearMap.comp_apply, calP_apply_eq_intervalIntegral hr As, map_smul]
    congr 1
    rw [← (projOdd : YSpace →L[ℂ] YSpace).intervalIntegral_comp_comm
      ((hcont_x x).intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun θ _ ↦ ?_
    have hθ := (hasFourierParity_resChain (hlam θ) hAs).comp_projEven_of_odd ho
    rw [map_smul]
    exact congrArg _ (congrArg (· x) hθ)

theorem hasFourierParity_P0_Y {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r) :
    HasFourierParity 0 (P0_Y p r) := by
  simpa only [P0_Y_def, List.sum_nil, add_zero] using
    (hasFourierParity_calP hr .nil).comp hasFourierParity_inclYX

/-- Fourier harmonic parity (`P evodd`) of `PJetXY p r i n`. -/
theorem hasFourierParity_PJetXY {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r) (i n : ℕ) :
    HasFourierParity n (PJetXY p r i n) := by
  have hc1 (a b : ℕ) : HasFourierParity b (calP p r [BJetOp p a b]) := by
    simpa using hasFourierParity_calP hr (.cons (hasFourierParity_BJetOp p a b) .nil)
  have hc2 (a₁ b₁ a₂ b₂ : ℕ) :
      HasFourierParity (b₁ + b₂) (calP p r [BJetOp p a₁ b₁, BJetOp p a₂ b₂]) := by
    simpa using hasFourierParity_calP hr
      (.cons (hasFourierParity_BJetOp p a₁ b₁) (.cons (hasFourierParity_BJetOp p a₂ b₂) .nil))
  have hc3 (a₁ b₁ a₂ b₂ a₃ b₃ : ℕ) :
      HasFourierParity (b₁ + b₂ + b₃)
        (calP p r [BJetOp p a₁ b₁, BJetOp p a₂ b₂, BJetOp p a₃ b₃]) := by
    simpa [Nat.add_assoc] using hasFourierParity_calP hr
      (.cons (hasFourierParity_BJetOp p a₁ b₁)
        (.cons (hasFourierParity_BJetOp p a₂ b₂)
          (.cons (hasFourierParity_BJetOp p a₃ b₃) .nil)))
  have hgt {a b : ℕ} (hab : 3 < a + b) : HasFourierParity b (PJetXY p r a b) := by
    rw [PJetXY_eq_zero_of_gt_three p r hab]
    exact HasFourierParity.zero b
  rcases i with _ | _ | _ | _ | i <;> rcases n with _ | _ | _ | _ | n
  · rw [PJetXY_zero_zero]; exact hasFourierParity_calP hr .nil
  · rw [PJetXY_zero_one]; exact hc1 0 1
  · rw [PJetXY_zero_two]; exact (hc1 0 2).add (hc2 0 1 0 1)
  · rw [PJetXY_zero_three]
    exact (((hc1 0 3).add (hc2 0 2 0 1)).add (hc2 0 1 0 2)).add (hc3 0 1 0 1 0 1)
  · exact hgt (by omega)
  · rw [PJetXY_one_zero]; exact hc1 1 0
  · rw [PJetXY_one_one]; exact ((hc1 1 1).add (hc2 1 0 0 1)).add (hc2 0 1 1 0)
  · rw [PJetXY_one_two]
    exact (((((((hc1 1 2).add (hc2 1 1 0 1)).add (hc2 0 2 1 0)).add (hc2 0 1 1 1)).add
      (hc2 1 0 0 2)).add (hc3 1 0 0 1 0 1)).add (hc3 0 1 1 0 0 1)).add (hc3 0 1 0 1 1 0)
  · exact hgt (by omega)
  · exact hgt (by omega)
  · rw [PJetXY_two_zero]; exact hc2 1 0 1 0
  · rw [PJetXY_two_one]
    exact ((((hc2 1 1 1 0).add (hc2 1 0 1 1)).add (hc3 1 0 1 0 0 1)).add
      (hc3 1 0 0 1 1 0)).add (hc3 0 1 1 0 1 0)
  · exact hgt (by omega)
  · exact hgt (by omega)
  · exact hgt (by omega)
  · rw [PJetXY_three_zero]; exact hc3 1 0 1 0 1 0
  all_goals exact hgt (by omega)

theorem hasFourierParity_PJetY {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r) (i n : ℕ) :
    HasFourierParity n (PJetY p r i n) := by
  simpa only [PJetY_def, add_zero] using
    (hasFourierParity_PJetXY hr i n).comp hasFourierParity_inclYX

/-- Even-harmonic part of `P_{i,n}` (`P evodd`). -/
theorem evenHarmonicOp_PJetXY {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r) (i n : ℕ) :
    evenHarmonicOp (PJetXY p r i n) = if Even n then PJetXY p r i n else 0 :=
  (hasFourierParity_PJetXY hr i n).evenHarmonicOp_eq

/-- Odd-harmonic part of `P_{i,n}` (`P evodd`). -/
theorem oddHarmonicOp_PJetXY {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r) (i n : ℕ) :
    oddHarmonicOp (PJetXY p r i n) = if Even n then 0 else PJetXY p r i n :=
  (hasFourierParity_PJetXY hr i n).oddHarmonicOp_eq

theorem evenHarmonicOp_PJetY {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r) (i n : ℕ) :
    evenHarmonicOp (PJetY p r i n) = if Even n then PJetY p r i n else 0 :=
  (hasFourierParity_PJetY hr i n).evenHarmonicOp_eq

theorem oddHarmonicOp_PJetY {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r) (i n : ℕ) :
    oddHarmonicOp (PJetY p r i n) = if Even n then 0 else PJetY p r i n :=
  (hasFourierParity_PJetY hr i n).oddHarmonicOp_eq

theorem hasFourierParity_symP0 {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r) {n : ℕ}
    {M : YSpace →L[ℂ] XSpace} (hM : HasFourierParity n M) :
    HasFourierParity n (symP0 p r M) := by
  have hP0 : HasFourierParity 0 (calP p r []) := hasFourierParity_calP hr .nil
  have hP0X : HasFourierParity 0 (inclYX.comp (calP p r [])) := hasFourierParity_inclYX.comp hP0
  have hT : HasFourierParity n
      ((inclYX.comp (calP p r [])).adjoint.comp (M.comp (calP p r []))) := by
    simpa only [zero_add, add_zero] using hP0X.adjoint.comp (hM.comp hP0)
  exact (hT.add hT.adjoint).smul _

/-- Fourier harmonic parity (`kB evodd`) of `\mathfrak{B}_{i,n}`. -/
theorem hasFourierParity_kBJetOp {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r) (i n : ℕ) :
    HasFourierParity n (kBJetOp p r i n) := by
  refine hasFourierParity_symP0 hr ?_
  have hP0Y : HasFourierParity 0 (P0_Y p r) := hasFourierParity_P0_Y hr
  have hQ0Y : HasFourierParity 0 (1 - P0_Y p r) := hasFourierParity_one.sub hP0Y
  have hB (a b : ℕ) : HasFourierParity b (BJetOp p a b) := hasFourierParity_BJetOp p a b
  have hP (a b : ℕ) : HasFourierParity b (PJetY p r a b) := hasFourierParity_PJetY hr a b
  have hQP (a b : ℕ) : HasFourierParity b ((1 - P0_Y p r).comp (PJetY p r a b)) := by
    simpa only [zero_add] using hQ0Y.comp (hP a b)
  have hP0P (a b : ℕ) : HasFourierParity b ((P0_Y p r).comp (PJetY p r a b)) := by
    simpa only [zero_add] using hP0Y.comp (hP a b)
  dsimp only [kBInnerJetOp]
  split
  · exact hB i n
  · exact hB i n
  · exact (hB i n).add (hasFourierParity_bivCompSum 1 hB hP i n)
  · exact ((hB i n).add (hasFourierParity_bivCompSum 2 hB hP i n)).add
      (hasFourierParity_bivCompSum 1 hB hQP i n)
  · exact ((((hB i n).add (hasFourierParity_bivCompSum 3 hB hP i n)).add
      (hasFourierParity_bivCompSum 2 hB hQP i n)).add
      (hasFourierParity_bivCompSum 1 hB hQP i n)).sub
      (hasFourierParity_bivCompSum 1 hB (hasFourierParity_bivCompSum 1 hP hP0P) i n)
  · exact HasFourierParity.zero n

/-- Even-harmonic part of `\mathfrak{B}_{i,n}` (`kB evodd`). -/
theorem evenHarmonicOp_kBJetOp {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r) (i n : ℕ) :
    evenHarmonicOp (kBJetOp p r i n) = if Even n then kBJetOp p r i n else 0 :=
  (hasFourierParity_kBJetOp hr i n).evenHarmonicOp_eq

/-- Odd-harmonic part of `\mathfrak{B}_{i,n}` (`kB evodd`). -/
theorem oddHarmonicOp_kBJetOp {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r) (i n : ℕ) :
    oddHarmonicOp (kBJetOp p r i n) = if Even n then 0 else kBJetOp p r i n :=
  (hasFourierParity_kBJetOp hr i n).oddHarmonicOp_eq

theorem kBJetOp_comp_projEven_of_even {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r) (i : ℕ)
    {n : ℕ} (hn : Even n) :
    (kBJetOp p r i n).comp projEven = projEven.comp (kBJetOp p r i n) :=
  (hasFourierParity_kBJetOp hr i n).comp_projEven_of_even hn

theorem kBJetOp_comp_projOdd_of_even {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r) (i : ℕ)
    {n : ℕ} (hn : Even n) :
    (kBJetOp p r i n).comp projOdd = projOdd.comp (kBJetOp p r i n) :=
  (hasFourierParity_kBJetOp hr i n).comp_projOdd_of_even hn

theorem kBJetOp_comp_projEven_of_odd {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r) (i : ℕ)
    {n : ℕ} (hn : Odd n) :
    (kBJetOp p r i n).comp projEven = projOdd.comp (kBJetOp p r i n) :=
  (hasFourierParity_kBJetOp hr i n).comp_projEven_of_odd hn

theorem kBJetOp_comp_projOdd_of_odd {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r) (i : ℕ)
    {n : ℕ} (hn : Odd n) :
    (kBJetOp p r i n).comp projOdd = projEven.comp (kBJetOp p r i n) :=
  (hasFourierParity_kBJetOp hr i n).comp_projOdd_of_odd hn

theorem projEven_comp_kBJetOp_comp_projEven_of_odd {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r)
    (i : ℕ) {n : ℕ} (hn : Odd n) :
    projEven.comp ((kBJetOp p r i n).comp projEven) = 0 :=
  (hasFourierParity_kBJetOp hr i n).projEven_comp_comp_projEven_of_odd hn

theorem projOdd_comp_kBJetOp_comp_projOdd_of_odd {p : ℕ} {r : ℝ} (hr : IsSeparatingRadius p r)
    (i : ℕ) {n : ℕ} (hn : Odd n) :
    projOdd.comp ((kBJetOp p r i n).comp projOdd) = 0 :=
  (hasFourierParity_kBJetOp hr i n).projOdd_comp_comp_projOdd_of_odd hn

end Papers.arxiv_2401_14689

end
