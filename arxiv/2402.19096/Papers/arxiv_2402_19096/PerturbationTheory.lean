module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jonathon Riddell, Curt von Keyserlingk,
   Tomaž Prosen, Bruno Bertini, "Structural Stability Hypothesis of Dual Unitary Quantum Chaos",
   arXiv:2402.19096 (v1), https://arxiv.org/abs/2402.19096, DOI:
   https://doi.org/10.1103/PhysRevResearch.6.033226. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_19096.Defs
public import Papers.arxiv_2402_19096.CatalanCombinatorics
public import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Dressed Perturbation Theory, Symbolic Expansion, and Exponential Decay Bounds

Formalizes Sec. 4 (`sec:pertubationtheory`) and App. A (`app:PT`) of `arXiv:2402.19096v1`:
projected resolvent (`eq:Kktilde`), recursive perturbation & uniqueness (`eq:pertordern`–
`eq:recursivelambdavec`), symbolic expansion (`eq:lambdaxn`–`eq:lambda1`), conservation laws
(`1026`, `1030`), and Assumption 2 decay (`eq:lambdanboundmod`, `eq:eigenvalueapprox`, with
repaired `0 ≤ γ`, `t₀ ≤ t`, and `2[][1][3]`).

## Formalization notes
- Eq. `eq:lambda1` (line 1009) writes `2[0][1][3]` instead of `2[\phantom{,}][1][3]`.
- Lines 1016, 1024, 1030 print upper sum limit `p_q` instead of `p_i`.
- Eq. `eq:perturbativesymbols` (line 1015) prints monomial sign `(-1)^{q+1}` instead of
  `(-1)^{q+m+1}` (`m` empty factors `[\phantom{,}]`), failing already at `n = 3` (`- [] [2]`).
- Eq. `eq:lambdanboundmod` (lines 1048–1049) omits `t₀ ≤ t` and `0 ≤ γ`.
-/

public section
namespace Papers.arxiv_2402_19096
open Matrix Complex

/-! ## Section 1: Complement Projector and Projected Resolvent (`eq:Kktilde`) -/
section Resolvent
/-- Scaled perturbation `\bar{\mathcal{T}}_\epsilon = \epsilon^{-1}(T - T_0)` (Eq. 947). -/
noncomputable def pertBarTransfer {κ : Type*} (T T₀ : Matrix κ κ ℂ) (ε : ℂ) : Matrix κ κ ℂ :=
  ε⁻¹ • (T - T₀)
lemma pertBarTransfer_def {κ : Type*} (T T₀ : Matrix κ κ ℂ) (ε : ℂ) :
    pertBarTransfer T T₀ ε = ε⁻¹ • (T - T₀) := by rfl
@[simp] lemma pertBarTransfer_apply {κ : Type*} (T T₀ : Matrix κ κ ℂ) (ε : ℂ) (i j : κ) :
    pertBarTransfer T T₀ ε i j = ε⁻¹ * (T i j - T₀ i j) := by rfl
lemma add_smul_pertBarTransfer {κ : Type*} (T T₀ : Matrix κ κ ℂ) {ε : ℂ} (hε : ε ≠ 0) :
    T₀ + ε • pertBarTransfer T T₀ ε = T := by
  rw [pertBarTransfer_def, smul_smul, mul_inv_cancel₀ hε, one_smul, add_sub_cancel]
/-- Rank-one projector `|e₀⟩⟨e₀|` onto the unperturbed leading eigenvector `e₀`. -/
def eigenProj {κ : Type*} (e₀ : κ → ℂ) : Matrix κ κ ℂ := Matrix.vecMulVec e₀ (star e₀)
lemma eigenProj_def {κ : Type*} (e₀ : κ → ℂ) :
    eigenProj e₀ = Matrix.vecMulVec e₀ (star e₀) := by rfl
@[simp] lemma eigenProj_apply {κ : Type*} (e₀ : κ → ℂ) (i j : κ) :
    eigenProj e₀ i j = e₀ i * star (e₀ j) := by rfl
lemma isHermitian_eigenProj {κ : Type*} (e₀ : κ → ℂ) : (eigenProj e₀).IsHermitian := by
  ext i j; simp [Matrix.conjTranspose_apply, eigenProj_apply, mul_comm]
/-- Complement projector `\mathcal{Q} = 1 - |e₀⟩⟨e₀|` (Eq. `eq:Kktilde`, line 984). -/
def compProj {κ : Type*} [DecidableEq κ] (e₀ : κ → ℂ) : Matrix κ κ ℂ := 1 - eigenProj e₀
lemma compProj_def {κ : Type*} [DecidableEq κ] (e₀ : κ → ℂ) :
    compProj e₀ = 1 - eigenProj e₀ := by rfl
lemma isHermitian_compProj {κ : Type*} [DecidableEq κ] (e₀ : κ → ℂ) :
    (compProj e₀).IsHermitian := .sub isHermitian_one (isHermitian_eigenProj e₀)
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
lemma compProj_mulVec (e₀ v : κ → ℂ) : compProj e₀ *ᵥ v = v - (star e₀ ⬝ᵥ v) • e₀ := by
  rw [compProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, eigenProj_def,
    Matrix.vecMulVec_mulVec, op_smul_eq_smul]
lemma vecMul_compProj (v e₀ : κ → ℂ) : v ᵥ* compProj e₀ = v - (v ⬝ᵥ e₀) • star e₀ := by
  rw [compProj_def, Matrix.vecMul_sub, Matrix.vecMul_one, eigenProj_def, Matrix.vecMul_vecMulVec]
@[simp] lemma compProj_mulVec_self {e₀ : κ → ℂ} (hnorm : star e₀ ⬝ᵥ e₀ = 1) :
    compProj e₀ *ᵥ e₀ = 0 := by rw [compProj_mulVec, hnorm, one_smul, sub_self]
@[simp] lemma star_vecMul_compProj {e₀ : κ → ℂ} (hnorm : star e₀ ⬝ᵥ e₀ = 1) :
    star e₀ ᵥ* compProj e₀ = 0 := by rw [vecMul_compProj, hnorm, one_smul, sub_self]
lemma compProj_mul_self {e₀ : κ → ℂ} (hnorm : star e₀ ⬝ᵥ e₀ = 1) :
    compProj e₀ * compProj e₀ = compProj e₀ := by
  nth_rw 1 [compProj_def]; rw [Matrix.sub_mul, Matrix.one_mul, eigenProj_def,
    Matrix.vecMulVec_mul, star_vecMul_compProj hnorm, Matrix.vecMulVec_zero, sub_zero]
lemma compProj_comm_left_right {T₀ : Matrix κ κ ℂ} {e₀ : κ → ℂ} (hR : T₀ *ᵥ e₀ = e₀)
    (hL : star e₀ ᵥ* T₀ = star e₀) : compProj e₀ * T₀ = T₀ * compProj e₀ := by
  rw [compProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_sub, Matrix.mul_one]
  congr 1; rw [eigenProj_def, Matrix.vecMulVec_mul, Matrix.mul_vecMulVec, hL, hR]
/-- Projected resolvent `\mathcal{G} = \mathcal{Q}(1 - \mathcal{Q}\mathcal{T}_0\mathcal{Q})^{-1}
\mathcal{Q}` (Eq. `eq:Kktilde`, lines 985–989). -/
noncomputable def projectedResolvent (T₀ : Matrix κ κ ℂ) (e₀ : κ → ℂ) : Matrix κ κ ℂ :=
  compProj e₀ * (1 - compProj e₀ * T₀ * compProj e₀)⁻¹ * compProj e₀
lemma projectedResolvent_def (T₀ : Matrix κ κ ℂ) (e₀ : κ → ℂ) : projectedResolvent T₀ e₀ =
    compProj e₀ * (1 - compProj e₀ * T₀ * compProj e₀)⁻¹ * compProj e₀ := by rfl
private lemma compProj_comm_one_sub {T₀ : Matrix κ κ ℂ} {e₀ : κ → ℂ} (hnorm : star e₀ ⬝ᵥ e₀ = 1) :
    compProj e₀ * (1 - compProj e₀ * T₀ * compProj e₀) =
      (1 - compProj e₀ * T₀ * compProj e₀) * compProj e₀ := by
  simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (compProj e₀) (compProj e₀), compProj_mul_self hnorm]
lemma projectedResolvent_mul_compProj {T₀ : Matrix κ κ ℂ} {e₀ : κ → ℂ} (hnorm : star e₀ ⬝ᵥ e₀ = 1) :
    projectedResolvent T₀ e₀ * compProj e₀ = projectedResolvent T₀ e₀ := by
  rw [projectedResolvent_def, Matrix.mul_assoc, compProj_mul_self hnorm]
lemma compProj_mul_projectedResolvent {T₀ : Matrix κ κ ℂ} {e₀ : κ → ℂ} (hnorm : star e₀ ⬝ᵥ e₀ = 1) :
    compProj e₀ * projectedResolvent T₀ e₀ = projectedResolvent T₀ e₀ := by
  rw [projectedResolvent_def, ← Matrix.mul_assoc, ← Matrix.mul_assoc, compProj_mul_self hnorm]
lemma star_vecMul_projectedResolvent {T₀ : Matrix κ κ ℂ} {e₀ : κ → ℂ} (hnorm : star e₀ ⬝ᵥ e₀ = 1) :
    star e₀ ᵥ* projectedResolvent T₀ e₀ = 0 := by rw [projectedResolvent_def, Matrix.mul_assoc,
      ← Matrix.vecMul_vecMul, star_vecMul_compProj hnorm, Matrix.zero_vecMul]
lemma star_dotProduct_projectedResolvent {T₀ : Matrix κ κ ℂ} {e₀ : κ → ℂ}
    (hnorm : star e₀ ⬝ᵥ e₀ = 1) (v : κ → ℂ) : star e₀ ⬝ᵥ (projectedResolvent T₀ e₀ *ᵥ v) = 0 :=
  by rw [Matrix.dotProduct_mulVec, star_vecMul_projectedResolvent hnorm, zero_dotProduct]
lemma projectedResolvent_mulVec_self {T₀ : Matrix κ κ ℂ} {e₀ : κ → ℂ} (hnorm : star e₀ ⬝ᵥ e₀ = 1) :
    projectedResolvent T₀ e₀ *ᵥ e₀ = 0 := by rw [projectedResolvent_def, ← Matrix.mulVec_mulVec,
      compProj_mulVec_self hnorm, Matrix.mulVec_zero]
lemma compProj_mul_one_sub_mul_projectedResolvent {T₀ : Matrix κ κ ℂ} {e₀ : κ → ℂ}
    (hnorm : star e₀ ⬝ᵥ e₀ = 1) (hunit : IsUnit (1 - compProj e₀ * T₀ * compProj e₀)) :
    (compProj e₀ * (1 - T₀) * compProj e₀) * projectedResolvent T₀ e₀ = compProj e₀ := by
  set Q := compProj e₀; set A := 1 - Q * T₀ * Q; have hQ := compProj_mul_self hnorm
  have hsub : Q * (1 - T₀) * Q = Q * A := by
    simp only [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.mul_assoc]
    rw [hQ, ← Matrix.mul_assoc Q Q (T₀ * Q), hQ]
  rw [hsub, projectedResolvent_def, Matrix.mul_assoc Q A⁻¹ Q, Matrix.mul_assoc Q A,
    ← Matrix.mul_assoc A Q, ← compProj_comm_one_sub hnorm, ← Matrix.mul_assoc Q (Q * A),
    ← Matrix.mul_assoc Q Q A, hQ, Matrix.mul_assoc Q A, ← Matrix.mul_assoc A A⁻¹ Q,
    Matrix.mul_nonsing_inv A ((Matrix.isUnit_iff_isUnit_det A).mp hunit), Matrix.one_mul, hQ]
lemma projectedResolvent_mul_compProj_mul_one_sub {T₀ : Matrix κ κ ℂ} {e₀ : κ → ℂ}
    (hnorm : star e₀ ⬝ᵥ e₀ = 1) (hunit : IsUnit (1 - compProj e₀ * T₀ * compProj e₀)) :
    projectedResolvent T₀ e₀ * (compProj e₀ * (1 - T₀) * compProj e₀) = compProj e₀ := by
  set Q := compProj e₀; set A := 1 - Q * T₀ * Q; have hQ := compProj_mul_self hnorm
  have hsub : Q * (1 - T₀) * Q = A * Q := by
    simp only [A, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_assoc]
    rw [hQ]
  rw [hsub, projectedResolvent_def, Matrix.mul_assoc (Q * A⁻¹) Q (A * Q), ← Matrix.mul_assoc Q A Q,
    compProj_comm_one_sub hnorm, Matrix.mul_assoc A Q Q, hQ, Matrix.mul_assoc Q A⁻¹ (A * Q),
    ← Matrix.mul_assoc A⁻¹ A Q,
    Matrix.nonsing_inv_mul A ((Matrix.isUnit_iff_isUnit_det A).mp hunit), Matrix.one_mul, hQ]
lemma one_sub_mul_projectedResolvent {T₀ : Matrix κ κ ℂ} {e₀ : κ → ℂ}
    (hnorm : star e₀ ⬝ᵥ e₀ = 1) (hR : T₀ *ᵥ e₀ = e₀) (hL : star e₀ ᵥ* T₀ = star e₀)
    (hunit : IsUnit (1 - compProj e₀ * T₀ * compProj e₀)) :
    (1 - T₀) * projectedResolvent T₀ e₀ = compProj e₀ := by
  rw [← compProj_mul_projectedResolvent hnorm, ← Matrix.mul_assoc, show (1 - T₀) * compProj e₀ =
      compProj e₀ * (1 - T₀) * compProj e₀ by simp only [Matrix.sub_mul, Matrix.mul_sub,
        Matrix.one_mul, Matrix.mul_one, compProj_mul_self hnorm, compProj_comm_left_right hR hL,
        Matrix.mul_assoc], compProj_mul_one_sub_mul_projectedResolvent hnorm hunit]
lemma projectedResolvent_mul_one_sub {T₀ : Matrix κ κ ℂ} {e₀ : κ → ℂ}
    (hnorm : star e₀ ⬝ᵥ e₀ = 1) (hR : T₀ *ᵥ e₀ = e₀) (hL : star e₀ ᵥ* T₀ = star e₀)
    (hunit : IsUnit (1 - compProj e₀ * T₀ * compProj e₀)) :
    projectedResolvent T₀ e₀ * (1 - T₀) = compProj e₀ := by
  rw [← projectedResolvent_mul_compProj hnorm, Matrix.mul_assoc, show compProj e₀ * (1 - T₀) =
      compProj e₀ * (1 - T₀) * compProj e₀ by simp only [Matrix.mul_sub, Matrix.sub_mul,
        Matrix.mul_one, compProj_mul_self hnorm]; rw [Matrix.mul_assoc,
        ← compProj_comm_left_right hR hL, ← Matrix.mul_assoc, compProj_mul_self hnorm],
    projectedResolvent_mul_compProj_mul_one_sub hnorm hunit]
lemma compProj_mul_conj_pow_mul_compProj {T₀ : Matrix κ κ ℂ} {e₀ : κ → ℂ}
    (hnorm : star e₀ ⬝ᵥ e₀ = 1) (hR : T₀ *ᵥ e₀ = e₀) (hL : star e₀ ᵥ* T₀ = star e₀) (n : ℕ) :
    compProj e₀ * (compProj e₀ * T₀ * compProj e₀) ^ n * compProj e₀ =
      compProj e₀ * T₀ ^ n * compProj e₀ := by
  have hQ := compProj_mul_self hnorm; have hQT := compProj_comm_left_right hR hL
  induction n with | zero => simp [hQ] | succ n ih =>
    rw [pow_succ]; simp only [← Matrix.mul_assoc]; rw [ih, Matrix.mul_assoc _ (compProj e₀) T₀,
      hQT, ← Matrix.mul_assoc (_ * T₀ ^ n) T₀, Matrix.mul_assoc (compProj e₀), ← pow_succ,
      Matrix.mul_assoc _ (compProj e₀), hQ, Matrix.mul_assoc _ (compProj e₀), hQ]

section NeumannSeries
open scoped Matrix.Norms.L2Operator
private lemma hasSum_inv_of_pow_norm_le (A : Matrix κ κ ℂ) {C r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hpow : ∀ n : ℕ, ‖A ^ n‖ ≤ C * r ^ n) :
    IsUnit (1 - A) ∧ HasSum (fun n : ℕ ↦ A ^ n) (1 - A)⁻¹ := by
  have : CompleteSpace (Matrix κ κ ℂ) := FiniteDimensional.completeSpace ℂ _
  have hsum : Summable (fun n : ℕ ↦ A ^ n) :=
    .of_norm_bounded ((summable_geometric_of_lt_one hr0 hr1).mul_left C) hpow
  set S := ∑' n : ℕ, A ^ n; have hS := hsum.hasSum
  have hshift : HasSum (fun n : ℕ ↦ A ^ (n + 1)) (S - 1) := (eq_sub_of_add_eq' (by
    simpa using hsum.tsum_eq_zero_add.symm)) ▸ ((summable_nat_add_iff 1).mpr hsum).hasSum
  have hL : S - 1 = A * S := hshift.unique (by simpa [pow_succ'] using hS.mul_left A)
  have hR : S - 1 = S * A := hshift.unique (by simpa [pow_succ] using hS.mul_right A)
  have h1S : (1 - A) * S = 1 := by rw [sub_mul, one_mul, ← hL]; abel
  exact ⟨⟨⟨1 - A, S, h1S, by rw [mul_sub, mul_one, ← hR]; abel⟩, rfl⟩,
    (Matrix.inv_eq_right_inv h1S) ▸ hS⟩
theorem isUnit_one_sub_of_pow_norm_le {T₀ : Matrix κ κ ℂ} {e₀ : κ → ℂ} {C r : ℝ} (hr0 : 0 ≤ r)
    (hr1 : r < 1) (hpow : ∀ n : ℕ, ‖(compProj e₀ * T₀ * compProj e₀) ^ n‖ ≤ C * r ^ n) :
    IsUnit (1 - compProj e₀ * T₀ * compProj e₀) := (hasSum_inv_of_pow_norm_le _ hr0 hr1 hpow).1
theorem projectedResolvent_hasSum_of_pow_norm_le {T₀ : Matrix κ κ ℂ} {e₀ : κ → ℂ} {C r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1)
    (hpow : ∀ n : ℕ, ‖(compProj e₀ * T₀ * compProj e₀) ^ n‖ ≤ C * r ^ n) :
    HasSum (fun n : ℕ ↦ compProj e₀ * (compProj e₀ * T₀ * compProj e₀) ^ n * compProj e₀)
      (projectedResolvent T₀ e₀) :=
  ((hasSum_inv_of_pow_norm_le _ hr0 hr1 hpow).2.mul_left _).mul_right _
theorem isUnit_one_sub_of_norm_lt_one {T₀ : Matrix κ κ ℂ} {e₀ : κ → ℂ}
    (hlt : ‖compProj e₀ * T₀ * compProj e₀‖ < 1) : IsUnit (1 - compProj e₀ * T₀ * compProj e₀) :=
  let : CompleteSpace (Matrix κ κ ℂ) := FiniteDimensional.completeSpace ℂ _
  .one_sub_of_norm_lt_one hlt
theorem projectedResolvent_hasSum_of_norm_lt_one {T₀ : Matrix κ κ ℂ} {e₀ : κ → ℂ}
    (hlt : ‖compProj e₀ * T₀ * compProj e₀‖ < 1) :
    HasSum (fun n : ℕ ↦ compProj e₀ * (compProj e₀ * T₀ * compProj e₀) ^ n * compProj e₀)
      (projectedResolvent T₀ e₀) := by
  let : CompleteSpace (Matrix κ κ ℂ) := FiniteDimensional.completeSpace ℂ _
  rw [projectedResolvent_def, Matrix.nonsing_inv_eq_ringInverse]
  exact ((hasSum_geom_series_inverse _ hlt).mul_left _).mul_right _
theorem projectedResolvent_hasSum_pow_of_norm_lt_one {T₀ : Matrix κ κ ℂ} {e₀ : κ → ℂ}
    (hnorm : star e₀ ⬝ᵥ e₀ = 1) (hR : T₀ *ᵥ e₀ = e₀) (hL : star e₀ ᵥ* T₀ = star e₀)
    (hlt : ‖compProj e₀ * T₀ * compProj e₀‖ < 1) : HasSum (fun n : ℕ ↦ compProj e₀ * T₀ ^ n *
      compProj e₀) (projectedResolvent T₀ e₀) := (funext fun n ↦
  compProj_mul_conj_pow_mul_compProj hnorm hR hL n) ▸ projectedResolvent_hasSum_of_norm_lt_one hlt
end NeumannSeries
end Resolvent

/-! ## Section 2: Recursive Perturbation Expansion (`app:PT`) -/
section RecursivePerturbation
private lemma sum_fin_eq_Icc {α : Type*} [AddCommMonoid α] (n : ℕ) (f : ℕ → α) :
    (∑ k : Fin n, f (k.1 + 1)) = ∑ k ∈ Finset.Icc 1 n, f k :=
  Finset.sum_bij (fun k _ ↦ k.1 + 1) (fun k _ ↦ Finset.mem_Icc.mpr ⟨by omega, k.isLt⟩)
    (fun _ _ _ _ h ↦ Fin.ext (by omega)) (fun m hm ↦ by
      rw [Finset.mem_Icc] at hm
      exact ⟨⟨m - 1, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩) fun _ _ ↦ rfl
private lemma tsum_fintype_sum {κ : Type*} [Fintype κ] {f : κ → ℕ → ℂ}
    (hf : ∀ j : κ, Summable (f j)) : (∑ j : κ, ∑' n : ℕ, f j n) = ∑' n : ℕ, ∑ j : κ, f j n := by
  classical
  have h (s : Finset κ) : (∑ j ∈ s, ∑' n : ℕ, f j n) = ∑' n : ℕ, ∑ j ∈ s, f j n := by
    induction s using Finset.induction with | empty => simp | @insert a s ha ih =>
      rw [Finset.sum_insert ha, ih, ← (hf a).tsum_add (summable_sum fun j _ ↦ hf j)]
      exact tsum_congr fun n ↦ (Finset.sum_insert (f := fun j ↦ f j n) ha).symm
  exact h Finset.univ
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
/-- Perturbative eigenvector coefficients `|λ⟩^{(n)}` from Eqs. 1597–1599 (`app:PT`). -/
def pertVec (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) : ℕ → (κ → ℂ)
  | 0 => e₀ | 1 => G *ᵥ (Tbar *ᵥ e₀)
  | n + 2 => ∑ k : Fin (n + 1), G *ᵥ (((if k.1 + 1 = 1 then Tbar else 0) -
      (star e₀ ⬝ᵥ (Tbar *ᵥ pertVec Tbar G e₀ k.1)) • (1 : Matrix κ κ ℂ)) *ᵥ
      pertVec Tbar G e₀ (n + 1 - k.1))
termination_by n => n
decreasing_by all_goals omega
/-- Perturbative eigenvalue coefficients `λ^{(n)}` from Eq. `eq:recursiveeval` (line 1596). -/
def pertVal (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) : ℕ → ℂ
  | 0 => 1 | n + 1 => star e₀ ⬝ᵥ (Tbar *ᵥ pertVec Tbar G e₀ n)
/-- Perturbation operator `\mathcal{K}_k = \delta_{k,1} \bar{\mathcal{T}}_\epsilon -
\lambda^{(k)} 1` from Eq. `eq:Kktilde` (line 986). -/
def pertK (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) (k : ℕ) : Matrix κ κ ℂ :=
  (if k = 1 then Tbar else 0) - pertVal Tbar G e₀ k • (1 : Matrix κ κ ℂ)
lemma pertVal_def (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) : pertVal Tbar G e₀ = fun n ↦ match n with
    | 0 => 1 | n + 1 => star e₀ ⬝ᵥ (Tbar *ᵥ pertVec Tbar G e₀ n) := by ext n; cases n <;> rfl
@[simp] lemma pertVal_zero (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) :
    pertVal Tbar G e₀ 0 = 1 := by rfl
lemma pertVal_succ (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) (n : ℕ) :
    pertVal Tbar G e₀ (n + 1) = star e₀ ⬝ᵥ (Tbar *ᵥ pertVec Tbar G e₀ n) := by rfl
@[simp] lemma pertVec_zero (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) :
    pertVec Tbar G e₀ 0 = e₀ := by rw [pertVec]
@[simp] lemma pertVec_one (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) :
    pertVec Tbar G e₀ 1 = G *ᵥ (Tbar *ᵥ e₀) := by rw [pertVec]
lemma pertVec_add_two (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) (n : ℕ) : pertVec Tbar G e₀ (n + 2) =
    ∑ k ∈ Finset.Icc 1 (n + 1), G *ᵥ (pertK Tbar G e₀ k *ᵥ pertVec Tbar G e₀ (n + 2 - k)) := by
  rw [pertVec, ← sum_fin_eq_Icc (n + 1) _]; exact Finset.sum_congr rfl fun k _ ↦ by
    dsimp only [pertK]; rw [pertVal_succ, show n + 2 - (k.1 + 1) = n + 1 - k.1 by omega]
lemma pertVec_eq_sum (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) {n : ℕ} (hn : 2 ≤ n) :
    pertVec Tbar G e₀ n =
      ∑ k ∈ Finset.Icc 1 (n - 1), G *ᵥ (pertK Tbar G e₀ k *ᵥ pertVec Tbar G e₀ (n - k)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [show m + 2 - 1 = m + 1 by omega]; exact pertVec_add_two Tbar G e₀ m
lemma pertK_def (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) (k : ℕ) :
    pertK Tbar G e₀ k = (if k = 1 then Tbar else 0) - pertVal Tbar G e₀ k • 1 := by rfl
lemma pertK_one (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) :
    pertK Tbar G e₀ 1 = Tbar - pertVal Tbar G e₀ 1 • 1 := by simp [pertK_def]
lemma pertK_of_ne_one (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) {k : ℕ} (hk : k ≠ 1) :
    pertK Tbar G e₀ k = -(pertVal Tbar G e₀ k • 1) := by simp [pertK_def, hk]
lemma star_e0_dotProduct_pertVec_succ {Tbar G : Matrix κ κ ℂ} {e₀ : κ → ℂ}
    (hGleft : star e₀ ᵥ* G = 0) (n : ℕ) : star e₀ ⬝ᵥ pertVec Tbar G e₀ (n + 1) = 0 := by
  have hdot (w : κ → ℂ) : star e₀ ⬝ᵥ (G *ᵥ w) = 0 := by
    rw [Matrix.dotProduct_mulVec, hGleft, zero_dotProduct]
  cases n with | zero => rw [pertVec_one, hdot] | succ _ =>
    rw [pertVec_add_two, dotProduct_sum]; exact Finset.sum_eq_zero fun _ _ ↦ hdot _
/-- Order-`n` perturbative equation (Eq. `eq:pertordern`, line 1587). -/
theorem pertOrderRecurrence {T₀ Tbar G : Matrix κ κ ℂ} {e₀ : κ → ℂ}
    (hQG : (1 - T₀) * G = compProj e₀) (hGleft : star e₀ ᵥ* G = 0) {n : ℕ} (hn : 1 ≤ n) :
    (1 - T₀) *ᵥ pertVec Tbar G e₀ n = Tbar *ᵥ pertVec Tbar G e₀ (n - 1) -
      ∑ k ∈ Finset.Icc 1 n, pertVal Tbar G e₀ k • pertVec Tbar G e₀ (n - k) := by
  have hQG' (w) : (1 - T₀) *ᵥ (G *ᵥ w) = compProj e₀ *ᵥ w := by rw [Matrix.mulVec_mulVec, hQG]
  rcases n with _ | _ | d; · omega
  · rw [pertVec_one, hQG', compProj_mulVec, pertVec_zero, Finset.Icc_self, Finset.sum_singleton,
      Nat.sub_self, pertVec_zero, pertVal_succ, pertVec_zero]
  · rw [pertVec_add_two, Matrix.mulVec_sum]
    have hterm : ∀ k ∈ Finset.Icc 1 (d + 1), (1 - T₀) *ᵥ (G *ᵥ (pertK Tbar G e₀ k *ᵥ
        pertVec Tbar G e₀ (d + 2 - k))) = (if k = 1 then Tbar *ᵥ pertVec Tbar G e₀ (d + 1) -
        pertVal Tbar G e₀ (d + 2) • e₀ else 0) - pertVal Tbar G e₀ k •
        pertVec Tbar G e₀ (d + 2 - k) := by
      intro k hk; rw [Finset.mem_Icc] at hk; rw [hQG', compProj_mulVec]
      have horth := star_e0_dotProduct_pertVec_succ (Tbar := Tbar) hGleft (d + 1 - k)
      rw [show d + 1 - k + 1 = d + 2 - k by omega] at horth
      rw [pertK_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, horth, smul_zero, sub_zero]; split_ifs with hk1
      · subst hk1; simp [show d + 2 - 1 = d + 1 by omega, ← pertVal_succ Tbar G e₀ (d + 1)]; abel
      · simp
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq',
      show Finset.Icc 1 (d + 2) = insert (d + 2) (Finset.Icc 1 (d + 1)) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
      Finset.sum_insert (by simp), Nat.sub_self, pertVec_zero]
    simp only [Finset.mem_Icc.mpr ⟨le_rfl, Nat.le_add_left 1 d⟩, ↓reduceIte, Nat.add_sub_cancel]
    abel
theorem pertOrderRecurrence_resolvent {T₀ Tbar : Matrix κ κ ℂ} {e₀ : κ → ℂ}
    (hnorm : star e₀ ⬝ᵥ e₀ = 1) (hR : T₀ *ᵥ e₀ = e₀) (hL : star e₀ ᵥ* T₀ = star e₀)
    (hunit : IsUnit (1 - compProj e₀ * T₀ * compProj e₀)) {n : ℕ} (hn : 1 ≤ n) :
    (1 - T₀) *ᵥ pertVec Tbar (projectedResolvent T₀ e₀) e₀ n =
      Tbar *ᵥ pertVec Tbar (projectedResolvent T₀ e₀) e₀ (n - 1) -
        ∑ k ∈ Finset.Icc 1 n, pertVal Tbar (projectedResolvent T₀ e₀) e₀ k •
          pertVec Tbar (projectedResolvent T₀ e₀) e₀ (n - k) :=
  pertOrderRecurrence (one_sub_mul_projectedResolvent hnorm hR hL hunit)
    (star_vecMul_projectedResolvent hnorm) hn
/-- Perturbative eigenvalue power series `λ(x) = 1 + ∑' n, x^{n+1} λ^{(n+1)}` (`eq:lambdax`). -/
noncomputable def pertEigenvalueSeries (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) (x : ℂ) : ℂ :=
  1 + ∑' n : ℕ, x ^ (n + 1) * pertVal Tbar G e₀ (n + 1)
/-- Perturbative eigenvector power series `|λ(x)⟩ = |e₀⟩ + ∑' n, x^{n+1} |λ⟩^{(n+1)}`. -/
noncomputable def pertEigenvectorSeries (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) (x : ℂ) : κ → ℂ :=
  e₀ + ∑' n : ℕ, x ^ (n + 1) • pertVec Tbar G e₀ (n + 1)
lemma pertEigenvalueSeries_def (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) (x : ℂ) :
    pertEigenvalueSeries Tbar G e₀ x = 1 + ∑' n : ℕ, x ^ (n + 1) * pertVal Tbar G e₀ (n + 1) :=
  by rfl
lemma pertEigenvectorSeries_def (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) (x : ℂ) :
    pertEigenvectorSeries Tbar G e₀ x = e₀ + ∑' n : ℕ, x ^ (n + 1) • pertVec Tbar G e₀ (n + 1) :=
  by rfl
lemma pertEigenvalueSeries_eq_tsum {Tbar G : Matrix κ κ ℂ} {e₀ : κ → ℂ} {x : ℂ}
    (hsum : Summable (fun n : ℕ ↦ x ^ n * pertVal Tbar G e₀ n)) :
    pertEigenvalueSeries Tbar G e₀ x = ∑' n : ℕ, x ^ n * pertVal Tbar G e₀ n := by
  rw [pertEigenvalueSeries_def, hsum.tsum_eq_zero_add, pow_zero, one_mul, pertVal_zero]
lemma pertEigenvectorSeries_eq_tsum {Tbar G : Matrix κ κ ℂ} {e₀ : κ → ℂ} {x : ℂ}
    (hsum : Summable (fun n : ℕ ↦ x ^ n • pertVec Tbar G e₀ n)) :
    pertEigenvectorSeries Tbar G e₀ x = ∑' n : ℕ, x ^ n • pertVec Tbar G e₀ n := by
  rw [pertEigenvectorSeries_def, hsum.tsum_eq_zero_add, pow_zero, one_smul, pertVec_zero]
/-- Exactness of the dressed perturbation series: under absolute convergence, `(λ(x), |λ(x)⟩)`
solves `(T₀ + x Tbar) |λ(x)⟩ = λ(x) |λ(x)⟩` (`eq:perturbativeeeq`) with `⟨e₀ | λ(x)⟩ = 1`. -/
theorem pertSeries_isEigenvector {T₀ Tbar G : Matrix κ κ ℂ} {e₀ : κ → ℂ} {x : ℂ}
    (hnorm : star e₀ ⬝ᵥ e₀ = 1) (hR : T₀ *ᵥ e₀ = e₀)
    (hQG : (1 - T₀) * G = compProj e₀) (hGleft : star e₀ ᵥ* G = 0)
    (hlam : Summable (fun n : ℕ ↦ ‖x ^ n * pertVal Tbar G e₀ n‖))
    (hvec : Summable (fun n : ℕ ↦ ‖x ^ n • pertVec Tbar G e₀ n‖)) :
    (T₀ + x • Tbar) *ᵥ pertEigenvectorSeries Tbar G e₀ x =
        pertEigenvalueSeries Tbar G e₀ x • pertEigenvectorSeries Tbar G e₀ x ∧
      star e₀ ⬝ᵥ pertEigenvectorSeries Tbar G e₀ x = 1 := by
  have hv (i : κ) : Summable (fun n ↦ ‖x ^ n * pertVec Tbar G e₀ n i‖) := .of_nonneg_of_le
    (fun _ ↦ norm_nonneg _) (fun n ↦ norm_le_pi_norm (x ^ n • pertVec Tbar G e₀ n) i) hvec
  have hpi (j : κ) : (∑' n, x ^ n • pertVec Tbar G e₀ n) j = ∑' n, x ^ n * pertVec Tbar G e₀ n j :=
    (hvec.of_norm.hasSum.map (ContinuousLinearMap.proj (R := ℂ) j)
      (ContinuousLinearMap.proj (R := ℂ) j).continuous).tsum_eq.symm
  constructor
  · ext i
    rw [pertEigenvalueSeries_eq_tsum hlam.of_norm, pertEigenvectorSeries_eq_tsum hvec.of_norm]
    have hM (M : Matrix κ κ ℂ) : (M *ᵥ ∑' n, x ^ n • pertVec Tbar G e₀ n) i =
        ∑' n, x ^ n * (M *ᵥ pertVec Tbar G e₀ n) i := by
      simp only [Matrix.mulVec, dotProduct, hpi, ← tsum_mul_left]
      rw [tsum_fintype_sum fun j ↦ (hv j).of_norm.mul_left (M i j)]
      exact tsum_congr fun n ↦ by simp only [Finset.mul_sum, mul_left_comm (M i _)]
    have hsum_mv (M : Matrix κ κ ℂ) : Summable fun n ↦ x ^ n * (M *ᵥ pertVec Tbar G e₀ n) i := by
      simp_rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact summable_sum fun j _ ↦ by simpa only [mul_left_comm] using (hv j).of_norm.mul_left _
    have hsumIf : Summable fun n ↦
        if n = 0 then (0 : ℂ) else x ^ n * (Tbar *ᵥ pertVec Tbar G e₀ (n - 1)) i :=
      (summable_nat_add_iff 1).mp (by simpa [pow_succ', mul_assoc] using (hsum_mv Tbar).mul_left x)
    have hcoeff (n : ℕ) : (∑ k ∈ Finset.range (n + 1), (x ^ k * pertVal Tbar G e₀ k) *
        (x ^ (n - k) * pertVec Tbar G e₀ (n - k) i)) = x ^ n * (T₀ *ᵥ pertVec Tbar G e₀ n) i +
          if n = 0 then 0 else x ^ n * (Tbar *ᵥ pertVec Tbar G e₀ (n - 1)) i := by
      cases n with | zero => simp [hR] | succ m =>
        have hrec := congrFun (pertOrderRecurrence (Tbar := Tbar) hQG hGleft (n := m + 1)
          (by omega)) i
        simp only [Matrix.sub_mulVec, Matrix.one_mulVec, Pi.sub_apply, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Nat.add_sub_cancel] at hrec
        rw [Finset.sum_range_eq_add_Ico _ (Nat.succ_pos _), pow_zero, pertVal_zero, mul_one,
          one_mul, Nat.sub_zero, show Finset.Ico 1 (m + 2) = Finset.Icc 1 (m + 1) by
            ext; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega,
          show ∑ k ∈ Finset.Icc 1 (m + 1), (x ^ k * pertVal Tbar G e₀ k) *
              (x ^ (m + 1 - k) * pertVec Tbar G e₀ (m + 1 - k) i) = x ^ (m + 1) *
              ∑ k ∈ Finset.Icc 1 (m + 1), pertVal Tbar G e₀ k * pertVec Tbar G e₀ (m + 1 - k) i by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk ↦ by
              rw [Finset.mem_Icc] at hk
              rw [mul_mul_mul_comm, ← pow_add, show k + (m + 1 - k) = m + 1 by omega]]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]
        linear_combination x ^ (m + 1) * hrec
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hM T₀,
      hM Tbar, ← tsum_mul_left, show (∑' m, x * (x ^ m * (Tbar *ᵥ pertVec Tbar G e₀ m) i)) =
        ∑' n, if n = 0 then (0 : ℂ) else x ^ n * (Tbar *ᵥ pertVec Tbar G e₀ (n - 1)) i by
          rw [hsumIf.tsum_eq_zero_add]; simp [pow_succ', mul_assoc],
      ← (hsum_mv T₀).tsum_add hsumIf, ← tsum_congr hcoeff]
    simp only [Pi.smul_apply, smul_eq_mul, hpi]
    exact (tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hlam (hv i)).symm
  · rw [pertEigenvectorSeries_eq_tsum hvec.of_norm, dotProduct]
    simp_rw [Pi.star_apply, hpi, ← tsum_mul_left]
    rw [tsum_fintype_sum fun j ↦ (hv j).of_norm.mul_left _, tsum_eq_single 0]
    · simpa [dotProduct] using hnorm
    · intro n _; cases n with | zero => contradiction | succ m =>
      simp_rw [mul_left_comm (star (e₀ _)) (x ^ (m + 1)), ← Finset.mul_sum]
      simpa [dotProduct] using Or.inr (star_e0_dotProduct_pertVec_succ hGleft m)
private lemma sum_Icc_pertK (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) (n : ℕ) (f : ℕ → κ → ℂ) :
    ∑ k ∈ Finset.Icc 1 (n + 1), G *ᵥ (pertK Tbar G e₀ k *ᵥ f k) =
      G *ᵥ (Tbar *ᵥ f 1) - ∑ k ∈ Finset.Icc 1 (n + 1), pertVal Tbar G e₀ k • (G *ᵥ f k) := by
  have hite (k : ℕ) : G *ᵥ ((if k = 1 then Tbar else 0) *ᵥ f k) =
      if k = 1 then G *ᵥ (Tbar *ᵥ f k) else 0 := by split_ifs <;> simp
  simp_rw [pertK_def, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.mulVec_sub,
    Matrix.mulVec_smul, hite, Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp
/-- Converse uniqueness: any sequences `(c, w)` with `c 0 = 1`, `w 0 = e₀`,
`star e₀ ⬝ᵥ w n = 0` (`n ≥ 1`), and Eq. `eq:pertordern` equal `(pertVal, pertVec)`. -/
theorem perturbation_coeffs_unique {T₀ Tbar G : Matrix κ κ ℂ} {e₀ : κ → ℂ}
    (hnorm : star e₀ ⬝ᵥ e₀ = 1) (hL : star e₀ ᵥ* T₀ = star e₀)
    (hGQ : G * (1 - T₀) = compProj e₀) (hGe0 : G *ᵥ e₀ = 0)
    {c : ℕ → ℂ} {w : ℕ → (κ → ℂ)} (hc0 : c 0 = 1) (hw0 : w 0 = e₀)
    (horth : ∀ n : ℕ, 1 ≤ n → star e₀ ⬝ᵥ w n = 0)
    (hrec : ∀ n : ℕ, 1 ≤ n →
      (1 - T₀) *ᵥ w n = Tbar *ᵥ w (n - 1) - ∑ k ∈ Finset.Icc 1 n, c k • w (n - k)) :
    ∀ n : ℕ, c n = pertVal Tbar G e₀ n ∧ w n = pertVec Tbar G e₀ n := by
  intro n; induction n using Nat.strongRecOn with | ind n ih => cases n with
    | zero => exact ⟨hc0.trans (pertVal_zero _ _ _).symm, hw0.trans (pertVec_zero _ _ _).symm⟩
    | succ m =>
      have heqn := hrec (m + 1) (by omega)
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hdot := congrArg (star e₀ ⬝ᵥ ·) heqn
      rw [show star e₀ ⬝ᵥ ((1 - T₀) *ᵥ w (m + 1)) = 0 by rw [Matrix.dotProduct_mulVec,
          Matrix.vecMul_sub, Matrix.vecMul_one, hL, sub_self, zero_dotProduct], dotProduct_sub,
        dotProduct_sum, hIcc, Finset.sum_insert (by simp), Nat.sub_self, hw0, dotProduct_smul,
        smul_eq_mul, hnorm, mul_one, Finset.sum_eq_zero fun k hk ↦ by
          rw [Finset.mem_Icc] at hk
          rw [dotProduct_smul, smul_eq_mul, horth (m + 1 - k) (by omega), mul_zero], add_zero,
        Nat.add_sub_cancel] at hdot
      refine ⟨by rw [pertVal_succ, ← (ih m (by omega)).2]; exact (eq_of_sub_eq_zero
        hdot.symm).symm, ?_⟩
      have hG := congrArg (G *ᵥ ·) heqn
      rw [Matrix.mulVec_mulVec, hGQ, compProj_mulVec, horth (m + 1) (by omega), zero_smul,
        sub_zero, Matrix.mulVec_sub, Matrix.mulVec_sum, hIcc, Finset.sum_insert (by simp),
        Nat.sub_self, hw0, Matrix.mulVec_smul, hGe0, smul_zero, zero_add] at hG
      cases m with
      | zero => simp only [show Finset.Icc 1 0 = ∅ by decide, Finset.sum_empty, sub_zero,
          hw0] at hG; rwa [pertVec_one]
      | succ d =>
        rw [pertVec_add_two, sum_Icc_pertK, show d + 2 - 1 = d + 1 by omega, hG,
          Nat.add_sub_cancel, (ih (d + 1) (by omega)).2]; congr 1
        exact Finset.sum_congr rfl fun k hk ↦ by rw [Finset.mem_Icc] at hk; rw [
          Matrix.mulVec_smul, (ih k (by omega)).1, (ih (d + 2 - k) (by omega)).2]
end RecursivePerturbation

/-! ## Section 3: Composition Expansion, Symbols, and Conservation Laws -/
section CompositionAndSymbols
/-- Iterated operator chain `G K_{k₁} G ... K_{k_ℓ} v` from Eq. `eq:lambdaxn`. -/
def applyKChain {κ : Type*} [Fintype κ] (G : Matrix κ κ ℂ) (K : ℕ → Matrix κ κ ℂ) :
    List ℕ → (κ → ℂ) → (κ → ℂ)
  | [], v => v | k :: ks, v => G *ᵥ (K k *ᵥ applyKChain G K ks v)
@[simp] lemma applyKChain_nil {κ : Type*} [Fintype κ] (G : Matrix κ κ ℂ) (K : ℕ → Matrix κ κ ℂ)
    (v : κ → ℂ) : applyKChain G K [] v = v := by rfl
@[simp] lemma applyKChain_cons {κ : Type*} [Fintype κ] (G : Matrix κ κ ℂ) (K : ℕ → Matrix κ κ ℂ)
    (k : ℕ) (ks : List ℕ) (v : κ → ℂ) :
    applyKChain G K (k :: ks) v = G *ᵥ (K k *ᵥ applyKChain G K ks v) := by rfl
private lemma mulVec_list_sum {κ : Type*} [Fintype κ] (M : Matrix κ κ ℂ) (ls : List (κ → ℂ)) :
    M *ᵥ ls.sum = (ls.map (M *ᵥ ·)).sum := by induction ls <;> simp [Matrix.mulVec_add, *]
private lemma dotProduct_list_sum {κ : Type*} [Fintype κ] (v : κ → ℂ) (ls : List (κ → ℂ)) :
    v ⬝ᵥ ls.sum = (ls.map (v ⬝ᵥ ·)).sum := by induction ls <;> simp [dotProduct_add, *]

lemma sum_posCompositions_succ {α : Type*} [AddCommMonoid α] (m : ℕ) (f : List ℕ → α) :
    ((posCompositions (m + 1)).map f).sum = ∑ k ∈ Finset.Icc 1 (m + 1),
      ((posCompositions (m + 1 - k)).map fun ks ↦ f (k :: ks)).sum := by
  classical
  have hsub (k) : ((posCompositions (m + 1 - k)).map (f <| k :: ·)).sum =
      ∑ ks ∈ (posCompositions (m + 1 - k)).toFinset.image (k :: ·), f ks := by
    rw [← List.sum_toFinset _ (posCompositions_nodup _),
      Finset.sum_image fun _ _ _ _ h ↦ (List.cons.inj h).2]
  rw [← List.sum_toFinset _ (posCompositions_nodup (m + 1)),
    Finset.sum_congr rfl fun k _ ↦ hsub k, ← Finset.sum_biUnion]
  · congr 1; ext ks; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
      List.mem_toFinset, mem_posCompositions_iff]
    refine ⟨fun ⟨hp, hs⟩ ↦ ?_, fun ⟨k, hk, ks₀, ⟨hp, hs⟩, h⟩ ↦ h ▸ ⟨fun x hx ↦
      (List.mem_cons.mp hx).elim (· ▸ hk.1) (hp x), by simp [hs]; omega⟩⟩
    cases ks with | nil => simp at hs | cons k ks₀ => exact ⟨k, ⟨hp k (by simp), by
      simp only [List.sum_cons] at hs; omega⟩, ks₀, ⟨fun x hx ↦ hp x (by simp [hx]), by
      simp only [List.sum_cons] at hs; omega⟩, rfl⟩
  · intro k₁ _ k₂ _ hne; simp only [Function.onFun, Finset.disjoint_left, Finset.mem_image]
    rintro ks ⟨_, _, rfl⟩ ⟨_, _, h2⟩; exact hne (List.cons.inj h2).1.symm

variable {κ : Type*} [Fintype κ] [DecidableEq κ]
/-- Explicit positive-composition formula for `|λ⟩^{(n+1)}` (Eq. `eq:lambdaxn`, line 971). -/
theorem pertVec_eq_compSum (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) (n : ℕ) :
    pertVec Tbar G e₀ (n + 1) = ((posCompositions n).map
      fun ks ↦ applyKChain G (pertK Tbar G e₀) ks (G *ᵥ (Tbar *ᵥ e₀))).sum := by
  induction n using Nat.strongRecOn with | ind n ih => cases n with
    | zero => simp [posCompositions_zero]
    | succ m =>
      rw [pertVec_add_two, sum_posCompositions_succ]; exact Finset.sum_congr rfl fun k hk ↦ by
        rw [Finset.mem_Icc] at hk; rw [show m + 2 - k = (m + 1 - k) + 1 by omega,
          ih (m + 1 - k) (by omega), mulVec_list_sum, mulVec_list_sum, List.map_map,
          List.map_map]; rfl
/-- Explicit positive-composition formula for `λ^{(n+2)}` (Eq. `eq:lambdaxn`, line 978). -/
theorem pertVal_eq_compSum (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) (n : ℕ) :
    pertVal Tbar G e₀ (n + 2) = ((posCompositions n).map fun ks ↦
      star e₀ ⬝ᵥ (Tbar *ᵥ applyKChain G (pertK Tbar G e₀) ks (G *ᵥ (Tbar *ᵥ e₀)))).sum := by
  rw [pertVal_succ, pertVec_eq_compSum, mulVec_list_sum, dotProduct_list_sum, List.map_map,
    List.map_map]; rfl
/-- Right-hand symbol vector `Tbar G^{k₁} Tbar ... G^{k_m} Tbar |e₀⟩`. -/
def symbolVec (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) : List ℕ → (κ → ℂ)
  | [] => Tbar *ᵥ e₀ | k :: ks => Tbar *ᵥ ((G ^ k) *ᵥ symbolVec Tbar G e₀ ks)
@[simp] lemma symbolVec_nil (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) :
    symbolVec Tbar G e₀ [] = Tbar *ᵥ e₀ := by rfl
@[simp] lemma symbolVec_cons (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) (k : ℕ) (ks : List ℕ) :
    symbolVec Tbar G e₀ (k :: ks) = Tbar *ᵥ ((G ^ k) *ᵥ symbolVec Tbar G e₀ ks) := by rfl
/-- Expectation-value symbol `[k₁, ..., k_m] = ⟨e₀ | Tbar G^{k₁} ... G^{k_m} Tbar | e₀⟩`
(`eq:coefficients`, lines 996–997). -/
def pertSymbol (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) (ks : List ℕ) : ℂ :=
  star e₀ ⬝ᵥ symbolVec Tbar G e₀ ks
lemma pertSymbol_def (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) (ks : List ℕ) :
    pertSymbol Tbar G e₀ ks = star e₀ ⬝ᵥ symbolVec Tbar G e₀ ks := by rfl
@[simp] lemma pertSymbol_nil (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) :
    pertSymbol Tbar G e₀ [] = star e₀ ⬝ᵥ (Tbar *ᵥ e₀) := by rfl
@[simp] lemma pertSymbol_cons (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) (k : ℕ) (ks : List ℕ) :
    pertSymbol Tbar G e₀ (k :: ks) =
      star e₀ ⬝ᵥ (Tbar *ᵥ ((G ^ k) *ᵥ symbolVec Tbar G e₀ ks)) := by rfl
private def evalScalarTerms (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ)
    (ts : List (ℤ × List (List ℕ))) : ℂ :=
  (ts.map fun (σ, ms) ↦ (σ : ℂ) * (ms.map (pertSymbol Tbar G e₀)).prod).sum
private def evalVecTerms (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ)
    (ts : List (ℤ × List (List ℕ) × ℕ × List ℕ)) : κ → ℂ :=
  (ts.map fun (σ, ms, d, ks) ↦
    ((σ : ℂ) * (ms.map (pertSymbol Tbar G e₀)).prod) • ((G ^ d) *ᵥ symbolVec Tbar G e₀ ks)).sum
private def pertTermsPair : ℕ → List (ℤ × List (List ℕ) × ℕ × List ℕ) × List (ℤ × List (List ℕ))
  | 0 => ([], []) | 1 => ([(1, [], 1, [])], [(1, [[]])])
  | n + 2 => let prev := pertTermsPair (n + 1)
    (prev.1.map (fun (σ, ms, d, ks) ↦ (σ, ms, 1, d :: ks)) ++ (List.finRange (n + 1)).flatMap
      fun j ↦ (pertTermsPair (j.1 + 1)).2.flatMap fun (σ₁, ms₁) ↦
        (pertTermsPair (n + 1 - j.1)).1.map fun (σ₂, ms₂, d, ks) ↦
          (-σ₁ * σ₂, ms₁ ++ ms₂, d + 1, ks),
      prev.1.map fun (σ, ms, d, ks) ↦ (σ, (d :: ks) :: ms))
termination_by n => n
decreasing_by all_goals omega
/-- Signed symbolic monomial list for `|λ⟩^{(n)}` (`n ≥ 1`), encoding
`σ * (∏_{s ∈ ms} [s]) • G^d symbolVec(ks)`. -/
def pertVecTerms (n : ℕ) : List (ℤ × List (List ℕ) × ℕ × List ℕ) := (pertTermsPair n).1
/-- Signed symbolic monomial list for `λ^{(n)}` (`n ≥ 1`, Eq. `eq:perturbativesymbols`). -/
def pertScalarTerms (n : ℕ) : List (ℤ × List (List ℕ)) := (pertTermsPair n).2
private lemma pertVecTerms_add_two (n : ℕ) : pertVecTerms (n + 2) =
    (pertVecTerms (n + 1)).map (fun (σ, ms, d, ks) ↦ (σ, ms, 1, d :: ks)) ++
      (List.finRange (n + 1)).flatMap fun j ↦ (pertScalarTerms (j.1 + 1)).flatMap
        fun (σ₁, ms₁) ↦ (pertVecTerms (n + 1 - j.1)).map fun (σ₂, ms₂, d, ks) ↦
          (-σ₁ * σ₂, ms₁ ++ ms₂, d + 1, ks) := by rw [pertVecTerms, pertTermsPair]; rfl
private lemma pertScalarTerms_add_two (n : ℕ) : pertScalarTerms (n + 2) =
    (pertVecTerms (n + 1)).map fun (σ, ms, d, ks) ↦ (σ, (d :: ks) :: ms) := by
  rw [pertScalarTerms, pertTermsPair]; rfl
private lemma evalVecTerms_append (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) (a b) :
    evalVecTerms Tbar G e₀ (a ++ b) = evalVecTerms Tbar G e₀ a + evalVecTerms Tbar G e₀ b := by
  simp [evalVecTerms, List.map_append, List.sum_append]
private lemma evalVecTerms_map_shift (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) (σ₁ : ℤ)
    (ms₁ : List (List ℕ)) (vt : List (ℤ × List (List ℕ) × ℕ × List ℕ)) : evalVecTerms Tbar G e₀
      (vt.map fun (σ₂, ms₂, p, ks) ↦ (-σ₁ * σ₂, ms₁ ++ ms₂, p + 1, ks)) =
      -(((σ₁ : ℂ) * (ms₁.map (pertSymbol Tbar G e₀)).prod) •
        (G *ᵥ evalVecTerms Tbar G e₀ vt)) := by
  induction vt with | nil => simp [evalVecTerms] | cons t ts iht =>
    rcases t with ⟨σ₂, ms₂, p, ks⟩
    simp only [evalVecTerms, List.map_cons, List.sum_cons, List.map_append, List.prod_append,
      Int.cast_mul, Int.cast_neg] at iht ⊢
    rw [Matrix.mulVec_add, smul_add, neg_add, ← iht]; congr 1
    rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec, ← pow_succ', smul_smul, ← neg_smul]; congr 1; ring
private lemma evalVecTerms_flatMap_prod (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ)
    (sc : List (ℤ × List (List ℕ))) (vt : List (ℤ × List (List ℕ) × ℕ × List ℕ)) :
    evalVecTerms Tbar G e₀ (sc.flatMap fun (σ₁, ms₁) ↦ vt.map fun (σ₂, ms₂, p, ks) ↦
        (-σ₁ * σ₂, ms₁ ++ ms₂, p + 1, ks)) =
      -(evalScalarTerms Tbar G e₀ sc • (G *ᵥ evalVecTerms Tbar G e₀ vt)) := by
  induction sc with | nil => simp [evalVecTerms, evalScalarTerms] | cons s ss ihs =>
    rcases s with ⟨σ₁, ms₁⟩
    rw [List.flatMap_cons, evalVecTerms_append, evalVecTerms_map_shift, ihs]
    simp only [evalScalarTerms, List.map_cons, List.sum_cons, add_smul]; abel
private lemma pertVecTerms_succ_eq_eval (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) {n : ℕ}
    (hn : 1 ≤ n) : evalVecTerms Tbar G e₀ (pertVecTerms n) = pertVec Tbar G e₀ n ∧
      evalScalarTerms Tbar G e₀ (pertScalarTerms n) = pertVal Tbar G e₀ n := by
  induction n using Nat.strongRecOn with | ind n ih =>
    rcases n with _ | _ | d; · omega
    · simp [pertVecTerms, pertScalarTerms, pertTermsPair, evalVecTerms, evalScalarTerms,
        pertVal_succ]
    · have hih_v := (ih (d + 1) (by omega) (by omega)).1
      have hpartA : evalVecTerms Tbar G e₀ ((pertVecTerms (d + 1)).map fun (σ, ms, p, ks) ↦
          (σ, ms, 1, p :: ks)) = G *ᵥ (Tbar *ᵥ pertVec Tbar G e₀ (d + 1)) := by
        rw [← hih_v]; simp only [evalVecTerms, mulVec_list_sum, List.map_map, Function.comp_def,
          Matrix.mulVec_smul, pow_one, symbolVec_cons]
      have hflat (l : List (Fin (d + 1))) (F : Fin (d + 1) → _) : evalVecTerms Tbar G e₀
          (l.flatMap F) = (l.map fun j ↦ evalVecTerms Tbar G e₀ (F j)).sum := by
        induction l with | nil => simp [evalVecTerms] | cons _ _ ihl =>
          rw [List.flatMap_cons, evalVecTerms_append, ihl, List.map_cons, List.sum_cons]
      have hpartB : evalVecTerms Tbar G e₀ ((List.finRange (d + 1)).flatMap fun j ↦
          (pertScalarTerms (j.1 + 1)).flatMap fun (σ₁, ms₁) ↦ (pertVecTerms (d + 1 - j.1)).map
            fun (σ₂, ms₂, p, ks) ↦ (-σ₁ * σ₂, ms₁ ++ ms₂, p + 1, ks)) = -(∑ k ∈ Finset.Icc
            1 (d + 1), pertVal Tbar G e₀ k • (G *ᵥ pertVec Tbar G e₀ (d + 2 - k))) := by
        rw [hflat, ← Fin.sum_univ_def, ← sum_fin_eq_Icc (d + 1) _, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [evalVecTerms_flatMap_prod, (ih (j.1 + 1) (by omega) (by omega)).2,
            show d + 2 - (j.1 + 1) = d + 1 - j.1 by omega,
            (ih (d + 1 - j.1) (by omega) (by omega)).1]
      refine ⟨by rw [pertVecTerms_add_two, evalVecTerms_append, hpartA, hpartB, pertVec_add_two,
        sum_Icc_pertK]; exact sub_eq_add_neg _ _, ?_⟩
      rw [pertScalarTerms_add_two, pertVal_succ, ← hih_v]
      simp only [evalScalarTerms, evalVecTerms, mulVec_list_sum, dotProduct_list_sum, List.map_map]
      congr 1; exact List.map_congr_left fun ⟨σ, ms, p, ks⟩ _ ↦ by
        simp only [Function.comp_def, List.map_cons, List.prod_cons, Matrix.mulVec_smul,
          dotProduct_smul, smul_eq_mul, pertSymbol_cons]; ring
/-- Symbolic monomial expansion of `λ^{(n)}` (`n ≥ 1`, Eq. `eq:perturbativesymbols`). -/
theorem pertVal_eq_scalarTerms_sum (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) {n : ℕ} (hn : 1 ≤ n) :
    pertVal Tbar G e₀ n =
      ((pertScalarTerms n).map fun (σ, ms) ↦ (σ : ℂ) * (ms.map (pertSymbol Tbar G e₀)).prod).sum :=
  (pertVecTerms_succ_eq_eval Tbar G e₀ hn).2.symm
lemma pertVal_one (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) :
    pertVal Tbar G e₀ 1 = pertSymbol Tbar G e₀ [] := by
  rw [pertVal_eq_scalarTerms_sum _ _ _ le_rfl]; simp [pertScalarTerms, pertTermsPair]
lemma pertVal_two (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) :
    pertVal Tbar G e₀ 2 = pertSymbol Tbar G e₀ [1] := by
  rw [pertVal_eq_scalarTerms_sum _ _ _ (by omega)]; simp [pertScalarTerms, pertTermsPair]
lemma pertVal_three (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) : pertVal Tbar G e₀ 3 =
    pertSymbol Tbar G e₀ [1, 1] - pertSymbol Tbar G e₀ [] * pertSymbol Tbar G e₀ [2] := by
  rw [pertVal_eq_scalarTerms_sum _ _ _ (by omega)]
  simp [pertScalarTerms, pertTermsPair, List.finRange_succ]; ring
lemma pertScalarTerms_three : pertScalarTerms 3 = [(1, [[1, 1]]), (-1, [[2], []])] := by
  simp [pertScalarTerms, pertTermsPair, List.finRange_succ]
lemma pertVal_four (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) : pertVal Tbar G e₀ 4 =
    pertSymbol Tbar G e₀ [1, 1, 1] - pertSymbol Tbar G e₀ [1] * pertSymbol Tbar G e₀ [2] -
      pertSymbol Tbar G e₀ [] * pertSymbol Tbar G e₀ [2, 1] - pertSymbol Tbar G e₀ [] *
      pertSymbol Tbar G e₀ [1, 2] + pertSymbol Tbar G e₀ [] ^ 2 * pertSymbol Tbar G e₀ [3] := by
  rw [pertVal_eq_scalarTerms_sum _ _ _ (by omega)]
  simp [pertScalarTerms, pertTermsPair, List.finRange_succ]; ring
/-- Low-order expansion for `λ^{(5)}` (Eq. `eq:lambda1`, repairing `2[0][1][3]` to
`2[\phantom{,}][1][3]`). -/
lemma pertVal_five (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) : pertVal Tbar G e₀ 5 =
    pertSymbol Tbar G e₀ [1, 1, 1, 1] - pertSymbol Tbar G e₀ [1, 1] * pertSymbol Tbar G e₀ [2] +
      pertSymbol Tbar G e₀ [] * pertSymbol Tbar G e₀ [2] ^ 2 - pertSymbol Tbar G e₀ [1, 2] *
      pertSymbol Tbar G e₀ [1] - pertSymbol Tbar G e₀ [2, 1] * pertSymbol Tbar G e₀ [1] +
      2 * pertSymbol Tbar G e₀ [] * pertSymbol Tbar G e₀ [1] * pertSymbol Tbar G e₀ [3] -
      pertSymbol Tbar G e₀ [] * pertSymbol Tbar G e₀ [2, 1, 1] - pertSymbol Tbar G e₀ [] *
      pertSymbol Tbar G e₀ [1, 2, 1] - pertSymbol Tbar G e₀ [] * pertSymbol Tbar G e₀ [1, 1, 2] +
      pertSymbol Tbar G e₀ [] ^ 2 * pertSymbol Tbar G e₀ [3, 1] + pertSymbol Tbar G e₀ [] ^ 2 *
      pertSymbol Tbar G e₀ [2, 2] + pertSymbol Tbar G e₀ [] ^ 2 * pertSymbol Tbar G e₀ [1, 3] -
      pertSymbol Tbar G e₀ [] ^ 3 * pertSymbol Tbar G e₀ [4] := by
  rw [pertVal_eq_scalarTerms_sum _ _ _ (by omega)]
  simp [pertScalarTerms, pertTermsPair, List.finRange_succ]; ring
private lemma flatMap_prod_length (sc : List (ℤ × List (List ℕ)))
    (vt : List (ℤ × List (List ℕ) × ℕ × List ℕ)) : (sc.flatMap fun (σ₁, ms₁) ↦
      vt.map fun (σ₂, ms₂, p, ks) ↦ (-σ₁ * σ₂, ms₁ ++ ms₂, p + 1, ks)).length =
      sc.length * vt.length := by induction sc with | nil => simp | cons _ _ ihs =>
  rw [List.flatMap_cons, List.length_append, List.length_map, ihs]; simp; ring
private def VecInv (n : ℕ) (t : ℤ × List (List ℕ) × ℕ × List ℕ) : Prop :=
  (t.1 = 1 ∨ t.1 = -1) ∧ 1 ≤ t.2.2.1 ∧ (∀ k ∈ t.2.2.2, 1 ≤ k) ∧
    (∀ s ∈ t.2.1, ∀ k ∈ s, 1 ≤ k) ∧
    (t.2.1.map (fun s ↦ s.length + 1)).sum + t.2.2.2.length + 2 = n + 1 ∧
    (t.2.1.map List.sum).sum + t.2.2.1 + t.2.2.2.sum = n
private def ScalarInv (n : ℕ) (t : ℤ × List (List ℕ)) : Prop :=
  (t.1 = 1 ∨ t.1 = -1) ∧ (∀ s ∈ t.2, ∀ k ∈ s, 1 ≤ k) ∧
    (t.2.map (fun s ↦ s.length + 1)).sum = n ∧ (t.2.map List.sum).sum = n - 1 ∧
    (n = 1 → t.2 = [[]]) ∧ (2 ≤ n → 1 ≤ (t.2.filter (· ≠ [])).length)
private lemma pertTerms_props {n : ℕ} (hn : 1 ≤ n) :
    ((pertVecTerms n).length = pertTermCount (n + 1) ∧
      (pertScalarTerms n).length = pertTermCount n) ∧
    ((∀ t ∈ pertVecTerms n, VecInv n t) ∧ (∀ t ∈ pertScalarTerms n, ScalarInv n t)) := by
  induction n using Nat.strongRecOn with | ind n ih =>
    rcases n with _ | _ | d; · omega
    · simp [pertVecTerms, pertScalarTerms, pertTermsPair, VecInv, ScalarInv]
    · have hih := ih (d + 1) (by omega) (by omega)
      have hB : ((List.finRange (d + 1)).flatMap fun j ↦ (pertScalarTerms (j.1 + 1)).flatMap
          fun (σ₁, ms₁) ↦ (pertVecTerms (d + 1 - j.1)).map fun (σ₂, ms₂, p, ks) ↦
            (-σ₁ * σ₂, ms₁ ++ ms₂, p + 1, ks)).length =
          ∑ k ∈ Finset.Icc 1 (d + 1), pertTermCount k * pertTermCount (d + 3 - k) := by
        rw [List.length_flatMap, ← Fin.sum_univ_def, ← sum_fin_eq_Icc (d + 1) _]
        exact Finset.sum_congr rfl fun j _ ↦ by
          rw [flatMap_prod_length, (ih (j.1 + 1) (by omega) (by omega)).1.2,
            show d + 3 - (j.1 + 1) = d + 1 - j.1 + 1 by omega,
            (ih (d + 1 - j.1) (by omega) (by omega)).1.1]
      refine ⟨⟨by rw [pertVecTerms_add_two, List.length_append, List.length_map, hih.1.1, hB,
          pertTermCount_recurrence (d + 3) (by omega), show d + 3 - 1 = d + 2 by omega,
          show Finset.Icc 1 (d + 2) = insert (d + 2) (Finset.Icc 1 (d + 1)) by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega,
          Finset.sum_insert (by simp), show d + 3 - (d + 2) = 1 by omega, pertTermCount_one,
          mul_one, add_comm], by rw [pertScalarTerms_add_two, List.length_map, hih.1.1]⟩, ?_, ?_⟩
      · intro t ht; rcases List.mem_append.mp (pertVecTerms_add_two d ▸ ht) with hA | hB'
        · obtain ⟨⟨σ, ms, p, ks⟩, hmem, rfl⟩ := List.mem_map.mp hA
          obtain ⟨hσ, hp, hks, hms, htC, hgC⟩ := hih.2.1 _ hmem; dsimp only [VecInv] at *
          exact ⟨hσ, le_rfl, fun k hk ↦ (List.mem_cons.mp hk).elim (· ▸ hp) (hks k), hms,
            by simp only [List.length_cons] at htC ⊢; omega,
            by simp only [List.sum_cons] at hgC ⊢; omega⟩
        · obtain ⟨j, _, hj⟩ := List.mem_flatMap.mp hB'
          obtain ⟨⟨σ₁, ms₁⟩, hsc, hj'⟩ := List.mem_flatMap.mp hj
          obtain ⟨⟨σ₂, ms₂, p, ks⟩, hvt, rfl⟩ := List.mem_map.mp hj'; have hj_lt := j.isLt
          obtain ⟨hσ₁, hms₁, ht₁, hg₁, _⟩ := (ih (j.1 + 1) (by omega) (by omega)).2.2 _ hsc
          obtain ⟨hσ₂, hp, hks, hms₂, ht₂, hg₂⟩ :=
            (ih (d + 1 - j.1) (by omega) (by omega)).2.1 _ hvt
          dsimp only [VecInv, ScalarInv] at *
          exact ⟨by rcases hσ₁ with rfl | rfl <;> rcases hσ₂ with rfl | rfl <;> simp, by omega,
            hks, fun s hs ↦ (List.mem_append.mp hs).elim (hms₁ s) (hms₂ s),
            by simp only [List.map_append, List.sum_append] at ht₁ ht₂ ⊢; omega,
            by simp only [List.map_append, List.sum_append] at hg₁ hg₂ ⊢; omega⟩
      · intro t ht; rw [pertScalarTerms_add_two, List.mem_map] at ht
        obtain ⟨⟨σ, ms, p, ks⟩, hmem, rfl⟩ := ht
        obtain ⟨hσ, hp, hks, hms, htC, hgC⟩ := hih.2.1 _ hmem; dsimp only [VecInv, ScalarInv] at *
        exact ⟨hσ, fun s hs ↦ (List.mem_cons.mp hs).elim
            (fun h ↦ h ▸ fun k hk ↦ (List.mem_cons.mp hk).elim (· ▸ hp) (hks k)) (hms s),
          by simp only [List.map_cons, List.sum_cons, List.length_cons] at htC ⊢; omega,
          by simp only [List.map_cons, List.sum_cons] at hgC ⊢; omega,
          fun h ↦ absurd h (by omega), fun _ ↦ by simp⟩
/-- The number of symbolic monomials at order `n ≥ 1` equals `𝒩_n = pertTermCount n`. -/
theorem pertScalarTerms_length {n : ℕ} (hn : 1 ≤ n) :
    (pertScalarTerms n).length = pertTermCount n := (pertTerms_props hn).1.2
/-- Conservation laws (Eqs. 1026 and 1030) and sign/positivity invariants for every symbolic
monomial `(σ, ms)` at order `n ≥ 1`. -/
theorem pertScalarTerms_spec {n : ℕ} (hn : 1 ≤ n) {σ : ℤ} {ms : List (List ℕ)}
    (hmem : (σ, ms) ∈ pertScalarTerms n) :
    (σ = 1 ∨ σ = -1) ∧ (∀ s ∈ ms, ∀ k ∈ s, 1 ≤ k) ∧
      (ms.filter (· = [])).length +
        ((ms.filter (· ≠ [])).map fun s ↦ s.length + 1).sum = n ∧
      (ms.map List.sum).sum = n - 1 ∧ (n = 1 → ms = [[]]) ∧
      (2 ≤ n → 1 ≤ (ms.filter (· ≠ [])).length) := by
  rcases (pertTerms_props hn).2.2 (σ, ms) hmem with ⟨hσ, hpos, htC, hgC, h1, h2⟩
  have hpart (l : List (List ℕ)) : (l.filter (· = [])).length +
      ((l.filter (· ≠ [])).map fun s ↦ s.length + 1).sum = (l.map fun s ↦ s.length + 1).sum := by
    induction l with | nil => simp | cons s ss ih =>
      by_cases hs : s = []
      · rw [show (s :: ss).filter (· = []) = s :: ss.filter (· = []) by simp [hs], show
          (s :: ss).filter (· ≠ []) = ss.filter (· ≠ []) by simp [hs], List.length_cons,
          List.map_cons, List.sum_cons, hs, List.length_nil]; omega
      · rw [show (s :: ss).filter (· = []) = ss.filter (· = []) by simp [hs], show
          (s :: ss).filter (· ≠ []) = s :: ss.filter (· ≠ []) by simp [hs], List.map_cons,
          List.map_cons, List.sum_cons, List.sum_cons]; omega
  exact ⟨hσ, hpos, (hpart ms).trans htC, hgC, h1, h2⟩
/-- Symbolic expansion of `applyKChain G (pertK Tbar G e₀) ks (G *ᵥ (Tbar *ᵥ e₀))`
having exact length `compTermCount ks` (`#_{k₁,...,k_ℓ}`, Eqs. 1063–1067). -/
def compKVecTerms : List ℕ → List (ℤ × List (List ℕ) × ℕ × List ℕ)
  | [] => pertVecTerms 1
  | k :: ks => let tail := compKVecTerms ks
    if k = 1 then (tail.map fun (σ, ms, d, t) ↦ (σ, ms, 1, d :: t)) ++
      (tail.map fun (σ, ms, d, t) ↦ (-σ, [] :: ms, d + 1, t))
    else (pertScalarTerms k).flatMap fun (σ₁, ms₁) ↦
      tail.map fun (σ₂, ms₂, d, t) ↦ (-σ₁ * σ₂, ms₁ ++ ms₂, d + 1, t)
theorem compKVecTerms_length (ks : List ℕ) : (compKVecTerms ks).length = compTermCount ks := by
  induction ks with | nil => simp [compKVecTerms, pertVecTerms, pertTermsPair] | cons k ks ih =>
    rw [compKVecTerms, compTermCount_cons]; by_cases hk : k = 1
    · subst hk; simp [pertTermCount_one, ih]; ring
    · simp only [hk, ↓reduceIte, flatMap_prod_length, ih]
      cases k with
      | zero => simp [pertScalarTerms, pertTermsPair]
      | succ m => rw [pertScalarTerms_length (Nat.succ_pos m)]
end CompositionAndSymbols

/-! ## Section 4: Assumption 2 and Decay (`eq:lambdanboundmod`, `eq:eigenvalueapprox`) -/
section ExponentialDecay
variable {κ : Type*} [Fintype κ] [DecidableEq κ]
/-- Exponential scaling bound on expectation-value symbols (Assumption 2, lines 1033–1044). -/
def PertSymbolDecayBound (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) (α β γ t₀ t : ℝ) : Prop :=
  ‖pertSymbol Tbar G e₀ []‖ ≤ Real.exp (-β * (t - t₀)) ∧
    ∀ ks : List ℕ, ks ≠ [] → (∀ k ∈ ks, 1 ≤ k) → ‖pertSymbol Tbar G e₀ ks‖ ≤
      Real.exp (-β * (t - t₀)) * Real.exp (α * (ks.sum : ℝ)) *
        Real.exp (γ * ((ks.length + 1 : ℕ) : ℝ))
lemma pertSymbolDecayBound_def (Tbar G : Matrix κ κ ℂ) (e₀ : κ → ℂ) (α β γ t₀ t : ℝ) :
    PertSymbolDecayBound Tbar G e₀ α β γ t₀ t =
      (‖pertSymbol Tbar G e₀ []‖ ≤ Real.exp (-β * (t - t₀)) ∧ ∀ ks : List ℕ, ks ≠ [] →
        (∀ k ∈ ks, 1 ≤ k) → ‖pertSymbol Tbar G e₀ ks‖ ≤ Real.exp (-β * (t - t₀)) *
          Real.exp (α * (ks.sum : ℝ)) * Real.exp (γ * ((ks.length + 1 : ℕ) : ℝ))) := by rfl
private lemma evalProd_norm_le {Tbar G : Matrix κ κ ℂ} {e₀ : κ → ℂ} {α β γ t₀ t : ℝ}
    (hb : PertSymbolDecayBound Tbar G e₀ α β γ t₀ t) : ∀ ls : List (List ℕ),
      (∀ s ∈ ls, ∀ k ∈ s, 1 ≤ k) → ‖(ls.map (pertSymbol Tbar G e₀)).prod‖ ≤
        Real.exp (-β * (t - t₀)) ^ ls.length * Real.exp (α * ((ls.map List.sum).sum : ℝ)) *
          Real.exp (γ * ((((ls.filter (· ≠ [])).map fun s ↦ s.length + 1).sum : ℕ) : ℝ)) := by
  intro ls hls; induction ls with | nil => simp | cons s ss ihs =>
    simp only [List.map_cons, List.prod_cons, norm_mul, List.length_cons]
    have hs := hls s (by simp); have hss := ihs fun u hu ↦ hls u (by simp [hu])
    by_cases hs0 : s = []
    · subst hs0; simp only [List.sum_cons, List.sum_nil, zero_add, List.filter_cons, ne_eq,
        not_true_eq_false, decide_false, Bool.false_eq_true, ↓reduceIte]
      exact (mul_le_mul hb.1 hss (norm_nonneg _) (Real.exp_pos _).le).trans_eq
        (by rw [pow_succ']; ring)
    · simp only [List.filter_cons, ne_eq, hs0, not_false_eq_true, decide_true, ↓reduceIte,
        List.map_cons, List.sum_cons]
      refine (mul_le_mul (hb.2 s hs0 hs) hss (norm_nonneg _) (by positivity)).trans_eq ?_
      push_cast; simp only [pow_succ', mul_add, Real.exp_add]; ring
private lemma norm_sum_map_le {α E : Type*} [NormedAddCommGroup E] (l : List α) (f : α → E)
    {B : ℝ} (hf : ∀ x ∈ l, ‖f x‖ ≤ B) : ‖(l.map f).sum‖ ≤ (l.length : ℝ) * B := by
  induction l with | nil => simp | cons a t ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul,
      one_mul]
    linarith [norm_add_le (f a) (t.map f).sum, hf a (by simp), ih fun x hx ↦ hf x (by simp [hx])]
/-- Order-`n` perturbative coefficient bound `|λ^{(n)}| ≤ e^{-α - β(t - t₀)} e^{(α+γ)n} 𝒩_n`
(`eq:lambdanboundmod`, with repaired hypotheses `0 ≤ β`, `0 ≤ γ`, and `t₀ ≤ t`). -/
theorem pertVal_bound_of_assumption2 {Tbar G : Matrix κ κ ℂ} {e₀ : κ → ℂ} {α β γ t₀ t : ℝ}
    (hbound : PertSymbolDecayBound Tbar G e₀ α β γ t₀ t) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (ht : t₀ ≤ t) {n : ℕ} (hn : 1 ≤ n) : ‖pertVal Tbar G e₀ n‖ ≤
      Real.exp (-α - β * (t - t₀)) * Real.exp ((α + γ) * (n : ℝ)) * (pertTermCount n : ℝ) := by
  rw [pertVal_eq_scalarTerms_sum Tbar G e₀ hn]
  have hexp : Real.exp (-β * (t - t₀)) ≤ 1 := by rw [Real.exp_le_one_iff]; nlinarith
  set B := Real.exp (-α - β * (t - t₀)) * Real.exp ((α + γ) * (n : ℝ))
  have hres := norm_sum_map_le (B := B) (pertScalarTerms n)
    (fun (σ, ms) ↦ (σ : ℂ) * (ms.map (pertSymbol Tbar G e₀)).prod) fun ⟨σ, ms⟩ hmem ↦ by
      rcases pertScalarTerms_spec hn hmem with ⟨hσ, hpos, hlen, hsum, h1, h2⟩
      rw [norm_mul, show ‖(σ : ℂ)‖ = 1 by rcases hσ with rfl | rfl <;> simp, one_mul]
      have hne : 1 ≤ ms.length := (eq_or_lt_of_le hn).elim
        (fun h ↦ by rw [h1 h.symm]; simp) fun hn2 ↦ (h2 hn2).trans (List.length_filter_le _ _)
      refine (evalProd_norm_le hbound ms hpos).trans (le_trans (b := Real.exp (-β * (t - t₀)) *
        Real.exp (α * ((ms.map List.sum).sum : ℝ)) * Real.exp (γ * (n : ℝ))) ?_ (le_of_eq ?_))
      · gcongr
        · exact (pow_le_pow_of_le_one (Real.exp_pos _).le hexp hne).trans_eq (pow_one _)
        · exact_mod_cast (Nat.le_add_left _ _).trans hlen.le
      · simp only [B, ← Real.exp_add, hsum, Nat.cast_sub hn, Nat.cast_one]; congr 1; ring
  rwa [pertScalarTerms_length hn, mul_comm] at hres
/-- Exponential convergence bound `|λ(x) - 1| ≤ (e^{-α + β t₀} / 2) e^{-β t}` for
`0 ≤ x ≤ ε ≤ e^{-(α+γ)} / 4` (Eq. `eq:eigenvalueapprox`, lines 1085–1092). -/
theorem pertSeries_exp_decay {Tbar G : Matrix κ κ ℂ} {e₀ : κ → ℂ} {α β γ t₀ x ε t : ℝ}
    (hx0 : 0 ≤ x) (hxε : x ≤ ε) (hε : ε ≤ Real.exp (-(α + γ)) / 4) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (ht : t₀ ≤ t) (hbound : PertSymbolDecayBound Tbar G e₀ α β γ t₀ t) :
    Summable (fun n : ℕ ↦ ‖(x : ℂ) ^ (n + 1) * pertVal Tbar G e₀ (n + 1)‖) ∧
      ‖pertEigenvalueSeries Tbar G e₀ x - 1‖ ≤
        (Real.exp (-α + β * t₀) / 2) * Real.exp (-β * t) := by
  obtain ⟨hsum, hle⟩ := catalan_bound_of_exp_decay hx0 hxε hε fun n ↦ by
    simpa only [Nat.cast_add, Nat.cast_one] using
      pertVal_bound_of_assumption2 hbound hβ hγ ht (n := n + 1) (Nat.succ_pos n)
  exact ⟨by simpa only [Complex.real_smul, Complex.ofReal_pow] using hsum,
    by simpa only [pertEigenvalueSeries_def, add_sub_cancel_left, Complex.real_smul,
      Complex.ofReal_pow] using hle⟩
end ExponentialDecay
end Papers.arxiv_2402_19096
