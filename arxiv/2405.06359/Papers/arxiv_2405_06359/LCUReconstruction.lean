module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rui-Bin Xu, Zhu-Jun Zheng, Zheng Zheng,
   "Quantum Krylov-Subspace Method Based Linear Solver", arXiv:2405.06359,
   https://arxiv.org/abs/2405.06359. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.Bipartite
public import CslibFrontier.Foundations.Quantum.Measurement
public import Papers.arxiv_2405_06359.Defs

import CslibFrontier.Foundations.LinearAlgebra.Matrix.UnitaryGroup
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Linear Combination of Unitaries (LCU) Reconstruction for `arXiv:2405.06359`

This module formalizes Section 3.1 (`\label{3.1}`, `main.tex:185-203`, Figure 3) and the error
propagation and scaling claims from Sections 3.2–3.3 (`main.tex:209,226,233`) of Rui-Bin Xu,
Zhu-Jun Zheng, and Zheng Zheng, *Quantum Krylov-Subspace Method Based Linear Solver*
(`arXiv:2405.06359`).

## Main definitions

* `Papers.arxiv_2405_06359.lcuOperator`: linear combination $\mathcal{M} = \sum_n c_n U_n$.
* `Papers.arxiv_2405_06359.lcuPrepState`: ancilla superposition state
  $\frac{1}{\sqrt{c}} \sum_n \sqrt{c_n}\ket{n}$ (`main.tex:187`).
* `Papers.arxiv_2405_06359.lcuSelectMatrix`: controlled-select operator
  $\mathcal{U} = \sum_n \ket{n}\bra{n} \otimes U_n$ (`main.tex:187`).
* `Papers.arxiv_2405_06359.lcuWalkMatrix`: block-encoding operator
  $\mathcal{W} = (\mathcal{V}^\dagger \otimes I)\mathcal{U}(\mathcal{V} \otimes I)$
  (`main.tex:187-189`).
* `Papers.arxiv_2405_06359.binaryNat` and `Papers.arxiv_2405_06359.ctrlBitMatrix`: binary
  register encoding and single-bit controlled evolutions for Figure 3 (`main.tex:196,226`).

## Main results

* `Papers.arxiv_2405_06359.exists_lcuStatePrep_unitary`: constructive Householder existence of
  a unitary $\mathcal{V}$ preparing `lcuPrepState`.
* `Papers.arxiv_2405_06359.lcu_block_encoding_identity`,
  `Papers.arxiv_2405_06359.lcu_measureProb_base`, and
  `Papers.arxiv_2405_06359.lcu_postMeasure_base`: block-encoding identity, success probability
  $(\|\mathcal{M}\ket{\bm{b}}\|/c)^2$, and post-measurement target state (`main.tex:189-199`).
* `Papers.arxiv_2405_06359.lcuSelectMatrix_timeEvol_eq_prod_ctrlBit`: exact decomposition of
  $\mathcal{U}$ on $m$ ancilla qubits into $\{c\text{-}e^{-i\mathcal{H} 2^r \tau}\}_{r=0}^{m-1}$
  (Figure 3, `main.tex:196,226`).
* `Papers.arxiv_2405_06359.ancilla_dim_off_by_one`: an $m$-qubit ancilla register cannot
  support $2^m + 1$ orthonormal states (Formalization Note 2, `main.tex:186`).
* `Papers.arxiv_2405_06359.lcuOperator_approx_error_le` and
  `Papers.arxiv_2405_06359.unitary_list_prod_approx_error_le`: error budgets
  $\epsilon' = \epsilon/c$ (`main.tex:209`) and $\bar{\epsilon} = \epsilon'/m$ (`main.tex:233`).
* `Papers.arxiv_2405_06359.lcu_ratio_scale_invariant` and
  `Papers.arxiv_2405_06359.lcu_coeff_sum_lower_bound_counterexample`: scale invariance of
  $c / \|\mathcal{M}\ket{\bm{b}}\|$ and lower bound $\ge (1/\sqrt{2} - \epsilon)\kappa$ on a
  concrete $2 \times 2$ QLSP instance (Formalization Note 3, `main.tex:209`).
-/

public section

namespace Papers.arxiv_2405_06359

open scoped Matrix Kronecker
open Cslib.Quantum

section LCUDefinitions

variable {α ι : Type*}

/-- Linear combination of operators `M = ∑ n, c n • U n` (`main.tex:186`). -/
noncomputable def lcuOperator [Fintype α] (U : α → Matrix ι ι ℂ) (c : α → ℝ) : Matrix ι ι ℂ :=
  ∑ n : α, (c n : ℂ) • U n

/-- Normalized LCU ancilla preparation state `(1 / √c) ∑_n √(c_n) |n⟩` (`main.tex:187`). -/
noncomputable def lcuPrepState [Fintype α] (c : α → ℝ) : EuclideanSpace ℂ α :=
  WithLp.toLp 2 (fun n : α ↦ ((Real.sqrt (c n) / Real.sqrt (∑ k : α, c k) : ℝ) : ℂ))

/-- Controlled-select block diagonal matrix `U = ∑_n |n⟩⟨n| ⊗ U_n` (`main.tex:187`). -/
def lcuSelectMatrix [DecidableEq α] (U : α → Matrix ι ι ℂ) : Matrix (α × ι) (α × ι) ℂ :=
  Matrix.of fun p q ↦ if p.1 = q.1 then U p.1 p.2 q.2 else 0

/-- LCU block-encoding matrix `W = (V† ⊗ I) U (V ⊗ I)` (`main.tex:187-189`). -/
noncomputable def lcuWalkMatrix [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]
    (V : Matrix α α ℂ) (U : α → Matrix ι ι ℂ) : Matrix (α × ι) (α × ι) ℂ :=
  (Vᴴ ⊗ₖ (1 : Matrix ι ι ℂ)) * lcuSelectMatrix U * (V ⊗ₖ (1 : Matrix ι ι ℂ))

/-- Binary integer value `∑_{r=0}^{m-1} x_r 2^r` of an `m`-bit string (`main.tex:196,226`). -/
def binaryNat {m : ℕ} (x : Fin m → Bool) : ℕ :=
  ∑ r : Fin m, if x r then 2 ^ r.1 else 0

/-- Single-bit controlled operator `c_r-U` on `(Fin m → Bool) × ι` applying `U` iff ancilla
qubit `r` is `true` (`main.tex:196,226`). -/
def ctrlBitMatrix {m : ℕ} [DecidableEq ι] (r : Fin m) (U : Matrix ι ι ℂ) :
    Matrix ((Fin m → Bool) × ι) ((Fin m → Bool) × ι) ℂ :=
  lcuSelectMatrix fun x : Fin m → Bool ↦ if x r then U else 1

end LCUDefinitions

section LCUBlockEncoding

variable {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι] [DecidableEq ι]

omit [DecidableEq α] in
/-- Entrywise formula for `lcuPrepState`. -/
theorem lcuPrepState_apply (c : α → ℝ) (n : α) :
    (lcuPrepState c).ofLp n = ((Real.sqrt (c n) / Real.sqrt (∑ k : α, c k) : ℝ) : ℂ) := by rfl

omit [DecidableEq α] in
/-- `lcuPrepState c` is a unit vector whenever `c n ≥ 0` for all `n` and `∑ n, c n > 0`. -/
theorem norm_lcuPrepState {c : α → ℝ} (hc_nonneg : ∀ n, 0 ≤ c n) (hc_pos : 0 < ∑ n : α, c n) :
    ‖lcuPrepState c‖ = 1 := by
  have hsq : ‖lcuPrepState c‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    have hterm : ∀ n : α, ‖(lcuPrepState c).ofLp n‖ ^ 2 = c n / ∑ k : α, c k := by
      intro n
      rw [lcuPrepState_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
        Real.sq_sqrt (hc_nonneg n), Real.sq_sqrt hc_pos.le]
    simp_rw [hterm, ← Finset.sum_div, div_self hc_pos.ne']
  nlinarith [norm_nonneg (lcuPrepState c)]

omit [DecidableEq ι] in
/-- `lcuSelectMatrix` multiplies pointwise in the ancilla index. -/
theorem lcuSelectMatrix_mul (U V : α → Matrix ι ι ℂ) :
    lcuSelectMatrix U * lcuSelectMatrix V = lcuSelectMatrix (fun n ↦ U n * V n) := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, lcuSelectMatrix, Matrix.of_apply]
  by_cases hab : a = b
  · subst hab
    simp
  · simp [hab]

/-- `lcuSelectMatrix` is unitary whenever every component operator `U n` is unitary. -/
theorem lcuSelectMatrix_mem_unitaryGroup {U : α → Matrix ι ι ℂ}
    (hU : ∀ n, U n ∈ Matrix.unitaryGroup ι ℂ) :
    lcuSelectMatrix U ∈ Matrix.unitaryGroup (α × ι) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hstar : (lcuSelectMatrix U)ᴴ = lcuSelectMatrix (fun n ↦ (U n)ᴴ) := by
    ext ⟨a, i⟩ ⟨b, j⟩
    by_cases hab : a = b
    · subst hab; simp [lcuSelectMatrix]
    · have hba : b ≠ a := Ne.symm hab
      simp [lcuSelectMatrix, hab, hba]
  change (lcuSelectMatrix U)ᴴ * lcuSelectMatrix U = 1
  rw [hstar, lcuSelectMatrix_mul]
  ext ⟨a, i⟩ ⟨b, j⟩
  have hUa : (U a)ᴴ * U a = 1 := (Matrix.mem_unitaryGroup_iff'.mp (hU a))
  by_cases hab : a = b
  · subst hab
    simp [lcuSelectMatrix, hUa, Matrix.one_apply]
  · simp [lcuSelectMatrix, hab]

omit [Fintype ι] [DecidableEq ι] in
/-- `lcuSelectMatrix U` coincides with `∑ n, |n⟩⟨n| ⊗ U n` (`main.tex:187`). -/
theorem lcuSelectMatrix_eq_sum_single_kronecker (U : α → Matrix ι ι ℂ) :
    lcuSelectMatrix U = ∑ n : α, (Matrix.single n n (1 : ℂ)) ⊗ₖ U n := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [lcuSelectMatrix, Matrix.of_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
    Matrix.single]
  by_cases hab : a = b
  · subst hab
    simp [Finset.sum_ite_eq']
  · simp only [hab, ↓reduceIte, ite_mul, one_mul, zero_mul]
    symm
    refine Finset.sum_eq_zero fun x _ ↦ ?_
    by_cases hxa : x = a
    · subst hxa; simp [hab]
    · simp [hxa]

/-- Constructive Householder existence of a state-preparation unitary `V ∈ U(α)` mapping `|a₀⟩`
to `lcuPrepState c` (`main.tex:187`). -/
theorem exists_lcuStatePrep_unitary (a₀ : α) {c : α → ℝ}
    (hc_nonneg : ∀ n, 0 ≤ c n) (hc_pos : 0 < ∑ n : α, c n) :
    ∃ V : Matrix α α ℂ,
      V ∈ Matrix.unitaryGroup α ℂ ∧
      Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) V (ket a₀) = lcuPrepState c := by
  set v : EuclideanSpace ℂ α := lcuPrepState c
  have hv_norm : ‖v‖ = 1 := norm_lcuPrepState hc_nonneg hc_pos
  have he_norm : ‖ket a₀‖ = 1 := norm_ket a₀
  by_cases hve : v = ket a₀
  · refine ⟨1, one_mem _, ?_⟩
    simp [hve]
  · set w : EuclideanSpace ℂ α := ket a₀ - v
    have hw_ne : w ≠ 0 := sub_ne_zero.mpr (Ne.symm hve)
    have hw_norm_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    let V : Matrix α α ℂ :=
      1 - ((2 / ‖w‖ ^ 2 : ℝ) : ℂ) • Matrix.of (fun i j ↦ w.ofLp i * star (w.ofLp j))
    have hV_herm : V.IsHermitian := by
      ext i j
      simp [V, Matrix.conjTranspose_apply, Matrix.one_apply, Complex.conj_ofReal, mul_comm, eq_comm]
    have hw_inner_self : ∑ k : α, star (w.ofLp k) * w.ofLp k = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : inner ℂ w w = ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        simp [Complex.ofReal_pow]
      rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
      simpa [dotProduct, mul_comm] using h1
    have hV_sq : V * V = 1 := by
      set β : ℂ := ((2 / ‖w‖ ^ 2 : ℝ) : ℂ)
      let P : Matrix α α ℂ := Matrix.of (fun a b ↦ w.ofLp a * star (w.ofLp b))
      have hPP : P * P = ((‖w‖ ^ 2 : ℝ) : ℂ) • P := by
        ext a b
        simp only [Matrix.mul_apply, P, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
        calc
          ∑ k : α, (w.ofLp a * star (w.ofLp k)) * (w.ofLp k * star (w.ofLp b))
            = w.ofLp a * (∑ k : α, star (w.ofLp k) * w.ofLp k) * star (w.ofLp b) := by
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ ↦ by ring
          _ = ((‖w‖ ^ 2 : ℝ) : ℂ) * (w.ofLp a * star (w.ofLp b)) := by
              rw [hw_inner_self]; ring
      have hβ2 : β * β * ((‖w‖ ^ 2 : ℝ) : ℂ) = 2 * β := by
        have hne : ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_norm_pos.ne'
        simp only [β, Complex.ofReal_div, Complex.ofReal_ofNat]
        field_simp [hne]
      change (1 - β • P) * (1 - β • P) = 1
      rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.mul_smul, Matrix.one_mul, hPP, smul_smul, smul_smul, hβ2]
      have h2β : (2 * β) • P = β • P + β • P := by
        rw [two_mul, add_smul]
      rw [h2β]
      abel
    have hV_unit : V ∈ Matrix.unitaryGroup α ℂ :=
      hV_herm.mem_unitaryGroup_of_mul_self hV_sq
    have hw_dot_e : ∑ k : α, star (w.ofLp k) * (ket a₀).ofLp k = (((‖w‖ ^ 2 / 2 : ℝ)) : ℂ) := by
      have h1 : ∑ k : α, star (w.ofLp k) * (ket a₀).ofLp k = star (w.ofLp a₀) := by
        simp [ket_apply]
      rw [h1]
      have hreal_v : star (v.ofLp a₀) = v.ofLp a₀ := by
        simp [v, lcuPrepState_apply, Complex.conj_ofReal]
      have hwa0 : star (w.ofLp a₀) = 1 - v.ofLp a₀ := by
        simp [w, ket_apply, hreal_v]
      rw [hwa0]
      have hinner_ev : inner ℂ (ket a₀) v = v.ofLp a₀ := by
        simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, ket_apply]
      have hre_ev : (inner ℂ (ket a₀) v).re = Real.sqrt (c a₀) / Real.sqrt (∑ k : α, c k) := by
        rw [hinner_ev, lcuPrepState_apply, Complex.ofReal_re]
      have hwsq : ‖w‖ ^ 2 = 2 - 2 * (Real.sqrt (c a₀) / Real.sqrt (∑ k : α, c k)) := by
        have hsub := norm_sub_sq (𝕜 := ℂ) (ket a₀) v
        have hre : RCLike.re (inner ℂ (ket a₀) v) =
            Real.sqrt (c a₀) / Real.sqrt (∑ k : α, c k) := hre_ev
        rw [he_norm, hv_norm, hre] at hsub
        change ‖ket a₀ - v‖ ^ 2 = _
        linarith
      rw [hwsq, lcuPrepState_apply]
      push_cast
      ring
    have hVe : Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) V (ket a₀) = v := by
      ext i
      simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, V, Matrix.sub_apply,
        Matrix.one_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
      have hsum :
          ∑ k : α, ((if i = k then (1 : ℂ) else 0) -
              ((2 / ‖w‖ ^ 2 : ℝ) : ℂ) * (w.ofLp i * star (w.ofLp k))) * (ket a₀).ofLp k =
            (ket a₀).ofLp i -
              ((2 / ‖w‖ ^ 2 : ℝ) : ℂ) * w.ofLp i *
                (∑ k : α, star (w.ofLp k) * (ket a₀).ofLp k) := by
        simp_rw [sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ite_true]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ ↦ by ring
      rw [hsum, hw_dot_e]
      have hne : ((‖w‖ ^ 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hw_norm_pos.ne'
      have hcancel :
          ((2 / ‖w‖ ^ 2 : ℝ) : ℂ) * w.ofLp i * (((‖w‖ ^ 2 / 2 : ℝ)) : ℂ) = w.ofLp i := by
        simp only [Complex.ofReal_div, Complex.ofReal_ofNat]
        field_simp [hne]
      rw [hcancel]
      simp [w]
    exact ⟨V, hV_unit, hVe⟩

/-- Conditional second-register state of `W (|a₀⟩ ⊗ |b⟩)` on ancilla outcome `a₀`:
`condState a₀ (W (|a₀⟩ ⊗ |b⟩)) = (1 / c) • M |b⟩` (`main.tex:189`). -/
theorem condState_lcuWalk_base (a₀ : α) {c : α → ℝ}
    (hc_nonneg : ∀ n, 0 ≤ c n) (hc_pos : 0 < ∑ n : α, c n)
    {V : Matrix α α ℂ}
    (hV : Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) V (ket a₀) = lcuPrepState c)
    (U : α → Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) :
    condState a₀
        (Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) (lcuWalkMatrix V U)
          (prodState (ket a₀) b)) =
      (((∑ k : α, c k : ℝ) : ℂ)⁻¹) •
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (lcuOperator U c) b := by
  have hVcol : ∀ n : α, V n a₀ = (lcuPrepState c).ofLp n := by
    intro n
    have hn := congr_arg (fun x : EuclideanSpace ℂ α ↦ x.ofLp n) hV
    simpa [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, ket_apply] using hn
  ext i
  rw [condState_apply, Matrix.ofLp_toEuclideanCLM]
  unfold lcuWalkMatrix
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, kronecker_mulVec_prodState]
  have hstep1 :
      (fun p : α × ι ↦ (V *ᵥ (ket a₀).ofLp) p.1 * ((1 : Matrix ι ι ℂ) *ᵥ b.ofLp) p.2) =
        fun p : α × ι ↦ (lcuPrepState c).ofLp p.1 * b.ofLp p.2 := by
    ext ⟨n, j⟩
    have hVn : (V *ᵥ (ket a₀).ofLp) n = (lcuPrepState c).ofLp n := by
      simpa [Matrix.mulVec, dotProduct, ket_apply] using hVcol n
    rw [hVn, Matrix.one_mulVec]
  rw [hstep1]
  have hstep2 :
      (lcuSelectMatrix U *ᵥ fun p : α × ι ↦ (lcuPrepState c).ofLp p.1 * b.ofLp p.2) =
        fun p : α × ι ↦ (lcuPrepState c).ofLp p.1 * (U p.1 *ᵥ b.ofLp) p.2 := by
    ext ⟨n, j⟩
    simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, lcuSelectMatrix, Matrix.of_apply,
      ite_mul, zero_mul]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hstep2]
  simp only [Matrix.mulVec, dotProduct, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Matrix.conjTranspose_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  simp only [PiLp.smul_apply, Matrix.ofLp_toEuclideanCLM, lcuOperator, Matrix.sum_mulVec,
    Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [hVcol n, lcuPrepState_apply, Complex.star_def, Complex.conj_ofReal]
  have hsq :
      ((Real.sqrt (c n) / Real.sqrt (∑ k : α, c k) : ℝ) : ℂ) *
        ((Real.sqrt (c n) / Real.sqrt (∑ k : α, c k) : ℝ) : ℂ) =
      ((∑ k : α, c k : ℝ) : ℂ)⁻¹ * (c n : ℂ) := by
    rw [← Complex.ofReal_mul, div_mul_div_comm, Real.mul_self_sqrt (hc_nonneg n),
      Real.mul_self_sqrt hc_pos.le, div_eq_inv_mul]
    push_cast
    rfl
  rw [← Finset.mul_sum, ← Finset.mul_sum]
  change ((Real.sqrt (c n) / Real.sqrt (∑ k : α, c k) : ℝ) : ℂ) *
      (((Real.sqrt (c n) / Real.sqrt (∑ k : α, c k) : ℝ) : ℂ) * (U n *ᵥ b.ofLp) i) = _
  calc
    ((Real.sqrt (c n) / Real.sqrt (∑ k : α, c k) : ℝ) : ℂ) *
        (((Real.sqrt (c n) / Real.sqrt (∑ k : α, c k) : ℝ) : ℂ) * (U n *ᵥ b.ofLp) i)
      = (((Real.sqrt (c n) / Real.sqrt (∑ k : α, c k) : ℝ) : ℂ) *
          ((Real.sqrt (c n) / Real.sqrt (∑ k : α, c k) : ℝ) : ℂ)) * (U n *ᵥ b.ofLp) i := by
        ring
    _ = ((∑ k : α, c k : ℝ) : ℂ)⁻¹ * ((c n : ℂ) * (U n *ᵥ b.ofLp) i) := by
        rw [hsq]; ring

/-- LCU block-encoding identity (`main.tex:189-199`):
`W (|a₀⟩ ⊗ |b⟩) = (1/c) |a₀⟩ ⊗ (M |b⟩) + |Ψ⊥⟩` with `(|a₀⟩⟨a₀| ⊗ I) |Ψ⊥⟩ = 0`. -/
theorem lcu_block_encoding_identity (a₀ : α) {c : α → ℝ}
    (hc_nonneg : ∀ n, 0 ≤ c n) (hc_pos : 0 < ∑ n : α, c n)
    {V : Matrix α α ℂ}
    (hV : Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) V (ket a₀) = lcuPrepState c)
    (U : α → Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) :
    ∃ Ψ_perp : EuclideanSpace ℂ (α × ι),
      Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) (lcuWalkMatrix V U) (prodState (ket a₀) b) =
        (((∑ k : α, c k : ℝ) : ℂ)⁻¹) •
          prodState (ket a₀) (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (lcuOperator U c) b) +
          Ψ_perp ∧
      Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ)
        ((Matrix.single a₀ a₀ (1 : ℂ)) ⊗ₖ (1 : Matrix ι ι ℂ)) Ψ_perp = 0 := by
  let Ψ :=
    Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) (lcuWalkMatrix V U) (prodState (ket a₀) b)
  let mainTerm :=
    (((∑ k : α, c k : ℝ) : ℂ)⁻¹) •
      prodState (ket a₀) (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (lcuOperator U c) b)
  refine ⟨Ψ - mainTerm, by abel, ?_⟩
  have hcond := condState_lcuWalk_base a₀ hc_nonneg hc_pos hV U b
  ext ⟨a, i⟩
  simp only [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply, PiLp.zero_apply]
  by_cases ha : a = a₀
  · rw [ha]
    have hi := congr_arg (fun x : EuclideanSpace ℂ ι ↦ x.ofLp i) hcond
    simp only [condState_apply, PiLp.smul_apply, smul_eq_mul] at hi
    rw [Finset.sum_eq_single a₀]
    · rw [Finset.sum_eq_single i]
      · simp only [true_and, ↓reduceIte, mul_one, one_mul, PiLp.sub_apply, mainTerm,
          PiLp.smul_apply, prodState_apply, ket_apply, smul_eq_mul]
        rw [← hi, sub_self]
      · intro j _ hji
        simp [Ne.symm hji]
      · intro hi_abs; exact (hi_abs (Finset.mem_univ i)).elim
    · intro x _ hxa
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      simp [Ne.symm hxa]
    · intro ha_abs; exact (ha_abs (Finset.mem_univ a₀)).elim
  · have ha' : a₀ ≠ a := Ne.symm ha
    simp [ha']

/-- Exact LCU ancilla-zero measurement probability (`main.tex:199`):
`Prob(ancilla = a₀) = (‖M |b⟩‖ / c)^2`. -/
theorem lcu_measureProb_base (a₀ : α) {c : α → ℝ}
    (hc_nonneg : ∀ n, 0 ≤ c n) (hc_pos : 0 < ∑ n : α, c n)
    {V : Matrix α α ℂ}
    (hV : Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) V (ket a₀) = lcuPrepState c)
    (U : α → Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι) :
    measureProb
        (Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) (lcuWalkMatrix V U) (prodState (ket a₀) b))
        (Finset.univ.filter fun p ↦ p.1 = a₀) =
      (‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (lcuOperator U c) b‖ / (∑ k : α, c k)) ^ 2 := by
  rw [← norm_condState_sq a₀, condState_lcuWalk_base a₀ hc_nonneg hc_pos hV U b,
    norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos,
    inv_mul_eq_div]

/-- Post-measurement state conditioned on ancilla outcome `a₀` (`main.tex:199`):
when `M |b⟩ ≠ 0`, the second register collapses to `M |b⟩ / ‖M |b⟩‖`. -/
theorem lcu_postMeasure_base (a₀ : α) {c : α → ℝ}
    (hc_nonneg : ∀ n, 0 ≤ c n) (hc_pos : 0 < ∑ n : α, c n)
    {V : Matrix α α ℂ}
    (hV : Matrix.toEuclideanCLM (n := α) (𝕜 := ℂ) V (ket a₀) = lcuPrepState c)
    (U : α → Matrix ι ι ℂ) (b : EuclideanSpace ℂ ι)
    (hMb : Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (lcuOperator U c) b ≠ 0) :
    postMeasure a₀
        (Matrix.toEuclideanCLM (n := α × ι) (𝕜 := ℂ) (lcuWalkMatrix V U)
          (prodState (ket a₀) b)) =
      ((‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (lcuOperator U c) b‖⁻¹ : ℝ) : ℂ) •
        Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (lcuOperator U c) b := by
  rw [postMeasure_def, condState_lcuWalk_base a₀ hc_nonneg hc_pos hV U b,
    norm_smul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hc_pos, smul_smul]
  congr 1
  have hnorm_ne : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (lcuOperator U c) b‖ ≠ 0 :=
    norm_ne_zero_iff.mpr hMb
  have hc_ne : ((∑ k : α, c k : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  rw [mul_inv, inv_inv, Complex.ofReal_mul]
  field_simp [hc_ne, Complex.ofReal_ne_zero.mpr hnorm_ne]

end LCUBlockEncoding

section BinaryControlledDecomposition

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma list_prod_ctrlBitMatrix (H : Matrix ι ι ℂ) (τ : ℝ) {m : ℕ}
    (L : List (Fin m)) (hL : L.Nodup) :
    (L.map fun r ↦ ctrlBitMatrix r (timeEvol H ((2 : ℝ) ^ r.1 * τ))).prod =
      lcuSelectMatrix (fun x : Fin m → Bool ↦
        timeEvol H ((∑ r ∈ L.toFinset, if x r then (2 : ℝ) ^ r.1 else 0) * τ)) := by
  induction L with
  | nil =>
    ext ⟨x, i⟩ ⟨y, j⟩
    by_cases hxy : x = y
    · subst hxy
      simp [lcuSelectMatrix, Matrix.one_apply]
    · simp [lcuSelectMatrix, hxy, Matrix.one_apply]
  | cons r rest ih =>
    rw [List.nodup_cons] at hL
    rcases hL with ⟨hr_not_mem, hrest_nodup⟩
    rw [List.map_cons, List.prod_cons, ih hrest_nodup]
    unfold ctrlBitMatrix
    rw [lcuSelectMatrix_mul]
    congr 1
    funext x
    have hr_not_finset : r ∉ rest.toFinset := by
      simpa [List.mem_toFinset] using hr_not_mem
    rw [List.toFinset_cons, Finset.sum_insert hr_not_finset, add_mul, timeEvol_add]
    by_cases hxr : x r
    · simp [hxr]
    · simp [hxr]

/-- Exact binary-controlled factorization of the LCU select unitary on `m` ancilla qubits
(Figure 3, `main.tex:196,226`):
`∑_{x : Fin m → Bool} |x⟩⟨x| ⊗ e^{-i H binaryNat(x) τ} = ∏_{r=0}^{m-1} c_r-e^{-i H 2^r τ}`. -/
theorem lcuSelectMatrix_timeEvol_eq_prod_ctrlBit (H : Matrix ι ι ℂ) (τ : ℝ) (m : ℕ) :
    lcuSelectMatrix (fun x : Fin m → Bool ↦ timeEvol H ((binaryNat x : ℝ) * τ)) =
      ((List.finRange m).map fun r ↦ ctrlBitMatrix r (timeEvol H ((2 : ℝ) ^ r.1 * τ))).prod := by
  rw [list_prod_ctrlBitMatrix H τ (List.finRange m) (List.nodup_finRange m)]
  congr 1
  funext x
  congr 1
  congr 1
  have hfin : (List.finRange m).toFinset = Finset.univ := by
    ext r
    simp
  rw [hfin]
  unfold binaryNat
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  by_cases hxr : x r <;> simp [hxr]

/-- Ancilla qubit-count off-by-one witness (Formalization Note 2, `main.tex:186,196`):
an `m`-qubit ancilla space `EuclideanSpace ℂ (Fin m → Bool)` has dimension `2^m < 2^m + 1`, so
it cannot accommodate `M = 2^m + 1` (i.e. `log_2(M - 1) = m`) orthonormal basis states. -/
theorem ancilla_dim_off_by_one (m : ℕ) :
    Fintype.card (Fin m → Bool) = 2 ^ m ∧
    ¬ ∃ f : Fin (2 ^ m + 1) → EuclideanSpace ℂ (Fin m → Bool), Orthonormal ℂ f := by
  have hcard : Fintype.card (Fin m → Bool) = 2 ^ m := by
    simp [Fintype.card_pi]
  refine ⟨hcard, ?_⟩
  rintro ⟨f, hf⟩
  have hli := hf.linearIndependent
  have hle := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace, hcard] at hle
  omega

end BinaryControlledDecomposition

section ErrorBudgetsAndScaling

variable {α ι : Type*} [Fintype α] [Fintype ι] [DecidableEq ι]

/-- LCU approximation error propagation (`main.tex:209`): if `c n ≥ 0` and each `U' n`
approximates `U n` within operator-norm error `ε'`, then `‖M' - M‖ ≤ (∑ n, c n) * ε'`. -/
theorem lcuOperator_approx_error_le (U U' : α → Matrix ι ι ℂ) {c : α → ℝ}
    (hc : ∀ n, 0 ≤ c n) {ε' : ℝ}
    (happrox : ∀ n, ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (U' n - U n)‖ ≤ ε') :
    ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (lcuOperator U' c - lcuOperator U c)‖ ≤
      (∑ n : α, c n) * ε' := by
  have hdiff : lcuOperator U' c - lcuOperator U c = ∑ n : α, (c n : ℂ) • (U' n - U n) := by
    unfold lcuOperator
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_sub]
  rw [hdiff, map_sum, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [map_smul, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc n)]
  exact mul_le_mul_of_nonneg_left (happrox n) (hc n)

private lemma norm_toEuclideanCLM_list_prod_le_one {κ : Type*} [Fintype κ] [DecidableEq κ]
    (L : List (Matrix κ κ ℂ))
    (hL : ∀ A ∈ L, ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) A‖ ≤ 1) :
    ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) L.prod‖ ≤ 1 := by
  induction L with
  | nil =>
    simp only [List.prod_nil, map_one]
    exact ContinuousLinearMap.norm_id_le
  | cons x xs ih =>
    rw [List.prod_cons, map_mul]
    have hx : ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) x‖ ≤ 1 :=
      hL x List.mem_cons_self
    have hxs : ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) xs.prod‖ ≤ 1 :=
      ih fun y hy ↦ hL y (List.mem_cons_of_mem _ hy)
    refine (norm_mul_le _ _).trans ?_
    nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) x),
      norm_nonneg (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) xs.prod)]

/-- Telescoping error bound for sequential products of contractive/unitary operators
(`main.tex:233`): approximating each factor in a length-`m` product within `εBar` yields total
operator-norm error at most `m * εBar`. -/
theorem unitary_list_prod_approx_error_le {κ : Type*} [Fintype κ] [DecidableEq κ]
    (L L' : List (Matrix κ κ ℂ)) (hlen : L.length = L'.length)
    (hL : ∀ A ∈ L, ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) A‖ ≤ 1)
    (hL' : ∀ B ∈ L', ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) B‖ ≤ 1)
    {εBar : ℝ} (hε : 0 ≤ εBar)
    (happrox : ∀ i (hi : i < L.length),
      ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (L'[i]'(hlen ▸ hi) - L[i])‖ ≤ εBar) :
    ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (L'.prod - L.prod)‖ ≤ (L.length : ℝ) * εBar := by
  induction L generalizing L' with
  | nil =>
    cases L' with
    | nil => simp
    | cons _ _ => simp at hlen
  | cons a as ih =>
    cases L' with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hb : ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) b‖ ≤ 1 := hL' b List.mem_cons_self
      have hhead : ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (b - a)‖ ≤ εBar :=
        happrox 0 (Nat.succ_pos _)
      have htail :
          ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (bs.prod - as.prod)‖ ≤
            (as.length : ℝ) * εBar := by
        refine ih bs hlen (fun x hx ↦ hL x (List.mem_cons_of_mem _ hx))
          (fun y hy ↦ hL' y (List.mem_cons_of_mem _ hy)) fun i hi ↦ ?_
        simpa using happrox (i + 1) (Nat.succ_lt_succ hi)
      have hprod_le : ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) as.prod‖ ≤ 1 :=
        norm_toEuclideanCLM_list_prod_le_one as fun x hx ↦ hL x (List.mem_cons_of_mem _ hx)
      have hsplit : (b :: bs).prod - (a :: as).prod =
          (b - a) * as.prod + b * (bs.prod - as.prod) := by
        simp only [List.prod_cons]
        rw [sub_mul, mul_sub]
        abel
      rw [hsplit, map_add, map_mul, map_mul]
      have h1 :
          ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (b - a) *
              Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) as.prod‖ ≤ εBar := by
        refine (norm_mul_le _ _).trans ?_
        nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (b - a)),
          norm_nonneg (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) as.prod)]
      have h2 :
          ‖Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) b *
              Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (bs.prod - as.prod)‖ ≤
            (as.length : ℝ) * εBar := by
        refine (norm_mul_le _ _).trans ?_
        have hlen_nonneg : 0 ≤ (as.length : ℝ) * εBar := by positivity
        nlinarith [norm_nonneg (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) b),
          norm_nonneg (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (bs.prod - as.prod))]
      have htri := norm_add_le
        (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (b - a) *
          Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) as.prod)
        (Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) b *
          Matrix.toEuclideanCLM (n := κ) (𝕜 := ℂ) (bs.prod - as.prod))
      simp only [List.length_cons, Nat.cast_add, Nat.cast_one]
      linarith

/-- Scale invariance of the LCU success probability and amplitude-amplification repetition ratio
under positive rescaling `c ↦ (fun n ↦ s * c n)` (Formalization Note 3, `main.tex:209`). -/
theorem lcu_ratio_scale_invariant (U : α → Matrix ι ι ℂ) (c : α → ℝ)
    (b : EuclideanSpace ℂ ι) {s : ℝ} (hs : 0 < s) :
    (∑ n : α, s * c n) /
        ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (lcuOperator U (fun n ↦ s * c n)) b‖ =
      (∑ n : α, c n) / ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (lcuOperator U c) b‖ ∧
    (‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (lcuOperator U (fun n ↦ s * c n)) b‖ /
        (∑ n : α, s * c n)) ^ 2 =
      (‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (lcuOperator U c) b‖ / (∑ n : α, c n)) ^ 2 := by
  have hop : lcuOperator U (fun n ↦ s * c n) = (s : ℂ) • lcuOperator U c := by
    unfold lcuOperator
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [smul_smul, Complex.ofReal_mul]
  have hnorm :
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (lcuOperator U (fun n ↦ s * c n)) b‖ =
        s * ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℂ) (lcuOperator U c) b‖ := by
    rw [hop, map_smul, smul_apply, norm_smul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos hs]
  have hsum : ∑ n : α, s * c n = s * ∑ n : α, c n := (Finset.mul_sum _ _ _).symm
  rw [hnorm, hsum, mul_div_mul_left _ _ hs.ne', mul_div_mul_left _ _ hs.ne']
  exact ⟨rfl, rfl⟩

/-- Counterexample refuting the universal rescaling claim `c = O(1)` alongside `‖M |b⟩‖ ≥ 1`
(`main.tex:202,209`, Formalization Note 3): for every `κ > 1` and `ε : ℝ`, on the
QLSP-admissible $2 \times 2$ Hermitian matrix `H = diag(1, 1/κ)` and unit vector
`b = (√(1 - κ⁻²), κ⁻¹)`, EVERY nonnegative-coefficient LCU
`M = ∑_{n=0}^{M-1} c_n e^{-i H n τ}` approximating the normalized solution `H⁻¹ |b⟩ / ‖H⁻¹ |b⟩‖`
within error `ε` satisfies `c / ‖M |b⟩‖ ≥ (1/√2 - ε) * κ`. -/
theorem lcu_coeff_sum_lower_bound_counterexample {κ ε : ℝ} (hκ : 1 < κ) :
    ∃ (H : Matrix (Fin 2) (Fin 2) ℂ) (hH : H.IsHermitian) (b : EuclideanSpace ℂ (Fin 2)),
      HasQLSPEigenvalues hH κ ∧ ‖b‖ = 1 ∧
      ∀ (M : ℕ) (τ : ℝ) (c : Fin M → ℝ),
        (∀ n, 0 ≤ c n) →
        let v :=
          Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
            (lcuOperator (fun n : Fin M ↦ timeEvol H ((n.1 : ℝ) * τ)) c) b
        let x := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) H⁻¹ b
        v ≠ 0 →
        ‖((‖v‖⁻¹ : ℝ) : ℂ) • v - ((‖x‖⁻¹ : ℝ) : ℂ) • x‖ ≤ ε →
        (1 / Real.sqrt 2 - ε) * κ ≤ (∑ n : Fin M, c n) / ‖v‖ := by
  have hκpos : 0 < κ := lt_trans zero_lt_one hκ
  have hκsq_gt1 : 1 < κ ^ 2 := one_lt_pow₀ hκ (by norm_num)
  have h1sub_pos : 0 < 1 - κ⁻¹ ^ 2 := by
    have hinv_lt1 : κ⁻¹ ^ 2 < 1 := by
      rw [inv_pow]
      exact (inv_lt_one₀ (by positivity)).mpr hκsq_gt1
    linarith
  let d : Fin 2 → ℝ := ![1, κ⁻¹]
  let H : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal fun i ↦ (d i : ℂ)
  let b : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 ![((Real.sqrt (1 - κ⁻¹ ^ 2) : ℝ) : ℂ), (κ⁻¹ : ℂ)]
  have hH : H.IsHermitian := isHermitian_diagonal_ofReal d
  have hspec : HasQLSPEigenvalues hH κ := by
    refine hasQLSPEigenvalues_diagonal_ofReal hκ.le fun i ↦ ?_
    fin_cases i
    · change 1 / κ ≤ |(1 : ℝ)| ∧ |(1 : ℝ)| ≤ 1
      rw [abs_one, one_div]
      exact ⟨(inv_le_one₀ hκpos).mpr hκ.le, le_rfl⟩
    · change 1 / κ ≤ |κ⁻¹| ∧ |κ⁻¹| ≤ 1
      rw [abs_of_pos (inv_pos.mpr hκpos), one_div]
      exact ⟨le_rfl, (inv_le_one₀ hκpos).mpr hκ.le⟩
  have hb : ‖b‖ = 1 := by
    have hsq : ‖b‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [b, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.norm_real,
        Real.norm_eq_abs, sq_abs, Real.sq_sqrt h1sub_pos.le, norm_inv, abs_of_pos hκpos]
      ring
    nlinarith [norm_nonneg b]
  have hHinv : H⁻¹ = Matrix.diagonal ![1, (κ : ℂ)] := by
    refine Matrix.inv_eq_right_inv ?_
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [H, d, Matrix.mul_apply, Fin.sum_univ_two,
        inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr hκpos.ne')]
  refine ⟨H, hH, b, hspec, hb, ?_⟩
  intro M τ c hc_nonneg
  dsimp only
  set v :=
    Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      (lcuOperator (fun n : Fin M ↦ timeEvol H ((n.1 : ℝ) * τ)) c) b
  set x := Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ) H⁻¹ b
  intro hv_ne happrox
  have hx1 : x.ofLp 1 = 1 := by
    simp only [x, Matrix.ofLp_toEuclideanCLM, hHinv, b, Matrix.mulVec_diagonal,
      Matrix.cons_val_one]
    exact mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr hκpos.ne')
  have hx0 : x.ofLp 0 = ((Real.sqrt (1 - κ⁻¹ ^ 2) : ℝ) : ℂ) := by
    simp only [x, Matrix.ofLp_toEuclideanCLM, hHinv, b, Matrix.mulVec_diagonal,
      Matrix.cons_val_zero, one_mul]
  have hx_norm_sq : ‖x‖ ^ 2 = 2 - κ⁻¹ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hx0, hx1]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt h1sub_pos.le,
      norm_one, one_pow]
    ring
  have hx_norm_pos : 0 < ‖x‖ := by
    have hpos : 0 < 2 - κ⁻¹ ^ 2 := by linarith
    nlinarith [norm_nonneg x]
  have hx_norm_le : ‖x‖ ≤ Real.sqrt 2 := by
    have hsq_le : ‖x‖ ^ 2 ≤ (Real.sqrt 2) ^ 2 := by
      rw [hx_norm_sq, Real.sq_sqrt (by norm_num)]
      have : 0 ≤ κ⁻¹ ^ 2 := sq_nonneg _
      linarith
    nlinarith [norm_nonneg x, Real.sqrt_nonneg 2]
  have hcomp_diff :
      ‖(((‖v‖⁻¹ : ℝ) : ℂ) • v - ((‖x‖⁻¹ : ℝ) : ℂ) • x).ofLp 1‖ ≤ ε :=
    (PiLp.norm_apply_le _ (1 : Fin 2)).trans happrox
  have hx_unit_comp1 : 1 / Real.sqrt 2 ≤ ‖(((‖x‖⁻¹ : ℝ) : ℂ) • x).ofLp 1‖ := by
    simp only [PiLp.smul_apply, hx1, smul_eq_mul, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hx_norm_pos)]
    rw [one_div]
    exact inv_anti₀ hx_norm_pos hx_norm_le
  have hv_unit_comp1_ge : 1 / Real.sqrt 2 - ε ≤ ‖(((‖v‖⁻¹ : ℝ) : ℂ) • v).ofLp 1‖ := by
    have htri := norm_sub_norm_le ((((‖x‖⁻¹ : ℝ) : ℂ) • x).ofLp 1)
      ((((‖v‖⁻¹ : ℝ) : ℂ) • v).ofLp 1)
    rw [norm_sub_rev] at htri
    change ‖(((‖v‖⁻¹ : ℝ) : ℂ) • v).ofLp 1 - (((‖x‖⁻¹ : ℝ) : ℂ) • x).ofLp 1‖ ≤ ε at hcomp_diff
    linarith
  have hv1_bound : ‖v.ofLp 1‖ ≤ (∑ n : Fin M, c n) * κ⁻¹ := by
    have htime_diag : ∀ n : Fin M,
        (timeEvol H ((n.1 : ℝ) * τ)) =
          Matrix.diagonal ![Complex.exp (-Complex.I * (((n.1 : ℝ) * τ : ℝ) : ℂ)),
            Complex.exp (-Complex.I * (((n.1 : ℝ) * τ : ℝ) : ℂ) * (κ⁻¹ : ℂ))] := by
      intro n
      rw [timeEvol_eq]
      have hsmul : (-Complex.I * (((n.1 : ℝ) * τ : ℝ) : ℂ)) • H =
          Matrix.diagonal ![(-Complex.I * (((n.1 : ℝ) * τ : ℝ) : ℂ)),
            (-Complex.I * (((n.1 : ℝ) * τ : ℝ) : ℂ)) * (κ⁻¹ : ℂ)] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [H, d]
      rw [hsmul, Matrix.exp_diagonal]
      congr 1
      ext i
      fin_cases i <;> simp [← Complex.exp_eq_exp_ℂ]
    have hv1_eq : v.ofLp 1 =
        (∑ n : Fin M, (c n : ℂ) *
          Complex.exp (-Complex.I * (((n.1 : ℝ) * τ : ℝ) : ℂ) * (κ⁻¹ : ℂ))) * (κ⁻¹ : ℂ) := by
      simp only [v, Matrix.ofLp_toEuclideanCLM, lcuOperator, Matrix.sum_mulVec,
        Matrix.smul_mulVec, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, htime_diag,
        Matrix.mulVec_diagonal, b, Matrix.cons_val_one, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      simp only [Matrix.cons_val_zero]
      ring
    rw [hv1_eq, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hκpos]
    refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr hκpos.le)
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hc_nonneg n)]
    have hexp_norm : ‖Complex.exp (-Complex.I * (((n.1 : ℝ) * τ : ℝ) : ℂ) * (κ⁻¹ : ℂ))‖ = 1 := by
      have hre : (-Complex.I * (((n.1 : ℝ) * τ : ℝ) : ℂ) * (κ⁻¹ : ℂ)).re = 0 := by
        simp [Complex.mul_re]
      rw [Complex.norm_exp, hre, Real.exp_zero]
    rw [hexp_norm, mul_one]
  have hv_norm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  have hv_unit_comp1_le : ‖(((‖v‖⁻¹ : ℝ) : ℂ) • v).ofLp 1‖ ≤ ((∑ n : Fin M, c n) / ‖v‖) * κ⁻¹ := by
    simp only [PiLp.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hv_norm_pos)]
    have hmul := mul_le_mul_of_nonneg_left hv1_bound (inv_nonneg.mpr hv_norm_pos.le)
    linarith [show ‖v‖⁻¹ * ((∑ n : Fin M, c n) * κ⁻¹) = ((∑ n : Fin M, c n) / ‖v‖) * κ⁻¹ by ring]
  have hcomb : 1 / Real.sqrt 2 - ε ≤ ((∑ n : Fin M, c n) / ‖v‖) * κ⁻¹ :=
    le_trans hv_unit_comp1_ge hv_unit_comp1_le
  have hmul := mul_le_mul_of_nonneg_right hcomb hκpos.le
  rwa [mul_assoc, inv_mul_cancel₀ hκpos.ne', mul_one] at hmul

end ErrorBudgetsAndScaling

end Papers.arxiv_2405_06359
