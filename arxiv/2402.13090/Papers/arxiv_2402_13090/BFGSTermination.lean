module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Schmitz, Manuel Schaller, Matthias
   Voigt, Karl Worthmann, "Fast and memory-efficient optimization for large-scale data-driven
   predictive control", arXiv:2402.13090 (v1), https://arxiv.org/abs/2402.13090. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_13090.QuadraticBFGS

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Dimension.Finite

/-!
# Finite-Rank BFGS Termination, Matrix-Free lBFGS Recursion, and Effective Conditioning

This module formalizes exact `≤ A.rank` termination of the inverse-Hessian BFGS method on positive
semidefinite quadratic models, Nocedal's matrix-free limited-memory BFGS (`lBFGS`) two-loop
recursion, and the nonzero singular-value effective condition number from Section 4.2 (`main.tex`,
lines 348–370) and Section 5, Footnote 1 (`main.tex`, line 392) of Philipp Schmitz, Manuel
Schaller, Matthias Voigt, and Karl Worthmann, *"Fast and memory-efficient optimization for
large-scale data-driven predictive control"* (`arXiv:2402.13090v1`):

1. **Hereditary secant conjugacy and exact `≤ A.rank` finite termination**: mutual $A$-conjugacy,
   expanding-subspace gradient orthogonality, and hereditary secant equations along active BFGS
   prefixes, establishing exact finite termination within $\le \mathrm{rank}(A)$ steps for both
   `bfgsQuadSeq` (`exists_le_rank_quadGrad_bfgsQuadSeq_eq_zero`,
   `quadGrad_bfgsQuadSeq_rank_eq_zero`) and stopping-tolerance `bfgsQuadRun`
   (`exists_le_rank_bfgsQuadRun_converged`, `norm_quadGrad_bfgsQuadRun_rank_lt`,
   `exists_le_rank_bfgsQuadRun_init_converged`).
2. **Matrix-free limited-memory BFGS (`lBFGS`) two-loop operator**: `lbfgsApply`, exact equivalence
   with the `foldr` of `Optimization.bfgsInvUpdate` rank-two updates
   (`lbfgsApply_eq_foldr_bfgsInvUpdate_mulVec`), positive definiteness
   (`posDef_foldr_bfgsInvUpdate`), strict descent for every window size
   (`dotProduct_neg_lbfgsApply_take_lt_zero`), and full-window agreement
   (`lbfgsApply_take_of_length_le`).
3. **Effective condition number and rank-deficient witness**: `effectiveCondNumber` (ratio of
   largest to smallest nonzero singular value, Footnote 1), lower bound
   `one_le_effectiveCondNumber`, identity evaluation `effectiveCondNumber_one`, scale invariance
   `effectiveCondNumber_smul`, and a rank-deficient positive semidefinite witness
   (`exists_rankDeficient_quadBFGS_witness`).

## Main declarations

- `Papers.«arxiv-2402.13090».exists_le_rank_quadGrad_bfgsQuadSeq_eq_zero`,
  `Papers.«arxiv-2402.13090».quadGrad_bfgsQuadSeq_rank_eq_zero`,
  `Papers.«arxiv-2402.13090».exists_le_rank_bfgsQuadRun_converged`,
  `Papers.«arxiv-2402.13090».norm_quadGrad_bfgsQuadRun_rank_lt`,
  `Papers.«arxiv-2402.13090».exists_le_rank_bfgsQuadRun_init_converged`.
- `Papers.«arxiv-2402.13090».lbfgsApply`,
  `Papers.«arxiv-2402.13090».lbfgsApply_eq_foldr_bfgsInvUpdate_mulVec`,
  `Papers.«arxiv-2402.13090».posDef_foldr_bfgsInvUpdate`,
  `Papers.«arxiv-2402.13090».dotProduct_neg_lbfgsApply_take_lt_zero`,
  `Papers.«arxiv-2402.13090».lbfgsApply_take_of_length_le`.
- `Papers.«arxiv-2402.13090».effectiveCondNumber`,
  `Papers.«arxiv-2402.13090».one_le_effectiveCondNumber`,
  `Papers.«arxiv-2402.13090».effectiveCondNumber_one`,
  `Papers.«arxiv-2402.13090».effectiveCondNumber_smul`,
  `Papers.«arxiv-2402.13090».exists_rankDeficient_quadBFGS_witness`.

## Source correspondence

In `main.tex` (`arXiv:2402.13090v1`):
- Algorithm 2 (`\label{alg:bfgs}`, `main.tex:348–367`):
  `exists_le_rank_quadGrad_bfgsQuadSeq_eq_zero`, `quadGrad_bfgsQuadSeq_rank_eq_zero`,
  `exists_le_rank_bfgsQuadRun_converged`.
- Limited-memory BFGS fixed-window recursion (`main.tex:369–370`): `lbfgsApply`,
  `lbfgsApply_eq_foldr_bfgsInvUpdate_mulVec`, `dotProduct_neg_lbfgsApply_take_lt_zero`,
  `lbfgsApply_take_of_length_le`.
- Section 5, Footnote 1 (`main.tex:392`): `effectiveCondNumber`, `one_le_effectiveCondNumber`,
  `effectiveCondNumber_one`, `effectiveCondNumber_smul`.
-/

@[expose] public section

namespace Papers.arxiv_2402_13090

open Filter Matrix Optimization Set Topology
open scoped InnerProductSpace

/-! ### 1. Hereditary secant conjugacy and exact `≤ A.rank` finite termination -/

section FiniteTermination

private lemma bfgsInvUpdate_mulVec_of_dotProduct_eq_zero {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) {d w v u : ι → ℝ} (hBv : B *ᵥ v = u)
    (hdv : d ⬝ᵥ v = 0) (hwu : w ⬝ᵥ u = 0) :
    bfgsInvUpdate B d w *ᵥ v = u := by
  rw [bfgsInvUpdate_def]
  set ρ : ℝ := 1 / (w ⬝ᵥ d)
  have h1 : (1 - ρ • Matrix.vecMulVec w d) *ᵥ v = v := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, hdv, zero_smul,
      smul_zero, sub_zero]
  have h2 : (1 - ρ • Matrix.vecMulVec d w) *ᵥ u = u := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, hwu, zero_smul,
      smul_zero, sub_zero]
  have h3 : (ρ • Matrix.vecMulVec d d) *ᵥ v = 0 := by
    rw [smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, hdv, zero_smul, smul_zero]
  rw [add_mulVec, ← mulVec_mulVec, h1, ← mulVec_mulVec, hBv, h2, h3, add_zero]

/-- Along any active prefix `0, ..., k - 1` of `bfgsQuadSeq`, the displacements
`s_i = z_{i+1} - z_i`, gradient differences `y_i = g_{i+1} - g_i`, gradients `g_i`, and inverse
Hessian approximations `H_i` satisfy:
1. Mutual `A`-conjugacy `s_i ⬝ᵥ (A *ᵥ s_m) = 0` for `i < m < k`;
2. Expanding-subspace gradient orthogonality `g_{m+1} ⬝ᵥ s_i = 0` for `i ≤ m < k`;
3. Hereditary secant equations `H_{m+1} *ᵥ y_i = s_i` for `i ≤ m < k`. -/
private lemma bfgsQuadSeq_hereditary_conjugacy {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ}
    {b : Fin q → ℝ} {st₀ : BFGSQuadState q}
    (hA : A.PosSemidef) (hb : b ∈ LinearMap.range A.mulVecLin) (hH₀ : st₀.H.PosDef)
    {k : ℕ} (hact : ∀ i < k, quadGrad A b (bfgsQuadSeq A b st₀ i).z ≠ 0) :
    ∀ m < k,
      (∀ i < m,
        ((bfgsQuadSeq A b st₀ (i + 1)).z - (bfgsQuadSeq A b st₀ i).z) ⬝ᵥ
          (A *ᵥ ((bfgsQuadSeq A b st₀ (m + 1)).z - (bfgsQuadSeq A b st₀ m).z)) = 0) ∧
      (∀ i ≤ m,
        quadGrad A b (bfgsQuadSeq A b st₀ (m + 1)).z ⬝ᵥ
          ((bfgsQuadSeq A b st₀ (i + 1)).z - (bfgsQuadSeq A b st₀ i).z) = 0) ∧
      (∀ i ≤ m,
        (bfgsQuadSeq A b st₀ (m + 1)).H *ᵥ
          (quadGrad A b (bfgsQuadSeq A b st₀ (i + 1)).z -
            quadGrad A b (bfgsQuadSeq A b st₀ i).z) =
          (bfgsQuadSeq A b st₀ (i + 1)).z - (bfgsQuadSeq A b st₀ i).z) := by
  set st := bfgsQuadSeq A b st₀
  set z : ℕ → Fin q → ℝ := fun n ↦ (st n).z
  set H : ℕ → Matrix (Fin q) (Fin q) ℝ := fun n ↦ (st n).H
  set g : ℕ → Fin q → ℝ := fun n ↦ quadGrad A b (z n)
  set s : ℕ → Fin q → ℝ := fun n ↦ z (n + 1) - z n
  set y : ℕ → Fin q → ℝ := fun n ↦ g (n + 1) - g n
  have hsymA : A.IsSymm := hA.isHermitian.isSymm
  have hH_pd : ∀ n, (H n).PosDef := posDef_bfgsQuadSeq_H hA hb hH₀
  have hy_eq : ∀ n, y n = A *ᵥ s n := fun n ↦ quadGrad_sub_quadGrad A b (z (n + 1)) (z n)
  have hstep_orth : ∀ n < k, g (n + 1) ⬝ᵥ s n = 0 := by
    intro n hn
    have hgn := hact n hn
    have hst_succ : st (n + 1) = bfgsQuadStep A b (st n) := bfgsQuadSeq_succ_of_ne_zero hgn
    have hp := bfgsSearchDir_dotProduct_mulVec_pos hA hb (hH_pd n) hgn
    have horth := quadGrad_add_quadExactLineSearch_smul_dotProduct b (z n)
      (bfgsSearchDir A b (st n)) hp
    have hs_eq : s n =
        quadExactLineSearch A b (z n) (bfgsSearchDir A b (st n)) • bfgsSearchDir A b (st n) := by
      dsimp only [s, z]
      rw [hst_succ]
      exact sub_z_bfgsQuadStep A b (st n)
    have hg_eq : g (n + 1) = quadGrad A b ((z n) +
        quadExactLineSearch A b (z n) (bfgsSearchDir A b (st n)) • bfgsSearchDir A b (st n)) := by
      dsimp only [g, z]
      rw [hst_succ, bfgsQuadStep_z]
    rw [hs_eq, hg_eq, dotProduct_smul, horth, smul_zero]
  have hstep_sec : ∀ n < k, H (n + 1) *ᵥ y n = s n := by
    intro n hn
    have hgn := hact n hn
    have hst_succ : st (n + 1) = bfgsQuadStep A b (st n) := bfgsQuadSeq_succ_of_ne_zero hgn
    dsimp only [H, y, g, s, z]
    rw [hst_succ]
    exact bfgsQuadStep_H_mulVec hA hb (hH_pd n) hgn
  intro m
  induction m with
  | zero =>
    intro hm
    refine ⟨fun i hi ↦ (Nat.not_lt_zero i hi).elim, ?_, ?_⟩
    · intro i hi
      rcases Nat.le_zero.mp hi with rfl
      exact hstep_orth 0 hm
    · intro i hi
      rcases Nat.le_zero.mp hi with rfl
      exact hstep_sec 0 hm
  | succ m ih =>
    intro hm1
    obtain ⟨_, ih_orth, ih_sec⟩ := ih (Nat.lt_of_succ_lt hm1)
    have hgm1 := hact (m + 1) hm1
    have hst_m2 : st (m + 2) = bfgsQuadStep A b (st (m + 1)) := bfgsQuadSeq_succ_of_ne_zero hgm1
    have hconj_m1 : ∀ i ≤ m, s i ⬝ᵥ (A *ᵥ s (m + 1)) = 0 := by
      intro i hi
      set α := quadExactLineSearch A b (z (m + 1)) (bfgsSearchDir A b (st (m + 1)))
      have hs_m1 : s (m + 1) = -(α • (H (m + 1) *ᵥ g (m + 1))) := by
        dsimp only [s, z]
        rw [hst_m2, sub_z_bfgsQuadStep]
        change α • bfgsSearchDir A b (st (m + 1)) = _
        rw [bfgsSearchDir_def, smul_neg]
      have hsymH : (H (m + 1)).IsSymm := (hH_pd (m + 1)).isHermitian.isSymm
      rw [hsymA.dotProduct_mulVec_comm, ← hy_eq i, hs_m1, neg_dotProduct, smul_dotProduct,
        smul_eq_mul, dotProduct_comm (H (m + 1) *ᵥ g (m + 1)) (y i),
        ← hsymH.dotProduct_mulVec_comm, ih_sec i hi, ih_orth i hi, mul_zero, neg_zero]
    have horth_m1 : ∀ i ≤ m + 1, g (m + 2) ⬝ᵥ s i = 0 := by
      intro i hi
      rcases Nat.of_le_succ hi with hi_le | rfl
      · have hg_m2 : g (m + 2) = g (m + 1) + A *ᵥ s (m + 1) := by
          rw [← hy_eq (m + 1)]
          dsimp only [y]
          abel
        rw [hg_m2, add_dotProduct, ih_orth i hi_le, zero_add,
          dotProduct_comm (A *ᵥ s (m + 1)) (s i), hconj_m1 i hi_le]
      · exact hstep_orth (m + 1) hm1
    have hsec_m1 : ∀ i ≤ m + 1, H (m + 2) *ᵥ y i = s i := by
      intro i hi
      rcases Nat.of_le_succ hi with hi_le | rfl
      · have hH_m2 : H (m + 2) = bfgsInvUpdate (H (m + 1)) (s (m + 1)) (y (m + 1)) := by
          dsimp only [H, s, y, g, z]
          rw [hst_m2, bfgsQuadStep_H]
        have hdv : s (m + 1) ⬝ᵥ y i = 0 := by
          rw [hy_eq i, hsymA.dotProduct_mulVec_comm]
          exact hconj_m1 i hi_le
        have hwu : y (m + 1) ⬝ᵥ s i = 0 := by
          rw [hy_eq (m + 1), dotProduct_comm]
          exact hconj_m1 i hi_le
        rw [hH_m2]
        exact bfgsInvUpdate_mulVec_of_dotProduct_eq_zero (H (m + 1)) (ih_sec i hi_le) hdv hwu
      · exact hstep_sec (m + 1) hm1
    exact ⟨fun i hi ↦ hconj_m1 i (Nat.lt_succ_iff.mp hi), horth_m1, hsec_m1⟩

/-- Exact finite termination of the inverse-Hessian BFGS method on positive semidefinite quadratic
models: if `A.PosSemidef`, `b ∈ LinearMap.range A.mulVecLin`, and `st₀.H.PosDef`, there exists
`j ≤ A.rank` such that `quadGrad A b (bfgsQuadSeq A b st₀ j).z = 0` and `(bfgsQuadSeq A b st₀ j).z`
globally minimizes `quadModel A b c` over `ℝ^q` for every constant term `c`. -/
theorem exists_le_rank_quadGrad_bfgsQuadSeq_eq_zero {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ}
    {b : Fin q → ℝ} {st₀ : BFGSQuadState q}
    (hA : A.PosSemidef) (hb : b ∈ LinearMap.range A.mulVecLin) (hH₀ : st₀.H.PosDef) :
    ∃ j ≤ A.rank,
      quadGrad A b (bfgsQuadSeq A b st₀ j).z = 0 ∧
        ∀ c : ℝ, IsMinOn (quadModel A b c) Set.univ (bfgsQuadSeq A b st₀ j).z := by
  by_contra! hno
  set k : ℕ := A.rank + 1
  have hact : ∀ i < k, quadGrad A b (bfgsQuadSeq A b st₀ i).z ≠ 0 := by
    intro i hi hg0
    have hle : i ≤ A.rank := Nat.lt_succ_iff.mp hi
    obtain ⟨c, hc⟩ := hno i hle hg0
    exact hc ((isMinOn_quadModel_univ_iff_quadGrad_eq_zero hA b c _).mpr hg0)
  have hhered := bfgsQuadSeq_hereditary_conjugacy hA hb hH₀ hact
  set s : ℕ → Fin q → ℝ := fun n ↦
    (bfgsQuadSeq A b st₀ (n + 1)).z - (bfgsQuadSeq A b st₀ n).z
  have hs_pos : ∀ i < k, 0 < s i ⬝ᵥ (A *ᵥ s i) := by
    intro i hi
    have hgi := hact i hi
    have hH_pd := posDef_bfgsQuadSeq_H hA hb hH₀ i
    have hst_succ : bfgsQuadSeq A b st₀ (i + 1) = bfgsQuadStep A b (bfgsQuadSeq A b st₀ i) :=
      bfgsQuadSeq_succ_of_ne_zero hgi
    have hpos := quadGrad_bfgsQuadStep_sub_dotProduct_pos hA hb hH_pd hgi
    rw [quadGrad_sub_quadGrad, dotProduct_comm] at hpos
    simpa only [s, hst_succ] using hpos
  have hs_orth : ∀ i < k, ∀ j < k, i ≠ j → s i ⬝ᵥ (A *ᵥ s j) = 0 := by
    intro i hi j hj hij
    rcases lt_or_gt_of_ne hij with hlt | hgt
    · exact (hhered j hj).1 i hlt
    · rw [hA.isHermitian.isSymm.dotProduct_mulVec_comm]
      exact (hhered i hi).1 j hgt
  let u : Fin k → LinearMap.range A.mulVecLin := fun i ↦ ⟨A *ᵥ s i.1, ⟨s i.1, rfl⟩⟩
  have hlin : LinearIndependent ℝ u := by
    rw [Fintype.linearIndependent_iff]
    intro coeff hsum j
    have hsum_val : ∑ i : Fin k, coeff i • (A *ᵥ s i.1) = 0 := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower, Submodule.coe_zero, u] using
        congrArg Subtype.val hsum
    have hdot : s j.1 ⬝ᵥ ∑ i : Fin k, coeff i • (A *ᵥ s i.1) = 0 := by
      rw [hsum_val, dotProduct_zero]
    rw [dotProduct_sum] at hdot
    have hsingle : ∑ i : Fin k, s j.1 ⬝ᵥ (coeff i • (A *ᵥ s i.1)) =
        coeff j * (s j.1 ⬝ᵥ (A *ᵥ s j.1)) := by
      rw [Finset.sum_eq_single j]
      · rw [dotProduct_smul, smul_eq_mul]
      · intro i _ hij
        rw [dotProduct_smul, smul_eq_mul,
          hs_orth j.1 j.2 i.1 i.2 (fun heq ↦ hij (Fin.ext heq.symm)), mul_zero]
      · intro hmem
        exact (hmem (Finset.mem_univ j)).elim
    rw [hsingle] at hdot
    exact (mul_eq_zero.mp hdot).resolve_right (hs_pos j.1 j.2).ne'
  have hcard : Fintype.card (Fin k) ≤ Module.finrank ℝ (LinearMap.range A.mulVecLin) :=
    hlin.fintype_card_le_finrank
  rw [Fintype.card_fin] at hcard
  have hrank : Module.finrank ℝ (LinearMap.range A.mulVecLin) = A.rank := rfl
  omega

/-- Because `bfgsQuadSeq` stays fixed after hitting a critical point, step `A.rank` is guaranteed
to satisfy `quadGrad A b (bfgsQuadSeq A b st₀ A.rank).z = 0`. -/
theorem quadGrad_bfgsQuadSeq_rank_eq_zero {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ}
    {b : Fin q → ℝ} {st₀ : BFGSQuadState q}
    (hA : A.PosSemidef) (hb : b ∈ LinearMap.range A.mulVecLin) (hH₀ : st₀.H.PosDef) :
    quadGrad A b (bfgsQuadSeq A b st₀ A.rank).z = 0 := by
  obtain ⟨j, hj, hg0, _⟩ := exists_le_rank_quadGrad_bfgsQuadSeq_eq_zero hA hb hH₀
  rwa [bfgsQuadSeq_eq_of_eq_zero_of_le hg0 hj]

private lemma bfgsQuadRun_eq_bfgsQuadSeq_of_forall_le {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ}
    {b : Fin q → ℝ} {st₀ : BFGSQuadState q} {ε : ℝ} (hε : 0 < ε) {k : ℕ}
    (hge : ∀ i < k, ε ≤ ‖WithLp.toLp 2 (quadGrad A b (bfgsQuadRun A b ε st₀ i).z)‖) :
    bfgsQuadRun A b ε st₀ k = bfgsQuadSeq A b st₀ k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hk_eq : bfgsQuadRun A b ε st₀ k = bfgsQuadSeq A b st₀ k :=
      ih fun i hi ↦ hge i (Nat.lt_succ_of_lt hi)
    have hk_ge : ε ≤ ‖WithLp.toLp 2 (quadGrad A b (bfgsQuadRun A b ε st₀ k).z)‖ :=
      hge k (Nat.lt_succ_self k)
    have hk_ne : quadGrad A b (bfgsQuadSeq A b st₀ k).z ≠ 0 := by
      intro h0
      rw [hk_eq, h0] at hk_ge
      simp only [WithLp.toLp_zero, norm_zero] at hk_ge
      linarith
    rw [bfgsQuadRun_succ_of_le hk_ge, bfgsQuadSeq_succ_of_ne_zero hk_ne, hk_eq]

/-- Finite-step tolerance convergence of `bfgsQuadRun`: for every `0 < ε`, there exists
`j ≤ A.rank` such that `‖WithLp.toLp 2 (quadGrad A b (bfgsQuadRun A b ε st₀ j).z)‖ < ε`. -/
theorem exists_le_rank_bfgsQuadRun_converged {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ}
    {b : Fin q → ℝ} {st₀ : BFGSQuadState q} {ε : ℝ}
    (hA : A.PosSemidef) (hb : b ∈ LinearMap.range A.mulVecLin) (hH₀ : st₀.H.PosDef)
    (hε : 0 < ε) :
    ∃ j ≤ A.rank, ‖WithLp.toLp 2 (quadGrad A b (bfgsQuadRun A b ε st₀ j).z)‖ < ε := by
  obtain ⟨j₀, hj₀_le, hg0, _⟩ := exists_le_rank_quadGrad_bfgsQuadSeq_eq_zero hA hb hH₀
  by_contra! hge
  have heq : bfgsQuadRun A b ε st₀ j₀ = bfgsQuadSeq A b st₀ j₀ :=
    bfgsQuadRun_eq_bfgsQuadSeq_of_forall_le hε fun i hi ↦ hge i (hi.le.trans hj₀_le)
  have hj₀_ge := hge j₀ hj₀_le
  rw [heq, hg0, WithLp.toLp_zero, norm_zero] at hj₀_ge
  linarith

/-- At step `A.rank` (and every subsequent step), `bfgsQuadRun` satisfies the stopping criterion
`‖WithLp.toLp 2 (quadGrad A b (bfgsQuadRun A b ε st₀ A.rank).z)‖ < ε`. -/
theorem norm_quadGrad_bfgsQuadRun_rank_lt {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ}
    {b : Fin q → ℝ} {st₀ : BFGSQuadState q} {ε : ℝ}
    (hA : A.PosSemidef) (hb : b ∈ LinearMap.range A.mulVecLin) (hH₀ : st₀.H.PosDef)
    (hε : 0 < ε) :
    ‖WithLp.toLp 2 (quadGrad A b (bfgsQuadRun A b ε st₀ A.rank).z)‖ < ε := by
  obtain ⟨j, hj_le, hj_lt⟩ := exists_le_rank_bfgsQuadRun_converged hA hb hH₀ hε
  rwa [bfgsQuadRun_eq_of_lt_of_le hj_lt hj_le]

/-- Specialization of `exists_le_rank_bfgsQuadRun_converged` to the identity-initialized BFGS state
`bfgsQuadInit z₀` (`H₀ = I_q`). -/
theorem exists_le_rank_bfgsQuadRun_init_converged {q : ℕ} {A : Matrix (Fin q) (Fin q) ℝ}
    {b : Fin q → ℝ} (z₀ : Fin q → ℝ) {ε : ℝ}
    (hA : A.PosSemidef) (hb : b ∈ LinearMap.range A.mulVecLin) (hε : 0 < ε) :
    ∃ j ≤ A.rank,
      ‖WithLp.toLp 2 (quadGrad A b (bfgsQuadRun A b ε (bfgsQuadInit z₀) j).z)‖ < ε :=
  exists_le_rank_bfgsQuadRun_converged hA hb (posDef_bfgsQuadInit_H z₀) hε

end FiniteTermination

/-! ### 2. Limited-memory BFGS two-loop operator -/

section LimitedMemoryBFGS

/-- Nocedal's matrix-free limited-memory BFGS (`lBFGS`) two-loop operator applying the inverse
Hessian generated by initial seed `H₀` and `(s, y)` history list `hist` (most recent pair at the
head of `hist`) to a vector `g ∈ ℝ^q`. -/
noncomputable def lbfgsApply {q : ℕ} (H₀ : Matrix (Fin q) (Fin q) ℝ)
    (hist : List ((Fin q → ℝ) × (Fin q → ℝ))) (g : Fin q → ℝ) : Fin q → ℝ :=
  match hist with
  | [] => H₀ *ᵥ g
  | (s, y) :: rest =>
    let ρ := 1 / (y ⬝ᵥ s)
    let alpha := ρ * (s ⬝ᵥ g)
    let r := lbfgsApply H₀ rest (g - alpha • y)
    r + (alpha - ρ * (y ⬝ᵥ r)) • s

@[simp, grind =]
theorem lbfgsApply_nil {q : ℕ} (H₀ : Matrix (Fin q) (Fin q) ℝ) (g : Fin q → ℝ) :
    lbfgsApply H₀ [] g = H₀ *ᵥ g := rfl

@[simp, grind =]
theorem lbfgsApply_cons {q : ℕ} (H₀ : Matrix (Fin q) (Fin q) ℝ) (s y : Fin q → ℝ)
    (rest : List ((Fin q → ℝ) × (Fin q → ℝ))) (g : Fin q → ℝ) :
    lbfgsApply H₀ ((s, y) :: rest) g =
      let ρ := 1 / (y ⬝ᵥ s)
      let alpha := ρ * (s ⬝ᵥ g)
      let r := lbfgsApply H₀ rest (g - alpha • y)
      r + (alpha - ρ * (y ⬝ᵥ r)) • s := rfl

/-- Exact algebraic equivalence between the matrix-free `lbfgsApply` two-loop recursion and
matrix-vector multiplication by the `foldr` of `Optimization.bfgsInvUpdate` updates on `H₀`. -/
theorem lbfgsApply_eq_foldr_bfgsInvUpdate_mulVec {q : ℕ} (H₀ : Matrix (Fin q) (Fin q) ℝ)
    (hist : List ((Fin q → ℝ) × (Fin q → ℝ))) (g : Fin q → ℝ) :
    lbfgsApply H₀ hist g =
      (hist.foldr (fun sy B ↦ bfgsInvUpdate B sy.1 sy.2) H₀) *ᵥ g := by
  induction hist generalizing g with
  | nil => rfl
  | cons sy rest ih =>
    rcases sy with ⟨s, y⟩
    simp only [lbfgsApply_cons, List.foldr_cons]
    set B := rest.foldr (fun sy B ↦ bfgsInvUpdate B sy.1 sy.2) H₀
    set ρ : ℝ := 1 / (y ⬝ᵥ s)
    set alpha : ℝ := ρ * (s ⬝ᵥ g)
    rw [ih (g - alpha • y), bfgsInvUpdate_def]
    have hright : (1 - ρ • Matrix.vecMulVec y s) *ᵥ g = g - alpha • y := by
      rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
    set r : Fin q → ℝ := B *ᵥ (g - alpha • y)
    have hleft : (1 - ρ • Matrix.vecMulVec s y) *ᵥ r = r - (ρ * (y ⬝ᵥ r)) • s := by
      rw [sub_mulVec, one_mulVec, smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
    have hadd : (ρ • Matrix.vecMulVec s s) *ᵥ g = alpha • s := by
      rw [smul_mulVec, vecMulVec_mulVec, op_smul_eq_smul, smul_smul]
    rw [add_mulVec, ← mulVec_mulVec, hright, ← mulVec_mulVec,
      show B *ᵥ (g - alpha • y) = r from rfl, hleft, hadd]
    ext i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    ring

/-- Positive definiteness of the `foldr` of `Optimization.bfgsInvUpdate` across any history whose
curvature pairs satisfy `0 < sy.2 ⬝ᵥ sy.1`. -/
theorem posDef_foldr_bfgsInvUpdate {q : ℕ} {H₀ : Matrix (Fin q) (Fin q) ℝ}
    {hist : List ((Fin q → ℝ) × (Fin q → ℝ))} (hH₀ : H₀.PosDef)
    (hcurv : ∀ sy ∈ hist, 0 < sy.2 ⬝ᵥ sy.1) :
    (hist.foldr (fun sy B ↦ bfgsInvUpdate B sy.1 sy.2) H₀).PosDef := by
  induction hist with
  | nil => exact hH₀
  | cons sy rest ih =>
    simp only [List.foldr_cons]
    exact posDef_bfgsInvUpdate
      (ih fun p hp ↦ hcurv p (List.mem_cons_of_mem sy hp))
      (hcurv sy List.mem_cons_self)

/-- Strict descent of the windowed `lBFGS` search direction `-lbfgsApply H₀ (hist.take w) g` for
every window size `w : ℕ` whenever `H₀.PosDef`, `∀ sy ∈ hist, 0 < sy.2 ⬝ᵥ sy.1`, and `g ≠ 0`. -/
theorem dotProduct_neg_lbfgsApply_take_lt_zero {q : ℕ} {H₀ : Matrix (Fin q) (Fin q) ℝ}
    {hist : List ((Fin q → ℝ) × (Fin q → ℝ))} {g : Fin q → ℝ}
    (hH₀ : H₀.PosDef) (hcurv : ∀ sy ∈ hist, 0 < sy.2 ⬝ᵥ sy.1) (w : ℕ) (hg : g ≠ 0) :
    g ⬝ᵥ (-lbfgsApply H₀ (hist.take w) g) < 0 := by
  have hpd : ((hist.take w).foldr (fun sy B ↦ bfgsInvUpdate B sy.1 sy.2) H₀).PosDef :=
    posDef_foldr_bfgsInvUpdate hH₀ fun sy hsy ↦ hcurv sy (List.mem_of_mem_take hsy)
  rw [lbfgsApply_eq_foldr_bfgsInvUpdate_mulVec, dotProduct_neg, neg_lt_zero]
  simpa only [star_trivial] using hpd.dotProduct_mulVec_pos hg

/-- Full-window agreement: when `hist.length ≤ w`, the windowed `lBFGS` operator on `hist.take w`
coincides with the full-history operator `lbfgsApply H₀ hist g`. -/
theorem lbfgsApply_take_of_length_le {q : ℕ} (H₀ : Matrix (Fin q) (Fin q) ℝ)
    {hist : List ((Fin q → ℝ) × (Fin q → ℝ))} {w : ℕ} (hw : hist.length ≤ w)
    (g : Fin q → ℝ) :
    lbfgsApply H₀ (hist.take w) g = lbfgsApply H₀ hist g := by
  rw [List.take_of_length_le hw]

end LimitedMemoryBFGS

/-! ### 3. Nonzero singular-value effective condition number and rank-deficient witness -/

section EffectiveCondNumber

private lemma isHermitian_gram {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    (Mᵀ * M).IsHermitian := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    Matrix.isHermitian_conjTranspose_mul_self M

private lemma posSemidef_gram {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    (Mᵀ * M).PosSemidef := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    Matrix.posSemidef_conjTranspose_mul_self M

private def gramPosEigs {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : Set ℝ :=
  {μ ∈ Set.range (isHermitian_gram M).eigenvalues | 0 < μ}

private lemma gramPosEigs_eq_spectrum_inter {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    gramPosEigs M = spectrum ℝ (Mᵀ * M) ∩ Set.Ioi 0 := by
  rw [gramPosEigs, ← (isHermitian_gram M).spectrum_real_eq_range_eigenvalues]
  rfl

private lemma gramPosEigs_finite {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    (gramPosEigs M).Finite :=
  (Set.finite_range _).subset fun _ h ↦ h.1

private lemma gramPosEigs_nonempty_of_ne_zero {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℝ}
    (hM : M ≠ 0) :
    (gramPosEigs M).Nonempty := by
  have hgram_ne : Mᵀ * M ≠ 0 := by
    intro h0
    have htr : (Mᴴ * M).trace = 0 := by
      simpa only [conjTranspose_eq_transpose_of_trivial, h0] using
        Matrix.trace_zero (Fin q) ℝ
    exact hM (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp htr)
  have heig_ne : (isHermitian_gram M).eigenvalues ≠ 0 :=
    mt (isHermitian_gram M).eigenvalues_eq_zero_iff.mp hgram_ne
  obtain ⟨i, hi_ne⟩ : ∃ i : Fin q, (isHermitian_gram M).eigenvalues i ≠ 0 := by
    by_contra! hall
    exact heig_ne (funext hall)
  have hi_nn : 0 ≤ (isHermitian_gram M).eigenvalues i :=
    (posSemidef_gram M).eigenvalues_nonneg i
  exact ⟨(isHermitian_gram M).eigenvalues i, ⟨i, rfl⟩, lt_of_le_of_ne hi_nn hi_ne.symm⟩

/-- Effective condition number `κ(M)` of a rectangular real matrix `M : Matrix (Fin p) (Fin q) ℝ`,
defined as the ratio between the largest and smallest nonzero singular values of `M` (via the
positive eigenvalues of `Mᵀ * M`), and returning `0` when `M = 0`. -/
noncomputable def effectiveCondNumber {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) : ℝ :=
  if M = 0 then 0
  else
    let hH : (Mᵀ * M).IsHermitian := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        Matrix.isHermitian_conjTranspose_mul_self M
    let posEigs : Set ℝ := {μ ∈ Set.range hH.eigenvalues | 0 < μ}
    Real.sqrt (sSup posEigs) / Real.sqrt (sInf posEigs)

/-- Definitional unfolding of `effectiveCondNumber`. -/
theorem effectiveCondNumber_def {p q : ℕ} (M : Matrix (Fin p) (Fin q) ℝ) :
    effectiveCondNumber M =
      if M = 0 then 0
      else
        let hH : (Mᵀ * M).IsHermitian := by
          simpa only [conjTranspose_eq_transpose_of_trivial] using
            Matrix.isHermitian_conjTranspose_mul_self M
        let posEigs : Set ℝ := {μ ∈ Set.range hH.eigenvalues | 0 < μ}
        Real.sqrt (sSup posEigs) / Real.sqrt (sInf posEigs) := rfl

@[simp, grind =]
theorem effectiveCondNumber_zero {p q : ℕ} :
    effectiveCondNumber (0 : Matrix (Fin p) (Fin q) ℝ) = 0 := by
  simp [effectiveCondNumber_def]

private lemma effectiveCondNumber_of_ne_zero {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℝ}
    (hM : M ≠ 0) :
    effectiveCondNumber M =
      Real.sqrt (sSup (gramPosEigs M)) / Real.sqrt (sInf (gramPosEigs M)) := by
  simp only [effectiveCondNumber_def, hM, ↓reduceIte]
  rfl

/-- For every nonzero matrix `M ≠ 0`, `1 ≤ effectiveCondNumber M`. -/
theorem one_le_effectiveCondNumber {p q : ℕ} {M : Matrix (Fin p) (Fin q) ℝ} (hM : M ≠ 0) :
    1 ≤ effectiveCondNumber M := by
  rw [effectiveCondNumber_of_ne_zero hM]
  have hfin := gramPosEigs_finite M
  have hne := gramPosEigs_nonempty_of_ne_zero hM
  have hinf_mem : sInf (gramPosEigs M) ∈ gramPosEigs M := hne.csInf_mem hfin
  have hinf_pos : 0 < sInf (gramPosEigs M) := hinf_mem.2
  have hle : sInf (gramPosEigs M) ≤ sSup (gramPosEigs M) :=
    (csInf_le hfin.bddBelow hne.some_mem).trans (le_csSup hfin.bddAbove hne.some_mem)
  exact (one_le_div (Real.sqrt_pos.mpr hinf_pos)).mpr (Real.sqrt_le_sqrt hle)

/-- The effective condition number of the `q × q` identity matrix is `1` whenever `1 ≤ q`. -/
theorem effectiveCondNumber_one {q : ℕ} (hq : 1 ≤ q) :
    effectiveCondNumber (1 : Matrix (Fin q) (Fin q) ℝ) = 1 := by
  have hone_ne : (1 : Matrix (Fin q) (Fin q) ℝ) ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin q) (Fin q) ℝ ↦ M ⟨0, hq⟩ ⟨0, hq⟩) h0
    simp at h00
  rw [effectiveCondNumber_of_ne_zero hone_ne]
  have hpos_eq : gramPosEigs (1 : Matrix (Fin q) (Fin q) ℝ) = {1} := by
    rw [gramPosEigs_eq_spectrum_inter, transpose_one, one_mul]
    ext μ
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_singleton_iff, spectrum.mem_iff,
      Algebra.algebraMap_eq_smul_one]
    constructor
    · rintro ⟨hnu, _⟩
      by_contra hne1
      apply hnu
      have hdet : ((μ • (1 : Matrix (Fin q) (Fin q) ℝ)) - 1).det ≠ 0 := by
        rw [show μ • (1 : Matrix (Fin q) (Fin q) ℝ) - 1 = (μ - 1) • 1 by rw [sub_smul, one_smul],
          det_smul, det_one, Fintype.card_fin, mul_one]
        exact pow_ne_zero q (sub_ne_zero.mpr hne1)
      exact (isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    · rintro rfl
      refine ⟨?_, zero_lt_one⟩
      rw [one_smul, sub_self]
      rintro ⟨u, hu⟩
      have h0 := congrArg (fun M : Matrix (Fin q) (Fin q) ℝ ↦ M ⟨0, hq⟩ ⟨0, hq⟩) u.val_inv
      rw [hu, Matrix.zero_mul] at h0
      simp at h0
  rw [hpos_eq, csSup_singleton, csInf_singleton, Real.sqrt_one, div_self one_ne_zero]

private lemma spectrum_smul_pos {q : ℕ} (G : Matrix (Fin q) (Fin q) ℝ) {s : ℝ} (hs : 0 < s) :
    spectrum ℝ (s • G) = (fun ν ↦ s * ν) '' spectrum ℝ G := by
  ext μ
  simp only [Set.mem_image, spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero,
    not_not, Algebra.algebraMap_eq_smul_one]
  constructor
  · intro hdet
    refine ⟨μ / s, ?_, mul_div_cancel₀ μ hs.ne'⟩
    have hrew : μ • (1 : Matrix (Fin q) (Fin q) ℝ) - s • G = s • ((μ / s) • 1 - G) := by
      rw [smul_sub, smul_smul, mul_div_cancel₀ μ hs.ne']
    rw [hrew, det_smul, Fintype.card_fin] at hdet
    exact (mul_eq_zero.mp hdet).resolve_left (pow_ne_zero q hs.ne')
  · rintro ⟨ν, hdet, rfl⟩
    have hrew : (s * ν) • (1 : Matrix (Fin q) (Fin q) ℝ) - s • G = s • (ν • 1 - G) := by
      rw [smul_sub, smul_smul]
    rw [hrew, det_smul, hdet, mul_zero]

/-- Scale invariance of `effectiveCondNumber`: for every nonzero scalar `c ≠ 0`,
`effectiveCondNumber (c • M) = effectiveCondNumber M`. -/
theorem effectiveCondNumber_smul {p q : ℕ} {c : ℝ} (hc : c ≠ 0)
    (M : Matrix (Fin p) (Fin q) ℝ) :
    effectiveCondNumber (c • M) = effectiveCondNumber M := by
  by_cases hM : M = 0
  · simp [hM]
  · have hcM : c • M ≠ 0 := smul_ne_zero hc hM
    rw [effectiveCondNumber_of_ne_zero hcM, effectiveCondNumber_of_ne_zero hM]
    set s : ℝ := c ^ 2
    have hs : 0 < s := sq_pos_of_ne_zero hc
    have hgram_smul : (c • M)ᵀ * (c • M) = s • (Mᵀ * M) := by
      ext i j
      simp only [transpose_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, s, sq,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have hpos_smul : gramPosEigs (c • M) = (fun ν ↦ s * ν) '' gramPosEigs M := by
      rw [gramPosEigs_eq_spectrum_inter, gramPosEigs_eq_spectrum_inter, hgram_smul,
        spectrum_smul_pos (Mᵀ * M) hs]
      ext μ
      simp only [Set.mem_inter_iff, Set.mem_image, Set.mem_Ioi]
      constructor
      · rintro ⟨⟨ν, hν, rfl⟩, hμ_pos⟩
        exact ⟨ν, ⟨hν, pos_of_mul_pos_right hμ_pos hs.le⟩, rfl⟩
      · rintro ⟨ν, ⟨hν, hν_pos⟩, rfl⟩
        exact ⟨⟨ν, hν, rfl⟩, mul_pos hs hν_pos⟩
    have hfin := gramPosEigs_finite M
    have hne := gramPosEigs_nonempty_of_ne_zero hM
    have hsup : sSup ((fun ν ↦ s * ν) '' gramPosEigs M) = s * sSup (gramPosEigs M) := by
      refine le_antisymm ?_ ?_
      · refine csSup_le (hne.image _) ?_
        rintro _ ⟨ν, hν, rfl⟩
        exact mul_le_mul_of_nonneg_left (le_csSup hfin.bddAbove hν) hs.le
      · rw [← le_div_iff₀' hs]
        refine csSup_le hne fun ν hν ↦ (le_div_iff₀' hs).mpr ?_
        exact le_csSup (hfin.image (fun x ↦ s * x)).bddAbove ⟨ν, hν, rfl⟩
    have hinf : sInf ((fun ν ↦ s * ν) '' gramPosEigs M) = s * sInf (gramPosEigs M) := by
      refine le_antisymm ?_ ?_
      · rw [← div_le_iff₀' hs]
        refine le_csInf hne fun ν hν ↦ (div_le_iff₀' hs).mpr ?_
        exact csInf_le (hfin.image (fun x ↦ s * x)).bddBelow ⟨ν, hν, rfl⟩
      · refine le_csInf (hne.image _) ?_
        rintro _ ⟨ν, hν, rfl⟩
        exact mul_le_mul_of_nonneg_left (csInf_le hfin.bddBelow hν) hs.le
    rw [hpos_smul, hsup, hinf, Real.sqrt_mul hs.le, Real.sqrt_mul hs.le]
    have hsqrt_s : Real.sqrt s ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
    exact mul_div_mul_left _ _ hsqrt_s

/-- Non-degenerate rank-deficient quadratic witness on `ℝ^3` (`A = diagonal ![3, 1, 0]`):
`A` is positive semidefinite (`A.PosSemidef`) but singular (`¬ A.PosDef`, `A.rank ≤ 2 < 3`),
`b = ![3, 1, 0]` lies in `LinearMap.range A.mulVecLin`, `effectiveCondNumber A = 3`, and
`bfgsQuadSeq A b (bfgsQuadInit 0)` reaches an exact global minimizer in at most `A.rank` steps. -/
theorem exists_rankDeficient_quadBFGS_witness :
    let d : Fin 3 → ℝ := ![3, 1, 0]
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal d
    let b : Fin 3 → ℝ := ![3, 1, 0]
    A.PosSemidef ∧ ¬ A.PosDef ∧ A.rank ≤ 2 ∧
      b ∈ LinearMap.range A.mulVecLin ∧
      effectiveCondNumber A = 3 ∧
      ∃ j ≤ A.rank,
        quadGrad A b (bfgsQuadSeq A b (bfgsQuadInit 0) j).z = 0 ∧
          IsMinOn (quadModel A b 0) Set.univ (bfgsQuadSeq A b (bfgsQuadInit 0) j).z := by
  intro d A b
  have hA_psd : A.PosSemidef := by
    rw [posSemidef_diagonal_iff]
    intro i
    fin_cases i <;> norm_num [d]
  have hA_not_pd : ¬ A.PosDef := by
    rw [posDef_diagonal_iff]
    intro hall
    have h2 := hall 2
    norm_num [d] at h2
  have hA_rank : A.rank ≤ 2 := by
    have hsupp : Function.support A.row ⊆ ({0, 1} : Finset (Fin 3)) := by
      intro i hi
      rw [Function.mem_support] at hi
      fin_cases i
      · simp
      · simp
      · exfalso
        apply hi
        ext j
        fin_cases j <;> simp [A, d]
    exact (Matrix.rank_le_card_of_support_subset A ({0, 1} : Finset (Fin 3)) hsupp).trans
      (by decide)
  have hb_mem : b ∈ LinearMap.range A.mulVecLin := by
    refine ⟨![1, 1, 0], ?_⟩
    ext i
    fin_cases i <;> simp [A, b, d, mulVec_diagonal]
  have hA_ne : A ≠ 0 := by
    intro h0
    have h00 := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ ↦ M 0 0) h0
    simp [A, d] at h00
  have hgram : Aᵀ * A = Matrix.diagonal ![9, 1, 0] := by
    rw [diagonal_transpose, diagonal_mul_diagonal]
    congr 1
    ext i
    fin_cases i <;> norm_num [d]
  have hpos_eq : gramPosEigs A = {9, 1} := by
    rw [gramPosEigs_eq_spectrum_inter, hgram]
    ext μ
    simp only [Set.mem_inter_iff, Set.mem_Ioi, Set.mem_insert_iff, Set.mem_singleton_iff,
      spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      Algebra.algebraMap_eq_smul_one]
    have hdet_eq : ((μ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) -
        Matrix.diagonal ![9, 1, 0]).det = (μ - 9) * (μ - 1) * μ := by
      have hdiag : (μ • (1 : Matrix (Fin 3) (Fin 3) ℝ)) - Matrix.diagonal ![9, 1, 0] =
          Matrix.diagonal ![μ - 9, μ - 1, μ] := by
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
      rw [hdiag, det_diagonal, Fin.prod_univ_three]
      simp
    rw [hdet_eq]
    constructor
    · rintro ⟨hprod, hμ_pos⟩
      rcases mul_eq_zero.mp hprod with h12 | h0
      · rcases mul_eq_zero.mp h12 with h9 | h1
        · left; linarith
        · right; linarith
      · linarith
    · rintro (rfl | rfl) <;> norm_num
  have hcond : effectiveCondNumber A = 3 := by
    rw [effectiveCondNumber_of_ne_zero hA_ne, hpos_eq]
    have hfin91 : ({9, 1} : Set ℝ).Finite := by simp
    have hsup : sSup ({9, 1} : Set ℝ) = 9 := by
      refine le_antisymm (csSup_le ⟨9, by simp⟩ ?_) (le_csSup hfin91.bddAbove (by simp))
      rintro x (rfl | rfl) <;> norm_num
    have hinf : sInf ({9, 1} : Set ℝ) = 1 := by
      refine le_antisymm (csInf_le hfin91.bddBelow (by simp)) (le_csInf ⟨9, by simp⟩ ?_)
      rintro x (rfl | rfl) <;> norm_num
    rw [hsup, hinf, show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), Real.sqrt_one]
    norm_num
  obtain ⟨j, hj_le, hg0, hmin⟩ :=
    exists_le_rank_quadGrad_bfgsQuadSeq_eq_zero hA_psd hb_mem (posDef_bfgsQuadInit_H 0)
  exact ⟨hA_psd, hA_not_pd, hA_rank, hb_mem, hcond, j, hj_le, hg0, hmin 0⟩

end EffectiveCondNumber

end Papers.arxiv_2402_13090
