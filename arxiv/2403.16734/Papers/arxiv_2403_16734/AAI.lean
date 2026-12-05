module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haishan Ye, Dachao Lin, Xiangyu Chang,
   Zhihua Zhang, "Anderson Acceleration Without Restart: A Novel Method with $n$-Step Super
   Quadratic Convergence Rate", arXiv:2403.16734v1, https://arxiv.org/abs/2403.16734.
   Copyright (c) 2024 Haishan Ye, Dachao Lin, Xiangyu Chang, Zhihua Zhang, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (CC BY 4.0 Section 5, https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16734.Defs
public import PaperLib.Analysis.Matrix.RayleighBound

import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Type-I Anderson Acceleration (`AA-I`) Convergence on Linear Systems (`arXiv:2403.16734v1`)

Formalization of the quasi-Newton properties and Frobenius error decay of Type-I Anderson
Acceleration (`AA-I`) on linear systems `J x - b = 0` from Ye, Lin, Chang, and Zhang
(`arXiv:2403.16734v1`), verified under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2403.16734».aai_null_space_step`,
  `Papers.«arxiv-2403.16734».aai_null_space_history`,
  `Papers.«arxiv-2403.16734».aai_perp_right`: secant-history null-space invariance
  (`\label{eq:null_space}`) and orthogonal projection compatibility (`\label{eq:perp}`).
* `Papers.«arxiv-2403.16734».aai_rank_le`,
  `Papers.«arxiv-2403.16734».aai_rank_eq`,
  `Papers.«arxiv-2403.16734».aai_rank_eq_of_isUnit`,
  `Papers.«arxiv-2403.16734».aai_rank_dec_counterexample`: sharp rank bounds replacing
  `\label{eq:rank_dec}`, exact rank decrease under range nondegeneracy, and explicit
  counterexamples to the unconditioned rank equality.
* `Papers.«arxiv-2403.16734».aai_frobenius_decay`,
  `Papers.«arxiv-2403.16734».aai_finite_termination`: Frobenius norm contraction
  (`\label{eq:B_dec}`) and finite termination at the first linearly dependent step
  (`\label{thm:main_1}`).

## Source correspondence

* `main.tex`:
  * `\label{prop:aai}`, `\label{eq:null_space}`, `\label{eq:rank_dec}`, `\label{eq:perp}`:
    `aai_null_space_step`, `aai_null_space_history`, `aai_perp_right`, `aai_rank_le`,
    `aai_rank_eq`, `aai_rank_dec_counterexample`.
  * `\label{thm:main_1}`, `\label{eq:B_dec}`: `aai_frobenius_decay`, `aai_finite_termination`.

## Formalization notes

* `\label{eq:rank_dec}` claims `rank(B_k - J) = rank(B_0 - J) - k` assuming only linear
  independence of `s_0, ..., s_k`. When `ker(B_0 - J)` is nontrivial, the rank may fail to
  decrease (`aai_rank_dec_counterexample`); `aai_rank_le` gives the sharp unconditional bound
  `rank(B_k - J) ≤ min(n - k, rank(B_0 - J))`, while `aai_rank_eq` establishes exact equality
  when each orthogonalized step lies in `range (B_i - J)ᵀ` (e.g., when `B_0 - J` is invertible).
-/

public section

noncomputable section

namespace Papers.arxiv_2403_16734

open Filter Matrix Topology
open scoped BigOperators RealInnerProductSpace

section Helpers

variable {n : ℕ}

private lemma P_transpose {J : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (st : AAIState n J b) (k : ℕ) : (st.P k)ᵀ = st.P k :=
  st.P_symm k

private lemma PPerp_symm {J : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (st : AAIState n J b) (k : ℕ) : (1 - st.P k)ᵀ = 1 - st.P k := by
  rw [Matrix.transpose_sub, Matrix.transpose_one, P_transpose]

private lemma PPerp_idem {J : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (st : AAIState n J b) (k : ℕ) : (1 - st.P k) * (1 - st.P k) = 1 - st.P k := by
  simp only [sub_mul, mul_sub, one_mul, mul_one, st.P_idem k]
  abel

private lemma mulVec_vecMulVec_eq (u v w : Fin n → ℝ) :
    vecMulVec u v *ᵥ w = (v ⬝ᵥ w) • u := by
  ext i
  simp only [Matrix.mulVec, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, dotProduct,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ by ring

private lemma dotProduct_transpose_mul_self (E : Matrix (Fin n) (Fin n) ℝ) (x y : Fin n → ℝ) :
    x ⬝ᵥ ((Eᵀ * E) *ᵥ y) = (E *ᵥ x) ⬝ᵥ (E *ᵥ y) := by
  rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]

private lemma mem_range_P_iff {J : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (st : AAIState n J b) (k : ℕ) (v : EuclideanSpace ℝ (Fin n)) :
    v ∈ LinearMap.range (st.P k).toEuclideanLin ↔ st.P k *ᵥ v.ofLp = v.ofLp := by
  constructor
  · rintro ⟨w, rfl⟩
    have hmul : (st.P k * st.P k) *ᵥ w.ofLp = st.P k *ᵥ w.ofLp := by rw [st.P_idem k]
    simpa [Matrix.toLpLin_apply, ← Matrix.mulVec_mulVec] using hmul
  · intro hv
    refine ⟨v, ?_⟩
    apply WithLp.ofLp_injective 2
    simpa [Matrix.toLpLin_apply] using hv

private lemma PPerp_mulVec_ne_zero_of_not_mem {J : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} (st : AAIState n J b) (k : ℕ)
    {v : EuclideanSpace ℝ (Fin n)} (hv : v ∉ LinearMap.range (st.P k).toEuclideanLin) :
    (1 - st.P k) *ᵥ v.ofLp ≠ 0 := by
  intro hzero
  apply hv
  rw [mem_range_P_iff]
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hzero
  exact hzero.symm

private lemma PPerp_mulVec_dotProduct {J : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (st : AAIState n J b) (k : ℕ) (v w : Fin n → ℝ) :
    ((1 - st.P k) *ᵥ v) ⬝ᵥ w = v ⬝ᵥ ((1 - st.P k) *ᵥ w) := by
  simp only [Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  have hsymm : (1 - st.P k) i j = (1 - st.P k) j i := by
    have h := congr_fun (congr_fun (PPerp_symm st k) j) i
    simpa using h
  rw [hsymm]
  ring

private lemma PPerp_dot_self {J : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (st : AAIState n J b) (k : ℕ) (u : Fin n → ℝ) :
    ((1 - st.P k) *ᵥ u) ⬝ᵥ u = ((1 - st.P k) *ᵥ u) ⬝ᵥ ((1 - st.P k) *ᵥ u) := by
  calc ((1 - st.P k) *ᵥ u) ⬝ᵥ u
      = (((1 - st.P k) * (1 - st.P k)) *ᵥ u) ⬝ᵥ u := by rw [PPerp_idem]
    _ = ((1 - st.P k) *ᵥ ((1 - st.P k) *ᵥ u)) ⬝ᵥ u := by rw [← Matrix.mulVec_mulVec]
    _ = ((1 - st.P k) *ᵥ u) ⬝ᵥ ((1 - st.P k) *ᵥ u) := PPerp_mulVec_dotProduct st k _ u

private lemma dot_self_pos_of_ne_zero (u : Fin n → ℝ) (hu : u ≠ 0) : 0 < u ⬝ᵥ u := by
  rw [dotProduct]
  refine Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (u i)) ?_
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
  exact ⟨i, Finset.mem_univ i, mul_self_pos.mpr hi⟩

private lemma PPerp_dot_step_pos {J : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (st : AAIState n J b) (k : ℕ)
    (hk : st.step k ∉ LinearMap.range (st.P k).toEuclideanLin) :
    0 < ((1 - st.P k) *ᵥ (st.step k).ofLp) ⬝ᵥ (st.step k).ofLp := by
  rw [PPerp_dot_self]
  exact dot_self_pos_of_ne_zero _ (PPerp_mulVec_ne_zero_of_not_mem st k hk)

private lemma step_mem_range_P_of_lt {J : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (st : AAIState n J b) {i k : ℕ} (hik : i < k) :
    st.step i ∈ LinearMap.range (st.P k).toEuclideanLin := by
  rw [st.P_range k]
  refine Submodule.subset_span ?_
  refine ⟨⟨i, hik⟩, ?_⟩
  rw [AAIState.step_def]

private lemma PPerp_mulVec_step_eq_zero_of_lt {J : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} (st : AAIState n J b) {i k : ℕ} (hik : i < k) :
    (1 - st.P k) *ᵥ (st.step i).ofLp = 0 := by
  have hmem := (mem_range_P_iff st k (st.step i)).mp (step_mem_range_P_of_lt st hik)
  rw [Matrix.sub_mulVec, Matrix.one_mulVec, hmem, sub_self]

private lemma aai_steps_linearIndependent {J : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} (st : AAIState n J b) :
    ∀ k : ℕ, (∀ j < k, st.step j ∉ LinearMap.range (st.P j).toEuclideanLin) →
      LinearIndependent ℝ (fun i : Fin k ↦ st.step i.1)
  | 0, _ => linearIndependent_empty_type
  | m + 1, hind => by
      have hind_m : LinearIndependent ℝ (fun i : Fin m ↦ st.step i.1) :=
        aai_steps_linearIndependent st m fun j hj ↦ hind j (Nat.lt_succ_of_lt hj)
      have hnotmem : st.step m ∉ Submodule.span ℝ (Set.range fun i : Fin m ↦ st.step i.1) := by
        have hrange := st.P_range m
        have hset : (Set.range fun i : Fin m ↦ st.x (i.1 + 1) - st.x i.1) =
            (Set.range fun i : Fin m ↦ st.step i.1) := by
          ext v; simp [AAIState.step_def]
        rw [← hset, ← hrange]
        exact hind m (Nat.lt_succ_self m)
      rw [Fintype.linearIndependent_iff] at hind_m ⊢
      intro g hg
      rw [Fin.sum_univ_castSucc] at hg
      have hlast0 : g (Fin.last m) = 0 := by
        by_contra hne
        have hmem : st.step m ∈ Submodule.span ℝ (Set.range fun i : Fin m ↦ st.step i.1) := by
          have heq : st.step m =
              -(g (Fin.last m))⁻¹ • ∑ i : Fin m, g i.castSucc • st.step i.1 := by
            have h1 : g (Fin.last m) • st.step m =
                -(∑ i : Fin m, g i.castSucc • st.step i.1) :=
              eq_neg_of_add_eq_zero_right hg
            calc st.step m
                = (g (Fin.last m))⁻¹ • (g (Fin.last m) • st.step m) := by
                    rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
              _ = -(g (Fin.last m))⁻¹ • ∑ i : Fin m, g i.castSucc • st.step i.1 := by
                    rw [h1, smul_neg, neg_smul]
          rw [heq]
          exact Submodule.smul_mem _ _
            (Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
        exact hnotmem hmem
      rw [hlast0, zero_smul, add_zero] at hg
      intro i
      refine Fin.lastCases hlast0 (fun j ↦ hind_m (fun r ↦ g r.castSucc) hg j) i

private lemma trace_mul_vecMulVec (A : Matrix (Fin n) (Fin n) ℝ) (v w : Fin n → ℝ) :
    (A * vecMulVec v w).trace = w ⬝ᵥ (A *ᵥ v) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

private lemma trace_vecMulVec_mul_vecMulVec (A : Matrix (Fin n) (Fin n) ℝ) (u s : Fin n → ℝ) :
    (vecMulVec u s * A * vecMulVec s u).trace = (s ⬝ᵥ (A *ᵥ s)) * (u ⬝ᵥ u) := by
  have hprod : vecMulVec u s * A * vecMulVec s u =
      (s ⬝ᵥ (A *ᵥ s)) • vecMulVec u u := by
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
  rw [hprod, Matrix.trace_smul, smul_eq_mul]
  congr 1

private lemma rank_toEuclideanLin (A : Matrix (Fin n) (Fin n) ℝ) :
    Module.finrank ℝ (LinearMap.range A.toEuclideanLin) = Matrix.rank A := by
  let e := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).symm
  have hrange : LinearMap.range A.toEuclideanLin =
      (LinearMap.range (Matrix.mulVecLin A)).map e.toLinearMap := by
    ext v
    simp only [LinearMap.mem_range, Submodule.mem_map, LinearEquiv.coe_coe,
      Matrix.toLpLin_apply, Matrix.mulVecLin_apply, e]
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨A *ᵥ w.ofLp, ⟨w.ofLp, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
      exact ⟨WithLp.toLp 2 x, rfl⟩
  rw [hrange, LinearEquiv.finrank_map_eq, Matrix.rank]

private lemma rank_neg_eq (A : Matrix (Fin n) (Fin n) ℝ) :
    Matrix.rank (-A) = Matrix.rank A := by
  rw [← rank_toEuclideanLin, ← rank_toEuclideanLin]
  have hrange : LinearMap.range (-A).toEuclideanLin = LinearMap.range A.toEuclideanLin := by
    ext v
    simp only [LinearMap.mem_range, Matrix.toLpLin_apply]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨-w, ?_⟩
      apply WithLp.ofLp_injective 2
      ext idx
      simp [Matrix.neg_mulVec, Matrix.mulVec_neg]
    · rintro ⟨w, rfl⟩
      refine ⟨-w, ?_⟩
      apply WithLp.ofLp_injective 2
      ext idx
      simp [Matrix.neg_mulVec, Matrix.mulVec_neg]
  rw [hrange]

private lemma finrank_ker_toEuclideanLin (A : Matrix (Fin n) (Fin n) ℝ) :
    Module.finrank ℝ (LinearMap.ker A.toEuclideanLin) = n - Matrix.rank A := by
  have hrk := LinearMap.finrank_range_add_finrank_ker A.toEuclideanLin
  rw [rank_toEuclideanLin, finrank_euclideanSpace, Fintype.card_fin] at hrk
  omega

private lemma psdEigenvalue_eq_eigenvalues {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) (j : Fin n) :
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    hH.isHermitian.eigenvalues (e (j.cast (Fintype.card_fin n).symm)) = psdEigenvalue hH j := by
  intro e
  simp only [Matrix.IsHermitian.eigenvalues]
  have hidx : (e.symm (e (j.cast (Fintype.card_fin n).symm))) =
      j.cast (Fintype.card_fin n).symm := e.symm_apply_apply _
  rw [hidx, psdEigenvalue_def]

private lemma psdEigenvalue_eq_zero_of_rank_le {H : Matrix (Fin n) (Fin n) ℝ}
    (hH : H.PosSemidef) {m : ℕ} (hrk : Matrix.rank H ≤ m) (i : Fin n) (hi : m ≤ i.1) :
    psdEigenvalue hH i = 0 := by
  by_contra hne
  have hpos : 0 < psdEigenvalue hH i :=
    lt_of_le_of_ne (psdEigenvalue_nonneg hH i) (Ne.symm hne)
  let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
  let idx (j : Fin n) : Fin (Fintype.card (Fin n)) := j.cast (Fintype.card_fin n).symm
  have heig (j : Fin n) : H.toEuclideanLin (hH.isHermitian.eigenvectorBasis (e (idx j))) =
      psdEigenvalue hH j • hH.isHermitian.eigenvectorBasis (e (idx j)) := by
    apply WithLp.ofLp_injective 2
    have hmv := hH.isHermitian.mulVec_eigenvectorBasis (e (idx j))
    rw [psdEigenvalue_eq_eigenvalues hH j] at hmv
    simpa [Matrix.toLpLin_apply] using hmv
  have hsub : Submodule.span ℝ
      (Set.range fun j : Fin (m + 1) ↦
        hH.isHermitian.eigenvectorBasis (e (idx ⟨j.1, by omega⟩))) ≤
      LinearMap.range H.toEuclideanLin := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    have hjle : (⟨j.1, by omega⟩ : Fin n) ≤ i := Fin.mk_le_mk.mpr (by omega)
    have hjpos : 0 < psdEigenvalue hH ⟨j.1, by omega⟩ :=
      lt_of_lt_of_le hpos (psdEigenvalue_antitone hH hjle)
    refine ⟨(psdEigenvalue hH ⟨j.1, by omega⟩)⁻¹ •
      hH.isHermitian.eigenvectorBasis (e (idx ⟨j.1, by omega⟩)), ?_⟩
    rw [map_smul, heig, smul_smul, inv_mul_cancel₀ hjpos.ne', one_smul]
  have hli : LinearIndependent ℝ
      (fun j : Fin (m + 1) ↦
        hH.isHermitian.eigenvectorBasis (e (idx ⟨j.1, by omega⟩))) := by
    refine hH.isHermitian.eigenvectorBasis.orthonormal.linearIndependent.comp
      (fun j : Fin (m + 1) ↦ e (idx ⟨j.1, by omega⟩)) ?_
    intro j₁ j₂ h12
    have h12' : idx ⟨j₁.1, by omega⟩ = idx ⟨j₂.1, by omega⟩ := e.injective h12
    exact Fin.ext (by simpa [idx] using congrArg Fin.val h12')
  have hfin : Module.finrank ℝ
      (Submodule.span ℝ
        (Set.range fun j : Fin (m + 1) ↦
          hH.isHermitian.eigenvectorBasis (e (idx ⟨j.1, by omega⟩)))) = m + 1 := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  have hle := Submodule.finrank_mono hsub
  rw [hfin, rank_toEuclideanLin] at hle
  omega

end Helpers

/-! ### 1. Proposition 3.1 (`\label{prop:aai}`) -/

section Proposition31

variable {n : ℕ}

/-- **Proposition 3.1 (`\label{eq:null_space}`, single step)**: if `s_k ∉ range P_k`, then
`(B_{k+1} - J) s_k = 0`. -/
theorem aai_null_space_step {J : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (st : AAIState n J b) (k : ℕ)
    (hk : st.step k ∉ LinearMap.range (st.P k).toEuclideanLin) :
    (st.B (k + 1) - J) *ᵥ (st.step k).ofLp = 0 := by
  have hdot : ((1 - st.P k) *ᵥ (st.step k).ofLp) ⬝ᵥ (st.step k).ofLp ≠ 0 :=
    (PPerp_dot_step_pos st k hk).ne'
  rw [st.B_step k, ← AAIState.step_def, aaiMatrixUpdate_def]
  rw [add_sub_right_comm, Matrix.add_mulVec, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
    mulVec_vecMulVec_eq, Matrix.mulVec_smul, smul_smul, inv_mul_cancel₀ hdot, one_smul]
  rw [Matrix.sub_mulVec, Matrix.sub_mulVec]
  abel

/-- **Proposition 3.1 (`\label{eq:null_space}`, history)**: if `s_0, ..., s_k` are linearly
independent (`s_j ∉ range P_j` for all `j ≤ k`), then `(B_{k+1} - J) s_i = 0` for all `i ≤ k`. -/
theorem aai_null_space_history {J : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (st : AAIState n J b) :
    ∀ k : ℕ, (∀ j ≤ k, st.step j ∉ LinearMap.range (st.P j).toEuclideanLin) →
      ∀ i ≤ k, (st.B (k + 1) - J) *ᵥ (st.step i).ofLp = 0
  | 0, hind, i, hi => by
      have hi0 : i = 0 := Nat.eq_zero_of_le_zero hi
      subst hi0
      exact aai_null_space_step st 0 (hind 0 le_rfl)
  | m + 1, hind, i, hi => by
      rcases eq_or_lt_of_le hi with rfl | him
      · exact aai_null_space_step st (m + 1) (hind (m + 1) le_rfl)
      · have hih : (st.B (m + 1) - J) *ᵥ (st.step i).ofLp = 0 :=
          aai_null_space_history st m (fun j hj ↦ hind j (Nat.le_succ_of_le hj)) i
            (Nat.lt_succ_iff.mp him)
        have horth : ((1 - st.P (m + 1)) *ᵥ (st.step (m + 1)).ofLp) ⬝ᵥ (st.step i).ofLp = 0 := by
          rw [PPerp_mulVec_dotProduct, PPerp_mulVec_step_eq_zero_of_lt st him, dotProduct_zero]
        rw [st.B_step (m + 1), ← AAIState.step_def, aaiMatrixUpdate_def]
        rw [add_sub_right_comm, Matrix.add_mulVec, hih, zero_add, Matrix.smul_mulVec,
          ← Matrix.mulVec_mulVec, mulVec_vecMulVec_eq, horth, zero_smul, Matrix.mulVec_zero,
          smul_zero]

/-- **Proposition 3.1 (`\label{eq:perp}`)**: when `s_0, ..., s_{k-1}` are independent,
`(J - B_k) P_k^⊥ = J - B_k`. -/
theorem aai_perp_right {J : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (st : AAIState n J b) (k : ℕ)
    (hind : ∀ j < k, st.step j ∉ LinearMap.range (st.P j).toEuclideanLin) :
    (J - st.B k) * (1 - st.P k) = J - st.B k := by
  have hmul : (J - st.B k) * st.P k = 0 := by
    ext r c
    have hcol : ((J - st.B k) * st.P k) *ᵥ Pi.single c 1 = 0 := by
      rw [← Matrix.mulVec_mulVec]
      have hv : (st.P k).toEuclideanLin (WithLp.toLp 2 (Pi.single c 1)) ∈
          LinearMap.range (st.P k).toEuclideanLin := ⟨_, rfl⟩
      rw [st.P_range k] at hv
      have hspan_zero : ∀ v ∈ Submodule.span ℝ
          (Set.range fun i : Fin k ↦ st.x (i.1 + 1) - st.x i.1),
          (J - st.B k) *ᵥ v.ofLp = 0 := by
        intro v hv'
        induction hv' using Submodule.span_induction with
        | mem u hu =>
            rcases hu with ⟨idx, rfl⟩
            cases k with
            | zero => exact Fin.elim0 idx
            | succ m =>
                have hnull := aai_null_space_history st m
                  (fun j hj ↦ hind j (Nat.lt_succ_of_le hj)) idx.1 (Nat.lt_succ_iff.mp idx.2)
                have hneg : (J - st.B (m + 1)) *ᵥ (st.step idx.1).ofLp = 0 := by
                  have h1 : J - st.B (m + 1) = -(st.B (m + 1) - J) := by abel
                  rw [h1, Matrix.neg_mulVec, hnull, neg_zero]
                simpa [AAIState.step_def] using hneg
        | zero => simp
        | add u w _ _ hu hw => simp [Matrix.mulVec_add, hu, hw]
        | smul a u _ hu => simp [Matrix.mulVec_smul, hu]
      simpa [Matrix.toLpLin_apply] using hspan_zero _ hv
    have hrc := congr_fun hcol r
    simpa [Matrix.mulVec_single] using hrc
  rw [mul_sub, mul_one, hmul, sub_zero]

/-- **Proposition 3.1 (sharp rank upper bound replacing `\label{eq:rank_dec}`)**:
when `s_0, ..., s_{k-1}` are independent, `rank(B_k - J) ≤ n - k` and
`rank(B_k - J) ≤ rank(B_0 - J)`. -/
theorem aai_rank_le {J : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (st : AAIState n J b) (k : ℕ)
    (hind : ∀ j < k, st.step j ∉ LinearMap.range (st.P j).toEuclideanLin) :
    Matrix.rank (st.B k - J) ≤ n - k ∧ Matrix.rank (st.B k - J) ≤ Matrix.rank (st.B 0 - J) := by
  refine ⟨?_, ?_⟩
  · have hli := aai_steps_linearIndependent st k hind
    have hsub : Submodule.span ℝ (Set.range fun i : Fin k ↦ st.step i.1) ≤
        LinearMap.ker (st.B k - J).toEuclideanLin := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      change st.step i.1 ∈ LinearMap.ker (st.B k - J).toEuclideanLin
      rw [LinearMap.mem_ker]
      apply WithLp.ofLp_injective 2
      cases k with
      | zero => exact Fin.elim0 i
      | succ m =>
          have hnull := aai_null_space_history st m
            (fun j hj ↦ hind j (Nat.lt_succ_of_le hj)) i.1 (Nat.lt_succ_iff.mp i.2)
          rw [Matrix.toLpLin_apply, Matrix.sub_mulVec]
          simpa [Matrix.sub_mulVec] using hnull
    have hfin := Submodule.finrank_mono hsub
    rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_ker_toEuclideanLin] at hfin
    have hrk_le : Matrix.rank (st.B k - J) ≤ n := by
      simpa using Matrix.rank_le_card_height (st.B k - J)
    omega
  · induction k with
    | zero => exact le_rfl
    | succ m ih =>
        have ihm := ih fun j hj ↦ hind j (Nat.lt_succ_of_lt hj)
        let s := (st.step m).ofLp
        let u := (1 - st.P m) *ᵥ s
        let c := (u ⬝ᵥ s)⁻¹
        have hfac : st.B (m + 1) - J = (st.B m - J) * (1 - c • vecMulVec s u) := by
          rw [st.B_step m, ← AAIState.step_def, aaiMatrixUpdate_def]
          ext i j
          simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
            Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, s, u, c, Finset.mul_sum]
          have hsplit : st.B m i j - J i j =
              ∑ l, (st.B m i l - J i l) * (if l = j then (1 : ℝ) else 0) := by
            simp
          rw [add_sub_right_comm, hsplit]
          simp only [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun l _ ↦ ?_
          by_cases hlj : l = j <;> simp [hlj] <;> ring
        exact (hfac ▸ Matrix.rank_mul_le_left (st.B m - J) (1 - c • vecMulVec s u)).trans ihm

private lemma rank_mul_proj_eq_sub_one {E : Matrix (Fin n) (Fin n) ℝ} {s u : Fin n → ℝ}
    {c : ℝ} (hc : c * (u ⬝ᵥ s) = 1) (hu_mem : WithLp.toLp 2 u ∈ LinearMap.range Eᵀ.toEuclideanLin) :
    Matrix.rank (E * (1 - c • vecMulVec s u)) = Matrix.rank E - 1 := by
  let M : Matrix (Fin n) (Fin n) ℝ := 1 - c • vecMulVec s u
  let W := LinearMap.range Eᵀ.toEuclideanLin
  let Q := Mᵀ.toEuclideanLin
  have hrk := LinearMap.finrank_range_add_finrank_ker (Q.domRestrict W)
  have hW : Module.finrank ℝ W = Matrix.rank E := by
    rw [rank_toEuclideanLin, Matrix.rank_transpose]
  have hrange_eq :
      LinearMap.range (Q.domRestrict W) = LinearMap.range (Mᵀ * Eᵀ).toEuclideanLin := by
    ext v
    simp only [LinearMap.mem_range, LinearMap.domRestrict_apply, Subtype.exists,
      Q, W, Matrix.toLpLin_apply]
    constructor
    · rintro ⟨_, ⟨w, rfl⟩, rfl⟩
      refine ⟨w, ?_⟩
      change WithLp.toLp 2 ((Mᵀ * Eᵀ) *ᵥ w.ofLp) = WithLp.toLp 2 (Mᵀ *ᵥ (Eᵀ *ᵥ w.ofLp))
      rw [← Matrix.mulVec_mulVec]
    · rintro ⟨w, rfl⟩
      refine ⟨WithLp.toLp 2 (Eᵀ *ᵥ w.ofLp), ⟨w, rfl⟩, ?_⟩
      change WithLp.toLp 2 (Mᵀ *ᵥ (Eᵀ *ᵥ w.ofLp)) = WithLp.toLp 2 ((Mᵀ * Eᵀ) *ᵥ w.ofLp)
      rw [← Matrix.mulVec_mulVec]
  have hrange_fin : Module.finrank ℝ (LinearMap.range (Q.domRestrict W)) =
      Matrix.rank (E * M) := by
    rw [hrange_eq, rank_toEuclideanLin, ← Matrix.transpose_mul, Matrix.rank_transpose]
  have hker_eq : LinearMap.ker (Q.domRestrict W) =
      (Submodule.span ℝ {WithLp.toLp 2 u}).comap W.subtype := by
    ext ⟨v, hv⟩
    simp only [LinearMap.mem_ker, LinearMap.domRestrict_apply, Submodule.mem_comap,
      Submodule.coe_subtype, Q, Matrix.toLpLin_apply, Submodule.mem_span_singleton]
    rw [← (WithLp.ofLp_injective 2).eq_iff]
    simp only [WithLp.ofLp_zero, M, Matrix.transpose_sub, Matrix.transpose_one,
      Matrix.transpose_smul, Matrix.transpose_vecMulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Matrix.smul_mulVec, mulVec_vecMulVec_eq, smul_smul, sub_eq_zero]
    constructor
    · intro h
      refine ⟨c * (s ⬝ᵥ v.ofLp), ?_⟩
      apply WithLp.ofLp_injective 2
      simpa using h.symm
    · rintro ⟨a, ha⟩
      have ha' : a • u = v.ofLp := by simpa using congr_arg WithLp.ofLp ha
      have hdot : s ⬝ᵥ v.ofLp = a * (s ⬝ᵥ u) := by
        rw [← ha', dotProduct_smul, smul_eq_mul]
      have hsu : s ⬝ᵥ u = u ⬝ᵥ s := dotProduct_comm s u
      have hca : c * (s ⬝ᵥ v.ofLp) = a := by
        rw [hdot, hsu]
        calc c * (a * (u ⬝ᵥ s)) = a * (c * (u ⬝ᵥ s)) := by ring
          _ = a := by rw [hc, mul_one]
      rw [hca, ← ha']
  have hu_ne : WithLp.toLp 2 u ≠ 0 := by
    intro h0
    have hu0 : u = 0 := congr_arg WithLp.ofLp h0
    rw [hu0, zero_dotProduct, mul_zero] at hc
    exact zero_ne_one hc
  have hker_fin : Module.finrank ℝ (LinearMap.ker (Q.domRestrict W)) = 1 := by
    rw [hker_eq]
    have hle_rg : Submodule.span ℝ {WithLp.toLp 2 u} ≤ LinearMap.range W.subtype :=
      Submodule.span_le.mpr (Set.singleton_subset_iff.mpr ⟨⟨WithLp.toLp 2 u, hu_mem⟩, rfl⟩)
    have hmap : ((Submodule.span ℝ {WithLp.toLp 2 u}).comap W.subtype).map W.subtype =
        Submodule.span ℝ {WithLp.toLp 2 u} :=
      Submodule.map_comap_eq_of_le hle_rg
    rw [← Submodule.finrank_map_subtype_eq, hmap, finrank_span_singleton hu_ne]
  have hrkE_pos : 1 ≤ Matrix.rank E := by
    rw [← hW]
    have hW_ne : W ≠ ⊥ := by
      intro hbot
      have hu_mem' : WithLp.toLp 2 u ∈ W := hu_mem
      rw [hbot, Submodule.mem_bot] at hu_mem'
      exact hu_ne hu_mem'
    exact Nat.pos_of_ne_zero (mt Submodule.finrank_eq_zero.mp hW_ne)
  rw [hW, hrange_fin, hker_fin] at hrk
  dsimp only [M] at hrk
  omega

/-- **Proposition 3.1 (exact rank equality under range nondegeneracy)**:
when `s_0, ..., s_{k-1}` are independent and each orthogonalized step `(1 - P_i) s_i` lies in
`range (B_i - J)ᵀ`, `rank(B_k - J) = rank(B_0 - J) - k`. -/
theorem aai_rank_eq {J : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (st : AAIState n J b) (k : ℕ)
    (hind : ∀ j < k, st.step j ∉ LinearMap.range (st.P j).toEuclideanLin)
    (hrange : ∀ i < k,
      WithLp.toLp 2 ((1 - st.P i) *ᵥ (st.step i).ofLp) ∈
        LinearMap.range (st.B i - J)ᵀ.toEuclideanLin) :
    Matrix.rank (st.B k - J) = Matrix.rank (st.B 0 - J) - k := by
  induction k with
  | zero => simp
  | succ m ih =>
      have ihm := ih (fun j hj ↦ hind j (Nat.lt_succ_of_lt hj))
        (fun i hi ↦ hrange i (Nat.lt_succ_of_lt hi))
      let s := (st.step m).ofLp
      let u := (1 - st.P m) *ᵥ s
      let c := (u ⬝ᵥ s)⁻¹
      have hpos := PPerp_dot_step_pos st m (hind m (Nat.lt_succ_self m))
      have hc : c * (u ⬝ᵥ s) = 1 := inv_mul_cancel₀ hpos.ne'
      have hfac : st.B (m + 1) - J = (st.B m - J) * (1 - c • vecMulVec s u) := by
        rw [st.B_step m, ← AAIState.step_def, aaiMatrixUpdate_def]
        ext i j
        simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply,
          Matrix.one_apply, Matrix.vecMulVec_apply, smul_eq_mul, s, u, c, Finset.mul_sum]
        have hsplit : st.B m i j - J i j =
            ∑ l, (st.B m i l - J i l) * (if l = j then (1 : ℝ) else 0) := by
          simp
        rw [add_sub_right_comm, hsplit]
        simp only [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        by_cases hlj : l = j <;> simp [hlj] <;> ring
      rw [hfac, rank_mul_proj_eq_sub_one hc (hrange m (Nat.lt_succ_self m)), ihm]
      omega

/-- **Corollary of Proposition 3.1**: when `s_0, ..., s_{k-1}` are independent and `B_0 - J` is
nonsingular, `rank(B_k - J) = rank(B_0 - J) - k`. -/
theorem aai_rank_eq_of_isUnit {J : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (st : AAIState n J b) (k : ℕ)
    (hind : ∀ j < k, st.step j ∉ LinearMap.range (st.P j).toEuclideanLin)
    (hunit : IsUnit (st.B 0 - J)) :
    Matrix.rank (st.B k - J) = Matrix.rank (st.B 0 - J) - k := by
  have hrk0 : Matrix.rank (st.B 0 - J) = n := by
    rw [Matrix.rank_of_isUnit _ hunit, Fintype.card_fin]
  have hind_strong : ∀ m ≤ k,
      Matrix.rank (st.B m - J) = n - m ∧
      ∀ i < m, WithLp.toLp 2 ((1 - st.P i) *ᵥ (st.step i).ofLp) ∈
        LinearMap.range (st.B i - J)ᵀ.toEuclideanLin := by
    intro m hm
    induction m with
    | zero =>
        exact ⟨by simpa using hrk0, fun i hi ↦ (Nat.not_lt_zero i hi).elim⟩
    | succ r ihr =>
        obtain ⟨hrk_r, hrg_r⟩ := ihr (Nat.le_of_succ_le hm)
        have hspan_eq : Submodule.span ℝ (Set.range fun j : Fin r ↦ st.step j.1) =
            LinearMap.ker (st.B r - J).toEuclideanLin := by
          apply Submodule.eq_of_le_of_finrank_eq
          · rw [Submodule.span_le]
            rintro _ ⟨j, rfl⟩
            change st.step j.1 ∈ LinearMap.ker (st.B r - J).toEuclideanLin
            rw [LinearMap.mem_ker]
            apply WithLp.ofLp_injective 2
            cases r with
            | zero => exact Fin.elim0 j
            | succ p =>
                have hnull := aai_null_space_history st p
                  (fun l hl ↦ hind l (by omega)) j.1 (Nat.lt_succ_iff.mp j.2)
                rw [Matrix.toLpLin_apply, Matrix.sub_mulVec]
                simpa [Matrix.sub_mulVec] using hnull
          · have hli := aai_steps_linearIndependent st r fun l hl ↦ hind l (by omega)
            rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_ker_toEuclideanLin, hrk_r]
            have hle_n : r ≤ n := by
              have hcard := hli.fintype_card_le_finrank
              rw [Fintype.card_fin, finrank_euclideanSpace, Fintype.card_fin] at hcard
              exact hcard
            omega
        have hu_r : WithLp.toLp 2 ((1 - st.P r) *ᵥ (st.step r).ofLp) ∈
            LinearMap.range (st.B r - J)ᵀ.toEuclideanLin := by
          let u := WithLp.toLp 2 ((1 - st.P r) *ᵥ (st.step r).ofLp)
          let W := LinearMap.range (st.B r - J)ᵀ.toEuclideanLin
          have horth : u ∈ Wᗮᗮ := by
            rw [Submodule.mem_orthogonal]
            intro z hz
            have hz_ker : z ∈ LinearMap.ker (st.B r - J).toEuclideanLin := by
              rw [LinearMap.mem_ker]
              apply WithLp.ofLp_injective 2
              ext idx
              have h0 := hz (WithLp.toLp 2 ((st.B r - J)ᵀ *ᵥ Pi.single idx 1))
                ⟨WithLp.toLp 2 (Pi.single idx 1), rfl⟩
              simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
                Matrix.dotProduct_mulVec, Matrix.vecMul_transpose] at h0
              have h0' : ((st.B r - J) *ᵥ z.ofLp) idx = 0 := by
                simpa [dotProduct, Pi.single_apply] using h0
              rw [Matrix.toLpLin_apply, Matrix.sub_mulVec]
              simpa [Matrix.sub_mulVec] using h0'
            rw [← hspan_eq] at hz_ker
            have hz_P : z ∈ LinearMap.range (st.P r).toEuclideanLin := by
              rw [st.P_range r]
              have hset : (Set.range fun j : Fin r ↦ st.x (j.1 + 1) - st.x j.1) =
                  (Set.range fun j : Fin r ↦ st.step j.1) := by
                ext v; simp [AAIState.step_def]
              rw [hset]
              exact hz_ker
            have hz_fix := (mem_range_P_iff st r z).mp hz_P
            simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, u]
            rw [PPerp_mulVec_dotProduct, Matrix.sub_mulVec, Matrix.one_mulVec, hz_fix,
              sub_self, dotProduct_zero]
          rwa [Submodule.orthogonal_orthogonal] at horth
        have hrg_succ : ∀ i < r + 1,
            WithLp.toLp 2 ((1 - st.P i) *ᵥ (st.step i).ofLp) ∈
              LinearMap.range (st.B i - J)ᵀ.toEuclideanLin := by
          intro i hi
          rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hir | rfl
          · exact hrg_r i hir
          · exact hu_r
        have hrk_succ : Matrix.rank (st.B (r + 1) - J) = n - (r + 1) := by
          rw [aai_rank_eq st (r + 1) (fun j hj ↦ hind j (by omega)) hrg_succ, hrk0]
        exact ⟨hrk_succ, hrg_succ⟩
  rw [hrk0]
  exact (hind_strong k le_rfl).1

private def ceB₀ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
private def ceB₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 2], ![0, 1]]
private def ceB₀Inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![0, 1]]
private def ceB₁Inv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![2, -1], ![0, 1]]
private def ceP₁ : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 2, 1 / 2], ![1 / 2, 1 / 2]]

private def ceXSeq : ℕ → EuclideanSpace ℝ (Fin 2)
  | 0 => WithLp.toLp 2 ![-2, -1]
  | 1 => WithLp.toLp 2 ![-1, 0]
  | 2 => WithLp.toLp 2 ![1, 0]
  | _ + 3 => 0

private def ceBSeq : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => ceB₀
  | 1 => ceB₁
  | _ + 2 => 1

private def cePSeq : ℕ → Matrix (Fin 2) (Fin 2) ℝ
  | 0 => 0
  | 1 => ceP₁
  | _ + 2 => 1

private lemma ceB₀_mul : ceB₀ * ceB₀Inv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [ceB₀, ceB₀Inv, Matrix.mul_apply, Fin.sum_univ_two]

private lemma ceB₀_mul' : ceB₀Inv * ceB₀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [ceB₀, ceB₀Inv, Matrix.mul_apply, Fin.sum_univ_two]

private lemma ceB₁_mul : ceB₁ * ceB₁Inv = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [ceB₁, ceB₁Inv, Matrix.mul_apply, Fin.sum_univ_two]

private lemma ceB₁_mul' : ceB₁Inv * ceB₁ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [ceB₁, ceB₁Inv, Matrix.mul_apply, Fin.sum_univ_two]

private lemma ceP0_range : LinearMap.range (cePSeq 0).toEuclideanLin = ⊥ := by
  ext v; simp [cePSeq]

private lemma ceP1_range : LinearMap.range (cePSeq 1).toEuclideanLin =
    Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 1]} := by
  ext v
  simp only [cePSeq, LinearMap.mem_range, Matrix.toLpLin_apply, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨w, rfl⟩
    refine ⟨(w.ofLp 0 + w.ofLp 1) / 2, ?_⟩
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;>
      simp [ceP₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring
  · rintro ⟨c, rfl⟩
    refine ⟨WithLp.toLp 2 ![c, c], ?_⟩
    apply WithLp.ofLp_injective 2
    ext i; fin_cases i <;>
      simp [ceP₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two] <;> ring

private lemma ce_rank_firstRow (a b : ℝ) (hb : b ≠ 0) :
    Matrix.rank (Matrix.of ![![a, b], ![0, 0]]) = 1 := by
  rw [← rank_toEuclideanLin]
  have hrange : LinearMap.range (Matrix.of ![![a, b], ![0, 0]]).toEuclideanLin =
      Submodule.span ℝ {WithLp.toLp 2 ![(1 : ℝ), 0]} := by
    ext v
    simp only [LinearMap.mem_range, Matrix.toLpLin_apply, Submodule.mem_span_singleton]
    constructor
    · rintro ⟨w, rfl⟩
      refine ⟨a * w.ofLp 0 + b * w.ofLp 1, ?_⟩
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · rintro ⟨c, rfl⟩
      refine ⟨WithLp.toLp 2 ![0, c / b], ?_⟩
      apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;>
        simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, mul_div_cancel₀ _ hb]
  rw [hrange, finrank_span_singleton]
  intro h0
  have h00 := congr_fun (congr_arg WithLp.ofLp h0) 0
  simp at h00

private def ceState : AAIState 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0 where
  x := ceXSeq
  B := ceBSeq
  P := cePSeq
  P_symm k := by
    rcases k with _ | _ | r <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [cePSeq, ceP₁]
  P_idem k := by
    rcases k with _ | _ | r <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [cePSeq, ceP₁, Matrix.mul_apply, Fin.sum_univ_two]
  P_range k := by
    rcases k with _ | _ | m
    · rw [ceP0_range]
      symm
      exact Submodule.span_eq_bot.mpr fun _ ⟨i, _⟩ ↦ Fin.elim0 i
    · change LinearMap.range (cePSeq 1).toEuclideanLin = _
      rw [ceP1_range]
      apply le_antisymm
      · rw [Submodule.span_le, Set.singleton_subset_iff]
        have h0eq : ceXSeq (0 + 1) - ceXSeq 0 = WithLp.toLp 2 ![(1 : ℝ), 1] := by
          apply WithLp.ofLp_injective 2
          ext i; fin_cases i <;> norm_num [ceXSeq]
        exact Submodule.subset_span ⟨⟨0, Nat.zero_lt_one⟩, h0eq⟩
      · rw [Submodule.span_le]
        rintro _ ⟨⟨i, hi⟩, rfl⟩
        have hi0 : i = 0 := Nat.lt_one_iff.mp hi
        subst hi0
        have h0eq : ceXSeq (0 + 1) - ceXSeq 0 = WithLp.toLp 2 ![(1 : ℝ), 1] := by
          apply WithLp.ofLp_injective 2
          ext j; fin_cases j <;> norm_num [ceXSeq]
        dsimp only
        rw [h0eq]
        exact Submodule.subset_span rfl
    · have hPtop : LinearMap.range (cePSeq (m + 2)).toEuclideanLin = ⊤ := by
        ext v; simp [cePSeq]
      rw [hPtop]
      symm
      rw [eq_top_iff]
      intro v _
      have hs0_mem : WithLp.toLp 2 ![(1 : ℝ), 1] ∈
          Submodule.span ℝ (Set.range fun i : Fin (m + 2) ↦ ceXSeq (i.1 + 1) - ceXSeq i.1) := by
        refine Submodule.subset_span ⟨⟨0, by omega⟩, ?_⟩
        apply WithLp.ofLp_injective 2
        ext i; fin_cases i <;> norm_num [ceXSeq]
      have hs1_mem : WithLp.toLp 2 ![(2 : ℝ), 0] ∈
          Submodule.span ℝ (Set.range fun i : Fin (m + 2) ↦ ceXSeq (i.1 + 1) - ceXSeq i.1) := by
        refine Submodule.subset_span ⟨⟨1, by omega⟩, ?_⟩
        apply WithLp.ofLp_injective 2
        ext i; fin_cases i <;> norm_num [ceXSeq]
      have hv_eq : v = v.ofLp 1 • WithLp.toLp 2 ![(1 : ℝ), 1] +
          ((v.ofLp 0 - v.ofLp 1) / 2) • WithLp.toLp 2 ![(2 : ℝ), 0] := by
        apply WithLp.ofLp_injective 2
        ext i; fin_cases i <;> simp
      rw [hv_eq]
      exact Submodule.add_mem _ (Submodule.smul_mem _ _ hs0_mem)
        (Submodule.smul_mem _ _ hs1_mem)
  x_step k := by
    have hB₀_inv : ceB₀⁻¹ = ceB₀Inv := Matrix.inv_eq_right_inv ceB₀_mul
    have hB₁_inv : ceB₁⁻¹ = ceB₁Inv := Matrix.inv_eq_right_inv ceB₁_mul
    rcases k with _ | _ | _ | m
    · apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;>
        norm_num [ceXSeq, ceBSeq, hB₀_inv, ceB₀Inv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;>
        norm_num [ceXSeq, ceBSeq, hB₁_inv, ceB₁Inv, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;>
        norm_num [ceXSeq, ceBSeq, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    · apply WithLp.ofLp_injective 2
      ext i; fin_cases i <;> simp [ceXSeq]
  B_step k := by
    rcases k with _ | _ | m <;> rw [aaiMatrixUpdate_def]
    · ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [ceBSeq, cePSeq, ceXSeq, ceB₀, ceB₁, Matrix.mulVec, dotProduct,
          Matrix.vecMulVec_apply, Matrix.mul_apply, Fin.sum_univ_two]
    · have hs₁ : (ceXSeq 2 - ceXSeq 1).ofLp = ![2, 0] := by
        ext i; fin_cases i <;> norm_num [ceXSeq]
      have hu₁ : (1 - cePSeq 1) *ᵥ ![2, 0] = ![1, -1] := by
        ext i; fin_cases i <;> norm_num [cePSeq, ceP₁, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
      rw [hs₁, hu₁]
      ext i j; fin_cases i <;> fin_cases j <;>
        norm_num [ceBSeq, ceB₁, Matrix.sub_apply, Matrix.one_apply,
          Matrix.vecMulVec_apply, Matrix.mul_apply, dotProduct, Fin.sum_univ_two]
    · simp [ceBSeq, cePSeq]

/-- **Counterexample to unconditioned `\label{eq:rank_dec}`**: for `n = 2`, `J = 1`,
`B_0 = !![1, 1; 0, 1]`, `b = 0`, and `x_0 = !₂[-2, -1]`, both `s_0 = !₂[1, 1]` and
`s_1 = !₂[2, 0]` are linearly independent (`s_j ∉ range P_j` for `j ≤ 1`) and every `B_m` is
invertible, yet `rank(B_1 - J) = 1 ≠ rank(B_0 - J) - 1`. -/
theorem aai_rank_dec_counterexample :
    ∃ (st : AAIState 2 (1 : Matrix (Fin 2) (Fin 2) ℝ) 0),
      st.B 0 = Matrix.of ![![(1 : ℝ), 1], ![0, 1]] ∧
      st.x 0 = WithLp.toLp 2 ![-2, -1] ∧
      (∀ m, IsUnit (st.B m)) ∧
      (∀ j ≤ 1, st.step j ∉ LinearMap.range (st.P j).toEuclideanLin) ∧
      Matrix.rank (st.B 1 - (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 ∧
      Matrix.rank (st.B 1 - (1 : Matrix (Fin 2) (Fin 2) ℝ)) ≠
        Matrix.rank (st.B 0 - (1 : Matrix (Fin 2) (Fin 2) ℝ)) - 1 := by
  have hunit_all : ∀ m, IsUnit (ceState.B m) := by
    intro m
    rcases m with _ | _ | _
    · exact ⟨⟨ceB₀, ceB₀Inv, ceB₀_mul, ceB₀_mul'⟩, rfl⟩
    · exact ⟨⟨ceB₁, ceB₁Inv, ceB₁_mul, ceB₁_mul'⟩, rfl⟩
    · exact isUnit_one
  have hind_1 : ∀ j ≤ 1, ceState.step j ∉ LinearMap.range (ceState.P j).toEuclideanLin := by
    intro j hj
    rcases j with _ | _ | r
    · change ceState.step 0 ∉ LinearMap.range (cePSeq 0).toEuclideanLin
      rw [ceP0_range, Submodule.mem_bot]
      intro h0
      have h00 := congr_fun (congr_arg WithLp.ofLp h0) 0
      norm_num [AAIState.step_def, ceState, ceXSeq] at h00
    · change ceState.step 1 ∉ LinearMap.range (cePSeq 1).toEuclideanLin
      rw [ceP1_range, Submodule.mem_span_singleton]
      rintro ⟨a, ha⟩
      have h0 := congr_fun (congr_arg WithLp.ofLp ha) 0
      have h1 := congr_fun (congr_arg WithLp.ofLp ha) 1
      norm_num [AAIState.step_def, ceState, ceXSeq] at h0 h1
      linarith
    · omega
  have hrk0 : Matrix.rank (ceState.B 0 - (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
    have hE0 : ceState.B 0 - (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![![(0 : ℝ), 1], ![0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [ceState, ceBSeq, ceB₀]
    rw [hE0]
    exact ce_rank_firstRow 0 1 one_ne_zero
  have hrk1 : Matrix.rank (ceState.B 1 - (1 : Matrix (Fin 2) (Fin 2) ℝ)) = 1 := by
    have hE1 : ceState.B 1 - (1 : Matrix (Fin 2) (Fin 2) ℝ) =
        Matrix.of ![![(-1 / 2 : ℝ), 1 / 2], ![0, 0]] := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [ceState, ceBSeq, ceB₁]
    rw [hE1]
    exact ce_rank_firstRow (-1 / 2) (1 / 2) (by norm_num)
  refine ⟨ceState, rfl, rfl, hunit_all, hind_1, hrk1, ?_⟩
  rw [hrk1, hrk0]
  decide

end Proposition31

/-! ### 2. Theorem 3.2 (`\label{thm:main_1}`) -/

section Theorem32

variable {n : ℕ}

/-- Linear independence of `s_0, ..., s_k` implies `k < n`. -/
theorem aai_step_indep_lt_dim {J : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (st : AAIState n J b) (k : ℕ)
    (hind : ∀ j ≤ k, st.step j ∉ LinearMap.range (st.P j).toEuclideanLin) :
    k < n := by
  have hli := aai_steps_linearIndependent st (k + 1)
    fun j hj ↦ hind j (Nat.lt_succ_iff.mp hj)
  have hcard := hli.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace, Fintype.card_fin] at hcard
  omega

private lemma aai_frobenius_step_sub {J : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} (st : AAIState n J b) (k : ℕ)
    (hind : ∀ j ≤ k, st.step j ∉ LinearMap.range (st.P j).toEuclideanLin) :
    let E := J - st.B k
    let u := (1 - st.P k) *ᵥ (st.step k).ofLp
    frobeniusNorm (J - st.B (k + 1)) ^ 2 =
      frobeniusNorm E ^ 2 - (u ⬝ᵥ ((Eᵀ * E) *ᵥ u)) / (u ⬝ᵥ u) := by
  intro E u
  let s := (st.step k).ofLp
  let c := (u ⬝ᵥ u)⁻¹
  have hdot_eq : ((1 - st.P k) *ᵥ s) ⬝ᵥ s = u ⬝ᵥ u := PPerp_dot_self st k s
  have hpos : 0 < u ⬝ᵥ u := by
    rw [← hdot_eq]
    exact PPerp_dot_step_pos st k (hind k le_rfl)
  have hc : c * (u ⬝ᵥ u) = 1 := inv_mul_cancel₀ hpos.ne'
  have hperp : E * (1 - st.P k) = E :=
    aai_perp_right st k fun j hj ↦ hind j (Nat.le_of_lt hj)
  have hEs : E *ᵥ s = E *ᵥ u := by
    calc E *ᵥ s = (E * (1 - st.P k)) *ᵥ s := by rw [hperp]
      _ = E *ᵥ u := by rw [← Matrix.mulVec_mulVec]
  let Δ := c • (E * vecMulVec s u)
  have hE_next : J - st.B (k + 1) = E - Δ := by
    rw [st.B_step k, ← AAIState.step_def, aaiMatrixUpdate_def, hdot_eq, ← sub_sub]
  rw [hE_next, frobeniusNorm_sq_eq_trace_transpose_mul, frobeniusNorm_sq_eq_trace_transpose_mul]
  have hquad : (E - Δ)ᵀ * (E - Δ) = Eᵀ * E - Eᵀ * Δ - Δᵀ * E + Δᵀ * Δ := by
    simp only [Matrix.transpose_sub, sub_mul, mul_sub]; abel
  rw [hquad, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub]
  have htr1 : (Eᵀ * Δ).trace = c * (u ⬝ᵥ ((Eᵀ * E) *ᵥ u)) := by
    simp only [Δ, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, ← Matrix.mul_assoc,
      trace_mul_vecMulVec]
    rw [← Matrix.mulVec_mulVec, hEs, Matrix.mulVec_mulVec]
  have htr2 : (Δᵀ * E).trace = c * (u ⬝ᵥ ((Eᵀ * E) *ᵥ u)) := by
    have htr_symm : (Δᵀ * E).trace = (Eᵀ * Δ).trace := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose]
    rw [htr_symm, htr1]
  have htr3 : (Δᵀ * Δ).trace = c * (u ⬝ᵥ ((Eᵀ * E) *ᵥ u)) := by
    have hΔt : Δᵀ * Δ = (c * c) • (vecMulVec u s * (Eᵀ * E) * vecMulVec s u) := by
      simp only [Δ, Matrix.transpose_smul, Matrix.transpose_mul, Matrix.transpose_vecMulVec,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
    rw [hΔt, Matrix.trace_smul, smul_eq_mul, trace_vecMulVec_mul_vecMulVec,
      dotProduct_transpose_mul_self, hEs, ← dotProduct_transpose_mul_self]
    calc c * c * ((u ⬝ᵥ ((Eᵀ * E) *ᵥ u)) * (u ⬝ᵥ u))
        = (c * (u ⬝ᵥ u)) * (c * (u ⬝ᵥ ((Eᵀ * E) *ᵥ u))) := by ring
      _ = c * (u ⬝ᵥ ((Eᵀ * E) *ᵥ u)) := by rw [hc, one_mul]
  rw [htr1, htr2, htr3, div_eq_inv_mul]
  ring

private lemma aai_rayleigh_ge_eigenvalue {J : Matrix (Fin n) (Fin n) ℝ}
    {b : EuclideanSpace ℝ (Fin n)} (st : AAIState n J b) (k : ℕ)
    (hind : ∀ j ≤ k, st.step j ∉ LinearMap.range (st.P j).toEuclideanLin)
    (hk : k < n) (hpsd : ((J - st.B k)ᵀ * (J - st.B k)).PosSemidef) :
    let E := J - st.B k
    let u := (1 - st.P k) *ᵥ (st.step k).ofLp
    psdEigenvalue hpsd ⟨n - k - 1, by omega⟩ * (u ⬝ᵥ u) ≤ u ⬝ᵥ ((Eᵀ * E) *ᵥ u) := by
  intro E u
  let H := Eᵀ * E
  have hrkE : Matrix.rank E ≤ n - k := by
    have hneg : E = -(st.B k - J) := by ext i j; simp [E]
    rw [hneg, rank_neg_eq]
    exact (aai_rank_le st k fun j hj ↦ hind j (Nat.le_of_lt hj)).1
  have hrkH : Matrix.rank H ≤ n - k :=
    (Matrix.rank_mul_le_right Eᵀ E).trans hrkE
  rcases Nat.lt_or_eq_of_le hrkH with hlt | heq
  · have hrkH_le : Matrix.rank H ≤ n - k - 1 := Nat.le_pred_of_lt hlt
    have hlam0 : psdEigenvalue hpsd ⟨n - k - 1, by omega⟩ = 0 :=
      psdEigenvalue_eq_zero_of_rank_le hpsd hrkH_le ⟨n - k - 1, by omega⟩ le_rfl
    rw [hlam0, zero_mul]
    have hnonneg : 0 ≤ (E *ᵥ u) ⬝ᵥ (E *ᵥ u) :=
      Finset.sum_nonneg fun i _ ↦ mul_self_nonneg _
    simpa [H, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose,
      dotProduct_comm] using hnonneg
  · let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))
    let idx (i : Fin n) : Fin (Fintype.card (Fin n)) := i.cast (Fintype.card_fin n).symm
    let v (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
      Matrix.IsHermitian.eigenvectorBasis hpsd.isHermitian (e (idx i))
    have heig (i : Fin n) : H.toEuclideanLin (v i) = psdEigenvalue hpsd i • v i := by
      apply WithLp.ofLp_injective 2
      have hmv := Matrix.IsHermitian.mulVec_eigenvectorBasis hpsd.isHermitian (e (idx i))
      change H *ᵥ (v i).ofLp = hpsd.isHermitian.eigenvalues (e (idx i)) • (v i).ofLp at hmv
      rw [psdEigenvalue_eq_eigenvalues hpsd i] at hmv
      simpa [Matrix.toLpLin_apply] using hmv
    have hker_eq : Submodule.span ℝ (Set.range fun j : Fin k ↦ st.step j.1) =
        LinearMap.ker H.toEuclideanLin := by
      apply Submodule.eq_of_le_of_finrank_eq
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        change st.step j.1 ∈ LinearMap.ker H.toEuclideanLin
        rw [LinearMap.mem_ker]
        apply WithLp.ofLp_injective 2
        cases k with
        | zero => exact Fin.elim0 j
        | succ m =>
            have hnull := aai_null_space_history st m
              (fun l hl ↦ hind l (by omega)) j.1 (Nat.lt_succ_iff.mp j.2)
            have hEnull : E *ᵥ (st.step j.1).ofLp = 0 := by
              have hneg : E = -(st.B (m + 1) - J) := by ext i j; simp [E]
              rw [hneg, Matrix.neg_mulVec, hnull, neg_zero]
            simp [H, Matrix.toLpLin_apply, hEnull]
      · have hli := aai_steps_linearIndependent st k fun l hl ↦ hind l (Nat.le_of_lt hl)
        rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_ker_toEuclideanLin, heq]
        omega
    let w : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 u
    have horth_span : ∀ z ∈ Submodule.span ℝ (Set.range fun j : Fin k ↦ st.step j.1),
        inner ℝ z w = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem x hx =>
          rcases hx with ⟨j, rfl⟩
          simp only [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, w, u]
          rw [PPerp_mulVec_dotProduct, PPerp_mulVec_step_eq_zero_of_lt st j.2, dotProduct_zero]
      | zero => simp
      | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
      | smul a x _ hx => rw [inner_smul_left, hx, mul_zero]
    have htail_zero : ∀ i : Fin n, n - k ≤ i.1 → inner ℝ (v i) w = 0 := by
      intro i hi
      have hvi_ker : v i ∈ LinearMap.ker H.toEuclideanLin := by
        rw [LinearMap.mem_ker, heig i, psdEigenvalue_eq_zero_of_rank_le hpsd heq.le i hi,
          zero_smul]
      rw [← hker_eq] at hvi_ker
      exact horth_span (v i) hvi_ker
    let e' : Fin n ≃ Fin n := (finCongr (Fintype.card_fin n)).symm.trans e
    have hrepr : ∑ i : Fin n, inner ℝ (v i) w • v i = w := by
      have hsum0 : ∑ i : Fin n, inner ℝ (v i) w • v i =
          ∑ i : Fin n,
            inner ℝ (Matrix.IsHermitian.eigenvectorBasis hpsd.isHermitian (e' i)) w •
              Matrix.IsHermitian.eigenvectorBasis hpsd.isHermitian (e' i) := rfl
      have hsum1 : ∑ i : Fin n, inner ℝ (v i) w • v i =
          ∑ m : Fin n,
            ((Matrix.IsHermitian.eigenvectorBasis hpsd.isHermitian).repr w).ofLp m •
              Matrix.IsHermitian.eigenvectorBasis hpsd.isHermitian m := by
        rw [hsum0, e'.sum_comp (fun m ↦
          inner ℝ (Matrix.IsHermitian.eigenvectorBasis hpsd.isHermitian m) w •
            Matrix.IsHermitian.eigenvectorBasis hpsd.isHermitian m)]
        refine Finset.sum_congr rfl fun m _ ↦ ?_
        rw [OrthonormalBasis.repr_apply_apply]
      exact hsum1.trans ((Matrix.IsHermitian.eigenvectorBasis hpsd.isHermitian).sum_repr w)
    have hnorm_sq : u ⬝ᵥ u = ∑ i : Fin n, (inner ℝ (v i) w) ^ 2 := by
      have hww : u ⬝ᵥ u = inner ℝ w w := by
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp [w]
      calc u ⬝ᵥ u = inner ℝ w w := hww
        _ = inner ℝ (∑ i : Fin n, inner ℝ (v i) w • v i) w := by rw [hrepr]
        _ = ∑ i : Fin n, (inner ℝ (v i) w) ^ 2 := by
            rw [sum_inner]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [inner_smul_left, starRingEnd_apply, star_trivial, ← hrepr, inner_sum]
            have hsum_i : ∑ j : Fin n, inner ℝ (v i) (inner ℝ (v j) w • v j) = inner ℝ (v i) w := by
              rw [Finset.sum_eq_single i]
              · rw [inner_smul_right, real_inner_self_eq_norm_sq,
                  (Matrix.IsHermitian.eigenvectorBasis hpsd.isHermitian).norm_eq_one,
                  one_pow, mul_one]
              · intro j _ hji
                have hne' : e (idx i) ≠ e (idx j) := by
                  intro heq'
                  have hid : idx i = idx j := e.injective heq'
                  exact hji ((Fin.cast_inj _).mp hid).symm
                rw [inner_smul_right,
                  (Matrix.IsHermitian.eigenvectorBasis hpsd.isHermitian).orthonormal.2 hne',
                  mul_zero]
              · intro hi; exact (hi (Finset.mem_univ i)).elim
            rw [hsum_i, sq]
    have hquad_exp : u ⬝ᵥ (H *ᵥ u) = ∑ i : Fin n, psdEigenvalue hpsd i * (inner ℝ (v i) w) ^ 2 := by
      calc u ⬝ᵥ (H *ᵥ u) = inner ℝ w (H.toEuclideanLin w) := by
            simp [EuclideanSpace.inner_eq_star_dotProduct, w, Matrix.toLpLin_apply, dotProduct_comm]
        _ = inner ℝ w (H.toEuclideanLin (∑ i : Fin n, inner ℝ (v i) w • v i)) := by rw [hrepr]
        _ = ∑ i : Fin n, psdEigenvalue hpsd i * (inner ℝ (v i) w) ^ 2 := by
            rw [map_sum, inner_sum]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, heig i, smul_smul, inner_smul_right, real_inner_comm w (v i)]
            ring
    rw [hnorm_sq, hquad_exp, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    by_cases hik : i.1 < n - k
    · have hle : i ≤ ⟨n - k - 1, by omega⟩ := Fin.mk_le_mk.mpr (by omega)
      exact mul_le_mul_of_nonneg_right (psdEigenvalue_antitone hpsd hle) (sq_nonneg _)
    · rw [htail_zero i (by omega), sq, mul_zero, mul_zero, mul_zero]

/-- **Theorem 3.2 (`\label{thm:main_1}`, `\label{eq:B_dec}`)**: if `s_0, ..., s_k` are linearly
independent, then
`‖J - B_{k+1}‖_F² ≤ (1 - λ_{n-k}((J - B_k)ᵀ (J - B_k)) / ∑_{i=1}^{n-k} λ_i(...)) ‖J - B_k‖_F²`. -/
theorem aai_frobenius_decay {J : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (st : AAIState n J b) (k : ℕ)
    (hind : ∀ j ≤ k, st.step j ∉ LinearMap.range (st.P j).toEuclideanLin) :
    let hk : k < n := aai_step_indep_lt_dim st k hind
    let hpsd := Matrix.posSemidef_transpose_mul_self (J - st.B k)
    let hlt : n - k - 1 < n :=
      lt_of_lt_of_le (Nat.sub_lt (Nat.sub_pos_of_lt hk) Nat.zero_lt_one) (Nat.sub_le n k)
    frobeniusNorm (J - st.B (k + 1)) ^ 2 ≤
      (1 - psdEigenvalue hpsd ⟨n - k - 1, hlt⟩ /
        ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < n - k), psdEigenvalue hpsd i) *
        frobeniusNorm (J - st.B k) ^ 2 := by
  intro hk hpsd hlt
  let E := J - st.B k
  let H := Eᵀ * E
  let u := (1 - st.P k) *ᵥ (st.step k).ofLp
  let S := ∑ i ∈ Finset.univ.filter (fun i : Fin n ↦ i.1 < n - k), psdEigenvalue hpsd i
  let L := psdEigenvalue hpsd ⟨n - k - 1, hlt⟩
  have hrkE : Matrix.rank E ≤ n - k := by
    have hneg : E = -(st.B k - J) := by ext i j; simp [E]
    rw [hneg, rank_neg_eq]
    exact (aai_rank_le st k fun j hj ↦ hind j (Nat.le_of_lt hj)).1
  have hrkH : Matrix.rank H ≤ n - k := (Matrix.rank_mul_le_right Eᵀ E).trans hrkE
  have hfrob_eq_S : frobeniusNorm E ^ 2 = S := by
    rw [frobeniusNorm_sq_eq_trace_transpose_mul, trace_eq_sum_psdEigenvalue hpsd]
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
    exact psdEigenvalue_eq_zero_of_rank_le hpsd hrkH i hi
  have hstep_sub := aai_frobenius_step_sub st k hind
  have hpos_uu : 0 < u ⬝ᵥ u := by
    have hdot_eq : ((1 - st.P k) *ᵥ (st.step k).ofLp) ⬝ᵥ (st.step k).ofLp = u ⬝ᵥ u :=
      PPerp_dot_self st k (st.step k).ofLp
    rw [← hdot_eq]
    exact PPerp_dot_step_pos st k (hind k le_rfl)
  have hray : L ≤ (u ⬝ᵥ (H *ᵥ u)) / (u ⬝ᵥ u) :=
    (le_div_iff₀ hpos_uu).mpr (aai_rayleigh_ge_eigenvalue st k hind hk hpsd)
  have hS_nonneg : 0 ≤ S :=
    Finset.sum_nonneg fun i _ ↦ psdEigenvalue_nonneg hpsd i
  rcases eq_or_lt_of_le hS_nonneg with hS0 | hSpos
  · have hE0 : frobeniusNorm E ^ 2 = 0 := hfrob_eq_S.trans hS0.symm
    have hray_nonneg : 0 ≤ (u ⬝ᵥ (H *ᵥ u)) / (u ⬝ᵥ u) :=
      le_trans (psdEigenvalue_nonneg hpsd _) hray
    have hnext_le : frobeniusNorm (J - st.B (k + 1)) ^ 2 ≤ 0 := by
      linarith [hstep_sub]
    have hnext_nonneg : 0 ≤ frobeniusNorm (J - st.B (k + 1)) ^ 2 := sq_nonneg _
    have hnext0 : frobeniusNorm (J - st.B (k + 1)) ^ 2 = 0 := le_antisymm hnext_le hnext_nonneg
    dsimp only [E] at hE0
    rw [hnext0, hE0, mul_zero]
  · have hdiv : (L / S) * S = L := div_mul_cancel₀ L hSpos.ne'
    dsimp only [E, H, u] at hstep_sub hfrob_eq_S hray
    rw [hstep_sub, hfrob_eq_S]
    calc S - (u ⬝ᵥ (H *ᵥ u)) / (u ⬝ᵥ u)
        ≤ S - L := by linarith
      _ = S - (L / S) * S := by rw [hdiv]
      _ = (1 - L / S) * S := by ring

/-- **Theorem 3.2 (`\label{thm:main_1}`, finite termination)**: if `s_0, ..., s_{k*-1}` are
independent, `s_{k*} ∈ span {s_0, ..., s_{k*-1}}`, and `B_{k*}` is nonsingular, then
`J x_{k*+1} - b = 0`. -/
theorem aai_finite_termination {J : Matrix (Fin n) (Fin n) ℝ} {b : EuclideanSpace ℝ (Fin n)}
    (st : AAIState n J b) (kStar : ℕ)
    (hind : ∀ j < kStar, st.step j ∉ LinearMap.range (st.P j).toEuclideanLin)
    (hdep : st.step kStar ∈ LinearMap.range (st.P kStar).toEuclideanLin)
    (hunit : IsUnit (st.B kStar)) :
    J *ᵥ (st.x (kStar + 1)).ofLp - b.ofLp = 0 := by
  have hnull_kStar : (st.B kStar - J) *ᵥ (st.step kStar).ofLp = 0 := by
    rw [st.P_range kStar] at hdep
    cases kStar with
    | zero =>
        have hbot : Submodule.span ℝ
            (Set.range fun i : Fin 0 ↦ st.x (i.1 + 1) - st.x i.1) = ⊥ :=
          Submodule.span_eq_bot.mpr fun _ ⟨i, _⟩ ↦ Fin.elim0 i
        rw [hbot, Submodule.mem_bot] at hdep
        simp [hdep]
    | succ m =>
        have hspan_zero : ∀ v ∈ Submodule.span ℝ
            (Set.range fun i : Fin (m + 1) ↦ st.x (i.1 + 1) - st.x i.1),
            (st.B (m + 1) - J) *ᵥ v.ofLp = 0 := by
          intro v hv
          induction hv using Submodule.span_induction with
          | mem u hu =>
              rcases hu with ⟨idx, rfl⟩
              have hnull := aai_null_space_history st m
                (fun j hj ↦ hind j (Nat.lt_succ_of_le hj)) idx.1 (Nat.lt_succ_iff.mp idx.2)
              simpa [AAIState.step_def] using hnull
          | zero => simp
          | add u w _ _ hu hw => simp [Matrix.mulVec_add, hu, hw]
          | smul a u _ hu => simp [Matrix.mulVec_smul, hu]
        exact hspan_zero _ hdep
  have hBeqJ : st.B kStar *ᵥ (st.step kStar).ofLp = J *ᵥ (st.step kStar).ofLp := by
    rw [Matrix.sub_mulVec, sub_eq_zero] at hnull_kStar
    exact hnull_kStar
  have hstep_eq : (st.step kStar).ofLp =
      -((st.B kStar)⁻¹ *ᵥ (J *ᵥ (st.x kStar).ofLp - b.ofLp)) := by
    rw [AAIState.step_def, st.x_step kStar]
    simp [sub_eq_add_neg]
  have hBstep : st.B kStar *ᵥ (st.step kStar).ofLp = -(J *ᵥ (st.x kStar).ofLp - b.ofLp) := by
    rw [hstep_eq, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.one_mulVec]
  have hx_next : (st.x (kStar + 1)).ofLp = (st.x kStar).ofLp + (st.step kStar).ofLp := by
    rw [AAIState.step_def]
    simp
  rw [hx_next, Matrix.mulVec_add, ← hBeqJ, hBstep]
  abel

end Theorem32

end Papers.arxiv_2403_16734
