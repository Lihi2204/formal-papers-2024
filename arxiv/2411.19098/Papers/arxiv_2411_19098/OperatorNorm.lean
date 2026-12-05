module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Li, Owen Li, "A Simple and Fast
   Algorithm for Fair Cuts", arXiv:2411.19098, https://arxiv.org/abs/2411.19098. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_19098.Defs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Operator Norm and Sparsity Bounds (`arXiv:2411.19098`, Section 3)

Formalization of Lemma 9 (`lem:operator-norm`, `main.tex:262-282`), its residual-graph scaling
corollaries (`main.tex:345-347`), and the matrix sparsity bound `nnz(R D_{G'} C_{G'}) ≤ 2 s m`
(`main.tex:342-343`).

## Main results

- `linftyOpNorm_le_iff_forall_mulVec`: induced `ℓ_∞ → ℓ_∞` characterization of `linftyOpNorm`.
- `operator_norm_bidirected_le_two`: `‖R D_{G↔} C_{G↔}‖_{∞→∞} ≤ 2` for any congestion
  approximator `R` of undirected `G`.
- `operator_norm_subgraph_le_two` (**Lemma 9**, `lem:operator-norm`, `main.tex:262-282`):
  `‖R D_{G'} C_{G'}‖_{∞→∞} ≤ 2` for every directed subgraph `G' ≤ G↔`.
- `operator_norm_residual_le_four`: `‖R D_{G'} C_{G'}‖_{∞→∞} ≤ 4` for every residual graph `G'`
  of `G` (`main.tex:345`).
- `nnz_mul_divergence_capDiag_le`: `nnz(R D_{G'} C_{G'}) ≤ 2 * colSparsity R * G'.arcCount`
  (`main.tex:342-343`).
-/

public section

namespace Papers.arxiv_2411_19098

open scoped BigOperators Matrix

section OpNormAPI

variable {ι μ : Type*} [Fintype ι] [Fintype μ]

/-- Induced `ℓ_∞ → ℓ_∞` operator norm characterization (`main.tex:236`):
`‖A‖_{∞→∞} ≤ c` iff `‖A v‖_∞ ≤ c` for all vectors `v` with `‖v‖_∞ ≤ 1`. -/
public theorem linftyOpNorm_le_iff_forall_mulVec {A : Matrix ι μ ℝ} {c : ℝ} (hc : 0 ≤ c) :
    linftyOpNorm A ≤ c ↔ ∀ v : μ → ℝ, vecLinftyNorm v ≤ 1 → vecLinftyNorm (A *ᵥ v) ≤ c := by
  rw [linftyOpNorm_le_iff hc]
  constructor
  · intro hA v hv
    rw [vecLinftyNorm_le_iff hc]
    intro i
    rw [vecLinftyNorm_le_iff zero_le_one] at hv
    rw [Matrix.mulVec, dotProduct]
    calc
      |∑ j : μ, A i j * v j|
        ≤ ∑ j : μ, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ j : μ, |A i j| * |v j| := by simp_rw [abs_mul]
      _ ≤ ∑ j : μ, |A i j| * 1 :=
            Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (hv j) (abs_nonneg _)
      _ = ∑ j : μ, |A i j| := by simp
      _ ≤ c := hA i
  · intro h i
    let v : μ → ℝ := fun j ↦ if 0 ≤ A i j then 1 else -1
    have hv : vecLinftyNorm v ≤ 1 := by
      rw [vecLinftyNorm_le_iff zero_le_one]
      intro j
      dsimp only [v]
      split_ifs <;> norm_num
    have hAv := (vecLinftyNorm_le_iff hc).1 (h v hv) i
    have hdot : (A *ᵥ v) i = ∑ j : μ, |A i j| := by
      rw [Matrix.mulVec, dotProduct]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [v]
      split_ifs with hnn
      · rw [mul_one, abs_of_nonneg hnn]
      · rw [mul_neg_one, abs_of_neg (lt_of_not_ge hnn)]
    have hnn : 0 ≤ ∑ j : μ, |A i j| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    rw [hdot, abs_of_nonneg hnn] at hAv
    exact hAv

/-- Scaling a matrix by `a : ℝ` scales its `ℓ_∞ → ℓ_∞` operator norm by `|a|`. -/
public theorem linftyOpNorm_smul_le (a : ℝ) (A : Matrix ι μ ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hA : linftyOpNorm A ≤ c) :
    linftyOpNorm (a • A) ≤ |a| * c := by
  rw [linftyOpNorm_le_iff (mul_nonneg (abs_nonneg a) hc)]
  rw [linftyOpNorm_le_iff hc] at hA
  intro i
  calc
    ∑ j : μ, |(a • A) i j| = ∑ j : μ, |a| * |A i j| := by
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp [Matrix.smul_apply, abs_mul]
    _ = |a| * ∑ j : μ, |A i j| := (Finset.mul_sum _ _ _).symm
    _ ≤ |a| * c := mul_le_mul_of_nonneg_left (hA i) (abs_nonneg a)

/-- Stacking `A` and `-A` vertically preserves any upper bound on `linftyOpNorm`
(`main.tex:346-347`). -/
public def stackNeg (A : Matrix ι μ ℝ) : Matrix (ι ⊕ ι) μ ℝ :=
  Matrix.of fun p j ↦ match p with
    | Sum.inl i => A i j
    | Sum.inr i => -A i j

omit [Fintype ι] [Fintype μ] in
/-- Top block entry of `stackNeg A`. -/
@[simp]
public theorem stackNeg_inl (A : Matrix ι μ ℝ) (i : ι) (j : μ) :
    stackNeg A (Sum.inl i) j = A i j := by
  rfl

omit [Fintype ι] [Fintype μ] in
/-- Bottom block entry of `stackNeg A`. -/
@[simp]
public theorem stackNeg_inr (A : Matrix ι μ ℝ) (i : ι) (j : μ) :
    stackNeg A (Sum.inr i) j = -A i j := by
  rfl

/-- `linftyOpNorm (stackNeg A) ≤ c` whenever `linftyOpNorm A ≤ c` (`main.tex:347`). -/
public theorem linftyOpNorm_stackNeg_le {A : Matrix ι μ ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hA : linftyOpNorm A ≤ c) :
    linftyOpNorm (stackNeg A) ≤ c := by
  rw [linftyOpNorm_le_iff hc] at hA ⊢
  intro p
  cases p with
  | inl i => simpa [stackNeg] using hA i
  | inr i => simpa [stackNeg, abs_neg] using hA i

end OpNormAPI

/-! ### Lemma 9 (`lem:operator-norm`, `main.tex:262-282`) -/

section OperatorNorm

variable {V ι : Type*} [Fintype V] [DecidableEq V] [Fintype ι]

omit [Fintype ι] in
/-- Entry formula for `R * (divergenceMatrix V * capDiag G')`:
entry `(i, (u, v))` equals `(R i u - R i v) * c_{G'}(u, v)`. -/
public theorem mul_divergence_capDiag_apply (R : Matrix ι V ℝ) (G' : DirGraph V)
    (i : ι) (e : V × V) :
    (R * (divergenceMatrix V * capDiag G')) i e = (R i e.1 - R i e.2) * G'.cap e.1 e.2 := by
  rw [Matrix.mul_apply]
  simp only [divergenceMatrix_mul_capDiag_apply, sub_mul, mul_sub, Finset.sum_sub_distrib]
  simp

/-- First half of Lemma 9 (`main.tex:270-276`): for an undirected graph `G` and any
`α`-congestion approximator `R` of `G`, `‖R D_{G↔} C_{G↔}‖_{∞→∞} ≤ 2`. -/
public theorem operator_norm_bidirected_le_two
    {G : UndirGraph V} {α : ℝ} {R : Matrix ι V ℝ} (hR : IsCongestionApproximator G α R) :
    linftyOpNorm (R * (divergenceMatrix V * capDiag G.toDirGraph)) ≤ 2 := by
  rw [linftyOpNorm_le_iff_forall_mulVec (by norm_num)]
  intro f hf
  rw [vecLinftyNorm_le_iff zero_le_one] at hf
  let f' : V → V → ℝ := fun u v ↦ G.cap u v * max 0 (f (u, v) - f (v, u))
  have hf'_cong : HasCongestion G.toDirGraph 2 f' := by
    rw [hasCongestion_iff, isNonnegFlow_iff]
    refine ⟨by norm_num, fun u v ↦ mul_nonneg (G.cap_nonneg u v) (le_max_left 0 _), fun u v ↦ ?_⟩
    dsimp only [f']
    rw [UndirGraph.toDirGraph_cap]
    have h1 : |f (u, v)| ≤ 1 := hf (u, v)
    have h2 : |f (v, u)| ≤ 1 := hf (v, u)
    rw [abs_le] at h1 h2
    have hmax : max 0 (f (u, v) - f (v, u)) ≤ 2 := max_le (by norm_num) (by linarith)
    nlinarith [G.cap_nonneg u v]
  have hf'_routes :
      RoutesDemand f' ((divergenceMatrix V * capDiag G.toDirGraph) *ᵥ f) := by
    rw [routesDemand_iff]
    intro v
    rw [divergenceMatrix_mul_capDiag_mulVec, netOutflow_eq_sum_sub, netOutflow_eq_sum_sub]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    dsimp only [f']
    rw [UndirGraph.toDirGraph_cap, UndirGraph.toDirGraph_cap, G.cap_symm w v]
    rcases le_total (f (v, w)) (f (w, v)) with hle | hle
    · rw [max_eq_left (sub_nonpos.2 hle), max_eq_right (sub_nonneg.2 hle)]
      ring
    · rw [max_eq_right (sub_nonneg.2 hle), max_eq_left (sub_nonpos.2 hle)]
      ring
  rw [← Matrix.mulVec_mulVec]
  exact hR.lower_bound _ 2 f' hf'_cong hf'_routes

/-- **Lemma 9 (`lem:operator-norm`, `main.tex:262-282`)**: Given an undirected graph `G`, a
directed subgraph `G' ≤ G↔`, and an `α`-congestion approximator `R` of `G`,
`‖R D_{G'} C_{G'}‖_{∞→∞} ≤ 2`. -/
public theorem operator_norm_subgraph_le_two
    {G : UndirGraph V} {G' : DirGraph V} (hsub : G'.IsSubgraph G.toDirGraph)
    {α : ℝ} {R : Matrix ι V ℝ} (hR : IsCongestionApproximator G α R) :
    linftyOpNorm (R * (divergenceMatrix V * capDiag G')) ≤ 2 := by
  rw [DirGraph.isSubgraph_iff] at hsub
  have hbidir :=
    (linftyOpNorm_le_iff_forall_mulVec (by norm_num)).1 (operator_norm_bidirected_le_two hR)
  rw [linftyOpNorm_le_iff_forall_mulVec (by norm_num)]
  intro f hf
  rw [vecLinftyNorm_le_iff zero_le_one] at hf
  let ftilde : V × V → ℝ :=
    fun e ↦ if G.cap e.1 e.2 = 0 then 0 else (G'.cap e.1 e.2 / G.cap e.1 e.2) * f e
  have hftilde_norm : vecLinftyNorm ftilde ≤ 1 := by
    rw [vecLinftyNorm_le_iff zero_le_one]
    intro e
    dsimp only [ftilde]
    split_ifs with h0
    · norm_num
    · have hpos : 0 < G.cap e.1 e.2 := lt_of_le_of_ne (G.cap_nonneg e.1 e.2) (Ne.symm h0)
      have hratio_nn : 0 ≤ G'.cap e.1 e.2 / G.cap e.1 e.2 :=
        div_nonneg (G'.cap_nonneg e.1 e.2) (le_of_lt hpos)
      have hratio_le : G'.cap e.1 e.2 / G.cap e.1 e.2 ≤ 1 :=
        (div_le_one hpos).2 (by simpa [UndirGraph.toDirGraph_cap] using hsub e.1 e.2)
      rw [abs_mul, abs_of_nonneg hratio_nn]
      calc (G'.cap e.1 e.2 / G.cap e.1 e.2) * |f e| ≤ 1 * 1 :=
            mul_le_mul hratio_le (hf e) (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
  have hdemand_eq :
      (divergenceMatrix V * capDiag G') *ᵥ f =
        (divergenceMatrix V * capDiag G.toDirGraph) *ᵥ ftilde := by
    ext v
    rw [divergenceMatrix_mul_capDiag_mulVec, divergenceMatrix_mul_capDiag_mulVec]
    have hflow_eq : (fun u w ↦ G'.cap u w * f (u, w)) =
        (fun u w ↦ G.toDirGraph.cap u w * ftilde (u, w)) := by
      funext u w
      dsimp only [ftilde]
      rw [UndirGraph.toDirGraph_cap]
      split_ifs with h0
      · have hle : G'.cap u w ≤ 0 := by
          simpa [UndirGraph.toDirGraph_cap, h0] using hsub u w
        have hg'0 : G'.cap u w = 0 := le_antisymm hle (G'.cap_nonneg u w)
        simp [hg'0]
      · field_simp [h0]
    rw [hflow_eq]
  rw [← Matrix.mulVec_mulVec, hdemand_eq, Matrix.mulVec_mulVec]
  exact hbidir ftilde hftilde_norm

/-- Scaling corollary of Lemma 9 for residual graphs (`main.tex:345`): if `G'` is a residual graph
of undirected graph `G` and `R` is an `α`-congestion approximator of `G`, then
`‖R D_{G'} C_{G'}‖_{∞→∞} ≤ 4`. -/
public theorem operator_norm_residual_le_four
    {G : UndirGraph V} {G' : DirGraph V} (hres : IsResidualGraph G G')
    {α : ℝ} {R : Matrix ι V ℝ} (hR : IsCongestionApproximator G α R) :
    linftyOpNorm (R * (divergenceMatrix V * capDiag G')) ≤ 4 := by
  have hle2 := (DirGraph.isSubgraph_iff).1 (residualGraph_le_two_mul hres)
  have hhalf : (G'.scale (1 / 2) (by norm_num)).IsSubgraph G.toDirGraph := by
    rw [DirGraph.isSubgraph_iff]
    intro u v
    have h := hle2 u v
    simp only [DirGraph.scale_cap, UndirGraph.toDirGraph_cap] at h ⊢
    linarith
  have h2 := operator_norm_subgraph_le_two hhalf hR
  have heq : R * (divergenceMatrix V * capDiag G') =
      (2 : ℝ) • (R * (divergenceMatrix V * capDiag (G'.scale (1 / 2) (by norm_num)))) := by
    ext i e
    simp only [Matrix.smul_apply, smul_eq_mul, mul_divergence_capDiag_apply, DirGraph.scale_cap]
    ring
  rw [heq]
  have hscaled := linftyOpNorm_smul_le 2 _ (by norm_num) h2
  norm_num at hscaled
  exact hscaled

/-- Sparsity bound (`main.tex:342-343`): if every column of `R` has at most `colSparsity R`
nonzero entries, then `nnz(R D_{G'} C_{G'}) ≤ 2 * colSparsity R * G'.arcCount`. -/
public theorem nnz_mul_divergence_capDiag_le (R : Matrix ι V ℝ) (G' : DirGraph V) :
    nnz (R * (divergenceMatrix V * capDiag G')) ≤ 2 * colSparsity R * G'.arcCount := by
  classical
  let A := R * (divergenceMatrix V * capDiag G')
  let activeArcs : Finset (V × V) := Finset.univ.filter fun e : V × V ↦ 0 < G'.cap e.1 e.2
  let nzPairs : Finset (ι × (V × V)) := Finset.univ.filter fun p : ι × (V × V) ↦ A p.1 p.2 ≠ 0
  let cover : Finset (ι × (V × V)) :=
    activeArcs.biUnion fun e ↦
      ((Finset.univ.filter fun i : ι ↦ R i e.1 ≠ 0) ∪
        (Finset.univ.filter fun i : ι ↦ R i e.2 ≠ 0)).image fun i ↦ (i, e)
  have hsub : nzPairs ⊆ cover := by
    intro p hp
    rcases p with ⟨i, e⟩
    have hne : A i e ≠ 0 := (Finset.mem_filter.1 hp).2
    have hval : (R i e.1 - R i e.2) * G'.cap e.1 e.2 ≠ 0 := by
      simpa only [A, mul_divergence_capDiag_apply] using hne
    have hcap_ne : G'.cap e.1 e.2 ≠ 0 := right_ne_zero_of_mul hval
    have hcap_pos : 0 < G'.cap e.1 e.2 := lt_of_le_of_ne (G'.cap_nonneg e.1 e.2) (Ne.symm hcap_ne)
    have hdiff_ne : R i e.1 - R i e.2 ≠ 0 := left_ne_zero_of_mul hval
    have hR_ne : R i e.1 ≠ 0 ∨ R i e.2 ≠ 0 := by
      by_contra h
      push Not at h
      exact hdiff_ne (by simp [h.1, h.2])
    refine Finset.mem_biUnion.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, hcap_pos⟩, ?_⟩
    refine Finset.mem_image.2 ⟨i, ?_, rfl⟩
    rcases hR_ne with h1 | h2
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h1⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h2⟩)
  have hcard_le : nzPairs.card ≤ cover.card := Finset.card_le_card hsub
  have hcover_le : cover.card ≤ ∑ _e ∈ activeArcs, (2 * colSparsity R) := by
    refine (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun e _ ↦ ?_)
    refine (Finset.card_image_le).trans ((Finset.card_union_le _ _).trans ?_)
    have h1 := card_col_nonzero_le_colSparsity R e.1
    have h2 := card_col_nonzero_le_colSparsity R e.2
    omega
  have hnnz : nnz A = nzPairs.card := nnz_eq_card_filter A
  have harc : G'.arcCount = activeArcs.card := DirGraph.arcCount_eq_card_filter G'
  calc
    nnz A = nzPairs.card := hnnz
    _ ≤ cover.card := hcard_le
    _ ≤ ∑ _e ∈ activeArcs, (2 * colSparsity R) := hcover_le
    _ = activeArcs.card * (2 * colSparsity R) := by simp
    _ = 2 * colSparsity R * G'.arcCount := by rw [harc]; ring

/-- Stacking `A` and `-A` vertically at most doubles `nnz`. -/
public theorem nnz_stackNeg_le {m : Type*} [Fintype m] (A : Matrix ι m ℝ) :
    nnz (stackNeg A) ≤ 2 * nnz A := by
  classical
  let nzA : Finset (ι × m) := Finset.univ.filter fun p : ι × m ↦ A p.1 p.2 ≠ 0
  let nzS : Finset ((ι ⊕ ι) × m) := Finset.univ.filter fun p ↦ stackNeg A p.1 p.2 ≠ 0
  let cover : Finset ((ι ⊕ ι) × m) :=
    (nzA.image fun p ↦ (Sum.inl p.1, p.2)) ∪ (nzA.image fun p ↦ (Sum.inr p.1, p.2))
  have hsub : nzS ⊆ cover := by
    intro p hp
    rcases p with ⟨i | i, j⟩
    · have hne : A i j ≠ 0 := by simpa [nzS, stackNeg] using (Finset.mem_filter.1 hp).2
      exact Finset.mem_union_left _
        (Finset.mem_image.2 ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩, rfl⟩)
    · have hne : A i j ≠ 0 := by simpa [nzS, stackNeg] using (Finset.mem_filter.1 hp).2
      exact Finset.mem_union_right _
        (Finset.mem_image.2 ⟨(i, j), Finset.mem_filter.2 ⟨Finset.mem_univ _, hne⟩, rfl⟩)
  have hcard : nzS.card ≤ 2 * nzA.card := by
    calc nzS.card ≤ cover.card := Finset.card_le_card hsub
      _ ≤ (nzA.image fun p ↦ (Sum.inl p.1, p.2)).card +
            (nzA.image fun p ↦ (Sum.inr p.1, p.2)).card := Finset.card_union_le _ _
      _ ≤ nzA.card + nzA.card := add_le_add Finset.card_image_le Finset.card_image_le
      _ = 2 * nzA.card := (two_mul _).symm
  have h1 : nnz (stackNeg A) = nzS.card := nnz_eq_card_filter (stackNeg A)
  have h2 : nnz A = nzA.card := nnz_eq_card_filter A
  omega

end OperatorNorm

end Papers.arxiv_2411_19098
