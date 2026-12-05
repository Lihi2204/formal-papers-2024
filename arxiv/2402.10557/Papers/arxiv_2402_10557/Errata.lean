module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R. Ganeshbabu, G. Arunkumar, "On the
   spectrum of generalized H-join operation constrained by indexing maps -- I",
   arXiv:2402.10557, https://arxiv.org/abs/2402.10557. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10557.Defs
public import Papers.arxiv_2402_10557.Families
public import Papers.arxiv_2402_10557.DeterminantFormula
public import Papers.arxiv_2402_10557.UniversalAndReduction
public import Papers.arxiv_2402_10557.GeneralizedJoin

import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples for Verified Discrepancies in `arXiv:2402.10557`

Compiling counterexamples on canonical carriers for verified discrepancies in
`main.tex` (Subsections 2.2, 3.2, 3.3, 4.2, and 4.3):
`erratum_genHelm_not_k2_3`, `erratum_genWeb_not_pt_plus_two`,
`erratum_reduction_no_hmJoin_same_factors`, `erratum_reduced_mult_literal`,
`erratum_universal_params`, `erratum_universal_offdiag_missing_alpha`,
`erratum_universal_nonmain_strict_lt`, `erratum_lap_minus_D`, `erratum_signless_uses_L`,
`erratum_hGenJoin_offdiag_missing_H_and_alpha`, `erratum_hGenJoin_degShift_and_Gamma`, and
`erratum_cospcor_parts3_4`.
-/

public section

namespace Papers.arxiv_2402_10557

open SimpleGraph
open scoped Matrix Polynomial

/-! ### 0. Shared private spectral and edge-counting helpers -/

section Helpers
universe u

private lemma sum_twoBlockV_eq {V₁ V₂ : Type u} [Fintype V₁] [Fintype V₂]
    (f : (Σ i : Fin 2, twoBlockV V₁ V₂ i) → ℕ) :
    (∑ x, f x) = (∑ v : V₁, f ⟨0, v⟩) + ∑ w : V₂, f ⟨1, w⟩ := by
  rw [← Fintype.sum_equiv (twoBlockVEquiv V₁ V₂) (fun x ↦ f (twoBlockVEquiv V₁ V₂ x)) f
    (fun _ ↦ rfl), Fintype.sum_sum_type]
  simp only [twoBlockVEquiv_apply_inl, twoBlockVEquiv_apply_inr]

private lemma degree_eq_sum_nat {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) : G.degree v = ∑ u : V, if G.Adj v u then 1 else 0 := by
  simpa using G.degree_eq_sum_if_adj (R := ℕ) v

private lemma card_edgeFinset_eq_of_twice {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {m : ℕ}
    (h : (∑ v : V, ∑ u : V, if G.Adj v u then 1 else 0) = 2 * m) :
    G.edgeFinset.card = m := by
  have h2 := G.sum_degrees_eq_twice_card_edges; simp_rw [degree_eq_sum_nat] at h2; omega

private lemma isRoot_charpoly_of_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} {μ : ℝ} {x : V → ℝ} (hxne : x ≠ 0) (hx : M *ᵥ x = μ • x) :
    M.charpoly.IsRoot μ := by
  rw [Polynomial.IsRoot, Matrix.eval_charpoly]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨x, hxne, ?_⟩
  ext v; simp [Matrix.sub_mulVec, Matrix.scalar_apply, hx]

private lemma not_isRoot_charpoly_of_forall_mulVec_eq {V : Type*} [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} {μ : ℝ} (h : ∀ x : V → ℝ, M *ᵥ x = μ • x → x = 0) :
    ¬ M.charpoly.IsRoot μ := by
  intro hr; rw [Polynomial.IsRoot, Matrix.eval_charpoly] at hr
  obtain ⟨x, hxne, hx⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hr
  refine hxne (h x (sub_eq_zero.mp ?_).symm)
  ext v; simpa [Matrix.sub_mulVec, Matrix.scalar_apply] using congrFun hx v

private lemma ratMainFunc_eq_div_of_mulVec {V : Type*} [Fintype V] [DecidableEq V]
    (M : Matrix V V ℝ) (u v : V → ℝ) (c : ℝ) (hM : M *ᵥ u = c • u) :
    ratMainFunc M (Matrix.replicateCol Unit u) (Matrix.replicateCol Unit v) () () =
      (RatFunc.C : ℝ →+* RatFunc ℝ) (v ⬝ᵥ u) /
        ((RatFunc.X : RatFunc ℝ) - (RatFunc.C : ℝ →+* RatFunc ℝ) c) := by
  let d : RatFunc ℝ := (RatFunc.X : RatFunc ℝ) - (RatFunc.C : ℝ →+* RatFunc ℝ) c
  have hd' : (RatFunc.X : RatFunc ℝ) - (RatFunc.C : ℝ →+* RatFunc ℝ) c ≠ 0 := by
    rw [← RatFunc.algebraMap_X, ← RatFunc.algebraMap_C, ← map_sub]
    exact RatFunc.algebraMap_ne_zero (Polynomial.X_sub_C_ne_zero c)
  let W := Matrix.replicateCol Unit fun x ↦ (RatFunc.C : ℝ →+* RatFunc ℝ) (u x) / d
  have hW : ((RatFunc.X : RatFunc ℝ) • 1 - M.map (RatFunc.C : ℝ →+* RatFunc ℝ)) * W =
      (Matrix.replicateCol Unit u).map (RatFunc.C : ℝ →+* RatFunc ℝ) := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]; ext x ⟨⟩
    have hx := congrFun hM x
    simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hx
    simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.map_apply,
      Matrix.replicateCol_apply, W, smul_eq_mul]
    rw [show (∑ y : V, (RatFunc.C : ℝ →+* RatFunc ℝ) (M x y) *
          ((RatFunc.C : ℝ →+* RatFunc ℝ) (u y) / d)) =
        (RatFunc.C : ℝ →+* RatFunc ℝ) (c * u x) / d by
      rw [← hx]; simp [mul_div_assoc', ← Finset.sum_div, map_sum, map_mul]]
    dsimp only [d]; simp only [map_mul]; field_simp [hd']
  change ratMainFunc M _ _ () () = _
  rw [ratMainFunc_def, ← scalarMainFunc_def _ _ _ (RatFunc.X : RatFunc ℝ),
    scalarMainFunc_eq_mul_of_isUnit (isUnit_ratFuncCharmatrix M) hW, Matrix.mul_apply]
  simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.replicateCol_apply, W, dotProduct]
  simp_rw [mul_div_assoc', ← Finset.sum_div, ← map_mul, ← map_sum]; rfl

private lemma fin_two_cases (x : Fin 2) : x = 0 ∨ x = 1 := by fin_cases x <;> simp

end Helpers

/-! ### 1. Graph Families (`main.tex` L421, L425–427) -/

section FamiliesErrata

/-- Left indexing map in the literal `(K_2)_3`-join claim (`main.tex` L421). -/
def genHelmLiteralLeft (n : ℕ) (x : Option (Fin n)) : Fin 3 :=
  match x with | none => 1 | some _ => 0

theorem genHelmLiteralLeft_def (n : ℕ) : genHelmLiteralLeft n =
    fun x : Option (Fin n) ↦ match x with | none => 1 | some _ => 0 := by rfl
@[simp] theorem genHelmLiteralLeft_none (n : ℕ) : genHelmLiteralLeft n none = 1 := by rfl
@[simp] theorem genHelmLiteralLeft_some (n : ℕ) (i : Fin n) :
    genHelmLiteralLeft n (some i) = 0 := by rfl

/-- Right indexing map in the literal `(K_2)_3`-join claim (`main.tex` L421). -/
def genHelmLiteralRight (n m : ℕ) (p : Fin n × Fin (m + 1)) : Fin 3 :=
  if p.2.val = 0 then 0 else 2

theorem genHelmLiteralRight_def (n m : ℕ) (p : Fin n × Fin (m + 1)) :
    genHelmLiteralRight n m p = if p.2.val = 0 then 0 else 2 := by rfl
@[simp] theorem genHelmLiteralRight_apply (n m : ℕ) (i : Fin n) (j : Fin (m + 1)) :
    genHelmLiteralRight n m (i, j) = if j.val = 0 then 0 else 2 := by rfl

/-- Discrepancy at `main.tex` L421: `genHelmGraph 3 1` has `12` edges, whereas the literal
`(K_2)_3`-join of `wheelGraph 3` and `3 P_2` has `18` edges, so they are not isomorphic. -/
theorem erratum_genHelm_not_k2_3 :
    (genHelmGraph 3 1).edgeFinset.card = 12 ∧
      (hmJoin (completeGraph (Fin 2))
        (twoBlockGraph (wheelGraph 3) ((⊥ : SimpleGraph (Fin 3)) □ pathGraph 2))
        (twoBlockIndex (genHelmLiteralLeft 3) (genHelmLiteralRight 3 1))).edgeFinset.card = 18 ∧
      IsEmpty (genHelmGraph 3 1 ≃g hmJoin (completeGraph (Fin 2))
        (twoBlockGraph (wheelGraph 3) ((⊥ : SimpleGraph (Fin 3)) □ pathGraph 2))
        (twoBlockIndex (genHelmLiteralLeft 3) (genHelmLiteralRight 3 1))) := by
  have h1 : (genHelmGraph 3 1).edgeFinset.card = 12 := by
    refine card_edgeFinset_eq_of_twice (genHelmGraph 3 1) ?_
    simp only [Fintype.sum_sum_type, Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three,
      genHelmGraph_adj_inl_inl, genHelmGraph_adj_inl_inr, genHelmGraph_adj_inr_inl,
      genHelmGraph_adj_inr_inr, wheelGraph_three_eq_top, top_adj, pathGraph_adj]; decide
  have h2 : (hmJoin (completeGraph (Fin 2))
      (twoBlockGraph (wheelGraph 3) ((⊥ : SimpleGraph (Fin 3)) □ pathGraph 2))
      (twoBlockIndex (genHelmLiteralLeft 3) (genHelmLiteralRight 3 1))).edgeFinset.card = 18 := by
    refine card_edgeFinset_eq_of_twice _ ?_; rw [sum_twoBlockV_eq]; simp_rw [sum_twoBlockV_eq]
    simp only [hmJoin_adj_iff, show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
      twoBlockGraph_adj_zero, twoBlockGraph_adj_one, twoBlockIndex_apply_zero,
      twoBlockIndex_apply_one, wheelGraph_three_eq_top, completeGraph_eq_top, top_adj, boxProd_adj,
      bot_adj, pathGraph_adj, Fintype.sum_option, Fintype.sum_prod_type, Fin.sum_univ_three,
      genHelmLiteralLeft_none, genHelmLiteralLeft_some, genHelmLiteralRight_apply]; decide
  exact ⟨h1, h2, ⟨fun e ↦ by have hc := SimpleGraph.Iso.card_edgeFinset_eq e; omega⟩⟩

/-- Four-component (`t + 2`) vertex family from the literal `(P_{t+2})_{n+1}` claim (`main.tex`
L425–427). -/
abbrev genWebLiteralV (t n : ℕ) : Fin (t + 2) → Type
  | ⟨0, _⟩ => Option (Fin n) | ⟨_ + 1, _⟩ => Fin n

/-- `Fintype` instance for `genWebLiteralV t n k`. -/
instance instFintypeGenWebLiteralV (t n : ℕ) : ∀ k : Fin (t + 2), Fintype (genWebLiteralV t n k)
  | ⟨0, _⟩ => inferInstanceAs (Fintype (Option (Fin n)))
  | ⟨_ + 1, _⟩ => inferInstanceAs (Fintype (Fin n))

/-- Graph family `W_n, C^1, ..., C^t, K̄_n` (`main.tex` L426–427). -/
def genWebLiteralGraph (t n : ℕ) : ∀ k : Fin (t + 2), SimpleGraph (genWebLiteralV t n k)
  | ⟨0, _⟩ => wheelGraph n | ⟨l + 1, _⟩ => if l < t then cycleGraph n else ⊥

@[simp] theorem genWebLiteralGraph_zero (t n : ℕ) :
    genWebLiteralGraph t n 0 = wheelGraph n := by rfl
@[simp] theorem genWebLiteralGraph_succ (t n : ℕ) (l : Fin (t + 1)) :
    genWebLiteralGraph t n l.succ = if l.val < t then cycleGraph n else ⊥ := by rfl

/-- Indexing maps `I_1, ..., I_{t+2}` into `Fin (n + 1)` (`main.tex` L427). -/
def genWebLiteralIndex (t n : ℕ) : ∀ k : Fin (t + 2), genWebLiteralV t n k → Fin (n + 1)
  | ⟨0, _⟩, none => 0 | ⟨0, _⟩, some i => i.succ | ⟨_ + 1, _⟩, i => i.succ

@[simp] theorem genWebLiteralIndex_zero_none (t n : ℕ) :
    genWebLiteralIndex t n 0 none = 0 := by rfl
@[simp] theorem genWebLiteralIndex_zero_some (t n : ℕ) (i : Fin n) :
    genWebLiteralIndex t n 0 (some i) = i.succ := by rfl
@[simp] theorem genWebLiteralIndex_succ (t n : ℕ) (l : Fin (t + 1)) (i : Fin n) :
    genWebLiteralIndex t n l.succ i = i.succ := by rfl

/-- Discrepancy at `main.tex` L425–427: `genWebGraph 2 3` has `10` vertices whereas any
`(P_{2+2})_{3+1}`-join on the literal `t + 2 = 4` blocks has `13` vertices. -/
theorem erratum_genWeb_not_pt_plus_two :
    Fintype.card (Option (Fin 3) ⊕ (Fin 2 × Fin 3)) = 10 ∧
      Fintype.card (Σ k : Fin (2 + 2), genWebLiteralV 2 3 k) = 13 ∧
      IsEmpty (genWebGraph 2 3 ≃g
        hmJoin (pathGraph (2 + 2)) (genWebLiteralGraph 2 3) (genWebLiteralIndex 2 3)) ∧
      ∀ (G' : ∀ k : Fin (2 + 2), SimpleGraph (genWebLiteralV 2 3 k))
        (I' : ∀ k : Fin (2 + 2), genWebLiteralV 2 3 k → Fin (3 + 1)),
        IsEmpty (genWebGraph 2 3 ≃g hmJoin (pathGraph (2 + 2)) G' I') := by
  have h4 (G' : ∀ k : Fin (2 + 2), SimpleGraph (genWebLiteralV 2 3 k))
      (I' : ∀ k : Fin (2 + 2), genWebLiteralV 2 3 k → Fin (3 + 1)) :
      IsEmpty (genWebGraph 2 3 ≃g hmJoin (pathGraph (2 + 2)) G' I') := ⟨fun e ↦ by
    have hc := Fintype.card_congr e.toEquiv
    rw [show Fintype.card (Option (Fin 3) ⊕ (Fin 2 × Fin 3)) = 10 by decide,
      show Fintype.card (Σ k : Fin (2 + 2), genWebLiteralV 2 3 k) = 13 by decide] at hc; omega⟩
  exact ⟨by decide, by decide, h4 _ _, h4⟩

end FamiliesErrata

/-! ### 2. Label Reduction (`main.tex` L1124, L1143–1150) -/

section ReductionErrata

/-- Indexing map family `I₀ = ![0, 1]`, `I₁ = ![0, 2]` into `Fin 3` (`main.tex` L1124, L1143). -/
def reductionCounterexI : ∀ _ : Fin 2, Fin 2 → Fin 3 :=
  fun i ↦ if i = 0 then ![0, 1] else ![0, 2]

theorem reductionCounterexI_def :
    reductionCounterexI = fun i : Fin 2 ↦ if i = 0 then ![0, 1] else ![0, 2] := by rfl
@[simp] theorem reductionCounterexI_zero : reductionCounterexI 0 = ![0, 1] := by rfl
@[simp] theorem reductionCounterexI_one : reductionCounterexI 1 = ![0, 2] := by
  simp [reductionCounterexI_def]

/-- Discrepancy at `main.tex` L1124 and L1143: deleting the `2` unique-block labels leaves a
graph with `3` edges on `{P_2, P_2}`, whereas every `(K_2)_2`-join on `{P_2, P_2}` has `2`, `4`,
or `6` edges. -/
theorem erratum_reduction_no_hmJoin_same_factors :
    (uniqueBlockLabels reductionCounterexI).card = 2 ∧
      reducedLabelCardNonAdj reductionCounterexI = 1 ∧
      (hmJoin (completeGraph (Fin 2)) (fun _ : Fin 2 ↦ pathGraph 2)
        reductionCounterexI).edgeFinset.card = 3 ∧
      ∀ I' : ∀ _ : Fin 2, Fin 2 → Fin 2,
        (hmJoin (completeGraph (Fin 2)) (fun _ : Fin 2 ↦ pathGraph 2) I').edgeFinset.card ≠ 3 ∧
        IsEmpty (hmJoin (completeGraph (Fin 2)) (fun _ : Fin 2 ↦ pathGraph 2)
          reductionCounterexI ≃g
          hmJoin (completeGraph (Fin 2)) (fun _ : Fin 2 ↦ pathGraph 2) I') := by
  classical
  have huniq : uniqueBlockLabels reductionCounterexI = {1, 2} := by
    ext c; rw [mem_uniqueBlockLabels_iff]; fin_cases c
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.zero_eta, zero_ne_one, Fin.reduceEq,
        or_self, iff_false, not_exists, not_and]
      intro i v hv hI; rw [mem_uniqueBlockVertices_iff] at hv; fin_cases i <;> fin_cases v
      · exact hv 1 (by decide) 0 (by simp)
      · simp at hI
      · exact hv 0 (by decide) 0 (by simp)
      · simp at hI
    · simp only [Finset.mem_insert, Finset.mem_singleton, Fin.mk_one, true_or, iff_true]
      refine ⟨0, 1, mem_uniqueBlockVertices_iff.mpr fun j hj u hu ↦ ?_, by simp⟩
      obtain rfl : j = 1 := by omega
      fin_cases u <;> simp at hu
    · simp only [Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun _ ↦ Or.inr rfl, fun _ ↦ ⟨1, 1, mem_uniqueBlockVertices_iff.mpr fun j hj u hu ↦
        ?_, by simp⟩⟩
      obtain rfl : j = 0 := by omega
      fin_cases u <;> simp at hu
  have hcard : (uniqueBlockLabels reductionCounterexI).card = 2 := by rw [huniq]; decide
  have hedge : (hmJoin (completeGraph (Fin 2)) (fun _ : Fin 2 ↦ pathGraph 2)
      reductionCounterexI).edgeFinset.card = 3 := by
    refine card_edgeFinset_eq_of_twice _ ?_
    simp only [Fintype.sum_sigma, Fin.sum_univ_two, hmJoin_adj_iff,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, completeGraph_eq_top,
      top_adj, pathGraph_adj, IsEmpty.exists_iff]; decide
  refine ⟨hcard, by rw [reducedLabelCardNonAdj_def, hcard, Fintype.card_fin], hedge, fun I' ↦ ?_⟩
  have hcard' : (hmJoin (completeGraph (Fin 2)) (fun _ : Fin 2 ↦ pathGraph 2)
      I').edgeFinset.card ≠ 3 := by
    intro heq
    have h2 := SimpleGraph.sum_degrees_eq_twice_card_edges
      (hmJoin (completeGraph (Fin 2)) (fun _ : Fin 2 ↦ pathGraph 2) I')
    have hp (v : Fin 2) : (pathGraph 2).degree v = 1 := by
      rw [degree_eq_sum_nat, Fin.sum_univ_two]; fin_cases v <;> simp [pathGraph_adj]
    rw [heq, Fintype.sum_sigma] at h2; simp_rw [hmJoin_degree_eq] at h2
    simp only [Fin.sum_univ_two, hp, SimpleGraph.irrefl, ↓reduceIte,
      show (completeGraph (Fin 2)).Adj 0 1 by decide,
      show (completeGraph (Fin 2)).Adj 1 0 by decide, zero_add, add_zero, Finset.card_filter] at h2
    rcases fin_two_cases (I' 0 0) with h00 | h00 <;> rcases fin_two_cases (I' 0 1) with h01 | h01
      <;> rcases fin_two_cases (I' 1 0) with h10 | h10 <;>
      rcases fin_two_cases (I' 1 1) with h11 | h11 <;> simp [h00, h01, h10, h11] at h2
  exact ⟨hcard', ⟨fun e ↦ hcard' ((SimpleGraph.Iso.card_edgeFinset_eq e).symm.trans hedge)⟩⟩

/-- Discrepancy at `main.tex` L1143–1150: for `H = K_2`, `G₀ = G₁ = P_2`, `I₀ = I₁ = id`,
`reducibleLabels H I = ∅` gives literal `m'_d = 0` (vs. repaired `reducedLabelCard H I = 2`),
`1` is an `E_0`-main eigenvalue of `P_2` with multiplicity `1`, yet `1` has multiplicity `0`
in `hmJoin H G I` (`C_4`). -/
theorem erratum_reduced_mult_literal :
    reducibleLabels (completeGraph (Fin 2)) (fun _ (v : Fin 2) ↦ v) = ∅ ∧
      reducedLabelCard (completeGraph (Fin 2)) (fun _ (v : Fin 2) ↦ v) = 2 ∧
      IsEMainEigenvalue ((pathGraph 2).adjMatrix ℝ) (indexingMatrix (fun v : Fin 2 ↦ v) ℝ) 1 ∧
      (pathGraph 2).eigenvalueMultiplicity 1 = 1 ∧
      (1 : ℝ) ∉ (hmJoin (completeGraph (Fin 2)) (fun _ : Fin 2 ↦ pathGraph 2)
        (fun _ v ↦ v)).spectrumMultiset ∧
      (hmJoin (completeGraph (Fin 2)) (fun _ : Fin 2 ↦ pathGraph 2)
        (fun _ v ↦ v)).eigenvalueMultiplicity 1 = 0 := by
  have hred0 : reducibleLabels (completeGraph (Fin 2)) (fun _ (v : Fin 2) ↦ v) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]; intro c hc; rw [mem_reducibleLabels_iff] at hc
    exact (mem_adjIsolatedVertices_iff.mp (hc 0 c rfl)) 1 (by decide) c rfl
  have hnot : (1 : ℝ) ∉ (hmJoin (completeGraph (Fin 2)) (fun _ : Fin 2 ↦ pathGraph 2)
      (fun _ v ↦ v)).spectrumMultiset := by
    rw [SimpleGraph.mem_spectrumMultiset_iff_exists_eigenvector]
    rintro ⟨x, hxne, hx⟩; rw [SimpleGraph.mem_eigenspace_iff] at hx
    have hpt (a) : (∑ b, (hmJoin (completeGraph (Fin 2)) (fun _ : Fin 2 ↦ pathGraph 2)
        (fun _ v ↦ v)).adjMatrix ℝ a b * x b) = x a := by
      simpa [Matrix.mulVec, dotProduct] using congrFun hx a
    have h00 := hpt ⟨0, 0⟩; have h01 := hpt ⟨0, 1⟩; have h10 := hpt ⟨1, 0⟩; have h11 := hpt ⟨1, 1⟩
    simp only [Fintype.sum_sigma, Fin.sum_univ_two, SimpleGraph.adjMatrix_apply, hmJoin_adj_iff,
      show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide, completeGraph_eq_top,
      top_adj, pathGraph_adj, IsEmpty.exists_iff, Fin.val_zero, Fin.val_one] at h00 h01 h10 h11
    norm_num at h00 h01 h10 h11
    apply hxne; ext ⟨i, u⟩; fin_cases i <;> fin_cases u <;> simp <;> linarith
  refine ⟨hred0, by rw [reducedLabelCard_def, hred0]; simp, ?_,
    SimpleGraph.eigenvalueMultiplicity_pathGraph_two_one, hnot, ?_⟩
  · rw [isEMainEigenvalue_iff_transpose]
    refine ⟨(1 : Fin 2 → ℝ), ?_, fun h0 ↦ by
        have h := congrFun h0 0; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h; simp at h⟩
    ext v; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    fin_cases v <;> simp [SimpleGraph.adjMatrix_apply, pathGraph_adj]
  · by_contra hne
    exact hnot ((SimpleGraph.mem_spectrumMultiset_iff_pos_eigenvalueMultiplicity _ _).mpr
      (Nat.pos_of_ne_zero hne))

end ReductionErrata

/-! ### 3. Universal Adjacency Matrix (`main.tex` L1153, L1159, L1188, L1196, L1204) -/

section UniversalErrata

/-- Discrepancy at `main.tex` L1153: `(1, 0, 0, -1)` gives `-L(G)` rather than `L(G)` and
`(-2, 1, 1, 0)` gives `S(G) + 2 I` rather than `S(G)`. -/
theorem erratum_universal_params :
    universalAdjMatrix (pathGraph 2) (1 : ℝ) 0 0 (-1) ≠ (pathGraph 2).lapMatrix ℝ ∧
      universalAdjMatrix (pathGraph 2) (-2 : ℝ) 1 1 0 ≠ (pathGraph 2).seidelMatrix ℝ := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · have hdeg : (pathGraph 2).degree 0 = 1 := by
      rw [degree_eq_sum_nat, Fin.sum_univ_two]; simp [pathGraph_adj]
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    simp [universalAdjMatrix_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix, hdeg] at h00
    linarith
  · simpa [universalAdjMatrix_apply, SimpleGraph.seidelMatrix_apply] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h

/-- Discrepancy at `main.tex` L1159: `\eqref{unis}` omits `\alpha` on off-diagonal blocks. -/
theorem erratum_universal_offdiag_missing_alpha :
    universalAdjMatrix (hmJoin (completeGraph (Fin 2)) (fun _ : Fin 2 ↦ completeGraph (Fin 1))
        (fun _ _ ↦ (0 : Fin 1))) (2 : ℝ) 0 0 0 ⟨0, 0⟩ ⟨1, 0⟩ = 2 ∧
      (completeGraph (Fin 2)).adjMatrix ℝ 0 1 *
          (indexingMatrix (fun _ : Fin 1 ↦ (0 : Fin 1)) ℝ *
            (indexingMatrix (fun _ : Fin 1 ↦ (0 : Fin 1)) ℝ)ᵀ) 0 0 + (0 : ℝ) * 1 = 1 := by
  have hadj : (hmJoin (completeGraph (Fin 2)) (fun _ : Fin 2 ↦ completeGraph (Fin 1))
      (fun _ _ ↦ (0 : Fin 1))).Adj ⟨0, 0⟩ ⟨1, 0⟩ := by
    rw [hmJoin_adj_mk_of_ne (by decide)]; exact ⟨by decide, rfl⟩
  refine ⟨by simp [universalAdjMatrix_apply, show (⟨0, 0⟩ : Σ _ : Fin 2, Fin 1) ≠ ⟨1, 0⟩ by
    decide, hadj], ?_⟩
  rw [indexingMatrix_mul_transpose_apply]
  simp [SimpleGraph.adjMatrix_apply, show (completeGraph (Fin 2)).Adj 0 1 by decide]

/-- Discrepancy at `main.tex` L1188: `-1` is `E_0`-non-main of multiplicity `1` for `P_2`, yet
has multiplicity `3 ≠ 1` in the `K_2`-join `P_2 ∨ P_2 ≅ K_4`. -/
theorem erratum_universal_nonmain_strict_lt :
    IsENonMainEigenvalue (universalAdjMatrix (pathGraph 2) (1 : ℝ) 0 0 0 +
        (0 : ℝ) • joinDegDiag (V := fun _ ↦ Fin 2) (completeGraph (Fin 2))
          (fun _ _ ↦ (0 : Fin 1)) 0 ℝ)
        (indexingMatrix (fun _ : Fin 2 ↦ (0 : Fin 1)) ℝ) (-1) ∧
      (universalAdjMatrix (pathGraph 2) (1 : ℝ) 0 0 0 +
          (0 : ℝ) • joinDegDiag (V := fun _ ↦ Fin 2) (completeGraph (Fin 2))
            (fun _ _ ↦ (0 : Fin 1)) 0 ℝ).charpoly.roots.count (-1) = 1 ∧
      (universalAdjMatrix (hmJoin (completeGraph (Fin 2)) (fun _ : Fin 2 ↦ pathGraph 2)
          (fun _ _ ↦ (0 : Fin 1))) (1 : ℝ) 0 0 0).charpoly.roots.count (-1) = 3 := by
  simp_rw [universalAdjMatrix_adj, zero_smul, add_zero]
  refine ⟨?_, ?_, ?_⟩
  · rw [isENonMainEigenvalue_finOne_iff]
    refine ⟨SimpleGraph.neg_one_mem_spectrumMultiset_pathGraph_two, ?_⟩
    rw [SimpleGraph.isMainEigenvalue_iff]; rintro ⟨x, hx, hsum⟩
    have hx0 := congrFun hx 0; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_two] at hx0
    simp only [SimpleGraph.adjMatrix_apply, pathGraph_adj, Pi.smul_apply, smul_eq_mul,
      Fin.val_zero, Fin.val_one] at hx0
    norm_num at hx0; simp only [Fin.sum_univ_two] at hsum; exact hsum (by linarith)
  · rw [← SimpleGraph.spectrumMultiset_def,
      SimpleGraph.count_spectrumMultiset_eq_eigenvalueMultiplicity]
    exact SimpleGraph.eigenvalueMultiplicity_pathGraph_two_neg_one
  · let G := hmJoin (completeGraph (Fin 2)) (fun _ : Fin 2 ↦ pathGraph 2) (fun _ _ ↦ (0 : Fin 1))
    have hGtop : G = ⊤ := by
      ext ⟨i, u⟩ ⟨j, v⟩; by_cases hij : i = j
      · subst hij; simp only [G, hmJoin_adj_mk_same, top_adj, ne_eq, Sigma.mk.injEq,
          heq_eq_eq, true_and, pathGraph_adj]; fin_cases u <;> fin_cases v <;> decide
      · simp [G, hmJoin_adj_mk_of_ne hij, hij]
    let sumMap : ((Σ _ : Fin 2, Fin 2) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun x ↦ ∑ v, x v, map_add' := fun _ _ ↦ Finset.sum_add_distrib,
        map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
    have hker : G.eigenspace (-1) = LinearMap.ker sumMap := by
      ext x; rw [SimpleGraph.mem_eigenspace_iff_sum_neighborFinset, LinearMap.mem_ker]
      have hsum (a) : ∑ b ∈ G.neighborFinset a, x b = (∑ b, x b) - x a := by
        rw [show G.neighborFinset a = Finset.univ.erase a by
            ext b; simp [SimpleGraph.mem_neighborFinset, hGtop, ne_comm],
          Finset.sum_erase_eq_sub (Finset.mem_univ a)]
      simp_rw [hsum]; dsimp only [sumMap, LinearMap.coe_mk, AddHom.coe_mk]
      exact ⟨fun h ↦ by linarith [h ⟨0, 0⟩], fun h a ↦ by linarith⟩
    have hrk := LinearMap.finrank_range_add_finrank_ker sumMap
    rw [LinearMap.range_eq_top.mpr fun r ↦ ⟨fun v ↦ if v = ⟨0, 0⟩ then r else 0, by simp [sumMap]⟩,
      finrank_top, Module.finrank_self, Module.finrank_fintype_fun_eq_card,
      show Fintype.card (Σ _ : Fin 2, Fin 2) = 4 by decide] at hrk
    rw [← SimpleGraph.spectrumMultiset_def,
      SimpleGraph.count_spectrumMultiset_eq_eigenvalueMultiplicity,
      ← SimpleGraph.finrank_eigenspace_eq_eigenvalueMultiplicity, hker]; omega

private lemma top_three_shift_nonmain (s μ : ℝ) (hs : μ = 3 + 2 * s) :
    IsENonMainEigenvalue ((twoBlockGraph (completeGraph (Fin 3)) (pathGraph 2) 0).lapMatrix ℝ +
        s • joinDegDiag (V := twoBlockV (Fin 3) (Fin 2)) (completeGraph (Fin 2))
          (fun _ _ ↦ (0 : Fin 1)) 0 ℝ)
      (indexingMatrix (fun _ : Fin 3 ↦ (0 : Fin 1)) ℝ) μ := by
  have hD : joinDegDiag (V := twoBlockV (Fin 3) (Fin 2)) (completeGraph (Fin 2))
      (fun _ _ ↦ (0 : Fin 1)) 0 ℝ = (2 : ℝ) • 1 := by
    ext u v; by_cases huv : u = v <;> simp [joinDegDiag_apply, huv, Fin.sum_univ_two]
  have hG0 : (twoBlockGraph (completeGraph (Fin 3)) (pathGraph 2) 0).lapMatrix ℝ =
      (completeGraph (Fin 3)).lapMatrix ℝ := by
    have hdeg (a : Fin 3) : (twoBlockGraph (completeGraph (Fin 3)) (pathGraph 2) 0).degree a =
        (completeGraph (Fin 3)).degree a := by
      rw [degree_eq_sum_nat, degree_eq_sum_nat]
      exact Finset.sum_congr rfl fun b _ ↦ by simp [twoBlockGraph_adj_zero]
    ext u v; by_cases huv : u = v <;> simp [SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
      SimpleGraph.adjMatrix_apply, huv, hdeg, twoBlockGraph_adj_zero]
  have hmul (y : Fin 3 → ℝ) :
      (((twoBlockGraph (completeGraph (Fin 3)) (pathGraph 2) 0).lapMatrix ℝ +
          s • joinDegDiag (V := twoBlockV (Fin 3) (Fin 2)) (completeGraph (Fin 2))
            (fun _ _ ↦ (0 : Fin 1)) 0 ℝ) *ᵥ y) =
        fun v ↦ μ * y v - ∑ u : Fin 3, y u := by
    ext v
    rw [Matrix.add_mulVec, hD, hG0, Matrix.smul_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      Pi.add_apply, Pi.smul_apply, smul_eq_mul, SimpleGraph.lapMatrix, Matrix.sub_mulVec,
      Pi.sub_apply, SimpleGraph.degMatrix_mulVec_apply,
      show (completeGraph (Fin 3)).degree v = 2 by fin_cases v <;> decide]
    have hA : ((completeGraph (Fin 3)).adjMatrix ℝ *ᵥ y) v = (∑ u : Fin 3, y u) - y v := by
      rw [Matrix.mulVec, dotProduct]
      fin_cases v <;> simp [SimpleGraph.adjMatrix_apply, Fin.sum_univ_three] <;> ring
    rw [hA, hs]; simp only [Pi.smul_apply, smul_eq_mul]; push_cast; ring
  rw [isENonMainEigenvalue_iff]
  refine ⟨⟨![1, -1, 0], fun h ↦ by simpa using congrFun h 0, ?_⟩, fun y hy ↦ ?_⟩
  · rw [hmul]; ext v; fin_cases v <;> simp [Fin.sum_univ_three]
  · have hs0 : ∑ u : Fin 3, y u = 0 := by
      have := congrFun (hmul y ▸ hy) 0; simp only [Pi.smul_apply, smul_eq_mul] at this; linarith
    ext t; rw [Fin.eq_zero t, Matrix.mulVec, dotProduct]
    simp [Matrix.conjTranspose_apply, indexingMatrix_apply, hs0]

private lemma twoBlock_top32_deg_and_adj (x : (Σ i : Fin 2, twoBlockV (Fin 3) (Fin 2) i) → ℝ)
    (a : Σ i : Fin 2, twoBlockV (Fin 3) (Fin 2) i) :
    let G := hmJoin (completeGraph (Fin 2)) (twoBlockGraph (completeGraph (Fin 3)) (pathGraph 2))
      (fun _ _ ↦ (0 : Fin 1))
    G.degree a = 4 ∧ (G.adjMatrix ℝ *ᵥ x) a = (∑ b, x b) - x a := by
  intro G
  have htop : G = ⊤ := by
    ext ⟨i, u⟩ ⟨j, v⟩; by_cases hij : i = j
    · subst hij; rcases fin_two_cases i with rfl | rfl
      · simp [G, hmJoin_adj_mk_same]
      · simp only [G, hmJoin_adj_mk_same, top_adj, ne_eq, Sigma.mk.injEq, heq_eq_eq, true_and,
          twoBlockGraph_adj_one, pathGraph_adj]; fin_cases u <;> fin_cases v <;> decide
    · simp [G, hmJoin_adj_mk_of_ne hij, hij]
  have hadj (b) : G.Adj a b ↔ a ≠ b := by rw [htop]; rfl
  refine ⟨?_, ?_⟩
  · rw [degree_eq_sum_nat, Finset.sum_congr rfl fun b _ ↦ if_congr (hadj b) rfl rfl,
      Finset.sum_boole, show (Finset.univ.filter fun u ↦ a ≠ u) = Finset.univ.erase a by
        ext u; simp [ne_comm], Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
      show Fintype.card (Σ i : Fin 2, twoBlockV (Fin 3) (Fin 2) i) = 5 by decide]; norm_num
  · rw [Matrix.mulVec, dotProduct, Finset.sum_congr rfl fun b _ ↦ show G.adjMatrix ℝ a b * x b =
        x b - if b = a then x b else 0 by
      simp only [SimpleGraph.adjMatrix_apply]; by_cases hba : b = a
      · subst hba; simp
      · simp [hba, (hadj b).mpr (Ne.symm hba)], Finset.sum_sub_distrib, Finset.sum_ite_eq']; simp

private lemma twoBlock_top32_not_root
    {M : Matrix (Σ i : Fin 2, twoBlockV (Fin 3) (Fin 2) i) _ ℝ} {μ c : ℝ} (hc0 : c ≠ 0)
    (hc5 : c ≠ 5) (hM : ∀ x a, (M *ᵥ x) a = μ * x a → c * x a = ∑ b, x b) :
    ¬ M.charpoly.IsRoot μ := by
  refine not_isRoot_charpoly_of_forall_mulVec_eq fun x hx ↦ ?_
  have h (a) : c * x a = ∑ b, x b := hM x a (by simpa using congrFun hx a)
  have hsum := Finset.sum_congr rfl fun a (_ : a ∈ Finset.univ) ↦ h a
  simp only [← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    show Fintype.card (Σ i : Fin 2, twoBlockV (Fin 3) (Fin 2) i) = 5 by decide,
    nsmul_eq_mul] at hsum
  norm_num at hsum
  have hs0 : ∑ b, x b = 0 := hsum.resolve_left hc5
  ext a; exact (mul_eq_zero.mp (by rw [h a, hs0])).resolve_left hc0

/-- Discrepancy at `main.tex` L1196: `L(G_i) - \mathcal{D}_i` has `1` as an `E_0`-non-main
eigenvalue for `K_3` joined with `K_2`, whereas `1` is not a root of `L(K_5).charpoly`. -/
theorem erratum_lap_minus_D :
    IsENonMainEigenvalue ((twoBlockGraph (completeGraph (Fin 3)) (pathGraph 2) 0).lapMatrix ℝ -
        joinDegDiag (V := twoBlockV (Fin 3) (Fin 2)) (completeGraph (Fin 2))
          (fun _ _ ↦ (0 : Fin 1)) 0 ℝ)
        (indexingMatrix (fun _ : Fin 3 ↦ (0 : Fin 1)) ℝ) 1 ∧
      ¬ ((hmJoin (completeGraph (Fin 2)) (twoBlockGraph (completeGraph (Fin 3)) (pathGraph 2))
          (fun _ _ ↦ (0 : Fin 1))).lapMatrix ℝ).charpoly.IsRoot 1 := by
  refine ⟨?_, twoBlock_top32_not_root (c := 4) (by norm_num) (by norm_num) fun x a ha ↦ ?_⟩
  · rw [sub_eq_add_neg, ← neg_one_smul ℝ]; exact top_three_shift_nonmain (-1) 1 (by norm_num)
  · have ⟨hdeg, hAx⟩ := twoBlock_top32_deg_and_adj x a
    rw [SimpleGraph.lapMatrix, Matrix.sub_mulVec, Pi.sub_apply,
      SimpleGraph.degMatrix_mulVec_apply, hdeg, hAx] at ha; norm_num at ha; linarith

/-- Discrepancy at `main.tex` L1204: `L(G_i) + \mathcal{D}_i` has `5` as an `E_0`-non-main
eigenvalue for `K_3` joined with `K_2`, whereas `5` is not a root of `Q(K_5).charpoly`. -/
theorem erratum_signless_uses_L :
    IsENonMainEigenvalue ((twoBlockGraph (completeGraph (Fin 3)) (pathGraph 2) 0).lapMatrix ℝ +
        joinDegDiag (V := twoBlockV (Fin 3) (Fin 2)) (completeGraph (Fin 2))
          (fun _ _ ↦ (0 : Fin 1)) 0 ℝ)
        (indexingMatrix (fun _ : Fin 3 ↦ (0 : Fin 1)) ℝ) 5 ∧
      ¬ ((hmJoin (completeGraph (Fin 2)) (twoBlockGraph (completeGraph (Fin 3)) (pathGraph 2))
          (fun _ _ ↦ (0 : Fin 1))).signlessLapMatrix ℝ).charpoly.IsRoot 5 := by
  refine ⟨?_, twoBlock_top32_not_root (c := 2) (by norm_num) (by norm_num) fun x a ha ↦ ?_⟩
  · rw [← one_smul ℝ (joinDegDiag _ _ _ _)]; exact top_three_shift_nonmain 1 5 (by norm_num)
  · have ⟨hdeg, hAx⟩ := twoBlock_top32_deg_and_adj x a
    rw [SimpleGraph.signlessLapMatrix_def, Matrix.add_mulVec, Pi.add_apply,
      SimpleGraph.degMatrix_mulVec_apply, hdeg, hAx] at ha; norm_num at ha; linarith

end UniversalErrata

/-! ### 4. $H$-Generalized Join & Cospectrality (`main.tex` L1336–1381, L1440–1441) -/

section GeneralizedJoinErrata

/-- Component graphs `(P_2 ⊕g K̄_2, K_1)` on `twoBlockV (Fin 2 ⊕ Fin 2) Unit`. -/
def cospCounterexG : ∀ i : Fin 2, SimpleGraph (twoBlockV (Fin 2 ⊕ Fin 2) Unit i)
  | ⟨0, _⟩ => pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 2)) | ⟨_ + 1, _⟩ => (⊥ : SimpleGraph Unit)

@[simp] theorem cospCounterexG_zero :
    cospCounterexG 0 = pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 2)) := by rfl
@[simp] theorem cospCounterexG_one : cospCounterexG 1 = (⊥ : SimpleGraph Unit) := by rfl

/-- Decidable adjacency instance for `cospCounterexG`. -/
instance instDecidableRelCospCounterexGAdj : ∀ i : Fin 2, DecidableRel (cospCounterexG i).Adj
  | ⟨0, _⟩ => inferInstanceAs (DecidableRel (pathGraph 2 ⊕g (⊥ : SimpleGraph (Fin 2))).Adj)
  | ⟨_ + 1, _⟩ => inferInstanceAs (DecidableRel (⊥ : SimpleGraph Unit).Adj)

/-- Subset family `S₀ = {.inl 0, .inl 1}`, `S₁ = univ` on `cospCounterexG`. -/
def cospCounterexS : ∀ i : Fin 2, Set (twoBlockV (Fin 2 ⊕ Fin 2) Unit i)
  | ⟨0, _⟩ => {Sum.inl 0, Sum.inl 1} | ⟨_ + 1, _⟩ => Set.univ

@[simp] theorem cospCounterexS_zero : cospCounterexS 0 = {Sum.inl 0, Sum.inl 1} := by rfl
@[simp] theorem cospCounterexS_one : cospCounterexS 1 = Set.univ := by rfl

/-- Decidable membership instance for `cospCounterexS`. -/
instance instDecidablePredCospCounterexS : ∀ i : Fin 2, DecidablePred (· ∈ cospCounterexS i)
  | ⟨0, _⟩ => fun x ↦ decidable_of_iff (x = Sum.inl 0 ∨ x = Sum.inl 1) (by
      simp [cospCounterexS_zero])
  | ⟨n + 1, hlt⟩ => fun _ ↦
      isTrue (by rw [show cospCounterexS ⟨n + 1, hlt⟩ = Set.univ by rfl]; trivial)

/-- Subset family `S'₀ = {.inr 0, .inr 1}`, `S'₁ = univ` on `cospCounterexG`. -/
def cospCounterexS' : ∀ i : Fin 2, Set (twoBlockV (Fin 2 ⊕ Fin 2) Unit i)
  | ⟨0, _⟩ => {Sum.inr 0, Sum.inr 1} | ⟨_ + 1, _⟩ => Set.univ

@[simp] theorem cospCounterexS'_zero : cospCounterexS' 0 = {Sum.inr 0, Sum.inr 1} := by rfl
@[simp] theorem cospCounterexS'_one : cospCounterexS' 1 = Set.univ := by rfl

/-- Decidable membership instance for `cospCounterexS'`. -/
instance instDecidablePredCospCounterexS' : ∀ i : Fin 2, DecidablePred (· ∈ cospCounterexS' i)
  | ⟨0, _⟩ => fun x ↦ decidable_of_iff (x = Sum.inr 0 ∨ x = Sum.inr 1) (by
      simp [cospCounterexS'_zero])
  | ⟨n + 1, hlt⟩ => fun _ ↦
      isTrue (by rw [show cospCounterexS' ⟨n + 1, hlt⟩ = Set.univ by rfl]; trivial)

/-- Discrepancy at `main.tex` L1336–1348 and L1362–1367: `\eqref{reducedcons}` and the
`U(G)` block form omit `H.adjMatrix i j` and `\alpha` on off-diagonal blocks. -/
theorem erratum_hGenJoin_offdiag_missing_H_and_alpha :
    (hGenJoin (⊥ : SimpleGraph (Fin 2)) (fun _ : Fin 2 ↦ completeGraph (Fin 1))
        (fun _ ↦ (Set.univ : Set (Fin 1)))).adjMatrix ℝ ⟨0, 0⟩ ⟨1, 0⟩ = 0 ∧
      (Matrix.replicateCol Unit (charVec (Set.univ : Set (Fin 1)) ℝ) *
        (Matrix.replicateCol Unit (charVec (Set.univ : Set (Fin 1)) ℝ))ᵀ) 0 0 = 1 ∧
      universalAdjMatrix (hGenJoin (completeGraph (Fin 2))
        (fun _ : Fin 2 ↦ completeGraph (Fin 1)) (fun _ ↦ (Set.univ : Set (Fin 1))))
        (2 : ℝ) 0 0 0 ⟨0, 0⟩ ⟨1, 0⟩ = 2 := by
  have hadj : (hGenJoin (completeGraph (Fin 2)) (fun _ : Fin 2 ↦ completeGraph (Fin 1))
      (fun _ ↦ (Set.univ : Set (Fin 1)))).Adj ⟨0, 0⟩ ⟨1, 0⟩ := by
    rw [hGenJoin_adj_mk_of_ne (by decide)]; exact ⟨by decide, trivial, trivial⟩
  exact ⟨by simp [SimpleGraph.adjMatrix_apply], by simp [Matrix.mul_apply],
    by simp [universalAdjMatrix_apply, show (⟨0, 0⟩ : Σ _ : Fin 2, Fin 1) ≠ ⟨1, 0⟩ by decide,
      hadj]⟩

/-- Discrepancies at `main.tex` L1360 (`\eqref{obscons}`) and L1381 (`\eqref{Gamma}`). -/
theorem erratum_hGenJoin_degShift_and_Gamma :
    (cospCounterexG 0).degree (.inr 0) = 0 ∧
      (∑ l : Fin 2, if (completeGraph (Fin 2)).Adj 0 l then
        (Finset.univ.filter fun u ↦ u ∈ cospCounterexS l).card else 0) = 1 ∧
      (hGenJoin (completeGraph (Fin 2)) cospCounterexG cospCounterexS).degree ⟨0, .inr 0⟩ = 0 ∧
      ((RatFunc.X : RatFunc ℝ) • (1 : Matrix (Σ _ : Fin 2, Fin 2) _ (RatFunc ℝ)) -
        (universalAdjMatrix (hGenJoin (completeGraph (Fin 2)) (fun _ : Fin 2 ↦ pathGraph 2)
          (fun _ ↦ (∅ : Set (Fin 2)))) (1 : ℝ) 0 0 0).map (RatFunc.C : ℝ →+* RatFunc ℝ)).det ≠
        (∏ _i ∈ Finset.univ.filter (fun i : Fin 2 ↦ i.val + 1 < 2),
          algebraMap ℝ[X] (RatFunc ℝ) (universalAdjMatrix (pathGraph 2) (1 : ℝ) 0 0 0 +
            (0 : ℝ) • (0 : Matrix (Fin 2) (Fin 2) ℝ)).charpoly) *
          (genJoinTildeRat (completeGraph (Fin 2)) (fun _ : Fin 2 ↦ pathGraph 2)
            (fun _ ↦ (∅ : Set (Fin 2))) (1 : ℝ) 0 0 0).det := by
  have hdeg0 : (cospCounterexG 0).degree (.inr 0) = 0 := by rw [degree_eq_sum_nat]; simp
  refine ⟨hdeg0, by simp [Fin.sum_univ_two], by rw [hGenJoin_degree_eq]; simp [hdeg0], ?_⟩
  have hmul0 : Matrix.blockDiagonal' (fun i : Fin 2 ↦
      ratMainFuncDiag (universalAdjMatrix (pathGraph 2) (1 : ℝ) 0 0 0 +
        (0 : ℝ) • genJoinDegShift (completeGraph (Fin 2)) (fun _ ↦ (∅ : Set (Fin 2))) i ℝ)
        (genJoinLMatrix (∅ : Set (Fin 2)) ℝ)) *
      (genJoinCoupling (completeGraph (Fin 2)) (1 : ℝ) 0).map RatFunc.C = 0 := by
    have hc1 (c) : ratMainFuncDiag ((pathGraph 2).adjMatrix ℝ)
        (genJoinLMatrix (∅ : Set (Fin 2)) ℝ) c 1 = 0 := by
      change ratMainFunc _ _ _ c 1 = 0; rw [ratMainFunc_def, Matrix.mul_apply]
      exact Finset.sum_eq_zero fun v _ ↦ by simp [genJoinLMatrix_def]
    ext ⟨i, a⟩ ⟨j, b⟩; rw [Matrix.mul_apply, Fintype.sum_sigma, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [universalAdjMatrix_adj, Matrix.blockDiagonal'_apply_eq,
      Matrix.blockDiagonal'_apply_ne, hc1, genJoinCoupling_apply_same, genJoinCoupling_apply_ne]
  rw [hGenJoin_universal_ratFunc_det, genJoinTildeRat_def, hmul0, sub_zero, Matrix.det_one,
    mul_one, show (∏ i : Fin 2, algebraMap ℝ[X] (RatFunc ℝ)
        (universalAdjMatrix (pathGraph 2) (1 : ℝ) 0 0 0 +
          (0 : ℝ) • genJoinDegShift (completeGraph (Fin 2))
            (fun _ ↦ (∅ : Set (Fin 2))) i ℝ).charpoly) =
      algebraMap ℝ[X] (RatFunc ℝ) ((Polynomial.X ^ 2 - 1) ^ 2) by
      simp [universalAdjMatrix_adj, SimpleGraph.charpoly_adjMatrix_pathGraph_two, sq],
    show Finset.univ.filter (fun i : Fin 2 ↦ i.val + 1 < 2) = {0} by ext i; fin_cases i <;> simp,
    Finset.prod_singleton, mul_one]
  simp only [universalAdjMatrix_adj, zero_smul, add_zero,
    SimpleGraph.charpoly_adjMatrix_pathGraph_two]
  intro heq
  have hdeg := congrArg Polynomial.natDegree (IsFractionRing.injective ℝ[X] (RatFunc ℝ) heq)
  have h1 : (Polynomial.X ^ 2 - 1 : ℝ[X]).natDegree = 2 := by compute_degree!
  have h2 : ((Polynomial.X ^ 2 - 1 : ℝ[X]) ^ 2).natDegree = 4 := by compute_degree!
  omega

private lemma card_cospCounterexS_of_zero {i : Fin 2} (hi : i = 0) :
    (Finset.univ.filter fun u ↦ u ∈ cospCounterexS i).card = 2 := by
  subst hi; rw [Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]; simp

private lemma card_cospCounterexS'_of_zero {i : Fin 2} (hi : i = 0) :
    (Finset.univ.filter fun u ↦ u ∈ cospCounterexS' i).card = 2 := by
  subst hi; rw [Finset.card_filter, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]; simp

private lemma cospCounterexG_zero_degree (v : Fin 2 ⊕ Fin 2) :
    (cospCounterexG 0).degree v = match v with | .inl _ => 1 | .inr _ => 0 := by
  rw [degree_eq_sum_nat, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.sum_univ_two]
  rcases v with k | k <;> [fin_cases k <;> simp [pathGraph_adj]; fin_cases k <;> simp]

private lemma cospCounterex_hL0_mul (u : Fin 2 ⊕ Fin 2 → ℝ)
    (hu : u = 1 ∨ u = charVec (cospCounterexS 0) ℝ ∨ u = charVec (cospCounterexS' 0) ℝ) :
    (cospCounterexG 0).lapMatrix ℝ *ᵥ u = (0 : ℝ) • u := by
  have hL (x : Fin 2 ⊕ Fin 2 → ℝ) (v : Fin 2 ⊕ Fin 2) : ((cospCounterexG 0).lapMatrix ℝ *ᵥ x) v =
      if v = .inl 0 then x (.inl 0) - x (.inl 1)
      else if v = .inl 1 then x (.inl 1) - x (.inl 0) else 0 := by
    rw [SimpleGraph.lapMatrix, Matrix.sub_mulVec, Pi.sub_apply,
      SimpleGraph.degMatrix_mulVec_apply, cospCounterexG_zero_degree]
    rcases v with k | k <;> fin_cases k <;> simp [Matrix.mulVec, dotProduct,
      SimpleGraph.adjMatrix_apply, Fintype.sum_sum_type, Fin.sum_univ_two, pathGraph_adj]
  ext (k | k) <;> rw [hL] <;> fin_cases k <;> rcases hu with rfl | rfl | rfl <;> simp

private lemma cospCounterex_dot_charVec (T : Set (Fin 2 ⊕ Fin 2))
    (hT : T = cospCounterexS 0 ∨ T = cospCounterexS' 0) :
    (1 : Fin 2 ⊕ Fin 2 → ℝ) ⬝ᵥ charVec T ℝ = 2 ∧ charVec T ℝ ⬝ᵥ charVec T ℝ = 2 := by
  rcases hT with rfl | rfl <;> simp [dotProduct, Fintype.sum_sum_type, Fin.sum_univ_two] <;> ring

private abbrev cospDiagMat (i : Fin 2) :
    Matrix (twoBlockV (Fin 2 ⊕ Fin 2) Unit i) (twoBlockV (Fin 2 ⊕ Fin 2) Unit i) ℝ :=
  universalAdjMatrix (cospCounterexG i) (-1) 0 0 1 +
    ((1 : ℝ) * if i = 0 then (1 : ℝ) else 2) •
      (1 : Matrix (twoBlockV (Fin 2 ⊕ Fin 2) Unit i) _ ℝ)

private lemma cospCounterex_diag4_eq (i : Fin 2) :
    ratMainFuncDiag (cospDiagMat i) (genJoinLMatrix (cospCounterexS i) ℝ) =
      ratMainFuncDiag (cospDiagMat i) (genJoinLMatrix (cospCounterexS' i) ℝ) := by
  rcases fin_two_cases i with rfl | rfl
  · have hM₀_eq : cospDiagMat 0 = (cospCounterexG 0).lapMatrix ℝ + (1 : ℝ) • 1 := by
      simp [cospDiagMat, universalAdjMatrix_lap]
    have hM₀_mul (u : Fin 2 ⊕ Fin 2 → ℝ)
        (hu : u = 1 ∨ u = charVec (cospCounterexS 0) ℝ ∨ u = charVec (cospCounterexS' 0) ℝ) :
        ((cospCounterexG 0).lapMatrix ℝ + (1 : ℝ) • 1) *ᵥ u = (1 : ℝ) • u := by
      rw [Matrix.add_mulVec, cospCounterex_hL0_mul u hu, zero_smul, zero_add,
        Matrix.smul_mulVec, Matrix.one_mulVec]
    have hsplit (T : Set (Fin 2 ⊕ Fin 2)) (a b : Fin 2) :
        ratMainFuncDiag ((cospCounterexG 0).lapMatrix ℝ + (1 : ℝ) • 1) (genJoinLMatrix T ℝ) a b =
          ratMainFunc ((cospCounterexG 0).lapMatrix ℝ + (1 : ℝ) • 1)
            (Matrix.replicateCol Unit (if b = 0 then (1 : Fin 2 ⊕ Fin 2 → ℝ) else charVec T ℝ))
            (Matrix.replicateCol Unit (if a = 0 then (1 : Fin 2 ⊕ Fin 2 → ℝ) else charVec T ℝ))
            () () := by
      change ratMainFunc _ _ _ a b = _; rw [ratMainFunc_def, ratMainFunc_def, Matrix.mul_apply,
        Matrix.mul_apply]
      refine Finset.sum_congr rfl fun v _ ↦ congrArg₂ (· * ·) ?_ ?_
      · rw [Matrix.mul_apply, Matrix.mul_apply]
        exact Finset.sum_congr rfl fun u _ ↦ congrArg₂ (· * ·) (by
          fin_cases a <;> by_cases hu : u ∈ T <;> simp [hu]) rfl
      · fin_cases b <;> by_cases hv : v ∈ T <;> simp [hv]
    obtain ⟨h1S, hSS⟩ := cospCounterex_dot_charVec _ (Or.inl rfl)
    obtain ⟨h1S', hS'S'⟩ := cospCounterex_dot_charVec _ (Or.inr rfl)
    have hS1 : charVec (cospCounterexS 0) ℝ ⬝ᵥ 1 = 2 := by rw [dotProduct_comm, h1S]
    have hS'1 : charVec (cospCounterexS' 0) ℝ ⬝ᵥ 1 = 2 := by rw [dotProduct_comm, h1S']
    rw [hM₀_eq]; ext a b; rw [hsplit _ a b, hsplit _ a b]
    fin_cases a <;> fin_cases b <;>
      simp only [Fin.zero_eta, Fin.mk_one, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
    · rw [ratMainFunc_eq_div_of_mulVec _ _ _ 1 (hM₀_mul _ (Or.inr (Or.inl rfl))),
        ratMainFunc_eq_div_of_mulVec _ _ _ 1 (hM₀_mul _ (Or.inr (Or.inr rfl))), h1S, h1S']
    · rw [ratMainFunc_eq_div_of_mulVec _ _ _ 1 (hM₀_mul _ (Or.inl rfl)),
        ratMainFunc_eq_div_of_mulVec _ _ _ 1 (hM₀_mul _ (Or.inl rfl)), hS1, hS'1]
    · rw [ratMainFunc_eq_div_of_mulVec _ _ _ 1 (hM₀_mul _ (Or.inr (Or.inl rfl))),
        ratMainFunc_eq_div_of_mulVec _ _ _ 1 (hM₀_mul _ (Or.inr (Or.inr rfl))), hSS, hS'S']
  · simp [cospCounterexS_one, cospCounterexS'_one]

/-- Counterexample to Theorem `\ref{cospcor}` parts (3) and (4) (`main.tex` L1440–1441):
all literal hypotheses hold for `H = K_2`, `G₀ = G'₀ = P_2 ⊕g K̄_2`, `S₀ = {.inl 0, .inl 1}`,
`S'₀ = {.inr 0, .inr 1}`, `G₁ = G'₁ = K_1`, `S₁ = S'₁ = univ`, and `L = U(-1, 0, 0, 1)`, yet
`hGenJoin H G S` and `hGenJoin H G' S'` are not Laplacian-cospectral. -/
theorem erratum_cospcor_parts3_4 :
    (∀ i : Fin 2, (Finset.univ.filter fun u ↦ u ∈ cospCounterexS i).card =
        (Finset.univ.filter fun u ↦ u ∈ cospCounterexS' i).card) ∧
      (∀ i : Fin 2,
        AreMatrixCospectral ((cospCounterexG i).lapMatrix ℝ) ((cospCounterexG i).lapMatrix ℝ)) ∧
      (∀ i : Fin 2, ratMainFuncDiag ((cospCounterexG i).lapMatrix ℝ)
          (Matrix.replicateCol Unit (charVec (cospCounterexS i) ℝ)) =
        ratMainFuncDiag ((cospCounterexG i).lapMatrix ℝ)
          (Matrix.replicateCol Unit (charVec (cospCounterexS' i) ℝ))) ∧
      (∀ i : Fin 2, ratMainFuncDiag (universalAdjMatrix (cospCounterexG i) (-1) 0 0 1 +
          ((1 : ℝ) * if i = 0 then (1 : ℝ) else 2) •
            (1 : Matrix (twoBlockV (Fin 2 ⊕ Fin 2) Unit i) _ ℝ))
          (genJoinLMatrix (cospCounterexS i) ℝ) =
        ratMainFuncDiag (universalAdjMatrix (cospCounterexG i) (-1) 0 0 1 +
          ((1 : ℝ) * if i = 0 then (1 : ℝ) else 2) •
            (1 : Matrix (twoBlockV (Fin 2 ⊕ Fin 2) Unit i) _ ℝ))
          (genJoinLMatrix (cospCounterexS' i) ℝ)) ∧
      (∀ i : Fin 2, ratMainFuncDiag (universalAdjMatrix (cospCounterexG i) (-1) 0 0 1 +
          ((1 : ℝ) * if i = 0 then (1 : ℝ) else 2) •
            (1 : Matrix (twoBlockV (Fin 2 ⊕ Fin 2) Unit i) _ ℝ))
          (genJoinLMatrixSqrt (cospCounterexS i) 0) =
        ratMainFuncDiag (universalAdjMatrix (cospCounterexG i) (-1) 0 0 1 +
          ((1 : ℝ) * if i = 0 then (1 : ℝ) else 2) •
            (1 : Matrix (twoBlockV (Fin 2 ⊕ Fin 2) Unit i) _ ℝ))
          (genJoinLMatrixSqrt (cospCounterexS' i) 0)) ∧
      ¬ AreMatrixCospectral
          ((hGenJoin (completeGraph (Fin 2)) cospCounterexG cospCounterexS).lapMatrix ℝ)
          ((hGenJoin (completeGraph (Fin 2)) cospCounterexG cospCounterexS').lapMatrix ℝ) := by
  refine ⟨fun i ↦ ?_, fun _ ↦ AreMatrixCospectral.refl _, fun i ↦ ?_,
    cospCounterex_diag4_eq, fun i ↦ ?_, ?_⟩
  · rcases fin_two_cases i with rfl | rfl
    · rw [card_cospCounterexS_of_zero rfl, card_cospCounterexS'_of_zero rfl]
    · simp [cospCounterexS_one, cospCounterexS'_one]
  · rcases fin_two_cases i with rfl | rfl
    · ext ⟨⟩ ⟨⟩; change ratMainFunc _ _ _ () () = ratMainFunc _ _ _ () ()
      rw [ratMainFunc_eq_div_of_mulVec _ _ _ 0 (cospCounterex_hL0_mul _ (Or.inr (Or.inl rfl))),
        ratMainFunc_eq_div_of_mulVec _ _ _ 0 (cospCounterex_hL0_mul _ (Or.inr (Or.inr rfl))),
        (cospCounterex_dot_charVec _ (Or.inl rfl)).2, (cospCounterex_dot_charVec _ (Or.inr rfl)).2]
    · simp [cospCounterexS_one, cospCounterexS'_one]
  · have hmul_eq (T : Set (twoBlockV (Fin 2 ⊕ Fin 2) Unit i)) :
        ratMainFuncDiag (cospDiagMat i) (genJoinLMatrixSqrt T 0) =
          (Matrix.diagonal ![0, (1 : RatFunc ℝ)])ᵀ *
            ratMainFuncDiag (cospDiagMat i) (genJoinLMatrix T ℝ) *
            Matrix.diagonal ![0, (1 : RatFunc ℝ)] := by
      have hs : (genJoinLMatrixSqrt T 0).map (RatFunc.C : ℝ →+* RatFunc ℝ) =
          (genJoinLMatrix T ℝ).map (RatFunc.C : ℝ →+* RatFunc ℝ) *
            Matrix.diagonal ![0, (1 : RatFunc ℝ)] := by
        rw [genJoinLMatrixSqrt_eq_mul]; ext v a
        simp only [Matrix.map_apply, Matrix.mul_diagonal, Real.sqrt_zero]; fin_cases a <;> simp
      change ratMainFunc _ _ _ = _
      simp only [ratMainFunc_def, hs, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hmul_eq (cospCounterexS i), hmul_eq (cospCounterexS' i), cospCounterex_diag4_eq i]
  · intro hcos; rw [areMatrixCospectral_iff] at hcos
    have hroot1' : Polynomial.IsRoot
        ((hGenJoin (completeGraph (Fin 2)) cospCounterexG cospCounterexS').lapMatrix ℝ).charpoly
        1 := by
      let x : (Σ i : Fin 2, twoBlockV (Fin 2 ⊕ Fin 2) Unit i) → ℝ
        | ⟨0, .inl _⟩ => 0 | ⟨0, .inr 0⟩ => -1 | ⟨0, .inr 1⟩ => 1 | ⟨1, ()⟩ => 0
      refine isRoot_charpoly_of_mulVec_eq (x := x)
        (fun h ↦ by simpa [x] using congrFun h ⟨0, .inr 1⟩) ?_
      have hdeg (a : Σ i : Fin 2, twoBlockV (Fin 2 ⊕ Fin 2) Unit i) :
          (hGenJoin (completeGraph (Fin 2)) cospCounterexG cospCounterexS').degree a =
            match a with | ⟨0, .inl _⟩ => 1 | ⟨0, .inr _⟩ => 1 | ⟨1, ()⟩ => 2 := by
        rcases a with ⟨i, v⟩; rw [hGenJoin_degree_eq]; rcases fin_two_cases i with rfl | rfl
        · rcases v with k | k <;> fin_cases k <;>
            · rw [cospCounterexG_zero_degree]; simp [cospCounterexS'_zero, cospCounterexS'_one]
        · rw [Fin.sum_univ_two, card_cospCounterexS'_of_zero rfl, degree_eq_sum_nat]; simp
      ext ⟨i, v⟩; rw [SimpleGraph.lapMatrix, Matrix.sub_mulVec, Pi.sub_apply,
        SimpleGraph.degMatrix_mulVec_apply, hdeg]
      rcases fin_two_cases i with rfl | rfl
      · rcases v with k | k <;> fin_cases k <;> simp [Matrix.mulVec, dotProduct,
          SimpleGraph.adjMatrix_apply, Fintype.sum_sigma, Fin.sum_univ_two, Fintype.sum_sum_type,
          x, cospCounterexS'_zero, cospCounterexS'_one]
      · simp [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Fintype.sum_sigma,
          Fin.sum_univ_two, Fintype.sum_sum_type, x]
    have hnot1 : ¬ Polynomial.IsRoot
        ((hGenJoin (completeGraph (Fin 2)) cospCounterexG cospCounterexS).lapMatrix ℝ).charpoly
        1 := by
      refine not_isRoot_charpoly_of_forall_mulVec_eq fun w hw ↦ ?_
      have hdeg (a : Σ i : Fin 2, twoBlockV (Fin 2 ⊕ Fin 2) Unit i) :
          (hGenJoin (completeGraph (Fin 2)) cospCounterexG cospCounterexS).degree a =
            match a with | ⟨0, .inl _⟩ => 2 | ⟨0, .inr _⟩ => 0 | ⟨1, ()⟩ => 2 := by
        rcases a with ⟨i, v⟩; rw [hGenJoin_degree_eq]; rcases fin_two_cases i with rfl | rfl
        · rcases v with k | k <;> fin_cases k <;>
            · rw [cospCounterexG_zero_degree]; simp [cospCounterexS_zero, cospCounterexS_one]
        · rw [Fin.sum_univ_two, card_cospCounterexS_of_zero rfl, degree_eq_sum_nat]; simp
      have hrow (p) := congrFun hw p
      simp only [SimpleGraph.lapMatrix, Matrix.sub_mulVec, Pi.sub_apply,
        SimpleGraph.degMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, one_mul, hdeg] at hrow
      have ha := hrow ⟨0, .inl 0⟩; have hb := hrow ⟨0, .inl 1⟩
      have hc := hrow ⟨0, .inr 0⟩; have hd := hrow ⟨0, .inr 1⟩; have he := hrow ⟨1, ()⟩
      simp [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply, Fintype.sum_sigma,
        Fin.sum_univ_two, Fintype.sum_sum_type, pathGraph_adj] at ha hb hc hd he
      ext ⟨i, v⟩; rcases fin_two_cases i with rfl | rfl
      · rcases v with k | k <;> fin_cases k <;> simp <;> linarith
      · simp; linarith
    exact hnot1 (by rwa [hcos])

end GeneralizedJoinErrata

end Papers.arxiv_2402_10557
