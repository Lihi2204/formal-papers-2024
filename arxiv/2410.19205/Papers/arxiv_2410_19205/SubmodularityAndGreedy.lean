module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ajitesh Srivastava, Shang-Hua Teng,
   "Overcoming Non-Submodularity: Towards Constant Approximation for Network Immunization",
   arXiv:2410.19205, https://arxiv.org/abs/2410.19205. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2410_19205.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Submodularity, Submodularity Deviation, and Greedy Bounds (arXiv:2410.19205)

This module formalizes:
* Section 2.2 (`main.tex:254-258`, Fig. 1): concrete counterexamples showing that the immunization
  objective `π` is neither submodular nor supermodular.
* Section 3 (`lem:sub-dev-func`, `main.tex:363-372`) and Appendix A.1.1 (`lem:sub-dev-func-gen`,
  `main.tex:815-840`): greedy approximation guarantees under multiplicative and additive
  submodularity deviation, together with warm-start and bicriteria variants (Section 3.2.2,
  `main.tex:578-589`).
* Section 3.2.1 (`main.tex:553-562`): strict monotonicity of `φ(λ(d̄))` and `1 - exp(-φ(λ(d̄)))`
  with respect to average degree `d̄`.
* Section 3.3 (Algorithm 2, `alg:approx`, `main.tex:593-605`): computing the maximum thresholded
  approximation factor.

## Main results

* `immunizationObj_not_submodular`, `immunizationObj_not_supermodular`: Section 2.2 Fig. 1a/1b.
* `greedy_approx_of_submodularityDeviation`, `submodularGreedy_approx_of_submodularityDeviation`:
  Lemma `lem:sub-dev-func`.
* `greedy_approx_of_submodularityDeviation_add_mul`,
  `greedy_approx_of_submodularityDeviation_add_mul_div`: Appendix Lemma `lem:sub-dev-func-gen`.
* `greedy_approx_warmStart`, `greedy_approx_bicriteria`: Section 3.2.2 warm-start / bicriteria.
* `phi_strictAntiOn_Ioi`, `effectiveDegreeR0_strictAntiOn`, `approxFactor_R0_strictMonoOn`:
  Section 3.2.1 monotonicity analysis.
* `computeApproxFactor`, `le_computeApproxFactor`: Algorithm 2 (`alg:approx`).
-/

public section

open Cslib.Algorithms.Lean.Submodular Cslib.GameTheory.Network

namespace Papers.arxiv_2410_19205

/-! ## Section 2.2: Non-Submodularity and Non-Supermodularity of `π` (Figure 1) -/

section Counterexamples

/-- The 5-vertex deterministic network of Figure 1a (`main.tex:254-256`):
seed `0` connects to `1, 2`, and both `1` and `2` connect to targets `3, 4`. -/
def notSubDigraph : Digraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨ ((u = 1 ∨ u = 2) ∧ (v = 3 ∨ v = 4))

/-- Deterministic Independent Cascade model on `notSubDigraph` (all edges have probability `1`). -/
noncomputable def notSubIC : IndependentCascadeModel notSubDigraph where
  edgeProb u v := by classical exact if notSubDigraph.Adj u v then 1 else 0
  edgeProb_nonneg u v := by classical split_ifs <;> linarith
  edgeProb_le_one u v := by classical split_ifs <;> linarith
  edgeProb_eq_zero_of_not_adj u v h := by classical simp [h]

private lemma notSubIC_det (u v : Fin 5) (h : notSubDigraph.Adj u v) :
    notSubIC.edgeProb u v = 1 := by
  classical
  simp [notSubIC, h]

private lemma liveReachable_notSub :
    liveReachable notSubDigraph {0} = Finset.univ := by
  ext v
  simp only [mem_liveReachable, Finset.mem_singleton, exists_eq_left, Finset.mem_univ, iff_true]
  fin_cases v
  · exact .refl
  · exact Relation.ReflTransGen.single (by simp [notSubDigraph])
  · exact Relation.ReflTransGen.single (by simp [notSubDigraph])
  · exact (Relation.ReflTransGen.single (b := (1 : Fin 5)) (by simp [notSubDigraph])).tail
      (by simp [notSubDigraph])
  · exact (Relation.ReflTransGen.single (b := (1 : Fin 5)) (by simp [notSubDigraph])).tail
      (by simp [notSubDigraph])

private lemma savedNodes_notSub_one :
    savedNodes notSubDigraph {0} {1} = {1} := by
  ext v
  simp only [mem_savedNodes, liveReachable_notSub, Finset.mem_univ, true_and, Finset.mem_singleton]
  fin_cases v
  · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, iff_false, not_not]
    exact mem_survivingNodes.mpr ⟨0, by simp, .refl⟩
  · simp only [Fin.mk_one, Fin.isValue, iff_true]
    exact notMem_survivingNodes_of_mem (by simp)
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, iff_false, not_not]
    exact mem_survivingNodes.mpr ⟨0, by simp,
      Relation.ReflTransGen.single ⟨by simp [notSubDigraph], by simp, by simp⟩⟩
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, iff_false, not_not]
    exact mem_survivingNodes.mpr ⟨0, by simp,
      (Relation.ReflTransGen.single (b := (2 : Fin 5))
        ⟨by simp [notSubDigraph], by simp, by simp⟩).tail
        ⟨by simp [notSubDigraph], by simp, by simp⟩⟩
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, iff_false, not_not]
    exact mem_survivingNodes.mpr ⟨0, by simp,
      (Relation.ReflTransGen.single (b := (2 : Fin 5))
        ⟨by simp [notSubDigraph], by simp, by simp⟩).tail
        ⟨by simp [notSubDigraph], by simp, by simp⟩⟩

private lemma savedNodes_notSub_two :
    savedNodes notSubDigraph {0} {2} = {2} := by
  ext v
  simp only [mem_savedNodes, liveReachable_notSub, Finset.mem_univ, true_and, Finset.mem_singleton]
  fin_cases v
  · simp only [Fin.zero_eta, Fin.isValue, Fin.reduceEq, iff_false, not_not]
    exact mem_survivingNodes.mpr ⟨0, by simp, .refl⟩
  · simp only [Fin.mk_one, Fin.isValue, Fin.reduceEq, iff_false, not_not]
    exact mem_survivingNodes.mpr ⟨0, by simp,
      Relation.ReflTransGen.single ⟨by simp [notSubDigraph], by simp, by simp⟩⟩
  · simp only [Fin.reduceFinMk, Fin.isValue, iff_true]
    exact notMem_survivingNodes_of_mem (by simp)
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, iff_false, not_not]
    exact mem_survivingNodes.mpr ⟨0, by simp,
      (Relation.ReflTransGen.single (b := (1 : Fin 5))
        ⟨by simp [notSubDigraph], by simp, by simp⟩).tail
        ⟨by simp [notSubDigraph], by simp, by simp⟩⟩
  · simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, iff_false, not_not]
    exact mem_survivingNodes.mpr ⟨0, by simp,
      (Relation.ReflTransGen.single (b := (1 : Fin 5))
        ⟨by simp [notSubDigraph], by simp, by simp⟩).tail
        ⟨by simp [notSubDigraph], by simp, by simp⟩⟩

private lemma savedNodes_notSub_one_two :
    savedNodes notSubDigraph {0} {1, 2} = {1, 2, 3, 4} := by
  ext v
  simp only [mem_savedNodes, liveReachable_notSub, Finset.mem_univ, true_and]
  have hzero : ∀ w : Fin 5,
      Relation.ReflTransGen (removeNodes notSubDigraph {1, 2}).Adj 0 w → w = 0 := by
    intro w hp
    induction hp with
    | refl => rfl
    | tail _ hadj ih =>
      subst ih
      rcases hadj with ⟨hadj, _, hnot⟩
      rcases hadj with ⟨_, rfl | rfl⟩ | ⟨h0 | h0, _⟩
      · exact False.elim (hnot (by simp))
      · exact False.elim (hnot (by simp))
      · exact False.elim (by simp at h0)
      · exact False.elim (by simp at h0)
  fin_cases v
  · simp only [Fin.zero_eta, Fin.isValue, Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq,
      or_self, iff_false, not_not]
    exact mem_survivingNodes.mpr ⟨0, by simp, .refl⟩
  · simp only [Fin.mk_one, Fin.isValue, Finset.mem_insert, Finset.mem_singleton, true_or, iff_true]
    exact notMem_survivingNodes_of_mem (by simp)
  · simp only [Fin.reduceFinMk, Fin.isValue, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, true_or, or_true, iff_true]
    exact notMem_survivingNodes_of_mem (by simp)
  · simp only [Fin.reduceFinMk, Fin.isValue, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, true_or, or_true, iff_true]
    rw [mem_survivingNodes]
    rintro ⟨s, hs, hp⟩
    have hs0 : s = 0 := by simpa using (Finset.mem_sdiff.mp hs).1
    subst hs0
    have h3 := hzero 3 hp
    simp at h3
  · simp only [Fin.reduceFinMk, Fin.isValue, Finset.mem_insert, Finset.mem_singleton,
      Fin.reduceEq, or_true, iff_true]
    rw [mem_survivingNodes]
    rintro ⟨s, hs, hp⟩
    have hs0 : s = 0 := by simpa using (Finset.mem_sdiff.mp hs).1
    subst hs0
    have h4 := hzero 4 hp
    simp at h4

/-- Exact objective values on Figure 1a (`main.tex:255`):
`π(∅) = 0`, `π({1}) = 1`, `π({2}) = 1`, `π({1, 2}) = 4`. -/
theorem notSub_values :
    immunizationObj notSubIC (fun _ ↦ 1) {0} ∅ = 0 ∧
    immunizationObj notSubIC (fun _ ↦ 1) {0} {1} = 1 ∧
    immunizationObj notSubIC (fun _ ↦ 1) {0} {2} = 1 ∧
    immunizationObj notSubIC (fun _ ↦ 1) {0} {1, 2} = 4 := by
  refine ⟨immunizationObj_empty _ _ _, ?_, ?_, ?_⟩
  · rw [immunizationObj_deterministic notSubIC notSubIC_det, savedNodes_notSub_one]; simp
  · rw [immunizationObj_deterministic notSubIC notSubIC_det, savedNodes_notSub_two]; simp
  · rw [immunizationObj_deterministic notSubIC notSubIC_det, savedNodes_notSub_one_two]
    norm_num

/-- Non-submodularity of the immunization objective `π` (Section 2.2, Figure 1a,
`main.tex:254-256`). -/
theorem immunizationObj_not_submodular :
    ¬ IsSubmodular (immunizationObj notSubIC (fun _ ↦ 1) {0}) := by
  intro hsub
  have hlat := hsub ({1} : Finset (Fin 5)) ({2} : Finset (Fin 5))
  have hunion : ({1} : Finset (Fin 5)) ∪ {2} = {1, 2} := rfl
  have hinter : ({1} : Finset (Fin 5)) ∩ {2} = ∅ := by decide
  rw [hunion, hinter] at hlat
  rcases notSub_values with ⟨h0, h1, h2, h12⟩
  linarith

/-- The `(3 + a)`-vertex deterministic chain-star network of Figure 1b (`main.tex:258`):
seed `0 → 1 → 2` and `2 → 3 + j` for each `j < a`. -/
def notSupDigraph (a : ℕ) : Digraph (Fin (3 + a)) where
  Adj u v :=
    (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ 3 ≤ v.val)

/-- Deterministic Independent Cascade model on `notSupDigraph a`. -/
noncomputable def notSupIC (a : ℕ) : IndependentCascadeModel (notSupDigraph a) where
  edgeProb u v := by classical exact if (notSupDigraph a).Adj u v then 1 else 0
  edgeProb_nonneg u v := by classical split_ifs <;> linarith
  edgeProb_le_one u v := by classical split_ifs <;> linarith
  edgeProb_eq_zero_of_not_adj u v h := by classical simp [h]

private lemma notSupIC_det (a : ℕ) (u v : Fin (3 + a)) (h : (notSupDigraph a).Adj u v) :
    (notSupIC a).edgeProb u v = 1 := by
  classical
  simp [notSupIC, h]

private lemma liveReachable_notSup (a : ℕ) :
    liveReachable (notSupDigraph a) {⟨0, by omega⟩} = Finset.univ := by
  ext v
  simp only [mem_liveReachable, Finset.mem_singleton, exists_eq_left, Finset.mem_univ, iff_true]
  let v0 : Fin (3 + a) := ⟨0, by omega⟩
  let v1 : Fin (3 + a) := ⟨1, by omega⟩
  let v2 : Fin (3 + a) := ⟨2, by omega⟩
  have h01 : (notSupDigraph a).Adj v0 v1 := Or.inl ⟨rfl, rfl⟩
  have h12 : (notSupDigraph a).Adj v1 v2 := Or.inr (Or.inl ⟨rfl, rfl⟩)
  by_cases h0 : v.val = 0
  · have hv : v = v0 := Fin.ext h0
    rw [hv]
  · by_cases h1 : v.val = 1
    · have hv : v = v1 := Fin.ext h1
      rw [hv]; exact Relation.ReflTransGen.single h01
    · by_cases h2 : v.val = 2
      · have hv : v = v2 := Fin.ext h2
        rw [hv]; exact (Relation.ReflTransGen.single h01).tail h12
      · have h2v : (notSupDigraph a).Adj v2 v := Or.inr (Or.inr ⟨rfl, by omega⟩)
        exact ((Relation.ReflTransGen.single h01).tail h12).tail h2v

private lemma savedNodes_notSup_one (a : ℕ) :
    savedNodes (notSupDigraph a) {⟨0, by omega⟩} {⟨1, by omega⟩} =
      Finset.univ.erase ⟨0, by omega⟩ := by
  have hpath : ∀ w : Fin (3 + a),
      Relation.ReflTransGen (removeNodes (notSupDigraph a) {⟨1, by omega⟩}).Adj
        ⟨0, by omega⟩ w → w = ⟨0, by omega⟩ := by
    intro w hp
    induction hp with
    | refl => rfl
    | tail _ hadj ih =>
      subst ih
      rcases hadj with ⟨hadj, _, hnot⟩
      rcases hadj with ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
      · exact False.elim (hnot (Finset.mem_singleton.mpr (Fin.ext h1)))
      · simp at h0
      · simp at h0
  ext v
  simp only [mem_savedNodes, liveReachable_notSup, Finset.mem_univ, true_and,
    Finset.mem_erase, and_true]
  constructor
  · intro hv heq
    subst heq
    exact hv (mem_survivingNodes.mpr ⟨⟨0, by omega⟩, by simp [Fin.ext_iff], .refl⟩)
  · intro hne hs
    rcases mem_survivingNodes.mp hs with ⟨s, hs0, hp⟩
    have hseq : s = ⟨0, by omega⟩ := by simpa using (Finset.mem_sdiff.mp hs0).1
    subst hseq
    exact hne (hpath v hp)

private lemma savedNodes_notSup_two (a : ℕ) :
    savedNodes (notSupDigraph a) {⟨0, by omega⟩} {⟨2, by omega⟩} =
      (Finset.univ.erase ⟨0, by omega⟩).erase ⟨1, by omega⟩ := by
  have hpath : ∀ w : Fin (3 + a),
      Relation.ReflTransGen (removeNodes (notSupDigraph a) {⟨2, by omega⟩}).Adj
        ⟨0, by omega⟩ w → w = ⟨0, by omega⟩ ∨ w = ⟨1, by omega⟩ := by
    intro w hp
    induction hp with
    | refl => exact Or.inl rfl
    | tail _ hadj ih =>
      rcases ih with rfl | rfl
      · rcases hadj with ⟨hadj, _, _⟩
        rcases hadj with ⟨_, h1⟩ | ⟨h0, _⟩ | ⟨h0, _⟩
        · exact Or.inr (Fin.ext h1)
        · simp at h0
        · simp at h0
      · rcases hadj with ⟨hadj, _, hnot⟩
        rcases hadj with ⟨h1, _⟩ | ⟨_, h2⟩ | ⟨h1, _⟩
        · simp at h1
        · exact False.elim (hnot (Finset.mem_singleton.mpr (Fin.ext h2)))
        · simp at h1
  ext v
  simp only [mem_savedNodes, liveReachable_notSup, Finset.mem_univ, true_and,
    Finset.mem_erase, and_true]
  constructor
  · intro hv
    refine ⟨?_, ?_⟩
    · intro h1; subst h1
      exact hv (mem_survivingNodes.mpr ⟨⟨0, by omega⟩, by simp [Fin.ext_iff],
        Relation.ReflTransGen.single ⟨Or.inl ⟨rfl, rfl⟩, by simp [Fin.ext_iff],
          by simp [Fin.ext_iff]⟩⟩)
    · intro h0; subst h0
      exact hv (mem_survivingNodes.mpr ⟨⟨0, by omega⟩, by simp [Fin.ext_iff], .refl⟩)
  · rintro ⟨hne1, hne0⟩ hs
    rcases mem_survivingNodes.mp hs with ⟨s, hs0, hp⟩
    have hseq : s = ⟨0, by omega⟩ := by simpa using (Finset.mem_sdiff.mp hs0).1
    subst hseq
    rcases hpath v hp with h0 | h1
    · exact hne0 h0
    · exact hne1 h1

private lemma savedNodes_notSup_one_two (a : ℕ) :
    savedNodes (notSupDigraph a) {⟨0, by omega⟩} {⟨1, by omega⟩, ⟨2, by omega⟩} =
      Finset.univ.erase ⟨0, by omega⟩ := by
  apply Finset.Subset.antisymm
  · intro v hv
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ v⟩
    intro h0; subst h0
    have hsurv : (⟨0, by omega⟩ : Fin (3 + a)) ∈
        survivingNodes (notSupDigraph a) {⟨0, by omega⟩} {⟨1, by omega⟩, ⟨2, by omega⟩} :=
      mem_survivingNodes.mpr ⟨⟨0, by omega⟩, by simp [Fin.ext_iff], .refl⟩
    exact (mem_savedNodes.mp hv).2 hsurv
  · rw [← savedNodes_notSup_one a]
    exact monotone_savedNodes (notSupDigraph a) {⟨0, by omega⟩}
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))

/-- Exact objective values on Figure 1b (`main.tex:258`) for any `a : ℕ`:
`π(∅) = 0`, `π({1}) = 2 + a`, `π({2}) = 1 + a`, `π({1, 2}) = 2 + a`. -/
theorem notSup_values (a : ℕ) :
    immunizationObj (notSupIC a) (fun _ ↦ 1) {⟨0, by omega⟩} ∅ = 0 ∧
    immunizationObj (notSupIC a) (fun _ ↦ 1) {⟨0, by omega⟩} {⟨1, by omega⟩} = 2 + a ∧
    immunizationObj (notSupIC a) (fun _ ↦ 1) {⟨0, by omega⟩} {⟨2, by omega⟩} = 1 + a ∧
    immunizationObj (notSupIC a) (fun _ ↦ 1) {⟨0, by omega⟩}
      {⟨1, by omega⟩, ⟨2, by omega⟩} = 2 + a := by
  refine ⟨immunizationObj_empty _ _ _, ?_, ?_, ?_⟩
  · rw [immunizationObj_deterministic (notSupIC a) (notSupIC_det a), savedNodes_notSup_one]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have h : 3 + a - 1 = 2 + a := by omega
    rw [h]; push_cast; ring
  · rw [immunizationObj_deterministic (notSupIC a) (notSupIC_det a), savedNodes_notSup_two]
    have hmem : (⟨1, by omega⟩ : Fin (3 + a)) ∈ Finset.univ.erase ⟨0, by omega⟩ := by
      simp [Fin.ext_iff]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one, Finset.card_erase_of_mem hmem,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have h : 3 + a - 1 - 1 = 1 + a := by omega
    rw [h]; push_cast; ring
  · rw [immunizationObj_deterministic (notSupIC a) (notSupIC_det a), savedNodes_notSup_one_two]
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one,
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have h : 3 + a - 1 = 2 + a := by omega
    rw [h]; push_cast; ring

/-- Non-supermodularity of the immunization objective `π` (Section 2.2, Figure 1b, `main.tex:258`),
for every `a : ℕ`. -/
theorem immunizationObj_not_supermodular (a : ℕ) :
    ¬ IsSupermodular (immunizationObj (notSupIC a) (fun _ ↦ 1) {⟨0, by omega⟩}) := by
  intro hsup
  let v₁ : Fin (3 + a) := ⟨1, by omega⟩
  let v₂ : Fin (3 + a) := ⟨2, by omega⟩
  have hlat := hsup ({v₁} : Finset (Fin (3 + a))) ({v₂} : Finset (Fin (3 + a)))
  have hunion : ({v₁} : Finset (Fin (3 + a))) ∪ {v₂} = {v₁, v₂} := rfl
  have hinter : ({v₁} : Finset (Fin (3 + a))) ∩ {v₂} = ∅ := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
    intro hx1 hx2
    have h12 : v₁ = v₂ := hx1.symm.trans hx2
    simp [v₁, v₂, Fin.ext_iff] at h12
  rw [hunion, hinter] at hlat
  rcases notSup_values a with ⟨h0, h1, h2, h12⟩
  have ha : (0 : ℝ) ≤ (a : ℝ) := Nat.cast_nonneg a
  linarith

end Counterexamples

/-! ## Section 3 & Appendix A.1.1: Greedy Bounds under Submodularity Deviation -/

section SubmodularityDeviation

/-- Remark (`main.tex:374, 826`): every submodular function satisfies the submodularity-deviation
inequality Eq. (4) with `α = 0` (and `β = 0`). -/
theorem submodular_satisfies_deviation_zero {α : Type*} [DecidableEq α] {f : Finset α → ℝ}
    (hf : IsSubmodular f) (hmono : Monotone f) (S_star S : Finset α) :
    (1 - (0 : ℝ)) * (f (S_star ∪ S) - f S) ≤ ∑ v ∈ S_star, (f (insert v S) - f S) := by
  rw [sub_zero, one_mul, Finset.union_comm]
  have h1 := hf.sub_le_sum_marginalGain_sdiff S S_star
  have h2 : ∑ v ∈ S_star \ S, marginalGain f S v ≤ ∑ v ∈ S_star, marginalGain f S v :=
    Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset fun v _ _ ↦
      marginalGain_nonneg_of_monotone hmono S v
  exact le_trans h1 h2

/-- Master warm-start greedy recurrence under multiplicative (`α`) and additive (`β`)
submodularity deviation. Covers Lemma `lem:sub-dev-func`, Appendix Lemma `lem:sub-dev-func-gen`,
and the Section 3.2.2 warm-start / bicriteria variants. -/
theorem greedy_approx_warmStart_add_mul {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {S_star : Finset α} {k m : ℕ} {S : ℕ → Finset α}
    (hmono : Monotone f) (hS0 : 0 ≤ f (S 0))
    (hstep_sub : ∀ i < m, S i ⊆ S (i + 1))
    (hstep_max : ∀ i < m, ∀ v ∈ S_star, f (insert v (S i)) ≤ f (S (i + 1)))
    (hk : 0 < k) (hcard : S_star.card ≤ k)
    {a_param b_param : ℝ} (ha0 : 0 ≤ a_param) (ha1 : a_param < 1)
    (hdev : ∀ i < m,
      (1 - a_param) * (f (S_star ∪ S i) - f (S i)) ≤
        (∑ v ∈ S_star, (f (insert v (S i)) - f (S i))) + b_param) :
    (1 - Real.exp (-((m : ℝ) / k) * (1 - a_param))) *
        (f S_star - b_param / (1 - a_param)) ≤ f (S m) := by
  set c : ℝ := (1 - a_param) / k
  have hkpos : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1a : 0 < 1 - a_param := by linarith
  have hc0 : 0 ≤ c := div_nonneg h1a.le hkpos.le
  have hc1 : c ≤ 1 := by
    rw [div_le_one hkpos]
    have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h1mc0 : 0 ≤ 1 - c := by linarith
  set A : ℝ := f S_star - b_param / (1 - a_param)
  have hrec : ∀ i ≤ m, (1 - (1 - c) ^ i) * A ≤ f (S i) := by
    intro i hi
    induction i with
    | zero =>
      simp only [pow_zero, sub_self, zero_mul]
      exact hS0
    | succ j ih =>
      have hj : j < m := Nat.lt_of_succ_le hi
      have ihj := ih (Nat.le_of_lt hj)
      have hdevj := hdev j hj
      have hmono_step : 0 ≤ f (S (j + 1)) - f (S j) :=
        sub_nonneg.mpr (hmono (hstep_sub j hj))
      have hsum : ∑ v ∈ S_star, (f (insert v (S j)) - f (S j)) ≤
          (k : ℝ) * (f (S (j + 1)) - f (S j)) := by
        calc ∑ v ∈ S_star, (f (insert v (S j)) - f (S j))
            ≤ ∑ _v ∈ S_star, (f (S (j + 1)) - f (S j)) :=
              Finset.sum_le_sum fun v hv ↦ sub_le_sub_right (hstep_max j hj v hv) _
          _ = (S_star.card : ℝ) * (f (S (j + 1)) - f (S j)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (k : ℝ) * (f (S (j + 1)) - f (S j)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hmono_step
      have hmonU : f S_star ≤ f (S_star ∪ S j) := hmono Finset.subset_union_left
      have hkey : (1 - a_param) * (f S_star - f (S j)) ≤
          (k : ℝ) * (f (S (j + 1)) - f (S j)) + b_param := by
        have hmul : (1 - a_param) * (f S_star - f (S j)) ≤
            (1 - a_param) * (f (S_star ∪ S j) - f (S j)) :=
          mul_le_mul_of_nonneg_left (sub_le_sub_right hmonU _) h1a.le
        linarith
      have hstep_ineq : (1 - c) * f (S j) + c * A ≤ f (S (j + 1)) := by
        have hdiv : c * (f S_star - f (S j)) - b_param / k ≤ f (S (j + 1)) - f (S j) := by
          have h1 : ((1 - a_param) * (f S_star - f (S j)) - b_param) / k ≤
              ((k : ℝ) * (f (S (j + 1)) - f (S j))) / k :=
            div_le_div_of_nonneg_right (by linarith) hkpos.le
          rw [mul_div_cancel_left₀ _ hkpos.ne'] at h1
          have h2 : ((1 - a_param) * (f S_star - f (S j)) - b_param) / k =
              c * (f S_star - f (S j)) - b_param / k := by
            simp only [c]; ring
          linarith
        have hcb : c * (b_param / (1 - a_param)) = b_param / k := by
          simp only [c]
          field_simp [h1a.ne', hkpos.ne']
        have halg : (1 - c) * f (S j) + c * A =
            f (S j) + c * (f S_star - f (S j)) - b_param / k := by
          simp only [A]
          linarith [hcb]
        linarith
      have hmul_ih : (1 - c) * ((1 - (1 - c) ^ j) * A) ≤ (1 - c) * f (S j) :=
        mul_le_mul_of_nonneg_left ihj h1mc0
      have hid : (1 - (1 - c) ^ (j + 1)) * A = (1 - c) * ((1 - (1 - c) ^ j) * A) + c * A := by
        ring
      linarith
  have hpow : (1 - c) ^ m ≤ Real.exp (-((m : ℝ) / k) * (1 - a_param)) := by
    have h1 : 1 - c ≤ Real.exp (-c) := by linarith [Real.add_one_le_exp (-c)]
    have h2 : (1 - c) ^ m ≤ (Real.exp (-c)) ^ m := pow_le_pow_left₀ h1mc0 h1 m
    rw [← Real.exp_nat_mul] at h2
    have hexp : (m : ℝ) * (-c) = -((m : ℝ) / k) * (1 - a_param) := by
      simp only [c]; ring
    rwa [hexp] at h2
  have hSm_nonneg : 0 ≤ f (S m) := by
    have hsub0 : S 0 ⊆ S m := by
      clear hrec hdev hstep_max hpow
      induction m with
      | zero => exact Finset.Subset.rfl
      | succ j ih =>
        exact Finset.Subset.trans (ih (fun i hi ↦ hstep_sub i (Nat.lt_succ_of_lt hi)))
          (hstep_sub j (Nat.lt_succ_self j))
    exact le_trans hS0 (hmono hsub0)
  by_cases hA : 0 ≤ A
  · calc (1 - Real.exp (-((m : ℝ) / k) * (1 - a_param))) * A
        ≤ (1 - (1 - c) ^ m) * A := mul_le_mul_of_nonneg_right (by linarith) hA
      _ ≤ f (S m) := hrec m le_rfl
  · push Not at hA
    have hfac : 0 ≤ 1 - Real.exp (-((m : ℝ) / k) * (1 - a_param)) := by
      have harg : -((m : ℝ) / k) * (1 - a_param) ≤ 0 := by
        have hmk : 0 ≤ (m : ℝ) / k := div_nonneg (Nat.cast_nonneg m) hkpos.le
        nlinarith
      linarith [Real.exp_le_one_iff.mpr harg]
    have hneg : (1 - Real.exp (-((m : ℝ) / k) * (1 - a_param))) * A ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hfac hA.le
    linarith

/-- **Appendix Lemma `lem:sub-dev-func-gen`** (`main.tex:815-824`, un-divided form):
for any monotone set function with `f(∅) = 0` satisfying Eq. (15) with `0 ≤ α < 1`,
every `k`-step greedy sequence satisfies
`f(S_k) ≥ (1 - exp(-(1 - α))) · (f(S*) - β / (1 - α))`. -/
theorem greedy_approx_of_submodularityDeviation_add_mul {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {U S_star : Finset α} {k : ℕ} {S : ℕ → Finset α}
    (hmono : Monotone f) (hf0 : f ∅ = 0)
    (hG : IsGreedySequence f U k S) (hsub : S_star ⊆ U)
    (hk : 0 < k) (hcard : S_star.card ≤ k)
    {a_param b_param : ℝ} (ha0 : 0 ≤ a_param) (ha1 : a_param < 1)
    (hdev : ∀ T : Finset α,
      (1 - a_param) * (f (S_star ∪ T) - f T) ≤
        (∑ v ∈ S_star, (f (insert v T) - f T)) + b_param) :
    (1 - Real.exp (-(1 - a_param))) * (f S_star - b_param / (1 - a_param)) ≤ f (S k) := by
  have h := greedy_approx_warmStart_add_mul (S := S) (m := k) hmono
    (by rw [hG.init, hf0])
    (fun i hi ↦ hG.subset_step hi)
    (fun i hi v hv ↦ hG.le_step hi (hsub hv))
    hk hcard ha0 ha1 (fun i _ ↦ hdev (S i))
  have hkk : ((k : ℝ) / k) = 1 := div_self (Nat.cast_ne_zero.mpr hk.ne')
  simpa [hkk] using h

/-- **Appendix Lemma `lem:sub-dev-func-gen`** (Eq. (16), `main.tex:821-823`, divided form):
under the additional guard `0 < f(S*)`,
`f(S_k) ≥ (1 - exp(-(1 - α))) · (1 - β / ((1 - α) · f(S*))) · f(S*)`. -/
theorem greedy_approx_of_submodularityDeviation_add_mul_div {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {U S_star : Finset α} {k : ℕ} {S : ℕ → Finset α}
    (hmono : Monotone f) (hf0 : f ∅ = 0)
    (hG : IsGreedySequence f U k S) (hsub : S_star ⊆ U)
    (hk : 0 < k) (hcard : S_star.card ≤ k) (hOpt : 0 < f S_star)
    {a_param b_param : ℝ} (ha0 : 0 ≤ a_param) (ha1 : a_param < 1)
    (hdev : ∀ T : Finset α,
      (1 - a_param) * (f (S_star ∪ T) - f T) ≤
        (∑ v ∈ S_star, (f (insert v T) - f T)) + b_param) :
    (1 - Real.exp (-(1 - a_param))) *
        (1 - b_param / ((1 - a_param) * f S_star)) * f S_star ≤ f (S k) := by
  have h := greedy_approx_of_submodularityDeviation_add_mul hmono hf0 hG hsub hk hcard
    ha0 ha1 hdev
  have h1a : (1 - a_param) ≠ 0 := by linarith
  have heq : (1 - Real.exp (-(1 - a_param))) *
      (1 - b_param / ((1 - a_param) * f S_star)) * f S_star =
      (1 - Real.exp (-(1 - a_param))) * (f S_star - b_param / (1 - a_param)) := by
    field_simp [h1a, hOpt.ne']
  linarith

/-- **Lemma `lem:sub-dev-func` (Submodularity Deviation)** (`main.tex:363-372`):
for any monotone set function with `f(∅) = 0` satisfying Eq. (4) with `α ≥ 0`, every `k`-step
greedy sequence satisfies `f(S_k) ≥ (1 - exp(-(1 - α))) · f(S*)`. -/
theorem greedy_approx_of_submodularityDeviation {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {U S_star : Finset α} {k : ℕ} {S : ℕ → Finset α}
    (hmono : Monotone f) (hf0 : f ∅ = 0)
    (hG : IsGreedySequence f U k S) (hsub : S_star ⊆ U)
    (hcard : S_star.card ≤ k)
    {a_param : ℝ} (ha0 : 0 ≤ a_param)
    (hdev : ∀ T : Finset α,
      (1 - a_param) * (f (S_star ∪ T) - f T) ≤ ∑ v ∈ S_star, (f (insert v T) - f T)) :
    (1 - Real.exp (-(1 - a_param))) * f S_star ≤ f (S k) := by
  by_cases hk0 : k = 0
  · subst hk0
    have hS0 : S_star = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp hcard)
    rw [hS0, hG.init, hf0, mul_zero]
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    by_cases ha1 : a_param < 1
    · have h := greedy_approx_of_submodularityDeviation_add_mul (b_param := 0) hmono hf0 hG hsub
        hk hcard ha0 ha1 (fun T ↦ by simpa using hdev T)
      simpa using h
    · push Not at ha1
      have hfac : 1 - Real.exp (-(1 - a_param)) ≤ 0 := by
        have harg : 0 ≤ -(1 - a_param) := by linarith
        linarith [Real.one_le_exp harg]
      have hOpt0 : 0 ≤ f S_star := by rw [← hf0]; exact hmono (Finset.empty_subset _)
      have hSk0 : 0 ≤ f (S k) := by rw [← hf0]; exact hmono (Finset.empty_subset _)
      nlinarith

/-- Deterministic `Cslib` specialization of **Lemma `lem:sub-dev-func`** (`main.tex:363-372`) for
`submodularGreedy`. -/
theorem submodularGreedy_approx_of_submodularityDeviation {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} (hmono : Monotone f) (hf0 : f ∅ = 0) (xs : List α) (k : ℕ)
    {S_star : Finset α} (hsub : S_star ⊆ xs.toFinset) (hcard : S_star.card ≤ k)
    {a_param : ℝ} (ha0 : 0 ≤ a_param)
    (hdev : ∀ T : Finset α,
      (1 - a_param) * (f (S_star ∪ T) - f T) ≤ ∑ v ∈ S_star, (f (insert v T) - f T)) :
    (1 - Real.exp (-(1 - a_param))) * f S_star ≤ f (greedySet f xs k) :=
  greedy_approx_of_submodularityDeviation hmono hf0
    (isGreedySequence_submodularGreedy hmono xs k) hsub hcard ha0 hdev

/-- Warm-start greedy bound (abstract form of Section 3.2.2 Eq. (14), `main.tex:582`):
starting from a pre-selected set `S 0` of size `n_s < k` and running `k - n_s` greedy steps under
multiplicative submodularity deviation `a_param ∈ [0, 1)` gives approximation factor
`1 - exp(-(1 - n_s / k) * (1 - a_param))`. -/
theorem greedy_approx_warmStart {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {S_star : Finset α} {k n_s : ℕ} {S : ℕ → Finset α}
    (hmono : Monotone f) (hS0 : 0 ≤ f (S 0))
    (hstep_sub : ∀ i < k - n_s, S i ⊆ S (i + 1))
    (hstep_max : ∀ i < k - n_s, ∀ v ∈ S_star, f (insert v (S i)) ≤ f (S (i + 1)))
    (hns : n_s < k) (hcard : S_star.card ≤ k)
    {a_param : ℝ} (ha0 : 0 ≤ a_param) (ha1 : a_param < 1)
    (hdev : ∀ i < k - n_s,
      (1 - a_param) * (f (S_star ∪ S i) - f (S i)) ≤
        ∑ v ∈ S_star, (f (insert v (S i)) - f (S i))) :
    (1 - Real.exp (-(1 - (n_s : ℝ) / k) * (1 - a_param))) * f S_star ≤ f (S (k - n_s)) := by
  have hk : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le n_s) hns
  have h := greedy_approx_warmStart_add_mul (S := S) (m := k - n_s) (b_param := 0) hmono hS0
    hstep_sub hstep_max hk hcard ha0 ha1 (fun i hi ↦ by simpa using hdev i hi)
  have hcast : ((k - n_s : ℕ) : ℝ) / k = 1 - (n_s : ℝ) / k := by
    rw [Nat.cast_sub (Nat.le_of_lt hns)]
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hk.ne'
    field_simp [hk0]
  simpa [hcast] using h

/-- Bicriteria greedy bound (abstract form of Section 3.2.2, `main.tex:585`):
starting from a pre-selected set `S 0` of size `n_s` and running `k` greedy steps yields a set of
size at most `k + n_s` with value at least `(1 - exp(-(1 - a_param))) * f S_star`. -/
theorem greedy_approx_bicriteria {α : Type*} [DecidableEq α]
    {f : Finset α → ℝ} {S_star : Finset α} {k n_s : ℕ} {S : ℕ → Finset α}
    (hmono : Monotone f) (hS0 : 0 ≤ f (S 0)) (hcard0 : (S 0).card ≤ n_s)
    (hstep_sub : ∀ i < k, S i ⊆ S (i + 1))
    (hstep_card : ∀ i < k, (S (i + 1)).card ≤ (S i).card + 1)
    (hstep_max : ∀ i < k, ∀ v ∈ S_star, f (insert v (S i)) ≤ f (S (i + 1)))
    (hk : 0 < k) (hcard : S_star.card ≤ k)
    {a_param : ℝ} (ha0 : 0 ≤ a_param) (ha1 : a_param < 1)
    (hdev : ∀ i < k,
      (1 - a_param) * (f (S_star ∪ S i) - f (S i)) ≤
        ∑ v ∈ S_star, (f (insert v (S i)) - f (S i))) :
    (S k).card ≤ k + n_s ∧ (1 - Real.exp (-(1 - a_param))) * f S_star ≤ f (S k) := by
  constructor
  · have hbind : ∀ i ≤ k, (S i).card ≤ i + n_s := by
      intro i hi
      induction i with
      | zero => simpa using hcard0
      | succ j ih =>
        have hj : j < k := Nat.lt_of_succ_le hi
        have h1 := hstep_card j hj
        have h2 := ih (Nat.le_of_lt hj)
        omega
    exact hbind k le_rfl
  · have h := greedy_approx_warmStart_add_mul (S := S) (m := k) (b_param := 0) hmono hS0
      hstep_sub hstep_max hk hcard ha0 ha1 (fun i hi ↦ by simpa using hdev i hi)
    have hkk : ((k : ℝ) / k) = 1 := div_self (Nat.cast_ne_zero.mpr hk.ne')
    simpa [hkk] using h

end SubmodularityDeviation

/-! ## Section 3.2.1: Monotonicity of `φ(λ(d̄))` and `1 - exp(-φ(λ(d̄)))` w.r.t. `R_0` -/

section MonotonicityR0

/-- `φ(λ) = λ / (e^λ - 1)` is strictly decreasing on `(0, ∞)`. -/
theorem phi_strictAntiOn_Ioi : StrictAntiOn phi (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0) ?_ ?_
  · refine ContinuousOn.div continuousOn_id
      (Real.continuous_exp.continuousOn.sub continuousOn_const) ?_
    intro x hx
    have hx0 : 0 < x := hx
    linarith [Real.add_one_lt_exp hx0.ne']
  · intro x hx
    rw [interior_Ioi] at hx
    have hx0 : 0 < x := hx
    have hden : Real.exp x - 1 ≠ 0 := by linarith [Real.add_one_lt_exp hx0.ne']
    have hhd : HasDerivAt phi
        ((1 * (Real.exp x - 1) - x * Real.exp x) / (Real.exp x - 1) ^ 2) x := by
      have hfun : phi = fun lam ↦ lam / (Real.exp lam - 1) := funext phi_eq_div
      rw [hfun]
      exact (hasDerivAt_id x).div ((Real.hasDerivAt_exp x).sub_const 1) hden
    rw [hhd.deriv]
    refine div_neg_of_neg_of_pos ?_ (sq_pos_of_ne_zero hden)
    have hlt : 1 - x < Real.exp (-x) := by
      have h := Real.add_one_lt_exp (neg_ne_zero.mpr hx0.ne')
      linarith
    have hmul : (1 - x) * Real.exp x < Real.exp (-x) * Real.exp x :=
      mul_lt_mul_of_pos_right hlt (Real.exp_pos x)
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at hmul
    linarith

/-- Effective degree as a function of reproduction number `R0`, degree skew `s = d / d̄`, and
average degree `dbar` (`main.tex:556-557`): `(1 - R0 / dbar)^(-s * dbar / 2) - 1`. -/
noncomputable def effectiveDegreeR0 (R0 s dbar : ℝ) : ℝ :=
  (1 - R0 / dbar) ^ (-(s * dbar / 2)) - 1

/-- `effectiveDegreeR0 R0 s dbar` is strictly positive for `0 < R0 < dbar` and `0 < s`. -/
theorem effectiveDegreeR0_pos {R0 s dbar : ℝ} (hR0 : 0 < R0) (hs : 0 < s) (hd : R0 < dbar) :
    0 < effectiveDegreeR0 R0 s dbar := by
  unfold effectiveDegreeR0
  have hd0 : 0 < dbar := lt_trans hR0 hd
  have hbase_pos : 0 < 1 - R0 / dbar := by rw [sub_pos, div_lt_one hd0]; exact hd
  have hbase_lt1 : 1 - R0 / dbar < 1 := by linarith [div_pos hR0 hd0]
  have hexp : -(s * dbar / 2) < 0 := by linarith [div_pos (mul_pos hs hd0) two_pos]
  have h1 : (1 : ℝ) < (1 - R0 / dbar) ^ (-(s * dbar / 2)) :=
    Real.one_lt_rpow_of_pos_of_lt_one_of_neg hbase_pos hbase_lt1 hexp
  linarith

/-- `effectiveDegreeR0 R0 s` is strictly decreasing in average degree `dbar` on `(R0, ∞)`
(Section 3.2.1, `main.tex:556-559`). -/
theorem effectiveDegreeR0_strictAntiOn {R0 s : ℝ} (hR0 : 0 < R0) (hs : 0 < s) :
    StrictAntiOn (effectiveDegreeR0 R0 s) (Set.Ioi R0) := by
  let g : ℝ → ℝ := fun x ↦ -(s / 2) * (x * Real.log (1 - R0 / x))
  have hg_eq : ∀ x ∈ Set.Ioi R0, effectiveDegreeR0 R0 s x = Real.exp (g x) - 1 := by
    intro x hx
    have hx0 : 0 < x := lt_trans hR0 hx
    have hbase : 0 < 1 - R0 / x := by rw [sub_pos, div_lt_one hx0]; exact hx
    unfold effectiveDegreeR0
    rw [Real.rpow_def_of_pos hbase]
    congr 2; simp only [g]; ring
  have hg_anti : StrictAntiOn g (Set.Ioi R0) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioi R0) ?_ ?_
    · refine ContinuousOn.mul continuousOn_const (ContinuousOn.mul continuousOn_id ?_)
      refine ContinuousOn.log ?_ ?_
      · exact continuousOn_const.sub (continuousOn_const.div continuousOn_id fun x hx ↦
          (lt_trans hR0 hx).ne')
      · intro x hx
        have hx0 : 0 < x := lt_trans hR0 hx
        have hpos : 0 < 1 - R0 / x := by rw [sub_pos, div_lt_one hx0]; exact hx
        exact hpos.ne'
    · intro x hx
      rw [interior_Ioi] at hx
      have hx0 : 0 < x := lt_trans hR0 hx
      have hbase : 0 < 1 - R0 / x := by rw [sub_pos, div_lt_one hx0]; exact hx
      have hinner : HasDerivAt (fun y ↦ 1 - R0 / y) (R0 / x ^ 2) x := by
        have hinv : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(x ^ 2)⁻¹) x := hasDerivAt_inv hx0.ne'
        have h1 : HasDerivAt (fun y : ℝ ↦ R0 * y⁻¹) (R0 * -(x ^ 2)⁻¹) x := hinv.const_mul R0
        have h2 : HasDerivAt (fun y : ℝ ↦ (1 : ℝ) - R0 * y⁻¹) (0 - R0 * -(x ^ 2)⁻¹) x :=
          (hasDerivAt_const x (1 : ℝ)).sub h1
        have hfn : (fun y : ℝ ↦ (1 : ℝ) - R0 * y⁻¹) = (fun y : ℝ ↦ 1 - R0 / y) := by
          funext y; rw [div_eq_mul_inv]
        have hval : 0 - R0 * -(x ^ 2)⁻¹ = R0 / x ^ 2 := by ring
        rw [hfn, hval] at h2
        exact h2
      have hlog : HasDerivAt (fun y ↦ Real.log (1 - R0 / y)) ((R0 / x ^ 2) / (1 - R0 / x)) x :=
        hinner.log hbase.ne'
      have hprod : HasDerivAt (fun y ↦ y * Real.log (1 - R0 / y))
          (1 * Real.log (1 - R0 / x) + x * ((R0 / x ^ 2) / (1 - R0 / x))) x :=
        (hasDerivAt_id x).mul hlog
      have hg_deriv : HasDerivAt g
          (-(s / 2) * (1 * Real.log (1 - R0 / x) + x * ((R0 / x ^ 2) / (1 - R0 / x)))) x :=
        hprod.const_mul (-(s / 2))
      rw [hg_deriv.deriv]
      have hsimp : 1 * Real.log (1 - R0 / x) + x * ((R0 / x ^ 2) / (1 - R0 / x)) =
          Real.log (1 - R0 / x) + (R0 / x) / (1 - R0 / x) := by
        field_simp [hx0.ne', hbase.ne']
      rw [hsimp]
      have hpos_inner : 0 < Real.log (1 - R0 / x) + (R0 / x) / (1 - R0 / x) := by
        set y : ℝ := (1 - R0 / x)⁻¹
        have hy1 : 1 < y := one_lt_inv₀ hbase |>.mpr (by linarith [div_pos hR0 hx0])
        have hlogy : Real.log y < y - 1 := Real.log_lt_sub_one_of_pos (by linarith) hy1.ne'
        have hlog_inv : Real.log (1 - R0 / x) = -Real.log y := by
          simp only [y, Real.log_inv, neg_neg]
        have hxR : R0 < x := hx
        have hne : x - R0 ≠ 0 := by linarith
        have hy_sub : y - 1 = (R0 / x) / (1 - R0 / x) := by
          simp only [y]
          field_simp [hbase.ne', hne, hx0.ne']
          ring
        linarith
      nlinarith
  intro x hx y hy hxy
  rw [hg_eq x hx, hg_eq y hy]
  exact sub_lt_sub_right (Real.exp_lt_exp.mpr (hg_anti hx hy hxy)) 1

/-- `φ(λ(d̄))` is strictly increasing in average degree `d̄` on `(R0, ∞)` (Section 3.2.1,
`main.tex:559`). -/
theorem phi_R0_strictMonoOn {R0 s : ℝ} (hR0 : 0 < R0) (hs : 0 < s) :
    StrictMonoOn (fun dbar ↦ phi (effectiveDegreeR0 R0 s dbar)) (Set.Ioi R0) := by
  intro x hx y hy hxy
  exact phi_strictAntiOn_Ioi
    (effectiveDegreeR0_pos hR0 hs hy)
    (effectiveDegreeR0_pos hR0 hs hx)
    (effectiveDegreeR0_strictAntiOn hR0 hs hx hy hxy)

/-- The approximation factor `1 - exp(-φ(λ(d̄)))` is strictly **increasing** in average degree
`d̄` on `(R0, ∞)` (correcting the prose slip "decreasing" in `main.tex:559` and establishing the
`d̄ ≥ 10` lower bound intended there). -/
theorem approxFactor_R0_strictMonoOn {R0 s : ℝ} (hR0 : 0 < R0) (hs : 0 < s) :
    StrictMonoOn (fun dbar ↦ approxFactor (effectiveDegreeR0 R0 s dbar)) (Set.Ioi R0) := by
  intro x hx y hy hxy
  dsimp only
  rw [approxFactor_eq_one_sub_exp, approxFactor_eq_one_sub_exp]
  have hphi := phi_R0_strictMonoOn hR0 hs hx hy hxy
  have hexp : Real.exp (-phi (effectiveDegreeR0 R0 s y)) <
      Real.exp (-phi (effectiveDegreeR0 R0 s x)) :=
    Real.exp_lt_exp.mpr (neg_lt_neg hphi)
  linarith

/-- Consequence for `d̄ ≥ 10 > R0` (`main.tex:559`, with the missing minus sign restored inside
`exp`): the approximation factor at average degree `d̄ ≥ 10` is at least its value at `d̄ = 10`. -/
theorem approxFactor_R0_ten_le {R0 s dbar : ℝ} (hR0 : 0 < R0) (hs : 0 < s)
    (hR0_10 : R0 < 10) (hd10 : 10 ≤ dbar) :
    approxFactor (effectiveDegreeR0 R0 s 10) ≤ approxFactor (effectiveDegreeR0 R0 s dbar) := by
  rcases eq_or_lt_of_le hd10 with rfl | hlt
  · exact le_rfl
  · exact le_of_lt (approxFactor_R0_strictMonoOn hR0 hs hR0_10 (lt_trans hR0_10 hlt) hlt)

end MonotonicityR0

/-! ## Section 3.3: Computing the Optimized Approximation Factor (Algorithm 2) -/

section Algorithm2

/-- Single threshold term `1 - exp(-(1 - i / k) · φ(lam))` evaluated at 0-based index `i` in
Algorithm 2 (`alg:approx`, `main.tex:593-605`, where 1-based `i` gives `n_s = i - 1`). -/
noncomputable def thresholdApproxTerm (k i : ℕ) (lam : ℝ) : ℝ :=
  1 - Real.exp (-(1 - (i : ℝ) / k) * phi lam)

/-- Algorithm 2 (`alg:approx`, `main.tex:593-605`): given a list `L` of effective degrees (intended
sorted descending) and budget `k`, returns the maximum of `thresholdApproxTerm k i (L[i])` over
`0 ≤ i < min k L.length` (or `0` when `min k L.length = 0`). -/
noncomputable def computeApproxFactor (L : List ℝ) (k : ℕ) : ℝ :=
  if h : 0 < min k L.length then
    (Finset.range (min k L.length)).sup'
      (Finset.nonempty_range_iff.mpr h.ne')
      (fun i ↦ if hi : i < L.length then thresholdApproxTerm k i L[i] else 0)
  else 0

/-- Every threshold index `i < min k L.length` is bounded above by `computeApproxFactor L k`. -/
theorem le_computeApproxFactor (L : List ℝ) (k i : ℕ) (hi_k : i < k) (hi_L : i < L.length) :
    thresholdApproxTerm k i L[i] ≤ computeApproxFactor L k := by
  have hmin : i < min k L.length := lt_min hi_k hi_L
  have hpos : 0 < min k L.length := Nat.lt_of_le_of_lt (Nat.zero_le i) hmin
  unfold computeApproxFactor
  rw [dite_eq_left_of_eq_true (eq_true hpos)]
  have hle := Finset.le_sup'
    (f := fun j ↦ if hj : j < L.length then thresholdApproxTerm k j L[j] else 0)
    (Finset.mem_range.mpr hmin)
  rw [dite_eq_left_of_eq_true (eq_true hi_L)] at hle
  exact hle

/-- Whenever `0 < min k L.length`, `computeApproxFactor L k` is attained at some index
`i < min k L.length`. -/
theorem exists_eq_computeApproxFactor (L : List ℝ) (k : ℕ) (hk : 0 < k) (hL : 0 < L.length) :
    ∃ (i : ℕ) (hi_L : i < L.length), i < k ∧
      computeApproxFactor L k = thresholdApproxTerm k i L[i] := by
  have hpos : 0 < min k L.length := lt_min hk hL
  have hne : (Finset.range (min k L.length)).Nonempty := Finset.nonempty_range_iff.mpr hpos.ne'
  obtain ⟨i, hi_mem, hi_eq⟩ := Finset.exists_mem_eq_sup' hne
    (fun j ↦ if hj : j < L.length then thresholdApproxTerm k j L[j] else 0)
  have hi_min : i < min k L.length := Finset.mem_range.mp hi_mem
  have hi_k : i < k := lt_of_lt_of_le hi_min (Nat.min_le_left _ _)
  have hi_L : i < L.length := lt_of_lt_of_le hi_min (Nat.min_le_right _ _)
  refine ⟨i, hi_L, hi_k, ?_⟩
  unfold computeApproxFactor
  rw [dite_eq_left_of_eq_true (eq_true hpos), hi_eq, dite_eq_left_of_eq_true (eq_true hi_L)]

end Algorithm2

end Papers.arxiv_2410_19205
