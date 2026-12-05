module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Esme Bajo, Matthias Beck, Andrés R.
   Vindas-Meléndez, "$q$-Chromatic polynomials", arXiv:2403.19573,
   https://arxiv.org/abs/2403.19573. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.AcyclicOrientation
public import PaperLib.Combinatorics.Derangements.MajorIndex
public import Papers.arxiv_2403_19573.Defs
public import Papers.arxiv_2403_19573.MobiusAndUniqueness
public import Papers.arxiv_2403_19573.QBinomialAndChromaticNumber
public import Papers.arxiv_2403_19573.TreeExamples

import Mathlib.Tactic.Ring

/-!
# Leading Coefficients of $q$-Chromatic Polynomials on Trees

This module formalizes Section 4 of the paper (`cor:mobiusformula`, leaf deletion–contraction,
and `cor:c1T`; star maximality `rem:starleadingcoeff` is in `StarLeadingCoeff.lean`):

1. **Subset formula and integrality (`cor:mobiusformula`)**: the tree leading coefficient
   formula $c_T^\lambda(q) = (-1)^{|V|} (q^2 - q)^{\Lambda_V} \sum_{S \subseteq E}
   \prod_{C \in P(S)} (1 - q^{\Lambda_C})^{-1}$ for general positive weights $\lambda$, and
   integrality $[\Lambda_V]_q! \, c_T^\lambda(q) \in \mathbb{Z}[q]$.
2. **Leaf deletion–contraction recursion**: `leafDeleteTree`, `leafDeleteWeight`,
   `leafContractWeight`, the $A$-sum and $B$-sum identities, and the combined recursion for
   $[\Lambda_V]_q! \, c_T^\lambda(q)$ at a leaf $l$.
3. **Unweighted leading coefficient (`cor:c1T`)**: equivalence of the subset and major-index
   formulas for $c_T^{\mathbf{1}}(q)$ and nonnegativity of
   $q^{-d} [d]_q! \, c_T^{\mathbf{1}}(q) \in \mathbb{N}[q]$.

## Source correspondence

- `qchromatic.tex` (`arXiv:2403.19573v3`):
  - `cor:mobiusformula` and integrality (lines 779–792).
  - Leaf deletion–contraction remark (lines 794–831).
  - `cor:c1T` and $\mathbb{N}[q]$ nonnegativity (lines 836–847).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2403_19573

section WeightedMobiusFormula

private lemma sum_graphFlat_of_isAcyclic {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hacyc : G.IsAcyclic) {α : Type*} [AddCommMonoid α]
    (f : Finset (Sym2 V) → α) :
    (∑ F : GraphFlat G, f F.edges) = ∑ S ∈ G.edgeFinset.powerset, f S := by
  classical
  refine Finset.sum_bij (fun F _ ↦ F.edges) ?_ (fun _ _ _ _ h ↦ GraphFlat.ext h) ?_
    fun _ _ ↦ rfl
  · intro F _; rw [Finset.mem_powerset]
    exact fun e he ↦ SimpleGraph.mem_edgeFinset.mpr ((isGraphFlat_iff.mp F.isFlat).1 e he)
  · intro S hS; rw [Finset.mem_powerset] at hS
    exact ⟨⟨S, isGraphFlat_of_isAcyclic hacyc fun e he ↦ SimpleGraph.mem_edgeFinset.mp (hS he)⟩,
      Finset.mem_univ _, rfl⟩

/-- Subset formula for the leading coefficient $c_T^\lambda(q)$ of a finite tree $T$ with
positive vertex weights $\lambda$ (`cor:mobiusformula`). -/
theorem qChromaticLeadCoeff_eq_sum_subsets_of_isTree {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) {lam : V → ℕ}
    (hlam : ∀ v : V, 0 < lam v) :
    qChromaticLeadCoeff T lam =
      (-1 : RatFunc ℚ) ^ Fintype.card V * (ratFuncQ ^ 2 - ratFuncQ) ^ (∑ v : V, lam v) *
        ∑ S ∈ T.edgeFinset.powerset,
          ∏ C : (edgeSubgraph T S).ConnectedComponent,
            (1 - ratFuncQ ^ subsetWeight lam (componentVertexFinset T S C))⁻¹ := by
  rw [qChromaticLeadCoeff_eq_sum_flats T hlam]
  have hcoe : ∀ F : GraphFlat T,
      (IncidenceAlgebra.mu ℤ (GraphFlat.bot T) F : RatFunc ℚ) *
          (∏ C : (edgeSubgraph T F.edges).ConnectedComponent,
            -((ratFuncQ - 1) ^ subsetWeight lam (componentVertexFinset T F.edges C)) /
              (1 - ratFuncQ ^ subsetWeight lam (componentVertexFinset T F.edges C))) =
        (-1 : RatFunc ℚ) ^ F.edges.card *
          ∏ C : (edgeSubgraph T F.edges).ConnectedComponent,
            -((ratFuncQ - 1) ^ subsetWeight lam (componentVertexFinset T F.edges C)) /
              (1 - ratFuncQ ^ subsetWeight lam (componentVertexFinset T F.edges C)) := fun F ↦ by
    rw [moebius_bot_eq_neg_one_pow_of_isAcyclic hT.isAcyclic F]; simp
  simp_rw [hcoe]
  rw [sum_graphFlat_of_isAcyclic T hT.isAcyclic fun S ↦ (-1 : RatFunc ℚ) ^ S.card *
    ∏ C : (edgeSubgraph T S).ConnectedComponent,
      -((ratFuncQ - 1) ^ subsetWeight lam (componentVertexFinset T S C)) /
        (1 - ratFuncQ ^ subsetWeight lam (componentVertexFinset T S C))]
  have hterm :
      ∑ S ∈ T.edgeFinset.powerset,
          (-1 : RatFunc ℚ) ^ S.card *
            (∏ C : (edgeSubgraph T S).ConnectedComponent,
              -((ratFuncQ - 1) ^ subsetWeight lam (componentVertexFinset T S C)) /
                (1 - ratFuncQ ^ subsetWeight lam (componentVertexFinset T S C))) =
        (-1 : RatFunc ℚ) ^ Fintype.card V * (ratFuncQ - 1) ^ (∑ v : V, lam v) *
          ∑ S ∈ T.edgeFinset.powerset,
            ∏ C : (edgeSubgraph T S).ConnectedComponent,
              (1 - ratFuncQ ^ subsetWeight lam (componentVertexFinset T S C))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    rw [Finset.mem_powerset] at hS
    have hfac : ∀ C : (edgeSubgraph T S).ConnectedComponent,
        -((ratFuncQ - 1) ^ subsetWeight lam (componentVertexFinset T S C)) /
            (1 - ratFuncQ ^ subsetWeight lam (componentVertexFinset T S C)) =
          (-1 : RatFunc ℚ) *
            ((ratFuncQ - 1) ^ subsetWeight lam (componentVertexFinset T S C) *
              (1 - ratFuncQ ^ subsetWeight lam (componentVertexFinset T S C))⁻¹) :=
      fun C ↦ by rw [div_eq_mul_inv]; ring
    simp_rw [hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
      Finset.prod_pow_eq_pow_sum, sum_component_subsetWeight T S lam]
    rw [← card_add_card_connectedComponent_edgeSubgraph_of_isTree T hT hS, pow_add]; ring
  rw [hterm]
  have hq : ratFuncQ ^ (∑ v : V, lam v) * (ratFuncQ - 1) ^ (∑ v : V, lam v) =
      (ratFuncQ ^ 2 - ratFuncQ) ^ (∑ v : V, lam v) := by
    rw [← mul_pow]; congr 1; ring
  calc
    ratFuncQ ^ (∑ v : V, lam v) *
        ((-1 : RatFunc ℚ) ^ Fintype.card V * (ratFuncQ - 1) ^ (∑ v : V, lam v) *
          ∑ S ∈ T.edgeFinset.powerset,
            ∏ C : (edgeSubgraph T S).ConnectedComponent,
              (1 - ratFuncQ ^ subsetWeight lam (componentVertexFinset T S C))⁻¹)
        = (-1 : RatFunc ℚ) ^ Fintype.card V *
            (ratFuncQ ^ (∑ v : V, lam v) * (ratFuncQ - 1) ^ (∑ v : V, lam v)) *
            ∑ S ∈ T.edgeFinset.powerset,
              ∏ C : (edgeSubgraph T S).ConnectedComponent,
                (1 - ratFuncQ ^ subsetWeight lam (componentVertexFinset T S C))⁻¹ := by ring
    _ = (-1 : RatFunc ℚ) ^ Fintype.card V * (ratFuncQ ^ 2 - ratFuncQ) ^ (∑ v : V, lam v) *
          ∑ S ∈ T.edgeFinset.powerset,
            ∏ C : (edgeSubgraph T S).ConnectedComponent,
              (1 - ratFuncQ ^ subsetWeight lam (componentVertexFinset T S C))⁻¹ := by rw [hq]

private lemma card_connectedComponent_le_sum_weight {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset (Sym2 V)) {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) :
    Fintype.card (edgeSubgraph G S).ConnectedComponent ≤ ∑ v : V, lam v := by
  calc
    Fintype.card (edgeSubgraph G S).ConnectedComponent
        = ∑ _C : (edgeSubgraph G S).ConnectedComponent, 1 := by simp
    _ ≤ ∑ C : (edgeSubgraph G S).ConnectedComponent,
          subsetWeight lam (componentVertexFinset G S C) :=
        Finset.sum_le_sum fun C _ ↦ subsetWeight_pos hlam (componentVertexFinset_nonempty G S C)
    _ = ∑ v : V, lam v := sum_component_subsetWeight G S lam

/-- Denominator-cleared tree formula for $[\Lambda_V]_q! \, c_T^\lambda(q)$ (`cor:mobiusformula`
consequence). -/
theorem ratFuncQFactorial_mul_qChromaticLeadCoeff_eq_of_isTree {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) {lam : V → ℕ}
    (hlam : ∀ v : V, 0 < lam v) :
    ratFuncQFactorial (∑ v : V, lam v) * qChromaticLeadCoeff T lam =
      ratFuncQ ^ (∑ v : V, lam v) * (-1 : RatFunc ℚ) ^ (Fintype.card V + ∑ v : V, lam v) *
        ∑ S ∈ T.edgeFinset.powerset,
          (1 - ratFuncQ) ^ ((∑ v : V, lam v) -
            Fintype.card (edgeSubgraph T S).ConnectedComponent) *
            (ratFuncQFactorial (∑ v : V, lam v) /
              ∏ C : (edgeSubgraph T S).ConnectedComponent,
                ratFuncQInt (subsetWeight lam (componentVertexFinset T S C))) := by
  rw [qChromaticLeadCoeff_eq_sum_subsets_of_isTree T hT hlam]
  have h1q : (1 - ratFuncQ : RatFunc ℚ) ≠ 0 := by
    simpa using one_sub_ratFuncQ_pow_ne_zero (k := 1) Nat.one_pos
  have hq2 : (ratFuncQ ^ 2 - ratFuncQ) ^ (∑ v : V, lam v) =
      (-1 : RatFunc ℚ) ^ (∑ v : V, lam v) * ratFuncQ ^ (∑ v : V, lam v) *
        (1 - ratFuncQ) ^ (∑ v : V, lam v) := by
    have hfac : ratFuncQ ^ 2 - ratFuncQ = (-1 : RatFunc ℚ) * ratFuncQ * (1 - ratFuncQ) := by ring
    rw [hfac, mul_pow, mul_pow]
  rw [hq2]
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hle := card_connectedComponent_le_sum_weight T S hlam
  have hinv : ∀ C : (edgeSubgraph T S).ConnectedComponent,
      (1 - ratFuncQ ^ subsetWeight lam (componentVertexFinset T S C))⁻¹ =
        (1 - ratFuncQ)⁻¹ *
          (ratFuncQInt (subsetWeight lam (componentVertexFinset T S C)))⁻¹ := fun C ↦ by
    have hmul := QAnalogue.one_sub_mul_qInt ratFuncQ
      (subsetWeight lam (componentVertexFinset T S C))
    rw [← ratFuncQInt_def] at hmul
    rw [← hmul, mul_inv]
  simp_rw [hinv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  have hpow : (1 - ratFuncQ) ^ (∑ v : V, lam v) *
      (1 - ratFuncQ)⁻¹ ^ Fintype.card (edgeSubgraph T S).ConnectedComponent =
      (1 - ratFuncQ) ^ ((∑ v : V, lam v) -
        Fintype.card (edgeSubgraph T S).ConnectedComponent) := by
    conv_lhs => rw [← Nat.sub_add_cancel hle, pow_add]
    rw [mul_assoc, ← mul_pow, mul_inv_cancel₀ h1q, one_pow, mul_one]
  rw [pow_add, div_eq_mul_inv, Finset.prod_inv_distrib]
  calc
    ratFuncQFactorial (∑ v : V, lam v) *
        ((-1 : RatFunc ℚ) ^ Fintype.card V *
          ((-1 : RatFunc ℚ) ^ (∑ v : V, lam v) * ratFuncQ ^ (∑ v : V, lam v) *
            (1 - ratFuncQ) ^ (∑ v : V, lam v)) *
          ((1 - ratFuncQ)⁻¹ ^ Fintype.card (edgeSubgraph T S).ConnectedComponent *
            (∏ C : (edgeSubgraph T S).ConnectedComponent,
              ratFuncQInt (subsetWeight lam (componentVertexFinset T S C)))⁻¹))
        = ratFuncQ ^ (∑ v : V, lam v) *
            ((-1 : RatFunc ℚ) ^ Fintype.card V * (-1 : RatFunc ℚ) ^ (∑ v : V, lam v)) *
            ((1 - ratFuncQ) ^ (∑ v : V, lam v) *
              (1 - ratFuncQ)⁻¹ ^ Fintype.card (edgeSubgraph T S).ConnectedComponent) *
            (ratFuncQFactorial (∑ v : V, lam v) *
              (∏ C : (edgeSubgraph T S).ConnectedComponent,
                ratFuncQInt (subsetWeight lam (componentVertexFinset T S C)))⁻¹) := by ring
    _ = _ := by rw [hpow]; ring

private lemma ratFuncQBinom_eq_natPoly (n k : ℕ) :
    ratFuncQBinom n k =
      algebraMap ℚ[X] (RatFunc ℚ) ((QAnalogue.polyQBinom ℕ n k).map (Nat.castRingHom ℚ)) := by
  rw [algebraMap_poly_eq_aeval, QAnalogue.map_polyQBinom, QAnalogue.aeval_polyQBinom,
    ratFuncQBinom_def]

private lemma ratFuncQFactorial_eq_natPoly (n : ℕ) :
    ratFuncQFactorial n =
      algebraMap ℚ[X] (RatFunc ℚ) ((QAnalogue.polyQFactorial ℕ n).map (Nat.castRingHom ℚ)) := by
  rw [algebraMap_poly_eq_aeval, QAnalogue.map_polyQFactorial, QAnalogue.aeval_polyQFactorial,
    ratFuncQFactorial_def]

/-- For any finite family of positive integers $\{f_i\}_{i \in s}$, the $q$-multinomial quotient
$[\sum_{i \in s} f_i]_q! / \prod_{i \in s} [f_i]_q$ lies in $\mathbb{N}[q]$. -/
theorem exists_natPoly_qFactorial_div_prod_qInt {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 0 < f i) :
    ∃ p : ℕ[X],
      ratFuncQFactorial (∑ i ∈ s, f i) / ∏ i ∈ s, ratFuncQInt (f i) =
        algebraMap ℚ[X] (RatFunc ℚ) (p.map (Nat.castRingHom ℚ)) := by
  classical
  have hprod : ∃ p : ℕ[X],
      ratFuncQFactorial (∑ i ∈ s, f i) =
        (∏ i ∈ s, ratFuncQInt (f i)) *
          algebraMap ℚ[X] (RatFunc ℚ) (p.map (Nat.castRingHom ℚ)) := by
    induction s using Finset.induction with
    | empty => exact ⟨1, by simp [ratFuncQFactorial_def]⟩
    | @insert a s ha ih =>
      have hf_a : 0 < f a := hf a (Finset.mem_insert_self a s)
      obtain ⟨p_s, hp_s⟩ := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
      let M := ∑ i ∈ s, f i
      have hbin := QAnalogue.qBinom_mul_qFactorial ratFuncQ (n := f a + M) (k := f a) (by omega)
      rw [show f a + M - f a = M by omega, ← ratFuncQBinom_def, ← ratFuncQFactorial_def,
        ← ratFuncQFactorial_def, ← ratFuncQFactorial_def] at hbin
      have hfa : ratFuncQFactorial (f a) = ratFuncQFactorial (f a - 1) * ratFuncQInt (f a) := by
        have hsucc := QAnalogue.qFactorial_succ ratFuncQ (f a - 1)
        rwa [Nat.sub_add_cancel hf_a, ← ratFuncQFactorial_def, ← ratFuncQFactorial_def,
          ← ratFuncQInt_def] at hsucc
      refine ⟨QAnalogue.polyQBinom ℕ (f a + M) (f a) *
          QAnalogue.polyQFactorial ℕ (f a - 1) * p_s, ?_⟩
      rw [Finset.sum_insert ha, Finset.prod_insert ha]
      change ratFuncQFactorial (f a + M) = _
      rw [← hbin, hfa, hp_s, ratFuncQBinom_eq_natPoly, ratFuncQFactorial_eq_natPoly (f a - 1)]
      simp only [Polynomial.map_mul, map_mul]; ring
  obtain ⟨p, hp⟩ := hprod
  exact ⟨p, by rw [hp, mul_div_cancel_left₀ _
    (Finset.prod_ne_zero_iff.mpr fun i hi ↦ ratFuncQInt_ne_zero (hf i hi))]⟩

/-- For any finite tree $T$ and positive vertex weights $\lambda$, $[\Lambda_V]_q! \,
c_T^\lambda(q)$ belongs to $\mathbb{Z}[q]$. -/
theorem exists_poly_int_mul_qChromaticLeadCoeff {V : Type*} [Fintype V]
    (T : SimpleGraph V) (hT : T.IsTree) {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) :
    ∃ p : ℤ[X],
      ratFuncQFactorial (∑ v : V, lam v) * qChromaticLeadCoeff T lam =
        algebraMap ℚ[X] (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) := by
  classical
  have hmain := ratFuncQFactorial_mul_qChromaticLeadCoeff_eq_of_isTree T hT hlam
  have hterm : ∀ S ∈ T.edgeFinset.powerset, ∃ p : ℤ[X],
      (1 - ratFuncQ) ^ ((∑ v : V, lam v) - Fintype.card (edgeSubgraph T S).ConnectedComponent) *
        (ratFuncQFactorial (∑ v : V, lam v) /
          ∏ C : (edgeSubgraph T S).ConnectedComponent,
            ratFuncQInt (subsetWeight lam (componentVertexFinset T S C))) =
        algebraMap ℚ[X] (RatFunc ℚ) (p.map (Int.castRingHom ℚ)) := by
    intro S _
    obtain ⟨qS, hqS⟩ := exists_natPoly_qFactorial_div_prod_qInt Finset.univ
      (fun C : (edgeSubgraph T S).ConnectedComponent ↦
        subsetWeight lam (componentVertexFinset T S C))
      fun C _ ↦ subsetWeight_pos hlam (componentVertexFinset_nonempty T S C)
    have hwt : (∑ C : (edgeSubgraph T S).ConnectedComponent,
        subsetWeight lam (componentVertexFinset T S C)) = ∑ v : V, lam v := by
      convert sum_component_subsetWeight T S lam
    rw [show (∑ i ∈ Finset.univ, subsetWeight lam (componentVertexFinset T S i)) =
        ∑ v : V, lam v from hwt] at hqS
    refine ⟨(1 - Polynomial.X) ^ ((∑ v : V, lam v) -
        Fintype.card (edgeSubgraph T S).ConnectedComponent) * qS.map (Nat.castRingHom ℤ), ?_⟩
    rw [hqS]
    have hmap : (qS.map (Nat.castRingHom ℤ)).map (Int.castRingHom ℚ) =
        qS.map (Nat.castRingHom ℚ) := by
      rw [Polynomial.map_map]; congr 1
    simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_one,
      Polynomial.map_X, map_mul, map_pow, map_sub, map_one, hmap, ratFuncQ_def]
  choose pS hpS using hterm
  let pSum : ℤ[X] := ∑ S ∈ T.edgeFinset.powerset.attach, pS S.1 S.2
  refine ⟨Polynomial.X ^ (∑ v : V, lam v) * (-1 : ℤ[X]) ^ (Fintype.card V + ∑ v : V, lam v) *
      pSum, ?_⟩
  rw [hmain]
  have hsum :
      (∑ S ∈ T.edgeFinset.powerset,
          (1 - ratFuncQ) ^ ((∑ v : V, lam v) -
            Fintype.card (edgeSubgraph T S).ConnectedComponent) *
            (ratFuncQFactorial (∑ v : V, lam v) /
              ∏ C : (edgeSubgraph T S).ConnectedComponent,
                ratFuncQInt (subsetWeight lam (componentVertexFinset T S C)))) =
        algebraMap ℚ[X] (RatFunc ℚ) (pSum.map (Int.castRingHom ℚ)) := by
    rw [← Finset.sum_attach T.edgeFinset.powerset]
    have hc : ∀ S ∈ T.edgeFinset.powerset.attach,
        (1 - ratFuncQ) ^ ((∑ v : V, lam v) -
            Fintype.card (edgeSubgraph T S.1).ConnectedComponent) *
          (ratFuncQFactorial (∑ v : V, lam v) /
            ∏ C : (edgeSubgraph T S.1).ConnectedComponent,
              ratFuncQInt (subsetWeight lam (componentVertexFinset T S.1 C))) =
          algebraMap ℚ[X] (RatFunc ℚ) ((pS S.1 S.2).map (Int.castRingHom ℚ)) :=
      fun S _ ↦ hpS S.1 S.2
    rw [Finset.sum_congr rfl hc]
    simp only [pSum, Polynomial.map_sum, map_sum]
  trans ratFuncQ ^ (∑ v : V, lam v) * (-1 : RatFunc ℚ) ^ (Fintype.card V + ∑ v : V, lam v) *
      algebraMap ℚ[X] (RatFunc ℚ) (pSum.map (Int.castRingHom ℚ))
  · exact congrArg _ (by convert hsum)
  · simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_neg, Polynomial.map_one,
      Polynomial.map_X, map_mul, map_pow, map_neg, map_one, ratFuncQ_def]

end WeightedMobiusFormula

section LeafDeletionContraction

/-- The induced tree $T \setminus \{l\}$ obtained by deleting a vertex $l$ from $T$. -/
def leafDeleteTree {V : Type*} (T : SimpleGraph V) (l : V) : SimpleGraph {v : V // v ≠ l} :=
  T.induce {v : V | v ≠ l}

/-- Definitional unfolding of `leafDeleteTree`. -/
theorem leafDeleteTree_def {V : Type*} (T : SimpleGraph V) (l : V) :
    leafDeleteTree T l = T.induce {v : V | v ≠ l} := by
  unfold leafDeleteTree; rfl

/-- Adjacency in `leafDeleteTree T l`. -/
@[simp, grind =] theorem leafDeleteTree_adj {V : Type*} (T : SimpleGraph V) (l : V)
    (a b : {v : V // v ≠ l}) :
    (leafDeleteTree T l).Adj a b ↔ T.Adj a.1 b.1 := Iff.rfl

instance instDecidableRelLeafDeleteTreeAdj {V : Type*} (T : SimpleGraph V) [DecidableRel T.Adj]
    (l : V) : DecidableRel (leafDeleteTree T l).Adj :=
  fun a b ↦ decidable_of_iff (T.Adj a.1 b.1) (leafDeleteTree_adj T l a b).symm

/-- Weight vector $\lambda'$ obtained by restricting $\lambda$ to $V \setminus \{l\}$. -/
def leafDeleteWeight {V : Type*} (lam : V → ℕ) (l : V) : {v : V // v ≠ l} → ℕ :=
  fun v ↦ lam v.1

/-- Definitional unfolding of `leafDeleteWeight`. -/
theorem leafDeleteWeight_def {V : Type*} (lam : V → ℕ) (l : V) :
    leafDeleteWeight lam l = fun v ↦ lam v.1 := by
  unfold leafDeleteWeight; rfl

/-- Evaluation of `leafDeleteWeight`. -/
@[simp, grind =] theorem leafDeleteWeight_apply {V : Type*} (lam : V → ℕ) (l : V)
    (v : {v : V // v ≠ l}) :
    leafDeleteWeight lam l v = lam v.1 := by
  rw [leafDeleteWeight_def]

/-- Weight vector $\lambda^+$ on $V \setminus \{l\}$ obtained by adding $\lambda_l$ to the
weight of the unique neighbor $u$ of the leaf $l$. -/
def leafContractWeight {V : Type*} [DecidableEq V] (lam : V → ℕ) (l u : V) :
    {v : V // v ≠ l} → ℕ :=
  fun v ↦ if v.1 = u then lam u + lam l else lam v.1

/-- Definitional unfolding of `leafContractWeight`. -/
theorem leafContractWeight_def {V : Type*} [DecidableEq V] (lam : V → ℕ) (l u : V) :
    leafContractWeight lam l u = fun v ↦ if v.1 = u then lam u + lam l else lam v.1 := by
  unfold leafContractWeight; rfl

/-- Evaluation of `leafContractWeight`. -/
@[simp, grind =] theorem leafContractWeight_apply {V : Type*} [DecidableEq V] (lam : V → ℕ)
    (l u : V) (v : {v : V // v ≠ l}) :
    leafContractWeight lam l u v = if v.1 = u then lam u + lam l else lam v.1 := by
  rw [leafContractWeight_def]

private lemma walk_avoids_leaf_of_isPath {V : Type*} {G : SimpleGraph V} {l u : V}
    (hleaf : ∀ w : V, G.Adj l w → w = u) :
    ∀ {a b : V} (p : G.Walk a b), p.IsPath → a ≠ l → b ≠ l → ∀ w ∈ p.support, w ≠ l
  | _, _, .nil, _, ha, _, _, hw => by
    simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hw
    exact hw ▸ ha
  | _, _, .cons _ .nil, _, ha, hb, _, hw => by
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
      List.not_mem_nil, or_false] at hw
    rcases hw with rfl | rfl <;> assumption
  | a, _, .cons hab (.cons hbc q), hp, ha, hb, w, hw => by
    rename_i y z
    have hyl : y ≠ l := by
      rintro rfl
      have hdup := hp.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hdup
      have hmem : a ∈ (SimpleGraph.Walk.cons hbc q).support := by
        rw [SimpleGraph.Walk.support_cons, List.mem_cons]
        exact Or.inr ((hleaf a hab.symm).trans (hleaf z hbc).symm ▸
          SimpleGraph.Walk.start_mem_support q)
      exact hdup.1 hmem
    rcases List.mem_cons.mp (SimpleGraph.Walk.support_cons _ _ ▸ hw) with rfl | hw'
    · exact ha
    · exact walk_avoids_leaf_of_isPath hleaf (.cons hbc q) hp.of_cons hyl hb w hw'

private def liftWalkToInduce {V : Type*} {G : SimpleGraph V} {s : Set V} :
    ∀ {a b : V} (p : G.Walk a b) (ha : a ∈ s) (hb : b ∈ s),
      (∀ w ∈ p.support, w ∈ s) → (G.induce s).Walk ⟨a, ha⟩ ⟨b, hb⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, .cons hab q, _, hb, hs =>
    .cons ((SimpleGraph.induce_adj).mpr hab) (liftWalkToInduce q
      (hs _ (List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support q))) hb
      fun w hw ↦ hs w (List.mem_cons_of_mem _ hw))

/-- Deleting a leaf $l$ (with unique neighbor $u$) from a tree $T$ yields a tree `leafDeleteTree T
l`. -/
theorem isTree_leafDeleteTree {V : Type*} (T : SimpleGraph V) (hT : T.IsTree) {l u : V}
    (hlu : T.Adj l u) (hleaf : ∀ w : V, T.Adj l w → w = u) :
    (leafDeleteTree T l).IsTree := by
  refine ⟨@SimpleGraph.Connected.mk _ _ (fun a b ↦ ?_) ⟨⟨u, hlu.ne'⟩⟩,
    hT.isAcyclic.induce _⟩
  obtain ⟨p, hp⟩ := hT.existsUnique_path a.1 b.1
  exact ⟨liftWalkToInduce p a.2 b.2 (walk_avoids_leaf_of_isPath hleaf p hp.1 a.2 b.2)⟩

private def inclEdge {V : Type*} (l : V) : Sym2 {v : V // v ≠ l} ↪ Sym2 V :=
  ⟨Sym2.map Subtype.val, Sym2.map.injective Subtype.val_injective⟩

private lemma inclEdge_mk {V : Type*} (l : V) (a b : {v : V // v ≠ l}) :
    inclEdge l s(a, b) = s(a.1, b.1) := rfl

private lemma leaf_notMem_inclEdge {V : Type*} (l : V) (e : Sym2 {v : V // v ≠ l}) :
    l ∉ inclEdge l e := by
  induction e using Sym2.ind with
  | _ a b => simp only [inclEdge_mk, Sym2.mem_iff, not_or]; exact ⟨a.2.symm, b.2.symm⟩

private lemma eq_leaf_edge_of_mem {V : Type*} {T : SimpleGraph V} {l u : V}
    (hleaf : ∀ w : V, T.Adj l w → w = u) {e : Sym2 V} (he : e ∈ T.edgeSet) (hl : l ∈ e) :
    e = s(l, u) := by
  induction e using Sym2.ind with
  | _ a b =>
    rw [SimpleGraph.mem_edgeSet] at he; rw [Sym2.mem_iff] at hl
    rcases hl with rfl | rfl
    · rw [hleaf b he]
    · rw [hleaf a he.symm, Sym2.eq_swap]

private lemma sum_leafDeleteWeight {V : Type*} [Fintype V] [DecidableEq V]
    (lam : V → ℕ) (l : V) :
    lam l + ∑ v : {v : V // v ≠ l}, leafDeleteWeight lam l v = ∑ v : V, lam v := by
  rw [← Finset.add_sum_erase Finset.univ lam (Finset.mem_univ l)]
  congr 1
  exact Finset.sum_bij (fun v _ ↦ v.1)
    (fun v _ ↦ Finset.mem_erase.mpr ⟨v.2, Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ⟨⟨v, (Finset.mem_erase.mp hv).1⟩,
      Finset.mem_univ _, rfl⟩) (fun _ _ ↦ rfl)

private lemma sum_leafContractWeight {V : Type*} [Fintype V] [DecidableEq V]
    (lam : V → ℕ) {l u : V} (hlu : l ≠ u) :
    ∑ v : {v : V // v ≠ l}, leafContractWeight lam l u v = ∑ v : V, lam v := by
  let u' : {v : V // v ≠ l} := ⟨u, hlu.symm⟩
  have h1 := Finset.add_sum_erase Finset.univ (leafContractWeight lam l u) (Finset.mem_univ u')
  have h2 := Finset.add_sum_erase Finset.univ (leafDeleteWeight lam l) (Finset.mem_univ u')
  have hrest : ∑ v ∈ Finset.univ.erase u', leafContractWeight lam l u v =
      ∑ v ∈ Finset.univ.erase u', leafDeleteWeight lam l v :=
    Finset.sum_congr rfl fun v hv ↦ by
      have hne : v.1 ≠ u := fun h ↦ (Finset.mem_erase.mp hv).1 (Subtype.ext h)
      simp [hne]
  rw [← h1, hrest, ← sum_leafDeleteWeight lam l, ← h2]
  simp only [u', leafContractWeight_apply, leafDeleteWeight_apply, ↓reduceIte]; ring

private lemma inclEdge_mem_map_iff {V : Type*} (l : V) (S' : Finset (Sym2 {v : V // v ≠ l}))
    (a b : {v : V // v ≠ l}) :
    s(a.1, b.1) ∈ Finset.map (inclEdge l) S' ↔ s(a, b) ∈ S' := by
  rw [Finset.mem_map]
  refine ⟨?_, fun h ↦ ⟨s(a, b), h, rfl⟩⟩
  rintro ⟨e', he', heq⟩
  induction e' using Sym2.ind with
  | _ x y =>
    rw [inclEdge_mk, Sym2.eq_iff] at heq
    have hxy : s(x, y) = s(a, b) := by
      rw [Sym2.eq_iff]
      rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Or.inl ⟨Subtype.ext h1, Subtype.ext h2⟩
      · exact Or.inr ⟨Subtype.ext h1, Subtype.ext h2⟩
    exact hxy ▸ he'

private lemma subset_leafDelete_A_bij {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (l : V) {α : Type*} [AddCommMonoid α]
    (g : Finset (Sym2 V) → α) :
    (∑ S ∈ T.edgeFinset.powerset.filter (fun S ↦ ∀ e ∈ S, l ∉ e), g S) =
      ∑ S' ∈ (leafDeleteTree T l).edgeFinset.powerset, g (S'.map (inclEdge l)) := by
  classical
  symm
  refine Finset.sum_bij (fun S' _ ↦ S'.map (inclEdge l)) ?_
    (fun _ _ _ _ h ↦ Finset.map_injective (inclEdge l) h) ?_ (fun _ _ ↦ rfl)
  · intro S' hS'; rw [Finset.mem_powerset] at hS'; rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun e he ↦ ?_, fun e he ↦ ?_⟩
    · obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
      have hadj := SimpleGraph.mem_edgeFinset.mp (hS' he')
      induction e' using Sym2.ind with
      | _ a b => exact SimpleGraph.mem_edgeFinset.mpr ((leafDeleteTree_adj T l a b).mp hadj)
    · obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he; exact leaf_notMem_inclEdge l e'
  · intro S hS; rw [Finset.mem_filter, Finset.mem_powerset] at hS
    let S' := (leafDeleteTree T l).edgeFinset.filter fun e' ↦ inclEdge l e' ∈ S
    refine ⟨S', Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext e; simp only [Finset.mem_map, Finset.mem_filter, SimpleGraph.mem_edgeFinset, S']
    refine ⟨fun ⟨e', ⟨_, he'S⟩, heq⟩ ↦ heq ▸ he'S, fun heS ↦ ?_⟩
    induction e using Sym2.ind with
    | _ a b =>
      have hnot : l ∉ s(a, b) := hS.2 s(a, b) heS
      rw [Sym2.mem_iff, not_or] at hnot
      refine ⟨s(⟨a, Ne.symm hnot.1⟩, ⟨b, Ne.symm hnot.2⟩), ⟨?_, heS⟩, rfl⟩
      exact (SimpleGraph.mem_edgeSet (leafDeleteTree T l)).mpr ((leafDeleteTree_adj T l _ _).mpr
        ((SimpleGraph.mem_edgeSet T).mp (SimpleGraph.mem_edgeFinset.mp (hS.1 heS))))

private lemma subset_leafDelete_B_bij {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] {l u : V}
    (hlu : T.Adj l u) (hleaf : ∀ w : V, T.Adj l w → w = u) {α : Type*} [AddCommMonoid α]
    (g : Finset (Sym2 V) → α) :
    (∑ S ∈ T.edgeFinset.powerset.filter (fun S ↦ ∃ e ∈ S, l ∈ e), g S) =
      ∑ S' ∈ (leafDeleteTree T l).edgeFinset.powerset,
        g (insert s(l, u) (S'.map (inclEdge l))) := by
  classical
  symm
  refine Finset.sum_bij (fun S' _ ↦ insert s(l, u) (S'.map (inclEdge l))) ?_ ?_ ?_
    (fun _ _ ↦ rfl)
  · intro S' hS'; rw [Finset.mem_powerset] at hS'; rw [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun e he ↦ ?_, ⟨s(l, u), Finset.mem_insert_self _ _, Sym2.mem_mk_left _ _⟩⟩
    rcases Finset.mem_insert.mp he with rfl | he
    · exact SimpleGraph.mem_edgeFinset.mpr hlu
    · obtain ⟨e', he', rfl⟩ := Finset.mem_map.mp he
      have hadj := SimpleGraph.mem_edgeFinset.mp (hS' he')
      induction e' using Sym2.ind with
      | _ a b => exact SimpleGraph.mem_edgeFinset.mpr ((leafDeleteTree_adj T l a b).mp hadj)
  · intro S₁ _ S₂ _ hEq
    have hnot : ∀ X, s(l, u) ∉ Finset.map (inclEdge l) X := fun X hm ↦ by
      obtain ⟨e', _, he'⟩ := Finset.mem_map.mp hm
      exact leaf_notMem_inclEdge l e' (he'.symm ▸ Sym2.mem_mk_left l u)
    have herase := congrArg (fun X ↦ X.erase s(l, u)) hEq
    rw [Finset.erase_insert (hnot S₁), Finset.erase_insert (hnot S₂)] at herase
    exact Finset.map_injective (inclEdge l) herase
  · intro S hS; rw [Finset.mem_filter, Finset.mem_powerset] at hS
    obtain ⟨e₀, he₀S, hl₀⟩ := hS.2
    have hslu : s(l, u) ∈ S :=
      (eq_leaf_edge_of_mem hleaf (SimpleGraph.mem_edgeFinset.mp (hS.1 he₀S)) hl₀) ▸ he₀S
    let S' := (leafDeleteTree T l).edgeFinset.filter fun e' ↦ inclEdge l e' ∈ S
    refine ⟨S', Finset.mem_powerset.mpr (Finset.filter_subset _ _), ?_⟩
    ext e; simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_filter,
      SimpleGraph.mem_edgeFinset, S']
    refine ⟨by rintro (rfl | ⟨e', ⟨_, he'S⟩, heq⟩); exacts [hslu, heq ▸ he'S], fun heS ↦ ?_⟩
    by_cases hl : l ∈ e
    · exact Or.inl (eq_leaf_edge_of_mem hleaf (SimpleGraph.mem_edgeFinset.mp (hS.1 heS)) hl)
    · refine Or.inr ?_
      induction e using Sym2.ind with
      | _ a b =>
        rw [Sym2.mem_iff, not_or] at hl
        refine ⟨s(⟨a, Ne.symm hl.1⟩, ⟨b, Ne.symm hl.2⟩), ⟨?_, heS⟩, rfl⟩
        exact (SimpleGraph.mem_edgeSet (leafDeleteTree T l)).mpr ((leafDeleteTree_adj T l _ _).mpr
          ((SimpleGraph.mem_edgeSet T).mp (SimpleGraph.mem_edgeFinset.mp (hS.1 heS))))

private lemma prod_leafDelete_A_components {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) (l : V) (lam : V → ℕ) (S' : Finset (Sym2 {v : V // v ≠ l})) :
    let S := S'.map (inclEdge l)
    Fintype.card (edgeSubgraph T S).ConnectedComponent =
        Fintype.card (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent + 1 ∧
      (∏ C : (edgeSubgraph T S).ConnectedComponent,
          ratFuncQInt (subsetWeight lam (componentVertexFinset T S C))) =
        ratFuncQInt (lam l) *
          ∏ C' : (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent,
            ratFuncQInt (subsetWeight (leafDeleteWeight lam l)
              (componentVertexFinset (leafDeleteTree T l) S' C')) := by
  classical
  intro S
  let T' := leafDeleteTree T l; let H := edgeSubgraph T S; let H' := edgeSubgraph T' S'
  have hl_adj : ∀ v : V, ¬ H.Adj l v := fun v hadj ↦ by
    rw [edgeSubgraph_adj] at hadj
    obtain ⟨e', _, he'⟩ := Finset.mem_map.mp hadj.2
    exact leaf_notMem_inclEdge l e' (he'.symm ▸ Sym2.mem_mk_left l v)
  have hsub_adj : ∀ {a b : {v : V // v ≠ l}}, H'.Adj a b ↔ H.Adj a.1 b.1 := fun {a b} ↦ by
    dsimp only [H', H, T']
    rw [edgeSubgraph_adj, edgeSubgraph_adj, leafDeleteTree_adj, inclEdge_mem_map_iff]
  have hreach_ne : ∀ {x y : V}, H.Reachable x y → x ≠ l → y ≠ l := by
    have hwalk : ∀ {x y : V} (w : H.Walk x y), x ≠ l → y ≠ l := by
      intro x y w hx
      induction w with
      | nil => exact hx
      | @cons a b c hab _ ih => exact ih (by intro h; subst h; exact hl_adj a hab.symm)
    exact fun {x y} ⟨w⟩ ↦ hwalk w
  have hreach_lift : ∀ {a b : {v : V // v ≠ l}}, H.Reachable a.1 b.1 → H'.Reachable a b :=
    fun {a b} ⟨w⟩ ↦ by
      let p := w.toPath
      have hno := walk_avoids_leaf_of_isPath (u := a.1) (fun v h ↦ False.elim (hl_adj v h))
        p.1 p.2 a.2 b.2
      exact ⟨(liftWalkToInduce (s := {v : V | v ≠ l}) p.1 a.2 b.2 hno).map
        ⟨id, fun h ↦ hsub_adj.mpr ((SimpleGraph.induce_adj).mp h)⟩⟩
  have hreach_map : ∀ {a b : {v : V // v ≠ l}}, H'.Reachable a b → H.Reachable a.1 b.1 :=
    fun ⟨w⟩ ↦ ⟨w.map ⟨Subtype.val, fun h ↦ hsub_adj.mp h⟩⟩
  let Cl : H.ConnectedComponent := H.connectedComponentMk l
  let mapC : H'.ConnectedComponent → H.ConnectedComponent :=
    Quot.lift (fun a : {v : V // v ≠ l} ↦ H.connectedComponentMk a.1)
      fun _ _ h ↦ SimpleGraph.ConnectedComponent.sound (hreach_map h)
  have hmapC_ne : ∀ C' : H'.ConnectedComponent, mapC C' ≠ Cl := fun C' hEq ↦ by
    obtain ⟨a, rfl⟩ := C'.exists_rep
    change H.connectedComponentMk a.1 = H.connectedComponentMk l at hEq
    rw [SimpleGraph.ConnectedComponent.eq] at hEq
    exact hreach_ne hEq a.2 rfl
  have hmapC_inj : Function.Injective mapC := fun C₁' C₂' hEq ↦ by
    obtain ⟨a, rfl⟩ := C₁'.exists_rep; obtain ⟨b, rfl⟩ := C₂'.exists_rep
    change H.connectedComponentMk a.1 = H.connectedComponentMk b.1 at hEq
    rw [SimpleGraph.ConnectedComponent.eq] at hEq
    exact SimpleGraph.ConnectedComponent.sound (hreach_lift hEq)
  have hmapC_surj : ∀ C ∈ (Finset.univ : Finset H.ConnectedComponent).erase Cl,
      ∃ C' : H'.ConnectedComponent, mapC C' = C := fun C hC ↦ by
    obtain ⟨hCne, _⟩ := Finset.mem_erase.mp hC; obtain ⟨v, rfl⟩ := C.exists_rep
    exact ⟨H'.connectedComponentMk ⟨v, fun h ↦ hCne (by rw [h]; rfl)⟩, rfl⟩
  have hcard_eq : Fintype.card H'.ConnectedComponent =
      ((Finset.univ : Finset H.ConnectedComponent).erase Cl).card := by
    rw [← Finset.card_univ]
    exact Finset.card_bij (fun C' _ ↦ mapC C')
      (fun C' _ ↦ Finset.mem_erase.mpr ⟨hmapC_ne C', Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ hmapC_inj h)
      fun C hC ↦ let ⟨C', hC'⟩ := hmapC_surj C hC; ⟨C', Finset.mem_univ _, hC'⟩
  have _ : Nonempty H.ConnectedComponent := ⟨Cl⟩
  have hcard_erase : ((Finset.univ : Finset H.ConnectedComponent).erase Cl).card + 1 =
      Fintype.card H.ConnectedComponent := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ Cl), Finset.card_univ]
    exact Nat.sub_add_cancel Fintype.card_pos
  have hCl_set : componentVertexFinset T S Cl = {l} := by
    ext v; rw [mem_componentVertexFinset, Finset.mem_singleton]
    change H.connectedComponentMk v = H.connectedComponentMk l ↔ v = l
    rw [SimpleGraph.ConnectedComponent.eq]
    refine ⟨fun h ↦ by by_contra hv; exact hreach_ne h hv rfl,
      fun h ↦ h ▸ SimpleGraph.Reachable.refl (G := H) l⟩
  have hC'_wt : ∀ C' : H'.ConnectedComponent,
      subsetWeight lam (componentVertexFinset T S (mapC C')) =
        subsetWeight (leafDeleteWeight lam l) (componentVertexFinset T' S' C') := fun C' ↦ by
    have hset : componentVertexFinset T S (mapC C') =
        (componentVertexFinset T' S' C').map ⟨Subtype.val, Subtype.val_injective⟩ := by
      obtain ⟨a, ha⟩ := C'.exists_rep
      ext v; simp only [mem_componentVertexFinset, Finset.mem_map, Function.Embedding.coeFn_mk]
      have hlhs : (edgeSubgraph T S).connectedComponentMk v = mapC C' ↔ H.Reachable v a.1 := by
        rw [← ha]
        exact SimpleGraph.ConnectedComponent.eq
      have hrhs : ∀ b : {v : V // v ≠ l},
          (edgeSubgraph T' S').connectedComponentMk b = C' ↔ H'.Reachable b a := fun b ↦ by
        rw [← ha]
        exact SimpleGraph.ConnectedComponent.eq
      simp_rw [hlhs, hrhs]
      exact ⟨fun hv ↦ ⟨⟨v, fun h ↦ hreach_ne hv.symm a.2 h⟩, hreach_lift hv, rfl⟩,
        fun ⟨_, hb, hbv⟩ ↦ hbv ▸ hreach_map hb⟩
    rw [hset, subsetWeight_def, Finset.sum_map, subsetWeight_def]; rfl
  refine ⟨by convert hcard_erase.symm.trans (congrArg (· + 1) hcard_eq.symm), ?_⟩
  have hprod_split :
      (∏ C : H.ConnectedComponent,
          ratFuncQInt (subsetWeight lam (componentVertexFinset T S C))) =
        ratFuncQInt (lam l) *
          ∏ C ∈ (Finset.univ : Finset H.ConnectedComponent).erase Cl,
            ratFuncQInt (subsetWeight lam (componentVertexFinset T S C)) := by
    rw [← Finset.mul_prod_erase Finset.univ
      (fun C : H.ConnectedComponent ↦
        ratFuncQInt (subsetWeight lam (componentVertexFinset T S C)))
      (Finset.mem_univ Cl), hCl_set, subsetWeight_def, Finset.sum_singleton]
  have hprod_bij :
      (∏ C ∈ (Finset.univ : Finset H.ConnectedComponent).erase Cl,
          ratFuncQInt (subsetWeight lam (componentVertexFinset T S C))) =
        ∏ C' : H'.ConnectedComponent,
          ratFuncQInt (subsetWeight (leafDeleteWeight lam l) (componentVertexFinset T' S' C')) := by
    symm
    exact Finset.prod_bij (fun C' _ ↦ mapC C')
      (fun C' _ ↦ Finset.mem_erase.mpr ⟨hmapC_ne C', Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ hmapC_inj h)
      (fun C hC ↦ let ⟨C', hC'⟩ := hmapC_surj C hC; ⟨C', Finset.mem_univ _, hC'⟩)
      fun C' _ ↦ by rw [hC'_wt C']
  convert hprod_split.trans (congrArg (ratFuncQInt (lam l) * ·) hprod_bij)

private lemma prod_leafDelete_B_components {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) {l u : V} (hlu : T.Adj l u) (hleaf : ∀ w : V, T.Adj l w → w = u)
    (lam : V → ℕ) (S' : Finset (Sym2 {v : V // v ≠ l})) :
    let S := insert s(l, u) (S'.map (inclEdge l))
    Fintype.card (edgeSubgraph T S).ConnectedComponent =
        Fintype.card (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent ∧
      (∏ C : (edgeSubgraph T S).ConnectedComponent,
          ratFuncQInt (subsetWeight lam (componentVertexFinset T S C))) =
        ∏ C' : (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent,
          ratFuncQInt (subsetWeight (leafContractWeight lam l u)
            (componentVertexFinset (leafDeleteTree T l) S' C')) := by
  classical
  intro S
  let T' := leafDeleteTree T l; let H := edgeSubgraph T S; let H' := edgeSubgraph T' S'
  have hadj_lu : H.Adj l u := (edgeSubgraph_adj T S l u).mpr ⟨hlu, Finset.mem_insert_self _ _⟩
  have hleaf_H : ∀ w : V, H.Adj l w → w = u := fun w hw ↦
    hleaf w ((edgeSubgraph_adj T S l w).mp hw).1
  have hsub_adj : ∀ {a b : {v : V // v ≠ l}}, H'.Adj a b ↔ H.Adj a.1 b.1 := fun {a b} ↦ by
    have hne : s(a.1, b.1) ≠ s(l, u) := fun h ↦ by
      rw [Sym2.eq_iff] at h; rcases h with ⟨h1, _⟩ | ⟨_, h2⟩ <;> [exact a.2 h1; exact b.2 h2]
    dsimp only [H', H, T', S]
    rw [edgeSubgraph_adj, edgeSubgraph_adj, leafDeleteTree_adj, Finset.mem_insert,
      inclEdge_mem_map_iff, or_iff_right hne]
  have hreach_lift : ∀ {a b : {v : V // v ≠ l}}, H.Reachable a.1 b.1 → H'.Reachable a b :=
    fun {a b} ⟨w⟩ ↦ by
      let p := w.toPath
      exact ⟨(liftWalkToInduce (s := {v : V | v ≠ l}) p.1 a.2 b.2
        (walk_avoids_leaf_of_isPath hleaf_H p.1 p.2 a.2 b.2)).map
        ⟨id, fun h ↦ hsub_adj.mpr ((SimpleGraph.induce_adj).mp h)⟩⟩
  have hreach_map : ∀ {a b : {v : V // v ≠ l}}, H'.Reachable a b → H.Reachable a.1 b.1 :=
    fun ⟨w⟩ ↦ ⟨w.map ⟨Subtype.val, fun h ↦ hsub_adj.mp h⟩⟩
  let u' : {v : V // v ≠ l} := ⟨u, hlu.ne'⟩
  let mapC : H'.ConnectedComponent → H.ConnectedComponent :=
    Quot.lift (fun a : {v : V // v ≠ l} ↦ H.connectedComponentMk a.1)
      fun _ _ h ↦ SimpleGraph.ConnectedComponent.sound (hreach_map h)
  have hmapC_inj : Function.Injective mapC := fun C₁' C₂' hEq ↦ by
    obtain ⟨a, rfl⟩ := C₁'.exists_rep; obtain ⟨b, rfl⟩ := C₂'.exists_rep
    change H.connectedComponentMk a.1 = H.connectedComponentMk b.1 at hEq
    rw [SimpleGraph.ConnectedComponent.eq] at hEq
    exact SimpleGraph.ConnectedComponent.sound (hreach_lift hEq)
  have hmapC_surj : Function.Surjective mapC := fun C ↦ by
    obtain ⟨v, rfl⟩ := C.exists_rep
    by_cases hv : v = l
    · exact ⟨H'.connectedComponentMk u',
        by rw [hv]; exact SimpleGraph.ConnectedComponent.sound hadj_lu.symm.reachable⟩
    · exact ⟨H'.connectedComponentMk ⟨v, hv⟩, rfl⟩
  let e : H'.ConnectedComponent ≃ H.ConnectedComponent :=
    Equiv.ofBijective mapC ⟨hmapC_inj, hmapC_surj⟩
  have he_wt : ∀ C' : H'.ConnectedComponent,
      subsetWeight lam (componentVertexFinset T S (e C')) =
        subsetWeight (leafContractWeight lam l u) (componentVertexFinset T' S' C') := fun C' ↦ by
    have hl_mem : l ∈ componentVertexFinset T S (e C') ↔
        u' ∈ componentVertexFinset T' S' C' := by
      rw [mem_componentVertexFinset, mem_componentVertexFinset]
      obtain ⟨a, ha⟩ := C'.exists_rep
      have ha' : (edgeSubgraph T' S').connectedComponentMk a = C' := ha
      have he_mk : e ((edgeSubgraph T' S').connectedComponentMk a) =
          (edgeSubgraph T S).connectedComponentMk a.1 := rfl
      rw [← ha', he_mk]
      simp only [SimpleGraph.ConnectedComponent.eq]
      exact ⟨fun h ↦ hreach_lift (hadj_lu.symm.reachable.trans h),
        fun h ↦ hadj_lu.reachable.trans (hreach_map h)⟩
    have hrest :
        (componentVertexFinset T S (e C')).erase l =
          (componentVertexFinset T' S' C').map ⟨Subtype.val, Subtype.val_injective⟩ := by
      ext v; simp only [Finset.mem_erase, Finset.mem_map, Function.Embedding.coeFn_mk,
        mem_componentVertexFinset]
      obtain ⟨a, ha⟩ := C'.exists_rep
      have ha' : (edgeSubgraph T' S').connectedComponentMk a = C' := ha
      have he_mk : e ((edgeSubgraph T' S').connectedComponentMk a) =
          (edgeSubgraph T S).connectedComponentMk a.1 := rfl
      rw [← ha', he_mk]
      simp only [SimpleGraph.ConnectedComponent.eq]
      exact ⟨fun ⟨hv, h⟩ ↦ ⟨⟨v, hv⟩, hreach_lift h, rfl⟩,
        fun ⟨b, hb, hbv⟩ ↦ ⟨hbv ▸ b.2, hbv ▸ hreach_map hb⟩⟩
    by_cases hu_mem : u' ∈ componentVertexFinset T' S' C'
    · have h1 : subsetWeight lam (componentVertexFinset T S (e C')) =
          lam l + ∑ w ∈ componentVertexFinset T' S' C', lam w.1 := by
        rw [subsetWeight_def, ← Finset.add_sum_erase _ _ (hl_mem.mpr hu_mem), hrest,
          Finset.sum_map]; rfl
      have h2 : subsetWeight (leafContractWeight lam l u) (componentVertexFinset T' S' C') =
          lam l + ∑ w ∈ componentVertexFinset T' S' C', lam w.1 := by
        rw [subsetWeight_def, ← Finset.add_sum_erase _ (leafContractWeight lam l u) hu_mem,
          ← Finset.add_sum_erase _ (fun w ↦ lam w.1) hu_mem]
        have hother :
            ∑ w ∈ (componentVertexFinset T' S' C').erase u', leafContractWeight lam l u w =
              ∑ w ∈ (componentVertexFinset T' S' C').erase u', lam w.1 :=
          Finset.sum_congr rfl fun w hw ↦ by
            have hwu : w.1 ≠ u := fun h ↦ (Finset.mem_erase.mp hw).1 (Subtype.ext h)
            simp [hwu]
        rw [hother]; simp only [u', leafContractWeight_apply, ↓reduceIte]; ring
      exact h1.trans h2.symm
    · have hl_not : l ∉ componentVertexFinset T S (e C') := mt hl_mem.mp hu_mem
      have hset : componentVertexFinset T S (e C') =
          (componentVertexFinset T' S' C').map ⟨Subtype.val, Subtype.val_injective⟩ :=
        (Finset.erase_eq_self.mpr hl_not).symm.trans hrest
      rw [hset, subsetWeight_def, Finset.sum_map, subsetWeight_def]
      exact Finset.sum_congr rfl fun w hw ↦ by
        have hwu : w.1 ≠ u := fun h ↦ hu_mem ((Subtype.ext h : w = u') ▸ hw)
        simp [hwu]
  refine ⟨by convert (Fintype.card_congr e).symm, ?_⟩
  convert (Fintype.prod_equiv e
    (fun C' ↦ ratFuncQInt (subsetWeight (leafContractWeight lam l u)
      (componentVertexFinset T' S' C')))
    (fun C ↦ ratFuncQInt (subsetWeight lam (componentVertexFinset T S C)))
    fun C' ↦ congrArg ratFuncQInt (he_wt C').symm).symm

/-- The $A$-sum identity for leaf deletion–contraction (`L783–786`). -/
theorem sum_leafDelete_A_eq {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) {l u : V}
    (hlu : T.Adj l u) (hleaf : ∀ w : V, T.Adj l w → w = u)
    {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) :
    (∑ S ∈ T.edgeFinset.powerset.filter (fun S ↦ ∀ e ∈ S, l ∉ e),
      (1 - ratFuncQ) ^ ((∑ v : V, lam v) -
        Fintype.card (edgeSubgraph T S).ConnectedComponent) *
        (ratFuncQFactorial (∑ v : V, lam v) /
          ∏ C : (edgeSubgraph T S).ConnectedComponent,
            ratFuncQInt (subsetWeight lam (componentVertexFinset T S C)))) =
      (1 - ratFuncQ) ^ (lam l - 1) *
        (ratFuncQFactorial (∑ v : V, lam v) /
          (ratFuncQInt (lam l) *
            ratFuncQFactorial (∑ v : {v : V // v ≠ l}, leafDeleteWeight lam l v))) *
        ∑ S' ∈ (leafDeleteTree T l).edgeFinset.powerset,
          (1 - ratFuncQ) ^ ((∑ v : {v : V // v ≠ l}, leafDeleteWeight lam l v) -
            Fintype.card (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent) *
            (ratFuncQFactorial (∑ v : {v : V // v ≠ l}, leafDeleteWeight lam l v) /
              ∏ C : (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent,
                ratFuncQInt (subsetWeight (leafDeleteWeight lam l)
                  (componentVertexFinset (leafDeleteTree T l) S' C))) := by
  let _ := hT; let _ := hlu; let _ := hleaf
  rw [subset_leafDelete_A_bij T l, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S' _ ↦ ?_
  have hcomp := prod_leafDelete_A_components T l lam S'
  have hlam' : ∀ v : {v : V // v ≠ l}, 0 < leafDeleteWeight lam l v := fun v ↦ hlam v.1
  have hle' := card_connectedComponent_le_sum_weight (leafDeleteTree T l) S' hlam'
  have hwt := sum_leafDeleteWeight lam l
  have hlam_l : 1 ≤ lam l := hlam l
  have hne_l : ratFuncQInt (lam l) ≠ 0 := ratFuncQInt_ne_zero (hlam l)
  have hne_fac :
      ratFuncQFactorial (∑ v : {v : V // v ≠ l}, leafDeleteWeight lam l v) ≠ 0 :=
    ratFuncQFactorial_ne_zero _
  have hne_prod :
      (∏ C' : (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent,
        ratFuncQInt (subsetWeight (leafDeleteWeight lam l)
          (componentVertexFinset (leafDeleteTree T l) S' C'))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun C' _ ↦
      ratFuncQInt_ne_zero (subsetWeight_pos hlam' (componentVertexFinset_nonempty _ _ C'))
  have hexp :
      (∑ v : V, lam v) - Fintype.card (edgeSubgraph T (S'.map (inclEdge l))).ConnectedComponent =
        (lam l - 1) + ((∑ v : {v : V // v ≠ l}, leafDeleteWeight lam l v) -
          Fintype.card (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent) := by
    rw [hcomp.1, ← hwt]; omega
  rw [hexp, pow_add, hcomp.2]
  field_simp

/-- The $B$-sum identity for leaf deletion–contraction (`L790–792`). -/
theorem sum_leafDelete_B_eq {V : Type*} [Fintype V] [DecidableEq V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) {l u : V}
    (hlu : T.Adj l u) (hleaf : ∀ w : V, T.Adj l w → w = u) (lam : V → ℕ) :
    (∑ S ∈ T.edgeFinset.powerset.filter (fun S ↦ ∃ e ∈ S, l ∈ e),
      (1 - ratFuncQ) ^ ((∑ v : V, lam v) -
        Fintype.card (edgeSubgraph T S).ConnectedComponent) *
        (ratFuncQFactorial (∑ v : V, lam v) /
          ∏ C : (edgeSubgraph T S).ConnectedComponent,
            ratFuncQInt (subsetWeight lam (componentVertexFinset T S C)))) =
      ∑ S' ∈ (leafDeleteTree T l).edgeFinset.powerset,
        (1 - ratFuncQ) ^ ((∑ v : {v : V // v ≠ l}, leafContractWeight lam l u v) -
          Fintype.card (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent) *
          (ratFuncQFactorial (∑ v : {v : V // v ≠ l}, leafContractWeight lam l u v) /
            ∏ C : (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent,
              ratFuncQInt (subsetWeight (leafContractWeight lam l u)
                (componentVertexFinset (leafDeleteTree T l) S' C))) := by
  let _ := hT
  rw [subset_leafDelete_B_bij T hlu hleaf]
  refine Finset.sum_congr rfl fun S' _ ↦ ?_
  have hcomp := prod_leafDelete_B_components T hlu hleaf lam S'
  rw [hcomp.1, hcomp.2, sum_leafContractWeight lam hlu.ne]

/-- Identification of the prefactor fraction in leaf deletion–contraction with a
$q$-binomial coefficient times $[\lambda_l - 1]_q!$ (`L807`). -/
theorem ratFuncQFactorial_div_qInt_mul_qFactorial_eq_qBinom {V : Type*} [Fintype V]
    [DecidableEq V] {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) (l : V) :
    ratFuncQFactorial (∑ v : V, lam v) /
        (ratFuncQInt (lam l) *
          ratFuncQFactorial (∑ v : {v : V // v ≠ l}, leafDeleteWeight lam l v)) =
      ratFuncQFactorial (lam l - 1) * ratFuncQBinom (∑ v : V, lam v) (lam l) := by
  have hwt := sum_leafDeleteWeight lam l
  have hle : lam l ≤ ∑ v : V, lam v := by omega
  have hbin := QAnalogue.qBinom_mul_qFactorial ratFuncQ hle
  have hsub : (∑ v : V, lam v) - lam l = ∑ v : {v : V // v ≠ l}, leafDeleteWeight lam l v := by
    omega
  rw [hsub, ← ratFuncQBinom_def, ← ratFuncQFactorial_def, ← ratFuncQFactorial_def,
    ← ratFuncQFactorial_def] at hbin
  have hsucc := QAnalogue.qFactorial_succ ratFuncQ (lam l - 1)
  rw [Nat.sub_add_cancel (hlam l), ← ratFuncQFactorial_def, ← ratFuncQFactorial_def,
    ← ratFuncQInt_def] at hsucc
  have hne1 : ratFuncQInt (lam l) ≠ 0 := ratFuncQInt_ne_zero (hlam l)
  have hne2 : ratFuncQFactorial (∑ v : {v : V // v ≠ l}, leafDeleteWeight lam l v) ≠ 0 :=
    ratFuncQFactorial_ne_zero _
  rw [← hbin, hsucc]; field_simp

/-- Leaf deletion–contraction recursion for $[\Lambda_V]_q! \, c_T^\lambda(q)$ at a leaf $l$
(`L803–805`). -/
theorem ratFuncQFactorial_mul_qChromaticLeadCoeff_leaf_rec {V : Type*} [Fintype V]
    [DecidableEq V] (T : SimpleGraph V) (hT : T.IsTree) {l u : V}
    (hlu : T.Adj l u) (hleaf : ∀ w : V, T.Adj l w → w = u)
    {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) :
    ratFuncQFactorial (∑ v : V, lam v) * qChromaticLeadCoeff T lam =
      ratFuncQ ^ lam l * (ratFuncQ - 1) ^ (lam l - 1) *
        (ratFuncQFactorial (∑ v : V, lam v) /
          (ratFuncQInt (lam l) *
            ratFuncQFactorial (∑ v : {v : V // v ≠ l}, leafDeleteWeight lam l v))) *
        (ratFuncQFactorial (∑ v : {v : V // v ≠ l}, leafDeleteWeight lam l v) *
          qChromaticLeadCoeff (leafDeleteTree T l) (leafDeleteWeight lam l)) -
        ratFuncQFactorial (∑ v : {v : V // v ≠ l}, leafContractWeight lam l u v) *
          qChromaticLeadCoeff (leafDeleteTree T l) (leafContractWeight lam l u) := by
  classical
  let T' := leafDeleteTree T l
  have hT' : T'.IsTree := isTree_leafDeleteTree T hT hlu hleaf
  let lam' := leafDeleteWeight lam l; let lamPlus := leafContractWeight lam l u
  have hlam' : ∀ v, 0 < lam' v := fun v ↦ hlam v.1
  have hlamPlus : ∀ v, 0 < lamPlus v := fun v ↦ by
    simp only [lamPlus, leafContractWeight_apply]; split_ifs
    · exact Nat.add_pos_left (hlam u) (lam l)
    · exact hlam v.1
  have hmain := ratFuncQFactorial_mul_qChromaticLeadCoeff_eq_of_isTree T hT hlam
  have hdel : ratFuncQFactorial (∑ v : {v : V // v ≠ l}, lam' v) * qChromaticLeadCoeff T' lam' =
      ratFuncQ ^ (∑ v : {v : V // v ≠ l}, lam' v) *
        (-1 : RatFunc ℚ) ^ (Fintype.card {v : V // v ≠ l} + ∑ v : {v : V // v ≠ l}, lam' v) *
        ∑ S' ∈ (leafDeleteTree T l).edgeFinset.powerset,
          (1 - ratFuncQ) ^ ((∑ v : {v : V // v ≠ l}, lam' v) -
            Fintype.card (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent) *
            (ratFuncQFactorial (∑ v : {v : V // v ≠ l}, lam' v) /
              ∏ C : (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent,
                ratFuncQInt (subsetWeight lam'
                  (componentVertexFinset (leafDeleteTree T l) S' C))) := by
    convert ratFuncQFactorial_mul_qChromaticLeadCoeff_eq_of_isTree T' hT' hlam'
  have hcon : ratFuncQFactorial (∑ v : {v : V // v ≠ l}, lamPlus v) *
        qChromaticLeadCoeff T' lamPlus =
      ratFuncQ ^ (∑ v : {v : V // v ≠ l}, lamPlus v) *
        (-1 : RatFunc ℚ) ^ (Fintype.card {v : V // v ≠ l} +
          ∑ v : {v : V // v ≠ l}, lamPlus v) *
        ∑ S' ∈ (leafDeleteTree T l).edgeFinset.powerset,
          (1 - ratFuncQ) ^ ((∑ v : {v : V // v ≠ l}, lamPlus v) -
            Fintype.card (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent) *
            (ratFuncQFactorial (∑ v : {v : V // v ≠ l}, lamPlus v) /
              ∏ C : (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent,
                ratFuncQInt (subsetWeight lamPlus
                  (componentVertexFinset (leafDeleteTree T l) S' C))) := by
    convert ratFuncQFactorial_mul_qChromaticLeadCoeff_eq_of_isTree T' hT' hlamPlus
  have hfilter_eq :
      (T.edgeFinset.powerset.filter fun S ↦ ¬ ∀ e ∈ S, l ∉ e) =
        T.edgeFinset.powerset.filter (fun S ↦ ∃ e ∈ S, l ∈ e) :=
    Finset.filter_congr fun S _ ↦ by push Not; rfl
  have hsplit := Finset.sum_filter_add_sum_filter_not T.edgeFinset.powerset
    (fun S ↦ ∀ e ∈ S, l ∉ e) (fun S ↦ (1 - ratFuncQ) ^ ((∑ v : V, lam v) -
      Fintype.card (edgeSubgraph T S).ConnectedComponent) * (ratFuncQFactorial (∑ v : V, lam v) /
      ∏ C : (edgeSubgraph T S).ConnectedComponent,
        ratFuncQInt (subsetWeight lam (componentVertexFinset T S C))))
  rw [hfilter_eq] at hsplit
  have hA :
      (∑ S ∈ T.edgeFinset.powerset.filter (fun S ↦ ∀ e ∈ S, l ∉ e),
          (1 - ratFuncQ) ^ ((∑ v : V, lam v) -
            Fintype.card (edgeSubgraph T S).ConnectedComponent) *
            (ratFuncQFactorial (∑ v : V, lam v) /
              ∏ C : (edgeSubgraph T S).ConnectedComponent,
                ratFuncQInt (subsetWeight lam (componentVertexFinset T S C)))) =
        (1 - ratFuncQ) ^ (lam l - 1) *
          (ratFuncQFactorial (∑ v : V, lam v) /
            (ratFuncQInt (lam l) *
              ratFuncQFactorial (∑ v : {v : V // v ≠ l}, lam' v))) *
          ∑ S' ∈ (leafDeleteTree T l).edgeFinset.powerset,
            (1 - ratFuncQ) ^ ((∑ v : {v : V // v ≠ l}, lam' v) -
              Fintype.card (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent) *
              (ratFuncQFactorial (∑ v : {v : V // v ≠ l}, lam' v) /
                ∏ C : (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent,
                  ratFuncQInt (subsetWeight lam'
                    (componentVertexFinset (leafDeleteTree T l) S' C))) := by
    convert sum_leafDelete_A_eq T hT hlu hleaf hlam
  have hB :
      (∑ S ∈ T.edgeFinset.powerset.filter (fun S ↦ ∃ e ∈ S, l ∈ e),
          (1 - ratFuncQ) ^ ((∑ v : V, lam v) -
            Fintype.card (edgeSubgraph T S).ConnectedComponent) *
            (ratFuncQFactorial (∑ v : V, lam v) /
              ∏ C : (edgeSubgraph T S).ConnectedComponent,
                ratFuncQInt (subsetWeight lam (componentVertexFinset T S C)))) =
        ∑ S' ∈ (leafDeleteTree T l).edgeFinset.powerset,
          (1 - ratFuncQ) ^ ((∑ v : {v : V // v ≠ l}, lamPlus v) -
            Fintype.card (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent) *
            (ratFuncQFactorial (∑ v : {v : V // v ≠ l}, lamPlus v) /
              ∏ C : (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent,
                ratFuncQInt (subsetWeight lamPlus
                  (componentVertexFinset (leafDeleteTree T l) S' C))) := by
    convert sum_leafDelete_B_eq T hT hlu hleaf lam
  have hsum_split :
      (∑ S ∈ T.edgeFinset.powerset,
          (1 - ratFuncQ) ^ ((∑ v : V, lam v) -
            Fintype.card (edgeSubgraph T S).ConnectedComponent) *
            (ratFuncQFactorial (∑ v : V, lam v) /
              ∏ C : (edgeSubgraph T S).ConnectedComponent,
                ratFuncQInt (subsetWeight lam (componentVertexFinset T S C)))) =
        ((1 - ratFuncQ) ^ (lam l - 1) *
          (ratFuncQFactorial (∑ v : V, lam v) /
            (ratFuncQInt (lam l) *
              ratFuncQFactorial (∑ v : {v : V // v ≠ l}, lam' v))) *
          ∑ S' ∈ (leafDeleteTree T l).edgeFinset.powerset,
            (1 - ratFuncQ) ^ ((∑ v : {v : V // v ≠ l}, lam' v) -
              Fintype.card (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent) *
              (ratFuncQFactorial (∑ v : {v : V // v ≠ l}, lam' v) /
                ∏ C : (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent,
                  ratFuncQInt (subsetWeight lam'
                    (componentVertexFinset (leafDeleteTree T l) S' C)))) +
        ∑ S' ∈ (leafDeleteTree T l).edgeFinset.powerset,
          (1 - ratFuncQ) ^ ((∑ v : {v : V // v ≠ l}, lamPlus v) -
            Fintype.card (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent) *
            (ratFuncQFactorial (∑ v : {v : V // v ≠ l}, lamPlus v) /
              ∏ C : (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent,
                ratFuncQInt (subsetWeight lamPlus
                  (componentVertexFinset (leafDeleteTree T l) S' C))) := by
    exact hsplit.symm.trans (congrArg₂ (· + ·) hA hB)
  have hmain' : ratFuncQFactorial (∑ v : V, lam v) * qChromaticLeadCoeff T lam =
      ratFuncQ ^ (∑ v : V, lam v) * (-1 : RatFunc ℚ) ^ (Fintype.card V + ∑ v : V, lam v) *
        (((1 - ratFuncQ) ^ (lam l - 1) *
          (ratFuncQFactorial (∑ v : V, lam v) /
            (ratFuncQInt (lam l) *
              ratFuncQFactorial (∑ v : {v : V // v ≠ l}, lam' v))) *
          ∑ S' ∈ (leafDeleteTree T l).edgeFinset.powerset,
            (1 - ratFuncQ) ^ ((∑ v : {v : V // v ≠ l}, lam' v) -
              Fintype.card (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent) *
              (ratFuncQFactorial (∑ v : {v : V // v ≠ l}, lam' v) /
                ∏ C : (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent,
                  ratFuncQInt (subsetWeight lam'
                    (componentVertexFinset (leafDeleteTree T l) S' C)))) +
        ∑ S' ∈ (leafDeleteTree T l).edgeFinset.powerset,
          (1 - ratFuncQ) ^ ((∑ v : {v : V // v ≠ l}, lamPlus v) -
            Fintype.card (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent) *
            (ratFuncQFactorial (∑ v : {v : V // v ≠ l}, lamPlus v) /
              ∏ C : (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent,
                ratFuncQInt (subsetWeight lamPlus
                  (componentVertexFinset (leafDeleteTree T l) S' C)))) := by
    rw [hmain]
    congr 1
    refine Eq.trans (Finset.sum_congr rfl fun S _ ↦ ?_) hsum_split
    convert rfl
  rw [mul_add] at hmain'
  rw [hmain', hdel, hcon]
  have hwt1 : ∑ v : V, lam v = lam l + ∑ v : {v : V // v ≠ l}, lam' v :=
    (sum_leafDeleteWeight lam l).symm
  have hwt2 : ∑ v : V, lam v = ∑ v : {v : V // v ≠ l}, lamPlus v :=
    (sum_leafContractWeight lam hlu.ne).symm
  have hcardV : Fintype.card V = Fintype.card {v : V // v ≠ l} + 1 := by
    have hsum := (Fintype.card_congr (Equiv.sumCompl (fun v : V ↦ v = l))).symm.trans
      Fintype.card_sum
    have h1 : Fintype.card {v : V // v = l} = 1 := by
      let _ : Unique {v : V // v = l} := ⟨⟨⟨l, rfl⟩⟩, fun x ↦ Subtype.ext x.2⟩
      exact Fintype.card_unique
    rw [h1, add_comm] at hsum
    exact hsum
  have hsign1 :
      (-1 : RatFunc ℚ) ^ (Fintype.card V + ∑ v : V, lam v) * (1 - ratFuncQ) ^ (lam l - 1) =
        (-1 : RatFunc ℚ) ^ (Fintype.card {v : V // v ≠ l} + ∑ v : {v : V // v ≠ l}, lam' v) *
          (ratFuncQ - 1) ^ (lam l - 1) := by
    have h1q : (1 - ratFuncQ : RatFunc ℚ) ^ (lam l - 1) =
        (-1 : RatFunc ℚ) ^ (lam l - 1) * (ratFuncQ - 1) ^ (lam l - 1) := by
      rw [← mul_pow]; congr 1; ring
    rw [h1q, ← mul_assoc, ← pow_add]; congr 1
    have hlam_l : 1 ≤ lam l := hlam l
    have hexp : Fintype.card V + ∑ v : V, lam v + (lam l - 1) =
        (Fintype.card {v : V // v ≠ l} + ∑ v : {v : V // v ≠ l}, lam' v) + 2 * lam l := by omega
    rw [hexp, pow_add, pow_mul, neg_one_sq, one_pow, mul_one]
  have hsign2 : (-1 : RatFunc ℚ) ^ (Fintype.card V + ∑ v : V, lam v) =
      -((-1 : RatFunc ℚ) ^
        (Fintype.card {v : V // v ≠ l} + ∑ v : {v : V // v ≠ l}, lamPlus v)) := by
    rw [hcardV, ← hwt2]
    have hexp : Fintype.card {v : V // v ≠ l} + 1 + ∑ v : V, lam v =
        (Fintype.card {v : V // v ≠ l} + ∑ v : V, lam v) + 1 := by omega
    rw [hexp, pow_succ, mul_neg_one]
  have hqpow : ratFuncQ ^ (∑ v : V, lam v) =
      ratFuncQ ^ lam l * ratFuncQ ^ (∑ v : {v : V // v ≠ l}, lam' v) := by
    rw [hwt1, pow_add]
  let A₁ := ratFuncQ ^ (∑ v : {v : V // v ≠ l}, lam' v)
  let S₁ := (-1 : RatFunc ℚ) ^ (Fintype.card {v : V // v ≠ l} +
    ∑ v : {v : V // v ≠ l}, lam' v)
  let F₁ := ratFuncQFactorial (∑ v : V, lam v) /
    (ratFuncQInt (lam l) * ratFuncQFactorial (∑ v : {v : V // v ≠ l}, lam' v))
  let P₁ := ∑ S' ∈ (leafDeleteTree T l).edgeFinset.powerset,
    (1 - ratFuncQ) ^ ((∑ v : {v : V // v ≠ l}, lam' v) -
      Fintype.card (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent) *
      (ratFuncQFactorial (∑ v : {v : V // v ≠ l}, lam' v) /
        ∏ C : (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent,
          ratFuncQInt (subsetWeight lam'
            (componentVertexFinset (leafDeleteTree T l) S' C)))
  let P₂ := ∑ S' ∈ (leafDeleteTree T l).edgeFinset.powerset,
    (1 - ratFuncQ) ^ ((∑ v : {v : V // v ≠ l}, lamPlus v) -
      Fintype.card (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent) *
      (ratFuncQFactorial (∑ v : {v : V // v ≠ l}, lamPlus v) /
        ∏ C : (edgeSubgraph (leafDeleteTree T l) S').ConnectedComponent,
          ratFuncQInt (subsetWeight lamPlus
            (componentVertexFinset (leafDeleteTree T l) S' C)))
  have hpart1 :
      ratFuncQ ^ (∑ v : V, lam v) * (-1 : RatFunc ℚ) ^ (Fintype.card V + ∑ v : V, lam v) *
          ((1 - ratFuncQ) ^ (lam l - 1) * F₁ * P₁) =
        ratFuncQ ^ lam l * (ratFuncQ - 1) ^ (lam l - 1) * F₁ * (A₁ * S₁ * P₁) := by
    calc
      ratFuncQ ^ (∑ v : V, lam v) * (-1 : RatFunc ℚ) ^ (Fintype.card V + ∑ v : V, lam v) *
          ((1 - ratFuncQ) ^ (lam l - 1) * F₁ * P₁)
          = (ratFuncQ ^ lam l * A₁) *
              ((-1 : RatFunc ℚ) ^ (Fintype.card V + ∑ v : V, lam v) *
                (1 - ratFuncQ) ^ (lam l - 1)) * F₁ * P₁ := by rw [hqpow]; ring
      _ = (ratFuncQ ^ lam l * A₁) * (S₁ * (ratFuncQ - 1) ^ (lam l - 1)) * F₁ * P₁ := by
            rw [hsign1]
      _ = ratFuncQ ^ lam l * (ratFuncQ - 1) ^ (lam l - 1) * F₁ * (A₁ * S₁ * P₁) := by ring
  have hpart2 :
      ratFuncQ ^ (∑ v : V, lam v) * (-1 : RatFunc ℚ) ^ (Fintype.card V + ∑ v : V, lam v) * P₂ =
        -(ratFuncQ ^ (∑ v : {v : V // v ≠ l}, lamPlus v) *
          (-1 : RatFunc ℚ) ^ (Fintype.card {v : V // v ≠ l} +
            ∑ v : {v : V // v ≠ l}, lamPlus v) * P₂) := by
    rw [hsign2, ← hwt2]; ring
  exact (congrArg₂ (· + ·) hpart1 hpart2).trans (sub_eq_add_neg _ _).symm

end LeafDeletionContraction

section UnweightedLeadingCoeff

/-- For any tree $T$ on $d = |V|$ vertices, $c_T^{\mathbf{1}}(q)$ equals both the subset
expansion $(q - q^2)^d \sum_{S \subseteq E} \prod_{C \in P(S)} (1 - q^{|C|})^{-1}$ and the
linear-extension major-index formula $\frac{1}{[d]_q!} \sum_{(\rho, \sigma)}
q^{d + \mathrm{maj}(\sigma)}$ (`cor:c1T`). -/
theorem qChromaticLeadCoeff_one_eq_sum_maj_and_subsets {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) :
    qChromaticLeadCoeff T (fun _ ↦ 1) =
        (ratFuncQ - ratFuncQ ^ 2) ^ Fintype.card V *
          ∑ S ∈ T.edgeFinset.powerset,
            ∏ C : (edgeSubgraph T S).ConnectedComponent,
              (1 - ratFuncQ ^ (componentVertexFinset T S C).card)⁻¹ ∧
      qChromaticLeadCoeff T (fun _ ↦ 1) =
        (ratFuncQFactorial (Fintype.card V))⁻¹ *
          ∑ ρ : T.AcyclicOrientation,
            ∑ σ ∈ Order.jordanHolderSet ρ.InducedPoset
                (Order.naturalLabeling ρ.InducedPoset),
              ratFuncQ ^ (Fintype.card V + σ.majorIndex) :=
  ⟨qChromaticLeadCoeff_one_eq_sum_subsets_of_isTree T hT, qChromaticLeadCoeff_one_eq T⟩

/-- Direct equality between the subset formula and the major-index linear-extension formula for
trees (`cor:c1T`). -/
theorem sum_subsets_one_eq_inv_qFactorial_mul_sum_maj_of_isTree {V : Type*} [Fintype V]
    (T : SimpleGraph V) [DecidableRel T.Adj] (hT : T.IsTree) :
    (ratFuncQ - ratFuncQ ^ 2) ^ Fintype.card V *
        ∑ S ∈ T.edgeFinset.powerset,
          ∏ C : (edgeSubgraph T S).ConnectedComponent,
            (1 - ratFuncQ ^ (componentVertexFinset T S C).card)⁻¹ =
      (ratFuncQFactorial (Fintype.card V))⁻¹ *
        ∑ ρ : T.AcyclicOrientation,
          ∑ σ ∈ Order.jordanHolderSet ρ.InducedPoset
              (Order.naturalLabeling ρ.InducedPoset),
            ratFuncQ ^ (Fintype.card V + σ.majorIndex) :=
  (qChromaticLeadCoeff_one_eq_sum_subsets_of_isTree T hT).symm.trans
    (qChromaticLeadCoeff_one_eq T)

/-- The nonnegative polynomial $q^{-d} [d]_q! \, c_G^{\mathbf{1}}(q) \in \mathbb{N}[q]$ given by
$\sum_{\rho} \sum_{\sigma} q^{\mathrm{maj}(\sigma)}$. -/
noncomputable def leadCoeffPoly {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ[X] :=
  ∑ ρ : G.AcyclicOrientation,
    ∑ σ ∈ Order.jordanHolderSet ρ.InducedPoset (Order.naturalLabeling ρ.InducedPoset),
      Polynomial.X ^ σ.majorIndex

/-- Definitional unfolding of `leadCoeffPoly`. -/
theorem leadCoeffPoly_def {V : Type*} [Fintype V] (G : SimpleGraph V) :
    leadCoeffPoly G =
      ∑ ρ : G.AcyclicOrientation,
        ∑ σ ∈ Order.jordanHolderSet ρ.InducedPoset (Order.naturalLabeling ρ.InducedPoset),
          Polynomial.X ^ σ.majorIndex := by
  unfold leadCoeffPoly; rfl

/-- Exact polynomial identity $[d]_q! \, c_G^{\mathbf{1}}(q) = q^d \, \mathrm{leadCoeffPoly}(G)(q)$
in $\mathbb{Q}(q)$. -/
theorem ratFuncQFactorial_mul_qChromaticLeadCoeff_one_eq {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    ratFuncQFactorial (Fintype.card V) * qChromaticLeadCoeff G (fun _ ↦ 1) =
      ratFuncQ ^ Fintype.card V *
        algebraMap ℚ[X] (RatFunc ℚ) ((leadCoeffPoly G).map (Nat.castRingHom ℚ)) := by
  rw [qChromaticLeadCoeff_one_eq G, ← mul_assoc,
    mul_inv_cancel₀ (ratFuncQFactorial_ne_zero (Fintype.card V)), one_mul, leadCoeffPoly_def]
  simp only [Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X, map_sum, map_pow,
    ← ratFuncQ_def, pow_add, ← Finset.mul_sum]

/-- For every finite graph $G$ (and in particular every tree $T$), $q^{-d} [d]_q! \,
c_G^{\mathbf{1}}(q)$ lies in $\mathbb{N}[q]$ and equals $\sum_{(\rho, \sigma)}
q^{\mathrm{maj}(\sigma)}$ (`cor:c1T`). -/
theorem exists_natPoly_qFactorial_mul_qChromaticLeadCoeff_one {V : Type*} [Fintype V]
    (G : SimpleGraph V) :
    ∃ p : ℕ[X],
      ratFuncQFactorial (Fintype.card V) * qChromaticLeadCoeff G (fun _ ↦ 1) =
        ratFuncQ ^ Fintype.card V *
          algebraMap ℚ[X] (RatFunc ℚ) (p.map (Nat.castRingHom ℚ)) ∧
        p = ∑ ρ : G.AcyclicOrientation,
          ∑ σ ∈ Order.jordanHolderSet ρ.InducedPoset (Order.naturalLabeling ρ.InducedPoset),
            Polynomial.X ^ σ.majorIndex :=
  ⟨leadCoeffPoly G, ratFuncQFactorial_mul_qChromaticLeadCoeff_one_eq G, leadCoeffPoly_def G⟩

/-- Independence of `leadCoeffPoly G` from the choice of natural labelings of the induced
posets. -/
theorem leadCoeffPoly_eq_sum_of_isNaturalLabeling {V : Type*} [Fintype V] (G : SimpleGraph V)
    (ω : ∀ ρ : G.AcyclicOrientation, ρ.InducedPoset ≃ Fin (Fintype.card V))
    (hω : ∀ ρ : G.AcyclicOrientation, Order.IsNaturalLabeling (ω ρ)) :
    leadCoeffPoly G =
      ∑ ρ : G.AcyclicOrientation,
        ∑ σ ∈ Order.jordanHolderSet ρ.InducedPoset (ω ρ),
          Polynomial.X ^ σ.majorIndex := by
  let p : ℕ[X] := ∑ ρ : G.AcyclicOrientation,
    ∑ σ ∈ Order.jordanHolderSet ρ.InducedPoset (ω ρ), Polynomial.X ^ σ.majorIndex
  have h1 := ratFuncQFactorial_mul_qChromaticLeadCoeff_one_eq G
  have h2 : ratFuncQFactorial (Fintype.card V) * qChromaticLeadCoeff G (fun _ ↦ 1) =
      ratFuncQ ^ Fintype.card V * algebraMap ℚ[X] (RatFunc ℚ) (p.map (Nat.castRingHom ℚ)) := by
    rw [qChromaticLeadCoeff_one_eq_of_isNaturalLabeling G ω hω, ← mul_assoc,
      mul_inv_cancel₀ (ratFuncQFactorial_ne_zero (Fintype.card V)), one_mul]
    simp only [p, Polynomial.map_sum, Polynomial.map_pow, Polynomial.map_X, map_sum, map_pow,
      ← ratFuncQ_def, pow_add, ← Finset.mul_sum]
  have hq : ratFuncQ ^ Fintype.card V ≠ 0 := pow_ne_zero _ ratFuncQ_ne_zero
  exact Polynomial.map_injective (Nat.castRingHom ℚ) Nat.cast_injective
    (RatFunc.algebraMap_injective ℚ (mul_left_cancel₀ hq (h1.symm.trans h2)))

/-- `leadCoeffPoly G` is nonzero for every finite graph $G$. -/
theorem leadCoeffPoly_ne_zero {V : Type*} [Fintype V] (G : SimpleGraph V) :
    leadCoeffPoly G ≠ 0 := by
  intro h0
  have hev : (leadCoeffPoly G).eval 1 = 0 := by rw [h0, Polynomial.eval_zero]
  rw [leadCoeffPoly_def] at hev
  simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X, one_pow,
    Finset.sum_const, smul_eq_mul, mul_one] at hev
  obtain ⟨ρ⟩ := SimpleGraph.nonempty_acyclicOrientation G
  have hpos : 0 < (Order.jordanHolderSet ρ.InducedPoset
      (Order.naturalLabeling ρ.InducedPoset)).card :=
    Finset.card_pos.mpr ⟨1, Order.one_mem_jordanHolderSet_of_isNaturalLabeling
      (Order.isNaturalLabeling_naturalLabeling ρ.InducedPoset)⟩
  have hle : (Order.jordanHolderSet ρ.InducedPoset
      (Order.naturalLabeling ρ.InducedPoset)).card ≤
        ∑ r : G.AcyclicOrientation,
          (Order.jordanHolderSet r.InducedPoset (Order.naturalLabeling r.InducedPoset)).card :=
    Finset.single_le_sum (f := fun r : G.AcyclicOrientation ↦
      (Order.jordanHolderSet r.InducedPoset (Order.naturalLabeling r.InducedPoset)).card)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ ρ)
  omega

end UnweightedLeadingCoeff

end Papers.arxiv_2403_19573
