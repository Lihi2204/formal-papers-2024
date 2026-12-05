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

public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Papers.arxiv_2403_19573.Defs

import PaperLib.Order.MobiusInversion.Inversion
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Möbius Inversion, Uniqueness, and Low-Order Computations for $q$-Chromatic Polynomials

This module proves polynomial uniqueness from evaluations at $[n]_q$ (`Lemma lem:unique`), the
flat Möbius inversion formula and existence/uniqueness of $\widetilde{\chi}_G^\lambda(q, x)$
(`Theorem thm:chitildepoly` and `Theorem thm:mobiusformula`, including acyclic and tree
specializations), the constant and linear coefficients of $\widetilde{\chi}_T^\lambda(q, x)$ for
trees (`Remark rmk:linear-coeff`), the 0-indexed vs. 1-indexed shift identity and Loebl's
inclusion–exclusion and complete-graph formulas (`Remark rem:loebl`), and the path $P_2$
computations (`Example ex:path`).

## Main declarations

- `Papers.arxiv_2403_19573.eq_of_eval_ratFuncQInt_eq`,
  `Papers.arxiv_2403_19573.eq_of_eval_ratFuncQInt_eq_nat`: polynomial uniqueness from $[n]_q$
  evaluations.
- `Papers.arxiv_2403_19573.qChromaticCount_eq_sum_moebius`,
  `Papers.arxiv_2403_19573.qChromaticPoly_eval_ratFuncQInt`,
  `Papers.arxiv_2403_19573.existsUnique_qChromaticPoly`,
  `Papers.arxiv_2403_19573.qChromaticPoly_eq_mobiusFormula`,
  `Papers.arxiv_2403_19573.moebius_bot_eq_neg_one_pow_of_isAcyclic`,
  `Papers.arxiv_2403_19573.qChromaticPoly_eq_sum_subsets_of_isTree`: flat Möbius inversion and
  tree subset expansions.
- `Papers.arxiv_2403_19573.qChromaticPoly_coeff_zero`,
  `Papers.arxiv_2403_19573.qChromaticPoly_coeff_one_of_isTree`,
  `Papers.arxiv_2403_19573.qChromaticPoly_coeff_one_eq_of_isTree`: constant and linear
  coefficients on trees.
- `Papers.arxiv_2403_19573.sum_zeroIndexed_coloring_eq_loebl`,
  `Papers.arxiv_2403_19573.qChromaticOneCount_eq_pow_mul_zeroIndexed`,
  `Papers.arxiv_2403_19573.qChromaticOneCount_eq_loebl_shifted`,
  `Papers.arxiv_2403_19573.sum_zeroIndexed_complete`,
  `Papers.arxiv_2403_19573.qChromaticOneCount_complete`,
  `Papers.arxiv_2403_19573.qChromaticOneCount_complete_eq_zero_of_lt`: Loebl
  inclusion–exclusion and complete-graph formulas.
- `Papers.arxiv_2403_19573.qChromaticOneCount_path_two`,
  `Papers.arxiv_2403_19573.qChromaticPoly_path_two_one`,
  `Papers.arxiv_2403_19573.qChromaticCount_path_two_one_two`,
  `Papers.arxiv_2403_19573.qChromaticPoly_path_two_one_two`: $P_2$ example table.

## Source correspondence

- `qchromatic.tex`:
  - `thm:chitildepoly` (lines 204–210), `ex:path` (lines 217–233), `lem:unique`
    (lines 385–393), `rem:loebl` (lines 533–558), `thm:mobiusformula` (lines 685–713),
    `rmk:linear-coeff` (lines 715–726).
-/

public section

open scoped Polynomial

namespace Papers.arxiv_2403_19573

section Uniqueness

/-- Two polynomials in $\mathbb{Q}(q)[x]$ agreeing at $[n]_q$ for all $n > 0$ are equal. -/
theorem eq_of_eval_ratFuncQInt_eq {f g : Polynomial (RatFunc ℚ)}
    (h : ∀ n : ℕ, 0 < n → f.eval (ratFuncQInt n) = g.eval (ratFuncQInt n)) :
    f = g := by
  classical
  by_contra hne
  have hp : f - g ≠ 0 := sub_ne_zero.mpr hne
  let S : Finset (RatFunc ℚ) :=
    (Finset.range ((f - g).natDegree + 1)).image fun k ↦ ratFuncQInt (k + 1)
  have hcard : S.card = (f - g).natDegree + 1 := by
    rw [Finset.card_image_of_injective _ fun a b hab ↦
        Nat.succ.inj (ratFuncQInt_injective hab),
      Finset.card_range]
  have hsub : S.val ≤ (f - g).roots := by
    rw [Finset.val_le_iff_val_subset]
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨k, _, rfl⟩ := hx
    rw [Polynomial.mem_roots hp, Polynomial.IsRoot, Polynomial.eval_sub, sub_eq_zero]
    exact h (k + 1) (Nat.succ_pos k)
  have hle : S.card ≤ (f - g).natDegree :=
    (Multiset.card_le_card hsub).trans (Polynomial.card_roots' (f - g))
  omega

/-- Two polynomials in $\mathbb{Q}(q)[x]$ agreeing at $[n]_q$ for all $n \in \mathbb{N}$ are
equal. -/
theorem eq_of_eval_ratFuncQInt_eq_nat {f g : Polynomial (RatFunc ℚ)}
    (h : ∀ n : ℕ, f.eval (ratFuncQInt n) = g.eval (ratFuncQInt n)) :
    f = g :=
  eq_of_eval_ratFuncQInt_eq fun n _ ↦ h n

end Uniqueness

section MobiusInversion

private noncomputable def monoEdges {V : Type*} [Fintype V] (G : SimpleGraph V) {n : ℕ}
    (c : V → Fin n) : Finset (Sym2 V) := by
  classical
  exact G.edgeFinset.filter fun e ↦
    Sym2.lift ⟨fun u v ↦ c u = c v, fun _ _ ↦ propext eq_comm⟩ e

private lemma mem_monoEdges {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    {c : V → Fin n} {u v : V} :
    s(u, v) ∈ monoEdges G c ↔ G.Adj u v ∧ c u = c v := by
  classical
  simp [monoEdges]

private lemma monoEdges_subset_edgeSet {V : Type*} [Fintype V] (G : SimpleGraph V) {n : ℕ}
    (c : V → Fin n) : ∀ e ∈ monoEdges G c, e ∈ G.edgeSet := by
  classical
  intro e he
  exact SimpleGraph.mem_edgeFinset.mp (Finset.filter_subset _ _ he)

private lemma walk_monoEdges_eq {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    {c : V → Fin n} {u v : V} (w : (edgeSubgraph G (monoEdges G c)).Walk u v) : c u = c v := by
  induction w with
  | nil => rfl
  | cons hab _ ih =>
    rw [edgeSubgraph_adj, mem_monoEdges] at hab
    exact hab.2.2.trans ih

private lemma isGraphFlat_monoEdges {V : Type*} [Fintype V] (G : SimpleGraph V) {n : ℕ}
    (c : V → Fin n) : IsGraphFlat G (monoEdges G c) := by
  rw [isGraphFlat_iff]
  exact ⟨monoEdges_subset_edgeSet G c, fun _ _ huv ⟨w⟩ ↦
    mem_monoEdges.mpr ⟨huv, walk_monoEdges_eq w⟩⟩

private noncomputable def monoFlat {V : Type*} [Fintype V] (G : SimpleGraph V) {n : ℕ}
    (c : V → Fin n) : GraphFlat G :=
  ⟨monoEdges G c, isGraphFlat_monoEdges G c⟩

private lemma monoFlat_eq_bot_iff {V : Type*} [Fintype V] {G : SimpleGraph V} {n : ℕ}
    {c : V → Fin n} :
    monoFlat G c = GraphFlat.bot G ↔ ∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v := by
  rw [GraphFlat.ext_iff, GraphFlat.bot_edges, Finset.eq_empty_iff_forall_notMem]
  constructor
  · intro h u v huv hcu
    exact h s(u, v) (mem_monoEdges.mpr ⟨huv, hcu⟩)
  · intro h e he
    induction e using Sym2.ind with
    | _ u v =>
      obtain ⟨huv, hcu⟩ := mem_monoEdges.mp he
      exact h huv hcu

private lemma subset_monoEdges_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    {S : Finset (Sym2 V)} (hS : ∀ e ∈ S, e ∈ G.edgeSet) {n : ℕ} (c : V → Fin n) :
    S ⊆ monoEdges G c ↔ ∀ ⦃u v : V⦄, (edgeSubgraph G S).Adj u v → c u = c v := by
  constructor
  · intro h u v huv
    rw [edgeSubgraph_adj] at huv
    exact (mem_monoEdges.mp (h huv.2)).2
  · intro h e he
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := hS s(u, v) he
      exact mem_monoEdges.mpr ⟨huv, h ((edgeSubgraph_adj G S u v).mpr ⟨huv, he⟩)⟩

private lemma sum_const_edgeSubgraph_eq_prod_qInt {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (S : Finset (Sym2 V)) (lam : V → ℕ) {R : Type*} [CommRing R] (q : R)
    (n : ℕ) (p : (V → Fin n) → Prop) [DecidablePred p]
    (hp : ∀ c, p c ↔ ∀ ⦃u v : V⦄, (edgeSubgraph G S).Adj u v → c u = c v) :
    (∑ c : V → Fin n, if p c then q ^ (∑ v : V, lam v * (c v : ℕ)) else 0) =
      ∏ C : (edgeSubgraph G S).ConnectedComponent,
        QAnalogue.qInt (q ^ subsetWeight lam (componentVertexFinset G S C)) n := by
  classical
  let H := edgeSubgraph G S
  have hconst_reach :
      ∀ {c : V → Fin n}, p c → ∀ {u v : V}, H.Reachable u v → c u = c v := by
    intro c hc u v hreach
    obtain ⟨w⟩ := hreach
    induction w with
    | nil => rfl
    | @cons a b _ hab _ ih => exact ((hp c).mp hc hab).trans ih
  have hbij :
      (∑ c : V → Fin n, if p c then q ^ (∑ v : V, lam v * (c v : ℕ)) else 0) =
        ∑ a : H.ConnectedComponent → Fin n,
          q ^ (∑ v : V, lam v * (a (H.connectedComponentMk v) : ℕ)) := by
    rw [← Finset.sum_filter]
    symm
    refine Finset.sum_bij (fun a _ v ↦ a (H.connectedComponentMk v)) ?_ ?_ ?_ ?_
    · intro a _
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, (hp _).mpr fun u v huv ↦ ?_⟩
      rw [SimpleGraph.ConnectedComponent.connectedComponentMk_eq_of_adj huv]
    · intro a₁ _ a₂ _ hEq
      funext C
      obtain ⟨v, rfl⟩ := C.exists_rep
      exact congrFun hEq v
    · intro c hc
      rw [Finset.mem_filter] at hc
      refine ⟨Quot.lift c (fun _ _ h ↦ hconst_reach hc.2 h), Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  rw [hbij]
  have hterm : ∀ a : H.ConnectedComponent → Fin n,
      q ^ (∑ v : V, lam v * (a (H.connectedComponentMk v) : ℕ)) =
        ∏ C : H.ConnectedComponent,
          (q ^ subsetWeight lam (componentVertexFinset G S C)) ^ (a C : ℕ) := by
    intro a
    have hpart : (∑ v : V, lam v * (a (H.connectedComponentMk v) : ℕ)) =
        ∑ C : H.ConnectedComponent,
          subsetWeight lam (componentVertexFinset G S C) * (a C : ℕ) := by
      have huniv : (Finset.univ : Finset H.ConnectedComponent).biUnion
          (fun C ↦ componentVertexFinset G S C) = Finset.univ := by
        ext v; simp [mem_componentVertexFinset]
      have hbi : (∑ v : V, lam v * (a (H.connectedComponentMk v) : ℕ)) =
          ∑ C : H.ConnectedComponent,
            ∑ v ∈ componentVertexFinset G S C, lam v * (a (H.connectedComponentMk v) : ℕ) := by
        rw [← huniv, Finset.sum_biUnion]
        intro C₁ _ C₂ _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro v hv₁ hv₂
        rw [mem_componentVertexFinset] at hv₁ hv₂
        exact hne (hv₁.symm.trans hv₂)
      rw [hbi]
      refine Finset.sum_congr rfl fun C _ ↦ ?_
      rw [subsetWeight_def, Finset.sum_mul]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      rw [mem_componentVertexFinset.mp hv]
    rw [hpart, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_congr rfl fun C _ ↦ by rw [pow_mul]
  simp_rw [hterm]
  rw [← Fintype.prod_sum fun C (j : Fin n) ↦
    (q ^ subsetWeight lam (componentVertexFinset G S C)) ^ (j : ℕ)]
  refine Finset.prod_congr rfl fun C _ ↦ ?_
  rw [QAnalogue.qInt_def, Fin.sum_univ_eq_sum_range]

private lemma qChromaticOneCount_eq_qChromaticCount {V : Type*} [Fintype V] (G : SimpleGraph V)
    {R : Type*} [CommSemiring R] (q : R) (n : ℕ) :
    qChromaticOneCount G q n = qChromaticCount G (fun _ ↦ 1) q n := by
  rw [qChromaticOneCount_def, qChromaticCount_def]
  simp

private lemma sum_coloring_zeroIndexed_eq_pow_mul {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : V → ℕ) {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qChromaticCount G lam q n =
      q ^ (∑ v : V, lam v) *
        ∑ c : G.Coloring (Fin n), q ^ (∑ v : V, lam v * (c v : ℕ)) := by
  rw [qChromaticCount_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ ↦ ?_
  rw [← pow_add]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ by ring

/-- Flat Möbius inversion formula for $\chi_G^\lambda(q, n)$ over an arbitrary commutative ring
$R$ (`thm:mobiusformula`, counting form). -/
theorem qChromaticCount_eq_sum_moebius {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : V → ℕ) {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qChromaticCount G lam q n =
      q ^ (∑ v : V, lam v) *
        ∑ F : GraphFlat G,
          (IncidenceAlgebra.mu ℤ (GraphFlat.bot G) F : R) *
            ∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
              QAnalogue.qInt (q ^ subsetWeight lam (componentVertexFinset G F.edges C)) n := by
  classical
  rw [sum_coloring_zeroIndexed_eq_pow_mul]
  congr 1
  let w : (V → Fin n) → R := fun c ↦ q ^ (∑ v : V, lam v * (c v : ℕ))
  let g : GraphFlat G → R := fun F ↦ ∑ c : V → Fin n, if monoFlat G c = F then w c else 0
  let f : GraphFlat G → R := fun F ↦ ∑ F' ∈ Finset.Ici F, g F'
  have hgbot : (∑ c : G.Coloring (Fin n), w c) = g (GraphFlat.bot G) := by
    dsimp only [g]
    rw [← Finset.sum_filter]
    refine Finset.sum_bij (fun c _ ↦ (c : V → Fin n)) ?_ ?_ ?_ ?_
    · intro c _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, monoFlat_eq_bot_iff.mpr fun _ _ h ↦ c.valid h⟩
    · intro c₁ _ c₂ _ hEq
      exact DFunLike.coe_injective hEq
    · intro c hc
      rw [Finset.mem_filter] at hc
      exact ⟨SimpleGraph.Coloring.mk c fun huv ↦ monoFlat_eq_bot_iff.mp hc.2 huv,
        Finset.mem_univ _, rfl⟩
    · intro _ _; rfl
  have hfF : ∀ F : GraphFlat G,
      f F = ∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
        QAnalogue.qInt (q ^ subsetWeight lam (componentVertexFinset G F.edges C)) n := by
    intro F
    have hf1 : f F = ∑ c : V → Fin n, if F ≤ monoFlat G c then w c else 0 := by
      have hterm : ∀ F' ∈ Finset.Ici F,
          g F' = ∑ c : V → Fin n,
            if F' = monoFlat G c then (if F ≤ monoFlat G c then w c else 0) else 0 := by
        intro F' hF'
        have hle : F ≤ F' := Finset.mem_Ici.mp hF'
        dsimp only [g]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        by_cases heq : monoFlat G c = F'
        · rw [ite_eq_left_iff.mpr (fun h ↦ absurd heq h),
            ite_eq_left_iff.mpr (fun h ↦ absurd heq.symm h),
            ite_eq_left_iff.mpr (fun h ↦ absurd (heq ▸ hle) h)]
        · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h heq),
            ite_eq_right_iff.mpr (fun h ↦ absurd h.symm heq)]
      rw [show f F = ∑ F' ∈ Finset.Ici F, g F' from rfl, Finset.sum_congr rfl hterm,
        Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ ?_
      by_cases hle : F ≤ monoFlat G c
      · rw [ite_eq_left_iff.mpr (fun h ↦ absurd hle h), Finset.sum_eq_single (monoFlat G c)]
        · simp
        · intro F' _ hne
          exact ite_eq_right_iff.mpr fun h ↦ absurd h hne
        · intro hmem
          exact absurd (Finset.mem_Ici.mpr hle) hmem
      · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hle)]
        refine Finset.sum_eq_zero fun F' hF' ↦ ?_
        exact ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ Finset.mem_Ici.mp hF') hle
    rw [hf1]
    exact sum_const_edgeSubgraph_eq_prod_qInt G F.edges lam q n (fun c ↦ F ≤ monoFlat G c)
      fun c ↦ by
        rw [GraphFlat.le_iff]
        exact subset_monoEdges_iff (isGraphFlat_iff.mp F.isFlat).1 c
  have hinv := (IncidenceAlgebra.moebius_inversion_top_iff (α := GraphFlat G) (M := R)
    (f := g) (g := f)).mp (fun _ ↦ rfl) (GraphFlat.bot G)
  rw [GraphFlat.Ici_bot] at hinv
  rw [hgbot, hinv]
  refine Finset.sum_congr rfl fun F _ ↦ by rw [zsmul_eq_mul, hfF F]

/-- For positive weights $\lambda : V \to \mathbb{Z}_{>0}$ and every $n \in \mathbb{N}$,
evaluating $\widetilde{\chi}_G^\lambda(q, x)$ at $[n]_q$ yields $\chi_G^\lambda(q, n)$. -/
theorem qChromaticPoly_eval_ratFuncQInt {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) (n : ℕ) :
    (qChromaticPoly G lam).eval (ratFuncQInt n) = qChromaticCount G lam ratFuncQ n := by
  rw [qChromaticPoly_def, qChromaticCount_eq_sum_moebius]
  simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_finsetSum,
    Polynomial.eval_prod]
  congr 1
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun C _ ↦ ?_
  exact mobiusFactor_eval_qInt
    (subsetWeight_pos hlam (componentVertexFinset_nonempty G F.edges C)) n

/-- Existence and uniqueness of the $q$-chromatic polynomial $\widetilde{\chi}_G^\lambda(q, x)
\in \mathbb{Q}(q)[x]$ (`thm:chitildepoly`). -/
theorem existsUnique_qChromaticPoly {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) :
    ∃! P : Polynomial (RatFunc ℚ),
      ∀ n : ℕ, 0 < n → P.eval (ratFuncQInt n) = qChromaticCount G lam ratFuncQ n :=
  ⟨qChromaticPoly G lam, fun n _ ↦ qChromaticPoly_eval_ratFuncQInt G hlam n, fun _ hP ↦
    eq_of_eval_ratFuncQInt_eq fun n hn ↦
      (hP n hn).trans (qChromaticPoly_eval_ratFuncQInt G hlam n).symm⟩

/-- Existence and uniqueness of $\widetilde{\chi}_G^\lambda(q, x)$ from evaluations at $[n]_q$
for all $n \in \mathbb{N}$. -/
theorem existsUnique_qChromaticPoly_nat {V : Type*} [Fintype V] (G : SimpleGraph V)
    {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) :
    ∃! P : Polynomial (RatFunc ℚ),
      ∀ n : ℕ, P.eval (ratFuncQInt n) = qChromaticCount G lam ratFuncQ n :=
  ⟨qChromaticPoly G lam, qChromaticPoly_eval_ratFuncQInt G hlam, fun _ hP ↦
    eq_of_eval_ratFuncQInt_eq_nat fun n ↦
      (hP n).trans (qChromaticPoly_eval_ratFuncQInt G hlam n).symm⟩

/-- Explicit flat Möbius formula for $\widetilde{\chi}_G^\lambda(q, x)$ (`thm:mobiusformula`,
general graph formula). -/
theorem qChromaticPoly_eq_mobiusFormula {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : V → ℕ) :
    qChromaticPoly G lam =
      Polynomial.C (ratFuncQ ^ (∑ v : V, lam v)) *
        ∑ F : GraphFlat G,
          Polynomial.C (IncidenceAlgebra.mu ℤ (GraphFlat.bot G) F : RatFunc ℚ) *
            ∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
              Polynomial.C
                  ((1 - ratFuncQ ^ subsetWeight lam (componentVertexFinset G F.edges C))⁻¹) *
                (1 - (1 + Polynomial.C ratFuncQ * Polynomial.X - Polynomial.X) ^
                  subsetWeight lam (componentVertexFinset G F.edges C)) := by
  rw [qChromaticPoly_def]
  congr 1
  refine Finset.sum_congr rfl fun F _ ↦ ?_
  congr 1
  refine Finset.prod_congr rfl fun C _ ↦ ?_
  rw [mobiusFactor_def]
  have hlin : 1 + Polynomial.C (ratFuncQ - 1) * Polynomial.X =
      1 + Polynomial.C ratFuncQ * Polynomial.X - Polynomial.X := by
    simp only [map_sub, map_one, sub_mul, one_mul]
    ring
  rw [hlin]

private lemma sum_powerset_neg_one_pow {α : Type*} [DecidableEq α] {R : Type*} [Ring R]
    (s : Finset α) :
    ∑ t ∈ s.powerset, (-1 : R) ^ t.card = if s = ∅ then 1 else 0 := by
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
    · have himg :
          ∑ t ∈ s.powerset, (-1 : R) ^ (insert a t).card =
            -∑ t ∈ s.powerset, (-1 : R) ^ t.card := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hnot : a ∉ t := Finset.notMem_of_mem_powerset_of_notMem ht ha
        rw [Finset.card_insert_of_notMem hnot, pow_succ, mul_neg_one]
      rw [himg, add_neg_cancel, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.insert_ne_empty a s)]
    · intro x hx y hy hxy
      exact Finset.insert_erase_invOn.2.injOn
        (Finset.notMem_of_mem_powerset_of_notMem hx ha)
        (Finset.notMem_of_mem_powerset_of_notMem hy ha) hxy
    · rw [Finset.disjoint_left]
      intro t ht1 ht2
      obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp ht2
      exact Finset.notMem_of_mem_powerset_of_notMem ht1 ha (Finset.mem_insert_self a u)

/-- On an acyclic graph $G$, the Möbius function on the Boolean lattice of flats satisfies
$\mu(\emptyset, F) = (-1)^{|F|}$. -/
theorem moebius_bot_eq_neg_one_pow_of_isAcyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hacyc : G.IsAcyclic) (F : GraphFlat G) :
    IncidenceAlgebra.mu ℤ (GraphFlat.bot G) F = (-1 : ℤ) ^ F.edges.card := by
  classical
  suffices h : ∀ (k : ℕ) (F : GraphFlat G), F.edges.card = k →
      IncidenceAlgebra.mu ℤ (GraphFlat.bot G) F = (-1 : ℤ) ^ k from h F.edges.card F rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro F hk
    rcases Nat.eq_zero_or_pos k with rfl | hkpos
    · have hbot : F = GraphFlat.bot G :=
        GraphFlat.ext ((Finset.card_eq_zero.mp hk).trans (GraphFlat.bot_edges G).symm)
      subst hbot
      simp
    · have hne : GraphFlat.bot G ≠ F := by
        intro hbot
        have := congrArg (fun X : GraphFlat G ↦ X.edges.card) hbot
        rw [GraphFlat.bot_edges, Finset.card_empty, hk] at this
        omega
      have hsum0 := IncidenceAlgebra.sum_Icc_mu_right (𝕜 := ℤ) (GraphFlat.bot G) F
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne] at hsum0
      have hFedge := (isGraphFlat_iff.mp F.isFlat).1
      let Φ : Finset (Sym2 V) → GraphFlat G := fun S ↦
        if hS : S ⊆ F.edges then ⟨S, isGraphFlat_of_isAcyclic hacyc fun e he ↦ hFedge e (hS he)⟩
        else GraphFlat.bot G
      have hΦ_eq : ∀ {S : Finset (Sym2 V)} (hS : S ⊆ F.edges), (Φ S).edges = S := fun hS ↦ by
        simp [Φ, hS]
      have hbij :
          ∑ F' ∈ Finset.Icc (GraphFlat.bot G) F,
              IncidenceAlgebra.mu ℤ (GraphFlat.bot G) F' =
            ∑ S ∈ F.edges.powerset, IncidenceAlgebra.mu ℤ (GraphFlat.bot G) (Φ S) := by
        symm
        refine Finset.sum_bij (fun S _ ↦ Φ S) ?_ ?_ ?_ fun _ _ ↦ rfl
        · intro S hS
          rw [Finset.mem_powerset] at hS
          rw [Finset.mem_Icc, GraphFlat.le_iff, GraphFlat.le_iff, GraphFlat.bot_edges, hΦ_eq hS]
          exact ⟨Finset.empty_subset _, hS⟩
        · intro S₁ hS₁ S₂ hS₂ hEq
          have := congrArg GraphFlat.edges hEq
          rwa [hΦ_eq (Finset.mem_powerset.mp hS₁), hΦ_eq (Finset.mem_powerset.mp hS₂)] at this
        · intro F' hF'
          rw [Finset.mem_Icc, GraphFlat.le_iff] at hF'
          exact ⟨F'.edges, Finset.mem_powerset.mpr hF'.2, GraphFlat.ext (hΦ_eq hF'.2)⟩
      have hsplit : F.edges ∈ F.edges.powerset := Finset.mem_powerset.mpr Finset.Subset.rfl
      have hpow0 : ∑ S ∈ F.edges.powerset, (-1 : ℤ) ^ S.card = 0 := by
        rw [sum_powerset_neg_one_pow]
        exact ite_eq_right_iff.mpr fun h ↦
          absurd h (Finset.card_pos.mp (hk.symm ▸ hkpos)).ne_empty
      have hrest :
          ∑ S ∈ F.edges.powerset.erase F.edges,
              IncidenceAlgebra.mu ℤ (GraphFlat.bot G) (Φ S) =
            ∑ S ∈ F.edges.powerset.erase F.edges, (-1 : ℤ) ^ S.card := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        obtain ⟨hSne, hSmem⟩ := Finset.mem_erase.mp hS
        rw [Finset.mem_powerset] at hSmem
        have hlt : S.card < k :=
          hk ▸ Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hSmem, hSne⟩)
        exact ih S.card hlt (Φ S) (by rw [hΦ_eq hSmem])
      rw [hbij, ← Finset.add_sum_erase _ _ hsplit, GraphFlat.ext (hΦ_eq Finset.Subset.rfl),
        hrest] at hsum0
      rw [← Finset.add_sum_erase _ _ hsplit, hk] at hpow0
      linear_combination hsum0 - hpow0

private lemma sum_graphFlat_eq_sum_powerset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hacyc : G.IsAcyclic) {α : Type*} [AddCommMonoid α]
    (f : Finset (Sym2 V) → α) :
    (∑ F : GraphFlat G, f F.edges) = ∑ S ∈ G.edgeFinset.powerset, f S := by
  classical
  refine Finset.sum_bij (fun F _ ↦ F.edges) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro F _
    rw [Finset.mem_powerset]
    intro e he
    exact SimpleGraph.mem_edgeFinset.mpr ((isGraphFlat_iff.mp F.isFlat).1 e he)
  · exact fun _ _ _ _ h ↦ GraphFlat.ext h
  · intro S hS
    rw [Finset.mem_powerset] at hS
    exact ⟨⟨S, isGraphFlat_of_isAcyclic hacyc fun e he ↦ SimpleGraph.mem_edgeFinset.mp (hS he)⟩,
      Finset.mem_univ _, rfl⟩

/-- Subset expansion of $\chi_G^\lambda(q, n)$ for an acyclic graph $G$ over any commutative ring
$R$. -/
theorem qChromaticCount_eq_sum_subsets_of_isAcyclic {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hacyc : G.IsAcyclic) (lam : V → ℕ)
    {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qChromaticCount G lam q n =
      q ^ (∑ v : V, lam v) *
        ∑ S ∈ G.edgeFinset.powerset,
          (-1 : R) ^ S.card *
            ∏ C : (edgeSubgraph G S).ConnectedComponent,
              QAnalogue.qInt (q ^ subsetWeight lam (componentVertexFinset G S C)) n := by
  rw [qChromaticCount_eq_sum_moebius]
  congr 1
  have hterm : ∀ F : GraphFlat G,
      (IncidenceAlgebra.mu ℤ (GraphFlat.bot G) F : R) *
          (∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
            QAnalogue.qInt (q ^ subsetWeight lam (componentVertexFinset G F.edges C)) n) =
        (-1 : R) ^ F.edges.card *
          ∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
            QAnalogue.qInt (q ^ subsetWeight lam (componentVertexFinset G F.edges C)) n := by
    intro F
    rw [moebius_bot_eq_neg_one_pow_of_isAcyclic hacyc F]
    simp
  simp_rw [hterm]
  exact sum_graphFlat_eq_sum_powerset G hacyc fun S ↦ (-1 : R) ^ S.card *
    ∏ C : (edgeSubgraph G S).ConnectedComponent,
      QAnalogue.qInt (q ^ subsetWeight lam (componentVertexFinset G S C)) n

/-- Subset expansion of $\chi_T^\lambda(q, n)$ for a tree $T$ over any commutative ring $R$. -/
theorem qChromaticCount_eq_sum_subsets_of_isTree {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (lam : V → ℕ)
    {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qChromaticCount T lam q n =
      q ^ (∑ v : V, lam v) *
        ∑ S ∈ T.edgeFinset.powerset,
          (-1 : R) ^ S.card *
            ∏ C : (edgeSubgraph T S).ConnectedComponent,
              QAnalogue.qInt (q ^ subsetWeight lam (componentVertexFinset T S C)) n :=
  qChromaticCount_eq_sum_subsets_of_isAcyclic T hT.isAcyclic lam q n

/-- Subset expansion of $\widetilde{\chi}_G^\lambda(q, x)$ for an acyclic graph $G$. -/
theorem qChromaticPoly_eq_sum_subsets_of_isAcyclic {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hacyc : G.IsAcyclic) (lam : V → ℕ) :
    qChromaticPoly G lam =
      Polynomial.C (ratFuncQ ^ (∑ v : V, lam v)) *
        ∑ S ∈ G.edgeFinset.powerset,
          Polynomial.C ((-1 : RatFunc ℚ) ^ S.card) *
            ∏ C : (edgeSubgraph G S).ConnectedComponent,
              mobiusFactor (subsetWeight lam (componentVertexFinset G S C)) := by
  rw [qChromaticPoly_def]
  congr 1
  have hterm : ∀ F : GraphFlat G,
      Polynomial.C (IncidenceAlgebra.mu ℤ (GraphFlat.bot G) F : RatFunc ℚ) *
          (∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
            mobiusFactor (subsetWeight lam (componentVertexFinset G F.edges C))) =
        Polynomial.C ((-1 : RatFunc ℚ) ^ F.edges.card) *
          ∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
            mobiusFactor (subsetWeight lam (componentVertexFinset G F.edges C)) := by
    intro F
    rw [moebius_bot_eq_neg_one_pow_of_isAcyclic hacyc F]
    simp
  simp_rw [hterm]
  exact sum_graphFlat_eq_sum_powerset G hacyc fun S ↦
    Polynomial.C ((-1 : RatFunc ℚ) ^ S.card) *
      ∏ C : (edgeSubgraph G S).ConnectedComponent,
        mobiusFactor (subsetWeight lam (componentVertexFinset G S C))

/-- Subset expansion of $\widetilde{\chi}_T^\lambda(q, x)$ for a tree $T$ (`thm:mobiusformula`,
tree formula). -/
theorem qChromaticPoly_eq_sum_subsets_of_isTree {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (lam : V → ℕ) :
    qChromaticPoly T lam =
      Polynomial.C (ratFuncQ ^ (∑ v : V, lam v)) *
        ∑ S ∈ T.edgeFinset.powerset,
          Polynomial.C ((-1 : RatFunc ℚ) ^ S.card) *
            ∏ C : (edgeSubgraph T S).ConnectedComponent,
              mobiusFactor (subsetWeight lam (componentVertexFinset T S C)) :=
  qChromaticPoly_eq_sum_subsets_of_isAcyclic T hT.isAcyclic lam

end MobiusInversion

section LinearCoeff

private lemma prod_componentVertexFinset_edgeFinset_of_connected {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) {α : Type*} [CommMonoid α]
    (g : Finset V → α) :
    (∏ C : (edgeSubgraph G G.edgeFinset).ConnectedComponent,
        g (componentVertexFinset G G.edgeFinset C)) = g Finset.univ := by
  obtain ⟨v₀⟩ := hG.nonempty
  let H := edgeSubgraph G G.edgeFinset
  have hH : H.Connected := by simpa [H] using hG
  let C₀ : H.ConnectedComponent := H.connectedComponentMk v₀
  have huniq : ∀ C : H.ConnectedComponent, C = C₀ := by
    intro C
    obtain ⟨v, rfl⟩ := C.exists_rep
    exact SimpleGraph.ConnectedComponent.sound (hH.preconnected v v₀)
  have hcomp : componentVertexFinset G G.edgeFinset C₀ = Finset.univ := by
    ext v
    simp only [mem_componentVertexFinset, Finset.mem_univ, iff_true]
    exact huniq (H.connectedComponentMk v)
  rw [Finset.prod_eq_single C₀]
  · rw [hcomp]
  · intro C _ hne; exact absurd (huniq C) hne
  · intro hmem; exact absurd (Finset.mem_univ C₀) hmem

private lemma prod_coeff_one_eq_zero_of_two_le {ι R : Type*} [CommRing R] (s : Finset ι)
    (f : ι → Polynomial R) (h0 : ∀ i ∈ s, (f i).coeff 0 = 0) (hs : 2 ≤ s.card) :
    (∏ i ∈ s, f i).coeff 1 = 0 := by
  classical
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp hs
  have hb' : b ∈ s.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
  have hsplit : ∏ i ∈ s, f i = f a * f b * ∏ i ∈ (s.erase a).erase b, f i := by
    rw [← Finset.mul_prod_erase s f ha, ← Finset.mul_prod_erase (s.erase a) f hb', mul_assoc]
  have hab0 : (f a * f b).coeff 0 = 0 := by
    rw [Polynomial.mul_coeff_zero, h0 a ha, zero_mul]
  have hanti : Finset.antidiagonal 1 = {(0, 1), (1, 0)} := rfl
  have hab1 : (f a * f b).coeff 1 = 0 := by
    rw [Polynomial.coeff_mul, hanti, Finset.sum_pair (by decide), h0 a ha, h0 b hb,
      zero_mul, mul_zero, add_zero]
  rw [hsplit, Polynomial.coeff_mul, hanti, Finset.sum_pair (by decide), hab0, hab1,
    zero_mul, zero_mul, add_zero]

/-- For any nonempty graph $G$, the constant term of $\widetilde{\chi}_G^\lambda(q, x)$ is $0$.
-/
theorem qChromaticPoly_coeff_zero {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V)
    (lam : V → ℕ) :
    (qChromaticPoly G lam).coeff 0 = 0 := by
  rw [qChromaticPoly_def, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  have hzero : ∀ F : GraphFlat G,
      (Polynomial.C (IncidenceAlgebra.mu ℤ (GraphFlat.bot G) F : RatFunc ℚ) *
          ∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
            mobiusFactor (subsetWeight lam (componentVertexFinset G F.edges C))).coeff 0 = 0 := by
    intro F
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_zero_eq_eval_zero, Polynomial.eval_prod]
    obtain ⟨v₀⟩ := ‹Nonempty V›
    let C₀ := (edgeSubgraph G F.edges).connectedComponentMk v₀
    have hprod0 :
        (∏ C : (edgeSubgraph G F.edges).ConnectedComponent,
            (mobiusFactor (subsetWeight lam (componentVertexFinset G F.edges C))).eval 0) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ C₀)
        (by rw [← Polynomial.coeff_zero_eq_eval_zero, mobiusFactor_coeff_zero])
    rw [hprod0, mul_zero]
  rw [Finset.sum_eq_zero (fun F _ ↦ hzero F), mul_zero]

/-- For any tree $T$ and positive weights $\lambda$, the linear coefficient $[x^1]
\widetilde{\chi}_T^\lambda(q, x)$ depends only on $|V|$ and $\Lambda_V = \sum_{v \in V} \lambda_v$
(`rmk:linear-coeff`). -/
theorem qChromaticPoly_coeff_one_of_isTree {V : Type*} [Fintype V] (T : SimpleGraph V)
    (hT : T.IsTree) {lam : V → ℕ} (hlam : ∀ v : V, 0 < lam v) :
    (qChromaticPoly T lam).coeff 1 =
      (-1 : RatFunc ℚ) ^ (Fintype.card V - 1) * ratFuncQ ^ (∑ v : V, lam v) *
        (-(((∑ v : V, lam v : ℕ) : RatFunc ℚ) * (ratFuncQ - 1)) /
          (1 - ratFuncQ ^ (∑ v : V, lam v))) := by
  classical
  rw [qChromaticPoly_eq_sum_subsets_of_isTree T hT lam, Polynomial.coeff_C_mul,
    Polynomial.finsetSum_coeff]
  have : Nonempty V := hT.nonempty
  have hother : ∀ S ∈ T.edgeFinset.powerset, S ≠ T.edgeFinset →
      (Polynomial.C ((-1 : RatFunc ℚ) ^ S.card) *
          ∏ C : (edgeSubgraph T S).ConnectedComponent,
            mobiusFactor (subsetWeight lam (componentVertexFinset T S C))).coeff 1 = 0 := by
    intro S hS hSne
    rw [Polynomial.coeff_C_mul]
    rw [Finset.mem_powerset] at hS
    have hSlt : S.card < T.edgeFinset.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS, hSne⟩)
    have hedge : (edgeSubgraph T S).edgeSet = (S : Set (Sym2 V)) := by
      ext e
      induction e using Sym2.ind with
      | _ u v =>
        simp only [SimpleGraph.mem_edgeSet, edgeSubgraph_adj, SetLike.mem_coe]
        exact ⟨fun h ↦ h.2, fun h ↦ ⟨SimpleGraph.mem_edgeFinset.mp (hS h), h⟩⟩
    have hacyc : (edgeSubgraph T S).IsAcyclic :=
      hT.isAcyclic.anti (fun u v huv ↦ ((edgeSubgraph_adj T S u v).mp huv).1)
    have heuler := hacyc.ncard_edgeSet_add_card_connectedComponent
    rw [hedge, Set.ncard_coe_finset, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      ← hT.card_edgeFinset] at heuler
    have hcomp : 2 ≤ (Finset.univ : Finset (edgeSubgraph T S).ConnectedComponent).card := by
      rw [Finset.card_univ]; omega
    rw [prod_coeff_one_eq_zero_of_two_le _ _ (fun C _ ↦ mobiusFactor_coeff_zero _) hcomp,
      mul_zero]
  rw [Finset.sum_eq_single T.edgeFinset hother
    (fun h ↦ absurd (Finset.mem_powerset.mpr Finset.Subset.rfl) h)]
  rw [Polynomial.coeff_C_mul,
    prod_componentVertexFinset_edgeFinset_of_connected T hT.connected
      (fun W ↦ mobiusFactor (subsetWeight lam W)),
    subsetWeight_def]
  have hsum_pos : 0 < ∑ v : V, lam v := Finset.sum_pos (fun v _ ↦ hlam v) Finset.univ_nonempty
  have hsum_univ : ∑ v ∈ (Finset.univ : Finset V), lam v = ∑ v : V, lam v := rfl
  rw [hsum_univ, mobiusFactor_coeff_one hsum_pos]
  have hcard : T.edgeFinset.card = Fintype.card V - 1 := by
    have := hT.card_edgeFinset
    omega
  rw [hcard]
  ring

/-- Any two trees on the same number of vertices with the same total positive weight have equal
linear coefficient $[x^1] \widetilde{\chi}_T^\lambda(q, x)$ (`rmk:linear-coeff`). -/
theorem qChromaticPoly_coeff_one_eq_of_isTree {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {T₁ : SimpleGraph V₁} {T₂ : SimpleGraph V₂}
    (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    {lam₁ : V₁ → ℕ} {lam₂ : V₂ → ℕ}
    (hlam₁ : ∀ v : V₁, 0 < lam₁ v) (hlam₂ : ∀ v : V₂, 0 < lam₂ v)
    (hcard : Fintype.card V₁ = Fintype.card V₂)
    (hsum : ∑ v : V₁, lam₁ v = ∑ v : V₂, lam₂ v) :
    (qChromaticPoly T₁ lam₁).coeff 1 = (qChromaticPoly T₂ lam₂).coeff 1 := by
  rw [qChromaticPoly_coeff_one_of_isTree T₁ hT₁ hlam₁,
    qChromaticPoly_coeff_one_of_isTree T₂ hT₂ hlam₂, hcard, hsum]

end LinearCoeff

section LoeblRemark

/-- Loebl's inclusion–exclusion formula holds for 0-indexed colorings
$c : V \to \{0, \dots, n - 1\}$ over any commutative ring $R$ (`rem:loebl`). -/
theorem sum_zeroIndexed_coloring_eq_loebl {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    (∑ c : G.Coloring (Fin n), q ^ (∑ v : V, (c v : ℕ))) =
      ∑ A ∈ G.edgeFinset.powerset,
        (-1 : R) ^ A.card *
          ∏ C : (edgeSubgraph G A).ConnectedComponent,
            QAnalogue.qInt (q ^ (componentVertexFinset G A C).card) n := by
  classical
  let w : (V → Fin n) → R := fun c ↦ q ^ (∑ v : V, (c v : ℕ))
  have h0 : (∑ c : G.Coloring (Fin n), q ^ (∑ v : V, (c v : ℕ))) =
      ∑ c : V → Fin n, (∑ A ∈ (monoEdges G c).powerset, (-1 : R) ^ A.card) * w c := by
    have hbij : (∑ c : G.Coloring (Fin n), w c) =
        ∑ c ∈ Finset.univ.filter (fun c : V → Fin n ↦ monoEdges G c = ∅), w c := by
      refine Finset.sum_bij (fun c _ ↦ (c : V → Fin n)) ?_
        (fun _ _ _ _ h ↦ DFunLike.coe_injective h) ?_ (fun _ _ ↦ rfl)
      · intro c _
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_⟩
        induction x using Sym2.ind with
        | _ u v =>
          obtain ⟨huv, hcu⟩ := mem_monoEdges.mp hx
          exact c.valid huv hcu
      · intro c hc
        rw [Finset.mem_filter] at hc
        refine ⟨SimpleGraph.Coloring.mk c fun {u v} huv hcu ↦ ?_, Finset.mem_univ _, rfl⟩
        have hmem : s(u, v) ∈ monoEdges G c := mem_monoEdges.mpr ⟨huv, hcu⟩
        rw [hc.2] at hmem
        exact Finset.notMem_empty _ hmem
    rw [hbij, Finset.sum_filter]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [sum_powerset_neg_one_pow]
    split_ifs <;> simp
  have h1 : (∑ c : V → Fin n, (∑ A ∈ (monoEdges G c).powerset, (-1 : R) ^ A.card) * w c) =
      ∑ A ∈ G.edgeFinset.powerset, (-1 : R) ^ A.card *
        ∑ c : V → Fin n, if A ⊆ monoEdges G c then w c else 0 := by
    have hsub : ∀ c : V → Fin n,
        (∑ A ∈ (monoEdges G c).powerset, (-1 : R) ^ A.card) * w c =
          ∑ A ∈ G.edgeFinset.powerset,
            if A ⊆ monoEdges G c then (-1 : R) ^ A.card * w c else 0 := by
      intro c
      rw [Finset.sum_mul, ← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun h ↦ ⟨h.trans (fun x hx ↦ SimpleGraph.mem_edgeFinset.mpr
        (monoEdges_subset_edgeSet G c x hx)), h⟩, fun h ↦ h.2⟩
    simp_rw [hsub]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ by split_ifs <;> simp
  rw [h0, h1]
  refine Finset.sum_congr rfl fun A hA ↦ ?_
  rw [Finset.mem_powerset] at hA
  congr 1
  have hinner := sum_const_edgeSubgraph_eq_prod_qInt G A (fun _ ↦ 1) q n
    (fun c ↦ A ⊆ monoEdges G c) fun c ↦
      subset_monoEdges_iff (fun e he ↦ SimpleGraph.mem_edgeFinset.mp (hA he)) c
  simpa [w, subsetWeight_def] using hinner

/-- Shift identity $\chi_G^{\mathbf{1}}(q, n) = q^{|V|} M_q(G, n)$ relating the 1-indexed
counting function to Loebl's 0-indexed coloring sum (`rem:loebl`). -/
theorem qChromaticOneCount_eq_pow_mul_zeroIndexed {V : Type*} [Fintype V] (G : SimpleGraph V)
    {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qChromaticOneCount G q n =
      q ^ Fintype.card V * ∑ c : G.Coloring (Fin n), q ^ (∑ v : V, (c v : ℕ)) := by
  rw [qChromaticOneCount_eq_qChromaticCount, sum_coloring_zeroIndexed_eq_pow_mul]
  simp only [one_mul, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

/-- Loebl's inclusion–exclusion formula for $\chi_G^{\mathbf{1}}(q, n)$ (`rem:loebl`):
multiplying Loebl's 0-indexed sum by $q^{|V|}$ gives $\chi_G^{\mathbf{1}}(q, n)$. -/
theorem qChromaticOneCount_eq_loebl_shifted {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qChromaticOneCount G q n =
      q ^ Fintype.card V *
        ∑ A ∈ G.edgeFinset.powerset,
          (-1 : R) ^ A.card *
            ∏ C : (edgeSubgraph G A).ConnectedComponent,
              QAnalogue.qInt (q ^ (componentVertexFinset G A C).card) n := by
  rw [qChromaticOneCount_eq_pow_mul_zeroIndexed, sum_zeroIndexed_coloring_eq_loebl]

private def insertLastEmb {n m : ℕ} (k : Fin (m + 1)) (g : Fin m ↪ Fin n) :
    Fin (m + 1) ↪ Fin (n + 1) where
  toFun := Fin.insertNth k (Fin.last n) (Fin.castSucc ∘ g)
  inj' a b hab := by
    rcases eq_or_ne a k with ha | ha <;> rcases eq_or_ne b k with hb | hb
    · rw [ha, hb]
    · subst ha
      obtain ⟨jb, rfl⟩ := Fin.exists_succAbove_eq hb
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hab
      exact absurd hab.symm (Fin.castSucc_lt_last (g jb)).ne
    · subst hb
      obtain ⟨ja, rfl⟩ := Fin.exists_succAbove_eq ha
      simp only [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove] at hab
      exact absurd hab (Fin.castSucc_lt_last (g ja)).ne
    · obtain ⟨ja, rfl⟩ := Fin.exists_succAbove_eq ha
      obtain ⟨jb, rfl⟩ := Fin.exists_succAbove_eq hb
      simp only [Fin.insertNth_apply_succAbove, Function.comp_apply] at hab
      rw [g.injective (Fin.castSucc_injective _ hab)]

private lemma insertLastEmb_apply_self {n m : ℕ} (k : Fin (m + 1)) (g : Fin m ↪ Fin n) :
    insertLastEmb k g k = Fin.last n :=
  Fin.insertNth_apply_same (α := fun _ ↦ Fin (n + 1)) k (Fin.last n) (Fin.castSucc ∘ g)

private lemma insertLastEmb_apply_succAbove {n m : ℕ} (k : Fin (m + 1)) (g : Fin m ↪ Fin n)
    (j : Fin m) :
    insertLastEmb k g (k.succAbove j) = (g j).castSucc :=
  Fin.insertNth_apply_succAbove (α := fun _ ↦ Fin (n + 1)) k (Fin.last n) (Fin.castSucc ∘ g) j

private lemma sum_complete_embeddings {R : Type*} [CommRing R] (q : R) (n m : ℕ) :
    (∑ f : Fin m ↪ Fin n, q ^ (∑ i : Fin m, (f i : ℕ))) =
      (m.factorial : R) * QAnalogue.qBinom q n m * q ^ (m * (m - 1) / 2) := by
  classical
  induction n generalizing m with
  | zero =>
    cases m with
    | zero => simp
    | succ m =>
      have : IsEmpty (Fin (m + 1) ↪ Fin 0) := ⟨fun f ↦ Fin.elim0 (f 0)⟩
      simp
  | succ n ih =>
    cases m with
    | zero => simp
    | succ m =>
      rcases lt_or_ge n m with hlt | hle
      · have : IsEmpty (Fin (m + 1) ↪ Fin (n + 1)) :=
          ⟨fun f ↦ absurd (Fintype.card_le_of_injective f f.injective) (by simp; omega)⟩
        rw [QAnalogue.qBinom_eq_zero_of_lt q (by omega)]
        simp
      · let w : (Fin (m + 1) ↪ Fin (n + 1)) → R := fun f ↦ q ^ (∑ i : Fin (m + 1), (f i : ℕ))
        have hsplit : (∑ f : Fin (m + 1) ↪ Fin (n + 1), w f) =
            (∑ f : Fin (m + 1) ↪ Fin (n + 1), if Fin.last n ∉ Set.range f then w f else 0) +
              (∑ f : Fin (m + 1) ↪ Fin (n + 1),
                if Fin.last n ∈ Set.range f then w f else 0) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          by_cases hmem : Fin.last n ∈ Set.range f <;> simp [hmem]
        have hpart1 :
            (∑ f : Fin (m + 1) ↪ Fin (n + 1), if Fin.last n ∉ Set.range f then w f else 0) =
              ((m + 1).factorial : R) * QAnalogue.qBinom q n (m + 1) *
                q ^ ((m + 1) * m / 2) := by
          rw [← Finset.sum_filter]
          have hbij :
              (∑ f ∈ Finset.univ.filter (fun f : Fin (m + 1) ↪ Fin (n + 1) ↦
                  Fin.last n ∉ Set.range f), w f) =
                ∑ g : Fin (m + 1) ↪ Fin n, q ^ (∑ i : Fin (m + 1), (g i : ℕ)) := by
            symm
            refine Finset.sum_bij (fun g _ ↦ g.trans Fin.castSuccEmb) ?_ ?_ ?_ (fun _ _ ↦ rfl)
            · intro g _
              rw [Finset.mem_filter]
              exact ⟨Finset.mem_univ _, fun ⟨i, hi⟩ ↦ (Fin.castSucc_lt_last (g i)).ne hi⟩
            · intro g₁ _ g₂ _ hEq
              ext i
              exact congrArg Fin.val
                (Fin.castSucc_injective _ (congrFun (congrArg DFunLike.coe hEq) i))
            · intro f hf
              rw [Finset.mem_filter] at hf
              refine ⟨⟨fun i ↦ ⟨(f i).val, Fin.val_lt_last fun h ↦ hf.2 ⟨i, h⟩⟩,
                fun a b h ↦ f.injective (Fin.ext (Fin.mk.inj h))⟩, Finset.mem_univ _, ?_⟩
              ext i; rfl
          rw [hbij]
          simpa using ih (m + 1)
        have hpart2_sum :
            (∑ f : Fin (m + 1) ↪ Fin (n + 1), if Fin.last n ∈ Set.range f then w f else 0) =
              ∑ k : Fin (m + 1), ∑ f : Fin (m + 1) ↪ Fin (n + 1),
                if f k = Fin.last n then w f else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun f _ ↦ ?_
          by_cases hmem : Fin.last n ∈ Set.range f
          · obtain ⟨k₀, hk₀⟩ := hmem
            rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨k₀, hk₀⟩ h, Finset.sum_eq_single k₀]
            · simp [hk₀]
            · intro k _ hk
              exact ite_eq_right_iff.mpr fun h ↦ absurd (f.injective (h.trans hk₀.symm)) hk
            · intro h; exact absurd (Finset.mem_univ k₀) h
          · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmem]
            exact (Finset.sum_eq_zero fun k _ ↦
              ite_eq_right_iff.mpr fun h ↦ absurd ⟨k, h⟩ hmem).symm
        have hpart2_k : ∀ k : Fin (m + 1),
            (∑ f : Fin (m + 1) ↪ Fin (n + 1), if f k = Fin.last n then w f else 0) =
              q ^ n * (∑ g : Fin m ↪ Fin n, q ^ (∑ j : Fin m, (g j : ℕ))) := by
          intro k
          rw [← Finset.sum_filter]
          have hbij :
              (∑ f ∈ Finset.univ.filter (fun f : Fin (m + 1) ↪ Fin (n + 1) ↦ f k = Fin.last n),
                  w f) =
                ∑ g : Fin m ↪ Fin n, q ^ (n + ∑ j : Fin m, (g j : ℕ)) := by
            symm
            refine Finset.sum_bij (fun g _ ↦ insertLastEmb k g) ?_ ?_ ?_ ?_
            · intro g _
              exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, insertLastEmb_apply_self k g⟩
            · intro g₁ _ g₂ _ hEq
              ext j
              have h1 := congrArg (fun e : Fin (m + 1) ↪ Fin (n + 1) ↦ e (k.succAbove j)) hEq
              rw [insertLastEmb_apply_succAbove, insertLastEmb_apply_succAbove] at h1
              exact congrArg Fin.val (Fin.castSucc_injective _ h1)
            · intro f hf
              rw [Finset.mem_filter] at hf
              let g : Fin m ↪ Fin n :=
                ⟨fun j ↦ ⟨(f (k.succAbove j)).val,
                    Fin.val_lt_last fun h ↦ (Fin.succAbove_ne k j)
                      (f.injective (h.trans hf.2.symm))⟩,
                  fun a b h ↦ Fin.succAbove_right_injective
                    (f.injective (Fin.ext (Fin.mk.inj h)))⟩
              refine ⟨g, Finset.mem_univ _, ?_⟩
              ext i
              rcases eq_or_ne i k with rfl | hi
              · rw [insertLastEmb_apply_self, hf.2]
              · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hi
                rw [insertLastEmb_apply_succAbove]
                rfl
            · intro g _
              dsimp only [w]
              congr 1
              rw [Fin.sum_univ_succAbove _ k, insertLastEmb_apply_self, Fin.val_last]
              congr 1
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [insertLastEmb_apply_succAbove, Fin.val_castSucc]
          rw [hbij]
          simp_rw [pow_add, ← Finset.mul_sum]
        have hpart2 :
            (∑ f : Fin (m + 1) ↪ Fin (n + 1), if Fin.last n ∈ Set.range f then w f else 0) =
              ((m + 1).factorial : R) * QAnalogue.qBinom q n m * q ^ (n + m * (m - 1) / 2) := by
          rw [hpart2_sum]
          simp_rw [hpart2_k, ih m, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
          rw [Nat.factorial_succ, Nat.cast_mul]
          ring
        have hexp : n + m * (m - 1) / 2 = (m + 1) * m / 2 + (n - m) := by
          have htri : (m + 1) * m / 2 = m * (m - 1) / 2 + m := by
            cases m with
            | zero => simp
            | succ r =>
              have hnum : (r + 2) * (r + 1) = (r + 1) * r + 2 * (r + 1) := by ring
              rw [Nat.succ_sub_one, hnum, Nat.add_mul_div_left _ _ (by omega)]
          omega
        rw [hsplit, hpart1, hpart2, hexp, pow_add]
        have hstep :
            ((m + 1).factorial : R) * QAnalogue.qBinom q n (m + 1) * q ^ ((m + 1) * m / 2) +
              ((m + 1).factorial : R) * QAnalogue.qBinom q n m *
                (q ^ ((m + 1) * m / 2) * q ^ (n - m)) =
              ((m + 1).factorial : R) *
                (QAnalogue.qBinom q n (m + 1) + q ^ (n - m) * QAnalogue.qBinom q n m) *
                q ^ ((m + 1) * m / 2) := by ring
        rw [hstep, ← QAnalogue.qBinom_succ_succ', Nat.add_sub_cancel]

/-- Exact 0-indexed formula for the complete graph $K_m$ over any commutative ring $R$ and all
$m, n \in \mathbb{N}$ (`rem:loebl`). -/
theorem sum_zeroIndexed_complete {R : Type*} [CommRing R] (q : R) (m n : ℕ) :
    (∑ c : (⊤ : SimpleGraph (Fin m)).Coloring (Fin n), q ^ (∑ v : Fin m, (c v : ℕ))) =
      (m.factorial : R) * QAnalogue.qBinom q n m * q ^ (m * (m - 1) / 2) := by
  let e : (⊤ : SimpleGraph (Fin m)).Coloring (Fin n) ≃ (Fin m ↪ Fin n) :=
    { toFun := fun c ↦ ⟨c, fun a b hab ↦
        by_contra fun hne ↦ c.valid (show (⊤ : SimpleGraph _).Adj a b from hne) hab⟩
      invFun := fun f ↦ SimpleGraph.Coloring.mk f fun hne ↦ f.injective.ne hne
      left_inv := fun c ↦ by ext v; rfl
      right_inv := fun f ↦ by ext v; rfl }
  rw [Fintype.sum_equiv e (fun c ↦ q ^ (∑ v : Fin m, (c v : ℕ)))
    (fun f ↦ q ^ (∑ v : Fin m, (f v : ℕ))) fun _ ↦ rfl]
  exact sum_complete_embeddings q n m

/-- Exact 1-indexed formula for $\chi_{K_m}^{\mathbf{1}}(q, n)$ over any commutative ring $R$
and all $m, n \in \mathbb{N}$ (`rem:loebl`). -/
theorem qChromaticOneCount_complete {R : Type*} [CommRing R] (q : R) (m n : ℕ) :
    qChromaticOneCount (⊤ : SimpleGraph (Fin m)) q n =
      (m.factorial : R) * QAnalogue.qBinom q n m * q ^ (m * (m + 1) / 2) := by
  rw [qChromaticOneCount_eq_qChromaticCount, sum_coloring_zeroIndexed_eq_pow_mul]
  simp only [one_mul, Finset.sum_const, Finset.card_fin, smul_eq_mul, mul_one]
  rw [sum_zeroIndexed_complete]
  have hexp : m + m * (m - 1) / 2 = m * (m + 1) / 2 := by
    cases m with
    | zero => simp
    | succ r =>
      have hnum : (r + 1) * (r + 2) = (r + 1) * r + 2 * (r + 1) := by ring
      rw [Nat.succ_sub_one, hnum, Nat.add_mul_div_left _ _ (by omega), add_comm]
  calc
    q ^ m * ((m.factorial : R) * QAnalogue.qBinom q n m * q ^ (m * (m - 1) / 2))
        = (m.factorial : R) * QAnalogue.qBinom q n m * (q ^ m * q ^ (m * (m - 1) / 2)) := by
          ring
    _ = (m.factorial : R) * QAnalogue.qBinom q n m * q ^ (m * (m + 1) / 2) := by
          rw [← pow_add, hexp]

/-- For $m > n$, the complete graph $K_m$ has no proper $n$-colorings and
$\chi_{K_m}^{\mathbf{1}}(q, n) = 0$ (`rem:loebl`). -/
theorem qChromaticOneCount_complete_eq_zero_of_lt {R : Type*} [CommRing R] (q : R) {m n : ℕ}
    (hmn : n < m) :
    qChromaticOneCount (⊤ : SimpleGraph (Fin m)) q n = 0 := by
  rw [qChromaticOneCount_complete, QAnalogue.qBinom_eq_zero_of_lt q hmn]
  simp

end LoeblRemark

section PathTwoExample

private lemma pathGraph_two_edgeFinset :
    (SimpleGraph.pathGraph 2).edgeFinset = {s((0 : Fin 2), 1)} := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [SimpleGraph.mem_edgeFinset, SimpleGraph.mem_edgeSet, Finset.mem_singleton,
      SimpleGraph.pathGraph_two_eq_top, SimpleGraph.top_adj]
    fin_cases u <;> fin_cases v
    · simp
    · simp
    · simp [Sym2.eq_swap]
    · simp

private lemma prod_componentVertexFinset_empty {V : Type*} [Fintype V] (G : SimpleGraph V)
    {α : Type*} [CommMonoid α] (g : Finset V → α) :
    (∏ C : (edgeSubgraph G ∅).ConnectedComponent, g (componentVertexFinset G ∅ C)) =
      ∏ v : V, g {v} := by
  classical
  let H := edgeSubgraph G ∅
  have hH : H = ⊥ := edgeSubgraph_empty G
  have hreach : ∀ u v : V, H.Reachable u v ↔ u = v := by
    intro u v; rw [hH, SimpleGraph.reachable_bot]
  let e : V ≃ H.ConnectedComponent :=
    { toFun := fun v ↦ H.connectedComponentMk v
      invFun := fun C ↦ Quot.lift id (fun u v h ↦ (hreach u v).mp h) C
      left_inv := fun _ ↦ rfl
      right_inv := fun C ↦ by obtain ⟨v, rfl⟩ := C.exists_rep; rfl }
  symm
  refine Fintype.prod_equiv e _ _ fun v ↦ ?_
  congr 1
  ext w
  rw [Finset.mem_singleton, mem_componentVertexFinset,
    show e v = H.connectedComponentMk v from rfl, SimpleGraph.ConnectedComponent.eq, hreach]

private lemma qChromaticCount_path_two (lam : Fin 2 → ℕ) {R : Type*} [CommRing R] (q : R)
    (n : ℕ) :
    qChromaticCount (SimpleGraph.pathGraph 2) lam q n =
      q ^ (lam 0 + lam 1) *
        (QAnalogue.qInt (q ^ lam 0) n * QAnalogue.qInt (q ^ lam 1) n -
          QAnalogue.qInt (q ^ (lam 0 + lam 1)) n) := by
  rw [qChromaticCount_eq_sum_subsets_of_isTree _ (SimpleGraph.isTree_pathGraph_add_one 1) lam q n]
  have hsum_lam : ∑ v : Fin 2, lam v = lam 0 + lam 1 := Fin.sum_univ_two lam
  have hpow : (SimpleGraph.pathGraph 2).edgeFinset.powerset = {∅, {s((0 : Fin 2), 1)}} := by
    rw [pathGraph_two_edgeFinset]
    ext S
    simp only [Finset.mem_powerset, Finset.subset_singleton_iff, Finset.mem_insert,
      Finset.mem_singleton]
  have hne : (∅ : Finset (Sym2 (Fin 2))) ≠ {s(0, 1)} := (Finset.singleton_ne_empty _).symm
  rw [hsum_lam, hpow, Finset.sum_pair hne]
  have h0 :
      (∏ C : (edgeSubgraph (SimpleGraph.pathGraph 2) ∅).ConnectedComponent,
          QAnalogue.qInt (q ^ subsetWeight lam
            (componentVertexFinset (SimpleGraph.pathGraph 2) ∅ C)) n) =
        QAnalogue.qInt (q ^ lam 0) n * QAnalogue.qInt (q ^ lam 1) n := by
    rw [prod_componentVertexFinset_empty _ (fun W ↦ QAnalogue.qInt (q ^ subsetWeight lam W) n)]
    simp [Fin.prod_univ_two, subsetWeight_def]
  have h1 :
      (∏ C : (edgeSubgraph (SimpleGraph.pathGraph 2) {s(0, 1)}).ConnectedComponent,
          QAnalogue.qInt (q ^ subsetWeight lam
            (componentVertexFinset (SimpleGraph.pathGraph 2) {s(0, 1)} C)) n) =
        QAnalogue.qInt (q ^ (lam 0 + lam 1)) n := by
    rw [← pathGraph_two_edgeFinset,
      prod_componentVertexFinset_edgeFinset_of_connected (SimpleGraph.pathGraph 2)
        (SimpleGraph.connected_pathGraph_add_one 1)
        (fun W ↦ QAnalogue.qInt (q ^ subsetWeight lam W) n)]
    simp [subsetWeight_def, Fin.sum_univ_two]
  rw [h0, h1]
  simp only [Finset.card_empty, pow_zero, one_mul, Finset.card_singleton, pow_one]
  ring

private lemma ratFuncQ_poly_ne_zero (p : ℚ[X]) (hp : p.eval 1 ≠ 0) :
    algebraMap ℚ[X] (RatFunc ℚ) p ≠ 0 :=
  RatFunc.algebraMap_ne_zero fun h ↦ hp (by simp [h])

/-- Exact formula for $\chi_{P_2}^{\mathbf{1}}(q, n)$ over any commutative ring $R$
(`Example ex:path`). -/
theorem qChromaticOneCount_path_two {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qChromaticOneCount (SimpleGraph.pathGraph 2) q n =
      q ^ 2 * (QAnalogue.qInt q n ^ 2 - QAnalogue.qInt (q ^ 2) n) := by
  rw [qChromaticOneCount_eq_qChromaticCount, qChromaticCount_path_two]
  simp [sq]

/-- Exact formula for $\widetilde{\chi}_{P_2}^{\mathbf{1}}(q, x)$ (`Example ex:path`). -/
theorem qChromaticPoly_path_two_one :
    qChromaticPoly (SimpleGraph.pathGraph 2) (fun _ ↦ 1) =
      Polynomial.C (2 * ratFuncQ ^ 2 / (ratFuncQ + 1)) * Polynomial.X ^ 2 +
        Polynomial.C (-2 * ratFuncQ ^ 2 / (ratFuncQ + 1)) * Polynomial.X := by
  refine eq_of_eval_ratFuncQInt_eq_nat fun n ↦ ?_
  rw [qChromaticPoly_eval_ratFuncQInt _ (fun _ ↦ by decide) n,
    ← qChromaticOneCount_eq_qChromaticCount, qChromaticOneCount_path_two]
  have h1 : (1 - ratFuncQ) * ratFuncQInt n = 1 - ratFuncQ ^ n := by
    rw [ratFuncQInt_def, QAnalogue.one_sub_mul_qInt]
  have h2 : (1 - ratFuncQ ^ 2) * QAnalogue.qInt (ratFuncQ ^ 2) n = 1 - (ratFuncQ ^ 2) ^ n :=
    QAnalogue.one_sub_mul_qInt (ratFuncQ ^ 2) n
  have hd1 : (1 : RatFunc ℚ) - ratFuncQ ≠ 0 := by
    simpa using one_sub_ratFuncQ_pow_ne_zero (k := 1) Nat.one_pos
  have hqp1 : ratFuncQ + 1 ≠ 0 := by
    have h := ratFuncQ_poly_ne_zero (Polynomial.X + 1) (by norm_num)
    simpa only [map_add, map_one, ratFuncQ_def] using h
  have hpow2 : (ratFuncQ ^ 2) ^ n = (ratFuncQ ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
  have hqn : ratFuncQ ^ n = 1 - (1 - ratFuncQ) * ratFuncQInt n := by linear_combination h1
  have hq2_id : (ratFuncQ + 1) * QAnalogue.qInt (ratFuncQ ^ 2) n =
      ratFuncQInt n * (2 - (1 - ratFuncQ) * ratFuncQInt n) := by
    apply mul_left_cancel₀ hd1
    calc
      (1 - ratFuncQ) * ((ratFuncQ + 1) * QAnalogue.qInt (ratFuncQ ^ 2) n)
          = (1 - ratFuncQ ^ 2) * QAnalogue.qInt (ratFuncQ ^ 2) n := by ring
      _ = 1 - (ratFuncQ ^ n) ^ 2 := by rw [h2, hpow2]
      _ = 1 - (1 - (1 - ratFuncQ) * ratFuncQInt n) ^ 2 := by rw [hqn]
      _ = (1 - ratFuncQ) * (ratFuncQInt n * (2 - (1 - ratFuncQ) * ratFuncQInt n)) := by ring
  apply mul_left_cancel₀ hqp1
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, ← ratFuncQInt_def]
  have hL : (ratFuncQ + 1) *
      (ratFuncQ ^ 2 * (ratFuncQInt n ^ 2 - QAnalogue.qInt (ratFuncQ ^ 2) n)) =
      ratFuncQ ^ 2 * ((ratFuncQ + 1) * ratFuncQInt n ^ 2 -
        (ratFuncQ + 1) * QAnalogue.qInt (ratFuncQ ^ 2) n) := by ring
  have hR : (ratFuncQ + 1) *
      ((2 * ratFuncQ ^ 2 / (ratFuncQ + 1)) * ratFuncQInt n ^ 2 +
        (-2 * ratFuncQ ^ 2 / (ratFuncQ + 1)) * ratFuncQInt n) =
      2 * ratFuncQ ^ 2 * ratFuncQInt n ^ 2 - 2 * ratFuncQ ^ 2 * ratFuncQInt n := by
    calc
      _ = ((ratFuncQ + 1) * (2 * ratFuncQ ^ 2 / (ratFuncQ + 1))) * ratFuncQInt n ^ 2 +
            ((ratFuncQ + 1) * (-2 * ratFuncQ ^ 2 / (ratFuncQ + 1))) * ratFuncQInt n := by ring
      _ = 2 * ratFuncQ ^ 2 * ratFuncQInt n ^ 2 - 2 * ratFuncQ ^ 2 * ratFuncQInt n := by
            rw [mul_div_cancel₀ _ hqp1, mul_div_cancel₀ _ hqp1]; ring
  rw [hL, hq2_id, hR]
  ring

/-- Exact formula for $\chi_{P_2}^{(1, 2)}(q, n)$ over any commutative ring $R$
(`Example ex:path`). -/
theorem qChromaticCount_path_two_one_two {R : Type*} [CommRing R] (q : R) (n : ℕ) :
    qChromaticCount (SimpleGraph.pathGraph 2) ![1, 2] q n =
      q ^ 3 * (QAnalogue.qInt q n * QAnalogue.qInt (q ^ 2) n - QAnalogue.qInt (q ^ 3) n) := by
  rw [qChromaticCount_path_two]
  simp

/-- Exact formula for $\widetilde{\chi}_{P_2}^{(1, 2)}(q, x)$ with denominator
$q^3 + 2 q^2 + 2 q + 1 = (q + 1)(q^2 + q + 1)$ (`Example ex:path`). -/
theorem qChromaticPoly_path_two_one_two :
    qChromaticPoly (SimpleGraph.pathGraph 2) ![1, 2] =
      Polynomial.C ((ratFuncQ ^ 5 + ratFuncQ ^ 4 - 2 * ratFuncQ ^ 3) /
          (ratFuncQ ^ 3 + 2 * ratFuncQ ^ 2 + 2 * ratFuncQ + 1)) * Polynomial.X ^ 3 +
        Polynomial.C ((-ratFuncQ ^ 5 + 2 * ratFuncQ ^ 4 + 5 * ratFuncQ ^ 3) /
          (ratFuncQ ^ 3 + 2 * ratFuncQ ^ 2 + 2 * ratFuncQ + 1)) * Polynomial.X ^ 2 +
        Polynomial.C ((-3 * ratFuncQ ^ 3) / (ratFuncQ ^ 2 + ratFuncQ + 1)) * Polynomial.X := by
  refine eq_of_eval_ratFuncQInt_eq_nat fun n ↦ ?_
  rw [qChromaticPoly_eval_ratFuncQInt _ (fun i ↦ by fin_cases i <;> decide) n,
    qChromaticCount_path_two_one_two]
  have h1 : (1 - ratFuncQ) * ratFuncQInt n = 1 - ratFuncQ ^ n := by
    rw [ratFuncQInt_def, QAnalogue.one_sub_mul_qInt]
  have h2 : (1 - ratFuncQ ^ 2) * QAnalogue.qInt (ratFuncQ ^ 2) n = 1 - (ratFuncQ ^ 2) ^ n :=
    QAnalogue.one_sub_mul_qInt (ratFuncQ ^ 2) n
  have h3 : (1 - ratFuncQ ^ 3) * QAnalogue.qInt (ratFuncQ ^ 3) n = 1 - (ratFuncQ ^ 3) ^ n :=
    QAnalogue.one_sub_mul_qInt (ratFuncQ ^ 3) n
  have hd1 : (1 : RatFunc ℚ) - ratFuncQ ≠ 0 := by
    simpa using one_sub_ratFuncQ_pow_ne_zero (k := 1) Nat.one_pos
  have hqp1 : ratFuncQ + 1 ≠ 0 := by
    have h := ratFuncQ_poly_ne_zero (Polynomial.X + 1) (by norm_num)
    simpa only [map_add, map_one, ratFuncQ_def] using h
  have hden1 : ratFuncQ ^ 3 + 2 * ratFuncQ ^ 2 + 2 * ratFuncQ + 1 ≠ 0 := by
    have h := ratFuncQ_poly_ne_zero
      (Polynomial.X ^ 3 + 2 * Polynomial.X ^ 2 + 2 * Polynomial.X + 1) (by norm_num)
    simpa only [map_add, map_mul, map_pow, map_one, map_ofNat, ratFuncQ_def] using h
  have hden2 : ratFuncQ ^ 2 + ratFuncQ + 1 ≠ 0 := by
    have h := ratFuncQ_poly_ne_zero (Polynomial.X ^ 2 + Polynomial.X + 1) (by norm_num)
    simpa only [map_add, map_pow, map_one, ratFuncQ_def] using h
  have hpow2 : (ratFuncQ ^ 2) ^ n = (ratFuncQ ^ n) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
  have hpow3 : (ratFuncQ ^ 3) ^ n = (ratFuncQ ^ n) ^ 3 := by rw [← pow_mul, mul_comm, pow_mul]
  have hqn : ratFuncQ ^ n = 1 - (1 - ratFuncQ) * ratFuncQInt n := by linear_combination h1
  have hq2_id : (ratFuncQ + 1) * QAnalogue.qInt (ratFuncQ ^ 2) n =
      ratFuncQInt n * (2 - (1 - ratFuncQ) * ratFuncQInt n) := by
    apply mul_left_cancel₀ hd1
    calc
      (1 - ratFuncQ) * ((ratFuncQ + 1) * QAnalogue.qInt (ratFuncQ ^ 2) n)
          = (1 - ratFuncQ ^ 2) * QAnalogue.qInt (ratFuncQ ^ 2) n := by ring
      _ = 1 - (ratFuncQ ^ n) ^ 2 := by rw [h2, hpow2]
      _ = 1 - (1 - (1 - ratFuncQ) * ratFuncQInt n) ^ 2 := by rw [hqn]
      _ = (1 - ratFuncQ) * (ratFuncQInt n * (2 - (1 - ratFuncQ) * ratFuncQInt n)) := by ring
  have hq3_id : (ratFuncQ ^ 2 + ratFuncQ + 1) * QAnalogue.qInt (ratFuncQ ^ 3) n =
      ratFuncQInt n * (3 - 3 * (1 - ratFuncQ) * ratFuncQInt n +
        (1 - ratFuncQ) ^ 2 * ratFuncQInt n ^ 2) := by
    apply mul_left_cancel₀ hd1
    calc
      (1 - ratFuncQ) * ((ratFuncQ ^ 2 + ratFuncQ + 1) * QAnalogue.qInt (ratFuncQ ^ 3) n)
          = (1 - ratFuncQ ^ 3) * QAnalogue.qInt (ratFuncQ ^ 3) n := by ring
      _ = 1 - (ratFuncQ ^ n) ^ 3 := by rw [h3, hpow3]
      _ = 1 - (1 - (1 - ratFuncQ) * ratFuncQInt n) ^ 3 := by rw [hqn]
      _ = (1 - ratFuncQ) * (ratFuncQInt n * (3 - 3 * (1 - ratFuncQ) * ratFuncQInt n +
            (1 - ratFuncQ) ^ 2 * ratFuncQInt n ^ 2)) := by ring
  apply mul_left_cancel₀ (mul_ne_zero hqp1 hden2)
  simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, ← ratFuncQInt_def]
  have hL : (ratFuncQ + 1) * (ratFuncQ ^ 2 + ratFuncQ + 1) *
      (ratFuncQ ^ 3 * (ratFuncQInt n * QAnalogue.qInt (ratFuncQ ^ 2) n -
        QAnalogue.qInt (ratFuncQ ^ 3) n)) =
      ratFuncQ ^ 3 * ((ratFuncQ ^ 2 + ratFuncQ + 1) * ratFuncQInt n *
          ((ratFuncQ + 1) * QAnalogue.qInt (ratFuncQ ^ 2) n) -
        (ratFuncQ + 1) * ((ratFuncQ ^ 2 + ratFuncQ + 1) *
          QAnalogue.qInt (ratFuncQ ^ 3) n)) := by ring
  have hfac : (ratFuncQ + 1) * (ratFuncQ ^ 2 + ratFuncQ + 1) =
      ratFuncQ ^ 3 + 2 * ratFuncQ ^ 2 + 2 * ratFuncQ + 1 := by ring
  have hR : (ratFuncQ + 1) * (ratFuncQ ^ 2 + ratFuncQ + 1) *
      ((ratFuncQ ^ 5 + ratFuncQ ^ 4 - 2 * ratFuncQ ^ 3) /
          (ratFuncQ ^ 3 + 2 * ratFuncQ ^ 2 + 2 * ratFuncQ + 1) * ratFuncQInt n ^ 3 +
        (-ratFuncQ ^ 5 + 2 * ratFuncQ ^ 4 + 5 * ratFuncQ ^ 3) /
          (ratFuncQ ^ 3 + 2 * ratFuncQ ^ 2 + 2 * ratFuncQ + 1) * ratFuncQInt n ^ 2 +
        -3 * ratFuncQ ^ 3 / (ratFuncQ ^ 2 + ratFuncQ + 1) * ratFuncQInt n) =
      (ratFuncQ ^ 5 + ratFuncQ ^ 4 - 2 * ratFuncQ ^ 3) * ratFuncQInt n ^ 3 +
        (-ratFuncQ ^ 5 + 2 * ratFuncQ ^ 4 + 5 * ratFuncQ ^ 3) * ratFuncQInt n ^ 2 +
        (ratFuncQ + 1) * (-3 * ratFuncQ ^ 3) * ratFuncQInt n := by
    calc
      _ = ((ratFuncQ ^ 3 + 2 * ratFuncQ ^ 2 + 2 * ratFuncQ + 1) *
            ((ratFuncQ ^ 5 + ratFuncQ ^ 4 - 2 * ratFuncQ ^ 3) /
              (ratFuncQ ^ 3 + 2 * ratFuncQ ^ 2 + 2 * ratFuncQ + 1))) * ratFuncQInt n ^ 3 +
          ((ratFuncQ ^ 3 + 2 * ratFuncQ ^ 2 + 2 * ratFuncQ + 1) *
            ((-ratFuncQ ^ 5 + 2 * ratFuncQ ^ 4 + 5 * ratFuncQ ^ 3) /
              (ratFuncQ ^ 3 + 2 * ratFuncQ ^ 2 + 2 * ratFuncQ + 1))) * ratFuncQInt n ^ 2 +
          (ratFuncQ + 1) * ((ratFuncQ ^ 2 + ratFuncQ + 1) *
            (-3 * ratFuncQ ^ 3 / (ratFuncQ ^ 2 + ratFuncQ + 1))) * ratFuncQInt n := by
        rw [← hfac]; ring
      _ = _ := by rw [mul_div_cancel₀ _ hden1, mul_div_cancel₀ _ hden1, mul_div_cancel₀ _ hden2]
  rw [hL, hq2_id, hq3_id, hR]
  ring

/-- Evaluating $\chi_{P_2}^{\mathbf{1}}(1, n)$ yields $n^2 - n$ (`Example ex:path`). -/
theorem qChromaticOneCount_path_two_eval_one {R : Type*} [CommRing R] (n : ℕ) :
    qChromaticOneCount (SimpleGraph.pathGraph 2) (1 : R) n = (n : R) ^ 2 - (n : R) := by
  rw [qChromaticOneCount_path_two]
  simp [sq]

/-- Evaluating $\chi_{P_2}^{(1, 2)}(1, n)$ yields $n^2 - n$ (`Example ex:path`). -/
theorem qChromaticCount_path_two_one_two_eval_one {R : Type*} [CommRing R] (n : ℕ) :
    qChromaticCount (SimpleGraph.pathGraph 2) ![1, 2] (1 : R) n = (n : R) ^ 2 - (n : R) := by
  rw [qChromaticCount_path_two_one_two]
  simp [sq]

end PathTwoExample

end Papers.arxiv_2403_19573
