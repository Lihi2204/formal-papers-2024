module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pierrette Cassou-Noguès, Daniel Daigle,
   "Decorated trees", arXiv:2409.11559v3, https://arxiv.org/abs/2409.11559. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
public import Papers.arxiv_2409_11559.CyclotomicSubgroup
public import Papers.arxiv_2409_11559.Defs
public import Papers.arxiv_2409_11559.ENSplitting
public import Papers.arxiv_2409_11559.PositiveTrees

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Papers.arxiv_2409_11559.Basic
import Papers.arxiv_2409_11559.Simplifications

/-!
# Positive Decorated Trees Under Eisenbud–Neumann Splitting

This module formalizes Proposition 5.11 (`p(T) ∈ Mpol`), Definition 5.14 (`W(T, e)`), a
refutation of the unconditioned positivity-preservation claim in Lemma 5.15 together with its
sharp repair and unconditional weak-positivity preservation, and Lemma 5.15(a, b) under
standard Lean axioms, following Cassou-Noguès and Daigle (`arXiv:2409.11559v3`).

## Main declarations

* `IsWeaklyPositive` API (`nonempty_vert`, `mult_inl_pos`, `mult_inr_ne_zero`,
  `posMultVerts_eq_univ`, `posMultEdges_eq_vertEdges`, `nonZeroArrows_nonempty`,
  `omega_eq_gcd_vertRho`, `one_le_omega`, `hasPosRho`), `pRat_eq_cyclotomicTreeQuotient`,
  `HasPosRho.pRat_mem_MPolRatFunc_of_posMultVerts`, `IsWeaklyPositive.pRat_mem_MPolRatFunc`,
  `IsPositive.pRat_mem_MPolRatFunc`, `pRat_mem_MPolRatFunc` (Prop 5.11).
* `enSplitWSet`, `enSplitW`, `enSplitWRat`: cyclotomic splitting factor $W(\mathcal{T}, e)$.
* `counterexample515`, `lemma_5_15_pos_false`: refutation of unconditioned positivity
  preservation under edge EN-splitting.
* `IsWeaklyPositive.enSplitLeft`, `IsWeaklyPositive.enSplitRight`,
  `isPositive_enSplitLeft_iff`, `enSplitLeft_isPositive`, `isPositive_enSplitRight_iff`,
  `enSplitRight_isPositive`: unconditional weak-positivity and sharp positivity preservation.
* `omega_enSplitLeft`, `omega_enSplitRight`, `gcd_omega_enSplit`,
  `enSplitW_mul_omega_quotient`, `pRat_enSplitEdge`: Lemma 5.15(a, b) (and `IsPositive.*`).

## Source correspondence (`arXiv:2409.11559v3`)

* Prop. 5.11 — `pRat_mem_MPolRatFunc`
* Def. 5.14 — `enSplitWSet`, `enSplitW`, `enSplitWRat`
* Lem. 5.15 (formalization note & sharp repair) — `counterexample515`, `lemma_5_15_pos_false`,
  `IsWeaklyPositive.enSplit{Left,Right}`, `isPositive_enSplit{Left,Right}_iff`
* Lem. 5.15(a, b) — `omega_enSplit{Left,Right}`, `gcd_omega_enSplit`,
  `enSplitW_mul_omega_quotient`, `pRat_enSplitEdge`

## Formalization notes

* Lemma 5.15 (`articleChap1_v3.tex:4064-4141`, `arXiv:2409.11559v3`): claims unconditionally
  that if $\mathcal{T}$ is positive and $e = \{v_1, v_2\} \in E(\mathcal{T})$, then both
  branches $\mathcal{T}_1, \mathcal{T}_2$ of $\mathrm{ENSpl}(\mathcal{T}, e)$ are positive.
  When $p(v_1, e) = 0$ and $p(v_2, e) < 0$, the new arrow $\alpha_1$ in $\mathcal{T}_1$ lies in
  $\mathcal{A}_0(\mathcal{T}_1)$ with $N^{(1)}_{\alpha_1} = p(v_2, e) < 0$, contradicting
  positivity (`lemma_5_15_pos_false` via `counterexample515`). Adding the sharp condition
  $p(v_i, e) = 0 \implies p(v_{3-i}, e) > 0$ repairs positivity (`isPositive_enSplitLeft_iff`,
  `isPositive_enSplitRight_iff`), while `IsWeaklyPositive` and Lemma 5.15(a, b) hold
  unconditionally.
-/

public section

namespace Papers.arxiv_2409_11559

universe u

namespace DecoratedTree

open Polynomial

/-! ### `IsWeaklyPositive` API and Proposition 5.11 -/

section WeakPositivityAndPRat

variable {V A : Type u} [Fintype V] [Fintype A]

theorem IsWeaklyPositive.nonempty_vert {T : DecoratedTree V A} (h : T.IsWeaklyPositive) :
    Nonempty V := (T.isWeaklyPositive_iff.mp h).1

theorem IsWeaklyPositive.mult_inl_pos {T : DecoratedTree V A} (h : T.IsWeaklyPositive) (v : V) :
    0 < T.mult (.inl v) := (T.isWeaklyPositive_iff.mp h).2.1 v

theorem IsWeaklyPositive.mult_inr_ne_zero {T : DecoratedTree V A} (h : T.IsWeaklyPositive)
    {α : A} (hα : α ∈ T.zeroArrows) : T.mult (.inr α) ≠ 0 :=
  (T.isWeaklyPositive_iff.mp h).2.2 α hα

/-- In a weakly positive tree, $\mathcal{N}(\mathcal{T}) = \mathcal{V}$. -/
theorem IsWeaklyPositive.posMultVerts_eq_univ {T : DecoratedTree V A}
    (h : T.IsWeaklyPositive) : T.posMultVerts = Finset.univ := by
  ext v; rw [T.mem_posMultVerts]; exact iff_of_true (h.mult_inl_pos v) (Finset.mem_univ v)

/-- In a weakly positive tree, $E(\mathcal{T})$ consists of all edges between vertices. -/
theorem IsWeaklyPositive.posMultEdges_eq_vertEdges {T : DecoratedTree V A}
    (h : T.IsWeaklyPositive) : T.posMultEdges = T.vertEdges := by
  ext e; rw [T.mem_posMultEdges, T.mem_vertEdges, h.posMultVerts_eq_univ]
  simp only [Finset.mem_univ, true_and]

/-- In a weakly positive tree, $\mathcal{A} \setminus \mathcal{A}_0 \neq \varnothing$. -/
theorem IsWeaklyPositive.nonZeroArrows_nonempty {T : DecoratedTree V A}
    (h : T.IsWeaklyPositive) : T.nonZeroArrows.Nonempty := by
  classical
  obtain ⟨v₀⟩ := h.nonempty_vert; by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty] at hemp; apply (h.mult_inl_pos v₀).ne'
  rw [T.mult_def]; apply Finset.sum_eq_zero; intro α hα
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hemp] at hα
  exact (Finset.notMem_empty α.1 hα).elim

/-- In a weakly positive tree, $\omega(\mathcal{T}) = \gcd_{v \in \mathcal{V}} \rho_v$. -/
theorem IsWeaklyPositive.omega_eq_gcd_vertRho {T : DecoratedTree V A}
    (h : T.IsWeaklyPositive) :
    T.omega = by classical exact Finset.univ.gcd T.vertRho :=
  let _ : Nonempty V := h.nonempty_vert; T.omega_eq_gcd_vertRho_of_nonempty

/-- In a weakly positive tree, $\omega(\mathcal{T}) \ge 1$. -/
theorem IsWeaklyPositive.one_le_omega {T : DecoratedTree V A} (h : T.IsWeaklyPositive) :
    1 ≤ T.omega := T.one_le_omega_of_nonZeroArrows_nonempty h.nonZeroArrows_nonempty

/-- Every weakly positive tree satisfies `HasPosRho`. -/
theorem IsWeaklyPositive.hasPosRho {T : DecoratedTree V A} (h : T.IsWeaklyPositive) :
    T.HasPosRho := by
  rw [T.hasPosRho_iff]
  refine ⟨h.nonempty_vert, h.nonZeroArrows_nonempty, fun v ↦ ?_, fun e he ↦ ?_,
    h.omega_eq_gcd_vertRho⟩
  · exact T.vertRho_pos_of_mem_posMultVerts (h.posMultVerts_eq_univ ▸ Finset.mem_univ v)
  · rw [T.mem_vertEdges] at he
    obtain ⟨v, hv⟩ := he.2 e.out.1 (Sym2.out_fst_mem e)
    exact T.edgeRho_pos_of_mem_posMultVerts (h.posMultVerts_eq_univ ▸ Finset.mem_univ v)
      he.1 (hv ▸ Sym2.out_fst_mem e)

private theorem cyclotomicBaseRat_eq (n : ℕ) :
    cyclotomicBaseRat n = (RatFunc.X : RatFunc ℚ) ^ n - 1 := by
  rw [cyclotomicBaseRat_def, cyclotomicBase_def, map_sub, map_pow, map_one, RatFunc.algebraMap_X]

omit [Fintype V] [Fintype A] in
private theorem sym2_map_inl_injective : Function.Injective (Sym2.map (@Sum.inl V A)) := by
  intro a b h
  induction a with | h a₁ a₂ => induction b with | h b₁ b₂ =>
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [Sum.inl.inj h1, Sum.inl.inj h2]
  · rw [Sum.inl.inj h1, Sum.inl.inj h2, Sym2.eq_swap]

/-- Identification of `T.pRat` with `cyclotomicTreeQuotient` on the vertex tree `T.vertGraph`
when `V` is nonempty and all vertices have positive multiplicity. -/
theorem pRat_eq_cyclotomicTreeQuotient (T : DecoratedTree V A) [Nonempty V]
    (hverts : T.posMultVerts = Finset.univ) :
    T.pRat = cyclotomicTreeQuotient T.vertGraph T.vertRho
      (fun e ↦ T.edgeRho (e.map Sum.inl)) := by
  have hposEdges : T.posMultEdges = T.vertEdges := by
    ext e; rw [T.mem_posMultEdges, T.mem_vertEdges, hverts]; simp only [Finset.mem_univ, true_and]
  rw [T.pRat_def, cyclotomicTreeQuotient_def, hposEdges, T.omega_eq_gcd_vertRho_of_nonempty,
    cyclotomicBaseRat_eq]
  congr 1
  · congr 1; symm
    refine Finset.prod_bij (fun e _ ↦ e.map Sum.inl)
      (fun e he ↦ by
        rw [Set.Finite.mem_toFinset] at he; induction e using Sym2.ind with | _ v w =>
        rw [Sym2.map_mk, T.mem_vertEdges_inl]; exact he)
      (fun _ _ _ _ h ↦ sym2_map_inl_injective h)
      (fun e he ↦ by
        rw [T.mem_vertEdges] at he; induction e using Sym2.ind with | _ x y =>
        obtain ⟨v, rfl⟩ := he.2 x (Sym2.mem_mk_left x y)
        obtain ⟨w, rfl⟩ := he.2 y (Sym2.mem_mk_right _ y)
        exact ⟨s(v, w), (Set.Finite.mem_toFinset _).mpr he.1, rfl⟩)
      (fun e _ ↦ cyclotomicBaseRat_eq _)
  · exact Finset.prod_congr rfl fun v _ ↦ (cyclotomicBaseRat_eq (T.vertRho v)).symm

/-- When `T` satisfies `HasPosRho` and `T.posMultVerts = Finset.univ`, `T.pRat ∈ MPolRatFunc`. -/
theorem HasPosRho.pRat_mem_MPolRatFunc_of_posMultVerts {T : DecoratedTree V A}
    (h : T.HasPosRho) (hverts : T.posMultVerts = Finset.univ) : T.pRat ∈ MPolRatFunc := by
  rw [T.hasPosRho_iff] at h; let _ : Nonempty V := h.1
  rw [T.pRat_eq_cyclotomicTreeQuotient hverts]
  refine cyclotomicTreeQuotient_mem_MPolRatFunc T.vertGraph T.vertGraph_isTree
    T.vertRho (fun e ↦ T.edgeRho (e.map Sum.inl)) h.2.2.1 ?_ ?_
  · intro e he; induction e using Sym2.ind with | _ v w =>
    exact h.2.2.2.1 _ (T.mem_vertEdges_inl.mpr he)
  · intro v e he hv
    exact T.vertRho_dvd_edgeRho (by induction e using Sym2.ind with | _ a b => exact he)
      (Sym2.mem_map.mpr ⟨v, hv, rfl⟩)

/-- For any weakly positive decorated tree `T`, `T.pRat ∈ MPolRatFunc`. -/
theorem IsWeaklyPositive.pRat_mem_MPolRatFunc {T : DecoratedTree V A}
    (h : T.IsWeaklyPositive) : T.pRat ∈ MPolRatFunc :=
  h.hasPosRho.pRat_mem_MPolRatFunc_of_posMultVerts h.posMultVerts_eq_univ

/-- For any positive decorated tree `T`, `T.pRat ∈ MPolRatFunc`. -/
theorem IsPositive.pRat_mem_MPolRatFunc {T : DecoratedTree V A}
    (h : T.IsPositive) : T.pRat ∈ MPolRatFunc := h.isWeaklyPositive.pRat_mem_MPolRatFunc

/-- Proposition 5.11: for any positive decorated tree `T`, `T.pRat ∈ MPolRatFunc`. -/
theorem pRat_mem_MPolRatFunc (T : DecoratedTree V A) (h : T.IsPositive) :
    T.pRat ∈ MPolRatFunc := h.pRat_mem_MPolRatFunc

end WeakPositivityAndPRat

/-! ### Cyclotomic edge-splitting factor `W(T, e)` (Definition 5.14) -/

section ENSplitW

variable {V A : Type u} [Fintype V] [Fintype A]

/-- The set $X(\mathcal{T}, e)$ of positive divisors $s$ of $\rho_e$ dividing neither $c(v, e)$
nor $c(w, e)$, for a vertex-vertex edge $e = \{v, w\}$, and `∅` otherwise. -/
noncomputable def enSplitWSet (T : DecoratedTree V A) (e : Sym2 (V ⊕ A)) : Finset ℕ :=
  Sym2.lift ⟨fun x y ↦ match x, y with
    | .inl v, .inl w =>
      (T.edgeRho s(.inl v, .inl w)).divisors.filter
        fun s ↦ ¬ s ∣ T.dirRho v s(.inl v, .inl w) ∧ ¬ s ∣ T.dirRho w s(.inl v, .inl w)
    | _, _ => ∅,
    fun x y ↦ by
      rcases x with v | α <;> rcases y with w | β <;> simp only [Sym2.eq_swap]
      ext s; simp only [Finset.mem_filter, and_comm]⟩ e

@[simp, grind =]
theorem enSplitWSet_mk (T : DecoratedTree V A) (v w : V) :
    T.enSplitWSet s(.inl v, .inl w) = (T.edgeRho s(.inl v, .inl w)).divisors.filter
      fun s ↦ ¬ s ∣ T.dirRho v s(.inl v, .inl w) ∧ ¬ s ∣ T.dirRho w s(.inl v, .inl w) := by rfl

theorem mem_enSplitWSet {T : DecoratedTree V A} {v w : V}
    (hpos : 0 < T.edgeRho s(.inl v, .inl w)) {s : ℕ} :
    s ∈ T.enSplitWSet s(.inl v, .inl w) ↔ 0 < s ∧ s ∣ T.edgeRho s(.inl v, .inl w) ∧
      ¬ s ∣ T.dirRho v s(.inl v, .inl w) ∧ ¬ s ∣ T.dirRho w s(.inl v, .inl w) := by
  rw [enSplitWSet_mk, Finset.mem_filter, Nat.mem_divisors]
  refine ⟨?_, fun ⟨_, hdvd, h1, h2⟩ ↦ ⟨⟨hdvd, hpos.ne'⟩, h1, h2⟩⟩
  rintro ⟨⟨hdvd, _⟩, h1, h2⟩
  exact ⟨Nat.pos_of_ne_zero fun h0 ↦ by rw [h0, zero_dvd_iff] at hdvd; omega, hdvd, h1, h2⟩

/-- The cyclotomic polynomial $W(\mathcal{T}, e) = \prod_{s \in X(\mathcal{T}, e)} \Phi_s(t) \in
\mathbb{Q}[t]$. -/
noncomputable def enSplitW (T : DecoratedTree V A) (e : Sym2 (V ⊕ A)) : ℚ[X] :=
  ∏ s ∈ T.enSplitWSet e, Polynomial.cyclotomic s ℚ

theorem enSplitW_def (T : DecoratedTree V A) (e : Sym2 (V ⊕ A)) :
    T.enSplitW e = ∏ s ∈ T.enSplitWSet e, Polynomial.cyclotomic s ℚ := by rfl

/-- The rational-function image of `W(T, e)` in `RatFunc ℚ`. -/
noncomputable def enSplitWRat (T : DecoratedTree V A) (e : Sym2 (V ⊕ A)) : RatFunc ℚ :=
  algebraMap ℚ[X] (RatFunc ℚ) (T.enSplitW e)

theorem enSplitWRat_def (T : DecoratedTree V A) (e : Sym2 (V ⊕ A)) :
    T.enSplitWRat e = algebraMap ℚ[X] (RatFunc ℚ) (T.enSplitW e) := by rfl

/-- `T.enSplitW e` belongs to `MPol` for every decorated tree `T` and edge `e`. -/
theorem enSplitW_mem_MPol (T : DecoratedTree V A) (e : Sym2 (V ⊕ A)) : T.enSplitW e ∈ MPol := by
  rw [enSplitW_def]; refine prod_mem_MPol _ _ fun s hs ↦ cyclotomic_mem_MPol ?_
  induction e using Sym2.ind with | _ x y =>
  rcases x with v | α <;> rcases y with w | β
  · rw [enSplitWSet_mk, Finset.mem_filter] at hs; exact Nat.pos_of_mem_divisors hs.1
  all_goals exact (Finset.notMem_empty s hs).elim

/-- `T.enSplitWRat e` belongs to `MPolRatFunc`. -/
theorem enSplitWRat_mem_MPolRatFunc (T : DecoratedTree V A) (e : Sym2 (V ⊕ A)) :
    T.enSplitWRat e ∈ MPolRatFunc := by
  rw [mem_MPolRatFunc_iff]; exact ⟨T.enSplitW e, T.enSplitW_mem_MPol e, rfl⟩

/-- `T.enSplitW e` is nonzero. -/
theorem enSplitW_ne_zero (T : DecoratedTree V A) (e : Sym2 (V ⊕ A)) : T.enSplitW e ≠ 0 :=
  MPol.ne_zero (T.enSplitW_mem_MPol e)

/-- `T.enSplitWRat e` is nonzero. -/
theorem enSplitWRat_ne_zero (T : DecoratedTree V A) (e : Sym2 (V ⊕ A)) :
    T.enSplitWRat e ≠ 0 := RatFunc.algebraMap_ne_zero (T.enSplitW_ne_zero e)

end ENSplitW

/-! ### Refutation of unconditioned statement and positivity preservation for Lemma 5.15 -/

section Counterexample515

private def counterexample515Graph : SimpleGraph (Fin 2 ⊕ Fin 3) :=
  SimpleGraph.fromRel fun x y ↦
    (x = .inl 0 ∧ y = .inr 0) ∨ (x = .inl 0 ∧ y = .inl 1) ∨
    (x = .inl 1 ∧ y = .inr 1) ∨ (x = .inl 1 ∧ y = .inr 2)

private theorem counterexample515Graph_adj_iff (x y : Fin 2 ⊕ Fin 3) :
    counterexample515Graph.Adj x y ↔
      ((x = .inl 0 ∧ y = .inr 0) ∨ (x = .inr 0 ∧ y = .inl 0)) ∨
      ((x = .inl 0 ∧ y = .inl 1) ∨ (x = .inl 1 ∧ y = .inl 0)) ∨
      ((x = .inl 1 ∧ y = .inr 1) ∨ (x = .inr 1 ∧ y = .inl 1)) ∨
      ((x = .inl 1 ∧ y = .inr 2) ∨ (x = .inr 2 ∧ y = .inl 1)) := by
  simp only [counterexample515Graph, SimpleGraph.fromRel_adj, ne_eq]
  constructor
  · rintro ⟨_, (h | h | h | h) | (h | h | h | h)⟩ <;> tauto
  · rintro ((⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) |
      (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) <;> simp

private theorem counterexample515Graph_adj_inr_iff (α : Fin 3) (w : Fin 2 ⊕ Fin 3) :
    counterexample515Graph.Adj (.inr α) w ↔ w = .inl (if α = 0 then 0 else 1) := by
  fin_cases α <;> rcases w with a | b <;>
    [fin_cases a; fin_cases b; fin_cases a; fin_cases b; fin_cases a; fin_cases b] <;>
    rw [counterexample515Graph_adj_iff] <;> decide

private theorem counterexample515Graph_is_tree :
    ∀ x y : Fin 2 ⊕ Fin 3, ∃! p : counterexample515Graph.Walk x y, p.IsPath := by
  rw [existsUnique_isPath_iff_preconnected_and_isAcyclic]
  have h01 : counterexample515Graph.Adj (.inl 0) (.inl 1) :=
    (counterexample515Graph_adj_iff _ _).mpr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
  have h0a0 : counterexample515Graph.Adj (.inl 0) (.inr 0) :=
    (counterexample515Graph_adj_iff _ _).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))
  have h1a1 : counterexample515Graph.Adj (.inl 1) (.inr 1) :=
    (counterexample515Graph_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))))
  have h1a2 : counterexample515Graph.Adj (.inl 1) (.inr 2) :=
    (counterexample515Graph_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  refine ⟨fun x y ↦ ?_, fun v p hp ↦ ?_⟩
  · have hreach : ∀ z : Fin 2 ⊕ Fin 3, counterexample515Graph.Reachable z (.inl 1) := by
      rintro (i | j)
      · fin_cases i <;> [exact h01.reachable; exact SimpleGraph.Reachable.refl _]
      · fin_cases j <;>
          [exact h0a0.symm.reachable.trans h01.reachable;
            exact h1a1.symm.reachable; exact h1a2.symm.reachable]
    exact (hreach x).trans (hreach y).symm
  · have htwo : ∀ x y z : Fin 2 ⊕ Fin 3,
        counterexample515Graph.Adj x y → counterexample515Graph.Adj x z → y ≠ z →
        x = .inl 0 ∨ x = .inl 1 := by
      rintro (i | j) y z hxy hxz hyz
      · fin_cases i <;> [exact Or.inl rfl; exact Or.inr rfl]
      · exact (hyz (((counterexample515Graph_adj_inr_iff j y).mp hxy).trans
          ((counterexample515Graph_adj_inr_iff j z).mp hxz).symm)).elim
    have hlen : 3 ≤ p.length := hp.three_le_length
    have hnd : p.support.tail.Nodup := hp.support_nodup
    have hne : ∀ {a b : ℕ}, a < p.length → b < p.length → a ≠ b →
        p.getVert (a + 1) ≠ p.getVert (b + 1) := fun {a b} ha hb hab heq ↦ by
      have helem : ∀ k (hk : k < p.support.tail.length), p.support.tail[k] = p.getVert (k + 1) :=
        fun k _ ↦ by rw [List.getElem_tail, p.support_getElem_eq_getVert]
      rw [← helem a (by simp; omega), ← helem b (by simp; omega)] at heq
      exact hab ((List.Nodup.getElem_inj_iff hnd).mp heq)
    have hv0 : p.getVert 0 = p.getVert p.length := by simp
    have h0l : p.getVert 1 ≠ p.getVert p.length := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ p.length)] using
        hne (a := 0) (b := p.length - 1) (by omega) (by omega) (by omega)
    have h1l : p.getVert 2 ≠ p.getVert p.length := by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ p.length)] using
        hne (a := 1) (b := p.length - 1) (by omega) (by omega) (by omega)
    have h1p : p.getVert 1 ≠ p.getVert (p.length - 1) := by
      simpa [show p.length - 2 + 1 = p.length - 1 by omega] using
        hne (a := 0) (b := p.length - 2) (by omega) (by omega) (by omega)
    have hu1 := htwo _ (p.getVert 0) (p.getVert 2) (p.adj_getVert_succ (by omega)).symm
      (p.adj_getVert_succ (by omega)) (hv0 ▸ h1l.symm)
    have hu2 := htwo _ (p.getVert 1) (p.getVert 3) (p.adj_getVert_succ (by omega)).symm
      (p.adj_getVert_succ (by omega)) (hne (a := 0) (b := 2) (by omega) (by omega) (by omega))
    have huv := htwo _ (p.getVert 1) (p.getVert (p.length - 1))
      (hv0 ▸ p.adj_getVert_succ (by omega))
      (by have h := (p.adj_getVert_succ (i := p.length - 1) (by omega)).symm
          rwa [Nat.sub_add_cancel (by omega)] at h) h1p
    have h01' := hne (a := 0) (b := 1) (by omega) (by omega) (by omega)
    rcases hu1 with h1 | h1 <;> rcases hu2 with h2 | h2 <;> rcases huv with h3 | h3 <;>
      first | exact h01' (h1.trans h2.symm) | exact h0l (h1.trans h3.symm) |
        exact h1l (h2.trans h3.symm)

private theorem counterexample515Graph_arrow_valency_one (α : Fin 3) :
    Set.ncard (counterexample515Graph.incidenceSet (.inr α)) = 1 := by
  have hs : counterexample515Graph.incidenceSet (.inr α) =
      {s(.inr α, .inl (if α = 0 then 0 else 1))} := by
    ext e; simp only [Set.mem_singleton_iff]; constructor
    · rintro ⟨he, hα⟩
      have hadj : counterexample515Graph.Adj (.inr α) (Sym2.Mem.other hα) :=
        counterexample515Graph.mem_edgeSet.mp ((Sym2.other_spec hα).symm ▸ he)
      rw [← Sym2.other_spec hα, (counterexample515Graph_adj_inr_iff α _).mp hadj]
    · rintro rfl
      exact ⟨counterexample515Graph.mem_edgeSet.mpr
        ((counterexample515Graph_adj_inr_iff α _).mpr rfl), Sym2.mem_mk_left _ _⟩
  change Set.ncard (counterexample515Graph.incidenceSet (.inr α)) = 1
  rw [hs, Set.ncard_singleton]

private def counterexample515D (x y : Fin 2 ⊕ Fin 3)
    (_ : counterexample515Graph.Adj x y) : ℤ :=
  if x = .inl 0 ∧ y = .inl 1 then -1 else if x = .inl 1 ∧ y = .inr 1 then -1 else 1

private theorem counterexample515D_arrow (α : Fin 3) (y : Fin 2 ⊕ Fin 3)
    (h : counterexample515Graph.Adj (.inr α) y) : counterexample515D (.inr α) y h = 1 := by
  fin_cases α <;> rcases y with a | b <;> simp [counterexample515D]

private theorem counterexample515D_coprime (v : Fin 2) (y z : Fin 2 ⊕ Fin 3)
    (hy : counterexample515Graph.Adj (.inl v) y) (hz : counterexample515Graph.Adj (.inl v) z)
    (_ : y ≠ z) :
    Int.gcd (counterexample515D (.inl v) y hy) (counterexample515D (.inl v) z hz) = 1 := by
  have h1 : counterexample515D (.inl v) y hy = -1 ∨ counterexample515D (.inl v) y hy = 1 := by
    dsimp [counterexample515D]; split_ifs <;> simp
  rcases h1 with h1 | h1 <;> simp [Int.gcd_def, h1]

/-- Five-cell positive decorated tree with `V = Fin 2`, `A = Fin 3`, `f = ![-1, 1, 1]`,
`q(e, inl 0) = -1`, `q(e, inl 1) = 1`, `q({inl 0, inr 0}, inl 0) = 1`,
`q({inl 1, inr 1}, inl 1) = -1`, and `q({inl 1, inr 2}, inl 1) = 1`, having
`N_0 = 1 > 0`, `N_1 = 1 > 0`, `p(0, e) = 0`, and `p(1, e) = -1 < 0`. -/
noncomputable def counterexample515 : DecoratedTree (Fin 2) (Fin 3) :=
  DecoratedTree.ofAdjDec counterexample515Graph counterexample515Graph_is_tree
    counterexample515Graph_arrow_valency_one ![-1, 1, 1] counterexample515D
    counterexample515D_arrow counterexample515D_coprime

theorem counterexample515_adj : counterexample515.graph.Adj (.inl 0) (.inl 1) :=
  (counterexample515Graph_adj_iff _ _).mpr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))

private theorem counterexample515_adj_0a0 : counterexample515.graph.Adj (.inl 0) (.inr 0) :=
  (counterexample515Graph_adj_iff _ _).mpr (Or.inl (Or.inl ⟨rfl, rfl⟩))

private theorem counterexample515_adj_1a1 : counterexample515.graph.Adj (.inl 1) (.inr 1) :=
  (counterexample515Graph_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))))

private theorem counterexample515_adj_1a2 : counterexample515.graph.Adj (.inl 1) (.inr 2) :=
  (counterexample515Graph_adj_iff _ _).mpr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))

@[simp]
private theorem counterexample515_adjDec {x y : Fin 2 ⊕ Fin 3}
    (h : counterexample515.graph.Adj x y) :
    counterexample515.adjDec h = counterexample515D x y h :=
  ofAdjDec_adjDec _ _ _ _ _ _ _ h

private theorem counterexample515_adj_inl0_iff (z : Fin 2 ⊕ Fin 3) :
    counterexample515.graph.Adj (.inl 0) z ↔ z = .inl 1 ∨ z = .inr 0 := by
  dsimp [counterexample515]
  rcases z with a | b <;> [fin_cases a; fin_cases b] <;>
    rw [counterexample515Graph_adj_iff] <;> decide

private theorem counterexample515_adj_inl1_iff (z : Fin 2 ⊕ Fin 3) :
    counterexample515.graph.Adj (.inl 1) z ↔ z = .inl 0 ∨ z = .inr 1 ∨ z = .inr 2 := by
  dsimp [counterexample515]
  rcases z with a | b <;> [fin_cases a; fin_cases b] <;>
    rw [counterexample515Graph_adj_iff] <;> decide

private theorem counterexample515_nonZeroArrows : counterexample515.nonZeroArrows =
    Finset.univ := by
  ext α; rw [counterexample515.mem_nonZeroArrows]; fin_cases α <;> simp [counterexample515]

private theorem counterexample515_zeroArrows : counterexample515.zeroArrows = ∅ := by
  ext α; rw [counterexample515.mem_zeroArrows]; fin_cases α <;> simp [counterexample515]

private theorem counterexample515_uniquePath_two {x m : Fin 2 ⊕ Fin 3} {α : Fin 3}
    (h1 : counterexample515.graph.Adj x m) (h2 : counterexample515.graph.Adj m (.inr α))
    (hxα : x ≠ .inr α) : counterexample515.uniquePath x (.inr α) = .cons h1 (.cons h2 .nil) := by
  refine counterexample515.uniquePath_eq_of_isPath ?_
  rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_cons,
    SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
  simp [h1.ne, hxα, h2.ne]

private theorem counterexample515_xHat_of_len2 {v m : Fin 2} {α : Fin 3}
    (h1 : counterexample515.graph.Adj (.inl v) (.inl m))
    (h2 : counterexample515.graph.Adj (.inl m) (.inr α))
    {nb : Finset { z : Fin 2 ⊕ Fin 3 // counterexample515.graph.Adj (.inl m) z }}
    (hnb : (Set.toFinite { z : { z : Fin 2 ⊕ Fin 3 // counterexample515.graph.Adj (.inl m) z } |
      s(.inl m, z.1) ∉ (SimpleGraph.Walk.cons h1 (.cons h2 .nil)).edges }).toFinset = nb) :
    counterexample515.xHatVal (.inl v) α Sum.inl_ne_inr =
      counterexample515.f α * ∏ z ∈ nb, counterexample515.adjDec z.2 := by
  rw [counterexample515.xHatVal_eq_f_mul_pathQStar,
    counterexample515_uniquePath_two h1 h2 Sum.inl_ne_inr]
  have hIoo : Finset.Ioo 0 (SimpleGraph.Walk.cons h1 (.cons h2 .nil)).length = {1} := by
    ext i; simp only [Finset.mem_Ioo, Finset.mem_singleton, SimpleGraph.Walk.length_cons,
      SimpleGraph.Walk.length_nil]; omega
  rw [counterexample515.pathQStar_def, hIoo, Finset.prod_singleton,
    show (SimpleGraph.Walk.cons h1 (.cons h2 .nil)).getVert 1 = .inl m from rfl,
    counterexample515.pathBigQ_eq_prod_neighbors, hnb]

private theorem counterexample515_xHat_01 :
    counterexample515.xHatVal (.inl 0) 1 Sum.inl_ne_inr = 1 := by
  refine (counterexample515_xHat_of_len2 counterexample515_adj counterexample515_adj_1a1
    (nb := {⟨.inr 2, counterexample515_adj_1a2⟩}) ?_).trans ?_
  · ext ⟨z, hz⟩; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton,
      Subtype.mk.injEq, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    rcases (counterexample515_adj_inl1_iff z).mp hz with rfl | rfl | rfl <;> decide
  · rw [Finset.prod_singleton, counterexample515_adjDec]; rfl

private theorem counterexample515_xHat_02 :
    counterexample515.xHatVal (.inl 0) 2 Sum.inl_ne_inr = -1 := by
  refine (counterexample515_xHat_of_len2 counterexample515_adj counterexample515_adj_1a2
    (nb := {⟨.inr 1, counterexample515_adj_1a1⟩}) ?_).trans ?_
  · ext ⟨z, hz⟩; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_singleton,
      Subtype.mk.injEq, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    rcases (counterexample515_adj_inl1_iff z).mp hz with rfl | rfl | rfl <;> decide
  · rw [Finset.prod_singleton, counterexample515_adjDec]; rfl

private theorem counterexample515_xHat_10 :
    counterexample515.xHatVal (.inl 1) 0 Sum.inl_ne_inr = -1 := by
  refine (counterexample515_xHat_of_len2 counterexample515_adj.symm counterexample515_adj_0a0
    (nb := ∅) ?_).trans ?_
  · ext ⟨z, hz⟩; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.notMem_empty,
      iff_false, not_not, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_cons,
      List.not_mem_nil, or_false]
    rcases (counterexample515_adj_inl0_iff z).mp hz with rfl | rfl <;> decide
  · rw [Finset.prod_empty]; rfl

private theorem pVal_inl_eq_sum_of_arrowDir_eq {V A : Type u} [Fintype V] [Fintype A]
    {T : DecoratedTree V A} {v : V} {e : Sym2 (V ⊕ A)} {S : Finset A}
    (hS : T.arrowDir (.inl v) e = S) :
    T.pVal (.inl v) e = ∑ α ∈ S, T.xHatVal (.inl v) α Sum.inl_ne_inr := by
  rw [T.pVal_def, ← Finset.sum_attach S]; subst hS; rfl

theorem counterexample515_pVal_zero :
    counterexample515.pVal (.inl 0) s(.inl 0, .inl 1) = 0 := by
  classical
  have hdir : counterexample515.arrowDir (.inl 0) s(.inl 0, .inl 1) = {1, 2} := by
    ext α; rw [counterexample515.mem_arrowDir]; fin_cases α
    · simp [counterexample515_nonZeroArrows,
        counterexample515.uniquePath_adj counterexample515_adj_0a0]
    · simp [counterexample515_nonZeroArrows, counterexample515_uniquePath_two
        counterexample515_adj counterexample515_adj_1a1 Sum.inl_ne_inr]
    · simp [counterexample515_nonZeroArrows, counterexample515_uniquePath_two
        counterexample515_adj counterexample515_adj_1a2 Sum.inl_ne_inr]
  rw [pVal_inl_eq_sum_of_arrowDir_eq hdir, Finset.sum_pair (by decide),
    counterexample515_xHat_01, counterexample515_xHat_02]; norm_num

theorem counterexample515_pVal_one :
    counterexample515.pVal (.inl 1) s(.inl 0, .inl 1) = -1 := by
  classical
  have hdir : counterexample515.arrowDir (.inl 1) s(.inl 0, .inl 1) = {0} := by
    ext α; rw [counterexample515.mem_arrowDir]; fin_cases α
    · simp [counterexample515_nonZeroArrows, counterexample515_uniquePath_two
        counterexample515_adj.symm counterexample515_adj_0a0 Sum.inl_ne_inr, Sym2.eq_swap]
    · simp [counterexample515_nonZeroArrows,
        counterexample515.uniquePath_adj counterexample515_adj_1a1]
    · simp [counterexample515_nonZeroArrows,
        counterexample515.uniquePath_adj counterexample515_adj_1a2]
  rw [pVal_inl_eq_sum_of_arrowDir_eq hdir, Finset.sum_singleton, counterexample515_xHat_10]

theorem counterexample515_isPositive : counterexample515.IsPositive := by
  rw [counterexample515.isPositive_iff]; refine ⟨⟨0⟩, fun x hx ↦ ?_⟩
  rcases x with v | α
  · fin_cases v
    · dsimp; rw [counterexample515.mult_eq_adjBigQ_mul_pVal_add_adjDec_mul_pVal
        counterexample515_adj (counterexample515.isZeroCell_inl 0),
        counterexample515_pVal_zero, counterexample515_pVal_one, mul_zero, zero_add,
        counterexample515_adjDec]; norm_num [counterexample515D]
    · have hQ : counterexample515.adjBigQ counterexample515_adj.symm = -1 := by
        rw [counterexample515.adjBigQ_def]
        have hs : (Set.toFinite { z : { z : Fin 2 ⊕ Fin 3 //
              counterexample515.graph.Adj (.inl 1) z } | z.1 ≠ .inl 0 }).toFinset =
            {⟨.inr 1, counterexample515_adj_1a1⟩, ⟨.inr 2, counterexample515_adj_1a2⟩} := by
          ext ⟨z, hz⟩; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_insert,
            Finset.mem_singleton, Subtype.mk.injEq]
          rcases (counterexample515_adj_inl1_iff z).mp hz with rfl | rfl | rfl <;> decide
        rw [hs, Finset.prod_pair (by decide), counterexample515_adjDec, counterexample515_adjDec]
        norm_num [counterexample515D]
      dsimp; rw [counterexample515.mult_eq_adjBigQ_mul_pVal_add_adjDec_mul_pVal
        counterexample515_adj.symm (counterexample515.isZeroCell_inl 1), Sym2.eq_swap, hQ,
        counterexample515_pVal_one, counterexample515_pVal_zero, mul_zero, add_zero]; norm_num
  · have hmem : α ∈ counterexample515.zeroArrows := counterexample515.isZeroCell_inr.mp hx
    rw [counterexample515_zeroArrows] at hmem; exact (Finset.notMem_empty α hmem).elim

theorem not_isPositive_enSplitLeft_counterexample515 :
    ¬ (counterexample515.enSplitLeft counterexample515_adj).IsPositive := by
  intro hpos; let T₁ := counterexample515.enSplitLeft counterexample515_adj
  have hz : T₁.IsZeroCell (.inr (.inr ())) := by
    rw [T₁.isZeroCell_inr, counterexample515.new_mem_zeroArrows_enSplitLeft_iff]
    exact counterexample515_pVal_zero
  have hm : 0 < T₁.mult (.inr (.inr ())) := hpos.mult_pos hz
  rw [show T₁.mult (.inr (.inr ())) = -1 by
    rw [counterexample515.mult_enSplitLeft_new counterexample515_adj]
    exact counterexample515_pVal_one] at hm; omega

/-- Refutation of the unconditioned positivity-preservation claim in Lemma 5.15: there exists
a positive decorated tree `T` and an edge `e = {v₁, v₂}` of `T` such that
`(T.enSplitLeft hadj).IsPositive` fails. -/
theorem lemma_5_15_pos_false :
    ¬ (∀ (V A : Type) [Fintype V] [Fintype A] (T : DecoratedTree V A), T.IsPositive →
      ∀ (v₁ v₂ : V) (hadj : T.graph.Adj (.inl v₁) (.inl v₂)),
        (T.enSplitLeft hadj).IsPositive ∧ (T.enSplitRight hadj).IsPositive) := fun h ↦
  not_isPositive_enSplitLeft_counterexample515
    (h (Fin 2) (Fin 3) counterexample515 counterexample515_isPositive 0 1 counterexample515_adj).1

end Counterexample515

section PositivityPreservation

variable {V A : Type u} [Fintype V] [Fintype A]

/-- Weak positivity is preserved unconditionally on `enSplitLeft` along any edge incident to a
vertex `v₁`. -/
theorem IsWeaklyPositive.enSplitLeft {T : DecoratedTree V A} (h : T.IsWeaklyPositive)
    {v₁ : V} {x₂ : V ⊕ A} (hadj : T.graph.Adj (.inl v₁) x₂) :
    (T.enSplitLeft hadj).IsWeaklyPositive := by
  rw [isWeaklyPositive_iff]; refine ⟨⟨⟨v₁, by simp⟩⟩, fun v ↦ ?_, fun β hβ ↦ ?_⟩
  · rw [T.mult_enSplitLeft_of_ne_new hadj (by simp), T.cutCellToOrig_inl]; exact h.mult_inl_pos v.1
  · rcases β with α | ⟨⟩
    · rw [T.mult_enSplitLeft_of_ne_new hadj (by simp), T.cutCellToOrig_inr_inl]
      apply h.mult_inr_ne_zero; rw [T.mem_zeroArrows, ← T.enSplitLeft_f_inl hadj α]
      exact (T.enSplitLeft hadj).mem_zeroArrows.mp hβ
    · rw [T.mult_enSplitLeft_new hadj]; rw [T.new_mem_zeroArrows_enSplitLeft_iff hadj] at hβ
      have hmul := T.mult_eq_adjBigQ_mul_pVal_add_adjDec_mul_pVal hadj (T.isZeroCell_inl v₁)
      rw [hβ, mul_zero, zero_add] at hmul; intro hp2; rw [hp2, mul_zero] at hmul
      exact (h.mult_inl_pos v₁).ne' hmul

/-- Weak positivity is preserved unconditionally on `enSplitRight` along any edge incident to a
vertex `v₂`. -/
theorem IsWeaklyPositive.enSplitRight {T : DecoratedTree V A} (h : T.IsWeaklyPositive)
    {x₁ : V ⊕ A} {v₂ : V} (hadj : T.graph.Adj x₁ (.inl v₂)) :
    (T.enSplitRight hadj).IsWeaklyPositive := by
  rw [T.enSplitRight_eq_enSplitLeft_symm hadj]; exact h.enSplitLeft hadj.symm

/-- Sharp characterization of positivity of `T.enSplitLeft hadj` when `T` is positive. -/
theorem isPositive_enSplitLeft_iff (T : DecoratedTree V A) (h : T.IsPositive)
    {v₁ : V} {x₂ : V ⊕ A} (hadj : T.graph.Adj (.inl v₁) x₂) :
    (T.enSplitLeft hadj).IsPositive ↔
      (T.pVal (.inl v₁) s(.inl v₁, x₂) = 0 → 0 < T.pVal x₂ s(.inl v₁, x₂)) := by
  constructor
  · intro hpos hp1
    have hz : (T.enSplitLeft hadj).IsZeroCell (.inr (.inr ())) := by
      rw [(T.enSplitLeft hadj).isZeroCell_inr, T.new_mem_zeroArrows_enSplitLeft_iff hadj]; exact hp1
    simpa [T.mult_enSplitLeft_new hadj] using hpos.mult_pos hz
  · intro hp; rw [isPositive_iff]; refine ⟨⟨⟨v₁, by simp⟩⟩, fun x hx ↦ ?_⟩
    rcases x with v | (α | ⟨⟩)
    · rw [T.mult_enSplitLeft_of_ne_new hadj (by simp),
      T.cutCellToOrig_inl]; exact h.mult_inl_pos v.1
    · rw [T.mult_enSplitLeft_of_ne_new hadj (by simp), T.cutCellToOrig_inr_inl]; apply h.mult_pos
      rw [T.isZeroCell_inr, T.mem_zeroArrows, ← T.enSplitLeft_f_inl hadj α]
      exact (T.enSplitLeft hadj).mem_zeroArrows.mp ((T.enSplitLeft hadj).isZeroCell_inr.mp hx)
    · rw [T.mult_enSplitLeft_new hadj]; apply hp
      rw [← T.new_mem_zeroArrows_enSplitLeft_iff hadj]
      exact (T.enSplitLeft hadj).isZeroCell_inr.mp hx

/-- Sharp positivity preservation for `T.enSplitLeft hadj`. -/
theorem enSplitLeft_isPositive (T : DecoratedTree V A) (h : T.IsPositive)
    {v₁ : V} {x₂ : V ⊕ A} (hadj : T.graph.Adj (.inl v₁) x₂)
    (hp : T.pVal (.inl v₁) s(.inl v₁, x₂) = 0 → 0 < T.pVal x₂ s(.inl v₁, x₂)) :
    (T.enSplitLeft hadj).IsPositive := (T.isPositive_enSplitLeft_iff h hadj).mpr hp

/-- Sharp characterization of positivity of `T.enSplitRight hadj` when `T` is positive. -/
theorem isPositive_enSplitRight_iff (T : DecoratedTree V A) (h : T.IsPositive)
    {x₁ : V ⊕ A} {v₂ : V} (hadj : T.graph.Adj x₁ (.inl v₂)) :
    (T.enSplitRight hadj).IsPositive ↔
      (T.pVal (.inl v₂) s(x₁, .inl v₂) = 0 → 0 < T.pVal x₁ s(x₁, .inl v₂)) := by
  rw [T.enSplitRight_eq_enSplitLeft_symm hadj, T.isPositive_enSplitLeft_iff h hadj.symm,
    Sym2.eq_swap]

/-- Sharp positivity preservation for `T.enSplitRight hadj`. -/
theorem enSplitRight_isPositive (T : DecoratedTree V A) (h : T.IsPositive)
    {x₁ : V ⊕ A} {v₂ : V} (hadj : T.graph.Adj x₁ (.inl v₂))
    (hp : T.pVal (.inl v₂) s(x₁, .inl v₂) = 0 → 0 < T.pVal x₁ s(x₁, .inl v₂)) :
    (T.enSplitRight hadj).IsPositive := (T.isPositive_enSplitRight_iff h hadj).mpr hp

end PositivityPreservation

/-! ### Edge and vertex invariants under EN-splitting, and Lemma 5.15(a, b) -/

section Lemma515

variable {V A : Type u} [Fintype V] [Fintype A]

private theorem mem_edges_adj_self' (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : s(x₁, x₂) ∈ (T.uniquePath x₁ x₂).edges := by
  rw [T.uniquePath_adj hadj, SimpleGraph.Walk.edges_cons]; exact List.mem_cons_self

private theorem notMem_edges_cutCellToOrig (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) {a : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)}
    (ha : a ≠ .inr (.inr ())) :
    s(x₁, x₂) ∉ (T.uniquePath x₁ (T.cutCellToOrig hadj a)).edges := by
  rcases a with v | (α | ⟨⟩)
  · exact v.2
  · exact α.2
  · exact (ha rfl).elim

private theorem cutBranch_uniquePath_edges' (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (s : ℤ)
    (a b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)) :
    ((T.cutBranch hadj s).uniquePath a b).edges.map (Sym2.map (T.cutCellToOrig hadj)) =
      (T.uniquePath (T.cutCellToOrig hadj a) (T.cutCellToOrig hadj b)).edges := by
  have h := congrArg SimpleGraph.Walk.edges (T.cutBranch_uniquePath_map hadj s a b)
  rw [SimpleGraph.Walk.edges_map] at h; simpa [cutBranchHom_coe] using h

private theorem sym2_map_cutCellToOrig_injective (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) : Function.Injective (Sym2.map (T.cutCellToOrig hadj)) := by
  intro a b h
  induction a with | h a₁ a₂ => induction b with | h b₁ b₂ =>
  have hinj := T.cutCellToOrig_injective hadj
  rcases Sym2.eq_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [hinj h1, hinj h2]
  · rw [hinj h1, hinj h2, Sym2.eq_swap]

private theorem mem_edges_enSplitLeft_iff (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂)
    (a b c d : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)) :
    s(a, b) ∈ ((T.enSplitLeft hadj).uniquePath c d).edges ↔
      s(T.cutCellToOrig hadj a, T.cutCellToOrig hadj b) ∈
        (T.uniquePath (T.cutCellToOrig hadj c) (T.cutCellToOrig hadj d)).edges := by
  have h := T.cutBranch_uniquePath_edges' hadj (T.pVal x₁ s(x₁, x₂)) c d
  rw [enSplitLeft_def]
  constructor
  · intro hm; rw [← h, List.mem_map]; exact ⟨s(a, b), hm, rfl⟩
  · intro hm; rw [← h, List.mem_map] at hm
    rcases hm with ⟨e, he, heq⟩
    rw [← Sym2.map_mk] at heq; exact (T.sym2_map_cutCellToOrig_injective hadj heq) ▸ he

private theorem uniquePath_to_x2_eq_append (T : DecoratedTree V A) {x₁ x₂ u : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (hu : s(x₁, x₂) ∉ (T.uniquePath x₁ u).edges) :
    T.uniquePath u x₂ = (T.uniquePath u x₁).append (.cons hadj .nil) := by
  rcases T.adj_uniquePath_dichotomy hadj u with ⟨_, _, h1, _⟩ | ⟨hwalk, _, _, _⟩
  · exact (hu h1).elim
  · simpa only [T.uniquePath_reverse, SimpleGraph.Walk.reverse_cons] using
      congrArg SimpleGraph.Walk.reverse hwalk

private theorem uniquePath_to_arrow_eq_append (T : DecoratedTree V A) {x₁ x₂ u : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (hu : s(x₁, x₂) ∉ (T.uniquePath x₁ u).edges)
    {α : A} (hα : α ∈ T.arrowDir x₁ s(x₁, x₂)) :
    T.uniquePath u (.inr α) = (T.uniquePath u x₁).append (T.uniquePath x₁ (.inr α)) ∧
      T.uniquePath x₁ (.inr α) = .cons hadj (T.uniquePath x₂ (.inr α)) ∧
      List.Disjoint (T.uniquePath u x₁).support (T.uniquePath x₂ (.inr α)).support := by
  obtain ⟨_, hα_edge⟩ := T.mem_arrowDir.mp hα
  rcases T.adj_uniquePath_dichotomy hadj (.inr α) with ⟨hq_walk, hx₁_not, _, _⟩ | ⟨_, _, hnot, _⟩
  · have hnot_prefix : ∀ {z : V ⊕ A}, z ∈ (T.uniquePath u x₁).support →
        s(x₁, x₂) ∉ (T.uniquePath x₁ z).edges := by
      intro z hz hm; apply hu
      rw [← T.uniquePath_reverse x₁ u, SimpleGraph.Walk.support_reverse, List.mem_reverse] at hz
      rw [← T.uniquePath_append_of_mem_support hz, SimpleGraph.Walk.edges_append]
      exact List.mem_append_left _ hm
    have hp₂_out : ∀ z ∈ (T.uniquePath x₂ (.inr α)).support,
        s(x₁, x₂) ∈ (T.uniquePath x₁ z).edges := by
      intro z hz
      obtain ⟨r₁, r₂, hr₁, _, hr_eq⟩ :=
        (T.uniquePath_isPath x₂ (.inr α)).mem_support_iff_exists_append.mp hz
      have hx₁_not_r₁ : x₁ ∉ r₁.support := fun hm ↦
        hx₁_not (hr_eq ▸ (SimpleGraph.Walk.mem_support_append_iff r₁ r₂).mpr (Or.inl hm))
      rw [T.uniquePath_eq_of_isPath ((SimpleGraph.Walk.cons_isPath_iff hadj r₁).mpr
        ⟨hr₁, hx₁_not_r₁⟩), SimpleGraph.Walk.edges_cons]
      exact List.mem_cons_self
    have hdisj : List.Disjoint (T.uniquePath u x₁).support
        (T.uniquePath x₂ (.inr α)).support := fun z hz₁ hz₂ ↦ hnot_prefix hz₁ (hp₂_out z hz₂)
    have htail : (T.uniquePath x₁ (.inr α)).support.tail =
        (T.uniquePath x₂ (.inr α)).support := by
      rw [hq_walk, SimpleGraph.Walk.support_cons, List.tail_cons]
    have hp_eq : T.uniquePath u (.inr α) =
        (T.uniquePath u x₁).append (T.uniquePath x₁ (.inr α)) :=
      T.uniquePath_eq_of_isPath <| by
        rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_append, htail]
        exact List.Nodup.append (T.uniquePath_isPath u x₁).support_nodup
          (T.uniquePath_isPath x₂ (.inr α)).support_nodup hdisj
    exact ⟨hp_eq, hq_walk, hdisj⟩
  · exact (hnot hα_edge).elim

private theorem mem_support_of_mem_edges' {X : Type*} {G : SimpleGraph X} {x y w : X}
    (p : G.Walk x y) {e : Sym2 X} (he : e ∈ p.edges) (hw : w ∈ e) : w ∈ p.support := by
  rw [← Sym2.other_spec hw] at he; exact p.fst_mem_support_of_mem_edges he

private theorem pathQStar_uniquePath_of_mem_arrowDir (T : DecoratedTree V A) {x₁ x₂ u : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (hu : s(x₁, x₂) ∉ (T.uniquePath x₁ u).edges)
    {α : A} (hα : α ∈ T.arrowDir x₁ s(x₁, x₂)) :
    T.pathQStar (T.uniquePath u (.inr α)) =
      T.pathQStar (T.uniquePath u x₂) * T.pathQStar (T.uniquePath x₁ (.inr α)) := by
  classical
  obtain ⟨hp_eq, hq_walk, hdisj⟩ := T.uniquePath_to_arrow_eq_append hadj hu hα
  have hr_eq : T.uniquePath u x₂ = (T.uniquePath u x₁).append (.cons hadj .nil) :=
    T.uniquePath_to_x2_eq_append hadj hu
  have hp_len : (T.uniquePath u (.inr α)).length =
      (T.uniquePath u x₁).length + (T.uniquePath x₁ (.inr α)).length := by
    rw [hp_eq, SimpleGraph.Walk.length_append]
  have hr_len : (T.uniquePath u x₂).length = (T.uniquePath u x₁).length + 1 := by
    rw [hr_eq, SimpleGraph.Walk.length_append]; simp
  have hqpos : 0 < (T.uniquePath x₁ (.inr α)).length := SimpleGraph.Walk.not_nil_iff_lt_length.mp
    (SimpleGraph.Walk.not_nil_of_ne (T.ne_inr_of_mem_arrowDir hα))
  have hIoo_eq : Finset.Ioo 0 (T.uniquePath u (.inr α)).length =
      Finset.Ioo 0 (T.uniquePath u x₂).length ∪
        (Finset.Ioo 0 (T.uniquePath x₁ (.inr α)).length).image
          (· + (T.uniquePath u x₁).length) := by
    ext i; simp only [Finset.mem_Ioo, Finset.mem_union, Finset.mem_image, hp_len, hr_len]
    refine ⟨fun ⟨hi0, hip⟩ ↦ ?_, ?_⟩
    · by_cases hil : i < (T.uniquePath u x₁).length + 1
      · exact Or.inl ⟨hi0, hil⟩
      · exact Or.inr ⟨i - (T.uniquePath u x₁).length, ⟨by omega, by omega⟩, by omega⟩
    · rintro (⟨_, _⟩ | ⟨_, ⟨_, _⟩, rfl⟩) <;> omega
  have hIoo_disj : Disjoint (Finset.Ioo 0 (T.uniquePath u x₂).length)
      ((Finset.Ioo 0 (T.uniquePath x₁ (.inr α)).length).image (· +
        (T.uniquePath u x₁).length)) := by
    rw [Finset.disjoint_left]; intro i hi₁ hi₂
    rw [Finset.mem_Ioo, hr_len] at hi₁
    rcases Finset.mem_image.mp hi₂ with ⟨j, hj, rfl⟩; rw [Finset.mem_Ioo] at hj; omega
  have hp_edges_r : (T.uniquePath u (.inr α)).edges =
      (T.uniquePath u x₂).edges ++ (T.uniquePath x₂ (.inr α)).edges := by
    rw [hp_eq, hr_eq, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append,
      SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.append_assoc,
      List.singleton_append, hq_walk, SimpleGraph.Walk.edges_cons]
  have hp_edges_q : (T.uniquePath u (.inr α)).edges =
      (T.uniquePath u x₁).edges ++ (T.uniquePath x₁ (.inr α)).edges := by
    rw [hp_eq, SimpleGraph.Walk.edges_append]
  rw [T.pathQStar_def, hIoo_eq, Finset.prod_union hIoo_disj,
    Finset.prod_image (fun _ _ _ _ h ↦ Nat.add_right_cancel h)]
  congr 1 <;> rw [T.pathQStar_def] <;> refine Finset.prod_congr rfl fun i hi ↦ ?_
  · rw [Finset.mem_Ioo, hr_len] at hi
    have hvert : (T.uniquePath u (.inr α)).getVert i = (T.uniquePath u x₂).getVert i := by
      rw [hp_eq, hr_eq, SimpleGraph.Walk.getVert_append', SimpleGraph.Walk.getVert_append']
      split_ifs <;> [rfl; omega]
    have hsupp : (T.uniquePath u x₂).getVert i ∈ (T.uniquePath u x₁).support := by
      rw [hr_eq, SimpleGraph.Walk.getVert_append']
      split_ifs <;> [exact (T.uniquePath u x₁).getVert_mem_support i; omega]
    rw [hvert, T.pathBigQ_eq_prod_neighbors, T.pathBigQ_eq_prod_neighbors]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext z; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rw [hp_edges_r, List.mem_append, not_or]
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun hm ↦
      hdisj hsupp (mem_support_of_mem_edges' _ hm (Sym2.mem_mk_left _ _))⟩⟩
  · rw [Finset.mem_Ioo] at hi
    have hvert : (T.uniquePath u (.inr α)).getVert (i + (T.uniquePath u x₁).length) =
        (T.uniquePath x₁ (.inr α)).getVert i := by
      rw [hp_eq, SimpleGraph.Walk.getVert_append']; split_ifs <;> [omega; simp]
    have hsupp : (T.uniquePath x₁ (.inr α)).getVert i ∈ (T.uniquePath x₂ (.inr α)).support := by
      have hqv : (T.uniquePath x₁ (.inr α)).getVert i =
          (T.uniquePath x₂ (.inr α)).getVert (i - 1) := by
        rw [hq_walk]; cases i with | zero => omega | succ k => simp
      rw [hqv]; exact (T.uniquePath x₂ (.inr α)).getVert_mem_support (i - 1)
    rw [hvert, T.pathBigQ_eq_prod_neighbors, T.pathBigQ_eq_prod_neighbors]
    refine Finset.prod_congr ?_ fun _ _ ↦ rfl
    ext z; simp only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]
    rw [hp_edges_q, List.mem_append, not_or]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hm ↦
      hdisj (mem_support_of_mem_edges' _ hm (Sym2.mem_mk_left _ _)) hsupp, h⟩⟩

private theorem mem_arrowDir_enSplitLeft_inl_iff (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (a b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit))
    (α : T.CutArrow x₁ x₂) :
    (.inl α : T.CutArrow x₁ x₂ ⊕ Unit) ∈ (T.enSplitLeft hadj).arrowDir a s(a, b) ↔
      α.1 ∈ T.arrowDir (T.cutCellToOrig hadj a)
        s(T.cutCellToOrig hadj a, T.cutCellToOrig hadj b) := by
  rw [(T.enSplitLeft hadj).mem_arrowDir, (T.enSplitLeft hadj).mem_nonZeroArrows,
    T.enSplitLeft_f_inl, T.mem_edges_enSplitLeft_iff hadj a b a (.inr (.inl α)),
    T.cutCellToOrig_inr_inl, T.mem_arrowDir, T.mem_nonZeroArrows]

private theorem pVal_eq_sum_dite (T : DecoratedTree V A) [DecidableEq A] (x : V ⊕ A)
    (e : Sym2 (V ⊕ A)) :
    T.pVal x e = ∑ α ∈ T.arrowDir x e,
      if hα : α ∈ T.arrowDir x e then T.xHatVal x α (T.ne_inr_of_mem_arrowDir hα) else 0 := by
  rw [T.pVal_def, ← Finset.sum_attach (T.arrowDir x e)]
  refine Finset.sum_congr rfl fun α _ ↦ ?_
  split_ifs <;> first | rfl | exact absurd α.2 ‹_›

private theorem xHatVal_enSplitLeft_inl (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (a : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit))
    (α : T.CutArrow x₁ x₂) (h1 : a ≠ .inr (.inl α)) (h2 : T.cutCellToOrig hadj a ≠ .inr α.1) :
    (T.enSplitLeft hadj).xHatVal a (.inl α) h1 =
      T.xHatVal (T.cutCellToOrig hadj a) α.1 h2 := by
  rw [enSplitLeft_def]; exact T.cutBranch_xHatVal_inl hadj _ a α h1 h2

/-- For every edge `{a, b}` of `T.enSplitLeft hadj` not incident to the newly attached arrow,
`pVal` at `a` along `{a, b}` equals `T.pVal` at `cutCellToOrig hadj a` along the image edge. -/
theorem pVal_enSplitLeft_of_ne_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) {a b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)}
    (ha : a ≠ .inr (.inr ())) (hb : b ≠ .inr (.inr ()))
    (_hab : (T.enSplitLeft hadj).graph.Adj a b) :
    (T.enSplitLeft hadj).pVal a s(a, b) =
      T.pVal (T.cutCellToOrig hadj a)
        s(T.cutCellToOrig hadj a, T.cutCellToOrig hadj b) := by
  classical
  have ha_not := T.notMem_edges_cutCellToOrig hadj ha
  have hne_ab : s(T.cutCellToOrig hadj a, T.cutCellToOrig hadj b) ≠ s(x₁, x₂) := by
    intro heq; rcases Sym2.eq_iff.mp heq with ⟨_, h2⟩ | ⟨h1, _⟩
    · exact T.notMem_edges_cutCellToOrig hadj hb (by rw [h2]; exact T.mem_edges_adj_self' hadj)
    · exact ha_not (by rw [h1]; exact T.mem_edges_adj_self' hadj)
  have hnew_iff : (.inr () : T.CutArrow x₁ x₂ ⊕ Unit) ∈ (T.enSplitLeft hadj).arrowDir a s(a, b) ↔
      T.pVal x₁ s(x₁, x₂) ≠ 0 ∧ s(T.cutCellToOrig hadj a, T.cutCellToOrig hadj b) ∈
        (T.uniquePath (T.cutCellToOrig hadj a) x₁).edges := by
    rw [(T.enSplitLeft hadj).mem_arrowDir, T.new_mem_nonZeroArrows_enSplitLeft_iff hadj,
      T.mem_edges_enSplitLeft_iff hadj a b a (.inr (.inr ())), T.cutCellToOrig_new,
      T.uniquePath_to_x2_eq_append hadj ha_not, SimpleGraph.Walk.edges_append,
      SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_append, List.mem_singleton]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ h.resolve_right hne_ab, fun h ↦ Or.inl h⟩
  let g₁ : T.CutArrow x₁ x₂ ⊕ Unit → ℤ := fun β ↦
    if hβ : β ∈ (T.enSplitLeft hadj).arrowDir a s(a, b) then
      (T.enSplitLeft hadj).xHatVal a β ((T.enSplitLeft hadj).ne_inr_of_mem_arrowDir hβ)
    else 0
  let g₀ : A → ℤ := fun α ↦
    if hα : α ∈ T.arrowDir (T.cutCellToOrig hadj a)
        s(T.cutCellToOrig hadj a, T.cutCellToOrig hadj b) then
      T.xHatVal (T.cutCellToOrig hadj a) α (T.ne_inr_of_mem_arrowDir hα)
    else 0
  have hsum_dir : (∑ β ∈ (T.enSplitLeft hadj).arrowDir a s(a, b), g₁ β) =
      g₁ (.inr ()) + ∑ β ∈ ((T.enSplitLeft hadj).arrowDir a s(a, b)).erase (.inr ()), g₁ β := by
    by_cases hm : (.inr () : T.CutArrow x₁ x₂ ⊕ Unit) ∈ (T.enSplitLeft hadj).arrowDir a s(a, b)
    · exact (Finset.add_sum_erase _ g₁ hm).symm
    · rw [Finset.erase_eq_of_notMem hm, show g₁ (.inr ()) = 0 by
        dsimp only [g₁]; split_ifs; rfl, zero_add]
  have hsum_old : (∑ β ∈ ((T.enSplitLeft hadj).arrowDir a s(a, b)).erase (.inr ()), g₁ β) =
      ∑ α ∈ (T.arrowDir (T.cutCellToOrig hadj a)
        s(T.cutCellToOrig hadj a, T.cutCellToOrig hadj b)).filter
          (fun α ↦ s(x₁, x₂) ∉ (T.uniquePath x₁ (.inr α)).edges), g₀ α := by
    refine Finset.sum_bij (fun β hβ ↦ match β with
        | .inl α => α.1 | .inr () => absurd rfl (Finset.mem_erase.mp hβ).1)
      (fun β hβ ↦ by
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hβ; rcases β with α | ⟨⟩
        · exact Finset.mem_filter.mpr
            ⟨(T.mem_arrowDir_enSplitLeft_inl_iff hadj a b α).mp hm, α.2⟩
        · exact (hne rfl).elim)
      (fun β₁ h₁ β₂ h₂ heq ↦ by
        obtain ⟨hne₁, _⟩ := Finset.mem_erase.mp h₁; obtain ⟨hne₂, _⟩ := Finset.mem_erase.mp h₂
        rcases β₁ with α₁ | ⟨⟩ <;> rcases β₂ with α₂ | ⟨⟩ <;>
          first | exact congrArg Sum.inl (Subtype.ext heq) | exact (hne₂ rfl).elim |
            exact (hne₁ rfl).elim)
      (fun α hα ↦ by
        rw [Finset.mem_filter] at hα; let α' : T.CutArrow x₁ x₂ := ⟨α, hα.2⟩
        exact ⟨.inl α', Finset.mem_erase.mpr
          ⟨by simp, (T.mem_arrowDir_enSplitLeft_inl_iff hadj a b α').mpr hα.1⟩, rfl⟩)
      (fun β hβ ↦ by
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hβ; rcases β with α | ⟨⟩
        · have hm' := (T.mem_arrowDir_enSplitLeft_inl_iff hadj a b α).mp hm
          dsimp only [g₁, g₀]
          split_ifs; exact T.xHatVal_enSplitLeft_inl hadj a α _ _
        · exact (hne rfl).elim)
  have hsum_new : g₁ (.inr ()) = ∑ α ∈ (T.arrowDir (T.cutCellToOrig hadj a)
      s(T.cutCellToOrig hadj a, T.cutCellToOrig hadj b)).filter
        (fun α ↦ s(x₁, x₂) ∈ (T.uniquePath x₁ (.inr α)).edges), g₀ α := by
    by_cases hedge : s(T.cutCellToOrig hadj a, T.cutCellToOrig hadj b) ∈
        (T.uniquePath (T.cutCellToOrig hadj a) x₁).edges
    · have hA_new_eq : (T.arrowDir (T.cutCellToOrig hadj a)
          s(T.cutCellToOrig hadj a, T.cutCellToOrig hadj b)).filter
            (fun α ↦ s(x₁, x₂) ∈ (T.uniquePath x₁ (.inr α)).edges) = T.arrowDir x₁ s(x₁, x₂) := by
        ext α; simp only [Finset.mem_filter, T.mem_arrowDir]
        refine ⟨fun h ↦ ⟨h.1.1, h.2⟩, fun ⟨hα_nz, hα_edge⟩ ↦ ⟨⟨hα_nz, ?_⟩, hα_edge⟩⟩
        rw [(T.uniquePath_to_arrow_eq_append hadj ha_not
          (T.mem_arrowDir.mpr ⟨hα_nz, hα_edge⟩)).1, SimpleGraph.Walk.edges_append]
        exact List.mem_append_left _ hedge
      have hterm_val : (T.enSplitLeft hadj).xHatVal a (.inr ()) (by simp [ha]) =
          T.pathQStar (T.uniquePath (T.cutCellToOrig hadj a) x₂) * T.pVal x₁ s(x₁, x₂) := by
        rw [(T.enSplitLeft hadj).xHatVal_eq_f_mul_pathQStar, enSplitLeft_def, cutBranch_f_inr,
          cutBranch_pathQStar, cutCellToOrig_new, mul_comm]
      have hrhs : (∑ α ∈ (T.arrowDir (T.cutCellToOrig hadj a)
          s(T.cutCellToOrig hadj a, T.cutCellToOrig hadj b)).filter
            (fun α ↦ s(x₁, x₂) ∈ (T.uniquePath x₁ (.inr α)).edges), g₀ α) =
          T.pathQStar (T.uniquePath (T.cutCellToOrig hadj a) x₂) * T.pVal x₁ s(x₁, x₂) := by
        rw [hA_new_eq, T.pVal_eq_sum_dite x₁ s(x₁, x₂), Finset.mul_sum]
        refine Finset.sum_congr rfl fun α hα ↦ ?_
        have hα_a := (Finset.mem_filter.mp (hA_new_eq ▸ hα)).1
        dsimp only [g₀]; split_ifs
        rw [T.xHatVal_eq_f_mul_pathQStar, T.xHatVal_eq_f_mul_pathQStar,
          T.pathQStar_uniquePath_of_mem_arrowDir hadj ha_not hα]; ring
      rw [hrhs]; dsimp only [g₁]; split_ifs with hmem
      · exact hterm_val
      · rw [not_not.mp fun hne0 ↦ hmem (hnew_iff.mpr ⟨hne0, hedge⟩), mul_zero]
    · have hA_new_empty : (T.arrowDir (T.cutCellToOrig hadj a)
          s(T.cutCellToOrig hadj a, T.cutCellToOrig hadj b)).filter
            (fun α ↦ s(x₁, x₂) ∈ (T.uniquePath x₁ (.inr α)).edges) = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]; intro α hα
        rw [Finset.mem_filter, T.mem_arrowDir] at hα
        obtain ⟨hp_eq, hq_walk, hdisj_list⟩ := T.uniquePath_to_arrow_eq_append hadj ha_not
          (T.mem_arrowDir.mpr ⟨hα.1.1, hα.2⟩)
        have hmem_e := hα.1.2
        rw [hp_eq, hq_walk, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
          List.mem_append, List.mem_cons] at hmem_e
        rcases hmem_e with h1 | h2' | h2'
        · exact hedge h1
        · exact hne_ab h2'
        · exact hdisj_list (T.uniquePath _ x₁).start_mem_support
            (mem_support_of_mem_edges' _ h2' (Sym2.mem_mk_left _ _))
      rw [hA_new_empty, Finset.sum_empty]; dsimp only [g₁]
      split_ifs with hm <;> [exact (hedge (hnew_iff.mp hm).2).elim; rfl]
  rw [(T.enSplitLeft hadj).pVal_eq_sum_dite a s(a, b),
    T.pVal_eq_sum_dite (T.cutCellToOrig hadj a) s(T.cutCellToOrig hadj a, T.cutCellToOrig hadj b)]
  change (∑ β ∈ (T.enSplitLeft hadj).arrowDir a s(a, b), g₁ β) =
    ∑ α ∈ T.arrowDir (T.cutCellToOrig hadj a) s(T.cutCellToOrig hadj a, T.cutCellToOrig hadj b),
      g₀ α
  rw [hsum_dir, hsum_old, hsum_new, Finset.sum_filter_add_sum_filter_not]

/-- `pVal` at `cutAnchor hadj` along the newly attached edge in `enSplitLeft` equals
`T.pVal x₁ s(x₁, x₂)`. -/
theorem pVal_enSplitLeft_anchor_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.enSplitLeft hadj).pVal (T.cutAnchor hadj) s(T.cutAnchor hadj, .inr (.inr ())) =
      T.pVal x₁ s(x₁, x₂) := by
  classical
  have hadj₁ : (T.enSplitLeft hadj).graph.Adj (T.cutAnchor hadj) (.inr (.inr ())) := by
    rw [enSplitLeft_def]; exact T.cutBranch_adj_anchor_new hadj _
  have hdir_sub : ∀ β ∈ (T.enSplitLeft hadj).arrowDir (T.cutAnchor hadj)
      s(T.cutAnchor hadj, .inr (.inr ())), β = .inr () := by
    intro β hβ; rw [(T.enSplitLeft hadj).mem_arrowDir] at hβ
    have hsupp := ((T.enSplitLeft hadj).uniquePath (T.cutAnchor hadj)
      (.inr β)).snd_mem_support_of_mem_edges hβ.2
    rcases (T.enSplitLeft hadj).eq_endpoints_of_inr_mem_support
        ((T.enSplitLeft hadj).uniquePath_isPath _ _) hsupp with h1 | h2
    · exact absurd h1 (T.cutAnchor_ne_new hadj).symm
    · exact (Sum.inr_injective h2).symm
  by_cases hp0 : T.pVal x₁ s(x₁, x₂) = 0
  · rw [(T.enSplitLeft hadj).pVal_def, hp0]
    refine Finset.sum_eq_zero fun β _ ↦ False.elim ?_
    have hmem := β.2; rw [hdir_sub β.1 hmem, (T.enSplitLeft hadj).mem_arrowDir,
      T.new_mem_nonZeroArrows_enSplitLeft_iff hadj] at hmem
    exact hmem.1 hp0
  · have hmem : (.inr () : T.CutArrow x₁ x₂ ⊕ Unit) ∈ (T.enSplitLeft hadj).arrowDir
        (T.cutAnchor hadj) s(T.cutAnchor hadj, .inr (.inr ())) := by
      rw [(T.enSplitLeft hadj).mem_arrowDir, T.new_mem_nonZeroArrows_enSplitLeft_iff hadj,
        (T.enSplitLeft hadj).uniquePath_adj hadj₁, SimpleGraph.Walk.edges_cons]
      exact ⟨hp0, List.mem_cons_self⟩
    rw [(T.enSplitLeft hadj).pVal_def, Finset.sum_eq_single ⟨.inr (), hmem⟩
      (fun β _ hne ↦ (hne (Subtype.ext (hdir_sub β.1 β.2))).elim)
      (fun hnot ↦ (hnot (Finset.mem_attach _ _)).elim),
      (T.enSplitLeft hadj).xHatVal_eq_f_mul_pathQStar, T.enSplitLeft_f_inr,
      (T.enSplitLeft hadj).uniquePath_adj hadj₁, (T.enSplitLeft hadj).pathQStar_adj hadj₁, mul_one]

/-- Edge GCD `edgeRho` is preserved on all old edges of `enSplitLeft`. -/
theorem edgeRho_enSplitLeft_of_ne_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) {a b : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)}
    (ha : a ≠ .inr (.inr ())) (hb : b ≠ .inr (.inr ()))
    (hab : (T.enSplitLeft hadj).graph.Adj a b) :
    (T.enSplitLeft hadj).edgeRho s(a, b) =
      T.edgeRho s(T.cutCellToOrig hadj a, T.cutCellToOrig hadj b) := by
  rw [edgeRho_mk, edgeRho_mk, T.pVal_enSplitLeft_of_ne_new hadj ha hb hab,
    Sym2.eq_swap (a := a), T.pVal_enSplitLeft_of_ne_new hadj hb ha hab.symm,
    Sym2.eq_swap (a := T.cutCellToOrig hadj b)]

/-- Edge GCD `edgeRho` of the newly attached edge in `enSplitLeft` equals `T.edgeRho s(x₁, x₂)`. -/
theorem edgeRho_enSplitLeft_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.enSplitLeft hadj).edgeRho s(T.cutAnchor hadj, .inr (.inr ())) = T.edgeRho s(x₁, x₂) := by
  rw [edgeRho_mk, edgeRho_mk, T.pVal_enSplitLeft_anchor_new hadj,
    Sym2.eq_swap (a := T.cutAnchor hadj), enSplitLeft_def, T.cutBranch_pVal_new hadj, Sym2.eq_swap]

private theorem exists_cutCellToOrig_of_adj_old' (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) {a : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)}
    (ha : a ≠ .inr (.inr ())) {z : V ⊕ A} (hz : T.graph.Adj (T.cutCellToOrig hadj a) z) :
    ∃ c, T.cutCellToOrig hadj c = z := by
  by_cases hnot : s(x₁, x₂) ∉ (T.uniquePath x₁ z).edges
  · exact ⟨T.liftCutCell z hnot, T.cutCellToOrig_liftCutCell hadj hnot⟩
  · rw [not_not] at hnot
    have ha_not := T.notMem_edges_cutCellToOrig hadj ha
    have hz_eq : z = x₂ := by
      rcases T.adj_uniquePath_dichotomy hz x₁ with ⟨hwalk, _, _, _⟩ | ⟨hwalk, _, _, _⟩
      · have hmem : z ∈ (T.uniquePath x₁ (T.cutCellToOrig hadj a)).support := by
          rw [← T.uniquePath_reverse _ x₁, hwalk, SimpleGraph.Walk.support_reverse,
            List.mem_reverse, SimpleGraph.Walk.support_cons]
          exact List.mem_cons_of_mem _ (T.uniquePath z x₁).start_mem_support
        exfalso; apply ha_not
        rw [← T.uniquePath_append_of_mem_support hmem, SimpleGraph.Walk.edges_append]
        exact List.mem_append_left _ hnot
      · have hrev := congrArg SimpleGraph.Walk.reverse hwalk
        simp only [T.uniquePath_reverse, SimpleGraph.Walk.reverse_cons] at hrev
        rw [hrev, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
          SimpleGraph.Walk.edges_nil, List.mem_append, List.mem_singleton] at hnot
        rcases hnot with h1 | heq
        · exact (ha_not h1).elim
        · rcases Sym2.eq_iff.mp heq with ⟨_, rfl⟩ | ⟨_, hax₂⟩
          · rfl
          · rw [← hax₂] at ha_not; exact (ha_not (T.mem_edges_adj_self' hadj)).elim
    exact ⟨.inr (.inr ()), (T.cutCellToOrig_new hadj).trans hz_eq.symm⟩

private theorem cutAnchor_inl_orig_eq (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) {v : T.CutVert x₁ x₂}
    (hadj₁ : (T.enSplitLeft hadj).graph.Adj (.inl v) (.inr (.inr ()))) :
    (.inl v : T.CutVert x₁ x₂ ⊕ (T.CutArrow x₁ x₂ ⊕ Unit)) = T.cutAnchor hadj ∧
      x₁ = .inl v.1 := by
  rw [enSplitLeft_def] at hadj₁
  have hanchor := (T.cutBranch_adj_new_right_iff hadj _ (.inl v)).mp hadj₁
  exact ⟨hanchor, (T.cutCellToOrig_cutAnchor hadj).symm.trans
    ((congrArg (T.cutCellToOrig hadj) hanchor.symm).trans (T.cutCellToOrig_inl hadj v))⟩

/-- Vertex GCD `vertRho` is preserved for every vertex `v : T.CutVert x₁ x₂` in `enSplitLeft`. -/
theorem vertRho_enSplitLeft (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (v : T.CutVert x₁ x₂) :
    (T.enSplitLeft hadj).vertRho v = T.vertRho v.1 := by
  classical
  refine Nat.dvd_antisymm ?_ ?_
  · rw [T.vertRho_def]; refine Finset.dvd_gcd fun e he ↦ ?_
    rw [T.mem_incidentEdges] at he
    let z := Sym2.Mem.other he.2
    have he_eq : e = s(.inl v.1, z) := (Sym2.other_spec he.2).symm
    have hadj_vz : T.graph.Adj (.inl v.1) z := T.graph.mem_edgeSet.mp (he_eq ▸ he.1)
    obtain ⟨b, hb⟩ := T.exists_cutCellToOrig_of_adj_old' hadj (a := .inl v) (by simp) hadj_vz
    have hadj₁ : (T.enSplitLeft hadj).graph.Adj (.inl v) b := by
      rw [enSplitLeft_def, cutBranch_adj_iff, cutCellToOrig_inl, hb]; exact hadj_vz
    have he' : s(.inl v, b) ∈ (T.enSplitLeft hadj).incidentEdges (.inl v) :=
      (T.enSplitLeft hadj).mem_incidentEdges.mpr
        ⟨(T.enSplitLeft hadj).graph.mem_edgeSet.mpr hadj₁, Sym2.mem_mk_left _ _⟩
    have hdvd : (T.enSplitLeft hadj).vertRho v ∣ (T.enSplitLeft hadj).edgeRho s(.inl v, b) := by
      rw [(T.enSplitLeft hadj).vertRho_def]; exact Finset.gcd_dvd he'
    by_cases hbnew : b = .inr (.inr ())
    · obtain ⟨hanchor, hx₁⟩ := T.cutAnchor_inl_orig_eq hadj (hbnew ▸ hadj₁)
      have hz : z = x₂ := hb.symm.trans (by rw [hbnew, T.cutCellToOrig_new])
      have he_sx : s(x₁, x₂) = e :=
        ((congrArg (s(·, x₂)) hx₁).trans (congrArg (s(.inl v.1, ·)) hz.symm)).trans he_eq.symm
      rw [hbnew, hanchor, T.edgeRho_enSplitLeft_new hadj] at hdvd
      exact (congrArg (fun t ↦ (T.enSplitLeft hadj).vertRho v ∣ T.edgeRho t) he_sx).mp hdvd
    · rw [T.edgeRho_enSplitLeft_of_ne_new hadj (by simp) hbnew hadj₁,
        T.cutCellToOrig_inl, hb, ← he_eq] at hdvd; exact hdvd
  · rw [(T.enSplitLeft hadj).vertRho_def]; refine Finset.dvd_gcd fun e' he' ↦ ?_
    rw [(T.enSplitLeft hadj).mem_incidentEdges] at he'
    let b := Sym2.Mem.other he'.2
    have he'_eq : e' = s(.inl v, b) := (Sym2.other_spec he'.2).symm
    have hadj₁ : (T.enSplitLeft hadj).graph.Adj (.inl v) b :=
      (T.enSplitLeft hadj).graph.mem_edgeSet.mp (he'_eq ▸ he'.1)
    have hadj_orig : T.graph.Adj (.inl v.1) (T.cutCellToOrig hadj b) := by
      have h' := hadj₁; rw [enSplitLeft_def, cutBranch_adj_iff, cutCellToOrig_inl] at h'; exact h'
    have he_orig : s(.inl v.1, T.cutCellToOrig hadj b) ∈ T.incidentEdges (.inl v.1) :=
      T.mem_incidentEdges.mpr ⟨T.graph.mem_edgeSet.mpr hadj_orig, Sym2.mem_mk_left _ _⟩
    have hdvd : T.vertRho v.1 ∣ T.edgeRho s(.inl v.1, T.cutCellToOrig hadj b) := by
      rw [T.vertRho_def]; exact Finset.gcd_dvd he_orig
    by_cases hbnew : b = .inr (.inr ())
    · obtain ⟨hanchor, hx₁⟩ := T.cutAnchor_inl_orig_eq hadj (hbnew ▸ hadj₁)
      rw [he'_eq, hbnew, hanchor, T.edgeRho_enSplitLeft_new hadj]
      rw [hbnew, T.cutCellToOrig_new] at hdvd
      exact (congrArg (fun t ↦ T.vertRho v.1 ∣ T.edgeRho (s(t, x₂))) hx₁.symm).mp hdvd
    · rw [he'_eq, T.edgeRho_enSplitLeft_of_ne_new hadj (by simp) hbnew hadj₁,
        T.cutCellToOrig_inl]
      exact hdvd

/-- Symmetric `pVal` preservation on `enSplitRight`. -/
theorem pVal_enSplitRight_of_ne_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) {a b : T.CutVert x₂ x₁ ⊕ (T.CutArrow x₂ x₁ ⊕ Unit)}
    (ha : a ≠ .inr (.inr ())) (hb : b ≠ .inr (.inr ()))
    (hab : (T.enSplitRight hadj).graph.Adj a b) :
    (T.enSplitRight hadj).pVal a s(a, b) = T.pVal (T.cutCellToOrig hadj.symm a)
      s(T.cutCellToOrig hadj.symm a, T.cutCellToOrig hadj.symm b) := by
  rw [T.enSplitRight_eq_enSplitLeft_symm hadj]
  exact T.pVal_enSplitLeft_of_ne_new hadj.symm ha hb
    (by rwa [← T.enSplitRight_eq_enSplitLeft_symm hadj])

/-- Symmetric `pVal` identity at `cutAnchor hadj.symm` on `enSplitRight`. -/
theorem pVal_enSplitRight_anchor_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.enSplitRight hadj).pVal (T.cutAnchor hadj.symm) s(T.cutAnchor hadj.symm, .inr (.inr ())) =
      T.pVal x₂ s(x₁, x₂) := by
  rw [T.enSplitRight_eq_enSplitLeft_symm hadj, T.pVal_enSplitLeft_anchor_new hadj.symm,
    Sym2.eq_swap]

/-- Symmetric `edgeRho` preservation on `enSplitRight`. -/
theorem edgeRho_enSplitRight_of_ne_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) {a b : T.CutVert x₂ x₁ ⊕ (T.CutArrow x₂ x₁ ⊕ Unit)}
    (ha : a ≠ .inr (.inr ())) (hb : b ≠ .inr (.inr ()))
    (hab : (T.enSplitRight hadj).graph.Adj a b) :
    (T.enSplitRight hadj).edgeRho s(a, b) =
      T.edgeRho s(T.cutCellToOrig hadj.symm a, T.cutCellToOrig hadj.symm b) := by
  rw [T.enSplitRight_eq_enSplitLeft_symm hadj]
  exact T.edgeRho_enSplitLeft_of_ne_new hadj.symm ha hb
    (by rwa [← T.enSplitRight_eq_enSplitLeft_symm hadj])

/-- Symmetric `edgeRho` identity for the new edge in `enSplitRight`. -/
theorem edgeRho_enSplitRight_new (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) :
    (T.enSplitRight hadj).edgeRho s(T.cutAnchor hadj.symm, .inr (.inr ())) =
      T.edgeRho s(x₁, x₂) := by
  rw [T.enSplitRight_eq_enSplitLeft_symm hadj, T.edgeRho_enSplitLeft_new hadj.symm, Sym2.eq_swap]

/-- Symmetric `vertRho` preservation on `enSplitRight`. -/
theorem vertRho_enSplitRight (T : DecoratedTree V A) {x₁ x₂ : V ⊕ A}
    (hadj : T.graph.Adj x₁ x₂) (v : T.CutVert x₂ x₁) :
    (T.enSplitRight hadj).vertRho v = T.vertRho v.1 := by
  rw [T.enSplitRight_eq_enSplitLeft_symm hadj]; exact T.vertRho_enSplitLeft hadj.symm v

private theorem mem_posReachVerts_iff_cutVert (T : DecoratedTree V A)
    (h : T.IsWeaklyPositive) {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) (w : V) :
    w ∈ T.posReachVerts v₂ s(.inl v₁, .inl v₂) ↔
      s(.inl v₁, .inl v₂) ∉ (T.uniquePath (.inl v₁) (.inl w)).edges := by
  rw [T.mem_posReachVerts, h.posMultVerts_eq_univ]; simp only [Finset.mem_univ, true_and]
  rw [Sym2.eq_swap, ← T.notMem_edges_uniquePath_symm_iff hadj.symm]; simp [Sym2.eq_swap]

/-- Lemma 5.15(a) (left branch): for a weakly positive tree `T` and an edge `{v₁, v₂}`,
$\omega(\mathcal{T}_1) = c(v_2, e)$. -/
theorem omega_enSplitLeft (T : DecoratedTree V A) (h : T.IsWeaklyPositive) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    (T.enSplitLeft hadj).omega = T.dirRho v₂ s(.inl v₁, .inl v₂) := by
  classical
  rw [(h.enSplitLeft hadj).omega_eq_gcd_vertRho, T.dirRho_def]
  refine Nat.dvd_antisymm ?_ ?_
  · refine Finset.dvd_gcd fun w hw ↦ ?_
    have hw_not := (T.mem_posReachVerts_iff_cutVert h hadj w).mp hw
    have hdvd : (Finset.univ.gcd (T.enSplitLeft hadj).vertRho) ∣
        (T.enSplitLeft hadj).vertRho ⟨w, hw_not⟩ := Finset.gcd_dvd (Finset.mem_univ _)
    rwa [T.vertRho_enSplitLeft hadj ⟨w, hw_not⟩] at hdvd
  · refine Finset.dvd_gcd fun v _ ↦ ?_
    rw [T.vertRho_enSplitLeft hadj v]
    exact Finset.gcd_dvd ((T.mem_posReachVerts_iff_cutVert h hadj v.1).mpr v.2)

/-- Lemma 5.15(a) (right branch): for a weakly positive tree `T` and an edge `{v₁, v₂}`,
$\omega(\mathcal{T}_2) = c(v_1, e)$. -/
theorem omega_enSplitRight (T : DecoratedTree V A) (h : T.IsWeaklyPositive) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    (T.enSplitRight hadj).omega = T.dirRho v₁ s(.inl v₁, .inl v₂) := by
  rw [T.enSplitRight_eq_enSplitLeft_symm hadj, T.omega_enSplitLeft h hadj.symm, Sym2.eq_swap]

/-- Lemma 5.15(a) (GCD identity): $\gcd(\omega(\mathcal{T}_1), \omega(\mathcal{T}_2)) =
\omega(\mathcal{T})$. -/
theorem gcd_omega_enSplit (T : DecoratedTree V A) (h : T.IsWeaklyPositive) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    Nat.gcd (T.enSplitLeft hadj).omega (T.enSplitRight hadj).omega = T.omega := by
  classical
  have h₁ := h.enSplitLeft hadj; have h₂ := h.enSplitRight hadj
  rw [h.omega_eq_gcd_vertRho, h₁.omega_eq_gcd_vertRho, h₂.omega_eq_gcd_vertRho]
  refine Nat.dvd_antisymm ?_ ?_
  · refine Finset.dvd_gcd fun v _ ↦ ?_
    by_cases hv : s(.inl v₁, .inl v₂) ∉ (T.uniquePath (.inl v₁) (.inl v)).edges
    · have h1 : (Finset.univ.gcd (T.enSplitLeft hadj).vertRho) ∣
          (T.enSplitLeft hadj).vertRho ⟨v, hv⟩ := Finset.gcd_dvd (Finset.mem_univ _)
      rw [T.vertRho_enSplitLeft hadj ⟨v, hv⟩] at h1; exact (Nat.gcd_dvd_left _ _).trans h1
    · have hv₂ : s(.inl v₂, .inl v₁) ∉ (T.uniquePath (.inl v₂) (.inl v)).edges := by
        rw [T.notMem_edges_uniquePath_symm_iff hadj]; exact not_not.mp hv
      have h2 : (Finset.univ.gcd (T.enSplitRight hadj).vertRho) ∣
          (T.enSplitRight hadj).vertRho ⟨v, hv₂⟩ := Finset.gcd_dvd (Finset.mem_univ _)
      rw [T.vertRho_enSplitRight hadj ⟨v, hv₂⟩] at h2; exact (Nat.gcd_dvd_right _ _).trans h2
  · refine Nat.dvd_gcd (Finset.dvd_gcd fun v _ ↦ ?_) (Finset.dvd_gcd fun v _ ↦ ?_)
    · rw [T.vertRho_enSplitLeft hadj v]; exact Finset.gcd_dvd (Finset.mem_univ v.1)
    · rw [T.vertRho_enSplitRight hadj v]; exact Finset.gcd_dvd (Finset.mem_univ v.1)

/-- Cyclotomic quotient formula for $W(\mathcal{T}, e)$:
`(F(ω(T)) * F(ρ_e)) / (F(ω(T₁)) * F(ω(T₂))) = W(T, e)` in `RatFunc ℚ`. -/
theorem enSplitW_mul_omega_quotient (T : DecoratedTree V A) (h : T.IsWeaklyPositive)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    (cyclotomicBaseRat T.omega * cyclotomicBaseRat (T.edgeRho s(.inl v₁, .inl v₂))) /
        (cyclotomicBaseRat (T.enSplitLeft hadj).omega *
          cyclotomicBaseRat (T.enSplitRight hadj).omega) =
      T.enSplitWRat s(.inl v₁, .inl v₂) := by
  classical
  have h₁ := h.enSplitLeft hadj; have h₂ := h.enSplitRight hadj
  have hω₁ : 0 < (T.enSplitLeft hadj).omega := h₁.one_le_omega
  have hω₂ : 0 < (T.enSplitRight hadj).omega := h₂.one_le_omega
  have he_pos : 0 < T.edgeRho s(.inl v₁, .inl v₂) :=
    T.edgeRho_pos_of_mem_posMultVerts (h.posMultVerts_eq_univ ▸ Finset.mem_univ v₁)
      (T.graph.mem_edgeSet.mpr hadj) (Sym2.mem_mk_left _ _)
  have he_mem : s(.inl v₁, .inl v₂) ∈ T.posMultEdges :=
    T.mem_posMultEdges_inl.mpr ⟨hadj, h.posMultVerts_eq_univ ▸ Finset.mem_univ v₁,
      h.posMultVerts_eq_univ ▸ Finset.mem_univ v₂⟩
  have hc_dvd := T.dirRho_dvd_vertRho_of_mem_posMultEdges he_mem
  have hdvd₁ : (T.enSplitLeft hadj).omega ∣ T.edgeRho s(.inl v₁, .inl v₂) := by
    rw [T.omega_enSplitLeft h hadj]
    exact hc_dvd.2.trans (T.vertRho_dvd_edgeRho (T.graph.mem_edgeSet.mpr hadj)
      (Sym2.mem_mk_left (Sum.inl v₁) (Sum.inl v₂)))
  have hdvd₂ : (T.enSplitRight hadj).omega ∣ T.edgeRho s(.inl v₁, .inl v₂) := by
    rw [T.omega_enSplitRight h hadj]
    exact hc_dvd.1.trans (T.vertRho_dvd_edgeRho (T.graph.mem_edgeSet.mpr hadj)
      (Sym2.mem_mk_right (Sum.inl v₁) (Sum.inl v₂)))
  let U := (T.enSplitLeft hadj).omega.divisors ∪ (T.enSplitRight hadj).omega.divisors
  have hU_sub : U ⊆ (T.edgeRho s(.inl v₁, .inl v₂)).divisors := by
    intro s hs; dsimp only [U] at hs; simp only [Finset.mem_union, Nat.mem_divisors] at hs ⊢
    rcases hs with ⟨hs₁, _⟩ | ⟨hs₂, _⟩
    · exact ⟨hs₁.trans hdvd₁, he_pos.ne'⟩
    · exact ⟨hs₂.trans hdvd₂, he_pos.ne'⟩
  have hdiff : (T.edgeRho s(.inl v₁, .inl v₂)).divisors \ U =
      T.enSplitWSet s(.inl v₁, .inl v₂) := by
    ext s; rw [Finset.mem_sdiff, T.enSplitWSet_mk, Finset.mem_filter]; dsimp only [U]
    rw [Finset.mem_union, Nat.mem_divisors, Nat.mem_divisors, Nat.mem_divisors,
      T.omega_enSplitLeft h hadj, T.omega_enSplitRight h hadj]
    have hp := T.dirRho_pos_of_mem_posMultEdges he_mem
    simp only [he_pos.ne', hp.1.ne', hp.2.ne', ne_eq, not_false_eq_true, and_true, not_or]; tauto
  have hpoly_lcm := cyclotomicBase_lcm_identity hω₁ hω₂
  rw [T.gcd_omega_enSplit h hadj] at hpoly_lcm
  have hpoly_e : cyclotomicBase (T.edgeRho s(.inl v₁, .inl v₂)) =
      (∏ s ∈ U, Polynomial.cyclotomic s ℚ) * T.enSplitW s(.inl v₁, .inl v₂) := by
    rw [cyclotomicBase_eq_prod_cyclotomic he_pos, ← Finset.prod_sdiff hU_sub, hdiff,
      ← T.enSplitW_def, mul_comm]
  have hrat_lcm : cyclotomicBaseRat (T.enSplitLeft hadj).omega *
      cyclotomicBaseRat (T.enSplitRight hadj).omega =
      cyclotomicBaseRat T.omega *
        algebraMap ℚ[X] (RatFunc ℚ) (∏ s ∈ U, Polynomial.cyclotomic s ℚ) := by
    simpa only [map_mul, ← cyclotomicBaseRat_def] using
      congrArg (algebraMap ℚ[X] (RatFunc ℚ)) hpoly_lcm
  have hrat_e : cyclotomicBaseRat (T.edgeRho s(.inl v₁, .inl v₂)) =
      algebraMap ℚ[X] (RatFunc ℚ) (∏ s ∈ U, Polynomial.cyclotomic s ℚ) *
        T.enSplitWRat s(.inl v₁, .inl v₂) := by
    simpa only [map_mul, ← cyclotomicBaseRat_def, ← T.enSplitWRat_def] using
      congrArg (algebraMap ℚ[X] (RatFunc ℚ)) hpoly_e
  rw [div_eq_iff (mul_ne_zero (cyclotomicBaseRat_ne_zero hω₁) (cyclotomicBaseRat_ne_zero hω₂)),
    hrat_e, ← mul_assoc, ← hrat_lcm]
  ring

private theorem mem_vertEdges_enSplitLeft_of_mem_vertEdges {T : DecoratedTree V A}
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂))
    {e' : Sym2 (T.CutVert (.inl v₁) (.inl v₂) ⊕ (T.CutArrow (.inl v₁) (.inl v₂) ⊕ Unit))}
    (he' : e' ∈ (T.enSplitLeft hadj).vertEdges) :
    e'.map (T.cutCellToOrig hadj) ∈ T.vertEdges := by
  rw [(T.enSplitLeft hadj).mem_vertEdges] at he'
  induction e' using Sym2.ind with | _ a b =>
  obtain ⟨va, ha⟩ := he'.2 a (Sym2.mem_mk_left a b)
  obtain ⟨vb, hb⟩ := he'.2 b (Sym2.mem_mk_right a b)
  subst ha hb; rw [Sym2.map_mk, T.cutCellToOrig_inl, T.cutCellToOrig_inl, T.mem_vertEdges_inl]
  have h := (T.enSplitLeft hadj).graph.mem_edgeSet.mp he'.1
  rwa [enSplitLeft_def, cutBranch_adj_iff, cutCellToOrig_inl, cutCellToOrig_inl] at h

private theorem adj_same_side_of_ne (T : DecoratedTree V A) {x₁ x₂ a b : V ⊕ A}
    (ha : s(x₁, x₂) ∉ (T.uniquePath x₁ a).edges) (hab : T.graph.Adj a b)
    (hne : s(a, b) ≠ s(x₁, x₂)) :
    s(x₁, x₂) ∉ (T.uniquePath x₁ b).edges := by
  intro hbm
  rcases T.adj_uniquePath_dichotomy hab x₁ with ⟨hwalk, _, _, _⟩ | ⟨hwalk, _, _, _⟩
  · have hrev := congrArg SimpleGraph.Walk.reverse hwalk
    simp only [T.uniquePath_reverse, SimpleGraph.Walk.reverse_cons] at hrev
    rw [hrev, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, List.mem_append, List.mem_singleton] at ha
    exact ha (Or.inl hbm)
  · have hrev := congrArg SimpleGraph.Walk.reverse hwalk
    simp only [T.uniquePath_reverse, SimpleGraph.Walk.reverse_cons] at hrev
    rw [hrev, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_cons,
      SimpleGraph.Walk.edges_nil, List.mem_append, List.mem_singleton] at hbm
    rcases hbm with h1 | h2
    · exact ha h1
    · exact hne h2.symm

private theorem vertEdges_partition (T : DecoratedTree V A) [DecidableEq (V ⊕ A)] {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    let E₁ := (T.enSplitLeft hadj).vertEdges.image (Sym2.map (T.cutCellToOrig hadj))
    let E₂ := (T.enSplitRight hadj).vertEdges.image (Sym2.map (T.cutCellToOrig hadj.symm))
    T.vertEdges = insert s(.inl v₁, .inl v₂) (E₁ ∪ E₂) ∧
      s(.inl v₁, .inl v₂) ∉ E₁ ∪ E₂ ∧ Disjoint E₁ E₂ := by
  intro E₁ E₂
  have hnot₁ : s(.inl v₁, .inl v₂) ∉ E₁ := by
    rw [Finset.mem_image]; rintro ⟨e', he', heq⟩
    rw [(T.enSplitLeft hadj).mem_vertEdges] at he'
    obtain ⟨c, hc, hce⟩ := Sym2.mem_map.mp (heq ▸ Sym2.mem_mk_right _ _)
    obtain ⟨vc, rfl⟩ := he'.2 c hc
    have hvc : vc.1 = v₂ := by simpa [T.cutCellToOrig_inl] using hce
    have hv := vc.2; rw [hvc] at hv; exact hv (T.mem_edges_adj_self' hadj)
  have hnot₂ : s(.inl v₁, .inl v₂) ∉ E₂ := by
    rw [Finset.mem_image]; rintro ⟨e', he', heq⟩
    rw [(T.enSplitRight hadj).mem_vertEdges] at he'
    obtain ⟨c, hc, hce⟩ := Sym2.mem_map.mp (heq ▸ Sym2.mem_mk_left _ _)
    obtain ⟨vc, rfl⟩ := he'.2 c hc
    have hvc : vc.1 = v₁ := by simpa [T.cutCellToOrig_inl] using hce
    have hv := vc.2; rw [hvc] at hv; exact hv (T.mem_edges_adj_self' hadj.symm)
  have hdisj : Disjoint E₁ E₂ := by
    rw [Finset.disjoint_left]; intro e he₁ he₂
    rcases Finset.mem_image.mp he₁ with ⟨e₁, he₁', rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨e₂, he₂', heq⟩
    rw [(T.enSplitLeft hadj).mem_vertEdges] at he₁'
    rw [(T.enSplitRight hadj).mem_vertEdges] at he₂'
    have hfst := Sym2.out_fst_mem e₁
    obtain ⟨u₁, hu₁⟩ := he₁'.2 e₁.out.1 hfst
    have hmem₂ : (.inl u₁.1 : V ⊕ A) ∈ e₂.map (T.cutCellToOrig hadj.symm) := by
      rw [heq]; exact Sym2.mem_map.mpr ⟨e₁.out.1, hfst, by rw [hu₁]; rfl⟩
    obtain ⟨c, hc, hce⟩ := Sym2.mem_map.mp hmem₂
    obtain ⟨u₂, rfl⟩ := he₂'.2 c hc
    have hu : u₂.1 = u₁.1 := by simpa [T.cutCellToOrig_inl] using hce
    have hv₂ := u₂.2; rw [hu, T.notMem_edges_uniquePath_symm_iff hadj] at hv₂
    exact u₁.2 hv₂
  refine ⟨?_, fun h ↦ (Finset.mem_union.mp h).elim hnot₁ hnot₂, hdisj⟩
  ext e; rw [Finset.mem_insert, Finset.mem_union]
  constructor
  · intro he
    by_cases heq : e = s(.inl v₁, .inl v₂)
    · exact Or.inl heq
    · right; rw [T.mem_vertEdges] at he; induction e using Sym2.ind with | _ x y =>
      obtain ⟨a, rfl⟩ := he.2 x (Sym2.mem_mk_left x y)
      obtain ⟨b, rfl⟩ := he.2 y (Sym2.mem_mk_right _ y)
      have hab : T.graph.Adj (.inl a) (.inl b) := he.1
      by_cases ha : s(.inl v₁, .inl v₂) ∉ (T.uniquePath (.inl v₁) (.inl a)).edges
      · have hb := T.adj_same_side_of_ne ha hab heq
        let a' : T.CutVert (.inl v₁) (.inl v₂) := ⟨a, ha⟩
        let b' : T.CutVert (.inl v₁) (.inl v₂) := ⟨b, hb⟩
        left; refine Finset.mem_image.mpr ⟨s(.inl a', .inl b'), ?_, rfl⟩
        rw [(T.enSplitLeft hadj).mem_vertEdges_inl, enSplitLeft_def, cutBranch_adj_iff,
          cutCellToOrig_inl, cutCellToOrig_inl]; exact hab
      · have ha₂ : s(.inl v₂, .inl v₁) ∉ (T.uniquePath (.inl v₂) (.inl a)).edges := by
          rw [T.notMem_edges_uniquePath_symm_iff hadj]; exact not_not.mp ha
        have hb₂ := T.adj_same_side_of_ne ha₂ hab (fun h ↦ heq (h.trans Sym2.eq_swap))
        let a' : T.CutVert (.inl v₂) (.inl v₁) := ⟨a, ha₂⟩
        let b' : T.CutVert (.inl v₂) (.inl v₁) := ⟨b, hb₂⟩
        right; refine Finset.mem_image.mpr ⟨s(.inl a', .inl b'), ?_, rfl⟩
        rw [T.enSplitRight_eq_enSplitLeft_symm hadj, (T.enSplitLeft hadj.symm).mem_vertEdges_inl,
          enSplitLeft_def, cutBranch_adj_iff, cutCellToOrig_inl, cutCellToOrig_inl]; exact hab
  · rintro (rfl | (h1 | h2))
    · exact T.mem_vertEdges_inl.mpr hadj
    · rcases Finset.mem_image.mp h1 with ⟨e', he', rfl⟩
      exact mem_vertEdges_enSplitLeft_of_mem_vertEdges hadj he'
    · rcases Finset.mem_image.mp h2 with ⟨e', he', rfl⟩
      rw [T.enSplitRight_eq_enSplitLeft_symm hadj] at he'
      exact mem_vertEdges_enSplitLeft_of_mem_vertEdges hadj.symm he'

private theorem prod_vertRho_partition (T : DecoratedTree V A) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    (∏ v : V, ((RatFunc.X : RatFunc ℚ) ^ T.vertRho v - 1)) =
      (∏ v : T.CutVert (.inl v₁) (.inl v₂),
        ((RatFunc.X : RatFunc ℚ) ^ (T.enSplitLeft hadj).vertRho v - 1)) *
      (∏ v : T.CutVert (.inl v₂) (.inl v₁),
        ((RatFunc.X : RatFunc ℚ) ^ (T.enSplitRight hadj).vertRho v - 1)) := by
  classical
  let P₁ := (Finset.univ : Finset V).filter
    fun v ↦ s(.inl v₁, .inl v₂) ∉ (T.uniquePath (.inl v₁) (.inl v)).edges
  let P₂ := (Finset.univ : Finset V).filter
    fun v ↦ s(.inl v₂, .inl v₁) ∉ (T.uniquePath (.inl v₂) (.inl v)).edges
  have hunion : (Finset.univ : Finset V) = P₁ ∪ P₂ := by
    ext v; simp only [P₁, P₂, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and,
      T.notMem_edges_uniquePath_symm_iff hadj.symm, Sym2.eq_swap, true_iff]; tauto
  have hdisj : Disjoint P₁ P₂ := Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
    simp only [P₁, P₂, Finset.mem_filter, Finset.mem_univ, true_and,
      T.notMem_edges_uniquePath_symm_iff hadj.symm, Sym2.eq_swap] at hv₁ hv₂; exact hv₂ hv₁
  rw [hunion, Finset.prod_union hdisj]; congr 1
  · exact (Finset.prod_bij (fun (v : T.CutVert (.inl v₁) (.inl v₂)) _ ↦ v.1)
      (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
      (fun v _ ↦ by rw [T.vertRho_enSplitLeft hadj v])).symm
  · exact (Finset.prod_bij (fun (v : T.CutVert (.inl v₂) (.inl v₁)) _ ↦ v.1)
      (fun v _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun v hv ↦ ⟨⟨v, (Finset.mem_filter.mp hv).2⟩, Finset.mem_univ _, rfl⟩)
      (fun v _ ↦ by rw [T.vertRho_enSplitRight hadj v])).symm

private theorem prod_vertEdges_enSplitLeft (T : DecoratedTree V A) [DecidableEq (V ⊕ A)]
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    (∏ e ∈ (T.enSplitLeft hadj).vertEdges.image (Sym2.map (T.cutCellToOrig hadj)),
      ((RatFunc.X : RatFunc ℚ) ^ T.edgeRho e - 1)) =
      ∏ e' ∈ (T.enSplitLeft hadj).vertEdges,
        ((RatFunc.X : RatFunc ℚ) ^ (T.enSplitLeft hadj).edgeRho e' - 1) := by
  rw [Finset.prod_image (fun a _ b _ hab ↦ T.sym2_map_cutCellToOrig_injective hadj hab)]
  refine Finset.prod_congr rfl fun e' he' ↦ ?_
  rw [(T.enSplitLeft hadj).mem_vertEdges] at he'
  induction e' using Sym2.ind with | _ a b =>
  obtain ⟨va, ha⟩ := he'.2 a (Sym2.mem_mk_left a b)
  obtain ⟨vb, hb⟩ := he'.2 b (Sym2.mem_mk_right a b)
  subst ha hb
  rw [Sym2.map_mk, T.cutCellToOrig_inl, T.cutCellToOrig_inl,
    T.edgeRho_enSplitLeft_of_ne_new hadj (by simp) (by simp) he'.1,
    T.cutCellToOrig_inl, T.cutCellToOrig_inl]

/-- Lemma 5.15(b): for any weakly positive decorated tree `T` and any vertex-vertex edge
$e = \{v_1, v_2\}$, $p(\mathcal{T}) = W(\mathcal{T}, e)\, p(\mathcal{T}_1)\, p(\mathcal{T}_2)$. -/
theorem pRat_enSplitEdge (T : DecoratedTree V A) (h : T.IsWeaklyPositive) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    T.pRat = T.enSplitWRat s(.inl v₁, .inl v₂) *
      (T.enSplitLeft hadj).pRat * (T.enSplitRight hadj).pRat := by
  classical
  have h₁ := h.enSplitLeft hadj; have h₂ := h.enSplitRight hadj
  have hQ₁_ne : (∏ v : T.CutVert (.inl v₁) (.inl v₂),
      ((RatFunc.X : RatFunc ℚ) ^ (T.enSplitLeft hadj).vertRho v - 1)) ≠ 0 :=
    h₁.hasPosRho.prod_vertRho_sub_one_ne_zero
  have hQ₂_ne : (∏ v : T.CutVert (.inl v₂) (.inl v₁),
      ((RatFunc.X : RatFunc ℚ) ^ (T.enSplitRight hadj).vertRho v - 1)) ≠ 0 :=
    h₂.hasPosRho.prod_vertRho_sub_one_ne_zero
  have hω₁_ne := cyclotomicBaseRat_ne_zero h₁.one_le_omega
  have hω₂_ne := cyclotomicBaseRat_ne_zero h₂.one_le_omega
  obtain ⟨hE_eq, hE_not, hE_disj⟩ := T.vertEdges_partition hadj
  have hprod_E₁ := T.prod_vertEdges_enSplitLeft hadj
  have hprod_E₂ :
      (∏ e ∈ (T.enSplitRight hadj).vertEdges.image (Sym2.map (T.cutCellToOrig hadj.symm)),
        ((RatFunc.X : RatFunc ℚ) ^ T.edgeRho e - 1)) =
        ∏ e' ∈ (T.enSplitRight hadj).vertEdges,
          ((RatFunc.X : RatFunc ℚ) ^ (T.enSplitRight hadj).edgeRho e' - 1) := by
    rw [T.enSplitRight_eq_enSplitLeft_symm hadj]; exact T.prod_vertEdges_enSplitLeft hadj.symm
  have hprod_E : (∏ e ∈ T.posMultEdges, ((RatFunc.X : RatFunc ℚ) ^ T.edgeRho e - 1)) =
      ((RatFunc.X : RatFunc ℚ) ^ T.edgeRho s(.inl v₁, .inl v₂) - 1) *
        ((∏ e' ∈ (T.enSplitLeft hadj).posMultEdges,
            ((RatFunc.X : RatFunc ℚ) ^ (T.enSplitLeft hadj).edgeRho e' - 1)) *
          (∏ e' ∈ (T.enSplitRight hadj).posMultEdges,
            ((RatFunc.X : RatFunc ℚ) ^ (T.enSplitRight hadj).edgeRho e' - 1))) := by
    rw [h.posMultEdges_eq_vertEdges, h₁.posMultEdges_eq_vertEdges, h₂.posMultEdges_eq_vertEdges,
      hE_eq, Finset.prod_insert hE_not, Finset.prod_union hE_disj, hprod_E₁, hprod_E₂]
  rw [← T.enSplitW_mul_omega_quotient h hadj, T.pRat_def, (T.enSplitLeft hadj).pRat_def,
    (T.enSplitRight hadj).pRat_def, hprod_E, T.prod_vertRho_partition hadj]
  simp only [← cyclotomicBaseRat_eq]
  field_simp [hQ₁_ne, hQ₂_ne, hω₁_ne, hω₂_ne]

/-- Lemma 5.15(a, b) specialized to positive decorated trees. -/
theorem IsPositive.omega_enSplitLeft {T : DecoratedTree V A} (h : T.IsPositive) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    (T.enSplitLeft hadj).omega = T.dirRho v₂ s(.inl v₁, .inl v₂) :=
  T.omega_enSplitLeft h.isWeaklyPositive hadj

theorem IsPositive.omega_enSplitRight {T : DecoratedTree V A} (h : T.IsPositive) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    (T.enSplitRight hadj).omega = T.dirRho v₁ s(.inl v₁, .inl v₂) :=
  T.omega_enSplitRight h.isWeaklyPositive hadj

theorem IsPositive.gcd_omega_enSplit {T : DecoratedTree V A} (h : T.IsPositive) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    Nat.gcd (T.enSplitLeft hadj).omega (T.enSplitRight hadj).omega = T.omega :=
  T.gcd_omega_enSplit h.isWeaklyPositive hadj

theorem IsPositive.enSplitW_mul_omega_quotient {T : DecoratedTree V A} (h : T.IsPositive)
    {v₁ v₂ : V} (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    (cyclotomicBaseRat T.omega * cyclotomicBaseRat (T.edgeRho s(.inl v₁, .inl v₂))) /
        (cyclotomicBaseRat (T.enSplitLeft hadj).omega *
          cyclotomicBaseRat (T.enSplitRight hadj).omega) =
      T.enSplitWRat s(.inl v₁, .inl v₂) :=
  T.enSplitW_mul_omega_quotient h.isWeaklyPositive hadj

theorem IsPositive.pRat_enSplitEdge {T : DecoratedTree V A} (h : T.IsPositive) {v₁ v₂ : V}
    (hadj : T.graph.Adj (.inl v₁) (.inl v₂)) :
    T.pRat = T.enSplitWRat s(.inl v₁, .inl v₂) *
      (T.enSplitLeft hadj).pRat * (T.enSplitRight hadj).pRat :=
  T.pRat_enSplitEdge h.isWeaklyPositive hadj

end Lemma515

end DecoratedTree

end Papers.arxiv_2409_11559
