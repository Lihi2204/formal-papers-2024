module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.DiagramQuotients

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sigma
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Ring

/-!
# Algebraic Operations on Fourier Diagrams

Formalizes the exact non-asymptotic algebraic operations on Fourier diagrams from Appendix A
(`app-fourier.tex:76-126, 180-235`) and Appendix B (`app-scalars.tex:25-39`) of Jones and Pesenti,
*"Fourier Analysis of Iterative Algorithms"* (`arXiv:2404.07881v2`).

## Main definitions

- `VectorDiagram.contractWithRoot`: contracting a vertex $v \in V(\alpha)$ with the new root in
  $\alpha^+$.
- `VectorDiagram.quotientBy`, `ScalarDiagram.quotientBy`: intersection / quotient diagram
  $\alpha_P$ obtained by contracting blocks of a vertex partition $P$ (`def:intersection-diagram`).
- `IntersectionPattern`, `MixedIntersectionPattern`, `ScalarIntersectionPattern`: sets of
  intersection patterns $\mathcal{P}(\alpha_1, \dots, \alpha_k)$ (`def:intersection-pattern`).

## Main results

- `VectorDiagram.matMul_evalVector`: $A Z_\alpha = Z_{\alpha^+} + \sum_{v \in V(\alpha)}
  Z_{\text{contract } v \text{ and } \rootpic \text{ in } \alpha^+}$ (`lem:mat-mul`).
- `VectorDiagram.matMul_evalRepeated`: $A \widetilde{Z}_\alpha = \widetilde{Z}_{\alpha^+}$.
- `VectorDiagram.evalRepeated_eq_sum_quotientBy`:
  $\widetilde{Z}_\alpha = \sum_{P \in \mathcal{P}(\alpha)} Z_{\alpha_P}$ (`lem:change-basis`).
- `prod_evalVector_eq_sum_intersectionPattern`:
  $Z_{\alpha_1} \odot \cdots \odot Z_{\alpha_k} =
  \sum_{P \in \mathcal{P}(\alpha_1, \dots, \alpha_k)} Z_{\alpha_P}$ (`lem:diagrams-product`).
- `prod_mixed_eval_eq_sum_intersectionPattern`, `prod_evalScalar_eq_sum_intersectionPattern`:
  mixed and scalar diagram product formulas (`lem:scalar-product`).
-/

public section

noncomputable section

open Finset Set
open scoped BigOperators

namespace Papers.arxiv_2404_07881

private theorem multiset_map_finset_sum {ι α β : Type*} (s : Finset ι) (f : ι → Multiset α)
    (g : α → β) : (∑ i ∈ s, f i).map g = ∑ i ∈ s, (f i).map g := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Multiset.map_add, ih]

private theorem multiset_prod_finset_sum {ι α : Type*} [CommMonoid α] (s : Finset ι)
    (f : ι → Multiset α) : (∑ i ∈ s, f i).prod = ∏ i ∈ s, (f i).prod := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, Finset.prod_insert ha, Multiset.prod_add, ih]

/-! ### Section 1: Matrix Multiplication (`lem:mat-mul`) and Repeated-Label Operations -/

namespace VectorDiagram

/-- Contracting vertex $v \in V(\alpha)$ with the new root in $\alpha^+$ (`lem:mat-mul`):
reindexes $V(\alpha)$ via `Equiv.swap 0 v` so that $v$ becomes the new root `0`, and adds the
unlabeled edge connecting $v$ (now `0`) to the old root `0` (now `Equiv.swap 0 v 0 = v`). -/
abbrev contractWithRoot (α : VectorDiagram) (v : Fin (α.numNonRoot + 1)) : VectorDiagram where
  numNonRoot := α.numNonRoot
  edges1 := s((0 : Fin (α.numNonRoot + 1)), v) ::ₘ α.edges1.map (Sym2.map (Equiv.swap 0 v))
  edges2 := α.edges2.map (Sym2.map (Equiv.swap 0 v))
  no_isolated_nonroot := by
    intro w hw
    by_cases hwv : w = v
    · refine ⟨s(0, v), Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_self _ _)), ?_⟩
      rw [hwv]; exact Sym2.mem_mk_right 0 v
    · have hu_ne : Equiv.swap (0 : Fin (α.numNonRoot + 1)) v w ≠ 0 := by
        intro h
        have h1 : w = v := by
          have := Equiv.swap_apply_self (0 : Fin (α.numNonRoot + 1)) v w
          rw [h, Equiv.swap_apply_left] at this
          exact this.symm
        exact hwv h1
      obtain ⟨e, he, hmem⟩ := α.no_isolated_nonroot (Equiv.swap 0 v w) hu_ne
      refine ⟨e.map (Equiv.swap 0 v), ?_, ?_⟩
      · rcases Multiset.mem_add.mp he with h1 | h2
        · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_cons_of_mem
            (Multiset.mem_map_of_mem _ h1)))
        · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h2))
      · exact Sym2.mem_map.mpr ⟨Equiv.swap 0 v w, hmem, Equiv.swap_apply_self 0 v w⟩

theorem contractWithRoot_numNonRoot (α : VectorDiagram) (v : Fin (α.numNonRoot + 1)) :
    (α.contractWithRoot v).numNonRoot = α.numNonRoot := rfl

theorem contractWithRoot_edges1 (α : VectorDiagram) (v : Fin (α.numNonRoot + 1)) :
    (α.contractWithRoot v).edges1 =
      s((0 : Fin (α.numNonRoot + 1)), v) ::ₘ α.edges1.map (Sym2.map (Equiv.swap 0 v)) := rfl

theorem contractWithRoot_edges2 (α : VectorDiagram) (v : Fin (α.numNonRoot + 1)) :
    (α.contractWithRoot v).edges2 = α.edges2.map (Sym2.map (Equiv.swap 0 v)) := rfl

/-- **Matrix multiplication in the vector diagram basis** (`app-fourier.tex`, Lemma `lem:mat-mul`):
for every symmetric matrix $A$, diagram $\alpha$, and coordinate $i \in [n]$,
$$(A Z_\alpha)_i = Z_{\alpha^+, i} + \sum_{v \in V(\alpha)} Z_{\alpha\text{-contract-}v, i}\,.$$ -/
theorem matMul_evalVector (α : VectorDiagram) {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j = A j i) (i : Fin n) :
    ∑ j : Fin n, A i j * α.evalVector A j =
      α.extendRoot.evalVector A i +
        ∑ v : Fin (α.numNonRoot + 1), (α.contractWithRoot v).evalVector A i := by
  classical
  have h1 : ∑ j : Fin n, A i j * α.evalVector A j =
      ∑ φ : Fin (α.numNonRoot + 1) ↪ Fin n,
        sym2Entry A s(i, φ 0) *
          ((α.edges1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
           (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod) := by
    simp only [evalVector_eq]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun φ : Fin (α.numNonRoot + 1) ↪ Fin n ↦ φ 0)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun φ hφ ↦ ?_
    have hφ0 : φ 0 = j := (Finset.mem_filter.mp hφ).2
    rw [hφ0, sym2Entry_eq_of_symm hA]
  rw [h1]
  have hsplit := (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun φ : Fin (α.numNonRoot + 1) ↪ Fin n ↦ i ∉ Set.range φ)
    (f := fun φ : Fin (α.numNonRoot + 1) ↪ Fin n ↦
      sym2Entry A s(i, φ 0) *
        ((α.edges1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
         (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod))).symm
  rw [hsplit]
  congr 1
  · symm
    simp only [evalVector_eq]
    refine Finset.sum_nbij
      (fun (ψ : Fin (α.numNonRoot + 2) ↪ Fin n) ↦
        (⟨fun u ↦ ψ u.succ, fun u v huv ↦ Fin.succ_inj.mp (ψ.injective huv)⟩ :
          Fin (α.numNonRoot + 1) ↪ Fin n))
      ?_ ?_ ?_ ?_
    · intro ψ hψ
      have hψ0 : ψ 0 = i := (Finset.mem_filter.mp hψ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      rintro ⟨u, hu⟩
      exact Fin.succ_ne_zero u (ψ.injective (hu.trans hψ0.symm))
    · intro ψ₁ hψ₁ ψ₂ hψ₂ heq
      have h1 : ψ₁ 0 = i := (Finset.mem_filter.mp hψ₁).2
      have h2 : ψ₂ 0 = i := (Finset.mem_filter.mp hψ₂).2
      ext x
      refine Fin.cases (by rw [h1, h2]) (fun u ↦ ?_) x
      have hu := congrFun (congrArg DFunLike.coe heq) u
      exact congrArg Fin.val hu
    · intro φ hφ
      have hnot : i ∉ Set.range φ := (Finset.mem_filter.mp hφ).2
      let ψ : Fin (α.numNonRoot + 2) ↪ Fin n :=
        ⟨Fin.cases i φ, by
          intro a b hab
          revert hab
          refine Fin.cases ?_ (fun u ↦ ?_) a
          · refine Fin.cases (fun _ ↦ rfl) (fun v hv ↦ ?_) b
            simp only [Fin.cases_zero, Fin.cases_succ] at hv
            exact absurd ⟨v, hv.symm⟩ hnot
          · refine Fin.cases (fun hu ↦ ?_) (fun v huv ↦ ?_) b
            · simp only [Fin.cases_zero, Fin.cases_succ] at hu
              exact absurd ⟨u, hu⟩ hnot
            · simp only [Fin.cases_succ] at huv
              exact congrArg Fin.succ (φ.injective huv)⟩
      refine ⟨ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, ?_⟩
      apply Function.Embedding.ext; intro u; rfl
    · intro ψ hψ
      have hψ0 : ψ 0 = i := (Finset.mem_filter.mp hψ).2
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.map_map]
      rw [mul_assoc]
      congr 1
      · change sym2Entry A s(ψ 0, ψ (0 : Fin (α.numNonRoot + 1)).succ) = _
        rw [hψ0]; rfl
      · congr 1
        · congr 1
          refine Multiset.map_congr rfl fun e _ ↦ ?_
          induction e using Sym2.ind with | _ a b => rfl
        · congr 1
          refine Multiset.map_congr rfl fun e _ ↦ ?_
          induction e using Sym2.ind with | _ a b => rfl
  · symm
    simp only [evalVector_eq]
    rw [Finset.sum_sigma' Finset.univ
      (fun _ : Fin (α.numNonRoot + 1) ↦
        Finset.univ.filter (fun φ : Fin (α.numNonRoot + 1) ↪ Fin n ↦ φ 0 = i))
      (fun v φ ↦
        ((α.contractWithRoot v).edges1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
        ((α.contractWithRoot v).edges2.map
          (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod)]
    refine Finset.sum_nbij
      (fun (p : Σ _ : Fin (α.numNonRoot + 1), Fin (α.numNonRoot + 1) ↪ Fin n) ↦
        (Equiv.swap (0 : Fin (α.numNonRoot + 1)) p.1).toEmbedding.trans p.2)
      ?_ ?_ ?_ ?_
    · intro p hp
      have hp0 : p.2 0 = i := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      push Not
      refine ⟨p.1, ?_⟩
      simp [hp0]
    · intro p₁ hp₁ p₂ hp₂ heq
      have h1 : p₁.2 0 = i := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₁).2).2
      have h2 : p₂.2 0 = i := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp₂).2).2
      have hv : p₁.1 = p₂.1 := by
        dsimp only at heq
        have hv1 : ((Equiv.swap 0 p₁.1).toEmbedding.trans p₁.2) p₁.1 = i := by simp [h1]
        have hv2 : ((Equiv.swap 0 p₂.1).toEmbedding.trans p₂.2) p₂.1 = i := by simp [h2]
        rw [heq] at hv1
        exact ((Equiv.swap 0 p₂.1).toEmbedding.trans p₂.2).injective (hv1.trans hv2.symm)
      rcases p₁ with ⟨v₁, ψ₁⟩; rcases p₂ with ⟨v₂, ψ₂⟩
      dsimp only at hv; subst hv
      refine Sigma.ext rfl (heq_of_eq ?_)
      ext u
      have hu := congrFun (congrArg DFunLike.coe heq) (Equiv.swap 0 v₁ u)
      simpa using congrArg Fin.val hu
    · intro φ hφ
      have hin : i ∈ Set.range φ := by
        have h := (Finset.mem_filter.mp hφ).2
        push Not at h; exact h
      obtain ⟨v, hv⟩ := hin
      let ψ : Fin (α.numNonRoot + 1) ↪ Fin n := (Equiv.swap 0 v).toEmbedding.trans φ
      refine ⟨⟨v, ψ⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ v,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [ψ, hv]⟩⟩, ?_⟩
      ext u; simp [ψ]
    · intro p hp
      have hp0 : p.2 0 = i := (Finset.mem_filter.mp (Finset.mem_sigma.mp hp).2).2
      simp only [contractWithRoot, Multiset.map_cons, Multiset.prod_cons, Multiset.map_map]
      rw [mul_assoc]
      congr 1
      · change sym2Entry A s(p.2 0, p.2 p.1) = sym2Entry A s(i, p.2 (Equiv.swap 0 p.1 0))
        rw [hp0, Equiv.swap_apply_left]
      · congr 1
        · congr 1
          refine Multiset.map_congr rfl fun e _ ↦ ?_
          induction e using Sym2.ind with | _ a b => rfl
        · congr 1
          refine Multiset.map_congr rfl fun e _ ↦ ?_
          induction e using Sym2.ind with | _ a b => rfl

/-- **Matrix multiplication in the repeated-label basis** (`app-fourier.tex:226-228`):
$A \widetilde{Z}_\alpha = \widetilde{Z}_{\alpha^+}$. -/
theorem matMul_evalRepeated (α : VectorDiagram) {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : ∀ i j, A i j = A j i) (i : Fin n) :
    ∑ j : Fin n, A i j * α.evalRepeated A j = α.extendRoot.evalRepeated A i := by
  have h1 : ∑ j : Fin n, A i j * α.evalRepeated A j =
      ∑ φ : Fin (α.numNonRoot + 1) → Fin n,
        sym2Entry A s(i, φ 0) *
          ((α.edges1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
           (α.edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod) := by
    simp only [evalRepeated_eq]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun φ : Fin (α.numNonRoot + 1) → Fin n ↦ φ 0)
      (fun _ _ ↦ Finset.mem_univ _)]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun φ hφ ↦ ?_
    have hφ0 : φ 0 = j := (Finset.mem_filter.mp hφ).2
    rw [hφ0, sym2Entry_eq_of_symm hA]
  rw [h1]
  symm
  simp only [evalRepeated_eq]
  refine Finset.sum_nbij'
    (fun (ψ : Fin (α.numNonRoot + 2) → Fin n) (u : Fin (α.numNonRoot + 1)) ↦ ψ u.succ)
    (fun (φ : Fin (α.numNonRoot + 1) → Fin n) ↦ Fin.cases i φ)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)
    (fun ψ hψ ↦ by
      have hψ0 : ψ 0 = i := (Finset.mem_filter.mp hψ).2
      funext x
      refine Fin.cases (by simp [hψ0]) (fun u ↦ by simp [Fin.cases_succ]) x)
    (fun φ _ ↦ by funext u; simp [Fin.cases_succ])
    (fun ψ hψ ↦ by
      have hψ0 : ψ 0 = i := (Finset.mem_filter.mp hψ).2
      simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.map_map]
      rw [mul_assoc]
      congr 1
      · change sym2Entry A s(ψ 0, ψ (0 : Fin (α.numNonRoot + 1)).succ) = _
        rw [hψ0]
      · congr 1
        · congr 1
          refine Multiset.map_congr rfl fun e _ ↦ ?_
          induction e using Sym2.ind with | _ a b => rfl
        · congr 1
          refine Multiset.map_congr rfl fun e _ ↦ ?_
          induction e using Sym2.ind with | _ a b => rfl)

end VectorDiagram

/-! ### Section 2: Vertex Partitions, Intersection Diagrams, and Change of Basis -/

/-- Fintype instance on `Setoid α` for any finite type `α` (using classical decidability of
relations). -/
@[instance_reducible] def fintypeSetoid (α : Type*) [Fintype α] : Fintype (Setoid α) := by
  classical
  exact Fintype.ofInjective (fun R : Setoid α ↦ fun p : α × α ↦ R.r p.1 p.2)
    fun R₁ R₂ h ↦ Setoid.ext fun a b ↦ by
      have hab := congrFun h (a, b)
      exact eq_iff_iff.mp hab

attribute [local instance] fintypeSetoid

/-- Canonical root-preserving surjection `Fin (m + 1) → Fin (c)` induced by a `Setoid` `R`, where
`c = Fintype.card (Quotient R)` (and `0 < c`). -/
def rootedQuotientMap {m : ℕ} (R : Setoid (Fin (m + 1))) :
    Fin (m + 1) →
      Fin ((@Fintype.card (Quotient R) (by classical exact inferInstance) - 1) + 1) := by
  classical
  let c := Fintype.card (Quotient R)
  have hc : 0 < c := Fintype.card_pos_iff.mpr ⟨Quotient.mk R 0⟩
  let e₀ : Quotient R ≃ Fin c := Fintype.equivFin (Quotient R)
  let e : Quotient R ≃ Fin c := e₀.trans (Equiv.swap (e₀ (Quotient.mk R 0)) ⟨0, hc⟩)
  exact fun u ↦ (finCongr (by omega : c = (c - 1) + 1)) (e (Quotient.mk R u))

theorem rootedQuotientMap_zero {m : ℕ} (R : Setoid (Fin (m + 1))) :
    rootedQuotientMap R 0 = 0 := by
  classical
  dsimp only [rootedQuotientMap]
  apply Fin.ext
  simp

theorem rootedQuotientMap_surjective {m : ℕ} (R : Setoid (Fin (m + 1))) :
    Function.Surjective (rootedQuotientMap R) := by
  classical
  dsimp only [rootedQuotientMap]
  intro y
  have h1 := (finCongr (by
    have hc : 0 < Fintype.card (Quotient R) := Fintype.card_pos_iff.mpr ⟨Quotient.mk R 0⟩
    omega : Fintype.card (Quotient R) = (Fintype.card (Quotient R) - 1) + 1)).surjective y
  obtain ⟨z, rfl⟩ := h1
  let c := Fintype.card (Quotient R)
  have hc : 0 < c := Fintype.card_pos_iff.mpr ⟨Quotient.mk R 0⟩
  let e₀ : Quotient R ≃ Fin c := Fintype.equivFin (Quotient R)
  let e : Quotient R ≃ Fin c := e₀.trans (Equiv.swap (e₀ (Quotient.mk R 0)) ⟨0, hc⟩)
  obtain ⟨q, rfl⟩ := e.surjective z
  obtain ⟨u, rfl⟩ := Quotient.exists_rep q
  exact ⟨u, rfl⟩

theorem rootedQuotientMap_eq_iff {m : ℕ} (R : Setoid (Fin (m + 1))) (u v : Fin (m + 1)) :
    rootedQuotientMap R u = rootedQuotientMap R v ↔ R.r u v := by
  classical
  dsimp only [rootedQuotientMap]
  rw [Equiv.apply_eq_iff_eq, Equiv.apply_eq_iff_eq]
  exact Quotient.eq (r := R)

/-- **Intersection / quotient vector diagram $\alpha_P$** (`app-fourier.tex`,
Definition `def:intersection-diagram`): contracts each equivalence class of `R` into a single
vertex, preserving the root and keeping all edges (with multiplicities). -/
abbrev VectorDiagram.quotientBy (α : VectorDiagram) (R : Setoid (Fin (α.numNonRoot + 1))) :
    VectorDiagram where
  numNonRoot := @Fintype.card (Quotient R) (by classical exact inferInstance) - 1
  edges1 := α.edges1.map (Sym2.map (rootedQuotientMap R))
  edges2 := α.edges2.map (Sym2.map (rootedQuotientMap R))
  no_isolated_nonroot := by
    intro w hw
    obtain ⟨u, rfl⟩ := rootedQuotientMap_surjective R w
    have hu : u ≠ 0 := by
      intro h0; subst h0; exact hw (rootedQuotientMap_zero R)
    obtain ⟨e, he, hmem⟩ := α.no_isolated_nonroot u hu
    refine ⟨e.map (rootedQuotientMap R), ?_, sym2_mem_map_of_mem hmem⟩
    rcases Multiset.mem_add.mp he with h1 | h2
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h1))
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h2))

theorem VectorDiagram.quotientBy_numNonRoot (α : VectorDiagram)
    (R : Setoid (Fin (α.numNonRoot + 1))) :
    (α.quotientBy R).numNonRoot =
      @Fintype.card (Quotient R) (by classical exact inferInstance) - 1 := rfl

theorem VectorDiagram.quotientBy_edges1 (α : VectorDiagram) (R : Setoid (Fin (α.numNonRoot + 1))) :
    (α.quotientBy R).edges1 = α.edges1.map (Sym2.map (rootedQuotientMap R)) := rfl

theorem VectorDiagram.quotientBy_edges2 (α : VectorDiagram) (R : Setoid (Fin (α.numNonRoot + 1))) :
    (α.quotientBy R).edges2 = α.edges2.map (Sym2.map (rootedQuotientMap R)) := rfl

/-- **Change of basis between repeated-label and injective diagrams** (`app-fourier.tex`,
Lemma `lem:change-basis`):
$$\widetilde{Z}_{\alpha, i} = \sum_{P \in \mathcal{P}(\alpha)} Z_{\alpha_P, i}\,.$$ -/
theorem VectorDiagram.evalRepeated_eq_sum_quotientBy (α : VectorDiagram) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    α.evalRepeated A i =
      ∑ R : Setoid (Fin (α.numNonRoot + 1)), (α.quotientBy R).evalVector A i := by
  classical
  unfold evalRepeated
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun φ : Fin (α.numNonRoot + 1) → Fin n ↦ Setoid.ker φ)
    (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.sum_congr rfl fun R _ ↦ ?_
  symm
  unfold evalVector
  refine Finset.sum_nbij
    (fun (ψ : Fin ((α.quotientBy R).numNonRoot + 1) ↪ Fin n) ↦
      fun u : Fin (α.numNonRoot + 1) ↦ ψ (rootedQuotientMap R u))
    ?_ ?_ ?_ ?_
  · intro ψ hψ
    have hψ0 : ψ 0 = i := (Finset.mem_filter.mp hψ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · dsimp only; rw [rootedQuotientMap_zero, hψ0]
    · exact Setoid.ext fun u v ↦ by
        change (ψ (rootedQuotientMap R u) = ψ (rootedQuotientMap R v)) ↔ R.r u v
        rw [ψ.injective.eq_iff, rootedQuotientMap_eq_iff]
  · intro ψ₁ _ ψ₂ _ heq
    ext w
    obtain ⟨u, rfl⟩ := rootedQuotientMap_surjective R w
    exact congrArg Fin.val (congrFun heq u)
  · intro φ hφ
    have hφ0 : φ 0 = i := (Finset.mem_filter.mp (Finset.mem_filter.mp hφ).1).2
    have hker : Setoid.ker φ = R := (Finset.mem_filter.mp hφ).2
    let liftF : Fin ((α.quotientBy R).numNonRoot + 1) → Fin n :=
      fun w ↦ φ (Classical.choose (rootedQuotientMap_surjective R w))
    have hlift : ∀ u, liftF (rootedQuotientMap R u) = φ u := by
      intro u
      have hq : rootedQuotientMap R
          (Classical.choose (rootedQuotientMap_surjective R (rootedQuotientMap R u))) =
          rootedQuotientMap R u :=
        Classical.choose_spec (rootedQuotientMap_surjective R (rootedQuotientMap R u))
      have hr : R.r (Classical.choose (rootedQuotientMap_surjective R (rootedQuotientMap R u))) u :=
        (rootedQuotientMap_eq_iff R _ _).mp hq
      have hker_iff : ∀ a b, φ a = φ b ↔ R.r a b := fun a b ↦ by rw [← hker]; rfl
      exact (hker_iff _ _).mpr hr
    let ψ : Fin ((α.quotientBy R).numNonRoot + 1) ↪ Fin n :=
      ⟨liftF, by
        intro w₁ w₂ hEq
        obtain ⟨u₁, rfl⟩ := rootedQuotientMap_surjective R w₁
        obtain ⟨u₂, rfl⟩ := rootedQuotientMap_surjective R w₂
        rw [hlift, hlift] at hEq
        have hr : R.r u₁ u₂ := by rw [← hker]; exact hEq
        exact (rootedQuotientMap_eq_iff R u₁ u₂).mpr hr⟩
    refine ⟨ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, funext hlift⟩
    change liftF 0 = i
    rw [← rootedQuotientMap_zero R, hlift, hφ0]
  · intro ψ _
    simp only [quotientBy, Multiset.map_map]
    congr 1
    · congr 1
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ a b => rfl
    · congr 1
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ a b => rfl

/-! ### Section 3: Intersection Patterns and Diagram Product Formulas -/

/-- Canonical inclusion of the $r$-th vector diagram into the vertex set of a grafted family of
$k$ vector diagrams sharing a single root `0`. -/
abbrev graftFamilyIncl {k : ℕ} (α : Fin k → VectorDiagram) (r : Fin k) :
    Fin ((α r).numNonRoot + 1) ↪ Fin ((∑ j : Fin k, (α j).numNonRoot) + 1) :=
  let eVert : (Σ j : Fin k, Fin (α j).numNonRoot) ≃ Fin (∑ j : Fin k, (α j).numNonRoot) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  ⟨Fin.cases 0 (fun u ↦ (eVert ⟨r, u⟩).succ), by
    intro a b hab
    revert hab
    refine Fin.cases ?_ (fun u ↦ ?_) a
    · refine Fin.cases (fun _ ↦ rfl) (fun v hv ↦ ?_) b
      simp only [Fin.cases_zero, Fin.cases_succ] at hv
      exact absurd hv.symm (Fin.succ_ne_zero _)
    · refine Fin.cases (fun hu ↦ ?_) (fun v huv ↦ ?_) b
      · simp only [Fin.cases_zero, Fin.cases_succ] at hu
        exact absurd hu (Fin.succ_ne_zero _)
      · simp only [Fin.cases_succ] at huv
        have hsig := eVert.injective (Fin.succ_inj.mp huv)
        exact congrArg Fin.succ (eq_of_heq (Sigma.mk.inj hsig).2)⟩

theorem graftFamilyIncl_zero {k : ℕ} (α : Fin k → VectorDiagram) (r : Fin k) :
    graftFamilyIncl α r 0 = 0 := rfl

/-- Grafting a finite family $\alpha_1, \dots, \alpha_k$ of vector diagrams at a common root `0`
(`def:intersection-pattern`). -/
abbrev VectorDiagram.graftFamily {k : ℕ} (α : Fin k → VectorDiagram) : VectorDiagram where
  numNonRoot := ∑ j : Fin k, (α j).numNonRoot
  edges1 := ∑ r : Fin k, (α r).edges1.map (Sym2.map (graftFamilyIncl α r))
  edges2 := ∑ r : Fin k, (α r).edges2.map (Sym2.map (graftFamilyIncl α r))
  no_isolated_nonroot := by
    intro v hv
    let eVert : (Σ j : Fin k, Fin (α j).numNonRoot) ≃ Fin (∑ j : Fin k, (α j).numNonRoot) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
    let p := eVert.symm (v.pred hv)
    obtain ⟨e, he, hmem⟩ := (α p.1).no_isolated_nonroot p.2.succ (Fin.succ_ne_zero p.2)
    have hinc : graftFamilyIncl α p.1 p.2.succ = v := by
      change (eVert ⟨p.1, p.2⟩).succ = v
      have hp : eVert p = v.pred hv := eVert.apply_symm_apply _
      rw [hp, Fin.succ_pred]
    refine ⟨e.map (graftFamilyIncl α p.1), ?_, Sym2.mem_map.mpr ⟨p.2.succ, hmem, hinc⟩⟩
    rcases Multiset.mem_add.mp he with h1 | h2
    · refine Multiset.mem_add.mpr (Or.inl ?_)
      have hle : (α p.1).edges1.map (Sym2.map (graftFamilyIncl α p.1)) ≤
          ∑ r : Fin k, (α r).edges1.map (Sym2.map (graftFamilyIncl α r)) :=
        Finset.single_le_sum (f := fun r ↦ (α r).edges1.map (Sym2.map (graftFamilyIncl α r)))
          (fun _ _ ↦ Multiset.zero_le _) (Finset.mem_univ p.1)
      exact Multiset.subset_of_le hle (Multiset.mem_map_of_mem _ h1)
    · refine Multiset.mem_add.mpr (Or.inr ?_)
      have hle : (α p.1).edges2.map (Sym2.map (graftFamilyIncl α p.1)) ≤
          ∑ r : Fin k, (α r).edges2.map (Sym2.map (graftFamilyIncl α r)) :=
        Finset.single_le_sum (f := fun r ↦ (α r).edges2.map (Sym2.map (graftFamilyIncl α r)))
          (fun _ _ ↦ Multiset.zero_le _) (Finset.mem_univ p.1)
      exact Multiset.subset_of_le hle (Multiset.mem_map_of_mem _ h2)

theorem VectorDiagram.graftFamily_numNonRoot {k : ℕ} (α : Fin k → VectorDiagram) :
    (VectorDiagram.graftFamily α).numNonRoot = ∑ j : Fin k, (α j).numNonRoot := rfl

theorem VectorDiagram.graftFamily_edges1 {k : ℕ} (α : Fin k → VectorDiagram) :
    (VectorDiagram.graftFamily α).edges1 =
      ∑ r : Fin k, (α r).edges1.map (Sym2.map (graftFamilyIncl α r)) := rfl

theorem VectorDiagram.graftFamily_edges2 {k : ℕ} (α : Fin k → VectorDiagram) :
    (VectorDiagram.graftFamily α).edges2 =
      ∑ r : Fin k, (α r).edges2.map (Sym2.map (graftFamilyIncl α r)) := rfl

/-- **Intersection patterns $\mathcal{P}(\alpha_1, \dots, \alpha_k)$** (`app-fourier.tex`,
Definition `def:intersection-pattern`): partitions $P$ of $V(\text{graft}(\alpha_1, \dots,
\alpha_k))$ such that no two distinct vertices from the same $\alpha_r$ lie in the same block. -/
abbrev IntersectionPattern {k : ℕ} (α : Fin k → VectorDiagram) : Type :=
  { R : Setoid (Fin ((VectorDiagram.graftFamily α).numNonRoot + 1)) //
    ∀ (r : Fin k) (u v : Fin ((α r).numNonRoot + 1)),
      R.r (graftFamilyIncl α r u) (graftFamilyIncl α r v) → u = v }

instance {k : ℕ} (α : Fin k → VectorDiagram) : Fintype (IntersectionPattern α) := by
  classical
  dsimp only [IntersectionPattern]
  infer_instance

/-- **Componentwise product of vector diagrams** (`app-fourier.tex`, Lemma `lem:diagrams-product`):
$$Z_{\alpha_1, i} \cdots Z_{\alpha_k, i} =
\sum_{P \in \mathcal{P}(\alpha_1, \dots, \alpha_k)} Z_{\alpha_P, i}\,.$$ -/
theorem prod_evalVector_eq_sum_intersectionPattern {k : ℕ} (α : Fin k → VectorDiagram) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    ∏ r : Fin k, (α r).evalVector A i =
      ∑ P : IntersectionPattern α,
        ((VectorDiagram.graftFamily α).quotientBy P.1).evalVector A i := by
  classical
  simp only [VectorDiagram.evalVector_eq]
  have hcoe :
      (∏ r : Fin k, ∑ φ ∈ Finset.univ.filter (fun φ : Fin ((α r).numNonRoot + 1) ↪ Fin n ↦ φ 0 = i),
        ((α r).edges1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
        ((α r).edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod) =
      ∏ r : Fin k, ∑ φ : { f : Fin ((α r).numNonRoot + 1) ↪ Fin n //
          f ∈ Finset.univ.filter (fun f : Fin ((α r).numNonRoot + 1) ↪ Fin n ↦ f 0 = i) },
        ((α r).edges1.map (fun e ↦ sym2Entry A (e.map φ.1))).prod *
        ((α r).edges2.map (fun e ↦ sym2Entry A (e.map φ.1) ^ 2 - (n : ℝ)⁻¹)).prod :=
    Finset.prod_congr rfl fun r _ ↦ (Finset.sum_coe_sort _ _).symm
  rw [hcoe, Fintype.prod_sum]
  let eVert : (Σ j : Fin k, Fin (α j).numNonRoot) ≃ Fin (∑ j : Fin k, (α j).numNonRoot) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  let Dom := Finset.univ.filter
    (fun (Φ : Fin ((VectorDiagram.graftFamily α).numNonRoot + 1) → Fin n) ↦
      Φ 0 = i ∧ ∀ r : Fin k, Function.Injective (Φ ∘ graftFamilyIncl α r))
  let merge : (∀ r : Fin k,
        { f : Fin ((α r).numNonRoot + 1) ↪ Fin n //
          f ∈ Finset.univ.filter (fun f : Fin ((α r).numNonRoot + 1) ↪ Fin n ↦ f 0 = i) }) →
      (Fin ((VectorDiagram.graftFamily α).numNonRoot + 1) → Fin n) :=
    fun φ v ↦
      if hv : v = 0 then i
      else (φ (eVert.symm (v.pred hv)).1).1 (eVert.symm (v.pred hv)).2.succ
  have hmerge_comp : ∀ (φ : ∀ r : Fin k,
        { f : Fin ((α r).numNonRoot + 1) ↪ Fin n //
          f ∈ Finset.univ.filter (fun f : Fin ((α r).numNonRoot + 1) ↪ Fin n ↦ f 0 = i) })
      (r : Fin k) (u : Fin ((α r).numNonRoot + 1)),
      merge φ (graftFamilyIncl α r u) = (φ r).1 u := by
    intro φ r u
    refine Fin.cases ?_ (fun x ↦ ?_) u
    · have hφ0 : (φ r).1 0 = i := (Finset.mem_filter.mp (φ r).2).2
      simp [merge, graftFamilyIncl_zero, hφ0]
    · dsimp only [merge, graftFamilyIncl]
      change (if hv : (eVert ⟨r, x⟩).succ = 0 then i
        else (φ (eVert.symm (((eVert ⟨r, x⟩).succ).pred hv)).1).1
          (eVert.symm (((eVert ⟨r, x⟩).succ).pred hv)).2.succ) = (φ r).1 x.succ
      rw [dite_eq_right (Fin.succ_ne_zero _), Fin.pred_succ]
      have hs := eVert.symm_apply_apply ⟨r, x⟩
      generalize eVert.symm (eVert ⟨r, x⟩) = p at hs ⊢
      subst hs; rfl
  have h1 : (∑ φ : ∀ r : Fin k,
        { f : Fin ((α r).numNonRoot + 1) ↪ Fin n //
          f ∈ Finset.univ.filter (fun f : Fin ((α r).numNonRoot + 1) ↪ Fin n ↦ f 0 = i) },
      ∏ r : Fin k,
        ((α r).edges1.map (fun e ↦ sym2Entry A (e.map (φ r).1))).prod *
        ((α r).edges2.map (fun e ↦ sym2Entry A (e.map (φ r).1) ^ 2 - (n : ℝ)⁻¹)).prod) =
      ∑ Φ ∈ Dom,
        ((VectorDiagram.graftFamily α).edges1.map (fun e ↦ sym2Entry A (e.map Φ))).prod *
        ((VectorDiagram.graftFamily α).edges2.map
          (fun e ↦ sym2Entry A (e.map Φ) ^ 2 - (n : ℝ)⁻¹)).prod := by
    refine Finset.sum_nbij merge ?_ ?_ ?_ ?_
    · intro φ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [merge], fun r ↦ ?_⟩
      have hfun : merge φ ∘ graftFamilyIncl α r = (φ r).1 := funext (hmerge_comp φ r)
      rw [hfun]
      exact (φ r).1.injective
    · intro φ₁ _ φ₂ _ heq
      funext r
      apply Subtype.ext; ext u
      have h := congrFun heq (graftFamilyIncl α r u)
      rw [hmerge_comp, hmerge_comp] at h
      exact congrArg Fin.val h
    · intro Φ hΦ
      obtain ⟨hΦ0, hΦinj⟩ := (Finset.mem_filter.mp hΦ).2
      let φ : ∀ r : Fin k,
          { f : Fin ((α r).numNonRoot + 1) ↪ Fin n //
            f ∈ Finset.univ.filter (fun f : Fin ((α r).numNonRoot + 1) ↪ Fin n ↦ f 0 = i) } :=
        fun r ↦ ⟨⟨Φ ∘ graftFamilyIncl α r, hΦinj r⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hΦ0]⟩⟩
      refine ⟨φ, Finset.mem_univ _, ?_⟩
      funext v
      by_cases hv : v = 0
      · subst hv; simp [merge, hΦ0]
      · dsimp only [merge]
        rw [dite_eq_right hv]
        change Φ (graftFamilyIncl α (eVert.symm (v.pred hv)).1 (eVert.symm (v.pred hv)).2.succ) =
          Φ v
        congr 1
        dsimp only [graftFamilyIncl]
        simp only [Function.Embedding.coeFn_mk, Fin.cases_succ]
        rw [eVert.apply_symm_apply, Fin.succ_pred]
    · intro φ _
      rw [Finset.prod_mul_distrib]
      simp only [VectorDiagram.graftFamily, multiset_map_finset_sum, multiset_prod_finset_sum]
      congr 1
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ a b => simp only [Function.comp_apply, Sym2.map_mk, hmerge_comp]
      · refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ a b => simp only [Function.comp_apply, Sym2.map_mk, hmerge_comp]
  rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun Φ ↦ Setoid.ker Φ)
    (t := Finset.univ.image (fun P : IntersectionPattern α ↦ P.1))
    (fun Φ hΦ ↦ by
      refine Finset.mem_image.mpr
        ⟨⟨Setoid.ker Φ, fun r u v huv ↦ (Finset.mem_filter.mp hΦ).2.2 r huv⟩,
          Finset.mem_univ _, rfl⟩)]
  rw [Finset.sum_image (fun P₁ _ P₂ _ h ↦ Subtype.ext h)]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  symm
  refine Finset.sum_nbij
    (fun (ψ : Fin (((VectorDiagram.graftFamily α).quotientBy P.1).numNonRoot + 1) ↪ Fin n) ↦
      fun u ↦ ψ (rootedQuotientMap P.1 u))
    ?_ ?_ ?_ ?_
  · intro ψ hψ
    have hψ0 : ψ 0 = i := (Finset.mem_filter.mp hψ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, ?_⟩
    · dsimp only; rw [rootedQuotientMap_zero, hψ0]
    · intro r u v huv
      exact P.2 r u v ((rootedQuotientMap_eq_iff P.1 _ _).mp (ψ.injective huv))
    · exact Setoid.ext fun u v ↦ by
        change (ψ (rootedQuotientMap P.1 u) = ψ (rootedQuotientMap P.1 v)) ↔ P.1.r u v
        rw [ψ.injective.eq_iff, rootedQuotientMap_eq_iff]
  · intro ψ₁ _ ψ₂ _ heq
    ext w
    obtain ⟨u, rfl⟩ := rootedQuotientMap_surjective P.1 w
    exact congrArg Fin.val (congrFun heq u)
  · intro Φ hΦ
    have hΦ0 : Φ 0 = i := (Finset.mem_filter.mp (Finset.mem_filter.mp hΦ).1).2.1
    have hker : Setoid.ker Φ = P.1 := (Finset.mem_filter.mp hΦ).2
    let liftF : Fin (((VectorDiagram.graftFamily α).quotientBy P.1).numNonRoot + 1) → Fin n :=
      fun w ↦ Φ (Classical.choose (rootedQuotientMap_surjective P.1 w))
    have hlift : ∀ u, liftF (rootedQuotientMap P.1 u) = Φ u := by
      intro u
      have hq : rootedQuotientMap P.1
          (Classical.choose (rootedQuotientMap_surjective P.1 (rootedQuotientMap P.1 u))) =
          rootedQuotientMap P.1 u :=
        Classical.choose_spec (rootedQuotientMap_surjective P.1 (rootedQuotientMap P.1 u))
      have hr : P.1.r (Classical.choose (rootedQuotientMap_surjective P.1
          (rootedQuotientMap P.1 u))) u :=
        (rootedQuotientMap_eq_iff P.1 _ _).mp hq
      have hker_iff : ∀ a b, Φ a = Φ b ↔ P.1.r a b := fun a b ↦ by rw [← hker]; rfl
      exact (hker_iff _ _).mpr hr
    let ψ : Fin (((VectorDiagram.graftFamily α).quotientBy P.1).numNonRoot + 1) ↪ Fin n :=
      ⟨liftF, by
        intro w₁ w₂ hEq
        obtain ⟨u₁, rfl⟩ := rootedQuotientMap_surjective P.1 w₁
        obtain ⟨u₂, rfl⟩ := rootedQuotientMap_surjective P.1 w₂
        rw [hlift, hlift] at hEq
        have hr : P.1.r u₁ u₂ := by rw [← hker]; exact hEq
        exact (rootedQuotientMap_eq_iff P.1 u₁ u₂).mpr hr⟩
    refine ⟨ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, funext hlift⟩
    change liftF 0 = i
    rw [← rootedQuotientMap_zero P.1, hlift, hΦ0]
  · intro ψ _
    simp only [VectorDiagram.quotientBy, Multiset.map_map]
    congr 1
    · congr 1
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ a b => rfl
    · congr 1
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ a b => rfl

/-! ### Section 4: Scalar and Mixed Diagram Products (`lem:scalar-product`) -/

/-- Canonical surjection `Fin m → Fin (Fintype.card (Quotient R))` induced by a `Setoid R`. -/
def unrootedQuotientMap {m : ℕ} (R : Setoid (Fin m)) :
    Fin m → Fin (@Fintype.card (Quotient R) (by classical exact inferInstance)) := by
  classical
  exact fun u ↦ Fintype.equivFin (Quotient R) (Quotient.mk R u)

theorem unrootedQuotientMap_surjective {m : ℕ} (R : Setoid (Fin m)) :
    Function.Surjective (unrootedQuotientMap R) := by
  classical
  intro y
  obtain ⟨q, rfl⟩ := (Fintype.equivFin (Quotient R)).surjective y
  obtain ⟨u, rfl⟩ := Quotient.exists_rep q
  exact ⟨u, rfl⟩

theorem unrootedQuotientMap_eq_iff {m : ℕ} (R : Setoid (Fin m)) (u v : Fin m) :
    unrootedQuotientMap R u = unrootedQuotientMap R v ↔ R.r u v := by
  classical
  dsimp only [unrootedQuotientMap]
  rw [Equiv.apply_eq_iff_eq]
  exact Quotient.eq (r := R)

/-- Quotient scalar diagram $\beta_P$ obtained by contracting blocks of a partition `R`
(`def:intersection-diagram`, `app-scalars.tex:25-39`). -/
abbrev ScalarDiagram.quotientBy (β : ScalarDiagram) (R : Setoid (Fin β.numVerts)) :
    ScalarDiagram where
  numVerts := @Fintype.card (Quotient R) (by classical exact inferInstance)
  edges1 := β.edges1.map (Sym2.map (unrootedQuotientMap R))
  edges2 := β.edges2.map (Sym2.map (unrootedQuotientMap R))
  no_isolated := by
    intro w
    obtain ⟨u, rfl⟩ := unrootedQuotientMap_surjective R w
    obtain ⟨e, he, hmem⟩ := β.no_isolated u
    refine ⟨e.map (unrootedQuotientMap R), ?_, sym2_mem_map_of_mem hmem⟩
    rcases Multiset.mem_add.mp he with h1 | h2
    · exact Multiset.mem_add.mpr (Or.inl (Multiset.mem_map_of_mem _ h1))
    · exact Multiset.mem_add.mpr (Or.inr (Multiset.mem_map_of_mem _ h2))

theorem ScalarDiagram.quotientBy_numVerts (β : ScalarDiagram) (R : Setoid (Fin β.numVerts)) :
    (β.quotientBy R).numVerts =
      @Fintype.card (Quotient R) (by classical exact inferInstance) := rfl

theorem ScalarDiagram.quotientBy_edges1 (β : ScalarDiagram) (R : Setoid (Fin β.numVerts)) :
    (β.quotientBy R).edges1 = β.edges1.map (Sym2.map (unrootedQuotientMap R)) := rfl

theorem ScalarDiagram.quotientBy_edges2 (β : ScalarDiagram) (R : Setoid (Fin β.numVerts)) :
    (β.quotientBy R).edges2 = β.edges2.map (Sym2.map (unrootedQuotientMap R)) := rfl

/-- Canonical inclusion of the $s$-th scalar diagram into the disjoint union of $m$ scalar
diagrams. -/
abbrev scalarDisjointUnionIncl {m : ℕ} (β : Fin m → ScalarDiagram) (s : Fin m) :
    Fin (β s).numVerts ↪ Fin (∑ j : Fin m, (β j).numVerts) :=
  let eVert : (Σ j : Fin m, Fin (β j).numVerts) ≃ Fin (∑ j : Fin m, (β j).numVerts) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  ⟨fun u ↦ eVert ⟨s, u⟩, fun u v huv ↦ eq_of_heq (Sigma.mk.inj (eVert.injective huv)).2⟩

/-- Disjoint union of a finite family of scalar diagrams. -/
abbrev ScalarDiagram.disjointUnion {m : ℕ} (β : Fin m → ScalarDiagram) : ScalarDiagram where
  numVerts := ∑ j : Fin m, (β j).numVerts
  edges1 := ∑ s : Fin m, (β s).edges1.map (Sym2.map (scalarDisjointUnionIncl β s))
  edges2 := ∑ s : Fin m, (β s).edges2.map (Sym2.map (scalarDisjointUnionIncl β s))
  no_isolated := by
    intro v
    let eVert : (Σ j : Fin m, Fin (β j).numVerts) ≃ Fin (∑ j : Fin m, (β j).numVerts) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
    let p := eVert.symm v
    obtain ⟨e, he, hmem⟩ := (β p.1).no_isolated p.2
    have hinc : scalarDisjointUnionIncl β p.1 p.2 = v := eVert.apply_symm_apply v
    refine ⟨e.map (scalarDisjointUnionIncl β p.1), ?_, Sym2.mem_map.mpr ⟨p.2, hmem, hinc⟩⟩
    rcases Multiset.mem_add.mp he with h1 | h2
    · refine Multiset.mem_add.mpr (Or.inl ?_)
      have hle : (β p.1).edges1.map (Sym2.map (scalarDisjointUnionIncl β p.1)) ≤
          ∑ s : Fin m, (β s).edges1.map (Sym2.map (scalarDisjointUnionIncl β s)) :=
        Finset.single_le_sum
          (f := fun s ↦ (β s).edges1.map (Sym2.map (scalarDisjointUnionIncl β s)))
          (fun _ _ ↦ Multiset.zero_le _) (Finset.mem_univ p.1)
      exact Multiset.subset_of_le hle (Multiset.mem_map_of_mem _ h1)
    · refine Multiset.mem_add.mpr (Or.inr ?_)
      have hle : (β p.1).edges2.map (Sym2.map (scalarDisjointUnionIncl β p.1)) ≤
          ∑ s : Fin m, (β s).edges2.map (Sym2.map (scalarDisjointUnionIncl β s)) :=
        Finset.single_le_sum
          (f := fun s ↦ (β s).edges2.map (Sym2.map (scalarDisjointUnionIncl β s)))
          (fun _ _ ↦ Multiset.zero_le _) (Finset.mem_univ p.1)
      exact Multiset.subset_of_le hle (Multiset.mem_map_of_mem _ h2)

theorem ScalarDiagram.disjointUnion_numVerts {m : ℕ} (β : Fin m → ScalarDiagram) :
    (ScalarDiagram.disjointUnion β).numVerts = ∑ j : Fin m, (β j).numVerts := rfl

theorem ScalarDiagram.disjointUnion_edges1 {m : ℕ} (β : Fin m → ScalarDiagram) :
    (ScalarDiagram.disjointUnion β).edges1 =
      ∑ s : Fin m, (β s).edges1.map (Sym2.map (scalarDisjointUnionIncl β s)) := rfl

theorem ScalarDiagram.disjointUnion_edges2 {m : ℕ} (β : Fin m → ScalarDiagram) :
    (ScalarDiagram.disjointUnion β).edges2 =
      ∑ s : Fin m, (β s).edges2.map (Sym2.map (scalarDisjointUnionIncl β s)) := rfl

/-- Intersection patterns for a family of scalar diagrams (`app-scalars.tex:26-36`). -/
abbrev ScalarIntersectionPattern {m : ℕ} (β : Fin m → ScalarDiagram) : Type :=
  { R : Setoid (Fin (ScalarDiagram.disjointUnion β).numVerts) //
    ∀ (s : Fin m) (u v : Fin (β s).numVerts),
      R.r (scalarDisjointUnionIncl β s u) (scalarDisjointUnionIncl β s v) → u = v }

instance {m : ℕ} (β : Fin m → ScalarDiagram) : Fintype (ScalarIntersectionPattern β) := by
  classical
  dsimp only [ScalarIntersectionPattern]
  infer_instance

/-- **Product of scalar diagrams** (`app-scalars.tex`, Lemma `lem:scalar-product`, scalar case):
$$Z_{\beta_1} \cdots Z_{\beta_m} =
\sum_{P \in \mathcal{P}(\beta_1, \dots, \beta_m)} Z_{\beta_P}\,.$$ -/
theorem prod_evalScalar_eq_sum_intersectionPattern {m : ℕ} (β : Fin m → ScalarDiagram) {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ∏ s : Fin m, (β s).evalScalar A =
      ∑ P : ScalarIntersectionPattern β,
        ((ScalarDiagram.disjointUnion β).quotientBy P.1).evalScalar A := by
  classical
  simp only [ScalarDiagram.evalScalar_eq]
  rw [Fintype.prod_sum]
  let eVert : (Σ j : Fin m, Fin (β j).numVerts) ≃ Fin (∑ j : Fin m, (β j).numVerts) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sigma])
  let Dom := Finset.univ.filter
    (fun (Φ : Fin (ScalarDiagram.disjointUnion β).numVerts → Fin n) ↦
      ∀ s : Fin m, Function.Injective (Φ ∘ scalarDisjointUnionIncl β s))
  let merge : (∀ s : Fin m, Fin (β s).numVerts ↪ Fin n) →
      (Fin (ScalarDiagram.disjointUnion β).numVerts → Fin n) :=
    fun φ v ↦ φ (eVert.symm v).1 (eVert.symm v).2
  have hmerge_comp : ∀ (φ : ∀ s : Fin m, Fin (β s).numVerts ↪ Fin n) (s : Fin m)
      (u : Fin (β s).numVerts),
      merge φ (scalarDisjointUnionIncl β s u) = φ s u := by
    intro φ s u
    dsimp only [merge, scalarDisjointUnionIncl]
    have hs : eVert.symm (eVert ⟨s, u⟩) = ⟨s, u⟩ := eVert.symm_apply_apply ⟨s, u⟩
    rcases h : eVert.symm (eVert ⟨s, u⟩) with ⟨s', u'⟩
    rw [h] at hs
    have hs' : s' = s := congrArg Sigma.fst hs
    subst hs'
    have hu' : u' = u := eq_of_heq (Sigma.mk.inj hs).2
    subst hu'
    rfl
  have h1 : (∑ φ : ∀ s : Fin m, Fin (β s).numVerts ↪ Fin n,
      ∏ s : Fin m,
        ((β s).edges1.map (fun e ↦ sym2Entry A (e.map (φ s)))).prod *
        ((β s).edges2.map (fun e ↦ sym2Entry A (e.map (φ s)) ^ 2 - (n : ℝ)⁻¹)).prod) =
      ∑ Φ ∈ Dom,
        ((ScalarDiagram.disjointUnion β).edges1.map (fun e ↦ sym2Entry A (e.map Φ))).prod *
        ((ScalarDiagram.disjointUnion β).edges2.map
          (fun e ↦ sym2Entry A (e.map Φ) ^ 2 - (n : ℝ)⁻¹)).prod := by
    refine Finset.sum_nbij merge ?_ ?_ ?_ ?_
    · intro φ _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s ↦ ?_⟩
      have hfun : merge φ ∘ scalarDisjointUnionIncl β s = φ s := funext (hmerge_comp φ s)
      rw [hfun]; exact (φ s).injective
    · intro φ₁ _ φ₂ _ heq
      funext s; ext u
      have h := congrFun heq (scalarDisjointUnionIncl β s u)
      rw [hmerge_comp, hmerge_comp] at h
      exact congrArg Fin.val h
    · intro Φ hΦ
      have hΦinj := (Finset.mem_filter.mp hΦ).2
      let φ : ∀ s : Fin m, Fin (β s).numVerts ↪ Fin n :=
        fun s ↦ ⟨Φ ∘ scalarDisjointUnionIncl β s, hΦinj s⟩
      refine ⟨φ, Finset.mem_univ _, ?_⟩
      funext v
      change Φ (eVert (eVert.symm v)) = Φ v
      rw [eVert.apply_symm_apply]
    · intro φ _
      rw [Finset.prod_mul_distrib]
      simp only [ScalarDiagram.disjointUnion, multiset_map_finset_sum, multiset_prod_finset_sum]
      congr 1
      · refine Finset.prod_congr rfl fun s _ ↦ ?_
        rw [Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ a b => simp only [Function.comp_apply, Sym2.map_mk, hmerge_comp]
      · refine Finset.prod_congr rfl fun s _ ↦ ?_
        rw [Multiset.map_map]
        congr 1
        refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ a b => simp only [Function.comp_apply, Sym2.map_mk, hmerge_comp]
  rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun Φ ↦ Setoid.ker Φ)
    (t := Finset.univ.image (fun P : ScalarIntersectionPattern β ↦ P.1))
    (fun Φ hΦ ↦ by
      refine Finset.mem_image.mpr
        ⟨⟨Setoid.ker Φ, fun s u v huv ↦ (Finset.mem_filter.mp hΦ).2 s huv⟩,
          Finset.mem_univ _, rfl⟩)]
  rw [Finset.sum_image (fun P₁ _ P₂ _ h ↦ Subtype.ext h)]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  symm
  refine Finset.sum_nbij
    (fun (ψ : Fin ((ScalarDiagram.disjointUnion β).quotientBy P.1).numVerts ↪ Fin n) ↦
      fun u ↦ ψ (unrootedQuotientMap P.1 u))
    ?_ ?_ ?_ ?_
  · intro ψ _
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun s u v huv ↦ ?_⟩, ?_⟩
    · exact P.2 s u v ((unrootedQuotientMap_eq_iff P.1 _ _).mp (ψ.injective huv))
    · exact Setoid.ext fun u v ↦ by
        change (ψ (unrootedQuotientMap P.1 u) = ψ (unrootedQuotientMap P.1 v)) ↔ P.1.r u v
        rw [ψ.injective.eq_iff, unrootedQuotientMap_eq_iff]
  · intro ψ₁ _ ψ₂ _ heq
    ext w
    obtain ⟨u, rfl⟩ := unrootedQuotientMap_surjective P.1 w
    exact congrArg Fin.val (congrFun heq u)
  · intro Φ hΦ
    have hker : Setoid.ker Φ = P.1 := (Finset.mem_filter.mp hΦ).2
    let liftF : Fin ((ScalarDiagram.disjointUnion β).quotientBy P.1).numVerts → Fin n :=
      fun w ↦ Φ (Classical.choose (unrootedQuotientMap_surjective P.1 w))
    have hlift : ∀ u, liftF (unrootedQuotientMap P.1 u) = Φ u := by
      intro u
      have hq : unrootedQuotientMap P.1
          (Classical.choose (unrootedQuotientMap_surjective P.1 (unrootedQuotientMap P.1 u))) =
          unrootedQuotientMap P.1 u :=
        Classical.choose_spec (unrootedQuotientMap_surjective P.1 (unrootedQuotientMap P.1 u))
      have hr : P.1.r (Classical.choose (unrootedQuotientMap_surjective P.1
          (unrootedQuotientMap P.1 u))) u :=
        (unrootedQuotientMap_eq_iff P.1 _ _).mp hq
      have hker_iff : ∀ a b, Φ a = Φ b ↔ P.1.r a b := fun a b ↦ by rw [← hker]; rfl
      exact (hker_iff _ _).mpr hr
    let ψ : Fin ((ScalarDiagram.disjointUnion β).quotientBy P.1).numVerts ↪ Fin n :=
      ⟨liftF, by
        intro w₁ w₂ hEq
        obtain ⟨u₁, rfl⟩ := unrootedQuotientMap_surjective P.1 w₁
        obtain ⟨u₂, rfl⟩ := unrootedQuotientMap_surjective P.1 w₂
        rw [hlift, hlift] at hEq
        have hr : P.1.r u₁ u₂ := by rw [← hker]; exact hEq
        exact (unrootedQuotientMap_eq_iff P.1 u₁ u₂).mpr hr⟩
    exact ⟨ψ, Finset.mem_univ _, funext hlift⟩
  · intro ψ _
    simp only [ScalarDiagram.quotientBy, Multiset.map_map]
    congr 1
    · congr 1
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ a b => rfl
    · congr 1
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ a b => rfl

/-- Converting a scalar diagram $\beta$ into a vector diagram with an isolated root (floating
component) so that multiplying by $Z_\beta$ reduces to `prod_evalVector_eq_sum_intersectionPattern`
up to the root-inclusion pattern. -/
abbrev graftMixed {k m : ℕ} (α : Fin k → VectorDiagram) (β : Fin m → ScalarDiagram) :
    VectorDiagram :=
  let N := (∑ j : Fin k, (α j).numNonRoot) + ∑ j : Fin m, (β j).numVerts
  let eVert : ((Σ j : Fin k, Fin (α j).numNonRoot) ⊕ (Σ j : Fin m, Fin (β j).numVerts)) ≃ Fin N :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sum, Fintype.card_sigma, N])
  let inclV (r : Fin k) : Fin ((α r).numNonRoot + 1) → Fin (N + 1) :=
    Fin.cases 0 (fun u ↦ (eVert (Sum.inl ⟨r, u⟩)).succ)
  let inclS (s : Fin m) : Fin (β s).numVerts → Fin (N + 1) :=
    fun u ↦ (eVert (Sum.inr ⟨s, u⟩)).succ
  { numNonRoot := N
    edges1 :=
      (∑ r : Fin k, (α r).edges1.map (Sym2.map (inclV r))) +
      (∑ s : Fin m, (β s).edges1.map (Sym2.map (inclS s)))
    edges2 :=
      (∑ r : Fin k, (α r).edges2.map (Sym2.map (inclV r))) +
      (∑ s : Fin m, (β s).edges2.map (Sym2.map (inclS s)))
    no_isolated_nonroot := by
      intro v hv
      rcases h : eVert.symm (v.pred hv) with ⟨r, u⟩ | ⟨s, u⟩
      · obtain ⟨e, he, hmem⟩ := (α r).no_isolated_nonroot u.succ (Fin.succ_ne_zero u)
        have hinc : inclV r u.succ = v := by
          dsimp only [inclV]; rw [Fin.cases_succ]
          have hp : eVert (Sum.inl ⟨r, u⟩) = v.pred hv := by
            rw [← h, eVert.apply_symm_apply]
          rw [hp, Fin.succ_pred]
        refine ⟨e.map (inclV r), ?_, Sym2.mem_map.mpr ⟨u.succ, hmem, hinc⟩⟩
        rcases Multiset.mem_add.mp he with h1 | h2
        · refine Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inl ?_)))
          have hle : (α r).edges1.map (Sym2.map (inclV r)) ≤
              ∑ j : Fin k, (α j).edges1.map (Sym2.map (inclV j)) :=
            Finset.single_le_sum (f := fun j ↦ (α j).edges1.map (Sym2.map (inclV j)))
              (fun _ _ ↦ Multiset.zero_le _) (Finset.mem_univ r)
          exact Multiset.subset_of_le hle (Multiset.mem_map_of_mem _ h1)
        · refine Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inl ?_)))
          have hle : (α r).edges2.map (Sym2.map (inclV r)) ≤
              ∑ j : Fin k, (α j).edges2.map (Sym2.map (inclV j)) :=
            Finset.single_le_sum (f := fun j ↦ (α j).edges2.map (Sym2.map (inclV j)))
              (fun _ _ ↦ Multiset.zero_le _) (Finset.mem_univ r)
          exact Multiset.subset_of_le hle (Multiset.mem_map_of_mem _ h2)
      · obtain ⟨e, he, hmem⟩ := (β s).no_isolated u
        have hinc : inclS s u = v := by
          dsimp only [inclS]
          have hp : eVert (Sum.inr ⟨s, u⟩) = v.pred hv := by
            rw [← h, eVert.apply_symm_apply]
          rw [hp, Fin.succ_pred]
        refine ⟨e.map (inclS s), ?_, Sym2.mem_map.mpr ⟨u, hmem, hinc⟩⟩
        rcases Multiset.mem_add.mp he with h1 | h2
        · refine Multiset.mem_add.mpr (Or.inl (Multiset.mem_add.mpr (Or.inr ?_)))
          have hle : (β s).edges1.map (Sym2.map (inclS s)) ≤
              ∑ j : Fin m, (β j).edges1.map (Sym2.map (inclS j)) :=
            Finset.single_le_sum (f := fun j ↦ (β j).edges1.map (Sym2.map (inclS j)))
              (fun _ _ ↦ Multiset.zero_le _) (Finset.mem_univ s)
          exact Multiset.subset_of_le hle (Multiset.mem_map_of_mem _ h1)
        · refine Multiset.mem_add.mpr (Or.inr (Multiset.mem_add.mpr (Or.inr ?_)))
          have hle : (β s).edges2.map (Sym2.map (inclS s)) ≤
              ∑ j : Fin m, (β j).edges2.map (Sym2.map (inclS j)) :=
            Finset.single_le_sum (f := fun j ↦ (β j).edges2.map (Sym2.map (inclS j)))
              (fun _ _ ↦ Multiset.zero_le _) (Finset.mem_univ s)
          exact Multiset.subset_of_le hle (Multiset.mem_map_of_mem _ h2) }

/-- Inclusion of the $r$-th vector diagram into `graftMixed α β`. -/
abbrev graftMixedInclV {k m : ℕ} (α : Fin k → VectorDiagram) (β : Fin m → ScalarDiagram)
    (r : Fin k) : Fin ((α r).numNonRoot + 1) → Fin ((graftMixed α β).numNonRoot + 1) :=
  let N := (∑ j : Fin k, (α j).numNonRoot) + ∑ j : Fin m, (β j).numVerts
  let eVert : ((Σ j : Fin k, Fin (α j).numNonRoot) ⊕ (Σ j : Fin m, Fin (β j).numVerts)) ≃ Fin N :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sum, Fintype.card_sigma, N])
  Fin.cases 0 (fun u ↦ (eVert (Sum.inl ⟨r, u⟩)).succ)

/-- Inclusion of the $s$-th scalar diagram into `graftMixed α β`. -/
abbrev graftMixedInclS {k m : ℕ} (α : Fin k → VectorDiagram) (β : Fin m → ScalarDiagram)
    (s : Fin m) : Fin (β s).numVerts → Fin ((graftMixed α β).numNonRoot + 1) :=
  let N := (∑ j : Fin k, (α j).numNonRoot) + ∑ j : Fin m, (β j).numVerts
  let eVert : ((Σ j : Fin k, Fin (α j).numNonRoot) ⊕ (Σ j : Fin m, Fin (β j).numVerts)) ≃ Fin N :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sum, Fintype.card_sigma, N])
  fun u ↦ (eVert (Sum.inr ⟨s, u⟩)).succ

theorem graftMixed_numNonRoot {k m : ℕ} (α : Fin k → VectorDiagram) (β : Fin m → ScalarDiagram) :
    (graftMixed α β).numNonRoot =
      (∑ j : Fin k, (α j).numNonRoot) + ∑ j : Fin m, (β j).numVerts := rfl

theorem graftMixed_edges1 {k m : ℕ} (α : Fin k → VectorDiagram) (β : Fin m → ScalarDiagram) :
    (graftMixed α β).edges1 =
      (∑ r : Fin k, (α r).edges1.map (Sym2.map (graftMixedInclV α β r))) +
      (∑ s : Fin m, (β s).edges1.map (Sym2.map (graftMixedInclS α β s))) := rfl

theorem graftMixed_edges2 {k m : ℕ} (α : Fin k → VectorDiagram) (β : Fin m → ScalarDiagram) :
    (graftMixed α β).edges2 =
      (∑ r : Fin k, (α r).edges2.map (Sym2.map (graftMixedInclV α β r))) +
      (∑ s : Fin m, (β s).edges2.map (Sym2.map (graftMixedInclS α β s))) := rfl

theorem graftMixedInclV_zero {k m : ℕ} (α : Fin k → VectorDiagram) (β : Fin m → ScalarDiagram)
    (r : Fin k) : graftMixedInclV α β r 0 = 0 := rfl

/-- Mixed intersection patterns $\mathcal{P}(\alpha_1, \dots, \alpha_k; \beta_1, \dots, \beta_m)$
for vector and scalar diagrams (`app-scalars.tex:26-36`). -/
abbrev MixedIntersectionPattern {k m : ℕ} (α : Fin k → VectorDiagram)
    (β : Fin m → ScalarDiagram) : Type :=
  { R : Setoid (Fin ((graftMixed α β).numNonRoot + 1)) //
    (∀ (r : Fin k) (u v : Fin ((α r).numNonRoot + 1)),
      R.r (graftMixedInclV α β r u) (graftMixedInclV α β r v) → u = v) ∧
    (∀ (s : Fin m) (u v : Fin (β s).numVerts),
      R.r (graftMixedInclS α β s u) (graftMixedInclS α β s v) → u = v) }

instance {k m : ℕ} (α : Fin k → VectorDiagram) (β : Fin m → ScalarDiagram) :
    Fintype (MixedIntersectionPattern α β) := by
  classical
  dsimp only [MixedIntersectionPattern]
  infer_instance

/-- **Product of vector and scalar diagrams** (`app-scalars.tex`, Lemma `lem:scalar-product`):
$$\left(\prod_{r=1}^k Z_{\alpha_r, i}\right)\left(\prod_{s=1}^m Z_{\beta_s}\right) =
\sum_{P \in \mathcal{P}(\alpha_1, \dots, \alpha_k; \beta_1, \dots, \beta_m)} Z_{\gamma_P, i}\,.$$ -/
theorem prod_mixed_eval_eq_sum_intersectionPattern {k m : ℕ} (α : Fin k → VectorDiagram)
    (β : Fin m → ScalarDiagram) {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (i : Fin n) :
    (∏ r : Fin k, (α r).evalVector A i) * (∏ s : Fin m, (β s).evalScalar A) =
      ∑ P : MixedIntersectionPattern α β,
        ((graftMixed α β).quotientBy P.1).evalVector A i := by
  classical
  simp only [VectorDiagram.evalVector_eq, ScalarDiagram.evalScalar_eq]
  have hcoe :
      (∏ r : Fin k, ∑ φ ∈ Finset.univ.filter (fun φ : Fin ((α r).numNonRoot + 1) ↪ Fin n ↦ φ 0 = i),
        ((α r).edges1.map (fun e ↦ sym2Entry A (e.map φ))).prod *
        ((α r).edges2.map (fun e ↦ sym2Entry A (e.map φ) ^ 2 - (n : ℝ)⁻¹)).prod) =
      ∏ r : Fin k, ∑ φ : { f : Fin ((α r).numNonRoot + 1) ↪ Fin n //
          f ∈ Finset.univ.filter (fun f : Fin ((α r).numNonRoot + 1) ↪ Fin n ↦ f 0 = i) },
        ((α r).edges1.map (fun e ↦ sym2Entry A (e.map φ.1))).prod *
        ((α r).edges2.map (fun e ↦ sym2Entry A (e.map φ.1) ^ 2 - (n : ℝ)⁻¹)).prod :=
    Finset.prod_congr rfl fun r _ ↦ (Finset.sum_coe_sort _ _).symm
  rw [hcoe, Fintype.prod_sum, Fintype.prod_sum, Finset.sum_mul_sum, ← Finset.sum_product']
  let N := (∑ j : Fin k, (α j).numNonRoot) + ∑ j : Fin m, (β j).numVerts
  let eVert : ((Σ j : Fin k, Fin (α j).numNonRoot) ⊕ (Σ j : Fin m, Fin (β j).numVerts)) ≃ Fin N :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_sum, Fintype.card_sigma, N])
  let Dom := Finset.univ.filter
    (fun (Φ : Fin ((graftMixed α β).numNonRoot + 1) → Fin n) ↦
      Φ 0 = i ∧
      (∀ r : Fin k, Function.Injective (Φ ∘ graftMixedInclV α β r)) ∧
      (∀ s : Fin m, Function.Injective (Φ ∘ graftMixedInclS α β s)))
  let merge :
      ((∀ r : Fin k,
          { f : Fin ((α r).numNonRoot + 1) ↪ Fin n //
            f ∈ Finset.univ.filter (fun f : Fin ((α r).numNonRoot + 1) ↪ Fin n ↦ f 0 = i) }) ×
       (∀ s : Fin m, Fin (β s).numVerts ↪ Fin n)) →
      (Fin ((graftMixed α β).numNonRoot + 1) → Fin n) :=
    fun p v ↦
      if hv : v = 0 then i
      else match eVert.symm (v.pred hv) with
        | Sum.inl ⟨r, u⟩ => (p.1 r).1 u.succ
        | Sum.inr ⟨s, u⟩ => p.2 s u
  have hmergeV : ∀ (p : (∀ r : Fin k,
          { f : Fin ((α r).numNonRoot + 1) ↪ Fin n //
            f ∈ Finset.univ.filter (fun f : Fin ((α r).numNonRoot + 1) ↪ Fin n ↦ f 0 = i) }) ×
        (∀ s : Fin m, Fin (β s).numVerts ↪ Fin n))
      (r : Fin k) (u : Fin ((α r).numNonRoot + 1)),
      merge p (graftMixedInclV α β r u) = (p.1 r).1 u := by
    intro p r u
    refine Fin.cases ?_ (fun x ↦ ?_) u
    · have h0 : (p.1 r).1 0 = i := (Finset.mem_filter.mp (p.1 r).2).2
      simp [merge, graftMixedInclV, h0]
    · dsimp only [merge, graftMixedInclV]
      rw [Fin.cases_succ, dite_eq_right (Fin.succ_ne_zero _), Fin.pred_succ]
      change (match eVert.symm (eVert (Sum.inl ⟨r, x⟩)) with
        | Sum.inl ⟨r', u'⟩ => (p.1 r').1 u'.succ
        | Sum.inr ⟨s', u'⟩ => p.2 s' u') = (p.1 r).1 x.succ
      rw [eVert.symm_apply_apply]
  have hmergeS : ∀ (p : (∀ r : Fin k,
          { f : Fin ((α r).numNonRoot + 1) ↪ Fin n //
            f ∈ Finset.univ.filter (fun f : Fin ((α r).numNonRoot + 1) ↪ Fin n ↦ f 0 = i) }) ×
        (∀ s : Fin m, Fin (β s).numVerts ↪ Fin n))
      (s : Fin m) (u : Fin (β s).numVerts),
      merge p (graftMixedInclS α β s u) = p.2 s u := by
    intro p s u
    dsimp only [merge, graftMixedInclS]
    rw [dite_eq_right (Fin.succ_ne_zero _), Fin.pred_succ]
    change (match eVert.symm (eVert (Sum.inr ⟨s, u⟩)) with
      | Sum.inl ⟨r', u'⟩ => (p.1 r').1 u'.succ
      | Sum.inr ⟨s', u'⟩ => p.2 s' u') = p.2 s u
    rw [eVert.symm_apply_apply]
  have h1 : (∑ p ∈ (Finset.univ : Finset (∀ r : Fin k,
          { f : Fin ((α r).numNonRoot + 1) ↪ Fin n //
            f ∈ Finset.univ.filter (fun f : Fin ((α r).numNonRoot + 1) ↪ Fin n ↦ f 0 = i) })) ×ˢ
        (Finset.univ : Finset (∀ s : Fin m, Fin (β s).numVerts ↪ Fin n)),
      (∏ r : Fin k,
        ((α r).edges1.map (fun e ↦ sym2Entry A (e.map (p.1 r).1))).prod *
        ((α r).edges2.map (fun e ↦ sym2Entry A (e.map (p.1 r).1) ^ 2 - (n : ℝ)⁻¹)).prod) *
      (∏ s : Fin m,
        ((β s).edges1.map (fun e ↦ sym2Entry A (e.map (p.2 s)))).prod *
        ((β s).edges2.map (fun e ↦ sym2Entry A (e.map (p.2 s)) ^ 2 - (n : ℝ)⁻¹)).prod)) =
      ∑ Φ ∈ Dom,
        ((graftMixed α β).edges1.map (fun e ↦ sym2Entry A (e.map Φ))).prod *
        ((graftMixed α β).edges2.map
          (fun e ↦ sym2Entry A (e.map Φ) ^ 2 - (n : ℝ)⁻¹)).prod := by
    refine Finset.sum_nbij merge ?_ ?_ ?_ ?_
    · intro p _
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [merge], fun r ↦ ?_, fun s ↦ ?_⟩
      · have hfun : merge p ∘ graftMixedInclV α β r = (p.1 r).1 := funext (hmergeV p r)
        rw [hfun]; exact (p.1 r).1.injective
      · have hfun : merge p ∘ graftMixedInclS α β s = p.2 s := funext (hmergeS p s)
        rw [hfun]; exact (p.2 s).injective
    · intro p₁ _ p₂ _ heq
      refine Prod.ext (funext fun r ↦ Subtype.ext ?_) (funext fun s ↦ ?_)
      · ext u
        have h := congrFun heq (graftMixedInclV α β r u)
        rw [hmergeV, hmergeV] at h
        exact congrArg Fin.val h
      · ext u
        have h := congrFun heq (graftMixedInclS α β s u)
        rw [hmergeS, hmergeS] at h
        exact congrArg Fin.val h
    · intro Φ hΦ
      obtain ⟨hΦ0, hΦV, hΦS⟩ := (Finset.mem_filter.mp hΦ).2
      let p : (∀ r : Fin k,
            { f : Fin ((α r).numNonRoot + 1) ↪ Fin n //
              f ∈ Finset.univ.filter (fun f : Fin ((α r).numNonRoot + 1) ↪ Fin n ↦ f 0 = i) }) ×
          (∀ s : Fin m, Fin (β s).numVerts ↪ Fin n) :=
        (fun r ↦ ⟨⟨Φ ∘ graftMixedInclV α β r, hΦV r⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [graftMixedInclV, hΦ0]⟩⟩,
         fun s ↦ ⟨Φ ∘ graftMixedInclS α β s, hΦS s⟩)
      refine ⟨p, Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
      funext v
      by_cases hv : v = 0
      · subst hv; simp [merge, hΦ0]
      · dsimp only [merge]
        rw [dite_eq_right hv]
        rcases h : eVert.symm (v.pred hv) with ⟨r, u⟩ | ⟨s, u⟩
        · change Φ (graftMixedInclV α β r u.succ) = Φ v
          congr 1; dsimp only [graftMixedInclV]; rw [Fin.cases_succ]
          have hp : eVert (Sum.inl ⟨r, u⟩) = v.pred hv := by rw [← h, eVert.apply_symm_apply]
          rw [hp, Fin.succ_pred]
        · change Φ (graftMixedInclS α β s u) = Φ v
          congr 1; dsimp only [graftMixedInclS]
          have hp : eVert (Sum.inr ⟨s, u⟩) = v.pred hv := by rw [← h, eVert.apply_symm_apply]
          rw [hp, Fin.succ_pred]
    · intro p _
      rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
      simp only [graftMixed, Multiset.map_add, Multiset.prod_add, multiset_map_finset_sum,
        multiset_prod_finset_sum]
      have h1V : (∏ r : Fin k, ((α r).edges1.map (fun e ↦ sym2Entry A (e.map (p.1 r).1))).prod) =
          ∏ r : Fin k, (((α r).edges1.map (Sym2.map (graftMixedInclV α β r))).map
            (fun e ↦ sym2Entry A (e.map (merge p)))).prod := by
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [Multiset.map_map]; congr 1
        refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ a b => simp only [Function.comp_apply, Sym2.map_mk, hmergeV]
      have h2V : (∏ r : Fin k, ((α r).edges2.map
            (fun e ↦ sym2Entry A (e.map (p.1 r).1) ^ 2 - (n : ℝ)⁻¹)).prod) =
          ∏ r : Fin k, (((α r).edges2.map (Sym2.map (graftMixedInclV α β r))).map
            (fun e ↦ sym2Entry A (e.map (merge p)) ^ 2 - (n : ℝ)⁻¹)).prod := by
        refine Finset.prod_congr rfl fun r _ ↦ ?_
        rw [Multiset.map_map]; congr 1
        refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ a b => simp only [Function.comp_apply, Sym2.map_mk, hmergeV]
      have h1S : (∏ s : Fin m, ((β s).edges1.map (fun e ↦ sym2Entry A (e.map (p.2 s)))).prod) =
          ∏ s : Fin m, (((β s).edges1.map (Sym2.map (graftMixedInclS α β s))).map
            (fun e ↦ sym2Entry A (e.map (merge p)))).prod := by
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        rw [Multiset.map_map]; congr 1
        refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ a b => simp only [Function.comp_apply, Sym2.map_mk, hmergeS]
      have h2S : (∏ s : Fin m, ((β s).edges2.map
            (fun e ↦ sym2Entry A (e.map (p.2 s)) ^ 2 - (n : ℝ)⁻¹)).prod) =
          ∏ s : Fin m, (((β s).edges2.map (Sym2.map (graftMixedInclS α β s))).map
            (fun e ↦ sym2Entry A (e.map (merge p)) ^ 2 - (n : ℝ)⁻¹)).prod := by
        refine Finset.prod_congr rfl fun s _ ↦ ?_
        rw [Multiset.map_map]; congr 1
        refine Multiset.map_congr rfl fun e _ ↦ ?_
        induction e using Sym2.ind with
        | _ a b => simp only [Function.comp_apply, Sym2.map_mk, hmergeS]
      rw [h1V, h2V, h1S, h2S]
      ring
  rw [h1]
  rw [← Finset.sum_fiberwise_of_maps_to
    (g := fun Φ ↦ Setoid.ker Φ)
    (t := Finset.univ.image (fun P : MixedIntersectionPattern α β ↦ P.1))
    (fun Φ hΦ ↦ by
      refine Finset.mem_image.mpr ⟨⟨Setoid.ker Φ,
        fun r u v huv ↦ (Finset.mem_filter.mp hΦ).2.2.1 r huv,
        fun s u v huv ↦ (Finset.mem_filter.mp hΦ).2.2.2 s huv⟩,
        Finset.mem_univ _, rfl⟩)]
  rw [Finset.sum_image (fun P₁ _ P₂ _ h ↦ Subtype.ext h)]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  symm
  refine Finset.sum_nbij
    (fun (ψ : Fin (((graftMixed α β).quotientBy P.1).numNonRoot + 1) ↪ Fin n) ↦
      fun u ↦ ψ (rootedQuotientMap P.1 u))
    ?_ ?_ ?_ ?_
  · intro ψ hψ
    have hψ0 : ψ 0 = i := (Finset.mem_filter.mp hψ).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩, ?_⟩
    · dsimp only; rw [rootedQuotientMap_zero, hψ0]
    · intro r u v huv
      exact P.2.1 r u v ((rootedQuotientMap_eq_iff P.1 _ _).mp (ψ.injective huv))
    · intro s u v huv
      exact P.2.2 s u v ((rootedQuotientMap_eq_iff P.1 _ _).mp (ψ.injective huv))
    · exact Setoid.ext fun u v ↦ by
        change (ψ (rootedQuotientMap P.1 u) = ψ (rootedQuotientMap P.1 v)) ↔ P.1.r u v
        rw [ψ.injective.eq_iff, rootedQuotientMap_eq_iff]
  · intro ψ₁ _ ψ₂ _ heq
    ext w
    obtain ⟨u, rfl⟩ := rootedQuotientMap_surjective P.1 w
    exact congrArg Fin.val (congrFun heq u)
  · intro Φ hΦ
    have hΦ0 : Φ 0 = i := (Finset.mem_filter.mp (Finset.mem_filter.mp hΦ).1).2.1
    have hker : Setoid.ker Φ = P.1 := (Finset.mem_filter.mp hΦ).2
    let liftF : Fin (((graftMixed α β).quotientBy P.1).numNonRoot + 1) → Fin n :=
      fun w ↦ Φ (Classical.choose (rootedQuotientMap_surjective P.1 w))
    have hlift : ∀ u, liftF (rootedQuotientMap P.1 u) = Φ u := by
      intro u
      have hq : rootedQuotientMap P.1
          (Classical.choose (rootedQuotientMap_surjective P.1 (rootedQuotientMap P.1 u))) =
          rootedQuotientMap P.1 u :=
        Classical.choose_spec (rootedQuotientMap_surjective P.1 (rootedQuotientMap P.1 u))
      have hr : P.1.r (Classical.choose (rootedQuotientMap_surjective P.1
          (rootedQuotientMap P.1 u))) u :=
        (rootedQuotientMap_eq_iff P.1 _ _).mp hq
      have hker_iff : ∀ a b, Φ a = Φ b ↔ P.1.r a b := fun a b ↦ by rw [← hker]; rfl
      exact (hker_iff _ _).mpr hr
    let ψ : Fin (((graftMixed α β).quotientBy P.1).numNonRoot + 1) ↪ Fin n :=
      ⟨liftF, by
        intro w₁ w₂ hEq
        obtain ⟨u₁, rfl⟩ := rootedQuotientMap_surjective P.1 w₁
        obtain ⟨u₂, rfl⟩ := rootedQuotientMap_surjective P.1 w₂
        rw [hlift, hlift] at hEq
        have hr : P.1.r u₁ u₂ := by rw [← hker]; exact hEq
        exact (rootedQuotientMap_eq_iff P.1 u₁ u₂).mpr hr⟩
    refine ⟨ψ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, funext hlift⟩
    change liftF 0 = i
    rw [← rootedQuotientMap_zero P.1, hlift, hΦ0]
  · intro ψ _
    simp only [VectorDiagram.quotientBy, Multiset.map_map]
    congr 1
    · congr 1
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ a b => rfl
    · congr 1
      refine Multiset.map_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with | _ a b => rfl

end Papers.arxiv_2404_07881
