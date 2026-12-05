module

public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2412_12413.ParsevalSymmetries

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Positivity

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Albert Senen-Cerda, "The suboptimality
   ratio of projective measurements restricted to low-rank subspaces", arXiv:2412.12413 (v1),
   https://arxiv.org/abs/2412.12413v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-!
# Parseval Frame Frequencies and Cycle-Factor Polynomial Counting

Formalization in Lean with standard axioms of canonical multiplicity frequencies, the frequency
domination partial order, and cycle-factor polynomial expansions from Appendix A.4 of Albert
Senen-Cerda, *"The suboptimality ratio of projective measurements restricted to low-rank
subspaces"*, `arXiv:2412.12413v1` (building on `Papers/arxiv_2412_12413/ParsevalSymmetries.lean`
and continued in `Papers/arxiv_2412_12413/ParsevalCounting.lean` and
`Papers/arxiv_2412_12413/ParsevalAsymptotics.lean`).

## Main declarations

- `Papers.arxiv_2412_12413.Frequency`,
  `Papers.arxiv_2412_12413.multFrequency`,
  `Papers.arxiv_2412_12413.doubleOrbitFrequency`,
  `Papers.arxiv_2412_12413.doubleOrbitFrequency_eq_iff`,
  `Papers.arxiv_2412_12413.card_doubleOrbit_le_pow`: canonical sorted nonincreasing frequency
  tuples in $\mathfrak{F}(k)$, injectivity of $f : G(k) \to \mathfrak{F}(k)$, and the uniform
  bound $|G(k)| \le k^k$ for $k \ge 1$.
- `Papers.arxiv_2412_12413.DominatesFrequency`,
  `Papers.arxiv_2412_12413.multSetOfDoubleOrbit`,
  `Papers.arxiv_2412_12413.biUnion_multSetOfDoubleOrbit`: frequency domination partial order
  $g \prec f$, restricted multiplicity profile sets $\mathcal{M}(k, d)[\Delta]$, and disjoint
  union decomposition $\mathcal{M}(k, l) = \bigsqcup_{\Delta \in G(k), n(\Delta) = l}
  \mathcal{M}(k, l)[\Delta]$.
- `Papers.arxiv_2412_12413.diagCycleWeight`,
  `Papers.arxiv_2412_12413.higherCycleWeight`: diagonal and higher-order cycle weights
  $W_\Delta(T)$ and $W_{d, \Delta}(T)$.

## Source correspondence

- Source TeX (`arXiv:2412.12413v1`),
  `Suboptimality-projective-measurements-restricted-low-rank-subspaces.tex`:
  - Appendix A.4 (`\label{secappendix:combinatorial}`, Definitions `\ref{def:frequency}` and
    `\ref{def:domination}`, Lemma `\ref{lem:disjoint_union_frequencies}`,
    Eqs. `\eqref{eqn:def_W_Delta}` and `\eqref{eqn:def_W_d_Delta}`): `Frequency`, `multFrequency`,
    `doubleOrbitFrequency`, `doubleOrbitFrequency_eq_iff`, `card_doubleOrbit_le_pow`,
    `DominatesFrequency`, `multSetOfDoubleOrbit`, `biUnion_multSetOfDoubleOrbit`,
    `diagCycleWeight`, `higherCycleWeight`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open scoped BigOperators ComplexConjugate InnerProductSpace Nat

namespace Papers.arxiv_2412_12413

open scoped Papers.arxiv_2412_12413

/-! ### Helper Bridges and Combinatorial Constructions -/

section Helpers

private lemma permVertex_eq {T r : ℕ} (π : Equiv.Perm (Fin (T * r))) (t : Fin T) (q : Fin r) :
    permVertex π t q = π (cycleBlockEquiv T r (t, q)) := rfl

private lemma cycleFactor_numDistinct_eq {m k : ℕ} (V : CycleFactor m k) :
    V.numDistinct = V.support.card := rfl

private lemma cycleFactor_isDiagonal_iff {m k : ℕ} (V : CycleFactor m k) :
    V.isDiagonal ↔ ∀ e ∈ V.edges, e.1 = e.2 := Iff.rfl

private lemma cycleFactor_mult_eq {m k : ℕ} (V : CycleFactor m k) (i : Fin m) :
    V.mult i = (V.edges.filter (·.1 = i)).card := rfl

private lemma expIndexCard_eq {T k : ℕ} (ℓ : ExpIndex T k) :
    expIndexCard ℓ = (expIndexSupport ℓ).card := rfl

private lemma expIndexMult_eq {T k : ℕ} (ℓ : ExpIndex T k) (t : Fin T) :
    expIndexMult ℓ t = (Finset.univ.filter fun j : Fin k ↦ ℓ j = t).card := rfl

private lemma expFactorData_support_eq {T r k : ℕ} (Γ : ExpFactorData T r k) :
    Γ.support = expIndexSupport Γ.index := rfl

private lemma iterate_finNext_val_aux {k : ℕ} (n : ℕ) (j : Fin k) :
    (finNext^[n] j).1 = (j.1 + n) % k := by
  induction n with
  | zero => simp [Nat.mod_eq_of_lt j.2]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    change ((finNext^[n] j).1 + 1) % k = (j.1 + (n + 1)) % k
    rw [ih, Nat.mod_add_mod, Nat.add_assoc]

private lemma exists_perm_eqOn {α : Type*} [Finite α]
    (S : Finset α) (f : α → α) (hf : Set.InjOn f S) :
    ∃ π : Equiv.Perm α, ∀ x ∈ S, π x = f x := by
  classical
  have : Fintype α := Fintype.ofFinite α
  let complE : { x : α // x ∉ S } ≃ { y : α // y ∉ S.image f } := Fintype.equivOfCardEq
    (by simp only [Fintype.card_subtype_compl, Fintype.card_coe, Finset.card_image_of_injOn hf])
  let g : α → α := fun x ↦ if hx : x ∈ S then f x else (complE ⟨x, hx⟩).1
  have hbij : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun x₁ x₂ h ↦ ?_, rfl⟩
    change (if hx : x₁ ∈ S then f x₁ else (complE ⟨x₁, hx⟩).1) =
      (if hx : x₂ ∈ S then f x₂ else (complE ⟨x₂, hx⟩).1) at h
    by_cases hx₁ : x₁ ∈ S <;> by_cases hx₂ : x₂ ∈ S
    · rw [dite_eq_left hx₁, dite_eq_left hx₂] at h; exact hf hx₁ hx₂ h
    · rw [dite_eq_left hx₁, dite_eq_right hx₂] at h
      exact absurd (h ▸ Finset.mem_image_of_mem f hx₁) (complE ⟨x₂, hx₂⟩).2
    · rw [dite_eq_right hx₁, dite_eq_left hx₂] at h
      exact absurd (h.symm ▸ Finset.mem_image_of_mem f hx₂) (complE ⟨x₁, hx₁⟩).2
    · rw [dite_eq_right hx₁, dite_eq_right hx₂] at h
      exact congrArg Subtype.val (complE.injective (Subtype.ext h))
  exact ⟨Equiv.ofBijective g hbij, fun x hx ↦
    (Equiv.ofBijective_apply g hbij x).trans (dite_eq_left hx)⟩

private lemma exists_fun_card_filter_eq_of_sum_eq {m k : ℕ} (κ : Fin m → ℕ)
    (hsum : ∑ x : Fin m, κ x = k) :
    ∃ u : Fin k → Fin m, ∀ x : Fin m, (Finset.univ.filter fun j : Fin k ↦ u j = x).card = κ x := by
  have hcard : Fintype.card (Σ x : Fin m, Fin (κ x)) = k := by simp [hsum]
  let e : Fin k ≃ Σ x : Fin m, Fin (κ x) := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun j ↦ (e j).1, fun x ↦ ?_⟩
  rw [← Fintype.card_subtype]
  refine (Fintype.card_congr ?_).trans (Fintype.card_fin (κ x))
  exact
    { toFun := fun ⟨j, hj⟩ ↦ ⟨(e j).2.1, (hj : (e j).1 = x) ▸ (e j).2.2⟩
      invFun := fun a ↦ ⟨e.symm ⟨x, a⟩, by simp⟩
      left_inv := fun ⟨j, hj⟩ ↦ Subtype.ext (e.injective (by
        rw [e.apply_symm_apply]
        rcases hx : e j with ⟨x', a⟩
        have hx' : x' = x := (congrArg Sigma.fst hx).symm.trans hj
        subst hx'
        have hval : (e j).2.1 = a.1 :=
          congrArg (fun p : Σ y : Fin m, Fin (κ y) ↦ p.2.1) hx
        exact Sigma.ext rfl (heq_of_eq (Fin.ext hval))))
      right_inv := fun a ↦ Fin.ext (by
        have h : e (e.symm ⟨x, a⟩) = ⟨x, a⟩ := e.apply_symm_apply ⟨x, a⟩
        exact congrArg (fun p : Σ x' : Fin m, Fin (κ x') ↦ p.2.1) h) }

private lemma finset_sort_map_equiv {α : Type*} (s : Finset α) (f : α → ℕ) :
    ∃ e : Fin s.card ≃ s,
      ∀ i : Fin s.card, f (e i).1 = ((s.val.map f).sort (· ≥ ·))[i.1]'(by simp) := by
  classical
  set L : List ℕ := (s.val.map f).sort (· ≥ ·)
  have hL_len : L.length = s.card := by simp [L]
  obtain ⟨l₀, hl₀⟩ := Quotient.exists_rep s.val
  have hl₀_nodup : l₀.Nodup := by
    have hs := s.nodup; rw [← hl₀] at hs; exact Multiset.coe_nodup.mp hs
  have hperm : List.Perm L (l₀.map f) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← hl₀]; rfl
  have hcomp : Relation.Comp (fun x1 x2 ↦ x1 = List.map f x2) List.Perm L l₀ :=
    (List.eq_map_comp_perm f).symm ▸ hperm
  obtain ⟨l₁, hl₁_map, hl₁_perm⟩ := hcomp
  have hl₁_nodup : l₁.Nodup := hl₁_perm.nodup_iff.mpr hl₀_nodup
  have hl₁_len : l₁.length = s.card := by rw [← List.length_map f, ← hl₁_map, hL_len]
  have hl₁_mem : ∀ x, x ∈ l₁ ↔ x ∈ s := fun x ↦ by
    rw [hl₁_perm.mem_iff, ← Finset.mem_val, ← hl₀]
    exact Multiset.mem_coe
  let g : Fin s.card → s := fun i ↦
    ⟨l₁[i.1]'(Nat.lt_of_lt_of_eq i.2 hl₁_len.symm), (hl₁_mem _).mp (List.getElem_mem _)⟩
  have hbij : Function.Bijective g := by
    refine (Fintype.bijective_iff_injective_and_card g).mpr ⟨fun i₁ i₂ h ↦ ?_, by simp⟩
    exact Fin.ext (hl₁_nodup.getElem_inj_iff.mp (congrArg Subtype.val h))
  refine ⟨Equiv.ofBijective g hbij, fun i ↦ ?_⟩
  change f l₁[i.1] = L[i.1]
  calc f l₁[i.1] = (l₁.map f)[i.1]'(by simp [hl₁_len]) := (List.getElem_map f).symm
    _ = L[i.1] := by simp only [hl₁_map]

end Helpers

/-! ### Frequencies and Frequency Domination (Appendix A.4) -/

section CombinatorialFrequencies

/-- Canonical sorted nonincreasing multiplicity tuple $f = (f_0, \dots, f_{k-1})$ of length $k$
summing to $k$. -/
@[ext]
structure Frequency (k : ℕ) where
  /-- Nonincreasing multiplicity tuple $(f_0, \dots, f_{k-1})$ summing to $k$. -/
  val : Fin k → ℕ
  antitone : Antitone val
  sum_eq : ∑ i : Fin k, val i = k
  deriving DecidableEq

instance (k : ℕ) : Fintype (Frequency k) :=
  Fintype.ofInjective
    (fun f : Frequency k ↦ fun i : Fin k ↦
      (⟨f.val i, Nat.lt_succ_of_le
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq
          f.sum_eq)⟩ : Fin (k + 1)))
    fun _ _ h ↦ Frequency.ext (funext fun i ↦ congrArg Fin.val (congrFun h i))

/-- Default frequency tuple $(k, 0, \dots, 0)$ used outside the $\sum \kappa_i = k$ locus. -/
def defaultFrequency (k : ℕ) : Frequency k where
  val := fun i : Fin k ↦ if i.1 = 0 then k else 0
  antitone := fun i j hij ↦ by
    dsimp only
    have hij' : i.1 ≤ j.1 := Fin.le_def.mp hij
    split_ifs <;> omega
  sum_eq := by
    cases k with
    | zero => simp
    | succ k' => rw [Fin.sum_univ_succ]; simp

/-- Nonincreasing list of strictly positive entries of
$\kappa : \mathrm{Fin}\, m \to \mathbb{N}$. -/
def sortedPosList {m : ℕ} (κ : Fin m → ℕ) : List ℕ :=
  ((Finset.univ.val.map κ).filter (0 < ·)).sort (· ≥ ·)

private lemma sortedPosList_eq_sort_filter {m : ℕ} (κ : Fin m → ℕ) :
    sortedPosList κ =
      ((Finset.univ.filter fun i : Fin m ↦ 0 < κ i).val.map κ).sort (· ≥ ·) := by
  rw [sortedPosList, Finset.filter_val, Multiset.filter_map]; rfl

private lemma sortedPosList_length {m : ℕ} (κ : Fin m → ℕ) :
    (sortedPosList κ).length = (Finset.univ.filter fun i : Fin m ↦ 0 < κ i).card := by
  rw [sortedPosList_eq_sort_filter, Multiset.length_sort, Multiset.card_map, Finset.card_val]

private lemma sortedPosList_sum {m : ℕ} (κ : Fin m → ℕ) :
    (sortedPosList κ).sum = ∑ i : Fin m, κ i := by
  rw [sortedPosList_eq_sort_filter]
  have hcoe : ((↑(((Finset.univ.filter fun i : Fin m ↦ 0 < κ i).val.map κ).sort (· ≥ ·)) :
      Multiset ℕ)) = (Finset.univ.filter fun i : Fin m ↦ 0 < κ i).val.map κ :=
    Multiset.sort_eq _ _
  rw [← Multiset.sum_coe, hcoe]
  change ∑ i ∈ Finset.univ.filter fun i : Fin m ↦ 0 < κ i, κ i = ∑ i : Fin m, κ i
  refine Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi
  exact hi

private lemma sortedPosList_pos {m : ℕ} (κ : Fin m → ℕ) {x : ℕ} (hx : x ∈ sortedPosList κ) :
    0 < x := by
  rw [sortedPosList, Multiset.mem_sort, Multiset.mem_filter] at hx
  exact hx.2

private lemma sortedPosList_length_le {m k : ℕ} (κ : Fin m → ℕ) (hsum : ∑ i : Fin m, κ i = k) :
    (sortedPosList κ).length ≤ k := by
  calc (sortedPosList κ).length
      = ∑ _ ∈ Finset.univ.filter fun i : Fin m ↦ 0 < κ i, 1 := by
          rw [sortedPosList_length]; simp
    _ ≤ ∑ i ∈ Finset.univ.filter fun i : Fin m ↦ 0 < κ i, κ i :=
        Finset.sum_le_sum fun i hi ↦ (Finset.mem_filter.mp hi).2
    _ ≤ ∑ i : Fin m, κ i := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
    _ = k := hsum

theorem sortedPosList_antitone {m : ℕ} (κ : Fin m → ℕ) :
    Antitone (fun j : ℕ ↦ (sortedPosList κ).getD j 0) := by
  intro i j hij
  dsimp only
  by_cases hj : j < (sortedPosList κ).length
  · have hi : i < (sortedPosList κ).length := lt_of_le_of_lt hij hj
    rw [List.getD_eq_getElem _ _ hi, List.getD_eq_getElem _ _ hj]
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp (Multiset.pairwise_sort _ (· ≥ ·)) i j hi hj hlt
  · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj)]
    exact Nat.zero_le _

private lemma sum_fin_getD_eq_sum {k : ℕ} (L : List ℕ) (hlen : L.length ≤ k) :
    ∑ j : Fin k, L.getD j.1 0 = L.sum := by
  have hsplit : ∑ j : Fin k, L.getD j.1 0 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < L.length), L.getD j.1 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j _ hj ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj
    exact List.getD_eq_default _ _ hj
  rw [hsplit]
  have hbij : ∑ j ∈ Finset.univ.filter (fun j : Fin k ↦ j.1 < L.length), L.getD j.1 0 =
      ∑ i : Fin L.length, L[i.1] := by
    refine Finset.sum_bij (fun j hj ↦ ⟨j.1, (Finset.mem_filter.mp hj).2⟩)
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      (fun i _ ↦ ⟨⟨i.1, lt_of_lt_of_le i.2 hlen⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩, rfl⟩)
      fun j hj ↦ List.getD_eq_getElem _ _ (Finset.mem_filter.mp hj).2
  rw [hbij, ← List.sum_ofFn]
  congr 1
  exact List.ext_getElem (by simp) fun i _ _ ↦ by simp

theorem multFrequency_sum_eq {m k : ℕ} (κ : Fin m → ℕ) (hsum : ∑ i : Fin m, κ i = k) :
    ∑ j : Fin k, (sortedPosList κ).getD j.1 0 = k :=
  (sum_fin_getD_eq_sum (sortedPosList κ) (sortedPosList_length_le κ hsum)).trans
    ((sortedPosList_sum κ).trans hsum)

/-- Canonical sorted nonincreasing frequency tuple $f(\kappa) \in \mathfrak{F}(k)$ associated to a
multiplicity vector $\kappa : \mathrm{Fin}\, m \to \mathbb{N}$. -/
def multFrequency {m k : ℕ} (κ : Fin m → ℕ) : Frequency k :=
  if hsum : ∑ i : Fin m, κ i = k then
    { val := fun j : Fin k ↦ (sortedPosList κ).getD j.1 0
      antitone := fun _ _ hij ↦ sortedPosList_antitone κ hij
      sum_eq := multFrequency_sum_eq κ hsum }
  else
    defaultFrequency k

theorem multFrequency_def {m k : ℕ} (κ : Fin m → ℕ) :
    multFrequency κ =
      if hsum : ∑ i : Fin m, κ i = k then
        { val := fun j : Fin k ↦ (sortedPosList κ).getD j.1 0
          antitone := fun _ _ hij ↦ sortedPosList_antitone κ hij
          sum_eq := multFrequency_sum_eq κ hsum }
      else
        defaultFrequency k := rfl

theorem multFrequency_apply_of_sum_eq {m k : ℕ} {κ : Fin m → ℕ}
    (hsum : ∑ i : Fin m, κ i = k) (j : Fin k) :
    (multFrequency κ).val j = (sortedPosList κ).getD j.1 0 := by
  rw [multFrequency_def, dite_eq_left hsum]

private lemma filter_pos_map_multFrequency {m k : ℕ} {κ : Fin m → ℕ}
    (hsum : ∑ i : Fin m, κ i = k) :
    ((Finset.univ.val.map (@multFrequency m k κ).val).filter (0 < ·)) =
      ((Finset.univ.val.map κ).filter (0 < ·)) := by
  have hofFn : List.ofFn (@multFrequency m k κ).val =
      sortedPosList κ ++ List.replicate (k - (sortedPosList κ).length) 0 := by
    have hlen := sortedPosList_length_le κ hsum
    refine List.ext_getElem (by simp; omega) fun i _ _ ↦ ?_
    simp only [List.getElem_ofFn, multFrequency_apply_of_sum_eq hsum]
    by_cases hi : i < (sortedPosList κ).length
    · rw [List.getD_eq_getElem _ _ hi, List.getElem_append_left hi]
    · have hi_ge : (sortedPosList κ).length ≤ i := Nat.le_of_not_lt hi
      rw [List.getD_eq_default _ _ hi_ge, List.getElem_append_right hi_ge, List.getElem_replicate]
  have hcoe : (Finset.univ : Finset (Fin k)).val.map (@multFrequency m k κ).val =
      ↑(List.ofFn (@multFrequency m k κ).val) := by
    change Multiset.map (@multFrequency m k κ).val ↑(List.finRange k) =
      ↑(List.ofFn (@multFrequency m k κ).val)
    rw [Multiset.map_coe, List.ofFn_eq_map]
  rw [hcoe, hofFn]
  have hfilt : Multiset.filter (0 < ·)
      ((sortedPosList κ : Multiset ℕ) +
        (List.replicate (k - (sortedPosList κ).length) 0 : Multiset ℕ)) =
      ↑(sortedPosList κ) := by
    rw [Multiset.filter_add]
    have h1 : Multiset.filter (0 < ·) (↑(sortedPosList κ) : Multiset ℕ) = ↑(sortedPosList κ) :=
      Multiset.filter_eq_self.mpr fun x hx ↦ sortedPosList_pos κ (Multiset.mem_coe.mp hx)
    have h2 : Multiset.filter (0 < ·)
        (↑(List.replicate (k - (sortedPosList κ).length) 0) : Multiset ℕ) = 0 := by
      rw [Multiset.filter_eq_nil]
      intro x hx
      have hx0 := (List.mem_replicate.mp (Multiset.mem_coe.mp hx)).2
      omega
    rw [h1, h2, add_zero]
  rw [← Multiset.coe_add, hfilt]
  exact Multiset.sort_eq _ _

theorem multFrequency_eq_iff_posMultiset_eq {m₁ m₂ k : ℕ} {κ₁ : Fin m₁ → ℕ} {κ₂ : Fin m₂ → ℕ}
    (h₁ : ∑ i : Fin m₁, κ₁ i = k) (h₂ : ∑ i : Fin m₂, κ₂ i = k) :
    @multFrequency m₁ k κ₁ = @multFrequency m₂ k κ₂ ↔
      ((Finset.univ.val.map κ₁).filter (0 < ·)) = ((Finset.univ.val.map κ₂).filter (0 < ·)) := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ ?_⟩
  · rw [← filter_pos_map_multFrequency h₁, ← filter_pos_map_multFrequency h₂, heq]
  · ext j
    rw [multFrequency_apply_of_sum_eq h₁, multFrequency_apply_of_sum_eq h₂]
    have hs : sortedPosList κ₁ = sortedPosList κ₂ := by simp only [sortedPosList, heq]
    rw [hs]

theorem card_pos_multFrequency_eq {m k : ℕ} {κ : Fin m → ℕ} (hsum : ∑ i : Fin m, κ i = k) :
    (Finset.univ.filter fun j : Fin k ↦ 0 < (@multFrequency m k κ).val j).card =
      (Finset.univ.filter fun i : Fin m ↦ 0 < κ i).card := by
  have h1 : (Finset.univ.filter fun j : Fin k ↦ 0 < (@multFrequency m k κ).val j).card =
      ((Finset.univ.val.map (@multFrequency m k κ).val).filter (0 < ·)).card := by
    change ((Finset.univ.filter fun j : Fin k ↦ 0 < (@multFrequency m k κ).val j).val).card = _
    rw [Finset.filter_val, Multiset.filter_map, Multiset.card_map]; rfl
  have h2 : (Finset.univ.filter fun i : Fin m ↦ 0 < κ i).card =
      ((Finset.univ.val.map κ).filter (0 < ·)).card := by
    change ((Finset.univ.filter fun i : Fin m ↦ 0 < κ i).val).card = _
    rw [Finset.filter_val, Multiset.filter_map, Multiset.card_map]; rfl
  rw [h1, h2, filter_pos_map_multFrequency hsum]

private lemma exists_multFrequencySupportEquiv {m k : ℕ} (κ : Fin m → ℕ)
    (hsum : ∑ i : Fin m, κ i = k) :
    ∃ e : { j : Fin k // 0 < (@multFrequency m k κ).val j } ≃ { i : Fin m // 0 < κ i },
      ∀ j, κ (e j).1 = (@multFrequency m k κ).val j.1 := by
  classical
  set S : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ 0 < κ i
  have hcard : S.card = (sortedPosList κ).length := (sortedPosList_length κ).symm
  have hlen : S.card ≤ k := hcard ▸ sortedPosList_length_le κ hsum
  obtain ⟨eS, heS⟩ := finset_sort_map_equiv S κ
  let eJ : { j : Fin k // 0 < (@multFrequency m k κ).val j } ≃ Fin S.card :=
    { toFun := fun ⟨j, hj⟩ ↦ ⟨j.1, by
        rw [multFrequency_apply_of_sum_eq hsum] at hj
        by_contra hnot
        rw [List.getD_eq_default _ _ (by omega)] at hj
        omega⟩
      invFun := fun ⟨i, hi⟩ ↦ ⟨⟨i, lt_of_lt_of_le hi hlen⟩, by
        rw [multFrequency_apply_of_sum_eq hsum, List.getD_eq_getElem _ _ (hcard ▸ hi)]
        exact sortedPosList_pos κ (List.getElem_mem _)⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  refine ⟨(eJ.trans eS).trans (Equiv.subtypeEquivRight fun i ↦ by simp [S]), fun j ↦ ?_⟩
  change κ (eS (eJ j)).1 = (@multFrequency m k κ).val j.1
  rw [heS, multFrequency_apply_of_sum_eq hsum]
  have hlist : ((Multiset.map κ S.val).sort (· ≥ ·)) = sortedPosList κ := by
    dsimp only [sortedPosList, S]
    rw [Finset.filter_val, Multiset.filter_map]; rfl
  have hlt : (eJ j).1 < (sortedPosList κ).length := hcard ▸ (eJ j).2
  change ((Multiset.map κ S.val).sort (· ≥ ·))[(eJ j).1] = (sortedPosList κ).getD (eJ j).1 0
  rw [List.getD_eq_getElem _ _ hlt]
  simp only [hlist]

private lemma multFrequency_self {k : ℕ} (u : Frequency k) : multFrequency u.val = u := by
  ext j
  rw [multFrequency_apply_of_sum_eq u.sum_eq]
  have hsort : ((Finset.univ : Finset (Fin k)).val.map u.val).sort (· ≥ ·) = List.ofFn u.val := by
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h2 h1)
      (Multiset.pairwise_sort _ _) ?_ ?_
    · rw [List.pairwise_iff_getElem]
      intro a b _ _ hab
      simp only [List.getElem_ofFn]
      exact u.antitone (Fin.le_def.mpr hab.le)
    · rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
      change Multiset.map u.val ↑(List.finRange k) = ↑(List.ofFn u.val)
      rw [Multiset.map_coe, List.ofFn_eq_map]
  let L := (List.ofFn u.val).filter (0 < ·)
  have hfilt : sortedPosList u.val = L := by
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h2 h1)
      (Multiset.pairwise_sort _ _) ?_ ?_
    · dsimp only [L]
      rw [← hsort]
      exact (Multiset.pairwise_sort _ (· ≥ ·)).filter _
    · dsimp only [sortedPosList, L]
      rw [← Multiset.coe_eq_coe, Multiset.sort_eq, ← Multiset.filter_coe]
      change Multiset.filter (fun x ↦ 0 < x) (Multiset.map u.val Finset.univ.val) =
        Multiset.filter (fun x ↦ 0 < x) ↑(List.ofFn u.val)
      rw [← Multiset.sort_eq (Multiset.map u.val Finset.univ.val) (· ≥ ·), hsort]
  rw [hfilt]
  have hL_perm : List.Perm (List.ofFn u.val)
      (L ++ List.replicate (k - L.length) 0) := by
    rw [← Multiset.coe_eq_coe]
    have hsplit : (↑(List.ofFn u.val) : Multiset ℕ) =
        (↑(List.ofFn u.val) : Multiset ℕ).filter (0 < ·) +
          (↑(List.ofFn u.val) : Multiset ℕ).filter (¬ 0 < ·) :=
      (Multiset.filter_add_not (0 < ·) _).symm
    have hpos_eq : (↑(List.ofFn u.val) : Multiset ℕ).filter (0 < ·) = ↑L := by
      simp [L, Multiset.filter_coe]
    have hneg_eq : (↑(List.ofFn u.val) : Multiset ℕ).filter (¬ 0 < ·) =
        Multiset.replicate (k - L.length) 0 := by
      have hcard_neg :
          ((↑(List.ofFn u.val) : Multiset ℕ).filter (¬ 0 < ·)).card = k - L.length := by
        have hc := congrArg Multiset.card hsplit
        rw [Multiset.card_add, hpos_eq, Multiset.coe_card, Multiset.coe_card,
          List.length_ofFn] at hc
        omega
      rw [← hcard_neg]
      refine Multiset.eq_replicate.mpr ⟨rfl, fun x hx ↦ ?_⟩
      have hx' := (Multiset.mem_filter.mp hx).2
      omega
    rw [hsplit, hpos_eq, hneg_eq, ← Multiset.coe_replicate, ← Multiset.coe_add]
  have hL_pair : List.Pairwise (· ≥ ·) (L ++ List.replicate (k - L.length) 0) := by
    refine List.pairwise_append.mpr ⟨?_, ?_, fun x _ y hy ↦ ?_⟩
    · dsimp only [L]
      rw [← hsort]
      exact (Multiset.pairwise_sort _ (· ≥ ·)).filter _
    · exact List.pairwise_replicate.mpr (Or.inr le_rfl)
    · rw [(List.mem_replicate.mp hy).2]
      exact Nat.zero_le x
  have hofFn_eq : List.ofFn u.val = L ++ List.replicate (k - L.length) 0 := by
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ Nat.le_antisymm h2 h1)
      ?_ hL_pair hL_perm
    rw [← hsort]
    exact Multiset.pairwise_sort _ _
  have hval : u.val j = (L ++ List.replicate (k - L.length) 0)[j.1]'(by
      rw [← hofFn_eq, List.length_ofFn]; exact j.2) := by
    have h0 : u.val j = (List.ofFn u.val)[j.1]'(by simp) :=
      (List.getElem_ofFn (f := u.val) (i := j.1) (h := by simp)).symm
    simp only [hofFn_eq] at h0
    exact h0
  rw [hval]
  by_cases hj : j.1 < L.length
  · rw [List.getD_eq_getElem _ _ hj, List.getElem_append_left hj]
  · have hj_ge : L.length ≤ j.1 := Nat.le_of_not_lt hj
    rw [List.getD_eq_default _ _ hj_ge, List.getElem_append_right hj_ge, List.getElem_replicate]

theorem multFrequency_expIndexMult_permIndexAct {T k : ℕ} (g : Equiv.Perm (Fin k))
    (ℓ : ExpIndex T k) :
    @multFrequency T k (expIndexMult (permIndexAct g ℓ)) =
      @multFrequency T k (expIndexMult ℓ) := by
  congr 1; ext t; exact expIndexMult_permIndexAct g ℓ t

theorem multFrequency_expIndexMult_blockPermAct {T k : ℕ} (h : Equiv.Perm (Fin T))
    (ℓ : ExpIndex T k) :
    @multFrequency T k (expIndexMult (blockPermAct h ℓ)) =
      @multFrequency T k (expIndexMult ℓ) := by
  rw [multFrequency_eq_iff_posMultiset_eq (sum_expIndexMult _) (sum_expIndexMult _)]
  congr 1
  have huniv : (Finset.univ : Finset (Fin T)).val.map h = Finset.univ.val :=
    congrArg Finset.val (Finset.map_univ_equiv h)
  conv_lhs => rw [← huniv, Multiset.map_map]
  exact Multiset.map_congr rfl fun t _ ↦ by simp [expIndexMult_blockPermAct]

theorem doubleOrbitFrequency_sound {T k : ℕ} (γ₁ γ₂ : PermOrbit T k)
    (h : (MulAction.orbitRel (Equiv.Perm (Fin T)) (PermOrbit T k)).r γ₁ γ₂) :
    Quotient.liftOn' γ₁ (fun ℓ ↦ @multFrequency T k (expIndexMult ℓ))
      (fun _ _ ⟨g, hg⟩ ↦ by
        dsimp only at hg; rw [← hg]; exact multFrequency_expIndexMult_permIndexAct g _) =
    Quotient.liftOn' γ₂ (fun ℓ ↦ @multFrequency T k (expIndexMult ℓ))
      (fun _ _ ⟨g, hg⟩ ↦ by
        dsimp only at hg; rw [← hg]; exact multFrequency_expIndexMult_permIndexAct g _) := by
  obtain ⟨h', hh⟩ := h
  induction γ₁ using Quotient.inductionOn' with | h ℓ₁ =>
  induction γ₂ using Quotient.inductionOn' with | h ℓ₂ =>
  obtain ⟨g, hg⟩ := Quotient.exact (hh : h' • Quotient.mk'' ℓ₂ = Quotient.mk'' ℓ₁)
  have hg' : permIndexAct g ℓ₁ = blockPermAct h' ℓ₂ := hg
  calc @multFrequency T k (expIndexMult ℓ₁)
      = @multFrequency T k (expIndexMult (permIndexAct g ℓ₁)) :=
        (multFrequency_expIndexMult_permIndexAct g ℓ₁).symm
    _ = @multFrequency T k (expIndexMult (blockPermAct h' ℓ₂)) :=
        congrArg (fun x ↦ @multFrequency T k (expIndexMult x)) hg'
    _ = @multFrequency T k (expIndexMult ℓ₂) :=
        multFrequency_expIndexMult_blockPermAct h' ℓ₂

/-- Canonical frequency $f(\Delta) \in \mathfrak{F}(k)$ associated to a double orbit
$\Delta \in G(k)$. -/
def doubleOrbitFrequency {T k : ℕ} (Δ : DoubleOrbit T k) : Frequency k :=
  Quotient.liftOn' Δ
    (fun γ : PermOrbit T k ↦ Quotient.liftOn' γ (fun ℓ ↦ @multFrequency T k (expIndexMult ℓ))
      fun _ _ ⟨g, hg⟩ ↦ by
        dsimp only at hg; rw [← hg]; exact multFrequency_expIndexMult_permIndexAct g _)
    (@doubleOrbitFrequency_sound T k)

theorem doubleOrbitFrequency_def {T k : ℕ} (Δ : DoubleOrbit T k) :
    doubleOrbitFrequency Δ =
      Quotient.liftOn' Δ
        (fun γ : PermOrbit T k ↦ Quotient.liftOn' γ (fun ℓ ↦ @multFrequency T k (expIndexMult ℓ))
          fun _ _ ⟨g, hg⟩ ↦ by
            dsimp only at hg; rw [← hg]; exact multFrequency_expIndexMult_permIndexAct g _)
        (@doubleOrbitFrequency_sound T k) := rfl

@[simp]
theorem doubleOrbitFrequency_mk {T k : ℕ} (ℓ : ExpIndex T k) :
    doubleOrbitFrequency (Quotient.mk'' (Quotient.mk'' ℓ : PermOrbit T k) : DoubleOrbit T k) =
      multFrequency (expIndexMult ℓ) := rfl

theorem doubleOrbitFrequency_of_toDoubleOrbit {T r k : ℕ} {Γ : ExpFactorData T r k}
    {Δ : DoubleOrbit T k} (hΓ : Γ.toDoubleOrbit = Δ) :
    doubleOrbitFrequency Δ = multFrequency (expIndexMult Γ.index) := by
  rw [← hΓ, ExpFactorData.toDoubleOrbit_def, doubleOrbitFrequency_mk]

/-- Double orbits $\Delta_1, \Delta_2 \in G(k)$ coincide if and only if they have the same
frequency $f(\Delta_1) = f(\Delta_2)$. -/
theorem doubleOrbitFrequency_eq_iff {T k : ℕ} (Δ₁ Δ₂ : DoubleOrbit T k) :
    doubleOrbitFrequency Δ₁ = doubleOrbitFrequency Δ₂ ↔ Δ₁ = Δ₂ := by
  refine ⟨fun hfreq ↦ ?_, fun h ↦ congrArg doubleOrbitFrequency h⟩
  induction Δ₁ using Quotient.inductionOn' with | h γ₁ =>
  induction γ₁ using Quotient.inductionOn' with | h ℓ₁ =>
  induction Δ₂ using Quotient.inductionOn' with | h γ₂ =>
  induction γ₂ using Quotient.inductionOn' with | h ℓ₂ =>
  rw [doubleOrbitFrequency_mk, doubleOrbitFrequency_mk] at hfreq
  obtain ⟨e₁, he₁⟩ := exists_multFrequencySupportEquiv (expIndexMult ℓ₁) (sum_expIndexMult ℓ₁)
  obtain ⟨e₂, he₂⟩ := exists_multFrequencySupportEquiv (expIndexMult ℓ₂) (sum_expIndexMult ℓ₂)
  let eCast : { j : Fin k // 0 < (multFrequency (expIndexMult ℓ₁)).val j } ≃
      { j : Fin k // 0 < (multFrequency (expIndexMult ℓ₂)).val j } :=
    Equiv.subtypeEquivRight fun j ↦ by rw [hfreq]
  let ψ : { t : Fin T // 0 < expIndexMult ℓ₁ t } ≃ { t : Fin T // 0 < expIndexMult ℓ₂ t } :=
    (e₁.symm.trans eCast).trans e₂
  have hψ_mult : ∀ t : { t : Fin T // 0 < expIndexMult ℓ₁ t },
      expIndexMult ℓ₂ (ψ t).1 = expIndexMult ℓ₁ t.1 := fun t ↦ by
    have h2 := he₂ (eCast (e₁.symm t))
    have h1 := he₁ (e₁.symm t)
    simp only [Equiv.apply_symm_apply] at h1
    have hfreq_at : (multFrequency (expIndexMult ℓ₂)).val (eCast (e₁.symm t)).1 =
        (multFrequency (expIndexMult ℓ₁)).val (e₁.symm t).1 :=
      congrArg (fun f : Frequency k ↦ f.val (e₁.symm t).1) hfreq.symm
    change expIndexMult ℓ₂ (e₂ (eCast (e₁.symm t))).1 = expIndexMult ℓ₁ t.1
    rw [h2, hfreq_at, ← h1]
  let S₁ : Finset (Fin T) := expIndexSupport ℓ₁
  let fMap : Fin T → Fin T := fun t ↦
    if ht : t ∈ S₁ then (ψ ⟨t, (mem_expIndexSupport_iff_pos_mult ℓ₁ t).mp ht⟩).1 else t
  have hinj : Set.InjOn fMap S₁ := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have h1 : fMap t₁ = (ψ ⟨t₁, (mem_expIndexSupport_iff_pos_mult ℓ₁ t₁).mp ht₁⟩).1 :=
      dite_eq_left ht₁
    have h2 : fMap t₂ = (ψ ⟨t₂, (mem_expIndexSupport_iff_pos_mult ℓ₁ t₂).mp ht₂⟩).1 :=
      dite_eq_left ht₂
    rw [h1, h2] at heq
    exact congrArg Subtype.val (ψ.injective (Subtype.ext heq))
  obtain ⟨h, hh⟩ := exists_perm_eqOn S₁ fMap hinj
  rw [Quotient.eq'', MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine ⟨h.symm, ?_⟩
  rw [permOrbit_smul_mk, permOrbit_eq_iff_expIndexMult_eq]
  intro t
  rw [expIndexMult_blockPermAct, Equiv.symm_symm]
  by_cases ht : t ∈ S₁
  · have hht : h t = (ψ ⟨t, (mem_expIndexSupport_iff_pos_mult ℓ₁ t).mp ht⟩).1 :=
      (hh t ht).trans (dite_eq_left ht)
    rw [hht]
    exact hψ_mult ⟨t, (mem_expIndexSupport_iff_pos_mult ℓ₁ t).mp ht⟩
  · have ht₂ : h t ∉ expIndexSupport ℓ₂ := fun hmem ↦ by
      obtain ⟨s, hs⟩ := ψ.surjective ⟨h t, (mem_expIndexSupport_iff_pos_mult ℓ₂ (h t)).mp hmem⟩
      have hs_mem : s.1 ∈ S₁ := (mem_expIndexSupport_iff_pos_mult ℓ₁ s.1).mpr s.2
      have hhs : h s.1 = h t :=
        (hh s.1 hs_mem).trans ((dite_eq_left hs_mem).trans (congrArg Subtype.val hs))
      exact ht (h.injective hhs ▸ hs_mem)
    rw [expIndexMult_eq_zero_of_notMem_support ℓ₂ ht₂,
      expIndexMult_eq_zero_of_notMem_support ℓ₁ ht]

/-- Upper bound $|G(k)| \le k^k$ on the number of double orbits for $k \ge 1$. -/
theorem card_doubleOrbit_le_pow {T k : ℕ} (hk : 1 ≤ k) :
    Fintype.card (DoubleOrbit T k) ≤ k ^ k := by
  let i₀ : Fin k := ⟨0, hk⟩
  have hpos_i₀ : ∀ f : Frequency k, 0 < f.val i₀ := fun f ↦ by
    by_contra hle
    have hz : f.val i₀ = 0 := by omega
    have hall : ∀ j : Fin k, f.val j = 0 := fun j ↦ by
      have hij : i₀ ≤ j := Fin.le_def.mpr (Nat.zero_le j.1)
      have := f.antitone hij
      omega
    have hs := f.sum_eq
    simp [hall] at hs
    omega
  let encode : Frequency k → (Fin k → Fin k) := fun f i ↦
    if hi : i.1 = 0 then
      ⟨f.val i - 1, by
        have hle : f.val i ≤ k :=
          (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)).trans_eq f.sum_eq
        omega⟩
    else
      ⟨f.val i, by
        have hi0 : i₀ < i := Fin.lt_def.mpr (Nat.pos_of_ne_zero hi)
        have hsum2 : f.val i₀ + f.val i ≤ k := by
          calc f.val i₀ + f.val i
              = ∑ j ∈ ({i₀, i} : Finset (Fin k)), f.val j :=
                  (Finset.sum_pair (ne_of_lt hi0)).symm
            _ ≤ ∑ j : Fin k, f.val j := Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
            _ = k := f.sum_eq
        have hp0 := hpos_i₀ f
        omega⟩
  have henc_inj : Function.Injective encode := by
    intro f₁ f₂ h
    ext i
    have hi := congrArg Fin.val (congrFun h i)
    by_cases h0 : i.1 = 0
    · simp only [encode, dite_eq_left h0] at hi
      have hi_eq : i = i₀ := Fin.ext h0
      rw [hi_eq] at hi ⊢
      have hp1 := hpos_i₀ f₁
      have hp2 := hpos_i₀ f₂
      omega
    · simpa [encode, dite_eq_right h0] using hi
  have hfreq_inj : Function.Injective (doubleOrbitFrequency (T := T) (k := k)) :=
    fun _ _ h ↦ (doubleOrbitFrequency_eq_iff _ _).mp h
  calc Fintype.card (DoubleOrbit T k)
      ≤ Fintype.card (Fin k → Fin k) :=
        Fintype.card_le_of_injective _ (henc_inj.comp hfreq_inj)
    _ = k ^ k := by simp

/-- Domination partial order $g \prec f$ on frequencies in $\mathfrak{F}(k)$: there exists a
partition map $p : \mathrm{Fin}\, k \to \mathrm{Fin}\, k$ grouping the coordinates of $g$ so that
$f_j = \sum_{i \in p^{-1}(j)} g_i$ for every $j \in \mathrm{Fin}\, k$. -/
def DominatesFrequency {k : ℕ} (g f : Frequency k) : Prop :=
  ∃ p : Fin k → Fin k, ∀ j : Fin k,
    f.val j = ∑ i ∈ Finset.univ.filter fun i : Fin k ↦ p i = j, g.val i

theorem dominatesFrequency_def {k : ℕ} (g f : Frequency k) :
    DominatesFrequency g f ↔
      ∃ p : Fin k → Fin k, ∀ j : Fin k,
        f.val j = ∑ i ∈ Finset.univ.filter fun i : Fin k ↦ p i = j, g.val i := Iff.rfl

instance instDecidableRelDominatesFrequency (k : ℕ) :
    DecidableRel (DominatesFrequency (k := k)) :=
  fun _ _ ↦ Fintype.decidableExistsFintype

theorem dominatesFrequency_refl {k : ℕ} (f : Frequency k) : DominatesFrequency f f :=
  ⟨id, fun j ↦ by simp [Finset.filter_eq']⟩

theorem dominatesFrequency_trans {k : ℕ} {h g f : Frequency k}
    (h1 : DominatesFrequency h g) (h2 : DominatesFrequency g f) :
    DominatesFrequency h f := by
  obtain ⟨p₁, hp₁⟩ := h1
  obtain ⟨p₂, hp₂⟩ := h2
  refine ⟨p₂ ∘ p₁, fun j ↦ ?_⟩
  rw [hp₂ j]
  simp_rw [hp₁]
  rw [← Finset.sum_biUnion]
  · congr 1; ext i
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.comp_apply]
    exact ⟨fun ⟨a, ha1, ha2⟩ ↦ ha2 ▸ ha1, fun hij ↦ ⟨p₁ i, hij, rfl⟩⟩
  · intro a₁ _ a₂ _ hne
    change Disjoint (Finset.univ.filter fun i : Fin k ↦ p₁ i = a₁)
      (Finset.univ.filter fun i : Fin k ↦ p₁ i = a₂)
    rw [Finset.disjoint_left]
    intro i h₁ h₂
    exact hne ((Finset.mem_filter.mp h₁).2.symm.trans (Finset.mem_filter.mp h₂).2)

theorem card_pos_le_of_dominatesFrequency {k : ℕ} {g f : Frequency k}
    (h : DominatesFrequency g f) :
    (Finset.univ.filter fun j : Fin k ↦ 0 < f.val j).card ≤
      (Finset.univ.filter fun i : Fin k ↦ 0 < g.val i).card := by
  obtain ⟨p, hp⟩ := h
  have hsub : ∀ j ∈ Finset.univ.filter (fun j : Fin k ↦ 0 < f.val j),
      ∃ i ∈ Finset.univ.filter (fun i : Fin k ↦ 0 < g.val i), p i = j := by
    intro j hj
    have hj_pos : 0 < f.val j := (Finset.mem_filter.mp hj).2
    rw [hp j] at hj_pos
    obtain ⟨i, hi1, hi2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hj_pos)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hi2⟩,
      (Finset.mem_filter.mp hi1).2⟩
  choose φ hφ1 hφ2 using hsub
  let gMap : Fin k → Fin k := fun j ↦
    if hj : 0 < f.val j then φ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩) else j
  refine Finset.card_le_card_of_injOn gMap
    (fun j hj ↦ by
      have hg : gMap j = φ j hj := dite_eq_left (Finset.mem_filter.mp hj).2
      rw [hg]; exact hφ1 j hj)
    (fun j₁ hj₁ j₂ hj₂ heq ↦ by
      have hg₁ : gMap j₁ = φ j₁ hj₁ := dite_eq_left (Finset.mem_filter.mp hj₁).2
      have hg₂ : gMap j₂ = φ j₂ hj₂ := dite_eq_left (Finset.mem_filter.mp hj₂).2
      rw [hg₁, hg₂] at heq
      rw [← hφ2 j₁ hj₁, ← hφ2 j₂ hj₂, heq])

theorem eq_of_dominatesFrequency_of_card_pos_eq {k : ℕ} {g f : Frequency k}
    (h : DominatesFrequency g f)
    (hcard : (Finset.univ.filter fun i : Fin k ↦ 0 < g.val i).card =
      (Finset.univ.filter fun j : Fin k ↦ 0 < f.val j).card) :
    g = f := by
  obtain ⟨p, hp⟩ := h
  set Sg := Finset.univ.filter fun i : Fin k ↦ 0 < g.val i
  set Sf := Finset.univ.filter fun j : Fin k ↦ 0 < f.val j
  have hex : ∀ j ∈ Sf, ∃ i ∈ Sg, p i = j := fun j hj ↦ by
    have hj_pos : 0 < f.val j := (Finset.mem_filter.mp hj).2
    rw [hp j] at hj_pos
    obtain ⟨i, hi1, hi2⟩ := Finset.exists_ne_zero_of_sum_ne_zero (Nat.ne_of_gt hj_pos)
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Nat.pos_of_ne_zero hi2⟩,
      (Finset.mem_filter.mp hi1).2⟩
  choose φ hφ_mem hφ_eq using hex
  let gMap : Fin k → Fin k := fun j ↦ if hj : j ∈ Sf then φ j hj else j
  have hgMap : ∀ j (hj : j ∈ Sf), gMap j = φ j hj := fun j hj ↦ dite_eq_left hj
  have hφ_inj : Set.InjOn gMap Sf := fun j₁ hj₁ j₂ hj₂ heq ↦ by
    rw [hgMap j₁ hj₁, hgMap j₂ hj₂] at heq
    rw [← hφ_eq j₁ hj₁, ← hφ_eq j₂ hj₂, heq]
  have himg : Sf.image gMap = Sg := by
    refine Finset.eq_of_subset_of_card_le (fun i hi ↦ ?_) ?_
    · obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hi
      rw [hgMap j hj]; exact hφ_mem j hj
    · rw [Finset.card_image_of_injOn hφ_inj, hcard]
  have hφ_bij : ∀ i ∈ Sg, ∃ j : Fin k, ∃ hj : j ∈ Sf, φ j hj = i := fun i hi ↦ by
    rw [← himg, Finset.mem_image] at hi
    obtain ⟨j, hj, hij⟩ := hi
    exact ⟨j, hj, (hgMap j hj).symm.trans hij⟩
  have hval_eq : ∀ (j : Fin k) (hj : j ∈ Sf), f.val j = g.val (φ j hj) := by
    intro j hj
    rw [hp j]
    refine Finset.sum_eq_single (φ j hj) (fun i hi hne ↦ ?_) (fun hnot ↦ ?_)
    · by_contra h0
      obtain ⟨j', hj', hj'eq⟩ := hφ_bij i (Finset.mem_filter.mpr
        ⟨Finset.mem_univ i, Nat.pos_of_ne_zero h0⟩)
      have hj_eq : j' = j := by rw [← hφ_eq j' hj', hj'eq, (Finset.mem_filter.mp hi).2]
      subst hj_eq
      exact hne hj'eq.symm
    · exact False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hφ_eq j hj⟩))
  have hmult_eq : ((Finset.univ.val.map g.val).filter (0 < ·)) =
      ((Finset.univ.val.map f.val).filter (0 < ·)) := by
    have h1 : ((Finset.univ.val.map g.val).filter (0 < ·)) = Sg.val.map g.val := by
      rw [Finset.filter_val, Multiset.filter_map]; rfl
    have h2 : ((Finset.univ.val.map f.val).filter (0 < ·)) = Sf.val.map f.val := by
      rw [Finset.filter_val, Multiset.filter_map]; rfl
    rw [h1, h2, ← himg, Finset.image_val_of_injOn hφ_inj, Multiset.map_map]
    refine Multiset.map_congr rfl fun j hj ↦ ?_
    have hj' : j ∈ Sf := hj
    rw [Function.comp_apply, hgMap j hj', hval_eq j hj']
  rw [← multFrequency_self g, ← multFrequency_self f]
  exact (multFrequency_eq_iff_posMultiset_eq g.sum_eq f.sum_eq).mpr hmult_eq

/-- Multiplicity profile set $\mathcal{M}(k, d)[\Delta]$ of vectors $\kappa \in \mathcal{M}(k, d)$
whose frequency matches $f(\Delta)$ when $d = n(\Delta)$ and is dominated by $f(\Delta)$ when
$d > n(\Delta)$. -/
def multSetOfDoubleOrbit (T r k d : ℕ) (Δ : DoubleOrbit T k) : Finset (Fin (T * r) → ℕ) :=
  (multSet (T * r) k d).filter fun κ ↦
    DominatesFrequency (multFrequency κ) (doubleOrbitFrequency Δ)

theorem multSetOfDoubleOrbit_def (T r k d : ℕ) (Δ : DoubleOrbit T k) :
    multSetOfDoubleOrbit T r k d Δ =
      (multSet (T * r) k d).filter fun κ ↦
        DominatesFrequency (multFrequency κ) (doubleOrbitFrequency Δ) := rfl

@[simp, grind =]
theorem mem_multSetOfDoubleOrbit_iff {T r k d : ℕ} {Δ : DoubleOrbit T k}
    {κ : Fin (T * r) → ℕ} :
    κ ∈ multSetOfDoubleOrbit T r k d Δ ↔
      κ ∈ multSet (T * r) k d ∧ DominatesFrequency (multFrequency κ) (doubleOrbitFrequency Δ) := by
  simp [multSetOfDoubleOrbit_def]

theorem card_pos_doubleOrbitFrequency {T k : ℕ} (Δ : DoubleOrbit T k) :
    (Finset.univ.filter fun j : Fin k ↦ 0 < (doubleOrbitFrequency Δ).val j).card =
      doubleOrbitNumDistinct Δ := by
  induction Δ using Quotient.inductionOn' with | h γ =>
  induction γ using Quotient.inductionOn' with | h ℓ =>
  rw [doubleOrbitFrequency_mk, doubleOrbitNumDistinct_mk,
    card_pos_multFrequency_eq (sum_expIndexMult ℓ), expIndexCard_eq]
  congr 1; ext t
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_expIndexSupport_iff_pos_mult]

theorem mem_multSetOfDoubleOrbit_iff_eq {T r k : ℕ} {Δ : DoubleOrbit T k}
    {κ : Fin (T * r) → ℕ} :
    κ ∈ multSetOfDoubleOrbit T r k (doubleOrbitNumDistinct Δ) Δ ↔
      κ ∈ multSet (T * r) k (doubleOrbitNumDistinct Δ) ∧
        multFrequency κ = doubleOrbitFrequency Δ := by
  rw [mem_multSetOfDoubleOrbit_iff]
  refine and_congr_right fun hκ ↦ ⟨fun hdom ↦ ?_, fun heq ↦ heq ▸ dominatesFrequency_refl _⟩
  obtain ⟨hsum, hcard⟩ := mem_multSet_iff.mp hκ
  exact eq_of_dominatesFrequency_of_card_pos_eq hdom
    ((card_pos_multFrequency_eq hsum).trans (hcard.trans (card_pos_doubleOrbitFrequency Δ).symm))

theorem multSetOfDoubleOrbit_eq_empty_of_lt {T r k d : ℕ} {Δ : DoubleOrbit T k}
    (hlt : d < doubleOrbitNumDistinct Δ) :
    multSetOfDoubleOrbit T r k d Δ = ∅ := by
  ext κ
  simp only [Finset.notMem_empty, iff_false, mem_multSetOfDoubleOrbit_iff, not_and]
  intro hκ hdom
  obtain ⟨hsum, hcard⟩ := mem_multSet_iff.mp hκ
  have hle := card_pos_le_of_dominatesFrequency hdom
  rw [card_pos_multFrequency_eq hsum, hcard, card_pos_doubleOrbitFrequency Δ] at hle
  omega

theorem pairwiseDisjoint_multSetOfDoubleOrbit (T r k l : ℕ) :
    Set.PairwiseDisjoint
      (Finset.univ.filter fun Δ : DoubleOrbit T k ↦ doubleOrbitNumDistinct Δ = l :
        Set (DoubleOrbit T k))
      (multSetOfDoubleOrbit T r k l) := by
  intro Δ₁ h₁ Δ₂ h₂ hne
  change Disjoint (multSetOfDoubleOrbit T r k l Δ₁) (multSetOfDoubleOrbit T r k l Δ₂)
  rw [Finset.disjoint_left]
  intro κ hκ₁ hκ₂
  have hl₁ : doubleOrbitNumDistinct Δ₁ = l := (Finset.mem_filter.mp (Finset.mem_coe.mp h₁)).2
  have hl₂ : doubleOrbitNumDistinct Δ₂ = l := (Finset.mem_filter.mp (Finset.mem_coe.mp h₂)).2
  have hf₁ : multFrequency κ = doubleOrbitFrequency Δ₁ :=
    (mem_multSetOfDoubleOrbit_iff_eq.mp (hl₁ ▸ hκ₁)).2
  have hf₂ : multFrequency κ = doubleOrbitFrequency Δ₂ :=
    (mem_multSetOfDoubleOrbit_iff_eq.mp (hl₂ ▸ hκ₂)).2
  exact hne ((doubleOrbitFrequency_eq_iff Δ₁ Δ₂).mp (hf₁.symm.trans hf₂))

private def mkDoubleOrbit {T k : ℕ} (ℓ : ExpIndex T k) : DoubleOrbit T k :=
  Quotient.mk'' (Quotient.mk'' ℓ : PermOrbit T k)

private lemma relabel_multFrequency_eq_doubleOrbitFrequency {T r k l : ℕ} (hlT : l ≤ T)
    {κ : Fin (T * r) → ℕ} (hsum : ∑ i : Fin (T * r), κ i = k)
    {S : Finset (Fin (T * r))} (hS_def : S = Finset.univ.filter fun i : Fin (T * r) ↦ 0 < κ i)
    (eS : S ≃ Fin l) {ℓ : ExpIndex T k}
    (hℓ_lt : ∀ (t : Fin T) (ht : t.1 < l), expIndexMult ℓ t = κ (eS.symm ⟨t.1, ht⟩).1)
    (hℓ_ge : ∀ t : Fin T, ¬ t.1 < l → expIndexMult ℓ t = 0) :
    multFrequency κ = doubleOrbitFrequency (mkDoubleOrbit ℓ) := by
  have hS_pos : ∀ s : S, 0 < κ s.1 := fun ⟨i, hi⟩ ↦ by
    rw [hS_def] at hi; exact (Finset.mem_filter.mp hi).2
  rw [mkDoubleOrbit, doubleOrbitFrequency_mk,
    multFrequency_eq_iff_posMultiset_eq hsum (sum_expIndexMult ℓ)]
  have h1 : ((Finset.univ.val.map κ).filter (0 < ·)) = S.val.map κ := by
    ext n
    rw [Multiset.count_filter, Multiset.count_map, Multiset.count_map]
    split_ifs with hn
    · rw [← Finset.filter_val, ← Finset.filter_val, Finset.card_val, Finset.card_val]
      exact congrArg Finset.card (by
        ext i
        simp only [hS_def, Finset.mem_filter, Finset.mem_univ, true_and]
        omega)
    · symm
      rw [Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
      intro i hi
      obtain ⟨hi1, _⟩ := Multiset.mem_filter.mp hi
      have hpos : 0 < κ i := hS_pos ⟨i, hi1⟩
      omega
  have h2 : ((Finset.univ.val.map (expIndexMult ℓ)).filter (0 < ·)) =
      (expIndexSupport ℓ).val.map (expIndexMult ℓ) := by
    ext n
    rw [Multiset.count_filter, Multiset.count_map, Multiset.count_map]
    split_ifs with hn
    · rw [← Finset.filter_val, ← Finset.filter_val, Finset.card_val, Finset.card_val]
      exact congrArg Finset.card (by
        ext t
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_expIndexSupport_iff_pos_mult]
        omega)
    · symm
      rw [Multiset.card_eq_zero, Multiset.eq_zero_iff_forall_notMem]
      intro t ht
      obtain ⟨ht1, _⟩ := Multiset.mem_filter.mp ht
      change t ∈ expIndexSupport ℓ at ht1
      rw [mem_expIndexSupport_iff_pos_mult] at ht1
      omega
  rw [h1, h2]
  have hS_img : (Finset.univ : Finset (Fin l)).image (fun j ↦ (eS.symm j).1) = S := by
    ext i
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    exact ⟨fun ⟨j, hj⟩ ↦ hj ▸ (eS.symm j).2, fun hi ↦ ⟨eS ⟨i, hi⟩, by simp⟩⟩
  have hS_map : S.val = (Finset.univ : Finset (Fin l)).val.map (fun j ↦ (eS.symm j).1) :=
    (congrArg Finset.val hS_img.symm).trans
      (Finset.image_val_of_injOn fun _ _ _ _ h ↦ eS.symm.injective (Subtype.ext h))
  have hE_img : (Finset.univ : Finset (Fin l)).image
      (fun j : Fin l ↦ (⟨j.1, lt_of_lt_of_le j.2 hlT⟩ : Fin T)) = expIndexSupport ℓ := by
    ext t
    simp only [Finset.mem_image, Finset.mem_univ, true_and, mem_expIndexSupport_iff_pos_mult]
    refine ⟨fun ⟨(j : Fin l), hj⟩ ↦ ?_, fun ht ↦ ?_⟩
    · rw [← hj, hℓ_lt _ j.2]
      exact hS_pos (eS.symm j)
    · by_cases htl : t.1 < l
      · exact ⟨⟨t.1, htl⟩, Fin.ext rfl⟩
      · rw [hℓ_ge t htl] at ht
        omega
  have hE_map : (expIndexSupport ℓ).val =
      (Finset.univ : Finset (Fin l)).val.map (fun j : Fin l ↦ ⟨j.1, lt_of_lt_of_le j.2 hlT⟩) :=
    (congrArg Finset.val hE_img.symm).trans
      (Finset.image_val_of_injOn fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
  rw [hS_map, hE_map, Multiset.map_map, Multiset.map_map]
  refine Multiset.map_congr rfl fun j _ ↦ ?_
  simp only [Function.comp_apply]
  exact (hℓ_lt ⟨j.1, lt_of_lt_of_le j.2 hlT⟩ j.2).symm

private lemma mem_multSetOfDoubleOrbit_of_eq {T r k l : ℕ} {κ : Fin (T * r) → ℕ}
    {Δ : DoubleOrbit T k} (hκ : κ ∈ multSet (T * r) k l) (hl : doubleOrbitNumDistinct Δ = l)
    (hfreq : multFrequency κ = doubleOrbitFrequency Δ) :
    κ ∈ multSetOfDoubleOrbit T r k l Δ := by
  subst hl
  exact mem_multSetOfDoubleOrbit_iff_eq.mpr ⟨hκ, hfreq⟩

private lemma exists_doubleOrbit_of_mem_multSet {T r k l : ℕ} (hlT : l ≤ T)
    {κ : Fin (T * r) → ℕ} (hκ : κ ∈ multSet (T * r) k l) :
    ∃ Δ : DoubleOrbit T k, doubleOrbitNumDistinct Δ = l ∧ κ ∈ multSetOfDoubleOrbit T r k l Δ := by
  obtain ⟨hsum, hcard⟩ := mem_multSet_iff.mp hκ
  let S : Finset (Fin (T * r)) := Finset.univ.filter fun i : Fin (T * r) ↦ 0 < κ i
  have hS_pos : ∀ s : S, 0 < κ s.1 := fun s ↦ (Finset.mem_filter.mp s.2).2
  have eS : S ≃ Fin l := Fintype.equivFinOfCardEq ((Fintype.card_coe S).trans hcard)
  generalize hκ'_def : (fun t : Fin T ↦ if ht : t.1 < l then κ (eS.symm ⟨t.1, ht⟩).1 else 0) = κ'
  have hκ'_lt : ∀ (t : Fin T) (ht : t.1 < l), κ' t = κ (eS.symm ⟨t.1, ht⟩).1 := fun t ht ↦ by
    rw [← hκ'_def]; exact dite_eq_left ht
  have hκ'_ge : ∀ (t : Fin T) (ht : ¬ t.1 < l), κ' t = 0 := fun t ht ↦ by
    rw [← hκ'_def]; exact dite_eq_right ht
  have hsum' : ∑ t : Fin T, κ' t = k := by
    have hsplit : ∑ t : Fin T, κ' t = ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < l), κ' t := by
      symm
      refine Finset.sum_subset (Finset.filter_subset _ _) fun t _ ht ↦ ?_
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      exact hκ'_ge t ht
    rw [hsplit]
    have hbij : ∑ t ∈ Finset.univ.filter (fun t : Fin T ↦ t.1 < l), κ' t = ∑ i : S, κ i.1 := by
      refine Finset.sum_bij (fun t ht ↦ eS.symm ⟨t.1, (Finset.mem_filter.mp ht).2⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj (eS.symm.injective h)))
        (fun i _ ↦ ⟨⟨(eS i).1, lt_of_lt_of_le (eS i).2 hlT⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, (eS i).2⟩, by simp⟩)
        fun t ht ↦ hκ'_lt t (Finset.mem_filter.mp ht).2
    rw [hbij, Finset.sum_coe_sort S κ]
    calc ∑ i ∈ S, κ i
        = ∑ i : Fin (T * r), κ i :=
          Finset.sum_subset (Finset.filter_subset _ _) fun i _ hi ↦ by
            simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt, Nat.le_zero] at hi
            exact hi
      _ = k := hsum
  obtain ⟨ℓ, hℓ⟩ := exists_fun_card_filter_eq_of_sum_eq κ' hsum'
  have hℓ_mult : ∀ t : Fin T, expIndexMult ℓ t = κ' t := fun t ↦ hℓ t
  have hsupp_card : expIndexCard ℓ = l := by
    rw [expIndexCard_eq]
    refine (Finset.card_bij (fun (t : Fin T) ht ↦ (⟨t.1, by
        have hpos := (mem_expIndexSupport_iff_pos_mult ℓ t).mp ht
        rw [hℓ_mult] at hpos
        by_contra hnot
        rw [hκ'_ge t hnot] at hpos
        omega⟩ : Fin l))
      (fun _ _ ↦ Finset.mem_univ _)
      (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
      fun (j : Fin l) _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hlT⟩, by
        rw [mem_expIndexSupport_iff_pos_mult, hℓ_mult, hκ'_lt _ j.2]
        exact hS_pos (eS.symm j), rfl⟩).trans (Fintype.card_fin l)
  have hnΔ : doubleOrbitNumDistinct (mkDoubleOrbit ℓ) = l := by
    rw [mkDoubleOrbit, doubleOrbitNumDistinct_mk, hsupp_card]
  have hfreq : multFrequency κ = doubleOrbitFrequency (mkDoubleOrbit ℓ) :=
    relabel_multFrequency_eq_doubleOrbitFrequency hlT hsum rfl eS
      (fun t ht ↦ (hℓ_mult t).trans (hκ'_lt t ht))
      (fun t ht ↦ (hℓ_mult t).trans (hκ'_ge t ht))
  exact ⟨mkDoubleOrbit ℓ, hnΔ, mem_multSetOfDoubleOrbit_of_eq hκ hnΔ hfreq⟩

/-- Disjoint union decomposition $\mathcal{M}(k, l) = \bigsqcup_{\Delta \in G(k), n(\Delta) = l}
\mathcal{M}(k, l)[\Delta]$ for $l \le T$. -/
theorem biUnion_multSetOfDoubleOrbit {T r k l : ℕ} (hlT : l ≤ T) :
    (Finset.univ.filter fun Δ : DoubleOrbit T k ↦ doubleOrbitNumDistinct Δ = l).biUnion
      (multSetOfDoubleOrbit T r k l) = multSet (T * r) k l := by
  ext κ
  simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun ⟨_, _, hκ⟩ ↦ (mem_multSetOfDoubleOrbit_iff.mp hκ).1,
    exists_doubleOrbit_of_mem_multSet hlT⟩

end CombinatorialFrequencies

/-! ### Cycle Counting Weights (Appendix A.4) -/

section CycleCountingWeights

/-- Diagonal cycle weight $W_\Delta(T) = \frac{r}{\binom{T r}{n(\Delta)}
\binom{n(\Delta)}{\mathbf{z}(\Delta)}}$ for a double orbit $\Delta \in G(k)$. -/
def diagCycleWeight (T r : ℕ) {k : ℕ} (Δ : DoubleOrbit T k) : ℝ :=
  (r : ℝ) / ((Nat.choose (T * r) (doubleOrbitNumDistinct Δ) : ℝ) *
    (doubleOrbitMetaMultinomial Δ : ℝ))

theorem diagCycleWeight_def (T r : ℕ) {k : ℕ} (Δ : DoubleOrbit T k) :
    diagCycleWeight T r Δ =
      (r : ℝ) / ((Nat.choose (T * r) (doubleOrbitNumDistinct Δ) : ℝ) *
        (doubleOrbitMetaMultinomial Δ : ℝ)) := rfl

theorem diagCycleWeight_nonneg (T r : ℕ) {k : ℕ} (Δ : DoubleOrbit T k) :
    0 ≤ diagCycleWeight T r Δ := by
  rw [diagCycleWeight_def]; positivity

/-- Higher-order cycle weight
$W_{d, \Delta}(T) = \frac{n(\Delta)! \genfrac{\{}{\}}{0pt}{}{d}{n(\Delta)} r^{d - n(\Delta) + 1}}
{\binom{T r}{d} d!}$
for $d > n(\Delta)$ in a double orbit $\Delta \in G(k)$. -/
def higherCycleWeight (T r d : ℕ) {k : ℕ} (Δ : DoubleOrbit T k) : ℝ :=
  let l := doubleOrbitNumDistinct Δ
  ((l ! * Nat.stirlingSecond d l : ℕ) : ℝ) * (r : ℝ) ^ (d - l + 1) /
    ((Nat.choose (T * r) d : ℝ) * ((d !) : ℝ))

theorem higherCycleWeight_def (T r d : ℕ) {k : ℕ} (Δ : DoubleOrbit T k) :
    higherCycleWeight T r d Δ =
      let l := doubleOrbitNumDistinct Δ
      ((l ! * Nat.stirlingSecond d l : ℕ) : ℝ) * (r : ℝ) ^ (d - l + 1) /
        ((Nat.choose (T * r) d : ℝ) * ((d !) : ℝ)) := rfl

theorem higherCycleWeight_nonneg (T r d : ℕ) {k : ℕ} (Δ : DoubleOrbit T k) :
    0 ≤ higherCycleWeight T r d Δ := by
  rw [higherCycleWeight_def]; positivity


end CycleCountingWeights

end arxiv_2412_12413
end Papers
