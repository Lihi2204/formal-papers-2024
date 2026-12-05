module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: V. I. Gerasimenko, "Towards kinetic
   equations of open systems of active soft matter", arXiv:2412.09137,
   https://arxiv.org/abs/2412.09137, DOI: https://doi.org/10.1007/978-3-031-77378-5_11. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2412_09137/README.md.
-/

public import Mathlib.Data.Finset.NoncommProd
public import Mathlib.Order.Partition.Finpartition
public import Papers.arxiv_2412_09137.ObservableSemigroup
import PaperLib.Order.Partition.Mobius
import TauCeti.Combinatorics.Enumerative.IncidenceAlgebra

/-!
# Operator Semigroup Cumulants and Dual Cluster Expansion

This module formalizes block exponentials, operator semigroup cumulants, and the dual cluster
expansion criterion from Section 2 of V. I. Gerasimenko, *Towards kinetic equations of open
systems of active soft matter* (`arXiv:2412.09137`), using the shared `ClusterElem` and
`decluster` definitions from `Defs.lean`.

## Main declarations

- `Papers.arxiv_2412_09137.obsBlockExp`, `Papers.arxiv_2412_09137.pairwise_commute_parts`,
  `Papers.arxiv_2412_09137.obsBlockCumulant`, `Papers.arxiv_2412_09137.obsCumulant`: block
  semigroup exponentials, block cumulants, and full semigroup cumulants.
- `Papers.arxiv_2412_09137.obsBlockExp_eq_sum_obsBlockCumulant`,
  `Papers.arxiv_2412_09137.exp_obsSubsetGenerator_eq_sum_obsBlockCumulant`,
  `criterion_cluster_expansion_iff`: dual cluster expansion and block-operator Möbius inversion
  criterion.
- `Papers.arxiv_2412_09137.obsCumulant_empty_right`,
  `Papers.arxiv_2412_09137.obsCumulant_zero_env`,
  `Papers.arxiv_2412_09137.obsCumulant_one_clustered`,
  `Papers.arxiv_2412_09137.obsCumulant_two_split`: low-order cumulant formulas.

## Source correspondence

Corresponds to Section 2 of V. I. Gerasimenko, *Towards kinetic equations of open systems of
active soft matter*, `arXiv:2412.09137` (`main.tex`, lines
432–484):
- Declustering and cumulants `\label{cumulantd}` (`main.tex:432-463`): `obsBlockExp`,
  `obsBlockCumulant`, `obsCumulant`, `obsCumulant_zero_env`, `obsCumulant_one_clustered`,
  `obsCumulant_two_split`.
- Dual cluster expansion `\label{cexd}` & Criterion (`main.tex:469-484`):
  `obsBlockExp_eq_sum_obsBlockCumulant`, `exp_obsSubsetGenerator_eq_sum_obsBlockCumulant`,
  `criterion_cluster_expansion_iff`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory NormedSpace Topology
open scoped ENNReal Finset NNReal Nat

namespace Papers.arxiv_2412_09137

noncomputable section

/-! ### Block Exponentials and Operator Cumulants -/

section CumulantsAndClusterExpansion

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [SigmaFinite μ]

/-- Semigroup exponential `exp (t • obsSubsetGenerator sys ε (decluster K B).1 (decluster K B).2)`
associated to a cluster block `B : Finset (ClusterElem Z)`. -/
def obsBlockExp (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) {m : ℕ}
    (K : Finset (Fin m)) {Z : Finset (Fin m)} (B : Finset (ClusterElem Z)) :
    BoundedBorelMap (Config Ω m) ℝ →L[ℝ] BoundedBorelMap (Config Ω m) ℝ :=
  NormedSpace.exp (t • obsSubsetGenerator sys ε (decluster K B).1 (decluster K B).2)

/-- Unfolding identity for `obsBlockExp`. -/
theorem obsBlockExp_def (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) {m : ℕ}
    (K : Finset (Fin m)) {Z : Finset (Fin m)} (B : Finset (ClusterElem Z)) :
    obsBlockExp sys ε t K B =
      NormedSpace.exp (t • obsSubsetGenerator sys ε (decluster K B).1 (decluster K B).2) := by
  unfold obsBlockExp; rfl

/-- Block semigroup exponentials on disjoint cluster blocks commute. -/
theorem commute_obsBlockExp (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) {m : ℕ}
    {K Z : Finset (Fin m)} (hKZ : Disjoint K Z) (B₁ B₂ : Finset (ClusterElem Z))
    (hB : Disjoint B₁ B₂) :
    Commute (obsBlockExp sys ε t K B₁) (obsBlockExp sys ε t K B₂) := by
  unfold obsBlockExp
  obtain ⟨htr, hW⟩ := decluster_disjoint hKZ hB
  exact commute_exp_obsSubsetGenerator sys ε t t htr hW

/-- Pairwise commutation of a disjoint-commuting block map `Φ` across the blocks of any finite
partition `P`. -/
theorem pairwise_commute_parts {α R : Type*} [DecidableEq α] [Monoid R]
    {U : Finset α} (P : Finpartition U) {Φ : Finset α → R}
    (hΦ : ∀ B₁ B₂ : Finset α, Disjoint B₁ B₂ → Commute (Φ B₁) (Φ B₂)) :
    (P.parts : Set (Finset α)).Pairwise (Function.onFun Commute Φ) :=
  fun _ hB₁ _ hB₂ hne ↦ hΦ _ _ (P.disjoint hB₁ hB₂ hne)

/-- Block cumulant operator `\mathfrak{A}_{|U|}(t, U)` on a subset `U : Finset (ClusterElem Z)` of
cluster indices (`\label{cumulantd}`, `main.tex:432-437`). -/
def obsBlockCumulant (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) {m : ℕ}
    (K Z : Finset (Fin m)) (hKZ : Disjoint K Z) (U : Finset (ClusterElem Z)) :
    BoundedBorelMap (Config Ω m) ℝ →L[ℝ] BoundedBorelMap (Config Ω m) ℝ :=
  ∑ P : Finpartition U,
    ((-1 : ℝ) ^ (#P.parts - 1) * ((#P.parts - 1)! : ℝ)) •
      P.parts.noncommProd (obsBlockExp sys ε t K)
        (pairwise_commute_parts P (commute_obsBlockExp sys ε t hKZ))

/-- Unfolding identity for `obsBlockCumulant`. -/
theorem obsBlockCumulant_def (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) {m : ℕ}
    (K Z : Finset (Fin m)) (hKZ : Disjoint K Z) (U : Finset (ClusterElem Z)) :
    obsBlockCumulant sys ε t K Z hKZ U =
      ∑ P : Finpartition U,
        ((-1 : ℝ) ^ (#P.parts - 1) * ((#P.parts - 1)! : ℝ)) •
          P.parts.noncommProd (obsBlockExp sys ε t K)
            (pairwise_commute_parts P (commute_obsBlockExp sys ε t hKZ)) := by
  unfold obsBlockCumulant; rfl

/-- Semigroup cumulant (semi-invariant) operator `\mathfrak{A}_{1+#Z}(t, {◇, K}, Z)` over all
partitions of `({◇, K}, Z)` (`\label{cumulantd}`, `main.tex:432-437`). -/
def obsCumulant (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) {m : ℕ}
    (K Z : Finset (Fin m)) (hKZ : Disjoint K Z) :
    BoundedBorelMap (Config Ω m) ℝ →L[ℝ] BoundedBorelMap (Config Ω m) ℝ :=
  obsBlockCumulant sys ε t K Z hKZ Finset.univ

/-- Unfolding identity for `obsCumulant` matching `\label{cumulantd}`. -/
theorem obsCumulant_def (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) {m : ℕ}
    (K Z : Finset (Fin m)) (hKZ : Disjoint K Z) :
    obsCumulant sys ε t K Z hKZ =
      ∑ P : Finpartition (Finset.univ : Finset (ClusterElem Z)),
        ((-1 : ℝ) ^ (#P.parts - 1) * ((#P.parts - 1)! : ℝ)) •
          P.parts.noncommProd (obsBlockExp sys ε t K)
            (pairwise_commute_parts P (commute_obsBlockExp sys ε t hKZ)) := by
  unfold obsCumulant obsBlockCumulant; rfl

/-- Block cumulant operators on disjoint cluster subsets commute. -/
theorem commute_obsBlockCumulant (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) {m : ℕ}
    {K Z : Finset (Fin m)} (hKZ : Disjoint K Z) (U₁ U₂ : Finset (ClusterElem Z))
    (hU : Disjoint U₁ U₂) :
    Commute (obsBlockCumulant sys ε t K Z hKZ U₁) (obsBlockCumulant sys ε t K Z hKZ U₂) := by
  rw [obsBlockCumulant_def, obsBlockCumulant_def]
  refine Commute.sum_left _ _ _ fun P₁ _ ↦ Commute.smul_left
    (Commute.sum_right _ _ _ fun P₂ _ ↦ Commute.smul_right
      (Finset.noncommProd_commute _ _ _ _ fun B₂ hB₂ ↦
        (Finset.noncommProd_commute _ _ _ _ fun B₁ hB₁ ↦
          commute_obsBlockExp sys ε t hKZ B₂ B₁ (hU.mono (P₁.le hB₁) (P₂.le hB₂)).symm).symm) _) _

private lemma noncommProd_congr' {α R : Type*} [Monoid R] {s₁ s₂ : Finset α}
    {f g : α → R} (h₁ : s₁ = s₂) (h₂ : ∀ x ∈ s₂, f x = g x)
    (hc₁ : (s₁ : Set α).Pairwise (Function.onFun Commute f))
    (_hc₂ : (s₂ : Set α).Pairwise (Function.onFun Commute g)) :
    s₁.noncommProd f hc₁ = s₂.noncommProd g _hc₂ :=
  Finset.noncommProd_congr h₁ h₂ hc₁

private lemma noncommProd_eq_singleton {α R : Type*} [Monoid R] {s : Finset α} {a : α}
    (hs : s = {a}) (f : α → R) (hc : (s : Set α).Pairwise (Function.onFun Commute f)) :
    s.noncommProd f hc = f a := by
  subst hs; exact Finset.noncommProd_singleton a f

private lemma commute_zsmul_both {R : Type*} [Ring R] {a b : R} (h : Commute a b) (z₁ z₂ : ℤ) :
    Commute (z₁ • a) (z₂ • b) := by
  rw [Commute, SemiconjBy, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm,
    zsmul_comm, h.eq]

private lemma mu_top_real_eq {α : Type*} [DecidableEq α] {U : Finset α} (P : Finpartition U) :
    (IncidenceAlgebra.mu ℤ P (⊤ : Finpartition U) : ℝ) =
      (-1 : ℝ) ^ (#P.parts - 1) * ((#P.parts - 1)! : ℝ) := by
  rcases U.eq_empty_or_nonempty with rfl | hU
  · have hP : P = ⊤ := Finpartition.ext_of_part fun _ hx ↦ (Finset.notMem_empty _ hx).elim
    subst hP; simp [Finpartition.parts_eq_empty_iff.mpr rfl]
  · rw [IncidenceAlgebra.intCast_mu, IncidenceAlgebra.mu_top_finpartition hU P]

private lemma mu_finpartition_prod_restrictPart {α : Type*} [DecidableEq α] {U : Finset α}
    {P Q : Finpartition U} (hPQ : P ≤ Q) :
    (∏ B : Q.parts, IncidenceAlgebra.mu ℤ (P.restrictPart hPQ B.2) (⊤ : Finpartition B.1)) =
      IncidenceAlgebra.mu ℤ P Q := by
  have hprod :
      (∏ B : Q.parts, IncidenceAlgebra.mu ℤ (P.restrictPart hPQ B.2) (⊤ : Finpartition B.1)) =
        ∏ B ∈ Q.parts, ((-1 : ℤ) ^ (P.subpartCount B - 1) * ((P.subpartCount B - 1)! : ℤ)) := by
    rw [← Finset.prod_coe_sort Q.parts]; refine Finset.prod_congr rfl fun B _ ↦ ?_
    rw [IncidenceAlgebra.mu_top_finpartition (Q.nonempty_of_mem_parts B.2),
      Finpartition.card_parts_restrictPart]
  rw [hprod, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finpartition.sum_subpartCount_sub_one_eq hPQ, IncidenceAlgebra.mu_finpartition_int P Q hPQ]

private lemma noncommProd_map_emb {α β R : Type*} [Monoid R] (emb : α ↪ β) (u : Finset α)
    (F : β → R) (hc : (↑(u.map emb) : Set β).Pairwise (Function.onFun Commute F))
    (hc' : (u : Set α).Pairwise (Function.onFun Commute (F ∘ emb))) :
    (u.map emb).noncommProd F hc = u.noncommProd (F ∘ emb) hc' := by
  classical
  induction u using Finset.induction_on with
  | empty =>
    exact (noncommProd_congr' (Finset.map_empty emb) (fun _ _ ↦ rfl) hc
      (Finset.coe_empty.symm ▸ Set.pairwise_empty _)).trans
      (by rw [Finset.noncommProd_empty, Finset.noncommProd_empty])
  | insert b u hb ihu =>
    rw [noncommProd_congr' (Finset.map_insert emb b u) (fun _ _ ↦ rfl) hc
        (hc.mono (by rw [Finset.map_insert])),
      Finset.noncommProd_insert_of_notMem _ _ _ _ (by simpa using hb),
      Finset.noncommProd_insert_of_notMem _ _ _ _ hb, ihu]; rfl

private def attachInsertEmb {α : Type*} [DecidableEq α] (a : α) (s : Finset α) :
    ↑s ↪ ↑(insert a s) :=
  ⟨fun x ↦ ⟨x.1, Finset.mem_insert_of_mem x.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩

private lemma attach_insert_eq {α : Type*} [DecidableEq α] (a : α) (s : Finset α) :
    (insert a s).attach =
      insert ⟨a, Finset.mem_insert_self a s⟩ (s.attach.map (attachInsertEmb a s)) := by
  ext ⟨x, hx⟩; rcases Finset.mem_insert.1 hx with rfl | hxs
  · simp
  · simp only [Finset.mem_insert, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
      attachInsertEmb]
    exact iff_of_true trivial (Or.inr ⟨x, hxs, rfl⟩)

private lemma attach_notMem_map {α : Type*} [DecidableEq α] {a : α} {s : Finset α}
    (ha : a ∉ s) :
    (⟨a, Finset.mem_insert_self a s⟩ : ↑(insert a s)) ∉
      s.attach.map (attachInsertEmb a s) := by
  rintro hm; rcases Finset.mem_map.1 hm with ⟨⟨x, hxs⟩, _, hxa⟩
  exact ha (Subtype.mk.inj hxa ▸ hxs)

private lemma noncommProd_biUnion_disjoint {ι κ R : Type*} [DecidableEq κ] [Monoid R]
    (s : Finset ι) (t : ι → Finset κ) (ht : (s : Set ι).PairwiseDisjoint t) (f : κ → R)
    (hcomm : (↑(s.biUnion t) : Set κ).Pairwise (Function.onFun Commute f))
    (hcomm_att : (↑s.attach : Set ↑s).Pairwise (Function.onFun Commute fun i : ↑s ↦
      (t i.1).noncommProd f
        (hcomm.mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem t i.2))))) :
    (s.biUnion t).noncommProd f hcomm =
      s.attach.noncommProd (fun i ↦ (t i.1).noncommProd f
        (hcomm.mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem t i.2)))) hcomm_att := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hdisj : Disjoint (t a) (s.biUnion t) := (Finset.disjoint_biUnion_right (t a) s t).2
      fun b hb ↦ ht (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) fun h ↦ ha (h ▸ hb)
    have hsub_s : s.biUnion t ⊆ (insert a s).biUnion t :=
      Finset.biUnion_subset_biUnion_of_subset_left t (Finset.subset_insert a s)
    let emb := attachInsertEmb a s; have hatt := attach_insert_eq a s
    have hc_sub : (↑s.attach : Set ↑s).Pairwise (Function.onFun Commute fun i : ↑s ↦
        (t i.1).noncommProd f ((hcomm.mono (Finset.coe_subset.2 hsub_s)).mono
          (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem t i.2)))) :=
      fun x _ y _ hxy ↦ hcomm_att (Finset.mem_coe.2 (Finset.mem_attach _ (emb x)))
        (Finset.mem_coe.2 (Finset.mem_attach _ (emb y))) (emb.injective.ne hxy)
    rw [noncommProd_congr' Finset.biUnion_insert (fun _ _ ↦ rfl) hcomm
        (hcomm.mono (by rw [Finset.biUnion_insert])),
      Finset.noncommProd_union_of_disjoint hdisj f, ih (ht.subset (Finset.subset_insert a s)) _
        hc_sub]
    symm; rw [noncommProd_congr' hatt (fun _ _ ↦ rfl) hcomm_att
      (hcomm_att.mono (Finset.coe_subset.2 hatt.symm.subset)),
      Finset.noncommProd_insert_of_notMem _ _ _ _ (attach_notMem_map ha)]
    exact congrArg _ (noncommProd_map_emb emb s.attach _ _ hc_sub)

private lemma noncommProd_sum_finpartition {α R : Type*} [DecidableEq α] [Ring R]
    (s : Finset (Finset α)) (h : ∀ B : Finset α, Finpartition B → R)
    (hc₁ : (s : Set (Finset α)).Pairwise
      (Function.onFun Commute fun B ↦ ∑ P : Finpartition B, h B P))
    (hc₂ : ∀ f : (∀ B : s, Finpartition B.1),
      (↑s.attach : Set ↑s).Pairwise (Function.onFun Commute fun B : ↑s ↦ h B.1 (f B))) :
    s.noncommProd (fun B ↦ ∑ P : Finpartition B, h B P) hc₁ =
      ∑ f : (∀ B : s, Finpartition B.1), s.attach.noncommProd (fun B ↦ h B.1 (f B)) (hc₂ f) := by
  induction s using Finset.induction_on with
  | empty => rw [Finset.noncommProd_empty, Fintype.sum_unique]; simp
  | insert A s hA ih =>
    let emb := attachInsertEmb A s
    let e : (Finpartition A × ∀ B : s, Finpartition B.1) ≃ ∀ B : ↑(insert A s), Finpartition B.1 :=
      { toFun := fun p B ↦ if hBA : B.1 = A then p.1.copy hBA.symm
          else p.2 ⟨B.1, Finset.mem_of_mem_insert_of_ne B.2 hBA⟩
        invFun := fun f ↦ (f ⟨A, Finset.mem_insert_self A s⟩,
          fun B ↦ f ⟨B.1, Finset.mem_insert_of_mem B.2⟩)
        left_inv := fun ⟨P, g⟩ ↦ Prod.ext (by ext; simp)
          (funext fun B ↦ by simp [show B.1 ≠ A from fun h' ↦ hA (h' ▸ B.2)])
        right_inv := fun f ↦ funext fun ⟨B, hB⟩ ↦ by
          by_cases hBA : B = A
          · subst hBA; simp only [↓reduceDIte]; ext; simp
          · simp [hBA] }
    have he_emb : ∀ (p : Finpartition A × ∀ B : s, Finpartition B.1) (B : ↑s),
        h (emb B).1 (e p (emb B)) = h B.1 (p.2 B) := fun p B ↦ by
      have hne : B.1 ≠ A := fun h' ↦ hA (h' ▸ B.2)
      change h B.1 (if hBA : B.1 = A then p.1.copy hBA.symm
        else p.2 ⟨B.1, Finset.mem_of_mem_insert_of_ne (emb B).2 hBA⟩) = h B.1 (p.2 B)
      rw [dite_eq_right_of_eq_false (eq_false hne)]
    have hc₂' : ∀ g : (∀ B : s, Finpartition B.1),
        (↑s.attach : Set ↑s).Pairwise (Function.onFun Commute fun B : ↑s ↦ h B.1 (g B)) :=
      fun g x _ y _ hxy ↦ by
        have hcomm := hc₂ (e (⊥, g)) (Finset.mem_coe.2 (Finset.mem_attach _ (emb x)))
          (Finset.mem_coe.2 (Finset.mem_attach _ (emb y))) (emb.injective.ne hxy)
        change Commute (h (emb x).1 (e (⊥, g) (emb x))) (h (emb y).1 (e (⊥, g) (emb y))) at hcomm
        rwa [he_emb, he_emb] at hcomm
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ hA, ih _ hc₂', Finset.sum_mul_sum,
      ← Fintype.sum_prod_type', ← e.sum_comp]
    refine Fintype.sum_congr _ _ fun ⟨P, g⟩ ↦ ?_
    have hatt := attach_insert_eq A s; symm
    rw [noncommProd_congr' hatt (fun _ _ ↦ rfl) (hc₂ (e (P, g)))
        ((hc₂ (e (P, g))).mono (Finset.coe_subset.2 hatt.symm.subset)),
      Finset.noncommProd_insert_of_notMem _ _ _ _ (attach_notMem_map hA),
      show h A (e (P, g) ⟨A, Finset.mem_insert_self A s⟩) = h A P by
        have hcopy : P.copy (rfl : A = A) = P := by ext; simp
        simp [e, hcopy]]
    congr 1
    rw [noncommProd_map_emb emb s.attach _ _ (fun x _ y _ hxy ↦ hc₂ (e (P, g))
      (Finset.mem_coe.2 (Finset.mem_attach _ (emb x)))
      (Finset.mem_coe.2 (Finset.mem_attach _ (emb y))) (emb.injective.ne hxy))]
    exact noncommProd_congr' rfl (fun B _ ↦ he_emb (P, g) B) _ _

private lemma zsmul_noncommProd_pull {ι R : Type*} [Ring R] (s : Finset ι) (w : ι → ℤ) (g : ι → R)
    (hc₁ : (s : Set ι).Pairwise (Function.onFun Commute fun i ↦ w i • g i))
    (hc₂ : (s : Set ι).Pairwise (Function.onFun Commute g)) :
    s.noncommProd (fun i ↦ w i • g i) hc₁ = (∏ i ∈ s, w i) • s.noncommProd g hc₂ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.noncommProd_empty, Finset.prod_empty, Finset.noncommProd_empty, one_zsmul]
  | insert a s ha ih =>
    rw [Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      Finset.noncommProd_insert_of_notMem _ _ _ _ ha,
      Finset.prod_insert ha, ih, smul_mul_assoc, mul_smul_comm, mul_zsmul]

private lemma commute_weighted_part {α R : Type*} [DecidableEq α] [Ring R] {Φ : Finset α → R}
    (hΦ : ∀ B₁ B₂ : Finset α, Disjoint B₁ B₂ → Commute (Φ B₁) (Φ B₂)) {B₁ B₂ : Finset α}
    (hB : Disjoint B₁ B₂) (P₁ : Finpartition B₁) (P₂ : Finpartition B₂) (z₁ z₂ : ℤ) :
    Commute (z₁ • P₁.parts.noncommProd Φ (pairwise_commute_parts P₁ hΦ))
      (z₂ • P₂.parts.noncommProd Φ (pairwise_commute_parts P₂ hΦ)) :=
  commute_zsmul_both (Finset.noncommProd_commute _ _ _ _ fun C₂ hC₂ ↦
    (Finset.noncommProd_commute _ _ _ _ fun C₁ hC₁ ↦
      hΦ C₂ C₁ (hB.mono (P₁.le hC₁) (P₂.le hC₂)).symm).symm) z₁ z₂

private lemma pairwise_commute_sum_finpartition {α R : Type*} [DecidableEq α] [Ring R]
    {U : Finset α} {Φ : Finset α → R}
    (hΦ : ∀ B₁ B₂ : Finset α, Disjoint B₁ B₂ → Commute (Φ B₁) (Φ B₂))
    (w : ∀ {B : Finset α}, Finpartition B → ℤ) (Q : Finpartition U) :
    (Q.parts : Set (Finset α)).Pairwise (Function.onFun Commute fun B ↦
      ∑ P_B : Finpartition B, w P_B • P_B.parts.noncommProd Φ (pairwise_commute_parts P_B hΦ)) :=
  pairwise_commute_parts Q fun _ _ hdisj ↦
    Commute.sum_left _ _ _ fun P₁ _ ↦ Commute.sum_right _ _ _ fun P₂ _ ↦
      commute_weighted_part hΦ hdisj P₁ P₂ (w P₁) (w P₂)

private lemma partition_weighted_factorization {α R : Type*} [DecidableEq α] [Ring R]
    {U : Finset α} (Φ : Finset α → R)
    (hΦ : ∀ B₁ B₂ : Finset α, Disjoint B₁ B₂ → Commute (Φ B₁) (Φ B₂))
    (w : ∀ {B : Finset α}, Finpartition B → ℤ) (Q : Finpartition U) :
    Q.parts.noncommProd (fun B ↦ ∑ P_B : Finpartition B, w P_B • P_B.parts.noncommProd Φ
        (pairwise_commute_parts P_B hΦ)) (pairwise_commute_sum_finpartition hΦ w Q) =
      ∑ P ∈ (Finset.Iic Q).attach,
        (∏ B : Q.parts, w (P.1.restrictPart (Finset.mem_Iic.1 P.2) B.2)) •
          P.1.parts.noncommProd Φ (pairwise_commute_parts P.1 hΦ) := by
  have hc₂ : ∀ f : (∀ B : Q.parts, Finpartition B.1),
      (↑Q.parts.attach : Set ↑Q.parts).Pairwise (Function.onFun Commute fun B : ↑Q.parts ↦
        w (f B) • (f B).parts.noncommProd Φ (pairwise_commute_parts (f B) hΦ)) :=
    fun f B₁ _ B₂ _ hne ↦ commute_weighted_part hΦ
      (Q.disjoint B₁.2 B₂.2 (Subtype.coe_ne_coe.2 hne)) (f B₁) (f B₂) _ _
  rw [noncommProd_sum_finpartition Q.parts
    (fun B P_B ↦ w P_B • P_B.parts.noncommProd Φ (pairwise_commute_parts P_B hΦ)) _ hc₂]
  let eqv : (↑(Finset.Iic Q) : Type _) ≃ (∀ B : Q.parts, Finpartition B.1) :=
    ({ toFun := fun P ↦ ⟨P.1, Finset.mem_Iic.1 P.2⟩, invFun := fun P ↦ ⟨P.1, Finset.mem_Iic.2 P.2⟩,
       left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
      (↑(Finset.Iic Q) : Type _) ≃ Set.Iic Q).trans Q.IicOrderIso.toEquiv
  rw [← eqv.sum_comp, Finset.univ_eq_attach]; refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hPQ : P.1 ≤ Q := Finset.mem_Iic.1 P.2
  have hcP : (↑Q.parts.attach : Set ↑Q.parts).Pairwise (Function.onFun Commute fun B : ↑Q.parts ↦
      (eqv P B).parts.noncommProd Φ (pairwise_commute_parts (eqv P B) hΦ)) :=
    fun B₁ _ B₂ _ hne ↦ Finset.noncommProd_commute _ _ _ _ fun C₂ hC₂ ↦
      (Finset.noncommProd_commute _ _ _ _ fun C₁ hC₁ ↦ hΦ C₂ C₁
        ((Q.disjoint B₁.2 B₂.2 (Subtype.coe_ne_coe.2 hne)).mono
          ((eqv P B₁).le hC₁) ((eqv P B₂).le hC₂)).symm).symm
  rw [zsmul_noncommProd_pull Q.parts.attach (fun B ↦ w (eqv P B))
    (fun B ↦ (eqv P B).parts.noncommProd Φ (pairwise_commute_parts _ hΦ)) (hc₂ (eqv P)) hcP]
  have hrest : ∀ B : Q.parts, eqv P B = P.1.restrictPart hPQ B.2 :=
    fun B ↦ (P.1.restrictPart_eq_restrict hPQ B.2).symm
  rw [show (∏ B ∈ Q.parts.attach, w (eqv P B)) = ∏ B : Q.parts, w (P.1.restrictPart hPQ B.2) from
    Finset.prod_congr rfl fun B _ ↦ by rw [hrest B]]
  congr 1; symm; have hparts := Finpartition.biUnion_subparts_eq_parts hPQ
  have hc_sub : (↑Q.parts.attach : Set ↑Q.parts).Pairwise (Function.onFun Commute fun i : ↑Q.parts ↦
      (P.1.subparts i.1).noncommProd Φ ((pairwise_commute_parts P.1 hΦ).mono
        (Finset.coe_subset.2 (P.1.subparts_subset_parts i.1)))) :=
    fun B₁ _ B₂ _ hne ↦ Finset.noncommProd_commute _ _ _ _ fun C₂ hC₂ ↦
      (Finset.noncommProd_commute _ _ _ _ fun C₁ hC₁ ↦ hΦ C₂ C₁
        ((Q.disjoint B₁.2 B₂.2 (Subtype.coe_ne_coe.2 hne)).mono
          (Finpartition.mem_subparts_iff.1 hC₁).2
          (Finpartition.mem_subparts_iff.1 hC₂).2).symm).symm
  rw [noncommProd_congr' hparts.symm (fun _ _ ↦ rfl) _
      (by rw [hparts]; exact pairwise_commute_parts P.1 hΦ),
    noncommProd_biUnion_disjoint Q.parts P.1.subparts (P.1.pairwiseDisjoint_subparts Q) Φ _ hc_sub]
  refine noncommProd_congr' rfl (fun B _ ↦ ?_) hc_sub hcP
  rw [hrest B]; exact noncommProd_congr' rfl (fun _ _ ↦ rfl) _ _

/-- Dual cluster expansion on any nonempty subset `U : Finset (ClusterElem Z)` (`\label{cexd}`,
`main.tex:469-475`). -/
theorem obsBlockExp_eq_sum_obsBlockCumulant (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) {m : ℕ}
    (K Z : Finset (Fin m)) (hKZ : Disjoint K Z) {U : Finset (ClusterElem Z)}
    (hU : U.Nonempty) :
    obsBlockExp sys ε t K U = ∑ Q : Finpartition U,
      Q.parts.noncommProd (obsBlockCumulant sys ε t K Z hKZ)
        (pairwise_commute_parts Q (commute_obsBlockCumulant sys ε t hKZ)) := by
  let g : Finpartition U →
      BoundedBorelMap (Config Ω m) ℝ →L[ℝ] BoundedBorelMap (Config Ω m) ℝ :=
    fun P ↦ P.parts.noncommProd (obsBlockExp sys ε t K)
      (pairwise_commute_parts P (commute_obsBlockExp sys ε t hKZ))
  have htop : g ⊤ = obsBlockExp sys ε t K U :=
    noncommProd_eq_singleton (Finpartition.parts_top hU.ne_empty) (obsBlockExp sys ε t K) _
  have hcum_zsmul : ∀ B : Finset (ClusterElem Z), obsBlockCumulant sys ε t K Z hKZ B =
      ∑ P_B : Finpartition B, IncidenceAlgebra.mu ℤ P_B (⊤ : Finpartition B) •
        P_B.parts.noncommProd (obsBlockExp sys ε t K)
          (pairwise_commute_parts P_B (commute_obsBlockExp sys ε t hKZ)) := fun B ↦ by
    rw [obsBlockCumulant_def]
    exact Finset.sum_congr rfl fun P_B _ ↦ by
      rw [← mu_top_real_eq P_B, Int.cast_smul_eq_zsmul (R := ℝ)]
  have hQ : ∀ Q : Finpartition U, Q.parts.noncommProd (obsBlockCumulant sys ε t K Z hKZ)
      (pairwise_commute_parts Q (commute_obsBlockCumulant sys ε t hKZ)) =
      Order.moebiusLowerTransform g Q := fun Q ↦ by
    rw [noncommProd_congr' rfl (fun B _ ↦ hcum_zsmul B) _
        (pairwise_commute_sum_finpartition (commute_obsBlockExp sys ε t hKZ)
          (fun P_B ↦ IncidenceAlgebra.mu ℤ P_B ⊤) Q),
      partition_weighted_factorization (obsBlockExp sys ε t K)
        (commute_obsBlockExp sys ε t hKZ) (fun P_B ↦ IncidenceAlgebra.mu ℤ P_B ⊤) Q,
      Order.moebiusLowerTransform_apply, ← Finset.sum_attach (Finset.Iic Q)]
    exact Finset.sum_congr rfl fun P _ ↦ by
      rw [mu_finpartition_prod_restrictPart (Finset.mem_Iic.1 P.2)]
  rw [← htop, ← congrFun (Order.zetaLowerTransform_moebiusLowerTransform g) ⊤,
    Order.zetaLowerTransform_apply, show Finset.Iic (⊤ : Finpartition U) = Finset.univ by ext; simp]
  exact Finset.sum_congr rfl fun Q _ ↦ (hQ Q).symm

/-- Dual cluster expansion of the full `(1 + s)`-entity Liouville semigroup with clustered block
`{◇, K}` and unclustered environment indices `Finset.univ \ K` (`\label{cexd}`,
`main.tex:469-475`). -/
theorem exp_obsSubsetGenerator_eq_sum_obsBlockCumulant (sys : TwoBodyOpenSystem Ω μ)
    (ε t : ℝ) {s : ℕ} (K : Finset (Fin s)) :
    NormedSpace.exp (t • obsSubsetGenerator (n := s) sys ε true Finset.univ) =
      ∑ P : Finpartition (Finset.univ : Finset (ClusterElem (Finset.univ \ K))),
        P.parts.noncommProd (obsBlockCumulant sys ε t K (Finset.univ \ K) disjoint_sdiff_self_right)
          (pairwise_commute_parts P
            (commute_obsBlockCumulant sys ε t disjoint_sdiff_self_right)) := by
  simpa only [obsBlockExp_def, decluster_univ_sdiff] using
    obsBlockExp_eq_sum_obsBlockCumulant sys ε t K (Finset.univ \ K)
      disjoint_sdiff_self_right ⟨none, Finset.mem_univ none⟩

/-- **Cluster Expansion Criterion (block-operator form)** (`main.tex:469-484`): a family `A` of
commuting block operators satisfies the dual cluster expansions (`\ref{cexd}`) on all nonempty
subsets `U` of `ClusterElem Z` if and only if `A` coincides with the semigroup cumulants
`obsBlockCumulant` (`\ref{cumulantd}`) on all nonempty `U`. -/
theorem criterion_cluster_expansion_iff (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) {m : ℕ}
    (K Z : Finset (Fin m)) (hKZ : Disjoint K Z)
    (A : Finset (ClusterElem Z) →
      BoundedBorelMap (Config Ω m) ℝ →L[ℝ] BoundedBorelMap (Config Ω m) ℝ)
    (hA_comm : ∀ B₁ B₂ : Finset (ClusterElem Z), Disjoint B₁ B₂ → Commute (A B₁) (A B₂)) :
    (∀ U : Finset (ClusterElem Z), U.Nonempty → obsBlockExp sys ε t K U =
        ∑ P : Finpartition U, P.parts.noncommProd A (pairwise_commute_parts P hA_comm)) ↔
      (∀ U : Finset (ClusterElem Z), U.Nonempty → A U = obsBlockCumulant sys ε t K Z hKZ U) := by
  refine ⟨fun hcexd U hU ↦ ?_, fun hA U hU ↦ ?_⟩
  · let f : Finpartition U →
        BoundedBorelMap (Config Ω m) ℝ →L[ℝ] BoundedBorelMap (Config Ω m) ℝ :=
      fun P ↦ P.parts.noncommProd A (pairwise_commute_parts P hA_comm)
    let g : Finpartition U →
        BoundedBorelMap (Config Ω m) ℝ →L[ℝ] BoundedBorelMap (Config Ω m) ℝ :=
      fun Q ↦ Q.parts.noncommProd (obsBlockExp sys ε t K)
        (pairwise_commute_parts Q (commute_obsBlockExp sys ε t hKZ))
    have hg_eq : g = Order.zetaLowerTransform f := by
      ext1 Q; dsimp only [g]
      have hfac := partition_weighted_factorization A hA_comm (fun _ ↦ (1 : ℤ)) Q
      simp only [Finset.prod_const_one, one_zsmul] at hfac
      have hc_sum : (Q.parts : Set (Finset (ClusterElem Z))).Pairwise
          (Function.onFun Commute fun B ↦ ∑ P : Finpartition B,
            P.parts.noncommProd A (pairwise_commute_parts P hA_comm)) := by
        simpa using pairwise_commute_sum_finpartition hA_comm (fun _ ↦ (1 : ℤ)) Q
      rw [noncommProd_congr' rfl (fun B hB ↦ hcexd B (Q.nonempty_of_mem_parts hB)) _ hc_sum]
      have hfac' : Q.parts.noncommProd (fun B ↦ ∑ P : Finpartition B,
            P.parts.noncommProd A (pairwise_commute_parts P hA_comm)) hc_sum =
          ∑ P ∈ (Finset.Iic Q).attach, f P.1 := by simpa only [one_zsmul] using hfac
      rw [hfac', Order.zetaLowerTransform_apply, ← Finset.sum_attach (Finset.Iic Q)]
    have hf_top : f ⊤ = A U := noncommProd_eq_singleton (Finpartition.parts_top hU.ne_empty) A _
    rw [← hf_top, ← congrFun (Order.moebiusLowerTransform_zetaLowerTransform f) ⊤, ← hg_eq,
      Order.moebiusLowerTransform_apply, obsBlockCumulant_def,
      show Finset.Iic (⊤ : Finpartition U) = Finset.univ by ext; simp]
    exact Finset.sum_congr rfl fun P _ ↦ by
      rw [← mu_top_real_eq P, Int.cast_smul_eq_zsmul (R := ℝ)]
  · rw [obsBlockExp_eq_sum_obsBlockCumulant sys ε t K Z hKZ hU]
    exact Finset.sum_congr rfl fun P _ ↦
      noncommProd_congr' rfl (fun B hB ↦ (hA B (P.nonempty_of_mem_parts hB)).symm) _ _

/-- When `Z = ∅`, the cluster set `{none}` has a unique partition and the cumulant equals the
single-block exponential `exp (t • obsSubsetGenerator sys ε true K)`. -/
theorem obsCumulant_empty_right (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) {m : ℕ}
    (K : Finset (Fin m)) :
    obsCumulant sys ε t K ∅ (Finset.disjoint_empty_right K) =
      NormedSpace.exp (t • obsSubsetGenerator sys ε true K) := by
  let S : Finset (ClusterElem (∅ : Finset (Fin m))) := Finset.univ
  have huniv : S = {none} := by
    ext o; cases o with
    | none => exact iff_of_true (Finset.mem_univ _) (Finset.mem_singleton_self _)
    | some z => exact (Finset.notMem_empty z.1 z.2).elim
  have hne : S.Nonempty := ⟨none, Finset.mem_univ none⟩
  have huniq : ∀ P : Finpartition S, P = ⊤ := fun P ↦ by
    have := (Finpartition.card_mono (bot_le : ⊥ ≤ P)).trans_eq
      ((Finpartition.card_bot S).trans (by rw [huniv, Finset.card_singleton]))
    have := (P.parts_nonempty hne.ne_empty).card_pos
    exact (Finpartition.card_parts_eq_one_iff hne.ne_empty).1 (by omega)
  rw [obsCumulant_def]; change (∑ P : Finpartition S, _) = _
  rw [show (Finset.univ : Finset (Finpartition S)) = {⊤} by ext P; simp [huniq P],
    Finset.sum_singleton]
  have hparts : (⊤ : Finpartition S).parts = {S} := Finpartition.parts_top hne.ne_empty
  rw [show #(⊤ : Finpartition S).parts = 1 by rw [hparts, Finset.card_singleton]]
  simp only [tsub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, one_smul]
  rw [noncommProd_eq_singleton hparts (obsBlockExp sys ε t K) _, obsBlockExp_def,
    decluster_univ, Finset.union_empty]

/-- First-order cumulant `\mathfrak{A}_1(t, {◇}) = e^{t \Lambda_{\mathfrak{s}}(◇)}` on the
zero-environment sector (`main.tex:456`). -/
theorem obsCumulant_zero_env (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) :
    obsCumulant (m := 0) sys ε t ∅ ∅ (Finset.disjoint_empty_right ∅) =
      NormedSpace.exp (t • obsTracerOp (n := 0) sys) := by
  rw [obsCumulant_empty_right, show obsSubsetGenerator (n := 0) sys ε true ∅ =
    obsTracerOp (n := 0) sys by
    rw [obsSubsetGenerator_def]
    ext b x
    have h0 : ∀ F : Fin 0 → BoundedBorelMap (Config Ω 0) ℝ →L[ℝ] BoundedBorelMap (Config Ω 0) ℝ,
        (∑ i ∈ (∅ : Finset (Fin 0)), F i) b x = 0 := fun F ↦ by
      rw [Finset.sum_empty]; rfl
    simp only [↓reduceIte, add_apply, smul_apply, BoundedBorelMap.add_apply,
      BoundedBorelMap.smul_apply, smul_eq_mul, h0, mul_zero, add_zero]]

/-- First-order clustered cumulant
`\mathfrak{A}_1(t, {◇, 1}) = e^{t(\Lambda_{\mathfrak{s}}(◇) + \Lambda_{\mathfrak{e}}(1) +
\varepsilon \Lambda_{\mathfrak{int}}(◇, 1))}` (`main.tex:457-459`). -/
theorem obsCumulant_one_clustered (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) :
    obsCumulant (m := 1) sys ε t Finset.univ ∅ (Finset.disjoint_empty_right Finset.univ) =
      NormedSpace.exp (t • obsSubsetGenerator (n := 1) sys ε true Finset.univ) :=
  obsCumulant_empty_right sys ε t Finset.univ

/-- Second-order cumulant `\mathfrak{A}_2(t, ◇, 1) = e^{t \Lambda(◇, 1)} -
e^{t \Lambda_{\mathfrak{s}}(◇)} e^{t \Lambda_{\mathfrak{e}}(1)}` (`main.tex:460-463`). -/
theorem obsCumulant_two_split (sys : TwoBodyOpenSystem Ω μ) (ε t : ℝ) :
    obsCumulant (m := 1) sys ε t ∅ Finset.univ (Finset.disjoint_empty_left Finset.univ) =
      NormedSpace.exp (t • obsSubsetGenerator (n := 1) sys ε true Finset.univ) -
        (NormedSpace.exp (t • obsSubsetGenerator (n := 1) sys ε true ∅)).comp
          (NormedSpace.exp (t • obsSubsetGenerator (n := 1) sys ε false Finset.univ)) := by
  let Z : Finset (Fin 1) := Finset.univ
  let a : ClusterElem Z := none; let b : ClusterElem Z := some ⟨0, Finset.mem_univ 0⟩
  have hab : a ≠ b := by simp [a, b]
  have huniv : (Finset.univ : Finset (ClusterElem Z)) = {a, b} := by
    ext o; cases o with
    | none => simp [a]
    | some z => rw [Subsingleton.elim z ⟨0, Finset.mem_univ 0⟩]; simp [b]
  have hcard : #(Finset.univ : Finset (ClusterElem Z)) = 2 := by rw [huniv, Finset.card_pair hab]
  have hne : (Finset.univ : Finset (ClusterElem Z)).Nonempty := ⟨a, Finset.mem_univ a⟩
  have hptop := Finpartition.parts_top hne.ne_empty
  have hpbot : (⊥ : Finpartition (Finset.univ : Finset (ClusterElem Z))).parts = {{a}, {b}} := by
    ext C; rw [Finpartition.mem_bot_iff, huniv]; simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ⟨x, rfl | rfl, rfl⟩ <;> tauto,
      by rintro (rfl | rfl) <;> [exact ⟨a, Or.inl rfl, rfl⟩; exact ⟨b, Or.inr rfl, rfl⟩]⟩
  have hall : (Finset.univ : Finset (Finpartition (Finset.univ : Finset (ClusterElem Z)))) =
      {⊤, ⊥} := by
    ext P; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    have := (P.parts_nonempty hne.ne_empty).card_pos
    have := (Finpartition.card_mono (bot_le : ⊥ ≤ P)).trans_eq
      ((Finpartition.card_bot _).trans hcard)
    obtain h1 | h2 : #P.parts = 1 ∨ #P.parts = 2 := by omega
    · exact Or.inl ((Finpartition.card_parts_eq_one_iff hne.ne_empty).1 h1)
    · exact Or.inr (eq_of_le_of_not_lt bot_le fun hlt ↦ by
        have := Finpartition.bot_lt_iff_card_parts_lt.1 hlt; omega).symm
  have htop_ne : (⊤ : Finpartition (Finset.univ : Finset (ClusterElem Z))) ≠ ⊥ := fun h ↦ by
    have := congrArg (fun P ↦ #P.parts) h
    rw [hptop, Finset.card_singleton, Finpartition.card_bot, hcard] at this; omega
  have hnot_mem : ({a} : Finset (ClusterElem Z)) ∉ ({{b}} : Finset (Finset (ClusterElem Z))) :=
    fun h ↦ hab (Finset.singleton_injective (Finset.mem_singleton.1 h))
  have hlhs : obsCumulant (m := 1) sys ε t ∅ Z (Finset.disjoint_empty_left Z) =
      obsBlockExp sys ε t (Z := Z) ∅ Finset.univ -
        (obsBlockExp sys ε t ∅ {a}).comp (obsBlockExp sys ε t ∅ {b}) := by
    rw [obsCumulant_def, hall, Finset.sum_pair htop_ne,
      show #(⊤ : Finpartition (Finset.univ : Finset (ClusterElem Z))).parts = 1 by
        rw [hptop, Finset.card_singleton],
      show #(⊥ : Finpartition (Finset.univ : Finset (ClusterElem Z))).parts = 2 by
        rw [Finpartition.card_bot, hcard],
      noncommProd_eq_singleton hptop (obsBlockExp sys ε t ∅) _,
      noncommProd_congr' hpbot (fun _ _ ↦ rfl) _ (hpbot ▸ pairwise_commute_parts ⊥
        (commute_obsBlockExp sys ε t (Finset.disjoint_empty_left Z))),
      Finset.noncommProd_insert_of_notMem _ _ _ _ hnot_mem, Finset.noncommProd_singleton,
      ContinuousLinearMap.mul_def]
    norm_num; rw [sub_eq_add_neg]
  have hda : decluster (∅ : Finset (Fin 1)) ({a} : Finset (ClusterElem Z)) = (true, ∅) := by
    ext1 <;> [simp [a]; (ext i; simp [a])]
  have hdb : decluster (∅ : Finset (Fin 1)) ({b} : Finset (ClusterElem Z)) =
      (false, Finset.univ) := by
    ext1; · simp [b]
    · ext i; rw [Fin.eq_zero i]; simp [b, Z]
  rw [hlhs, obsBlockExp_def, obsBlockExp_def, obsBlockExp_def, decluster_univ,
    Finset.empty_union, hda, hdb]

end CumulantsAndClusterExpansion

end

end Papers.arxiv_2412_09137
