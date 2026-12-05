module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodyna A. Hosny, Naglaa M. Madbouly,
   Mostafa K. El-Bably, "Essential Corrigenda to "Generalized approximation spaces generation
   from $\mathbb{I}_{j}$-neighborhoods and ideals with application to Chikungunya disease"",
   arXiv:2412.05284 (v1), https://arxiv.org/abs/2412.05284v1, DOI:
   https://doi.org/10.29020/nybg.ejpam.v18i4.6358. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2412_05284.Neighborhoods
public import Papers.arxiv_2412_05284.Approximations

/-!
# Main Corrigenda Theorems on Ideal-Based Neighborhoods and Topologies

This module formalizes the positive corrigenda results of `arXiv:2412.05284v1`: the exact chains
for base and minimal $\mathbb{I}_j^{\mathcal{K}}$-neighborhoods, neighborhood comparisons under
reflexivity, preorders, and symmetry, the corrected structural theorem for $\mathbb{I}$-$G$
approximation spaces, the equivalence-class collapse for symmetric and transitive relations, and
the ideal-neighborhood topology comparisons under reflexivity, together with concrete finite
joint non-vacuity witnesses.

## Main declarations

* `Papers.arxiv_2412_05284.idealINbhd_base_chain`, `idealINbhd_min_chain`: exact intersection and
  union equalities replacing the loose subset chains in Remark (lines 346–348).
* `Papers.arxiv_2412_05284.omegaNbhd_min_subset_base_of_refl`,
  `omegaNbhd_min_eq_base_of_isPreorder`, `rhoNbhd_subset_omegaNbhd_of_refl`,
  `omegaNbhd_eq_of_symm`: comparison lemmas for $\omega_j$- and $\rho_j$-neighborhoods.
* `Papers.arxiv_2412_05284.mem_idealINbhd_comm`, `idealINbhd_min_subset_base_of_refl`,
  `idealINbhd_min_eq_base_of_isPreorder`, `rhoNbhd_inter_and_union_omegaNbhd_of_refl`,
  `idealINbhd_eq_of_symm`, `igApproxSpace_corrected_thm3_4`: Theorem `\label{t104}` and the
  five-part corrected Theorem `\label{t3}` (correcting Theorem 3.4 of Al-Shami & Hosny 2024).
* `Papers.arxiv_2412_05284.omegaNbhd_eq_after_of_symm_trans`,
  `omegaNbhd_eq_of_mem_of_symm_trans`: Lemma `\label{l1}` on invariance of $\omega_j$-neighborhoods
  under symmetric and transitive relations.
* `Papers.arxiv_2412_05284.idealINbhd_subset_omegaNbhd_of_symm_trans`,
  `idealINbhd_subset_of_mem_of_symm_trans`, `idealINbhd_eq_of_mem_of_symm_trans`: Theorem
  `\label{t4}` and its symmetry-strengthened equality form.
* `Papers.arxiv_2412_05284.isOpen_idealITopology_min_of_isOpen_base`,
  `idealITopology_min_le_base_of_refl`: Proposition `\label{P3.1}` (correcting Proposition 5.4(5)
  of Al-Shami & Hosny 2024).
* `Papers.arxiv_2412_05284.isOpen_idealRhoTopology_of_isOpen_idealITopology_of_refl`,
  `idealRhoTopology_le_idealITopology_of_refl`: positive reflexive inclusion
  $\tau^{\mathbb{I}_j^{\mathcal{K}}} \subseteq \tau^{\rho_j^{\mathcal{K}}}$ complementing the
  remark following Proposition `\label{P3.1}`.
* `Papers.arxiv_2412_05284.exists_nonSymm_preorder_igApproxSpace`,
  `exists_nonRefl_symm_trans_igApproxSpace`, `exists_refl_nonTrans_strict_idealITopology`: finite
  joint non-vacuity witnesses on `Fin 3`.

## Source correspondence

Corresponds to Section 2 Theorem `\label{t104}` and Section 3 Remark (lines 346–348), corrected
Theorem `\label{t3}`, Lemma `\label{l1}`, Theorem `\label{t4}`, Proposition `\label{P3.1}`, and
the complementary topology comparison to the remark after Proposition `\label{P3.1}` of
`arXiv:2412.05284v1`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for paper-level statement notes.
-/

public section

namespace Papers.arxiv_2412_05284

universe u

section ExactChains

variable {U : Type u}

/-- Exact intersection and union chain for the four base $\mathbb{I}_j^{\mathcal{K}}$-neighborhoods
of any point `s : U`, showing that the outer inclusions are in fact identities. -/
theorem idealINbhd_base_chain (R : U → U → Prop) (K : Order.Ideal (Set U)) (s : U) :
    idealINbhd R K (.base .inter) s =
        idealINbhd R K (.base .after) s ∩ idealINbhd R K (.base .before) s ∧
      idealINbhd R K (.base .after) s ∩ idealINbhd R K (.base .before) s ⊆
        idealINbhd R K (.base .after) s ∪ idealINbhd R K (.base .before) s ∧
      idealINbhd R K (.base .after) s ∪ idealINbhd R K (.base .before) s =
        idealINbhd R K (.base .union) s :=
  ⟨idealINbhd_inter R K s, Set.inter_subset_left.trans Set.subset_union_left,
    (idealINbhd_union R K s).symm⟩

/-- Exact intersection and union chain for the four minimal
$\mathbb{I}_{\langle j \rangle}^{\mathcal{K}}$-neighborhoods of any point `s : U`, showing that
the outer inclusions are in fact identities. -/
theorem idealINbhd_min_chain (R : U → U → Prop) (K : Order.Ideal (Set U)) (s : U) :
    idealINbhd R K (.min .inter) s =
        idealINbhd R K (.min .after) s ∩ idealINbhd R K (.min .before) s ∧
      idealINbhd R K (.min .after) s ∩ idealINbhd R K (.min .before) s ⊆
        idealINbhd R K (.min .after) s ∪ idealINbhd R K (.min .before) s ∧
      idealINbhd R K (.min .after) s ∪ idealINbhd R K (.min .before) s =
        idealINbhd R K (.min .union) s :=
  ⟨idealINbhd_minInter R K s, Set.inter_subset_left.trans Set.subset_union_left,
    (idealINbhd_minUnion R K s).symm⟩

end ExactChains

section NeighborhoodComparisons

variable {U : Type u}

/-- For a reflexive relation `R`, every minimal neighborhood $\omega_{\langle j \rangle}(s)$ is
contained in the corresponding base neighborhood $\omega_j(s)$. -/
theorem omegaNbhd_min_subset_base_of_refl {R : U → U → Prop} (hRefl : Std.Refl R)
    (j : BaseNbhdType) (s : U) :
    omegaNbhd R (.min j) s ⊆ omegaNbhd R (.base j) s := by
  have ha : omegaNbhd R (.min .after) s ⊆ omegaNbhd R (.base .after) s := by
    intro t ht
    rw [mem_omegaNbhd_minAfter_iff] at ht
    rw [mem_omegaNbhd_after_iff]
    exact ht.2 s (hRefl.refl s)
  have hb : omegaNbhd R (.min .before) s ⊆ omegaNbhd R (.base .before) s := by
    intro t ht
    rw [mem_omegaNbhd_minBefore_iff] at ht
    rw [mem_omegaNbhd_before_iff]
    exact ht.2 s (hRefl.refl s)
  cases j with
  | after => exact ha
  | before => exact hb
  | inter =>
    rw [omegaNbhd_minInter, omegaNbhd_inter]
    exact Set.inter_subset_inter ha hb
  | union =>
    rw [omegaNbhd_minUnion, omegaNbhd_union]
    exact Set.union_subset_union ha hb

/-- For a preorder `R`, every minimal neighborhood $\omega_{\langle j \rangle}(s)$ coincides with
the corresponding base neighborhood $\omega_j(s)$. -/
theorem omegaNbhd_min_eq_base_of_isPreorder {R : U → U → Prop} (hPre : IsPreorder U R)
    (j : BaseNbhdType) (s : U) :
    omegaNbhd R (.min j) s = omegaNbhd R (.base j) s := by
  have ha : omegaNbhd R (.min .after) s = omegaNbhd R (.base .after) s := by
    refine Set.Subset.antisymm (omegaNbhd_min_subset_base_of_refl hPre.toRefl .after s) ?_
    intro t ht
    rw [mem_omegaNbhd_after_iff] at ht
    rw [mem_omegaNbhd_minAfter_iff]
    exact ⟨⟨s, hPre.refl s⟩, fun x hxs ↦ hPre.trans x s t hxs ht⟩
  have hb : omegaNbhd R (.min .before) s = omegaNbhd R (.base .before) s := by
    refine Set.Subset.antisymm (omegaNbhd_min_subset_base_of_refl hPre.toRefl .before s) ?_
    intro t ht
    rw [mem_omegaNbhd_before_iff] at ht
    rw [mem_omegaNbhd_minBefore_iff]
    exact ⟨⟨s, hPre.refl s⟩, fun x hsx ↦ hPre.trans t s x ht hsx⟩
  cases j with
  | after => exact ha
  | before => exact hb
  | inter => rw [omegaNbhd_minInter, omegaNbhd_inter, ha, hb]
  | union => rw [omegaNbhd_minUnion, omegaNbhd_union, ha, hb]

/-- For a reflexive relation `R`, every adhesion neighborhood $\rho_j(s)$ is contained in the
corresponding $\omega_j$-neighborhood $\omega_j(s)$. -/
theorem rhoNbhd_subset_omegaNbhd_of_refl {R : U → U → Prop} (hRefl : Std.Refl R)
    (j : NbhdType) (s : U) :
    rhoNbhd R j s ⊆ omegaNbhd R j s := by
  have hba : rhoNbhd R (.base .after) s ⊆ omegaNbhd R (.base .after) s := by
    intro t ht
    rw [mem_rhoNbhd_after_iff] at ht
    exact ht ▸ mem_omegaNbhd_self_of_refl hRefl (.base .after) t
  have hbb : rhoNbhd R (.base .before) s ⊆ omegaNbhd R (.base .before) s := by
    intro t ht
    rw [mem_rhoNbhd_before_iff] at ht
    exact ht ▸ mem_omegaNbhd_self_of_refl hRefl (.base .before) t
  have hma : rhoNbhd R (.min .after) s ⊆ omegaNbhd R (.min .after) s := by
    intro t ht
    rw [mem_rhoNbhd_minAfter_iff] at ht
    exact ht ▸ mem_omegaNbhd_self_of_refl hRefl (.min .after) t
  have hmb : rhoNbhd R (.min .before) s ⊆ omegaNbhd R (.min .before) s := by
    intro t ht
    rw [mem_rhoNbhd_minBefore_iff] at ht
    exact ht ▸ mem_omegaNbhd_self_of_refl hRefl (.min .before) t
  cases j with
  | base b =>
    cases b with
    | after => exact hba
    | before => exact hbb
    | inter =>
      rw [rhoNbhd_inter, omegaNbhd_inter]
      exact Set.inter_subset_inter hba hbb
    | union =>
      rw [rhoNbhd_union, omegaNbhd_union]
      exact Set.union_subset_union hba hbb
  | min b =>
    cases b with
    | after => exact hma
    | before => exact hmb
    | inter =>
      rw [rhoNbhd_minInter, omegaNbhd_minInter]
      exact Set.inter_subset_inter hma hmb
    | union =>
      rw [rhoNbhd_minUnion, omegaNbhd_minUnion]
      exact Set.union_subset_union hma hmb

/-- For a symmetric relation `R`, the after- and before-neighborhoods $\omega_a(s)$ and
$\omega_b(s)$ coincide. -/
theorem omegaNbhd_after_eq_before_of_symm {R : U → U → Prop} (hSymm : Std.Symm R) (s : U) :
    omegaNbhd R (.base .after) s = omegaNbhd R (.base .before) s := by
  ext t
  simp only [mem_omegaNbhd_after_iff, mem_omegaNbhd_before_iff]
  exact (symm_iff_rel_iff.mp hSymm) s t

/-- For a symmetric relation `R`, the minimal-after and minimal-before neighborhoods
$\omega_{\langle a \rangle}(s)$ and $\omega_{\langle b \rangle}(s)$ coincide. -/
theorem omegaNbhd_minAfter_eq_minBefore_of_symm {R : U → U → Prop} (hSymm : Std.Symm R) (s : U) :
    omegaNbhd R (.min .after) s = omegaNbhd R (.min .before) s := by
  have hiff := symm_iff_rel_iff.mp hSymm
  ext t
  simp only [mem_omegaNbhd_minAfter_iff, mem_omegaNbhd_minBefore_iff]
  constructor
  · rintro ⟨⟨x, hxs⟩, hall⟩
    exact ⟨⟨x, (hiff x s).mp hxs⟩, fun y hsy ↦ (hiff y t).mp (hall y ((hiff s y).mp hsy))⟩
  · rintro ⟨⟨x, hsx⟩, hall⟩
    exact ⟨⟨x, (hiff s x).mp hsx⟩, fun y hys ↦ (hiff t y).mp (hall y ((hiff y s).mp hys))⟩

/-- For a symmetric relation `R`, both pairs of after- and before-neighborhoods coincide. -/
theorem omegaNbhd_eq_of_symm {R : U → U → Prop} (hSymm : Std.Symm R) (s : U) :
    omegaNbhd R (.base .after) s = omegaNbhd R (.base .before) s ∧
      omegaNbhd R (.min .after) s = omegaNbhd R (.min .before) s :=
  ⟨omegaNbhd_after_eq_before_of_symm hSymm s, omegaNbhd_minAfter_eq_minBefore_of_symm hSymm s⟩

end NeighborhoodComparisons

section CorrectedStructureTheorem

variable {U : Type u}

/-- Membership in an ideal-based $\mathbb{I}_j^{\mathcal{K}}$-neighborhood is always symmetric in
`s` and `t`. -/
theorem mem_idealINbhd_comm (R : U → U → Prop) (K : Order.Ideal (Set U))
    (j : NbhdType) (s t : U) :
    t ∈ idealINbhd R K j s ↔ s ∈ idealINbhd R K j t := by
  cases j with
  | base b =>
    cases b with
    | after => simp only [mem_idealINbhd_after_iff, Set.inter_comm]
    | before => simp only [mem_idealINbhd_before_iff, Set.inter_comm]
    | inter =>
      simp only [idealINbhd_inter, Set.mem_inter_iff, mem_idealINbhd_after_iff,
        mem_idealINbhd_before_iff, Set.inter_comm]
    | union =>
      simp only [idealINbhd_union, Set.mem_union, mem_idealINbhd_after_iff,
        mem_idealINbhd_before_iff, Set.inter_comm]
  | min b =>
    cases b with
    | after => simp only [mem_idealINbhd_minAfter_iff, Set.inter_comm]
    | before => simp only [mem_idealINbhd_minBefore_iff, Set.inter_comm]
    | inter =>
      simp only [idealINbhd_minInter, Set.mem_inter_iff, mem_idealINbhd_minAfter_iff,
        mem_idealINbhd_minBefore_iff, Set.inter_comm]
    | union =>
      simp only [idealINbhd_minUnion, Set.mem_union, mem_idealINbhd_minAfter_iff,
        mem_idealINbhd_minBefore_iff, Set.inter_comm]

/-- For a reflexive relation `R` and any ideal `K`, every minimal ideal-based neighborhood
$\mathbb{I}_{\langle j \rangle}^{\mathcal{K}}(s)$ is contained in the corresponding base
neighborhood $\mathbb{I}_j^{\mathcal{K}}(s)$. -/
theorem idealINbhd_min_subset_base_of_refl {R : U → U → Prop} (hRefl : Std.Refl R)
    (K : Order.Ideal (Set U)) (j : BaseNbhdType) (s : U) :
    idealINbhd R K (.min j) s ⊆ idealINbhd R K (.base j) s := by
  have ha : idealINbhd R K (.min .after) s ⊆ idealINbhd R K (.base .after) s := by
    intro t ht
    rw [mem_idealINbhd_minAfter_iff] at ht
    rw [mem_idealINbhd_after_iff]
    intro hK
    exact ht (K.lower (Set.inter_subset_inter
      (omegaNbhd_min_subset_base_of_refl hRefl .after t)
      (omegaNbhd_min_subset_base_of_refl hRefl .after s)) hK)
  have hb : idealINbhd R K (.min .before) s ⊆ idealINbhd R K (.base .before) s := by
    intro t ht
    rw [mem_idealINbhd_minBefore_iff] at ht
    rw [mem_idealINbhd_before_iff]
    intro hK
    exact ht (K.lower (Set.inter_subset_inter
      (omegaNbhd_min_subset_base_of_refl hRefl .before t)
      (omegaNbhd_min_subset_base_of_refl hRefl .before s)) hK)
  cases j with
  | after => exact ha
  | before => exact hb
  | inter =>
    rw [idealINbhd_minInter, idealINbhd_inter]
    exact Set.inter_subset_inter ha hb
  | union =>
    rw [idealINbhd_minUnion, idealINbhd_union]
    exact Set.union_subset_union ha hb

/-- For a preorder `R` and any ideal `K`, every minimal ideal-based neighborhood
$\mathbb{I}_{\langle j \rangle}^{\mathcal{K}}(s)$ coincides with the corresponding base
neighborhood $\mathbb{I}_j^{\mathcal{K}}(s)$. -/
theorem idealINbhd_min_eq_base_of_isPreorder {R : U → U → Prop} (hPre : IsPreorder U R)
    (K : Order.Ideal (Set U)) (j : BaseNbhdType) (s : U) :
    idealINbhd R K (.min j) s = idealINbhd R K (.base j) s := by
  have ha : idealINbhd R K (.min .after) s = idealINbhd R K (.base .after) s := by
    ext t
    simp only [mem_idealINbhd_minAfter_iff, mem_idealINbhd_after_iff,
      omegaNbhd_min_eq_base_of_isPreorder hPre .after]
  have hb : idealINbhd R K (.min .before) s = idealINbhd R K (.base .before) s := by
    ext t
    simp only [mem_idealINbhd_minBefore_iff, mem_idealINbhd_before_iff,
      omegaNbhd_min_eq_base_of_isPreorder hPre .before]
  cases j with
  | after => exact ha
  | before => exact hb
  | inter => rw [idealINbhd_minInter, idealINbhd_inter, ha, hb]
  | union => rw [idealINbhd_minUnion, idealINbhd_union, ha, hb]

/-- For a reflexive relation `R`, intersecting $\rho_j(s)$ with $\omega_j(s)$ yields $\rho_j(s)$
and taking their union yields $\omega_j(s)$. -/
theorem rhoNbhd_inter_and_union_omegaNbhd_of_refl {R : U → U → Prop} (hRefl : Std.Refl R)
    (j : NbhdType) (s : U) :
    rhoNbhd R j s ∩ omegaNbhd R j s = rhoNbhd R j s ∧
      rhoNbhd R j s ∪ omegaNbhd R j s = omegaNbhd R j s := by
  have hsub := rhoNbhd_subset_omegaNbhd_of_refl hRefl j s
  exact ⟨Set.inter_eq_left.mpr hsub, Set.union_eq_right.mpr hsub⟩

/-- For a symmetric relation `R` and any ideal `K`, the base after- and before-ideal neighborhoods
$\mathbb{I}_a^{\mathcal{K}}(s)$ and $\mathbb{I}_b^{\mathcal{K}}(s)$ coincide. -/
theorem idealINbhd_after_eq_before_of_symm {R : U → U → Prop} (hSymm : Std.Symm R)
    (K : Order.Ideal (Set U)) (s : U) :
    idealINbhd R K (.base .after) s = idealINbhd R K (.base .before) s := by
  ext t
  simp only [mem_idealINbhd_after_iff, mem_idealINbhd_before_iff,
    omegaNbhd_after_eq_before_of_symm hSymm]

/-- For a symmetric relation `R` and any ideal `K`, the minimal after- and before-ideal
neighborhoods $\mathbb{I}_{\langle a \rangle}^{\mathcal{K}}(s)$ and
$\mathbb{I}_{\langle b \rangle}^{\mathcal{K}}(s)$ coincide. -/
theorem idealINbhd_minAfter_eq_minBefore_of_symm {R : U → U → Prop} (hSymm : Std.Symm R)
    (K : Order.Ideal (Set U)) (s : U) :
    idealINbhd R K (.min .after) s = idealINbhd R K (.min .before) s := by
  ext t
  simp only [mem_idealINbhd_minAfter_iff, mem_idealINbhd_minBefore_iff,
    omegaNbhd_minAfter_eq_minBefore_of_symm hSymm]

/-- For a symmetric relation `R` and any ideal `K`, all four base
$\mathbb{I}_j^{\mathcal{K}}$-neighborhoods coincide and all four minimal
$\mathbb{I}_{\langle j \rangle}^{\mathcal{K}}$-neighborhoods coincide. -/
theorem idealINbhd_eq_of_symm {R : U → U → Prop} (hSymm : Std.Symm R)
    (K : Order.Ideal (Set U)) (s : U) :
    (idealINbhd R K (.base .inter) s = idealINbhd R K (.base .after) s ∧
      idealINbhd R K (.base .after) s = idealINbhd R K (.base .before) s ∧
      idealINbhd R K (.base .before) s = idealINbhd R K (.base .union) s) ∧
    (idealINbhd R K (.min .inter) s = idealINbhd R K (.min .after) s ∧
      idealINbhd R K (.min .after) s = idealINbhd R K (.min .before) s ∧
      idealINbhd R K (.min .before) s = idealINbhd R K (.min .union) s) := by
  have hb := idealINbhd_after_eq_before_of_symm hSymm K s
  have hm := idealINbhd_minAfter_eq_minBefore_of_symm hSymm K s
  refine ⟨⟨?_, hb, ?_⟩, ⟨?_, hm, ?_⟩⟩
  · rw [idealINbhd_inter, ← hb, Set.inter_self]
  · rw [idealINbhd_union, hb, Set.union_self]
  · rw [idealINbhd_minInter, ← hm, Set.inter_self]
  · rw [idealINbhd_minUnion, hm, Set.union_self]

/-- Bundled five-part structural theorem for an $\mathbb{I}$-$G$ approximation space
`S : IGApproxSpace U` combining symmetry of $\mathbb{I}_j^{\mathcal{K}}$-membership, reflexive and
preorder minimal-versus-base comparisons, reflexive $\rho_j$-versus-$\omega_j$ absorption, and
collapse of the base and minimal families under symmetry. -/
theorem igApproxSpace_corrected_thm3_4 (S : IGApproxSpace U) (s t : U) :
    (∀ j : NbhdType, t ∈ idealINbhd S.rel S.ideal j s ↔ s ∈ idealINbhd S.rel S.ideal j t) ∧
    (Std.Refl S.rel → ∀ j : BaseNbhdType,
      idealINbhd S.rel S.ideal (.min j) s ⊆ idealINbhd S.rel S.ideal (.base j) s) ∧
    (IsPreorder U S.rel → ∀ j : BaseNbhdType,
      idealINbhd S.rel S.ideal (.min j) s = idealINbhd S.rel S.ideal (.base j) s) ∧
    (Std.Refl S.rel → ∀ j : NbhdType,
      rhoNbhd S.rel j s ∩ omegaNbhd S.rel j s = rhoNbhd S.rel j s ∧
        rhoNbhd S.rel j s ∪ omegaNbhd S.rel j s = omegaNbhd S.rel j s) ∧
    (Std.Symm S.rel →
      (idealINbhd S.rel S.ideal (.base .inter) s = idealINbhd S.rel S.ideal (.base .after) s ∧
        idealINbhd S.rel S.ideal (.base .after) s = idealINbhd S.rel S.ideal (.base .before) s ∧
        idealINbhd S.rel S.ideal (.base .before) s = idealINbhd S.rel S.ideal (.base .union) s) ∧
      (idealINbhd S.rel S.ideal (.min .inter) s = idealINbhd S.rel S.ideal (.min .after) s ∧
        idealINbhd S.rel S.ideal (.min .after) s = idealINbhd S.rel S.ideal (.min .before) s ∧
        idealINbhd S.rel S.ideal (.min .before) s = idealINbhd S.rel S.ideal (.min .union) s)) :=
  ⟨fun j ↦ mem_idealINbhd_comm S.rel S.ideal j s t,
    fun hRefl j ↦ idealINbhd_min_subset_base_of_refl hRefl S.ideal j s,
    fun hPre j ↦ idealINbhd_min_eq_base_of_isPreorder hPre S.ideal j s,
    fun hRefl j ↦ rhoNbhd_inter_and_union_omegaNbhd_of_refl hRefl j s,
    fun hSymm ↦ idealINbhd_eq_of_symm hSymm S.ideal s⟩

end CorrectedStructureTheorem

section SymmetricTransitiveRelations

variable {U : Type u}

/-- For a symmetric and transitive relation `R` (without requiring reflexivity), all eight
$\omega_j$-neighborhoods of `s` coincide with the after-neighborhood $\omega_a(s)$. -/
theorem omegaNbhd_eq_after_of_symm_trans {R : U → U → Prop} (hSymm : Std.Symm R)
    (hTrans : IsTrans U R) (j : NbhdType) (s : U) :
    omegaNbhd R j s = omegaNbhd R (.base .after) s := by
  have hba := (omegaNbhd_after_eq_before_of_symm hSymm s).symm
  have hma : omegaNbhd R (.min .after) s = omegaNbhd R (.base .after) s := by
    ext t
    simp only [mem_omegaNbhd_minAfter_iff, mem_omegaNbhd_after_iff]
    constructor
    · rintro ⟨⟨x, hxs⟩, hall⟩
      exact hall s (hTrans.trans s x s (hSymm.symm x s hxs) hxs)
    · intro hst
      exact ⟨⟨t, hSymm.symm s t hst⟩, fun x hxs ↦ hTrans.trans x s t hxs hst⟩
  have hmb : omegaNbhd R (.min .before) s = omegaNbhd R (.base .after) s := by
    rw [← omegaNbhd_minAfter_eq_minBefore_of_symm hSymm s, hma]
  cases j with
  | base b =>
    cases b with
    | after => rfl
    | before => exact hba
    | inter => rw [omegaNbhd_inter, hba, Set.inter_self]
    | union => rw [omegaNbhd_union, hba, Set.union_self]
  | min b =>
    cases b with
    | after => exact hma
    | before => exact hmb
    | inter => rw [omegaNbhd_minInter, hma, hmb, Set.inter_self]
    | union => rw [omegaNbhd_minUnion, hma, hmb, Set.union_self]

/-- For a symmetric and transitive relation `R`, whenever `s ∈ omegaNbhd R j t`, the neighborhoods
$\omega_j(s)$ and $\omega_j(t)$ are equal. -/
theorem omegaNbhd_eq_of_mem_of_symm_trans {R : U → U → Prop} (hSymm : Std.Symm R)
    (hTrans : IsTrans U R) {j : NbhdType} {s t : U} (h : s ∈ omegaNbhd R j t) :
    omegaNbhd R j s = omegaNbhd R j t := by
  rw [omegaNbhd_eq_after_of_symm_trans hSymm hTrans j t] at h
  rw [omegaNbhd_eq_after_of_symm_trans hSymm hTrans j s,
    omegaNbhd_eq_after_of_symm_trans hSymm hTrans j t]
  rw [mem_omegaNbhd_after_iff] at h
  have hst : R s t := hSymm.symm t s h
  ext x
  simp only [mem_omegaNbhd_after_iff]
  exact ⟨fun hsx ↦ hTrans.trans t s x h hsx, fun htx ↦ hTrans.trans s t x hst htx⟩

/-- For a symmetric and transitive relation `R` and any ideal `K`, all eight
$\mathbb{I}_j^{\mathcal{K}}$-neighborhoods of `s` coincide with
$\mathbb{I}_a^{\mathcal{K}}(s)$. -/
theorem idealINbhd_eq_after_of_symm_trans {R : U → U → Prop} (hSymm : Std.Symm R)
    (hTrans : IsTrans U R) (K : Order.Ideal (Set U)) (j : NbhdType) (s : U) :
    idealINbhd R K j s = idealINbhd R K (.base .after) s := by
  have hba := (idealINbhd_after_eq_before_of_symm hSymm K s).symm
  have hma : idealINbhd R K (.min .after) s = idealINbhd R K (.base .after) s := by
    ext t
    simp only [mem_idealINbhd_minAfter_iff, mem_idealINbhd_after_iff,
      omegaNbhd_eq_after_of_symm_trans hSymm hTrans (.min .after)]
  have hmb : idealINbhd R K (.min .before) s = idealINbhd R K (.base .after) s := by
    rw [← idealINbhd_minAfter_eq_minBefore_of_symm hSymm K s, hma]
  cases j with
  | base b =>
    cases b with
    | after => rfl
    | before => exact hba
    | inter => rw [idealINbhd_inter, hba, Set.inter_self]
    | union => rw [idealINbhd_union, hba, Set.union_self]
  | min b =>
    cases b with
    | after => exact hma
    | before => exact hmb
    | inter => rw [idealINbhd_minInter, hma, hmb, Set.inter_self]
    | union => rw [idealINbhd_minUnion, hma, hmb, Set.union_self]

/-- For a symmetric and transitive relation `R` and any ideal `K`, every ideal-based neighborhood
$\mathbb{I}_j^{\mathcal{K}}(s)$ is contained in $\omega_j(s)$. -/
theorem idealINbhd_subset_omegaNbhd_of_symm_trans {R : U → U → Prop} (hSymm : Std.Symm R)
    (hTrans : IsTrans U R) (K : Order.Ideal (Set U)) (j : NbhdType) (s : U) :
    idealINbhd R K j s ⊆ omegaNbhd R j s := by
  rw [idealINbhd_eq_after_of_symm_trans hSymm hTrans K j s,
    omegaNbhd_eq_after_of_symm_trans hSymm hTrans j s]
  intro p hp
  rw [mem_idealINbhd_after_iff] at hp
  have hne : (omegaNbhd R (.base .after) p ∩ omegaNbhd R (.base .after) s).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun hE ↦ hp (hE ▸ K.bot_mem)
  rcases hne with ⟨q, hqp, hqs⟩
  rw [mem_omegaNbhd_after_iff] at hqp hqs ⊢
  exact hTrans.trans s q p hqs (hSymm.symm p q hqp)

/-- For a symmetric and transitive relation `R` and any ideal `K`, whenever
`s ∈ idealINbhd R K j t`, the underlying neighborhoods $\omega_j(s)$ and $\omega_j(t)$ coincide. -/
theorem omegaNbhd_eq_of_mem_idealINbhd_of_symm_trans {R : U → U → Prop} (hSymm : Std.Symm R)
    (hTrans : IsTrans U R) (K : Order.Ideal (Set U)) {j : NbhdType} {s t : U}
    (h : s ∈ idealINbhd R K j t) :
    omegaNbhd R j s = omegaNbhd R j t := by
  rw [idealINbhd_eq_after_of_symm_trans hSymm hTrans K j t, mem_idealINbhd_after_iff] at h
  have hne : (omegaNbhd R (.base .after) s ∩ omegaNbhd R (.base .after) t).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun hE ↦ h (hE ▸ K.bot_mem)
  rcases hne with ⟨q, hqs, hqt⟩
  rw [omegaNbhd_eq_after_of_symm_trans hSymm hTrans j s,
    omegaNbhd_eq_after_of_symm_trans hSymm hTrans j t]
  exact (omegaNbhd_eq_of_mem_of_symm_trans hSymm hTrans hqs).symm.trans
    (omegaNbhd_eq_of_mem_of_symm_trans hSymm hTrans hqt)

/-- For a symmetric and transitive relation `R` and any ideal `K`, whenever
`s ∈ idealINbhd R K j t`, we have $\mathbb{I}_j^{\mathcal{K}}(s) \subseteq
\mathbb{I}_j^{\mathcal{K}}(t)$. -/
theorem idealINbhd_subset_of_mem_of_symm_trans {R : U → U → Prop} (hSymm : Std.Symm R)
    (hTrans : IsTrans U R) (K : Order.Ideal (Set U)) {j : NbhdType} {s t : U}
    (h : s ∈ idealINbhd R K j t) :
    idealINbhd R K j s ⊆ idealINbhd R K j t := by
  have hω : omegaNbhd R (.base .after) s = omegaNbhd R (.base .after) t := by
    rw [← omegaNbhd_eq_after_of_symm_trans hSymm hTrans j s,
      ← omegaNbhd_eq_after_of_symm_trans hSymm hTrans j t]
    exact omegaNbhd_eq_of_mem_idealINbhd_of_symm_trans hSymm hTrans K h
  rw [idealINbhd_eq_after_of_symm_trans hSymm hTrans K j s,
    idealINbhd_eq_after_of_symm_trans hSymm hTrans K j t]
  intro p hp
  rw [mem_idealINbhd_after_iff] at hp ⊢
  rwa [← hω]

/-- Strengthening of inclusion to equality: for a symmetric and transitive relation `R` and any
ideal `K`, whenever `s ∈ idealINbhd R K j t`, the neighborhoods $\mathbb{I}_j^{\mathcal{K}}(s)$
and $\mathbb{I}_j^{\mathcal{K}}(t)$ coincide. -/
theorem idealINbhd_eq_of_mem_of_symm_trans {R : U → U → Prop} (hSymm : Std.Symm R)
    (hTrans : IsTrans U R) (K : Order.Ideal (Set U)) {j : NbhdType} {s t : U}
    (h : s ∈ idealINbhd R K j t) :
    idealINbhd R K j s = idealINbhd R K j t :=
  Set.Subset.antisymm
    (idealINbhd_subset_of_mem_of_symm_trans hSymm hTrans K h)
    (idealINbhd_subset_of_mem_of_symm_trans hSymm hTrans K
      ((mem_idealINbhd_comm R K j t s).mp h))

end SymmetricTransitiveRelations

section TopologyComparisons

variable {U : Type u}

/-- For a reflexive relation `R` and any ideal `K`, every set open in the base ideal topology
$\tau^{\mathbb{I}_j^{\mathcal{K}}}$ is also open in the minimal ideal topology
$\tau^{\mathbb{I}_{\langle j \rangle}^{\mathcal{K}}}$. -/
theorem isOpen_idealITopology_min_of_isOpen_base {R : U → U → Prop} (hRefl : Std.Refl R)
    (K : Order.Ideal (Set U)) (j : BaseNbhdType) {F : Set U}
    (hF : (idealITopology R K (.base j)).IsOpen F) :
    (idealITopology R K (.min j)).IsOpen F := by
  rw [idealITopology_eq] at hF ⊢
  exact isOpen_idealNbhdTopology_of_subset
    (fun s ↦ idealINbhd_min_subset_base_of_refl hRefl K j s) hF

/-- Order-theoretic formulation of the reflexive topology comparison:
$\tau^{\mathbb{I}_{\langle j \rangle}^{\mathcal{K}}}$ is finer than (hence $\le$ in Mathlib's
`TopologicalSpace` order) $\tau^{\mathbb{I}_j^{\mathcal{K}}}$. -/
theorem idealITopology_min_le_base_of_refl {R : U → U → Prop} (hRefl : Std.Refl R)
    (K : Order.Ideal (Set U)) (j : BaseNbhdType) :
    idealITopology R K (.min j) ≤ idealITopology R K (.base j) :=
  TopologicalSpace.le_def.mpr fun _ hF ↦ isOpen_idealITopology_min_of_isOpen_base hRefl K j hF

private lemma rhoNbhd_mem_or_subset_idealINbhd_of_refl {R : U → U → Prop} (hRefl : Std.Refl R)
    (K : Order.Ideal (Set U)) (s : U) :
    (rhoNbhd R (.base .after) s ∈ K ∨
      rhoNbhd R (.base .after) s ⊆ idealINbhd R K (.base .after) s) ∧
    (rhoNbhd R (.base .before) s ∈ K ∨
      rhoNbhd R (.base .before) s ⊆ idealINbhd R K (.base .before) s) ∧
    (rhoNbhd R (.min .after) s ∈ K ∨
      rhoNbhd R (.min .after) s ⊆ idealINbhd R K (.min .after) s) ∧
    (rhoNbhd R (.min .before) s ∈ K ∨
      rhoNbhd R (.min .before) s ⊆ idealINbhd R K (.min .before) s) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · by_cases hω : omegaNbhd R (.base .after) s ∈ K
    · exact Or.inl (K.lower (rhoNbhd_subset_omegaNbhd_of_refl hRefl (.base .after) s) hω)
    · refine Or.inr fun t ht ↦ ?_
      rw [mem_rhoNbhd_after_iff] at ht
      rw [mem_idealINbhd_after_iff, ht, Set.inter_self]
      exact hω
  · by_cases hω : omegaNbhd R (.base .before) s ∈ K
    · exact Or.inl (K.lower (rhoNbhd_subset_omegaNbhd_of_refl hRefl (.base .before) s) hω)
    · refine Or.inr fun t ht ↦ ?_
      rw [mem_rhoNbhd_before_iff] at ht
      rw [mem_idealINbhd_before_iff, ht, Set.inter_self]
      exact hω
  · by_cases hω : omegaNbhd R (.min .after) s ∈ K
    · exact Or.inl (K.lower (rhoNbhd_subset_omegaNbhd_of_refl hRefl (.min .after) s) hω)
    · refine Or.inr fun t ht ↦ ?_
      rw [mem_rhoNbhd_minAfter_iff] at ht
      rw [mem_idealINbhd_minAfter_iff, ht, Set.inter_self]
      exact hω
  · by_cases hω : omegaNbhd R (.min .before) s ∈ K
    · exact Or.inl (K.lower (rhoNbhd_subset_omegaNbhd_of_refl hRefl (.min .before) s) hω)
    · refine Or.inr fun t ht ↦ ?_
      rw [mem_rhoNbhd_minBefore_iff] at ht
      rw [mem_idealINbhd_minBefore_iff, ht, Set.inter_self]
      exact hω

private lemma sdiff_mem_of_mem_or_subset {K : Order.Ideal (Set U)} {A B F : Set U}
    (h : A ∈ K ∨ A ⊆ B) (hB : B \ F ∈ K) : A \ F ∈ K := by
  rcases h with hA | hAB
  · exact K.lower Set.sdiff_subset hA
  · exact K.lower (Set.sdiff_subset_sdiff_left hAB) hB

private lemma inter_sdiff_mem_of_dichotomy {K : Order.Ideal (Set U)} {A₁ A₂ B₁ B₂ F : Set U}
    (h₁ : A₁ ∈ K ∨ A₁ ⊆ B₁) (h₂ : A₂ ∈ K ∨ A₂ ⊆ B₂) (hB : (B₁ ∩ B₂) \ F ∈ K) :
    (A₁ ∩ A₂) \ F ∈ K := by
  rcases h₁ with hA₁ | hAB₁
  · exact K.lower (Set.sdiff_subset.trans Set.inter_subset_left) hA₁
  · rcases h₂ with hA₂ | hAB₂
    · exact K.lower (Set.sdiff_subset.trans Set.inter_subset_right) hA₂
    · exact K.lower (Set.sdiff_subset_sdiff_left (Set.inter_subset_inter hAB₁ hAB₂)) hB

private lemma union_sdiff_mem_of_dichotomy {K : Order.Ideal (Set U)} {A₁ A₂ B₁ B₂ F : Set U}
    (h₁ : A₁ ∈ K ∨ A₁ ⊆ B₁) (h₂ : A₂ ∈ K ∨ A₂ ⊆ B₂) (hB : (B₁ ∪ B₂) \ F ∈ K) :
    (A₁ ∪ A₂) \ F ∈ K := by
  rw [Set.union_sdiff_distrib]
  have hB₁ : B₁ \ F ∈ K := K.lower (Set.sdiff_subset_sdiff_left Set.subset_union_left) hB
  have hB₂ : B₂ \ F ∈ K := K.lower (Set.sdiff_subset_sdiff_left Set.subset_union_right) hB
  exact K.sup_mem (sdiff_mem_of_mem_or_subset h₁ hB₁) (sdiff_mem_of_mem_or_subset h₂ hB₂)

/-- Positive reflexive topology comparison complementing the failure of the reverse inclusion:
for a reflexive relation `R` and any ideal `K`, every set open in
$\tau^{\mathbb{I}_j^{\mathcal{K}}}$ is also open in $\tau^{\rho_j^{\mathcal{K}}}$. -/
theorem isOpen_idealRhoTopology_of_isOpen_idealITopology_of_refl {R : U → U → Prop}
    (hRefl : Std.Refl R) (K : Order.Ideal (Set U)) (j : NbhdType) {F : Set U}
    (hF : (idealITopology R K j).IsOpen F) :
    (idealRhoTopology R K j).IsOpen F := by
  rw [idealITopology_eq, isOpen_idealNbhdTopology_iff] at hF
  rw [idealRhoTopology_eq, isOpen_idealNbhdTopology_iff]
  intro s hs
  have hFs := hF s hs
  rcases rhoNbhd_mem_or_subset_idealINbhd_of_refl hRefl K s with ⟨hba, hbb, hma, hmb⟩
  cases j with
  | base b =>
    cases b with
    | after => exact sdiff_mem_of_mem_or_subset hba hFs
    | before => exact sdiff_mem_of_mem_or_subset hbb hFs
    | inter =>
      rw [rhoNbhd_inter]
      rw [idealINbhd_inter] at hFs
      exact inter_sdiff_mem_of_dichotomy hba hbb hFs
    | union =>
      rw [rhoNbhd_union]
      rw [idealINbhd_union] at hFs
      exact union_sdiff_mem_of_dichotomy hba hbb hFs
  | min b =>
    cases b with
    | after => exact sdiff_mem_of_mem_or_subset hma hFs
    | before => exact sdiff_mem_of_mem_or_subset hmb hFs
    | inter =>
      rw [rhoNbhd_minInter]
      rw [idealINbhd_minInter] at hFs
      exact inter_sdiff_mem_of_dichotomy hma hmb hFs
    | union =>
      rw [rhoNbhd_minUnion]
      rw [idealINbhd_minUnion] at hFs
      exact union_sdiff_mem_of_dichotomy hma hmb hFs

/-- Order-theoretic formulation of the reflexive $\rho_j$-versus-$\mathbb{I}_j^{\mathcal{K}}$
topology comparison: $\tau^{\rho_j^{\mathcal{K}}} \le \tau^{\mathbb{I}_j^{\mathcal{K}}}$ in
Mathlib's `TopologicalSpace` order. -/
theorem idealRhoTopology_le_idealITopology_of_refl {R : U → U → Prop} (hRefl : Std.Refl R)
    (K : Order.Ideal (Set U)) (j : NbhdType) :
    idealRhoTopology R K j ≤ idealITopology R K j :=
  TopologicalSpace.le_def.mpr fun _ hF ↦
    isOpen_idealRhoTopology_of_isOpen_idealITopology_of_refl hRefl K j hF

end TopologyComparisons

section JointNonVacuityWitnesses

/-- Joint non-vacuity witness on `Fin 3` for the preorder case of the corrected structure theorem:
a non-symmetric preorder paired with a proper nontrivial set ideal. -/
theorem exists_nonSymm_preorder_igApproxSpace :
    ∃ S : IGApproxSpace (Fin 3),
      IsPreorder (Fin 3) S.rel ∧ ¬ Std.Symm S.rel ∧
        S.ideal ≠ ⊥ ∧ (Set.univ : Set (Fin 3)) ∉ S.ideal := by
  let K : Order.Ideal (Set (Fin 3)) := Order.Ideal.principal ({(2 : Fin 3)} : Set (Fin 3))
  refine ⟨⟨(· ≤ ·), K⟩, { refl := le_refl, trans := fun _ _ _ ↦ le_trans }, ?_, ?_, ?_⟩
  · intro hSymm
    have h10 : (1 : Fin 3) ≤ 0 := hSymm.symm 0 1 (by decide)
    exact absurd h10 (by decide)
  · intro hbot
    have hmem : ({(2 : Fin 3)} : Set (Fin 3)) ∈ (⊥ : Order.Ideal (Set (Fin 3))) := by
      rw [← hbot]
      exact Order.Ideal.mem_principal.mpr subset_rfl
    rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal, Set.bot_eq_empty,
      Set.subset_empty_iff] at hmem
    exact Set.singleton_ne_empty (2 : Fin 3) hmem
  · intro huniv
    have hsub : (Set.univ : Set (Fin 3)) ⊆ {(2 : Fin 3)} := Order.Ideal.mem_principal.mp huniv
    have h02 : (0 : Fin 3) = 2 := hsub (Set.mem_univ (0 : Fin 3))
    exact absurd h02 (by decide)

/-- Joint non-vacuity witness on `Fin 3` for the symmetric-transitive neighborhood theorems:
a non-reflexive partial equivalence relation consisting of a two-element clique `{0, 1}` and an
isolated point `2`, paired with a proper nontrivial ideal `K = {∅, {0}}` so that distinct points
`0` and `1` inhabit both `s ∈ omegaNbhd R j t` and `s ∈ idealINbhd R K j t`. -/
theorem exists_nonRefl_symm_trans_igApproxSpace :
    ∃ (S : IGApproxSpace (Fin 3)) (s t : Fin 3),
      Std.Symm S.rel ∧ IsTrans (Fin 3) S.rel ∧ ¬ Std.Refl S.rel ∧
        S.ideal ≠ ⊥ ∧ (Set.univ : Set (Fin 3)) ∉ S.ideal ∧
        s ≠ t ∧ s ∈ omegaNbhd S.rel (.base .after) t ∧
        s ∈ idealINbhd S.rel S.ideal (.base .after) t ∧
        (∀ y : Fin 3, ¬ S.rel 2 y) := by
  let R : Fin 3 → Fin 3 → Prop := fun x y ↦ x ≠ 2 ∧ y ≠ 2
  let K : Order.Ideal (Set (Fin 3)) := Order.Ideal.principal ({(0 : Fin 3)} : Set (Fin 3))
  refine ⟨⟨R, K⟩, 0, 1, ⟨fun _ _ h ↦ ⟨h.2, h.1⟩⟩, ⟨fun _ _ _ h₁ h₂ ↦ ⟨h₁.1, h₂.2⟩⟩, ?_, ?_, ?_,
    by decide, ?_, ?_, fun _ h ↦ h.1 rfl⟩
  · intro hRefl
    exact (hRefl.refl 2).1 rfl
  · intro hbot
    have hmem : ({(0 : Fin 3)} : Set (Fin 3)) ∈ (⊥ : Order.Ideal (Set (Fin 3))) := by
      rw [← hbot]
      exact Order.Ideal.mem_principal.mpr subset_rfl
    rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal, Set.bot_eq_empty,
      Set.subset_empty_iff] at hmem
    exact Set.singleton_ne_empty (0 : Fin 3) hmem
  · intro huniv
    have hsub : (Set.univ : Set (Fin 3)) ⊆ {(0 : Fin 3)} := Order.Ideal.mem_principal.mp huniv
    have h10 : (1 : Fin 3) = 0 := hsub (Set.mem_univ (1 : Fin 3))
    exact absurd h10 (by decide)
  · rw [mem_omegaNbhd_after_iff]
    exact ⟨by decide, by decide⟩
  · rw [mem_idealINbhd_after_iff]
    intro hK
    have hsub : omegaNbhd R (.base .after) 0 ∩ omegaNbhd R (.base .after) 1 ⊆ {(0 : Fin 3)} :=
      Order.Ideal.mem_principal.mp hK
    have h1mem : (1 : Fin 3) ∈ omegaNbhd R (.base .after) 0 ∩ omegaNbhd R (.base .after) 1 := by
      simp only [Set.mem_inter_iff, mem_omegaNbhd_after_iff]
      exact ⟨⟨by decide, by decide⟩, ⟨by decide, by decide⟩⟩
    have h10 : (1 : Fin 3) = 0 := hsub h1mem
    exact absurd h10 (by decide)

/-- Joint non-vacuity witness on `Fin 3` for the reflexive topology comparison: a reflexive,
non-symmetric, non-transitive relation paired with a proper nontrivial ideal for which
$\tau^{\mathbb{I}_{\langle a \rangle}^{\mathcal{K}}}$ is strictly finer than
$\tau^{\mathbb{I}_a^{\mathcal{K}}}$, with a nontrivial proper open set in the coarser topology. -/
theorem exists_refl_nonTrans_strict_idealITopology :
    ∃ (S : IGApproxSpace (Fin 3)) (F : Set (Fin 3)),
      Std.Refl S.rel ∧ ¬ Std.Symm S.rel ∧ ¬ IsTrans (Fin 3) S.rel ∧
        S.ideal ≠ ⊥ ∧ (Set.univ : Set (Fin 3)) ∉ S.ideal ∧
        F.Nonempty ∧ F ≠ Set.univ ∧
        (idealITopology S.rel S.ideal (.base .after)).IsOpen F ∧
        idealITopology S.rel S.ideal (.min .after) <
          idealITopology S.rel S.ideal (.base .after) := by
  let R : Fin 3 → Fin 3 → Prop := fun x y ↦ x = y ∨ (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 2)
  let K : Order.Ideal (Set (Fin 3)) := Order.Ideal.principal ({(1 : Fin 3)} : Set (Fin 3))
  have hRefl : Std.Refl R := ⟨fun _ ↦ Or.inl rfl⟩
  refine ⟨⟨R, K⟩, {(0 : Fin 3)}, hRefl, ?_, ?_, ?_, ?_, ⟨0, rfl⟩, ?_, ?_, ?_⟩
  · intro hSymm
    have h10 : R 1 0 := hSymm.symm 0 1 (Or.inr (Or.inl ⟨rfl, rfl⟩))
    rcases h10 with h | ⟨h, _⟩ | ⟨_, h⟩ <;> exact absurd h (by decide)
  · intro hTrans
    have h02 : R 0 2 := hTrans.trans 0 1 2 (Or.inr (Or.inl ⟨rfl, rfl⟩)) (Or.inr (Or.inr ⟨rfl, rfl⟩))
    rcases h02 with h | ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  · intro hbot
    have hmem : ({(1 : Fin 3)} : Set (Fin 3)) ∈ (⊥ : Order.Ideal (Set (Fin 3))) := by
      rw [← hbot]
      exact Order.Ideal.mem_principal.mpr subset_rfl
    rw [← Order.Ideal.principal_bot, Order.Ideal.mem_principal, Set.bot_eq_empty,
      Set.subset_empty_iff] at hmem
    exact Set.singleton_ne_empty (1 : Fin 3) hmem
  · intro huniv
    have hsub : (Set.univ : Set (Fin 3)) ⊆ {(1 : Fin 3)} := Order.Ideal.mem_principal.mp huniv
    have h01 : (0 : Fin 3) = 1 := hsub (Set.mem_univ (0 : Fin 3))
    exact absurd h01 (by decide)
  · intro huniv
    have h10 : (1 : Fin 3) = 0 := by
      have : (1 : Fin 3) ∈ ({(0 : Fin 3)} : Set (Fin 3)) := huniv ▸ Set.mem_univ (1 : Fin 3)
      exact this
    exact absurd h10 (by decide)
  · rw [idealITopology_eq, isOpen_idealNbhdTopology_iff]
    intro s hs
    have hs0 : s = 0 := hs
    subst hs0
    apply Order.Ideal.mem_principal.mpr
    intro t ht
    rcases ht with ⟨htI, ht0⟩
    rw [mem_idealINbhd_after_iff] at htI
    have hcases : t = 0 ∨ t = 1 ∨ t = 2 := by omega
    rcases hcases with rfl | rfl | rfl
    · exact absurd rfl ht0
    · rfl
    · exfalso
      apply htI
      apply Order.Ideal.mem_principal.mpr
      intro z hz
      rcases hz with ⟨hz2, hz0⟩
      rw [mem_omegaNbhd_after_iff] at hz2 hz0
      have hz_eq2 : z = 2 := by
        rcases hz2 with h | ⟨h, _⟩ | ⟨h, _⟩
        · exact h.symm
        · exact absurd h (by decide)
        · exact absurd h (by decide)
      subst hz_eq2
      rcases hz0 with h | ⟨_, h⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
  · refine lt_of_le_of_ne (idealITopology_min_le_base_of_refl hRefl K .after) ?_
    intro heq
    have hminOpen : (idealITopology R K (.min .after)).IsOpen ({(1 : Fin 3)} : Set (Fin 3)) := by
      rw [idealITopology_eq, isOpen_idealNbhdTopology_iff]
      intro s hs
      have hs1 : s = 1 := hs
      subst hs1
      apply Order.Ideal.mem_principal.mpr
      intro t ht
      exfalso
      have htI := ht.1
      rw [mem_idealINbhd_minAfter_iff] at htI
      apply htI
      apply Order.Ideal.mem_principal.mpr
      intro z hz
      have hz1 := hz.2
      rw [mem_omegaNbhd_minAfter_iff] at hz1
      have h0z : R 0 z := hz1.2 0 (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have h1z : R 1 z := hz1.2 1 (Or.inl rfl)
      rcases h0z with h | ⟨_, h⟩ | ⟨h, _⟩
      · subst h
        rcases h1z with h' | ⟨h', _⟩ | ⟨_, h'⟩ <;> exact absurd h' (by decide)
      · exact h
      · exact absurd h (by decide)
    have hbaseOpen : (idealITopology R K (.base .after)).IsOpen ({(1 : Fin 3)} : Set (Fin 3)) := by
      rwa [← heq]
    rw [idealITopology_eq, isOpen_idealNbhdTopology_iff] at hbaseOpen
    have hsub : idealINbhd R K (.base .after) 1 \ {(1 : Fin 3)} ⊆ {(1 : Fin 3)} :=
      Order.Ideal.mem_principal.mp (hbaseOpen 1 rfl)
    have h2mem : (2 : Fin 3) ∈ idealINbhd R K (.base .after) 1 \ {(1 : Fin 3)} := by
      refine ⟨?_, by decide⟩
      rw [mem_idealINbhd_after_iff]
      intro hK
      have hsub2 : omegaNbhd R (.base .after) 2 ∩ omegaNbhd R (.base .after) 1 ⊆ {(1 : Fin 3)} :=
        Order.Ideal.mem_principal.mp hK
      have h2in : (2 : Fin 3) ∈ omegaNbhd R (.base .after) 2 ∩ omegaNbhd R (.base .after) 1 := by
        simp only [Set.mem_inter_iff, mem_omegaNbhd_after_iff]
        exact ⟨Or.inl rfl, Or.inr (Or.inr ⟨rfl, rfl⟩)⟩
      have h21 : (2 : Fin 3) = 1 := hsub2 h2in
      exact absurd h21 (by decide)
    have h21 : (2 : Fin 3) = 1 := hsub h2mem
    exact absurd h21 (by decide)

end JointNonVacuityWitnesses

end Papers.arxiv_2412_05284

end
