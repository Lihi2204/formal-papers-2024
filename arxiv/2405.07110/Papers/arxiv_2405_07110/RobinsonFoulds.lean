module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cedric Chauve, Caroline Colijn, Louxin
   Zhang, "A Vector Representation for Phylogenetic Trees", arXiv:2405.07110 (v1),
   https://arxiv.org/abs/2405.07110. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.SymmDiff
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2405_07110.PhylogeneticTree
public import Papers.arxiv_2405_07110.TreeBijection

/-!
# Clade Monotonicity and Robinson–Foulds Distance Decomposition

This module formalizes Appendix Section 3 (`appendix.tex`, lines 20–98) of Chauve, Colijn, and
Zhang, *A Vector Representation for Phylogenetic Trees* (`arXiv:2405.07110v1`), under standard
Lean axioms:

1. **Strict clade inclusion along internal edges**: `clade_ssubset_of_mem_children` proves that
   every child `c` of a non-root internal node `u` satisfies `T.clade c ⊂ T.clade u` and
   `(T.clade c).card < (T.clade u).card`.
2. **LTS clade properties (`Proposition 4`, `\label{prop:RF1}`(a)–(b))**:
   - `ltsNodes_clade_ssubset` and `ltsNodes_clade_card_strictAnti` (`\label{prop:RF1}`(a)):
     along the labeling taxon sequence `t₁ t₂ ⋯ tₖ` of any taxon `t`, the clades of the
     represented internal nodes strictly decrease in cardinality.
   - `same_lts_of_clade_eq` (`\label{prop:RF1}`(b)): if two internal nodes `u₁` of `T₁` and `u₂`
     of `T₂` have equal clades `T₁.clade u₁ = T₂.clade u₂`, they appear on the LTS of the same
     taxon `t = T₁.minTaxon u₁ = T₂.minTaxon u₂`.
3. **Robinson–Foulds distance decomposition (`RF-Distance Algorithm`, `appendix.tex` lines 79–98)**:
   `internalClades`, `ltsClades`, `rfDist`, metric properties (`rfDist_self`, `rfDist_comm`,
   `rfDist_triangle`), and `rfDist_eq_sum_lts_symmDiff` decomposing `rfDist T₁ T₂` into the sum
   over taxa `t ∈ {1, ..., n}` of symmetric differences of clades along the `t`-LTS paths.

## Main declarations

- `clade_ssubset_of_mem_children`: strict clade inclusion for children of non-root internal nodes.
- `PhylogeneticTree.ltsNodes`: internal nodes `(T.ltsPath i).tail.dropLast` whose labels form
  `T.lts i`.
- `ltsNodes_clade_ssubset`, `ltsNodes_clade_card_strictAnti`: Proposition 4(a).
- `same_lts_of_clade_eq`: Proposition 4(b).
- `PhylogeneticTree.internalClades`, `PhylogeneticTree.ltsClades`, `rfDist`,
  `rfDist_eq_sum_lts_symmDiff`: Robinson–Foulds distance and LTS decomposition.

## Source correspondence

- `appendix.tex` (Appendix Section 3, lines 20–98):
  - `\label{prop:RF1}`(a): `ltsNodes_clade_ssubset`, `ltsNodes_clade_card_strictAnti`.
  - `\label{prop:RF1}`(b): `same_lts_of_clade_eq`.
  - `RF-Distance Algorithm`: `internalClades`, `ltsClades`, `rfDist`, `rfDist_eq_sum_lts_symmDiff`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2405_07110

section PropositionRF1

private theorem ancestor_chain_rf {n : ℕ} (T : PhylogeneticTree n) {u v w : Fin (2 * n)}
    (hu : T.IsAncestor u w) (hv : T.IsAncestor v w) :
    T.IsAncestor u v ∨ T.IsAncestor v u := by
  induction hv with
  | refl => exact Or.inl hu
  | @parent y hy hp ih =>
    cases hu with
    | refl => exact Or.inr (T.isAncestor_trans hp (T.isAncestor_parent_of_ne_root hy))
    | @parent _ _ hu' => exact ih hu'

/-- For any non-root internal node `u` and any child `c ∈ T.children u`, the clade of `c` is a
strict subset of the clade of `u`, so `(T.clade c).card < (T.clade u).card`. -/
theorem clade_ssubset_of_mem_children {n : ℕ} (T : PhylogeneticTree n) {u c : Fin (2 * n)}
    (hu : n ≤ u.val) (huroot : u ≠ T.root) (hc : c ∈ T.children u) :
    T.clade c ⊂ T.clade u := by
  rw [T.mem_children_iff] at hc
  have hanc_uc : T.IsAncestor u c := hc.2 ▸ T.isAncestor_parent_of_ne_root hc.1
  have hsub : T.clade c ⊆ T.clade u := T.clade_subset_of_isAncestor hanc_uc
  obtain ⟨c₁, c₂, hne12, hc₁r, hc₂r, hch⟩ := T.internal_outdeg_two u hu huroot
  have hc_or : c = c₁ ∨ c = c₂ := (hch c hc.1).mp hc.2
  obtain ⟨c', hc'r, hc'_par, hc'_ne⟩ :
      ∃ c' : Fin (2 * n), c' ≠ T.root ∧ T.parent c' = u ∧ c' ≠ c := by
    rcases hc_or with rfl | rfl
    · exact ⟨c₂, hc₂r, (hch c₂ hc₂r).mpr (Or.inr rfl), hne12.symm⟩
    · exact ⟨c₁, hc₁r, (hch c₁ hc₁r).mpr (Or.inl rfl), hne12⟩
  obtain ⟨i, hi⟩ := T.clade_nonempty c'
  have hi_u : i ∈ T.clade u :=
    T.clade_subset_of_isAncestor (hc'_par ▸ T.isAncestor_parent_of_ne_root hc'r) hi
  have hi_not_c : i ∉ T.clade c := by
    intro hic
    rw [T.mem_clade_iff] at hi hic
    rcases ancestor_chain_rf T hic hi with hcc' | hc'c
    · cases hcc' with
      | refl => exact hc'_ne rfl
      | @parent _ _ hanc_p =>
        rw [hc'_par] at hanc_p
        have hd1 := T.depth_parent_lt c hc.1
        have hd2 := T.isAncestor_depth_le hanc_p
        rw [hc.2] at hd1; omega
    · cases hc'c with
      | refl => exact hc'_ne rfl
      | @parent _ _ hanc_p =>
        rw [hc.2] at hanc_p
        have hd1 := T.depth_parent_lt c' hc'r
        have hd2 := T.isAncestor_depth_le hanc_p
        rw [hc'_par] at hd1; omega
  exact Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ hi_not_c (heq ▸ hi_u)⟩

/-- Internal nodes `(T.ltsPath i).tail.dropLast` whose labels form `T.lts i`
(`results.tex` line 58, `appendix.tex` line 46). -/
noncomputable def PhylogeneticTree.ltsNodes {n : ℕ} (T : PhylogeneticTree n) (i : ℕ) :
    List (Fin (2 * n)) :=
  (T.ltsPath i).tail.dropLast

theorem PhylogeneticTree.ltsNodes_def {n : ℕ} (T : PhylogeneticTree n) (i : ℕ) :
    T.ltsNodes i = (T.ltsPath i).tail.dropLast := rfl

theorem PhylogeneticTree.lts_eq_map_ltsNodes {n : ℕ} (T : PhylogeneticTree n) (i : ℕ) :
    T.lts i = (T.ltsNodes i).map T.nodeLabel := by
  rw [PhylogeneticTree.lts_def, PhylogeneticTree.ltsNodes_def]

private theorem minDescPath_getElem_succ_mem_children {n : ℕ} (T : PhylogeneticTree n) :
    ∀ (c : Fin (2 * n)) (r : ℕ) (hr : r + 1 < (T.minDescPath c).length),
      (T.minDescPath c)[r + 1]'hr ∈ T.children ((T.minDescPath c)[r]'(by omega))
  | c, r, hr => by
    have hp : T.minDescPath c =
        if hne : (T.children c).Nonempty then c :: T.minDescPath (T.minChild c) else [c] :=
      T.minDescPath_def c
    split_ifs at hp with hne
    · simp only [hp, List.length_cons] at hr
      cases r with
      | zero =>
        simp only [hp, List.getElem_cons_zero, List.getElem_cons_succ]
        have hp2 : T.minDescPath (T.minChild c) =
            if h2 : (T.children (T.minChild c)).Nonempty then
              T.minChild c :: T.minDescPath (T.minChild (T.minChild c))
            else [T.minChild c] := T.minDescPath_def (T.minChild c)
        split_ifs at hp2 with h2 <;> simp only [hp2, List.getElem_cons_zero] <;>
          exact T.minChild_mem_children hne
      | succ r' =>
        simp only [hp, List.getElem_cons_succ]
        exact minDescPath_getElem_succ_mem_children T (T.minChild c) r' (by omega)
    · simp only [hp, List.length_singleton] at hr; omega
termination_by c _ _ => 2 * n - T.depth c
decreasing_by
  have hmem := T.minChild_mem_children hne; rw [T.mem_children_iff] at hmem
  have hlt := T.depth_parent_lt (T.minChild c) hmem.1; rw [hmem.2] at hlt
  have hle := T.depth_le_two_mul (T.minChild c); omega

/-- **Proposition 4(a) (`\label{prop:RF1}`(a), `appendix.tex` lines 46–48)**: along the LTS of any
taxon `i`, consecutive internal nodes `w_r, w_{r+1}` in `T.ltsNodes i` satisfy strict clade
inclusion `T.clade w_{r+1} ⊂ T.clade w_r`. -/
theorem ltsNodes_clade_ssubset {n : ℕ} (T : PhylogeneticTree n) {i r : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hr : r + 1 < (T.ltsNodes i).length) :
    T.clade ((T.ltsNodes i)[r + 1]'hr) ⊂ T.clade ((T.ltsNodes i)[r]'(by omega)) := by
  have hpath : T.ltsPath i =
      let u := T.nodeOfLabel i
      if _h : (T.children u).Nonempty then
        let c := if hi : ∃ w ∈ T.children u,
            i ∈ (T.clade w).image (fun x : Fin n ↦ x.val + 1) then
          Classical.choose hi
        else T.minChild u
        u :: T.minDescPath c
      else [u] := T.ltsPath_def i
  by_cases hne : (T.children (T.nodeOfLabel i)).Nonempty
  · set c := if hi : ∃ w ∈ T.children (T.nodeOfLabel i),
        i ∈ (T.clade w).image (fun x : Fin n ↦ x.val + 1) then
      Classical.choose hi
    else T.minChild (T.nodeOfLabel i)
    have hnodes_eq : T.ltsNodes i = (T.minDescPath c).dropLast := by
      simp only [PhylogeneticTree.ltsNodes_def, hpath, dite_eq_left hne, List.tail_cons, c]
    simp only [hnodes_eq] at hr ⊢
    simp only [List.length_dropLast] at hr
    simp only [List.getElem_dropLast]
    have hch : (T.minDescPath c)[r + 1]'(by omega) ∈
        T.children ((T.minDescPath c)[r]'(by omega)) :=
      minDescPath_getElem_succ_mem_children T c r (by omega)
    set w := (T.minDescPath c)[r]'(by omega)
    have hw_nl : n ≤ w.val := by
      by_contra hlt
      have hleaf := T.children_leaf_eq_empty (by omega : w.val < n)
      rw [hleaf] at hch; simp at hch
    have hw_ne_root : w ≠ T.root := by
      intro hwr
      obtain ⟨hiff, _⟩ := mem_lts_iff T hi1 hin
      have hmem_w : w ∈ (T.ltsPath i).tail.dropLast := by
        change w ∈ T.ltsNodes i
        rw [hnodes_eq]
        have hmem_dl : (T.minDescPath c).dropLast[r]'(by rw [List.length_dropLast]; omega) ∈
            (T.minDescPath c).dropLast :=
          List.getElem_mem (by rw [List.length_dropLast]; omega)
        rwa [List.getElem_dropLast] at hmem_dl
      have hmem_lts : T.nodeLabel w ∈ T.lts i := List.mem_map_of_mem hmem_w
      obtain ⟨w', _, hw'_root, _, hw'_lbl⟩ := hiff.mp hmem_lts
      have hroot_lbl : T.nodeLabel T.root = 1 := by
        obtain ⟨c₀, hc₀, huniq⟩ := T.root_outdeg_one
        have hch_r : T.children T.root = {c₀} := by
          ext x; simp only [T.mem_children_iff, Finset.mem_singleton]
          exact ⟨fun ⟨hxr, hxp⟩ ↦ huniq x ⟨hxr, hxp⟩, fun hxe ↦ hxe ▸ hc₀⟩
        rw [PhylogeneticTree.nodeLabel_def, dite_eq_left ⟨c₀, by simp [hch_r]⟩]
        simp only [hch_r, Finset.image_singleton, Finset.max'_singleton]
        by_contra hne1
        have h1le := T.one_le_minTaxon c₀
        have hl0 : (T.clade c₀).min' (T.clade_nonempty c₀) = ⟨0, by omega⟩ := by
          have h0_mem : (⟨0, by omega⟩ : Fin n) ∈ T.clade c₀ := by
            rw [T.mem_clade_iff]
            have hstep : ∀ y z, T.IsAncestor y z → y = T.root → z ≠ T.root →
                T.IsAncestor c₀ z := by
              intro y z hx; induction hx with
              | refl => intro hy hne; exact absurd hy hne
              | parent hne hx' ih =>
                rename_i u v
                intro hy _
                by_cases hpr : T.parent v = T.root
                · have hvc : v = c₀ := huniq v ⟨hne, hpr⟩
                  rw [hvc]; exact PhylogeneticTree.IsAncestor.refl
                · exact PhylogeneticTree.IsAncestor.parent hne (ih hy hpr)
            exact hstep T.root ⟨0, by omega⟩ (T.root_isAncestor ⟨0, by omega⟩) rfl (by
              intro hval; have hv := congrArg Fin.val hval; dsimp only at hv
              have := T.root_nonleaf; omega)
          have hle0 := Finset.min'_le (T.clade c₀) ⟨0, by omega⟩ h0_mem
          exact Fin.ext (Nat.le_zero.mp hle0)
        rw [PhylogeneticTree.minTaxon_def, hl0] at hne1
        exact hne1 rfl
      rw [hwr, hroot_lbl] at hw'_lbl
      obtain ⟨c₀, hc₀, huniq⟩ := T.root_outdeg_one
      have h1_lt : 1 < T.nodeLabel w' := by
        obtain ⟨d₁, d₂, hdne, hd₁r, hd₂r, hdch⟩ :=
          T.internal_outdeg_two w' (by omega) hw'_root
        have hd₁_ch : d₁ ∈ T.children w' :=
          (T.mem_children_iff).mpr ⟨hd₁r, (hdch d₁ hd₁r).mpr (Or.inl rfl)⟩
        have hd₂_ch : d₂ ∈ T.children w' :=
          (T.mem_children_iff).mpr ⟨hd₂r, (hdch d₂ hd₂r).mpr (Or.inr rfl)⟩
        have hdisj : Disjoint (T.clade d₁) (T.clade d₂) := by
          rw [Finset.disjoint_left]; intro a ha1 ha2
          rw [T.mem_clade_iff] at ha1 ha2
          have hp1 : T.parent d₁ = w' := (T.mem_children_iff.mp hd₁_ch).2
          have hp2 : T.parent d₂ = w' := (T.mem_children_iff.mp hd₂_ch).2
          rcases ancestor_chain_rf T ha1 ha2 with h12 | h21
          · cases h12 with
            | refl => exact hdne rfl
            | @parent _ _ hanc_p =>
              have hd_lt := T.depth_parent_lt d₁ hd₁r
              have hd_le := T.isAncestor_depth_le hanc_p
              rw [hp1] at hd_lt; rw [hp2] at hd_le; omega
          · cases h21 with
            | refl => exact hdne rfl
            | @parent _ _ hanc_p =>
              have hd_lt := T.depth_parent_lt d₂ hd₂r
              have hd_le := T.isAncestor_depth_le hanc_p
              rw [hp2] at hd_lt; rw [hp1] at hd_le; omega
        have hm1 := T.one_le_minTaxon d₁
        have hm2 := T.one_le_minTaxon d₂
        have hne_m : T.minTaxon d₁ ≠ T.minTaxon d₂ := by
          intro heq
          have hm1_mem := Finset.min'_mem (T.clade d₁) (T.clade_nonempty d₁)
          have hm2_mem := Finset.min'_mem (T.clade d₂) (T.clade_nonempty d₂)
          rw [PhylogeneticTree.minTaxon_def, PhylogeneticTree.minTaxon_def] at heq
          have heq' : (T.clade d₁).min' (T.clade_nonempty d₁) =
              (T.clade d₂).min' (T.clade_nonempty d₂) := Fin.ext (by omega)
          exact Finset.disjoint_left.mp hdisj hm1_mem (heq' ▸ hm2_mem)
        have hle1 : T.minTaxon d₁ ≤ T.nodeLabel w' := by
          rw [PhylogeneticTree.nodeLabel_def, dite_eq_left ⟨d₁, hd₁_ch⟩]
          exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hd₁_ch)
        have hle2 : T.minTaxon d₂ ≤ T.nodeLabel w' := by
          rw [PhylogeneticTree.nodeLabel_def, dite_eq_left ⟨d₂, hd₂_ch⟩]
          exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ hd₂_ch)
        omega
      omega
    exact clade_ssubset_of_mem_children T hw_nl hw_ne_root hch
  · rw [PhylogeneticTree.ltsNodes_def, hpath, dite_eq_right hne] at hr; simp at hr

/-- **Proposition 4(a) cardinality form (`\label{prop:RF1}`(a), `appendix.tex` line 48)**:
`|(T.ltsNodes i)[r + 1]| < |(T.ltsNodes i)[r]|` along every LTS. -/
theorem ltsNodes_clade_card_strictAnti {n : ℕ} (T : PhylogeneticTree n) {i r : ℕ}
    (hi1 : 1 ≤ i) (hin : i ≤ n) (hr : r + 1 < (T.ltsNodes i).length) :
    (T.clade ((T.ltsNodes i)[r + 1]'hr)).card < (T.clade ((T.ltsNodes i)[r]'(by omega))).card :=
  Finset.card_lt_card (ltsNodes_clade_ssubset T hi1 hin hr)

/-- Equal clades determine equal minimum taxa (`appendix.tex` lines 57–61). -/
theorem minTaxon_eq_of_clade_eq {n : ℕ} (T₁ T₂ : PhylogeneticTree n)
    {u₁ u₂ : Fin (2 * n)} (hcl : T₁.clade u₁ = T₂.clade u₂) :
    T₁.minTaxon u₁ = T₂.minTaxon u₂ := by
  simp only [PhylogeneticTree.minTaxon_def, hcl]

/-- **Proposition 4(b) (`\label{prop:RF1}`(b), `appendix.tex` lines 50–51)**: for any two
phylogenetic trees `T₁` and `T₂` on `n` taxa and any internal nodes `u₁` of `T₁` and `u₂` of `T₂`,
if `T₁.clade u₁ = T₂.clade u₂`, then `u₁` and `u₂` appear on the LTS of the same taxon
`t = T₁.minTaxon u₁ = T₂.minTaxon u₂` in `T₁` and `T₂`. -/
theorem same_lts_of_clade_eq {n : ℕ} (T₁ T₂ : PhylogeneticTree n)
    {u₁ u₂ : Fin (2 * n)} (hu₁ : n ≤ u₁.val) (hr₁ : u₁ ≠ T₁.root)
    (hu₂ : n ≤ u₂.val) (hr₂ : u₂ ≠ T₂.root) (hcl : T₁.clade u₁ = T₂.clade u₂) :
    ∃ t : ℕ, 1 ≤ t ∧ t ≤ n ∧
      T₁.minTaxon u₁ = t ∧ T₂.minTaxon u₂ = t ∧
      T₁.nodeLabel u₁ ∈ T₁.lts t ∧ T₂.nodeLabel u₂ ∈ T₂.lts t := by
  set t := T₁.minTaxon u₁
  have ht2 : T₂.minTaxon u₂ = t := (minTaxon_eq_of_clade_eq T₁ T₂ hcl).symm
  have ht1_le : 1 ≤ t := T₁.one_le_minTaxon u₁
  have htn : t ≤ n := T₁.minTaxon_le_n u₁
  refine ⟨t, ht1_le, htn, rfl, ht2, ?_, ?_⟩
  · exact (mem_lts_iff T₁ ht1_le htn).1.mpr ⟨u₁, hu₁, hr₁, rfl, rfl⟩
  · exact (mem_lts_iff T₂ ht1_le htn).1.mpr ⟨u₂, hu₂, hr₂, ht2, rfl⟩

end PropositionRF1

section RobinsonFouldsDistance

/-- The finset of non-root internal nodes of `T`. -/
noncomputable def PhylogeneticTree.internalNodes {n : ℕ} (T : PhylogeneticTree n) :
    Finset (Fin (2 * n)) :=
  Finset.univ.filter (fun u ↦ n ≤ u.val ∧ u ≠ T.root)

/-- The set of internal clades `{T.clade u | u ∈ T.internalNodes}` of `T`
(`appendix.tex` lines 25, 37). -/
noncomputable def PhylogeneticTree.internalClades {n : ℕ} (T : PhylogeneticTree n) :
    Finset (Finset (Fin n)) :=
  T.internalNodes.image T.clade

/-- The set of clades of internal nodes on the `t`-LTS of `T` (`appendix.tex` lines 66–70). -/
noncomputable def PhylogeneticTree.ltsClades {n : ℕ} (T : PhylogeneticTree n) (t : ℕ) :
    Finset (Finset (Fin n)) :=
  (T.internalNodes.filter (fun u ↦ T.minTaxon u = t)).image T.clade

/-- Robinson–Foulds distance `d_RF(T₁, T₂)` (`appendix.tex` lines 24–25): the number of internal
clades appearing in one tree but not the other. -/
noncomputable def rfDist {n : ℕ} (T₁ T₂ : PhylogeneticTree n) : ℕ :=
  (symmDiff T₁.internalClades T₂.internalClades).card

theorem rfDist_self {n : ℕ} (T : PhylogeneticTree n) : rfDist T T = 0 := by
  simp [rfDist]

theorem rfDist_comm {n : ℕ} (T₁ T₂ : PhylogeneticTree n) : rfDist T₁ T₂ = rfDist T₂ T₁ := by
  simp [rfDist, symmDiff_comm]

theorem rfDist_triangle {n : ℕ} (T₁ T₂ T₃ : PhylogeneticTree n) :
    rfDist T₁ T₃ ≤ rfDist T₁ T₂ + rfDist T₂ T₃ := by
  rw [rfDist, rfDist, rfDist]
  have hsub : symmDiff T₁.internalClades T₃.internalClades ⊆
      symmDiff T₁.internalClades T₂.internalClades ∪
        symmDiff T₂.internalClades T₃.internalClades := by
    intro C hC
    simp only [Finset.mem_symmDiff, Finset.mem_union] at hC ⊢
    rcases hC with ⟨h1, h3⟩ | ⟨h3, h1⟩
    · by_cases h2 : C ∈ T₂.internalClades
      · exact Or.inr (Or.inl ⟨h2, h3⟩)
      · exact Or.inl (Or.inl ⟨h1, h2⟩)
    · by_cases h2 : C ∈ T₂.internalClades
      · exact Or.inl (Or.inr ⟨h2, h1⟩)
      · exact Or.inr (Or.inr ⟨h3, h2⟩)
  exact (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)

theorem internalClades_eq_biUnion_ltsClades {n : ℕ} (T : PhylogeneticTree n) :
    T.internalClades = (Finset.Icc 1 n).biUnion T.ltsClades := by
  ext C
  simp only [PhylogeneticTree.internalClades, PhylogeneticTree.ltsClades,
    PhylogeneticTree.internalNodes, Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_image,
    Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, ⟨hu, hr⟩, rfl⟩
    exact ⟨T.minTaxon u, ⟨T.one_le_minTaxon u, T.minTaxon_le_n u⟩, u, ⟨⟨hu, hr⟩, rfl⟩, rfl⟩
  · rintro ⟨t, _, u, ⟨⟨hu, hr⟩, _⟩, rfl⟩
    exact ⟨u, ⟨hu, hr⟩, rfl⟩

/-- **RF-Distance Algorithm correctness (`appendix.tex` lines 68–98)**: `rfDist T₁ T₂` decomposes
as the sum over taxa `t ∈ {1, ..., n}` of the symmetric difference of clades along the `t`-LTS of
`T₁` and `T₂`. -/
theorem rfDist_eq_sum_lts_symmDiff {n : ℕ} (T₁ T₂ : PhylogeneticTree n) :
    rfDist T₁ T₂ = ∑ t ∈ Finset.Icc 1 n, (symmDiff (T₁.ltsClades t) (T₂.ltsClades t)).card := by
  have hpart : ∀ (T : PhylogeneticTree n) {t₁ t₂ : ℕ},
      t₁ ≠ t₂ → Disjoint (T.ltsClades t₁) (T.ltsClades t₂) := by
    intro T t₁ t₂ hne
    rw [Finset.disjoint_left]
    intro C h1 h2
    simp only [PhylogeneticTree.ltsClades, Finset.mem_image, Finset.mem_filter] at h1 h2
    obtain ⟨u₁, ⟨_, ht1⟩, rfl⟩ := h1
    obtain ⟨u₂, ⟨_, ht2⟩, hcl⟩ := h2
    exact hne (ht1.symm.trans ((minTaxon_eq_of_clade_eq T T hcl.symm).trans ht2))
  have hsd : symmDiff T₁.internalClades T₂.internalClades =
      (Finset.Icc 1 n).biUnion (fun t ↦ symmDiff (T₁.ltsClades t) (T₂.ltsClades t)) := by
    rw [internalClades_eq_biUnion_ltsClades T₁, internalClades_eq_biUnion_ltsClades T₂]
    ext C
    simp only [Finset.mem_symmDiff, Finset.mem_biUnion]
    refine ⟨?_, ?_⟩
    · rintro (⟨⟨t, ht, hC1⟩, hnot2⟩ | ⟨⟨t, ht, hC2⟩, hnot1⟩)
      · exact ⟨t, ht, Or.inl ⟨hC1, fun hC2 ↦ hnot2 ⟨t, ht, hC2⟩⟩⟩
      · exact ⟨t, ht, Or.inr ⟨hC2, fun hC1 ↦ hnot1 ⟨t, ht, hC1⟩⟩⟩
    · rintro ⟨t, ht, ⟨hC1, hnot2⟩ | ⟨hC2, hnot1⟩⟩
      · refine Or.inl ⟨⟨t, ht, hC1⟩, ?_⟩
        rintro ⟨t', _, hC2'⟩
        by_cases htt' : t = t'
        · subst htt'; exact hnot2 hC2'
        · simp only [PhylogeneticTree.ltsClades, Finset.mem_image, Finset.mem_filter] at hC1 hC2'
          obtain ⟨u₁, ⟨_, ht1⟩, rfl⟩ := hC1
          obtain ⟨u₂, ⟨_, ht2⟩, hcl⟩ := hC2'
          exact htt' (ht1.symm.trans ((minTaxon_eq_of_clade_eq T₁ T₂ hcl.symm).trans ht2))
      · refine Or.inr ⟨⟨t, ht, hC2⟩, ?_⟩
        rintro ⟨t', _, hC1'⟩
        by_cases htt' : t = t'
        · subst htt'; exact hnot1 hC1'
        · simp only [PhylogeneticTree.ltsClades, Finset.mem_image, Finset.mem_filter] at hC1' hC2
          obtain ⟨u₁, ⟨_, ht1⟩, hcl⟩ := hC1'
          obtain ⟨u₂, ⟨_, ht2⟩, rfl⟩ := hC2
          exact htt' (ht2.symm.trans ((minTaxon_eq_of_clade_eq T₁ T₂ hcl).symm.trans ht1))
  rw [rfDist, hsd, Finset.card_biUnion]
  intro t₁ _ t₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro C h1 h2
  simp only [Finset.mem_symmDiff] at h1 h2
  rcases h1 with ⟨h1a, _⟩ | ⟨h1b, _⟩ <;> rcases h2 with ⟨h2a, _⟩ | ⟨h2b, _⟩
  · exact Finset.disjoint_left.mp (hpart T₁ hne) h1a h2a
  · simp only [PhylogeneticTree.ltsClades, Finset.mem_image, Finset.mem_filter] at h1a h2b
    obtain ⟨u₁, ⟨_, ht1⟩, rfl⟩ := h1a
    obtain ⟨u₂, ⟨_, ht2⟩, hcl⟩ := h2b
    exact hne (ht1.symm.trans ((minTaxon_eq_of_clade_eq T₁ T₂ hcl.symm).trans ht2))
  · simp only [PhylogeneticTree.ltsClades, Finset.mem_image, Finset.mem_filter] at h1b h2a
    obtain ⟨u₁, ⟨_, ht1⟩, hcl⟩ := h1b
    obtain ⟨u₂, ⟨_, ht2⟩, rfl⟩ := h2a
    exact hne (ht1.symm.trans ((minTaxon_eq_of_clade_eq T₁ T₂ hcl.symm).symm.trans ht2))
  · exact Finset.disjoint_left.mp (hpart T₂ hne) h1b h2b

end RobinsonFouldsDistance

end Papers.arxiv_2405_07110
