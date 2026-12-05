module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Asaf Petruschka, "Fault-Equivalent Lowest
   Common Ancestors", arXiv:2411.11049, https://arxiv.org/abs/2411.11049. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_11049.Defs

/-!
# Algorithm `A`, Fault Equivalence, and Unique Minimality of `FLCA(M, f)`

Formalization of Algorithm `A` (`alg:FLCA`, `main.tex:226-242`), Lemma 3 (`cl:between-ell-and-M`),
Claim 4 (`cl:fault-equivalent`), Claim 5 (`cl:unique-minimal`), the LCA characterization for
`f = 1` (`main.tex:169-178`), and Theorem 1(1) (`thm:FLCA` part 1, `main.tex:192`) from
Asaf Petruschka, *"Fault-Equivalent Lowest Common Ancestors"* (`arXiv:2411.11049`).

## Main definitions

* `Papers.arxiv_2411_11049.algFLCA`: recursive Algorithm `A` computing `FLCA(M, f)`.

## Main results

* `Papers.arxiv_2411_11049.lemma_between_lca_and_M`: Lemma 3 (`{LCA(M)} ≽ M* ≽ M`).
* `Papers.arxiv_2411_11049.mem_algFLCA_exists_subset_lca`: every vertex of `M*` is the LCA of
  some nonempty subset of `M` (`main.tex:176`).
* `Papers.arxiv_2411_11049.claim_fault_equivalent`: Claim 4 (`M* ~_f M`).
* `Papers.arxiv_2411_11049.claim_unique_minimal`: Claim 5 (minimality and uniqueness of `M*`).
* `Papers.arxiv_2411_11049.theorem_flca_exists_unique`: Theorem 1(1) (existence and uniqueness
  of the minimum-size `f`-fault-equivalent set).
* `Papers.arxiv_2411_11049.algFLCA_one`, `Papers.arxiv_2411_11049.lca_unique_single_fault`:
  single-failure equivalence `FLCA(M, 1) = {LCA(M)}` (`main.tex:169-178`).
-/

public section

namespace Papers.arxiv_2411_11049

open SimpleGraph

variable {V : Type*} {T : SimpleGraph V}

/-- Algorithm `A` (`alg:FLCA`, `main.tex:226-242`) computing `FLCA(M, f)` by strong recursion
on the fault parameter `f`. -/
noncomputable def algFLCA (hT : T.IsTree) (s : V) (M : Finset V) (hM : M.Nonempty) :
    ℕ → Finset V
  | f => by
    classical
    exact
      let ℓ := lca hT s M hM
      if hℓ : ℓ ∈ M then {ℓ}
      else
        let U := activeChildren hT s M ℓ
        if hd : f < U.card then {ℓ}
        else
          U.attach.biUnion fun u ↦
            have h2 : 2 ≤ U.card := two_le_card_activeChildren_of_lca_not_mem hT s hM hℓ
            have hf_lt : f - U.card + 1 < f := by omega
            have hne : (sectorPart hT s M u.1).Nonempty :=
              ((mem_activeChildren_iff hT s).mp u.2).2
            algFLCA hT s (sectorPart hT s M u.1) hne (f - U.card + 1)
termination_by f => f

/-- Base case 1 of Algorithm `A` (`line:l-in-M`): if `LCA(M) ∈ M`, then `algFLCA` returns
`{LCA(M)}`. -/
theorem algFLCA_of_lca_mem (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty) (f : ℕ)
    (hℓ : lca hT s M hM ∈ M) :
    algFLCA hT s M hM f = {lca hT s M hM} := by
  rw [algFLCA]
  simp [hℓ]

/-- Base case 2 of Algorithm `A` (`line:d-vs-f`): if `LCA(M) ∉ M` and `d > f`, then `algFLCA`
returns `{LCA(M)}`. -/
theorem algFLCA_of_lt_card (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty) (f : ℕ)
    (hℓ : lca hT s M hM ∉ M) (hd : f < (activeChildren hT s M (lca hT s M hM)).card) :
    algFLCA hT s M hM f = {lca hT s M hM} := by
  rw [algFLCA]
  simp [hℓ, hd]

/-- Recursive equation of Algorithm `A` (`line:recurse`): if `LCA(M) ∉ M` and `d ≤ f`, then
`algFLCA` returns the union of recursive calls on `M ∩ V(T_u)` with parameter `f - d + 1`. -/
theorem algFLCA_recurse [DecidableEq V] (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty)
    (f : ℕ) (hℓ : lca hT s M hM ∉ M)
    (hd : (activeChildren hT s M (lca hT s M hM)).card ≤ f) :
    algFLCA hT s M hM f =
      (activeChildren hT s M (lca hT s M hM)).attach.biUnion fun u ↦
        algFLCA hT s (sectorPart hT s M u.1)
          (((mem_activeChildren_iff hT s).mp u.2).2)
          (f - (activeChildren hT s M (lca hT s M hM)).card + 1) := by
  rw [algFLCA]
  have hnot : ¬ f < (activeChildren hT s M (lca hT s M hM)).card := not_lt.mpr hd
  simp only [hℓ, ↓reduceDIte, hnot]
  ext x
  simp

/-- For `f = 1`, Algorithm `A` always returns `{LCA(M)}` (`main.tex:178`). -/
@[simp]
theorem algFLCA_one (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty) :
    algFLCA hT s M hM 1 = {lca hT s M hM} := by
  by_cases hℓ : lca hT s M hM ∈ M
  · exact algFLCA_of_lca_mem hT s hM 1 hℓ
  · have h2 := two_le_card_activeChildren_of_lca_not_mem hT s hM hℓ
    exact algFLCA_of_lt_card hT s hM 1 hℓ (by omega)

/-- For a singleton `{v}`, Algorithm `A` always returns `{v}`. -/
@[simp]
theorem algFLCA_singleton (hT : T.IsTree) (s : V) (v : V) (f : ℕ) :
    algFLCA hT s {v} (Finset.singleton_nonempty v) f = {v} := by
  have hmem : lca hT s {v} (Finset.singleton_nonempty v) ∈ ({v} : Finset V) := by
    simp
  rw [algFLCA_of_lca_mem hT s _ f hmem, lca_singleton]

/-- Lemma 3 (`cl:between-ell-and-M`, `main.tex:263-265`): `{LCA(M)} ≽ M* ≽ M`. -/
theorem lemma_between_lca_and_M (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty) (f : ℕ) :
    Covers hT s {lca hT s M hM} (algFLCA hT s M hM f) ∧
    Covers hT s (algFLCA hT s M hM f) M := by
  classical
  induction f using Nat.strong_induction_on generalizing M with
  | ind f ih =>
    set ℓ := lca hT s M hM
    by_cases hℓ : ℓ ∈ M
    · rw [algFLCA_of_lca_mem hT s hM f hℓ]
      exact ⟨covers_refl hT s {ℓ}, covers_singleton_lca hT s hM⟩
    · set U := activeChildren hT s M ℓ
      by_cases hd : f < U.card
      · rw [algFLCA_of_lt_card hT s hM f hℓ hd]
        exact ⟨covers_refl hT s {ℓ}, covers_singleton_lca hT s hM⟩
      · have hle : U.card ≤ f := not_lt.mp hd
        have h2 : 2 ≤ U.card := two_le_card_activeChildren_of_lca_not_mem hT s hM hℓ
        have hlt : f - U.card + 1 < f := by omega
        rw [algFLCA_recurse hT s hM f hℓ hle]
        constructor
        · refine covers_biUnion_right hT s U.attach {ℓ} _ fun u _ ↦ ?_
          have hne : (sectorPart hT s M u.1).Nonempty :=
            ((mem_activeChildren_iff hT s).mp u.2).2
          have hih := (ih (f - U.card + 1) hlt hne).1
          have hℓ_lca : Covers hT s {ℓ} {lca hT s (sectorPart hT s M u.1) hne} :=
            (covers_singleton_iff hT s _ _).mpr
              (lca_isAncestor_lca_of_subset hT s hM hne (sectorPart_subset hT s M u.1))
          exact hℓ_lca.trans hih
        · have hpart : U.attach.biUnion (fun u ↦ sectorPart hT s M u.1) = M :=
            calc
              U.attach.biUnion (fun u ↦ sectorPart hT s M u.1) = U.biUnion (sectorPart hT s M) := by
                ext x
                simp
              _ = M := biUnion_sectorPart_activeChildren hT s hM hℓ
          have hcov := covers_biUnion hT s U.attach
            (fun u ↦ algFLCA hT s (sectorPart hT s M u.1)
              (((mem_activeChildren_iff hT s).mp u.2).2) (f - U.card + 1))
            (fun u ↦ sectorPart hT s M u.1) fun u _ ↦
              (ih (f - U.card + 1) hlt (((mem_activeChildren_iff hT s).mp u.2).2)).2
          rwa [hpart] at hcov

/-- Every vertex in `algFLCA hT s M hM f` lies in the subtree of `LCA(M)`. -/
theorem isAncestor_lca_of_mem_algFLCA (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty)
    (f : ℕ) {x : V} (hx : x ∈ algFLCA hT s M hM f) :
    hT.IsAncestor s (lca hT s M hM) x := by
  obtain ⟨a, ha, hax⟩ := (lemma_between_lca_and_M hT s hM f).1 x hx
  rwa [Finset.mem_singleton.mp ha] at hax

/-- If `M ⊆ V(T_u)`, then `algFLCA hT s M hM f ⊆ V(T_u)`. -/
theorem mem_sector_of_mem_algFLCA (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty)
    (f : ℕ) {u x : V} (hMu : ∀ v ∈ M, hT.IsAncestor s u v) (hx : x ∈ algFLCA hT s M hM f) :
    hT.IsAncestor s u x :=
  hT.isAncestor_trans (isAncestor_lca_of_forall hT s hM hMu)
    (isAncestor_lca_of_mem_algFLCA hT s hM f hx)

/-- `algFLCA hT s M hM f` is always nonempty. -/
theorem algFLCA_nonempty (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty) (f : ℕ) :
    (algFLCA hT s M hM f).Nonempty := by
  obtain ⟨v, hv⟩ := hM
  obtain ⟨a, ha, -⟩ := (lemma_between_lca_and_M hT s ⟨v, hv⟩ f).2 v hv
  exact ⟨a, ha⟩

/-- In the recursive branch, the outputs `M*_u` for distinct active children `u` of `LCA(M)` are
pairwise disjoint. -/
theorem pairwiseDisjoint_algFLCA_activeChildren (hT : T.IsTree) (s : V)
    {M : Finset V} (hM : M.Nonempty) (f : ℕ) :
    Set.PairwiseDisjoint
      ((activeChildren hT s M (lca hT s M hM)).attach :
        Set {u // u ∈ activeChildren hT s M (lca hT s M hM)})
      (fun u ↦ algFLCA hT s (sectorPart hT s M u.1)
        (((mem_activeChildren_iff hT s).mp u.2).2)
        (f - (activeChildren hT s M (lca hT s M hM)).card + 1)) := by
  intro u₁ _ u₂ _ hne
  dsimp only [Function.onFun]
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  have hval : u₁.1 ≠ u₂.1 := fun h ↦ hne (Subtype.ext h)
  have hc₁ : hT.IsChild s (lca hT s M hM) u₁.1 := ((mem_activeChildren_iff hT s).mp u₁.2).1
  have hc₂ : hT.IsChild s (lca hT s M hM) u₂.1 := ((mem_activeChildren_iff hT s).mp u₂.2).1
  have hx₁' : hT.IsAncestor s u₁.1 x :=
    mem_sector_of_mem_algFLCA hT s _ _ (fun v hv ↦ ((mem_sectorPart_iff hT s).mp hv).2) hx₁
  have hx₂' : hT.IsAncestor s u₂.1 x :=
    mem_sector_of_mem_algFLCA hT s _ _ (fun v hv ↦ ((mem_sectorPart_iff hT s).mp hv).2) hx₂
  exact Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hval)
    ((hT.mem_sector_iff (o := s)).mpr hx₁') ((hT.mem_sector_iff (o := s)).mpr hx₂')

/-- In the recursive branch, `|M*| = ∑_{u ∈ U} |M*_u|` (`main.tex:346-347`). -/
theorem card_algFLCA_recurse (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty) (f : ℕ)
    (hℓ : lca hT s M hM ∉ M)
    (hd : (activeChildren hT s M (lca hT s M hM)).card ≤ f) :
    (algFLCA hT s M hM f).card =
      ∑ u ∈ (activeChildren hT s M (lca hT s M hM)).attach,
        (algFLCA hT s (sectorPart hT s M u.1)
          (((mem_activeChildren_iff hT s).mp u.2).2)
          (f - (activeChildren hT s M (lca hT s M hM)).card + 1)).card := by
  classical
  rw [algFLCA_recurse hT s hM f hℓ hd]
  exact Finset.card_biUnion (pairwiseDisjoint_algFLCA_activeChildren hT s hM f)

/-- Every vertex in `FLCA(M, f)` is the LCA of some nonempty subset of `M` (`main.tex:176`). -/
theorem mem_algFLCA_exists_subset_lca (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty)
    (f : ℕ) {x : V} (hx : x ∈ algFLCA hT s M hM f) :
    ∃ S : Finset V, ∃ hS : S.Nonempty, S ⊆ M ∧ x = lca hT s S hS := by
  classical
  induction f using Nat.strong_induction_on generalizing M with
  | ind f ih =>
    set ℓ := lca hT s M hM
    by_cases hℓ : ℓ ∈ M
    · rw [algFLCA_of_lca_mem hT s hM f hℓ, Finset.mem_singleton] at hx
      exact ⟨M, hM, Finset.Subset.refl M, hx⟩
    · set U := activeChildren hT s M ℓ
      by_cases hd : f < U.card
      · rw [algFLCA_of_lt_card hT s hM f hℓ hd, Finset.mem_singleton] at hx
        exact ⟨M, hM, Finset.Subset.refl M, hx⟩
      · have hle : U.card ≤ f := not_lt.mp hd
        have h2 : 2 ≤ U.card := two_le_card_activeChildren_of_lca_not_mem hT s hM hℓ
        have hlt : f - U.card + 1 < f := by omega
        rw [algFLCA_recurse hT s hM f hℓ hle, Finset.mem_biUnion] at hx
        obtain ⟨u, _, hxu⟩ := hx
        have hne : (sectorPart hT s M u.1).Nonempty :=
          ((mem_activeChildren_iff hT s).mp u.2).2
        obtain ⟨S, hS, hSsub, hxeq⟩ := ih (f - U.card + 1) hlt hne hxu
        exact ⟨S, hS, hSsub.trans (sectorPart_subset hT s M u.1), hxeq⟩

/-- Claim 4 (`cl:fault-equivalent`, `main.tex:279-281`): `M* ~_f M`. -/
theorem claim_fault_equivalent (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty)
    {f : ℕ} (hf : 1 ≤ f) :
    FaultEquiv hT s f (algFLCA hT s M hM f) M := by
  classical
  induction f using Nat.strong_induction_on generalizing M with
  | ind f ih =>
    intro F hF
    constructor
    · intro hFMstar
      exact hFMstar.trans (lemma_between_lca_and_M hT s hM f).2
    · intro hFM
      set ℓ := lca hT s M hM
      by_cases hFℓ : Covers hT s F {ℓ}
      · exact hFℓ.trans (lemma_between_lca_and_M hT s hM f).1
      · have hnoAnc : ∀ x ∈ F, ¬ hT.IsAncestor s x ℓ := by
          intro x hx hanc
          exact hFℓ (fun y hy ↦ by rw [Finset.mem_singleton.mp hy]; exact ⟨x, hx, hanc⟩)
        have hℓ : ℓ ∉ M := by
          intro hmem
          obtain ⟨x, hxF, hxAnc⟩ := hFM ℓ hmem
          exact hnoAnc x hxF hxAnc
        set U := activeChildren hT s M ℓ
        have h2 : 2 ≤ U.card := two_le_card_activeChildren_of_lca_not_mem hT s hM hℓ
        have hFu_nonempty : ∀ u ∈ U, (sectorPart hT s F u).Nonempty := by
          intro u huU
          obtain ⟨huc, v, hvMu⟩ := (mem_activeChildren_iff hT s).mp huU
          obtain ⟨hvM, huv⟩ := (mem_sectorPart_iff hT s).mp hvMu
          obtain ⟨x, hxF, hxv⟩ := hFM v hvM
          rcases isAncestor_total_of_isAncestor hT hxv huv with hxu | hux
          · by_cases hxeq : x = u
            · subst hxeq
              exact ⟨x, (mem_sectorPart_iff hT s).mpr ⟨hxF, hT.isAncestor_refl s x⟩⟩
            · have hparent := (hT.isAncestor_iff_eq_or_isAncestor_treeParent huc.ne_root).mp hxu
              rcases hparent with rfl | hxp
              · exact (hxeq rfl).elim
              · rw [hT.isAncestor_treeParent_of_isChild huc] at hxp
                exact (hnoAnc x hxF hxp).elim
          · exact ⟨x, (mem_sectorPart_iff hT s).mpr ⟨hxF, hux⟩⟩
        have hdisjF : Set.PairwiseDisjoint (U : Set V) (fun u ↦ sectorPart hT s F u) := by
          intro u₁ hu₁ u₂ hu₂ hne
          exact disjoint_sectorPart_of_isChild_ne hT
            ((mem_activeChildren_iff hT s).mp hu₁).1
            ((mem_activeChildren_iff hT s).mp hu₂).1 hne F
        have hbiU_sub : U.biUnion (sectorPart hT s F) ⊆ F :=
          Finset.biUnion_subset.mpr fun u _ ↦ sectorPart_subset hT s F u
        have hsum_le : ∑ u ∈ U, (sectorPart hT s F u).card ≤ F.card := by
          rw [← Finset.card_biUnion hdisjF]
          exact Finset.card_le_card hbiU_sub
        have hd_le_F : U.card ≤ F.card := by
          calc
            U.card = ∑ _u ∈ U, 1 := by simp
            _ ≤ ∑ u ∈ U, (sectorPart hT s F u).card :=
              Finset.sum_le_sum fun u hu ↦ Finset.card_pos.mpr (hFu_nonempty u hu)
            _ ≤ F.card := hsum_le
        have hle : U.card ≤ f := hd_le_F.trans hF
        have hlt : f - U.card + 1 < f := by omega
        have hpos : 1 ≤ f - U.card + 1 := by omega
        rw [algFLCA_recurse hT s hM f hℓ hle]
        have hF_cov_biU : Covers hT s F (U.attach.biUnion fun u ↦ sectorPart hT s F u.1) :=
          covers_of_subset (Finset.biUnion_subset.mpr fun u _ ↦ sectorPart_subset hT s F u.1)
        refine hF_cov_biU.trans (covers_biUnion hT s U.attach _ _ fun u _ ↦ ?_)
        have huc : hT.IsChild s ℓ u.1 := ((mem_activeChildren_iff hT s).mp u.2).1
        have hne : (sectorPart hT s M u.1).Nonempty := ((mem_activeChildren_iff hT s).mp u.2).2
        have hFu_cov_Mu : Covers hT s (sectorPart hT s F u.1) (sectorPart hT s M u.1) := by
          refine (hFM.mono_right (sectorPart_subset hT s M u.1)).subset_of_sector
            (fun b hb ↦ (hT.mem_sector_iff (o := s)).mpr ((mem_sectorPart_iff hT s).mp hb).2) ?_
          intro a haF hloc
          rcases hloc with haSec | haPath
          · exact (mem_sectorPart_iff hT s).mpr ⟨haF, (hT.mem_sector_iff (o := s)).mp haSec⟩
          · have hau : hT.IsAncestor s a u.1 := (hT.isAncestor_def s a u.1).mpr haPath
            rcases (hT.isAncestor_iff_eq_or_isAncestor_treeParent huc.ne_root).mp hau with
              rfl | haPar
            · exact (mem_sectorPart_iff hT s).mpr ⟨haF, hT.isAncestor_refl s u.1⟩
            · rw [hT.isAncestor_treeParent_of_isChild huc] at haPar
              exact (hnoAnc a haF haPar).elim
        have hFu_card : (sectorPart hT s F u.1).card ≤ f - U.card + 1 := by
          have hsplit := Finset.add_sum_erase U (fun w ↦ (sectorPart hT s F w).card) u.2
          have herase : U.card - 1 ≤ ∑ w ∈ U.erase u.1, (sectorPart hT s F w).card := by
            calc
              U.card - 1 = (U.erase u.1).card := (Finset.card_erase_of_mem u.2).symm
              _ = ∑ _w ∈ U.erase u.1, 1 := by simp
              _ ≤ ∑ w ∈ U.erase u.1, (sectorPart hT s F w).card :=
                Finset.sum_le_sum fun w hw ↦
                  Finset.card_pos.mpr (hFu_nonempty w (Finset.mem_of_mem_erase hw))
          omega
        exact (ih (f - U.card + 1) hlt hne hpos (sectorPart hT s F u.1) hFu_card).mpr hFu_cov_Mu

/-- Auxiliary equivalence from Claim 5 (`main.tex:336`): when `U = activeChildren hT s M ℓ`
covers a set `A` and `u ∈ U`, `F' ≽ A ∩ V(T_u)` iff `F' ∪ (U \ {u}) ≽ A`. -/
private theorem covers_union_erase_iff_covers_sectorPart [DecidableEq V]
    (hT : T.IsTree) (s : V) {ℓ : V} {U A F' : Finset V}
    (hUchild : ∀ w ∈ U, hT.IsChild s ℓ w) (hUA : Covers hT s U A) {u : V} (huU : u ∈ U) :
    Covers hT s (F' ∪ U.erase u) A ↔ Covers hT s F' (sectorPart hT s A u) := by
  have huc : hT.IsChild s ℓ u := hUchild u huU
  constructor
  · intro hcov
    refine (hcov.mono_right (sectorPart_subset hT s A u)).subset_of_sector
      (fun b hb ↦ (hT.mem_sector_iff (o := s)).mpr ((mem_sectorPart_iff hT s).mp hb).2) ?_
    intro a ha hloc
    rcases Finset.mem_union.mp ha with haF' | haU
    · exact haF'
    · obtain ⟨hane, hawU⟩ := Finset.mem_erase.mp haU
      have hwc : hT.IsChild s ℓ a := hUchild a hawU
      rcases hloc with haSec | haPath
      · exact (Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne huc hwc hane.symm)
          haSec (hT.self_mem_sector s a)).elim
      · have hau : hT.IsAncestor s a u := (hT.isAncestor_def s a u).mpr haPath
        have hlen_a : T.vertexLength s a = T.vertexLength s ℓ + 1 := hwc.vertexLength_eq
        have hlen_u : T.vertexLength s u = T.vertexLength s ℓ + 1 := huc.vertexLength_eq
        have hlt := hT.vertexLength_lt_of_isAncestor_ne hau hane
        omega
  · intro hF' b hbA
    obtain ⟨w, hwU, hwb⟩ := hUA b hbA
    by_cases hwu : w = u
    · subst hwu
      obtain ⟨a, haF', hab⟩ := hF' b ((mem_sectorPart_iff hT s).mpr ⟨hbA, hwb⟩)
      exact ⟨a, Finset.mem_union_left _ haF', hab⟩
    · exact ⟨w, Finset.mem_union_right _ (Finset.mem_erase.mpr ⟨hwu, hwU⟩), hwb⟩

/-- Claim 5 (`cl:unique-minimal`, `main.tex:310-312`): if `N ~_f M`, then `|N| ≥ |M*|`, with
equality if and only if `N = M*`. -/
theorem claim_unique_minimal (hT : T.IsTree) (s : V) {M N : Finset V} (hM : M.Nonempty)
    {f : ℕ} (hf : 1 ≤ f) (hNM : FaultEquiv hT s f N M) :
    (algFLCA hT s M hM f).card ≤ N.card ∧
    (N.card = (algFLCA hT s M hM f).card ↔ N = algFLCA hT s M hM f) := by
  classical
  induction f using Nat.strong_induction_on generalizing M N with
  | ind f ih =>
    set ℓ := lca hT s M hM
    set U := activeChildren hT s M ℓ
    by_cases hbase : ℓ ∈ M ∨ f < U.card
    · have hMstar : algFLCA hT s M hM f = {ℓ} := by
        rcases hbase with hℓ | hd
        · exact algFLCA_of_lca_mem hT s hM f hℓ
        · by_cases hℓ : ℓ ∈ M
          · exact algFLCA_of_lca_mem hT s hM f hℓ
          · exact algFLCA_of_lt_card hT s hM f hℓ hd
      rw [hMstar, Finset.card_singleton]
      have hNne : N.Nonempty := (hNM.nonempty_iff).mpr hM
      refine ⟨Finset.card_pos.mpr hNne,
        ⟨fun hcard ↦ ?_, fun hEq ↦ by rw [hEq, Finset.card_singleton]⟩⟩
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
      have hvM : Covers hT s {v} M :=
        (hNM {v} (by simpa using hf)).mp (covers_refl hT s {v})
      have hv_anc : hT.IsAncestor s v ℓ :=
        isAncestor_lca_of_forall hT s hM fun m hm ↦ by
          obtain ⟨a, ha, ham⟩ := hvM m hm
          rwa [Finset.mem_singleton.mp ha] at ham
      have hℓv : Covers hT s {ℓ} {v} :=
        (hNM {ℓ} (by simpa using hf)).mpr (covers_singleton_lca hT s hM)
      have hℓ_anc : hT.IsAncestor s ℓ v := (covers_singleton_iff hT s ℓ v).mp hℓv
      rw [hT.isAncestor_antisymm hv_anc hℓ_anc]
    · push Not at hbase
      obtain ⟨hℓ, hle⟩ := hbase
      have h2 : 2 ≤ U.card := two_le_card_activeChildren_of_lca_not_mem hT s hM hℓ
      have hlt : f - U.card + 1 < f := by omega
      have hpos : 1 ≤ f - U.card + 1 := by omega
      have hUchild : ∀ w ∈ U, hT.IsChild s ℓ w := fun w hw ↦
        ((mem_activeChildren_iff hT s).mp hw).1
      have hUM : Covers hT s U M := activeChildren_covers hT s hM hℓ
      have hUN : Covers hT s U N := (hNM U hle).mpr hUM
      have hdisjN : Set.PairwiseDisjoint (U : Set V) (fun u ↦ sectorPart hT s N u) := by
        intro u₁ hu₁ u₂ hu₂ hne
        exact disjoint_sectorPart_of_isChild_ne hT (hUchild u₁ hu₁) (hUchild u₂ hu₂) hne N
      have hN_eq : U.biUnion (sectorPart hT s N) = N := by
        ext v
        simp only [Finset.mem_biUnion, mem_sectorPart_iff]
        constructor
        · rintro ⟨_, -, hvN, -⟩; exact hvN
        · intro hvN
          obtain ⟨u, huU, huv⟩ := hUN v hvN
          exact ⟨u, huU, hvN, huv⟩
      have hN_card : N.card = ∑ u ∈ U.attach, (sectorPart hT s N u.1).card := by
        conv_lhs => rw [← hN_eq]
        rw [Finset.card_biUnion hdisjN, Finset.sum_attach U (fun u ↦ (sectorPart hT s N u).card)]
      have hsub_ih : ∀ u ∈ U.attach,
          (algFLCA hT s (sectorPart hT s M u.1)
            (((mem_activeChildren_iff hT s).mp u.2).2) (f - U.card + 1)).card ≤
            (sectorPart hT s N u.1).card ∧
          ((sectorPart hT s N u.1).card =
            (algFLCA hT s (sectorPart hT s M u.1)
              (((mem_activeChildren_iff hT s).mp u.2).2) (f - U.card + 1)).card ↔
            sectorPart hT s N u.1 =
              algFLCA hT s (sectorPart hT s M u.1)
                (((mem_activeChildren_iff hT s).mp u.2).2) (f - U.card + 1)) := by
        intro u _
        have hne : (sectorPart hT s M u.1).Nonempty := ((mem_activeChildren_iff hT s).mp u.2).2
        have hNuMu : FaultEquiv hT s (f - U.card + 1)
            (sectorPart hT s N u.1) (sectorPart hT s M u.1) := by
          intro F' hF'
          have hFcard : (F' ∪ U.erase u.1).card ≤ f := by
            have h1 := Finset.card_union_le F' (U.erase u.1)
            have h2' := Finset.card_erase_of_mem u.2
            omega
          rw [← covers_union_erase_iff_covers_sectorPart hT s hUchild hUN u.2,
            hNM (F' ∪ U.erase u.1) hFcard,
            covers_union_erase_iff_covers_sectorPart hT s hUchild hUM u.2]
        exact ih (f - U.card + 1) hlt hne hpos hNuMu
      have hcard_le : (algFLCA hT s M hM f).card ≤ N.card := by
        rw [card_algFLCA_recurse hT s hM f hℓ hle, hN_card]
        exact Finset.sum_le_sum fun u hu ↦ (hsub_ih u hu).1
      refine ⟨hcard_le, ⟨fun heq ↦ ?_, fun hEq ↦ by rw [hEq]⟩⟩
      rw [hN_card, card_algFLCA_recurse hT s hM f hℓ hle] at heq
      have hall_card : ∀ u ∈ U.attach,
          (sectorPart hT s N u.1).card =
            (algFLCA hT s (sectorPart hT s M u.1)
              (((mem_activeChildren_iff hT s).mp u.2).2) (f - U.card + 1)).card := by
        intro u hu
        exact ((Finset.sum_eq_sum_iff_of_le (fun w hw ↦ (hsub_ih w hw).1)).mp heq.symm u hu).symm
      rw [← hN_eq, algFLCA_recurse hT s hM f hℓ hle]
      have hN_attach : U.biUnion (sectorPart hT s N) =
          U.attach.biUnion (fun u ↦ sectorPart hT s N u.1) := by
        ext x
        simp
      rw [hN_attach]
      refine Finset.biUnion_congr rfl fun u hu ↦ ?_
      exact (hsub_ih u hu).2.mp (hall_card u hu)

/-- `algFLCA hT s M hM f` solves Problem 1 (`problem`, `main.tex:164-166`). -/
theorem isOptimalFLCA_algFLCA (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty)
    {f : ℕ} (hf : 1 ≤ f) :
    IsOptimalFLCA hT s f M (algFLCA hT s M hM f) :=
  ⟨claim_fault_equivalent hT s hM hf,
    fun _ hNM ↦ (claim_unique_minimal hT s hM hf hNM).1⟩

/-- Theorem 1(1) (`thm:FLCA` part 1, `main.tex:192`): there is a unique set `FLCA(M, f)` having
minimal size among all `f`-fault-equivalent sets to `M`. -/
theorem theorem_flca_exists_unique (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty)
    {f : ℕ} (hf : 1 ≤ f) :
    ∃! Mstar : Finset V, IsOptimalFLCA hT s f M Mstar := by
  refine ⟨algFLCA hT s M hM f, isOptimalFLCA_algFLCA hT s hM hf, fun N ⟨hNM, hmin⟩ ↦ ?_⟩
  have hcm := claim_unique_minimal hT s hM hf hNM
  have hle : N.card ≤ (algFLCA hT s M hM f).card :=
    hmin (algFLCA hT s M hM f) (claim_fault_equivalent hT s hM hf)
  exact hcm.2.mp (le_antisymm hle hcm.1)

/-- Single-failure characterization of LCA (`main.tex:169-174`): `LCA(M)` is the unique vertex
`v` such that `{v} ~_1 M`. -/
theorem lca_unique_single_fault (hT : T.IsTree) (s : V) {M : Finset V} (hM : M.Nonempty) :
    ∃! v : V, FaultEquiv hT s 1 {v} M := by
  refine ⟨lca hT s M hM, ?_, fun v hv ↦ ?_⟩
  · simpa [algFLCA_one] using claim_fault_equivalent hT s hM (f := 1) le_rfl
  · have h := (claim_unique_minimal hT s hM (f := 1) le_rfl hv).2.mp (by simp)
    rw [algFLCA_one] at h
    exact Finset.singleton_injective h

/-- Any `f`-fault-equivalent set `M'` to `M` has the exact same `algFLCA`. -/
theorem algFLCA_eq_of_faultEquiv (hT : T.IsTree) (s : V) {M M' : Finset V}
    (hM : M.Nonempty) (hM' : M'.Nonempty) {f : ℕ} (hf : 1 ≤ f)
    (heq : FaultEquiv hT s f M M') :
    algFLCA hT s M hM f = algFLCA hT s M' hM' f := by
  have h1 : IsOptimalFLCA hT s f M (algFLCA hT s M hM f) := isOptimalFLCA_algFLCA hT s hM hf
  have h2 : IsOptimalFLCA hT s f M (algFLCA hT s M' hM' f) := by
    refine ⟨(claim_fault_equivalent hT s hM' hf).trans heq.symm, fun N hNM ↦ ?_⟩
    exact (claim_unique_minimal hT s hM' hf (hNM.trans heq)).1
  obtain ⟨Mstar, -, huniq⟩ := theorem_flca_exists_unique hT s hM hf
  exact (huniq _ h1).trans (huniq _ h2).symm

end Papers.arxiv_2411_11049
