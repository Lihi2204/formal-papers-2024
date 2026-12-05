module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Renato Vizuete, Julien M. Hendrickx,
   "Nonlinear identifiability of directed acyclic graphs with partial excitation and
   measurement", arXiv:2409.03559, https://arxiv.org/abs/2409.03559. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_03559.Model

/-!
# Full Measurement Equivalence, Node Removal, and Causal Output Synthesis

This module establishes the full-measurement equivalence theorem for directed acyclic graphs in the
pure nonlinear class `\mathcal{F}_{Z,NL}`, together with the node-removal reduction lemma, the
analytic translation-rigidity auxiliary lemma, the action-count reduction for redundant patterns,
and the existence of an `n`-action identifiable pattern via exact causal output synthesis.

## Main declarations

* Input–output map identifiability predicates: `IoMapIdentifiableAt`, `IoMapIdentifiable`, and
  their membership/monotonicity API.
* Analytic translation rigidity: `lemma_auxiliary`.
* Single-node removal under unique-path conditions: `unique_arrowWalk_iff_not_exists_transGen_adj`,
  `not_reflTransGen_of_mem_inNeighbors_ne`, `evalOutput_induce_compl_eq`, `ioMap_induce_compl_eq`,
  `lemma_removal_node_edge`, `lemma_removal_node_ioMap`, `lemma_removal_node`.
* Full measurement equivalence: `ioMap_eq_forall_of_measuredFunctions_eq`,
  `networkIdentifiableAt_iff_withFullMeasurement`, `prop_full_measurement_equivalence`.
* Redundant-action pattern reduction and sink-erasure boundary witness:
  `ioMap_erase_of_isSink`, `networkIdentifiable_erase_measured_of_not_isSink`,
  `networkIdentifiable_erase_excited_of_isSink`, `exists_reduced_pattern_of_card_lt_numActions`,
  `finTwo_remark_sink_counterexample`.
* Exact causal output synthesis and `n`-action identifiability: `exists_signal_evalOutput_eq_on`,
  `networkIdentifiable_withFullMeasurement_of_inNeighbors_excited_of_map_zero`,
  `networkIdentifiable_withFullMeasurement_of_inNeighbors_excited`, `fullExcitationSinksPattern`,
  `fullExcitation_sinksMeasured_networkIdentifiable`,
  `exists_pattern_numActions_eq_card_networkIdentifiable`.

## Source correspondence

* `arXiv.tex` (`arXiv:2409.03559v1`, Sections 3 and 4):
  - Section 3 unlabeled Proposition (`arXiv.tex:346-351`) and `[Vizuete-Hendrickx 2023, Thm. 2]`:
    `exists_signal_evalOutput_eq_on`,
    `networkIdentifiable_withFullMeasurement_of_inNeighbors_excited`,
    `fullExcitationSinksPattern`, `fullExcitation_sinksMeasured_networkIdentifiable`,
    `exists_pattern_numActions_eq_card_networkIdentifiable`.
  - Proposition 2 (`prop:full_measurement_equivalence`, `arXiv.tex:437-502`):
    `ioMap_eq_forall_of_measuredFunctions_eq`, `networkIdentifiableAt_iff_withFullMeasurement`,
    `prop_full_measurement_equivalence`.
  - Lemma 4 (`lemma:removal_node`, `arXiv.tex:443-445`, `[Vizuete-Hendrickx 2024, Lemma 4]`):
    `unique_arrowWalk_iff_not_exists_transGen_adj`, `not_reflTransGen_of_mem_inNeighbors_ne`,
    `evalOutput_induce_compl_eq`, `ioMap_induce_compl_eq`, `lemma_removal_node_edge`,
    `lemma_removal_node_ioMap`, `lemma_removal_node`.
  - Lemma 5 (`lemma:auxiliary`, `arXiv.tex:447-460`, `[Vizuete-Hendrickx 2024, Lemma 5]`):
    `lemma_auxiliary`.
  - Remark 1 (`Patterns with N^{m,e} > n`, `arXiv.tex:510-512`):
    `networkIdentifiable_erase_measured_of_not_isSink`,
    `networkIdentifiable_erase_excited_of_isSink`,
    `exists_reduced_pattern_of_card_lt_numActions`, `finTwo_remark_sink_counterexample`.

## Formalization Notes

* Remark 1 (`arXiv.tex:510-512`, `arXiv:2409.03559v1`) states that when `N^{m,e} > n`, any node
  `ℓ ∈ N^e ∩ N^m` may be removed from the measured set `N^m` while preserving identifiability.
  This holds whenever `ℓ` is not a sink (`networkIdentifiable_erase_measured_of_not_isSink`),
  whereas removing a sink `ℓ ∈ N^e ∩ N^m` from `N^m` can destroy identifiability (witnessed on
  the 2-vertex directed edge `0 → 1` with `P = ({0, 1}, {1})` in
  `finTwo_remark_sink_counterexample`); when `ℓ` is a sink, identifiability is instead preserved
  by removing `ℓ` from `N^e` (`networkIdentifiable_erase_excited_of_isSink`).
-/

@[expose] public section

open Finset Function Relation Set

namespace Papers.arxiv_2409_03559

/-! ### 1. Input–Output Map Identifiability Predicates -/

section IoMapIdentifiability

/-- Identifiability of the causal input–output map `ioMap ... ℓ` at a given edge-function family
`f` in class `C` under identification pattern `P`. -/
def IoMapIdentifiableAt {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (P : IdentificationPattern V) (C : (ℝ → ℝ) → Prop)
    (f : V → V → ℝ → ℝ) (ℓ : V) : Prop :=
  ∀ f' : V → V → ℝ → ℝ, EdgeInClass G C f' →
    measuredFunctions hG m f P = measuredFunctions hG m f' P →
    ioMap hG m f P.excited ℓ = ioMap hG m f' P.excited ℓ

/-- Definitional unfolding of `IoMapIdentifiableAt`. -/
lemma ioMapIdentifiableAt_def {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (P : IdentificationPattern V) (C : (ℝ → ℝ) → Prop)
    (f : V → V → ℝ → ℝ) (ℓ : V) :
    IoMapIdentifiableAt hG m P C f ℓ =
      (∀ f' : V → V → ℝ → ℝ, EdgeInClass G C f' →
        measuredFunctions hG m f P = measuredFunctions hG m f' P →
        ioMap hG m f P.excited ℓ = ioMap hG m f' P.excited ℓ) :=
  rfl

/-- Characterization of `IoMapIdentifiableAt`. -/
@[grind =] theorem ioMapIdentifiableAt_iff {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) (P : IdentificationPattern V) (C : (ℝ → ℝ) → Prop)
    (f : V → V → ℝ → ℝ) (ℓ : V) :
    IoMapIdentifiableAt hG m P C f ℓ ↔
      ∀ f' : V → V → ℝ → ℝ, EdgeInClass G C f' →
        (∀ q ∈ P.measured, ioMap hG m f P.excited q = ioMap hG m f' P.excited q) →
        ioMap hG m f P.excited ℓ = ioMap hG m f' P.excited ℓ := by
  simp only [ioMapIdentifiableAt_def, measuredFunctions_eq_iff]

/-- Uniform identifiability of the causal input–output map `ioMap ... ℓ` across all edge-function
families in class `C`. -/
def IoMapIdentifiable {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (P : IdentificationPattern V) (C : (ℝ → ℝ) → Prop) (ℓ : V) : Prop :=
  ∀ f : V → V → ℝ → ℝ, EdgeInClass G C f → IoMapIdentifiableAt hG m P C f ℓ

/-- Definitional unfolding of `IoMapIdentifiable`. -/
lemma ioMapIdentifiable_def {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) (P : IdentificationPattern V) (C : (ℝ → ℝ) → Prop) (ℓ : V) :
    IoMapIdentifiable hG m P C ℓ =
      (∀ f : V → V → ℝ → ℝ, EdgeInClass G C f → IoMapIdentifiableAt hG m P C f ℓ) :=
  rfl

/-- Characterization of `IoMapIdentifiable`. -/
@[grind =] theorem ioMapIdentifiable_iff {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) (P : IdentificationPattern V) (C : (ℝ → ℝ) → Prop)
    (ℓ : V) :
    IoMapIdentifiable hG m P C ℓ ↔
      ∀ f f' : V → V → ℝ → ℝ, EdgeInClass G C f → EdgeInClass G C f' →
        (∀ q ∈ P.measured, ioMap hG m f P.excited q = ioMap hG m f' P.excited q) →
        ioMap hG m f P.excited ℓ = ioMap hG m f' P.excited ℓ := by
  simp only [ioMapIdentifiable_def, ioMapIdentifiableAt_iff]
  exact ⟨fun h f f' hf hf' hm ↦ h f hf f' hf' hm, fun h f hf f' hf' hm ↦ h f f' hf hf' hm⟩

/-- Every measured node has an identifiable input–output map at any `f`. -/
theorem ioMapIdentifiableAt_of_mem_measured {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) {P : IdentificationPattern V} (C : (ℝ → ℝ) → Prop)
    (f : V → V → ℝ → ℝ) {ℓ : V} (hℓ : ℓ ∈ P.measured) :
    IoMapIdentifiableAt hG m P C f ℓ := by
  rw [ioMapIdentifiableAt_iff]
  intro _ _ hm
  exact hm ℓ hℓ

/-- Every measured node has a uniformly identifiable input–output map in any class `C`. -/
theorem ioMapIdentifiable_of_mem_measured {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) {P : IdentificationPattern V} (C : (ℝ → ℝ) → Prop)
    {ℓ : V} (hℓ : ℓ ∈ P.measured) :
    IoMapIdentifiable hG m P C ℓ :=
  fun f _ ↦ ioMapIdentifiableAt_of_mem_measured hG m C f hℓ

/-- Adding measured nodes preserves `IoMapIdentifiableAt`. -/
theorem IoMapIdentifiableAt.mono_measured {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) {m : V → V → ℕ+} {P P' : IdentificationPattern V}
    (hexc : P.excited = P'.excited) (hsub : P.measured ⊆ P'.measured) {C : (ℝ → ℝ) → Prop}
    {f : V → V → ℝ → ℝ} {ℓ : V} (h : IoMapIdentifiableAt hG m P C f ℓ) :
    IoMapIdentifiableAt hG m P' C f ℓ := by
  rw [ioMapIdentifiableAt_iff] at h ⊢
  intro f' hf' hm
  exact hexc ▸ h f' hf' fun q hq ↦ hexc ▸ hm q (hsub hq)

/-- Adding measured nodes preserves `IoMapIdentifiable`. -/
theorem IoMapIdentifiable.mono_measured {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) {m : V → V → ℕ+} {P P' : IdentificationPattern V}
    (hexc : P.excited = P'.excited) (hsub : P.measured ⊆ P'.measured) {C : (ℝ → ℝ) → Prop}
    {ℓ : V} (h : IoMapIdentifiable hG m P C ℓ) :
    IoMapIdentifiable hG m P' C ℓ :=
  fun f hf ↦ (h f hf).mono_measured hG hexc hsub

end IoMapIdentifiability

/-! ### 2. Analytic Translation-Rigidity Auxiliary Lemma -/

section AnalyticAuxiliary

/-- If `f : ℝ → ℝ` is real-analytic, vanishes at `0`, and is nonlinear, and if two real-analytic
maps `g, g' : (Fin p → ℝ) → ℝ` vanish at `0` and satisfy `f (x + g y) = f (x + g' y) + h y` for
all `x : ℝ` and `y : Fin p → ℝ`, then `g = g'`. -/
theorem lemma_auxiliary {p : ℕ} {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f Set.univ) (hf0 : f 0 = 0)
    (hfnl : ¬ ∃ a : ℝ, ∀ x : ℝ, f x = a * x) {g g' : (Fin p → ℝ) → ℝ}
    (hg : AnalyticOnNhd ℝ g Set.univ) (hg' : AnalyticOnNhd ℝ g' Set.univ)
    (hg0 : g 0 = 0) (hg'0 : g' 0 = 0) {h : (Fin p → ℝ) → ℝ}
    (heq : ∀ (x : ℝ) (y : Fin p → ℝ), f (x + g y) = f (x + g' y) + h y) : g = g' := by
  have hna : ¬ ∃ a b : ℝ, ∀ x : ℝ, f x = a * x + b :=
    (AnalyticOnNhd.not_exists_mul_eq_iff_not_exists_mul_add_eq hf0).mp hfnl
  exact (hf.eq_of_shift_eq_add_of_not_mul_add hna hg.continuous hg'.continuous 0
    (hg0.trans hg'0.symm) heq).1

end AnalyticAuxiliary

/-! ### 3. Node Removal Reduction -/

section RemovalNode

/-- Uniqueness of the directed walk from `j` to its out-neighbor `i` as the single-step walk
`j → i` is equivalent to the absence of any intermediate vertex `w` with `TransGen G.Adj j w` and
`G.Adj w i`. -/
theorem unique_arrowWalk_iff_not_exists_transGen_adj {V : Type*} {G : Digraph V}
    (hG : G.IsAcyclic) {i j : V} (hji : G.Adj j i) :
    (∀ p : TauCeti.ArrowWalk G.AdjHom j i, p = (TauCeti.ArrowWalk.nil j).cons ⟨hji⟩) ↔
      ¬ ∃ w : V, Relation.TransGen G.Adj j w ∧ G.Adj w i := by
  constructor
  · rintro huniq ⟨w, hjw, hwi⟩
    obtain ⟨q⟩ := G.nonempty_arrowWalk_iff_reflTransGen.mpr hjw.to_reflTransGen
    have hlen := congrArg TauCeti.ArrowWalk.length (huniq (q.cons ⟨hwi⟩))
    have hq0 : q.length = 0 := by simpa using hlen
    exact hG.ne_of_transGen hjw (@Quiver.Path.eq_of_length_zero V ⟨G.AdjHom⟩ j w q hq0)
  · intro hnot p
    cases p with
    | nil => exact absurd rfl (hG.isLoopless.ne_of_adj hji)
    | @cons w _ q e =>
      cases q with
      | nil =>
        have he : e = ⟨hji⟩ := by cases e; rfl
        rw [he]
      | @cons u _ q' e' =>
        have hju : Relation.ReflTransGen G.Adj j u :=
          G.nonempty_arrowWalk_iff_reflTransGen.mp ⟨q'⟩
        exact absurd ⟨w, Relation.TransGen.tail' hju e'.down, e.down⟩ hnot

/-- If `j` has a unique directed walk to its out-neighbor `i`, then `j` cannot reach any other
in-neighbor `ℓ ∈ inNeighbors G i` (`ℓ ≠ j`). -/
theorem not_reflTransGen_of_mem_inNeighbors_ne {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) {i j ℓ : V} (hji : G.Adj j i)
    (huniq : ∀ p : TauCeti.ArrowWalk G.AdjHom j i, p = (TauCeti.ArrowWalk.nil j).cons ⟨hji⟩)
    (hℓ : ℓ ∈ inNeighbors G i) (hℓj : ℓ ≠ j) : ¬ Relation.ReflTransGen G.Adj j ℓ := by
  intro hreach
  rcases reflTransGen_iff_eq_or_transGen.mp hreach with rfl | htrans
  · exact hℓj rfl
  · exact (unique_arrowWalk_iff_not_exists_transGen_adj hG hji).mp huniq
      ⟨ℓ, htrans, mem_inNeighbors_iff.mp hℓ⟩

/-- On any node `ℓ` not reachable from `j`, `evalOutput` in `G` agrees with `evalOutput` in the
vertex-deleted induced subdigraph `G.induce ({j}ᶜ : Set V)`. -/
theorem evalOutput_induce_compl_eq {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (u : V → ℕ → ℝ) (j : V)
    {ℓ : V} (hℓ : ¬ Relation.ReflTransGen G.Adj j ℓ) (d : ℕ) :
    evalOutput hG m f u ℓ d =
      evalOutput (hG.induce ({j}ᶜ : Set V))
        (fun a b : ↥({j}ᶜ : Set V) ↦ m a.1 b.1)
        (fun a b : ↥({j}ᶜ : Set V) ↦ f a.1 b.1)
        (fun v : ↥({j}ᶜ : Set V) ↦ u v.1)
        ⟨ℓ, fun h ↦ hℓ (h ▸ .refl)⟩ d := by
  induction ℓ using (wellFounded_transGen_adj hG).induction generalizing d with
  | h ℓ ih =>
    rw [evalOutput_eq, evalOutput_eq]
    congr 1
    refine Finset.sum_bij
      (fun k hk ↦ ⟨k, fun hkj ↦ hℓ (hkj ▸ .single (mem_inNeighbors_iff.mp hk))⟩)
      (fun k hk ↦ by
        rw [mem_inNeighbors_iff, Digraph.induce_adj]
        exact mem_inNeighbors_iff.mp hk)
      (fun k₁ _ k₂ _ heq ↦ congrArg Subtype.val heq)
      (fun k hk ↦ by
        rw [mem_inNeighbors_iff, Digraph.induce_adj] at hk
        exact ⟨k.1, mem_inNeighbors_iff.mpr hk, Subtype.eta k _⟩)
      (fun k hk ↦ ?_)
    have hkℓ : G.Adj k ℓ := mem_inNeighbors_iff.mp hk
    have hk_nrt : ¬ Relation.ReflTransGen G.Adj j k :=
      fun hjk ↦ hℓ (hjk.tail hkℓ)
    have hrec := ih k (.single hkℓ) hk_nrt (d + m ℓ k)
    exact congrArg (f ℓ k) hrec

/-- On any node `ℓ` not reachable from `j`, `ioMap` in `G` agrees with `ioMap` in the
vertex-deleted induced subdigraph `G.induce ({j}ᶜ : Set V)` whenever the excitation sets match on
`({j}ᶜ : Set V)`. -/
theorem ioMap_induce_compl_eq {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (j : V)
    (N_e : Finset V) (N_e_del : Finset ↥({j}ᶜ : Set V))
    (hNe : ∀ v : ↥({j}ᶜ : Set V), v ∈ N_e_del ↔ v.1 ∈ N_e)
    (u : V → ℕ → ℝ) {ℓ : V} (hℓ : ¬ Relation.ReflTransGen G.Adj j ℓ) :
    ioMap hG m f N_e ℓ u =
      ioMap (hG.induce ({j}ᶜ : Set V))
        (fun a b : ↥({j}ᶜ : Set V) ↦ m a.1 b.1)
        (fun a b : ↥({j}ᶜ : Set V) ↦ f a.1 b.1)
        N_e_del ⟨ℓ, fun h ↦ hℓ (h ▸ .refl)⟩ (fun v ↦ u v.1) := by
  rw [ioMap_def, ioMap_def]
  have hsig : excSignal N_e_del (fun v : ↥({j}ᶜ : Set V) ↦ u v.1) =
      fun v : ↥({j}ᶜ : Set V) ↦ excSignal N_e u v.1 := by
    ext v d
    by_cases hv : v ∈ N_e_del
    · rw [excSignal_apply_of_mem hv, excSignal_apply_of_mem ((hNe v).mp hv)]
    · rw [excSignal_apply_of_notMem hv, excSignal_apply_of_notMem (mt (hNe v).mpr hv)]
  rw [hsig]
  refine Finset.sum_bij
    (fun k hk ↦ ⟨k, fun hkj ↦ hℓ (hkj ▸ .single (mem_inNeighbors_iff.mp hk))⟩)
    (fun k hk ↦ by
      rw [mem_inNeighbors_iff, Digraph.induce_adj]
      exact mem_inNeighbors_iff.mp hk)
    (fun k₁ _ k₂ _ heq ↦ congrArg Subtype.val heq)
    (fun k hk ↦ by
      rw [mem_inNeighbors_iff, Digraph.induce_adj] at hk
      exact ⟨k.1, mem_inNeighbors_iff.mpr hk, Subtype.eta k _⟩)
    (fun k hk ↦ ?_)
  have hkℓ : G.Adj k ℓ := mem_inNeighbors_iff.mp hk
  have hk_nrt : ¬ Relation.ReflTransGen G.Adj j k := fun hjk ↦ hℓ (hjk.tail hkℓ)
  exact congrArg (f ℓ k) (evalOutput_induce_compl_eq hG m f (excSignal N_e u) j hk_nrt (m ℓ k))

/-- Specialization of `ioMap_induce_compl_eq` to full excitation `Finset.univ`. -/
theorem ioMap_induce_compl_univ_eq {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (j : V)
    {ℓ : V} (hℓ : ¬ Relation.ReflTransGen G.Adj j ℓ) (u : V → ℕ → ℝ) :
    ioMap hG m f Finset.univ ℓ u =
      ioMap (hG.induce ({j}ᶜ : Set V))
        (fun a b : ↥({j}ᶜ : Set V) ↦ m a.1 b.1)
        (fun a b : ↥({j}ᶜ : Set V) ↦ f a.1 b.1)
        Finset.univ ⟨ℓ, fun h ↦ hℓ (h ▸ .refl)⟩ (fun v ↦ u v.1) :=
  ioMap_induce_compl_eq hG m f j Finset.univ Finset.univ (fun _ ↦ by simp) u hℓ

private lemma edgeInClass_induce_compl {V : Type*} {G : Digraph V} {j : V}
    {C : (ℝ → ℝ) → Prop} {f : V → V → ℝ → ℝ} (hf : EdgeInClass G C f) :
    EdgeInClass (G.induce ({j}ᶜ : Set V)) C
      (fun a b : ↥({j}ᶜ : Set V) ↦ f a.1 b.1) := by
  rw [edgeInClass_iff] at hf ⊢
  intro a b hba
  exact hf (Digraph.induce_adj.mp hba)

private lemma measuredFunctions_induce_compl_eq_of_edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : G.IsAcyclic) (m : V → V → ℕ+) {M : Finset V} {i j : V}
    (hiM : i ∈ M) (hjM : j ∈ M) (hji : G.Adj j i)
    (huniq : ∀ p : TauCeti.ArrowWalk G.AdjHom j i, p = (TauCeti.ArrowWalk.nil j).cons ⟨hji⟩)
    {f f' : V → V → ℝ → ℝ}
    (hm : measuredFunctions hG m f ⟨Finset.univ, M⟩ =
      measuredFunctions hG m f' ⟨Finset.univ, M⟩)
    (hfij : f i j = f' i j) :
    let hij : i ≠ j := (hG.isLoopless.ne_of_adj hji).symm
    let S_del : Set V := {j}ᶜ
    let G_del := G.induce S_del
    let hG_del : G_del.IsAcyclic := hG.induce S_del
    let m_del : ↥S_del → ↥S_del → ℕ+ := fun a b ↦ m a.1 b.1
    let P_del : IdentificationPattern ↥S_del := ⟨Finset.univ, {⟨i, hij⟩}⟩
    measuredFunctions hG_del m_del (fun a b ↦ f a.1 b.1) P_del =
      measuredFunctions hG_del m_del (fun a b ↦ f' a.1 b.1) P_del := by
  intro hij S_del G_del hG_del m_del P_del
  rw [measuredFunctions_eq_iff] at hm ⊢
  intro q hq
  have hqi : q = ⟨i, hij⟩ := Finset.mem_singleton.mp hq
  subst hqi
  funext u_del
  let u : V → ℕ → ℝ := fun v d ↦ if hv : v ≠ j then u_del ⟨v, hv⟩ d else 0
  have hu_del : (fun v : ↥S_del ↦ u v.1) = u_del := by
    ext ⟨v, hv⟩ d
    dsimp only [u]
    split_ifs with h
    · rfl
    · exact False.elim (h hv)
  have hmi : ioMap hG m f Finset.univ i u = ioMap hG m f' Finset.univ i u :=
    congrFun (hm i hiM) u
  have hmj : ioMap hG m f Finset.univ j = ioMap hG m f' Finset.univ j := hm j hjM
  have hj_term :
      f i j (evalOutput hG m f (excSignal Finset.univ u) j (m i j)) =
        f' i j (evalOutput hG m f' (excSignal Finset.univ u) j (m i j)) := by
    have hev (g : V → V → ℝ → ℝ) :
        evalOutput hG m g (excSignal Finset.univ u) j (m i j) =
          u j (m i j + 1) + ioMap hG m g Finset.univ j (shiftSignal u (m i j)) := by
      have h0 : evalOutput hG m g (excSignal Finset.univ u) j (0 + m i j) =
          evalOutput hG m g (excSignal Finset.univ (shiftSignal u (m i j))) j 0 := by
        rw [evalOutput_add_shift, excSignal_shiftSignal]
      rw [Nat.zero_add] at h0
      rw [h0, evalOutput_zero_eq, excSignal_univ, shiftSignal_apply]
      congr 2
      omega
    rw [hev f, hev f', hmj, hfij]
  have hji_mem : j ∈ inNeighbors G i := mem_inNeighbors_iff.mpr hji
  rw [ioMap_def, ioMap_def, ← Finset.add_sum_erase _ _ hji_mem,
    ← Finset.add_sum_erase _ _ hji_mem, hj_term] at hmi
  have hrest := add_left_cancel hmi
  have hsum (g : V → V → ℝ → ℝ) :
      ∑ k ∈ (inNeighbors G i).erase j,
          g i k (evalOutput hG m g (excSignal Finset.univ u) k (m i k)) =
        ioMap hG_del m_del (fun a b ↦ g a.1 b.1) Finset.univ ⟨i, hij⟩ u_del := by
    rw [ioMap_def, ← hu_del]
    refine Finset.sum_bij
      (fun k hk ↦ ⟨k, (Finset.mem_erase.mp hk).1⟩)
      (fun k hk ↦ by
        rw [mem_inNeighbors_iff, Digraph.induce_adj]
        exact mem_inNeighbors_iff.mp (Finset.mem_erase.mp hk).2)
      (fun k₁ _ k₂ _ heq ↦ congrArg Subtype.val heq)
      (fun k hk ↦ by
        rw [mem_inNeighbors_iff, Digraph.induce_adj] at hk
        exact ⟨k.1, Finset.mem_erase.mpr ⟨k.2, mem_inNeighbors_iff.mpr hk⟩, Subtype.eta k _⟩)
      (fun k hk ↦ ?_)
    obtain ⟨hkj, hki⟩ := Finset.mem_erase.mp hk
    have hk_nrt : ¬ Relation.ReflTransGen G.Adj j k :=
      not_reflTransGen_of_mem_inNeighbors_ne hG hji huniq hki hkj
    rw [excSignal_univ, excSignal_univ]
    exact congrArg (g i k) (evalOutput_induce_compl_eq hG m g u j hk_nrt (m i k))
  rw [← hsum f, ← hsum f']
  exact hrest

/-- Pointwise edge-identifiability step for node removal under full excitation. -/
theorem lemma_removal_node_edge_at {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) {C : (ℝ → ℝ) → Prop} {M : Finset V} {i j ℓ : V}
    (hiM : i ∈ M) (hjM : j ∈ M) (hji : G.Adj j i)
    (huniq : ∀ p : TauCeti.ArrowWalk G.AdjHom j i, p = (TauCeti.ArrowWalk.nil j).cons ⟨hji⟩)
    {f : V → V → ℝ → ℝ} (hident_ij : EdgeIdentifiableAt hG m ⟨Finset.univ, M⟩ C f i j)
    (hℓj : ℓ ≠ j)
    (hsub : EdgeIdentifiableAt (hG.induce ({j}ᶜ : Set V))
      (fun a b : ↥({j}ᶜ : Set V) ↦ m a.1 b.1)
      ⟨Finset.univ, {⟨i, (hG.isLoopless.ne_of_adj hji).symm⟩}⟩ C
      (fun a b : ↥({j}ᶜ : Set V) ↦ f a.1 b.1)
      ⟨i, (hG.isLoopless.ne_of_adj hji).symm⟩ ⟨ℓ, hℓj⟩) :
    EdgeIdentifiableAt hG m ⟨Finset.univ, M⟩ C f i ℓ := by
  rw [edgeIdentifiableAt_def] at hident_ij hsub ⊢
  intro f' hf' hm
  have hfij : f i j = f' i j := hident_ij f' hf' hm
  have hm_del := measuredFunctions_induce_compl_eq_of_edge hG m hiM hjM hji huniq hm hfij
  exact hsub (fun a b ↦ f' a.1 b.1) (edgeInClass_induce_compl hf') hm_del

/-- Pointwise input–output map identifiability step for node removal under full excitation. -/
theorem lemma_removal_node_ioMap_at {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) {C : (ℝ → ℝ) → Prop} {M : Finset V} {i j ℓ : V}
    (hiM : i ∈ M) (hjM : j ∈ M) (hji : G.Adj j i)
    (huniq : ∀ p : TauCeti.ArrowWalk G.AdjHom j i, p = (TauCeti.ArrowWalk.nil j).cons ⟨hji⟩)
    (hℓ : ℓ ∈ inNeighbors G i) {f : V → V → ℝ → ℝ}
    (hident_ij : EdgeIdentifiableAt hG m ⟨Finset.univ, M⟩ C f i j) (hℓj : ℓ ≠ j)
    (hsub : IoMapIdentifiableAt (hG.induce ({j}ᶜ : Set V))
      (fun a b : ↥({j}ᶜ : Set V) ↦ m a.1 b.1)
      ⟨Finset.univ, {⟨i, (hG.isLoopless.ne_of_adj hji).symm⟩}⟩ C
      (fun a b : ↥({j}ᶜ : Set V) ↦ f a.1 b.1) ⟨ℓ, hℓj⟩) :
    IoMapIdentifiableAt hG m ⟨Finset.univ, M⟩ C f ℓ := by
  rw [ioMapIdentifiableAt_def] at hsub ⊢
  intro f' hf' hm
  have hfij : f i j = f' i j := hident_ij f' hf' hm
  have hm_del := measuredFunctions_induce_compl_eq_of_edge hG m hiM hjM hji huniq hm hfij
  have hio_del := hsub (fun a b ↦ f' a.1 b.1) (edgeInClass_induce_compl hf') hm_del
  have hℓ_nrt : ¬ Relation.ReflTransGen G.Adj j ℓ :=
    not_reflTransGen_of_mem_inNeighbors_ne hG hji huniq hℓ hℓj
  funext u
  rw [ioMap_induce_compl_univ_eq hG m f j hℓ_nrt u,
    ioMap_induce_compl_univ_eq hG m f' j hℓ_nrt u]
  exact congrFun hio_del (fun v ↦ u v.1)

/-- Uniform edge-identifiability step for node removal under full excitation. -/
theorem lemma_removal_node_edge {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) {C : (ℝ → ℝ) → Prop} {M : Finset V} {i j ℓ : V}
    (hiM : i ∈ M) (hjM : j ∈ M) (hji : G.Adj j i)
    (huniq : ∀ p : TauCeti.ArrowWalk G.AdjHom j i, p = (TauCeti.ArrowWalk.nil j).cons ⟨hji⟩)
    (hident_ij : EdgeIdentifiable hG m ⟨Finset.univ, M⟩ C i j) (hℓj : ℓ ≠ j)
    (hsub : EdgeIdentifiable (hG.induce ({j}ᶜ : Set V))
      (fun a b : ↥({j}ᶜ : Set V) ↦ m a.1 b.1)
      ⟨Finset.univ, {⟨i, (hG.isLoopless.ne_of_adj hji).symm⟩}⟩ C
      ⟨i, (hG.isLoopless.ne_of_adj hji).symm⟩ ⟨ℓ, hℓj⟩) :
    EdgeIdentifiable hG m ⟨Finset.univ, M⟩ C i ℓ :=
  fun f hf ↦ lemma_removal_node_edge_at hG m hiM hjM hji huniq (hident_ij f hf) hℓj
    (hsub (fun a b ↦ f a.1 b.1) (edgeInClass_induce_compl hf))

/-- Uniform input–output map identifiability step for node removal under full excitation. -/
theorem lemma_removal_node_ioMap {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) {C : (ℝ → ℝ) → Prop} {M : Finset V} {i j ℓ : V}
    (hiM : i ∈ M) (hjM : j ∈ M) (hji : G.Adj j i)
    (huniq : ∀ p : TauCeti.ArrowWalk G.AdjHom j i, p = (TauCeti.ArrowWalk.nil j).cons ⟨hji⟩)
    (hℓ : ℓ ∈ inNeighbors G i)
    (hident_ij : EdgeIdentifiable hG m ⟨Finset.univ, M⟩ C i j) (hℓj : ℓ ≠ j)
    (hsub : IoMapIdentifiable (hG.induce ({j}ᶜ : Set V))
      (fun a b : ↥({j}ᶜ : Set V) ↦ m a.1 b.1)
      ⟨Finset.univ, {⟨i, (hG.isLoopless.ne_of_adj hji).symm⟩}⟩ C ⟨ℓ, hℓj⟩) :
    IoMapIdentifiable hG m ⟨Finset.univ, M⟩ C ℓ :=
  fun f hf ↦ lemma_removal_node_ioMap_at hG m hiM hjM hji huniq hℓ (hident_ij f hf) hℓj
    (hsub (fun a b ↦ f a.1 b.1) (edgeInClass_induce_compl hf))

/-- Node-removal reduction under full excitation: if `j` has a unique directed path to its
out-neighbor `i`, both `i` and `j` are measured, and edge `(i, j)` is identifiable, then for every
`ℓ ∈ inNeighbors G i`, identifiability of `(i, ℓ)` and `F_ℓ` in the vertex-deleted subdigraph
`G.induce ({j}ᶜ)` with measurement `{i}` implies their identifiability in `G`, while `F_j` is
directly identifiable from `j ∈ M`. -/
theorem lemma_removal_node {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) {C : (ℝ → ℝ) → Prop} {M : Finset V} {i j : V}
    (hiM : i ∈ M) (hjM : j ∈ M) (hji : G.Adj j i)
    (huniq : ∀ p : TauCeti.ArrowWalk G.AdjHom j i, p = (TauCeti.ArrowWalk.nil j).cons ⟨hji⟩)
    (hident_ij : EdgeIdentifiable hG m ⟨Finset.univ, M⟩ C i j) :
    let hij : i ≠ j := (hG.isLoopless.ne_of_adj hji).symm
    let S_del : Set V := {j}ᶜ
    let hG_del := hG.induce S_del
    let m_del : ↥S_del → ↥S_del → ℕ+ := fun a b ↦ m a.1 b.1
    let P_del : IdentificationPattern ↥S_del := ⟨Finset.univ, {⟨i, hij⟩}⟩
    ∀ ℓ ∈ inNeighbors G i,
      (∀ hℓj : ℓ ≠ j,
        (EdgeIdentifiable hG_del m_del P_del C ⟨i, hij⟩ ⟨ℓ, hℓj⟩ →
          EdgeIdentifiable hG m ⟨Finset.univ, M⟩ C i ℓ) ∧
        (IoMapIdentifiable hG_del m_del P_del C ⟨ℓ, hℓj⟩ →
          IoMapIdentifiable hG m ⟨Finset.univ, M⟩ C ℓ)) ∧
      (ℓ = j → IoMapIdentifiable hG m ⟨Finset.univ, M⟩ C ℓ) := by
  intro hij S_del hG_del m_del P_del ℓ hℓ
  refine ⟨fun hℓj ↦ ⟨?_, ?_⟩, fun hEq ↦ ?_⟩
  · exact lemma_removal_node_edge hG m hiM hjM hji huniq hident_ij hℓj
  · exact lemma_removal_node_ioMap hG m hiM hjM hji huniq hℓ hident_ij hℓj
  · exact hEq ▸ ioMapIdentifiable_of_mem_measured hG m C hjM

end RemovalNode

/-! ### 4. Full Measurement Equivalence -/

section FullMeasurementEquivalence

private lemma ioMap_eq_forall_aux {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic)
    (m : V → V → ℕ+) {P : IdentificationPattern V}
    (hsink : ∀ v : V, G.IsSink v → v ∈ P.measured)
    (hcover : ∀ v : V, v ∈ P.excited ∨ v ∈ P.measured)
    {f f' : V → V → ℝ → ℝ} (hf : EdgeInClass G PureNonlinear f)
    (hf' : EdgeInClass G PureNonlinear f') :
    ∀ k : ℕ, ∀ M : Finset V, Fintype.card V - M.card = k → P.measured ⊆ M →
      (∀ w ∈ M, ioMap hG m f P.excited w = ioMap hG m f' P.excited w) →
      ∀ v : V, ioMap hG m f P.excited v = ioMap hG m f' P.excited v := by
  classical
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro M hk hPM hM v_target
    have hcard_sdiff : (Finset.univ \ M).card = Fintype.card V - M.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ M), Finset.card_univ]
    by_cases hfull : (Finset.univ \ M) = ∅
    · have hvM : v_target ∈ M := by
        by_contra hvnot
        have hmem : v_target ∈ Finset.univ \ M := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hvnot⟩
        rw [hfull] at hmem
        exact Finset.notMem_empty _ hmem
      exact hM v_target hvM
    · have hne : ((Finset.univ \ M : Finset V) : Set V).Nonempty := by
        obtain ⟨x, hx⟩ := Finset.nonempty_iff_ne_empty.mpr hfull
        exact ⟨x, hx⟩
      have htrans_flip : IsTrans V (flip (Relation.TransGen G.Adj)) :=
        ⟨fun _ _ _ h₁ h₂ ↦ h₂.trans h₁⟩
      have hirrefl_flip : Std.Irrefl (flip (Relation.TransGen G.Adj)) := ⟨hG⟩
      have hwf_flip : WellFounded (flip (Relation.TransGen G.Adj)) :=
        Finite.wellFounded_of_trans_of_irrefl (flip (Relation.TransGen G.Adj))
      obtain ⟨v, hv_diff, hv_max⟩ := hwf_flip.has_min ((Finset.univ \ M : Finset V) : Set V) hne
      have hv_notM : v ∉ M := (Finset.mem_sdiff.mp (Finset.mem_coe.mp hv_diff)).2
      have hreach_M : ∀ w : V, Relation.TransGen G.Adj v w → w ∈ M := by
        intro w hvw
        by_contra hwM
        exact hv_max w (Finset.mem_coe.mpr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hwM⟩)) hvw
      have hv_notPm : v ∉ P.measured := fun hmem ↦ hv_notM (hPM hmem)
      have hv_notSink : ¬ G.IsSink v := fun hvs ↦ hv_notPm (hsink v hvs)
      have hv_exc : v ∈ P.excited := (hcover v).resolve_right hv_notPm
      let S_v : Set V := {w : V | Relation.TransGen G.Adj v w}
      have hSv_ne : S_v.Nonempty := by
        rw [Digraph.isSink_iff] at hv_notSink
        push Not at hv_notSink
        obtain ⟨w, hvw⟩ := hv_notSink
        exact ⟨w, Relation.TransGen.single hvw⟩
      obtain ⟨q, hqv, hq_min⟩ := (wellFounded_transGen_adj hG).has_min S_v hSv_ne
      have hvq : G.Adj v q := by
        rcases Relation.TransGen.tail'_iff.mp hqv with ⟨w, hvw, hwq⟩
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hvw with rfl | hvw_tr
        · exact hwq
        · exact absurd (Relation.TransGen.single hwq) (hq_min w hvw_tr)
      have hqM : q ∈ M := hreach_M q hqv
      have hq_io : ioMap hG m f P.excited q = ioMap hG m f' P.excited q := hM q hqM
      have hj_nrt : ∀ j ∈ inNeighbors G q, j ≠ v → ¬ Relation.ReflTransGen G.Adj v j := by
        intro j hj hne_jv hj_rt
        rcases Relation.reflTransGen_iff_eq_or_transGen.mp hj_rt with hEq | hj_tr
        · exact hne_jv hEq
        · exact hq_min j hj_tr (Relation.TransGen.single (mem_inNeighbors_iff.mp hj))
      have hf_zero : ∀ ⦃a b : V⦄, G.Adj b a → f a b 0 = 0 := fun _ _ hab ↦ (hf hab).map_zero
      have hf'_zero : ∀ ⦃a b : V⦄, G.Adj b a → f' a b 0 = 0 := fun _ _ hab ↦ (hf' hab).map_zero
      have hv_mem_in : v ∈ inNeighbors G q := mem_inNeighbors_iff.mpr hvq
      have hfqv_eq : f q v = f' q v := by
        ext x
        let u_x : V → ℕ → ℝ := fun r d ↦ if r = v ∧ d = (m q v : ℕ) + 1 then x else 0
        have heval (g : V → V → ℝ → ℝ) (hg0 : ∀ ⦃a b : V⦄, G.Adj b a → g a b 0 = 0) :
            ioMap hG m g P.excited q u_x = g q v x := by
          rw [ioMap_eq_sum_inNeighbors, ← Finset.add_sum_erase _ _ hv_mem_in]
          have hv_zero : ioMap hG m g P.excited v (shiftSignal u_x (m q v)) = 0 := by
            rw [← ioMap_zero_signal hG m hg0 P.excited v]
            refine ioMap_eq_of_eqOn hG m g P.excited v fun r _ hrv t _ ↦ ?_
            have hrne : r ≠ v := hG.ne_of_transGen hrv
            simp [shiftSignal_apply, u_x, hrne]
          have hrest : ∑ j ∈ (inNeighbors G q).erase v,
              g q j (excSignal P.excited u_x j (m q j + 1) +
                ioMap hG m g P.excited j (shiftSignal u_x (m q j))) = 0 := by
            refine Finset.sum_eq_zero fun j hj ↦ ?_
            obtain ⟨hjv, hjq⟩ := Finset.mem_erase.mp hj
            have hux_j : excSignal P.excited u_x j (m q j + 1) = 0 := by
              by_cases hje : j ∈ P.excited
              · rw [excSignal_apply_of_mem hje]
                simp [u_x, hjv]
              · exact excSignal_apply_of_notMem hje _
            have hio_j : ioMap hG m g P.excited j (shiftSignal u_x (m q j)) = 0 := by
              rw [← ioMap_zero_signal hG m hg0 P.excited j]
              refine ioMap_eq_of_eqOn hG m g P.excited j fun r _ hrj t _ ↦ ?_
              have hrne : r ≠ v := by
                intro hrv
                subst hrv
                exact hj_nrt j hjq hjv hrj.to_reflTransGen
              simp [shiftSignal_apply, u_x, hrne]
            rw [hux_j, hio_j, add_zero, hg0 (mem_inNeighbors_iff.mp hjq)]
          rw [excSignal_apply_of_mem hv_exc, hv_zero, add_zero, hrest, add_zero]
          simp [u_x]
        have hqx := congrFun hq_io u_x
        rwa [heval f hf_zero, heval f' hf'_zero] at hqx
      have hv_shift_eq : ∀ u : V → ℕ → ℝ,
          ioMap hG m f P.excited v (shiftSignal u (m q v)) =
            ioMap hG m f' P.excited v (shiftSignal u (m q v)) := by
        intro u
        let g : ℝ → ℝ := fun t ↦ ioMap hG m f P.excited v (fun r d ↦ t * shiftSignal u (m q v) r d)
        let g' : ℝ → ℝ :=
          fun t ↦ ioMap hG m f' P.excited v (fun r d ↦ t * shiftSignal u (m q v) r d)
        let rest (fn : V → V → ℝ → ℝ) (t : ℝ) : ℝ :=
          ∑ j ∈ (inNeighbors G q).erase v,
            fn q j (excSignal P.excited (fun r d ↦ t * u r d) j (m q j + 1) +
              ioMap hG m fn P.excited j (shiftSignal (fun r d ↦ t * u r d) (m q j)))
        let h : ℝ → ℝ := fun t ↦ rest f' t - rest f t
        have hg_cont : Continuous g :=
          ioMap_continuous hG m (fun _ _ hab ↦ (hf hab).continuous) P.excited
            (fun r d ↦ continuous_id.mul continuous_const) v
        have hg'_cont : Continuous g' :=
          ioMap_continuous hG m (fun _ _ hab ↦ (hf' hab).continuous) P.excited
            (fun r d ↦ continuous_id.mul continuous_const) v
        have hg0 : g 0 = 0 := by
          have h0 : (fun r d ↦ (0 : ℝ) * shiftSignal u (m q v) r d) = 0 := by
            ext r d
            simp
          change ioMap hG m f P.excited v (fun r d ↦ (0 : ℝ) * shiftSignal u (m q v) r d) = 0
          rw [h0, ioMap_zero_signal hG m hf_zero P.excited v]
        have hg'0 : g' 0 = 0 := by
          have h0 : (fun r d ↦ (0 : ℝ) * shiftSignal u (m q v) r d) = 0 := by
            ext r d
            simp
          change ioMap hG m f' P.excited v (fun r d ↦ (0 : ℝ) * shiftSignal u (m q v) r d) = 0
          rw [h0, ioMap_zero_signal hG m hf'_zero P.excited v]
        have heq_shift : ∀ x t : ℝ, f q v (x + g t) = f q v (x + g' t) + h t := by
          intro x t
          let sig : V → ℕ → ℝ :=
            fun r d ↦ if r = v ∧ d = (m q v : ℕ) + 1 then x else t * u r d
          have hexpand (fn : V → V → ℝ → ℝ) :
              ioMap hG m fn P.excited q sig =
                fn q v (x + ioMap hG m fn P.excited v
                  (fun r d ↦ t * shiftSignal u (m q v) r d)) + rest fn t := by
            rw [ioMap_eq_sum_inNeighbors, ← Finset.add_sum_erase _ _ hv_mem_in]
            congr 1
            · rw [excSignal_apply_of_mem hv_exc]
              have hsig_v : sig v (m q v + 1) = x := by simp [sig]
              have hio_v : ioMap hG m fn P.excited v (shiftSignal sig (m q v)) =
                  ioMap hG m fn P.excited v (fun r d ↦ t * shiftSignal u (m q v) r d) := by
                refine ioMap_eq_of_eqOn hG m fn P.excited v fun r _ hrv d _ ↦ ?_
                have hrne : r ≠ v := hG.ne_of_transGen hrv
                simp [shiftSignal_apply, sig, hrne]
              rw [hsig_v, hio_v]
            · refine Finset.sum_congr rfl fun j hj ↦ ?_
              obtain ⟨hjv, hjq⟩ := Finset.mem_erase.mp hj
              have hsig_j : excSignal P.excited sig j (m q j + 1) =
                  excSignal P.excited (fun r d ↦ t * u r d) j (m q j + 1) := by
                by_cases hje : j ∈ P.excited
                · rw [excSignal_apply_of_mem hje, excSignal_apply_of_mem hje]
                  simp [sig, hjv]
                · rw [excSignal_apply_of_notMem hje, excSignal_apply_of_notMem hje]
              have hio_j : ioMap hG m fn P.excited j (shiftSignal sig (m q j)) =
                  ioMap hG m fn P.excited j (shiftSignal (fun r d ↦ t * u r d) (m q j)) := by
                refine ioMap_eq_of_eqOn hG m fn P.excited j fun r _ hrj d _ ↦ ?_
                have hrne : r ≠ v := by
                  intro hrv
                  subst hrv
                  exact hj_nrt j hjq hjv hrj.to_reflTransGen
                simp [shiftSignal_apply, sig, hrne]
              rw [hsig_j, hio_j]
          have hqsig := congrFun hq_io sig
          rw [hexpand f, hexpand f', hfqv_eq] at hqsig
          rw [hfqv_eq]
          dsimp only [g, g', h]
          linarith
        have hgg' : g = g' :=
          (hf hvq).eq_of_shift_eq_add hg_cont hg'_cont 0 (hg0.trans hg'0.symm) heq_shift |>.1
        have h1 := congrFun hgg' 1
        dsimp only [g, g'] at h1
        have h1' : (fun r d ↦ (1 : ℝ) * shiftSignal u (m q v) r d) = shiftSignal u (m q v) := by
          ext r d
          exact one_mul _
        rwa [h1'] at h1
      have hv_io : ioMap hG m f P.excited v = ioMap hG m f' P.excited v := by
        funext w
        let u : V → ℕ → ℝ := fun r d ↦ if (m q v : ℕ) ≤ d then w r (d - (m q v : ℕ)) else 0
        have hu_shift : shiftSignal u (m q v) = w := by
          ext r d
          simp [shiftSignal_apply, u]
        simpa [hu_shift] using hv_shift_eq u
      have hcard_lt : Fintype.card V - (insert v M).card < k := by
        rw [← hcard_sdiff] at hk
        have hsub : Finset.univ \ insert v M = (Finset.univ \ M).erase v := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_erase,
            Finset.mem_insert, not_or]
        have hcard_ins : (Finset.univ \ insert v M).card = Fintype.card V - (insert v M).card := by
          rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
        rw [← hcard_ins, hsub, ← hk]
        exact Finset.card_erase_lt_of_mem (Finset.mem_coe.mp hv_diff)
      refine ih (Fintype.card V - (insert v M).card) hcard_lt (insert v M) rfl
        (hPM.trans (Finset.subset_insert v M)) (fun w hw ↦ ?_) v_target
      rcases Finset.mem_insert.mp hw with rfl | hwM
      · exact hv_io
      · exact hM w hwM

/-- Under the sink-measurement and excitation-or-measurement hypotheses, equality of measured
functions in the pure nonlinear class implies equality of causal input–output maps `ioMap` at
every node of the DAG. -/
theorem ioMap_eq_forall_of_measuredFunctions_eq {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) {P : IdentificationPattern V}
    (hsink : ∀ v : V, G.IsSink v → v ∈ P.measured)
    (hcover : ∀ v : V, v ∈ P.excited ∨ v ∈ P.measured)
    {f f' : V → V → ℝ → ℝ} (hf : EdgeInClass G PureNonlinear f)
    (hf' : EdgeInClass G PureNonlinear f')
    (hm : measuredFunctions hG m f P = measuredFunctions hG m f' P) :
    ∀ v : V, ioMap hG m f P.excited v = ioMap hG m f' P.excited v := by
  rw [measuredFunctions_eq_iff] at hm
  exact ioMap_eq_forall_aux hG m hsink hcover hf hf' (Fintype.card V - P.measured.card) P.measured
    rfl (Finset.Subset.refl _) hm

/-- Pointwise equivalence between identifiability under `P` and under `P.withFullMeasurement`
in the pure nonlinear class. -/
theorem networkIdentifiableAt_iff_withFullMeasurement {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) {P : IdentificationPattern V}
    (hsink : ∀ v : V, G.IsSink v → v ∈ P.measured)
    (hcover : ∀ v : V, v ∈ P.excited ∨ v ∈ P.measured)
    {f : V → V → ℝ → ℝ} (hf : EdgeInClass G PureNonlinear f) :
    NetworkIdentifiableAt hG m P PureNonlinear f ↔
      NetworkIdentifiableAt hG m P.withFullMeasurement PureNonlinear f := by
  refine ⟨fun h ↦ h.withFullMeasurement hG, fun h ↦ ?_⟩
  rw [networkIdentifiableAt_iff] at h ⊢
  intro f' hf' hm
  have hm' : measuredFunctions hG m f P = measuredFunctions hG m f' P :=
    (measuredFunctions_eq_iff hG m P).mpr hm
  have hall := ioMap_eq_forall_of_measuredFunctions_eq hG m hsink hcover hf hf' hm'
  exact h f' hf' fun q _ ↦ hall q

/-- Full measurement equivalence: in the pure nonlinear class, a DAG is uniformly identifiable
under an identification pattern `(N^e, N^m)` (measuring all sinks and covering all nodes by
`N^e ∪ N^m`) if and only if it is uniformly identifiable under full measurement `(N^e, V)`. -/
theorem prop_full_measurement_equivalence {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) {P : IdentificationPattern V}
    (hsink : ∀ v : V, G.IsSink v → v ∈ P.measured)
    (hcover : ∀ v : V, v ∈ P.excited ∨ v ∈ P.measured) :
    NetworkIdentifiable hG m P PureNonlinear ↔
      NetworkIdentifiable hG m P.withFullMeasurement PureNonlinear := by
  simp only [networkIdentifiable_def]
  exact forall₂_congr fun f hf ↦
    networkIdentifiableAt_iff_withFullMeasurement hG m hsink hcover hf

end FullMeasurementEquivalence

/-! ### 5. Action-Count Reduction and Sink-Removal Counterexample -/

section RedundantActions

/-- Erasing a sink vertex from the excited set leaves every causal input–output map `ioMap`
unchanged. -/
theorem ioMap_erase_of_isSink {V : Type*} [Fintype V] [DecidableEq V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (N_e : Finset V)
    {ℓ : V} (hℓ : G.IsSink ℓ) (q : V) :
    ioMap hG m f (N_e.erase ℓ) q = ioMap hG m f N_e q := by
  funext u
  rw [ioMap_def, ioMap_def]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjq : G.Adj j q := mem_inNeighbors_iff.mp hj
  congr 1
  refine evalOutput_eq_of_eqOn hG m f j (m q j) fun r t hrj _ ↦ ?_
  have hrq : Relation.TransGen G.Adj r q := Relation.TransGen.tail' hrj hjq
  obtain ⟨w, hrw, _⟩ := Relation.TransGen.head'_iff.mp hrq
  have hrne : r ≠ ℓ := fun hEq ↦ hℓ w (hEq ▸ hrw)
  by_cases hr : r ∈ N_e
  · rw [excSignal_apply_of_mem (Finset.mem_erase.mpr ⟨hrne, hr⟩), excSignal_apply_of_mem hr]
  · rw [excSignal_apply_of_notMem (fun hmem ↦ hr (Finset.mem_erase.mp hmem).2),
      excSignal_apply_of_notMem hr]

/-- If `ℓ` is excited, measured, and not a sink, erasing `ℓ` from `P.measured` preserves network
identifiability in `PureNonlinear`. -/
theorem networkIdentifiable_erase_measured_of_not_isSink {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : G.IsAcyclic) (m : V → V → ℕ+) {P : IdentificationPattern V}
    (hsink : ∀ v : V, G.IsSink v → v ∈ P.measured)
    (hcover : ∀ v : V, v ∈ P.excited ∨ v ∈ P.measured)
    {ℓ : V} (hℓe : ℓ ∈ P.excited) (hnot : ¬ G.IsSink ℓ) :
    NetworkIdentifiable hG m ⟨P.excited, P.measured.erase ℓ⟩ PureNonlinear ↔
      NetworkIdentifiable hG m P PureNonlinear := by
  let P' : IdentificationPattern V := ⟨P.excited, P.measured.erase ℓ⟩
  have hsink' : ∀ v : V, G.IsSink v → v ∈ P'.measured := by
    intro v hv
    have hvne : v ≠ ℓ := fun hEq ↦ hnot (hEq ▸ hv)
    exact Finset.mem_erase.mpr ⟨hvne, hsink v hv⟩
  have hcover' : ∀ v : V, v ∈ P'.excited ∨ v ∈ P'.measured := by
    intro v
    by_cases hv : v = ℓ
    · exact Or.inl (hv ▸ hℓe)
    · rcases hcover v with hve | hvm
      · exact Or.inl hve
      · exact Or.inr (Finset.mem_erase.mpr ⟨hv, hvm⟩)
  have hwith : P'.withFullMeasurement = P.withFullMeasurement := rfl
  rw [prop_full_measurement_equivalence hG m hsink' hcover',
    prop_full_measurement_equivalence hG m hsink hcover, hwith]

/-- Erasing a sink vertex from `P.excited` preserves network identifiability in any function class
`C`. -/
theorem networkIdentifiable_erase_excited_of_isSink {V : Type*} [Fintype V] [DecidableEq V]
    {G : Digraph V} (hG : G.IsAcyclic) (m : V → V → ℕ+) (P : IdentificationPattern V)
    (C : (ℝ → ℝ) → Prop) {ℓ : V} (hℓ : G.IsSink ℓ) :
    NetworkIdentifiable hG m ⟨P.excited.erase ℓ, P.measured⟩ C ↔
      NetworkIdentifiable hG m P C := by
  simp only [networkIdentifiable_iff, edgeIdentifiable_iff]
  refine forall₃_congr fun i j _ ↦ ?_
  refine forall₄_congr fun f f' _ _ ↦ ?_
  simp only [ioMap_erase_of_isSink hG m f P.excited hℓ,
    ioMap_erase_of_isSink hG m f' P.excited hℓ]

/-- On a weakly connected digraph with at least two vertices, no sink can be a source. -/
theorem not_isSource_of_isSink_of_connected {V : Type*} [Nontrivial V] {G : Digraph V}
    (hconn : G.toSimpleGraphInclusive.Connected) {ℓ : V} (hℓ : G.IsSink ℓ) :
    ¬ G.IsSource ℓ := by
  intro hsrc
  obtain ⟨w, hwne⟩ := exists_ne ℓ
  obtain ⟨p⟩ := hconn.preconnected ℓ w
  cases p with
  | nil => exact hwne rfl
  | @cons _ u _ hadj _ =>
    rcases hadj.2 with hlu | hul
    · exact hℓ u hlu
    · exact hsrc u hul

/-- Whenever `P.numActions` strictly exceeds `Fintype.card V` on a weakly connected DAG with at
least two vertices, there exists `ℓ ∈ P.excited ∩ P.measured` whose removal (from `P.measured` if
`ℓ` is not a sink, or from `P.excited` if `ℓ` is a sink) strictly reduces `numActions` by `1`,
preserves source excitation, sink measurement, and vertex coverage, and preserves network
identifiability in `PureNonlinear`. -/
theorem exists_reduced_pattern_of_card_lt_numActions {V : Type*} [Fintype V] [DecidableEq V]
    [Nontrivial V] {G : Digraph V} (hG : G.IsAcyclic)
    (hconn : G.toSimpleGraphInclusive.Connected) (m : V → V → ℕ+)
    {P : IdentificationPattern V}
    (hsrc : ∀ v : V, G.IsSource v → v ∈ P.excited)
    (hsink : ∀ v : V, G.IsSink v → v ∈ P.measured)
    (hcover : ∀ v : V, v ∈ P.excited ∨ v ∈ P.measured)
    (hlt : Fintype.card V < P.numActions) :
    ∃ ℓ ∈ P.excited ∩ P.measured,
      (¬ G.IsSink ℓ ∧
        let P' : IdentificationPattern V := ⟨P.excited, P.measured.erase ℓ⟩
        P'.numActions + 1 = P.numActions ∧
        (∀ v : V, G.IsSource v → v ∈ P'.excited) ∧
        (∀ v : V, G.IsSink v → v ∈ P'.measured) ∧
        (∀ v : V, v ∈ P'.excited ∨ v ∈ P'.measured) ∧
        (NetworkIdentifiable hG m P' PureNonlinear ↔
          NetworkIdentifiable hG m P PureNonlinear)) ∨
      (G.IsSink ℓ ∧
        let P' : IdentificationPattern V := ⟨P.excited.erase ℓ, P.measured⟩
        P'.numActions + 1 = P.numActions ∧
        (∀ v : V, G.IsSource v → v ∈ P'.excited) ∧
        (∀ v : V, G.IsSink v → v ∈ P'.measured) ∧
        (∀ v : V, v ∈ P'.excited ∨ v ∈ P'.measured) ∧
        (NetworkIdentifiable hG m P' PureNonlinear ↔
          NetworkIdentifiable hG m P PureNonlinear)) := by
  obtain ⟨ℓ, hℓe, hℓm⟩ := P.exists_mem_excited_and_measured_of_card_lt_numActions hlt
  refine ⟨ℓ, Finset.mem_inter.mpr ⟨hℓe, hℓm⟩, ?_⟩
  by_cases hsinkℓ : G.IsSink ℓ
  · refine Or.inr ⟨hsinkℓ, ?_, ?_, hsink, ?_, ?_⟩
    · simp only [IdentificationPattern.numActions_def]
      rw [Nat.add_right_comm, Finset.card_erase_add_one hℓe]
    · intro v hv
      have hvne : v ≠ ℓ := fun hEq ↦ not_isSource_of_isSink_of_connected hconn hsinkℓ (hEq ▸ hv)
      exact Finset.mem_erase.mpr ⟨hvne, hsrc v hv⟩
    · intro v
      by_cases hv : v = ℓ
      · exact Or.inr (hv ▸ hℓm)
      · rcases hcover v with hve | hvm
        · exact Or.inl (Finset.mem_erase.mpr ⟨hv, hve⟩)
        · exact Or.inr hvm
    · exact networkIdentifiable_erase_excited_of_isSink hG m P PureNonlinear hsinkℓ
  · refine Or.inl ⟨hsinkℓ, ?_, hsrc, ?_, ?_, ?_⟩
    · simp only [IdentificationPattern.numActions_def]
      rw [Nat.add_assoc, Finset.card_erase_add_one hℓm]
    · intro v hv
      have hvne : v ≠ ℓ := fun hEq ↦ hsinkℓ (hEq ▸ hv)
      exact Finset.mem_erase.mpr ⟨hvne, hsink v hv⟩
    · intro v
      by_cases hv : v = ℓ
      · exact Or.inl (hv ▸ hℓe)
      · rcases hcover v with hve | hvm
        · exact Or.inl hve
        · exact Or.inr (Finset.mem_erase.mpr ⟨hv, hvm⟩)
    · exact networkIdentifiable_erase_measured_of_not_isSink hG m hsink hcover hℓe hsinkℓ

/-- Counterexample witness showing that removing an excited-and-measured sink from `P.measured`
can destroy identifiability: on the 2-vertex directed edge `0 → 1` with `P = ({0, 1}, {1})`, `G`
is acyclic and weakly connected, `P` satisfies all standing pattern conditions with
`P.numActions = 3 > 2`, node `1 ∈ P.excited ∩ P.measured` is a sink, `G` is uniformly
identifiable in `PureNonlinear` under `P`, yet removing `1` from `P.measured` yields the
unidentifiable pattern `({0, 1}, ∅)`. -/
theorem finTwo_remark_sink_counterexample :
    let G : Digraph (Fin 2) := ⟨fun u v ↦ u = 0 ∧ v = 1⟩
    let P : IdentificationPattern (Fin 2) := ⟨{0, 1}, {1}⟩
    ∃ hG : G.IsAcyclic,
      G.toSimpleGraphInclusive.Connected ∧
      (∀ v : Fin 2, G.IsSource v → v ∈ P.excited) ∧
      (∀ v : Fin 2, G.IsSink v → v ∈ P.measured) ∧
      (∀ v : Fin 2, v ∈ P.excited ∨ v ∈ P.measured) ∧
      P.numActions = 3 ∧
      Fintype.card (Fin 2) < P.numActions ∧
      (1 : Fin 2) ∈ P.excited ∩ P.measured ∧
      G.IsSink (1 : Fin 2) ∧
      ∀ m : Fin 2 → Fin 2 → ℕ+,
        NetworkIdentifiable hG m P PureNonlinear ∧
        ¬ NetworkIdentifiable hG m ⟨P.excited, P.measured.erase 1⟩ PureNonlinear := by
  intro G P
  have hG : G.IsAcyclic := by
    rw [Digraph.isAcyclic_iff_exists_linearOrder]
    refine ⟨inferInstance, fun u v huv ↦ ?_⟩
    rcases huv with ⟨rfl, rfl⟩
    decide
  have h01 : G.Adj 0 1 := ⟨rfl, rfl⟩
  have hconn : G.toSimpleGraphInclusive.Connected := by
    refine ⟨fun u v ↦ ?_⟩
    have h01s : G.toSimpleGraphInclusive.Adj 0 1 := ⟨by decide, Or.inl h01⟩
    have h0 : ∀ w : Fin 2, G.toSimpleGraphInclusive.Reachable 0 w := by
      intro w
      fin_cases w
      · exact SimpleGraph.Reachable.refl 0
      · exact h01s.reachable
    exact (h0 u).symm.trans (h0 v)
  refine ⟨hG, hconn, ?_, ?_, ?_, by decide, by decide, by decide, ?_, fun m ↦ ⟨?_, ?_⟩⟩
  · intro v _
    fin_cases v <;> decide
  · intro v hv
    fin_cases v
    · exact absurd h01 (hv 1)
    · decide
  · intro v
    fin_cases v <;> simp [P]
  · intro w hw
    exact absurd hw.1 (by decide)
  · simp only [networkIdentifiable_iff, edgeIdentifiable_iff]
    intro i j hij f f' _ _ hm
    rcases hij with ⟨rfl, rfl⟩
    ext x
    have hm1 := congrFun (hm 1 (by simp [P])) (fun _ _ ↦ x)
    have hin0 : inNeighbors G 0 = ∅ := by
      ext y
      simp [mem_inNeighbors_iff, G]
    have hin1 : inNeighbors G 1 = {0} := by
      ext y
      fin_cases y <;> simp [mem_inNeighbors_iff, G]
    have hval (g : Fin 2 → Fin 2 → ℝ → ℝ) :
        ioMap hG m g P.excited 1 (fun _ _ ↦ x) = g 1 0 x := by
      rw [ioMap_def, hin1, Finset.sum_singleton, evalOutput_eq, hin0, Finset.sum_empty, zero_add,
        excSignal_apply_of_mem (by simp [P])]
    rwa [hval f, hval f'] at hm1
  · intro hnot
    simp only [networkIdentifiable_iff, edgeIdentifiable_iff] at hnot
    let f : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ x ↦ x ^ 3
    let f' : Fin 2 → Fin 2 → ℝ → ℝ := fun _ _ x ↦ 2 * x ^ 3
    have hf : EdgeInClass G PureNonlinear f := fun _ _ _ ↦ pureNonlinear_pow_three
    have hf' : EdgeInClass G PureNonlinear f' :=
      fun _ _ _ ↦ pureNonlinear_mul_pow_three two_ne_zero
    have heq := hnot h01 f f' hf hf' fun q hq ↦ by simp [P] at hq
    have h1 := congrFun heq (1 : ℝ)
    dsimp only [f, f'] at h1
    linarith

end RedundantActions

/-! ### 6. Causal Output Synthesis and `n`-Action Identifiability -/

section CausalOutputSynthesis

/-- For any finite acyclic digraph `G`, delays `m`, edge functions `f`, excited set `N_e`, and
desired node outputs `yDes : V → ℕ → ℝ`, there exists an excitation signal `u : V → ℕ → ℝ` realizing
`evalOutput hG m f (excSignal N_e u) r d = yDes r d` for all `r ∈ N_e` and `d : ℕ`. -/
theorem exists_signal_evalOutput_eq_on {V : Type*} [Fintype V] {G : Digraph V}
    (hG : G.IsAcyclic) (m : V → V → ℕ+) (f : V → V → ℝ → ℝ) (N_e : Finset V)
    (yDes : V → ℕ → ℝ) :
    ∃ u : V → ℕ → ℝ, ∀ r ∈ N_e, ∀ d : ℕ,
      evalOutput hG m f (excSignal N_e u) r d = yDes r d := by
  classical
  let F : ∀ r : V, (∀ s : V, Relation.TransGen G.Adj s r → ℕ → ℝ) → ℕ → ℝ :=
    fun r ih t ↦ match t with
      | 0 => 0
      | d + 1 =>
        if r ∈ N_e then
          let u_lt : V → ℕ → ℝ :=
            fun s k ↦ if hsr : Relation.TransGen G.Adj s r then ih s hsr k else 0
          yDes r d -
            ∑ j ∈ inNeighbors G r,
              f r j (evalOutput hG m f (excSignal N_e u_lt) j (d + m r j))
        else 0
  let u : V → ℕ → ℝ := (wellFounded_transGen_adj hG).fix F
  refine ⟨u, fun r hr d ↦ ?_⟩
  rw [evalOutput_eq, excSignal_apply_of_mem hr]
  have hu_eq : u r (d + 1) = F r (fun s _ ↦ u s) (d + 1) := by
    conv_lhs => rw [show u = (wellFounded_transGen_adj hG).fix F from rfl, WellFounded.fix_eq]
  rw [hu_eq]
  dsimp only [F]
  split_ifs
  have hsum_eq :
      ∑ j ∈ inNeighbors G r,
          f r j (evalOutput hG m f (excSignal N_e
            (fun s k ↦ if hsr : Relation.TransGen G.Adj s r then u s k else 0)) j (d + m r j)) =
        ∑ j ∈ inNeighbors G r,
          f r j (evalOutput hG m f (excSignal N_e u) j (d + m r j)) := by
    refine Finset.sum_congr rfl fun j hj ↦ congrArg (f r j) ?_
    have hjr : G.Adj j r := mem_inNeighbors_iff.mp hj
    refine evalOutput_eq_of_eqOn hG m f j (d + m r j) fun s t hsj _ ↦ ?_
    by_cases hs : s ∈ N_e
    · rw [excSignal_apply_of_mem hs, excSignal_apply_of_mem hs]
      split_ifs with htr
      · rfl
      · exact False.elim (htr (Relation.TransGen.tail' hsj hjr))
    · rw [excSignal_apply_of_notMem hs, excSignal_apply_of_notMem hs]
  rw [hsum_eq]
  ring

/-- Under full measurement `P.measured = Finset.univ`, if every vertex with an outgoing edge is
excited, then `G` is uniformly identifiable in any class `C` whose functions vanish at `0`. -/
theorem networkIdentifiable_withFullMeasurement_of_inNeighbors_excited_of_map_zero
    {V : Type*} [Fintype V] {G : Digraph V} (hG : G.IsAcyclic) (m : V → V → ℕ+)
    {P : IdentificationPattern V} {C : (ℝ → ℝ) → Prop} (hC0 : ∀ g : ℝ → ℝ, C g → g 0 = 0)
    (hin : ∀ i j : V, G.Adj j i → j ∈ P.excited) (hmeas : P.measured = Finset.univ) :
    NetworkIdentifiable hG m P C := by
  classical
  simp only [networkIdentifiable_iff, edgeIdentifiable_iff]
  intro i j hij f f' hf hf' hm
  have heval_eq : ∀ u : V → ℕ → ℝ, ∀ k : V, ∀ d : ℕ,
      evalOutput hG m f (excSignal P.excited u) k d =
        evalOutput hG m f' (excSignal P.excited u) k d := by
    intro u k d
    have h0 (g : V → V → ℝ → ℝ) :
        evalOutput hG m g (excSignal P.excited u) k d =
          excSignal P.excited (shiftSignal u d) k 1 +
            ioMap hG m g P.excited k (shiftSignal u d) := by
      have hsh : evalOutput hG m g (excSignal P.excited u) k (0 + d) =
          evalOutput hG m g (excSignal P.excited (shiftSignal u d)) k 0 := by
        rw [evalOutput_add_shift, excSignal_shiftSignal]
      rw [Nat.zero_add] at hsh
      rw [hsh, evalOutput_zero_eq]
    rw [h0 f, h0 f', hm k (hmeas ▸ Finset.mem_univ k)]
  ext x
  let yDes : V → ℕ → ℝ := fun r d ↦ if r = j ∧ d = (m i j : ℕ) then x else 0
  obtain ⟨u, hu⟩ := exists_signal_evalOutput_eq_on hG m f P.excited yDes
  have hmi := congrFun (hm i (hmeas ▸ Finset.mem_univ i)) u
  rw [ioMap_def, ioMap_def] at hmi
  have hsum (g : V → V → ℝ → ℝ) (hg : EdgeInClass G C g)
      (heq : ∀ k ∈ inNeighbors G i,
        evalOutput hG m g (excSignal P.excited u) k (m i k) = yDes k (m i k)) :
      ∑ k ∈ inNeighbors G i, g i k (evalOutput hG m g (excSignal P.excited u) k (m i k)) =
        g i j x := by
    have hj_mem : j ∈ inNeighbors G i := mem_inNeighbors_iff.mpr hij
    rw [← Finset.add_sum_erase _ _ hj_mem, heq j hj_mem]
    have hrest : ∑ k ∈ (inNeighbors G i).erase j,
        g i k (evalOutput hG m g (excSignal P.excited u) k (m i k)) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      obtain ⟨hkj, hki⟩ := Finset.mem_erase.mp hk
      rw [heq k hki]
      have hy0 : yDes k (m i k) = 0 := by simp [yDes, hkj]
      rw [hy0]
      exact hC0 _ (hg (mem_inNeighbors_iff.mp hki))
    rw [hrest, add_zero]
    simp [yDes]
  have heq_f : ∀ k ∈ inNeighbors G i,
      evalOutput hG m f (excSignal P.excited u) k (m i k) = yDes k (m i k) :=
    fun k hk ↦ hu k (hin i k (mem_inNeighbors_iff.mp hk)) (m i k)
  have heq_f' : ∀ k ∈ inNeighbors G i,
      evalOutput hG m f' (excSignal P.excited u) k (m i k) = yDes k (m i k) :=
    fun k hk ↦ (heval_eq u k (m i k)).symm.trans (heq_f k hk)
  rwa [hsum f hf heq_f, hsum f' hf' heq_f'] at hmi

/-- Under full measurement `P.measured = Finset.univ`, if every vertex with an outgoing edge is
excited, then `G` is uniformly identifiable in `PureNonlinear`. -/
theorem networkIdentifiable_withFullMeasurement_of_inNeighbors_excited {V : Type*} [Fintype V]
    {G : Digraph V} (hG : G.IsAcyclic) (m : V → V → ℕ+) {P : IdentificationPattern V}
    (hin : ∀ i j : V, G.Adj j i → j ∈ P.excited) (hmeas : P.measured = Finset.univ) :
    NetworkIdentifiable hG m P PureNonlinear :=
  networkIdentifiable_withFullMeasurement_of_inNeighbors_excited_of_map_zero hG m
    (fun _ hg ↦ hg.map_zero) hin hmeas

/-- The canonical identification pattern exciting all non-sink vertices and measuring all sinks. -/
noncomputable def fullExcitationSinksPattern {V : Type*} [Fintype V] (G : Digraph V) :
    IdentificationPattern V := by
  classical
  exact ⟨Finset.univ.filter (fun v ↦ ¬ G.IsSink v), Finset.univ.filter G.IsSink⟩

/-- Definitional unfolding of `fullExcitationSinksPattern`. -/
lemma fullExcitationSinksPattern_def {V : Type*} [Fintype V] (G : Digraph V) :
    fullExcitationSinksPattern G = by
      classical
      exact ⟨Finset.univ.filter (fun v ↦ ¬ G.IsSink v), Finset.univ.filter G.IsSink⟩ :=
  rfl

/-- Membership in `(fullExcitationSinksPattern G).excited`. -/
@[simp, grind =] theorem mem_fullExcitationSinksPattern_excited {V : Type*} [Fintype V]
    {G : Digraph V} {v : V} :
    v ∈ (fullExcitationSinksPattern G).excited ↔ ¬ G.IsSink v := by
  classical
  simp [fullExcitationSinksPattern_def]

/-- Membership in `(fullExcitationSinksPattern G).measured`. -/
@[simp, grind =] theorem mem_fullExcitationSinksPattern_measured {V : Type*} [Fintype V]
    {G : Digraph V} {v : V} :
    v ∈ (fullExcitationSinksPattern G).measured ↔ G.IsSink v := by
  classical
  simp [fullExcitationSinksPattern_def]

/-- `fullExcitationSinksPattern G` has total action count equal to `Fintype.card V`. -/
theorem fullExcitationSinksPattern_numActions {V : Type*} [Fintype V] (G : Digraph V) :
    (fullExcitationSinksPattern G).numActions = Fintype.card V := by
  classical
  rw [IdentificationPattern.numActions_eq_card_iff_disjoint]
  · rw [Finset.disjoint_left]
    intro v hve hvm
    exact (mem_fullExcitationSinksPattern_excited.mp hve)
      (mem_fullExcitationSinksPattern_measured.mp hvm)
  · intro v
    by_cases hv : G.IsSink v
    · exact Or.inr (mem_fullExcitationSinksPattern_measured.mpr hv)
    · exact Or.inl (mem_fullExcitationSinksPattern_excited.mpr hv)

/-- Exciting all non-sink vertices and measuring all sinks uses `Fintype.card V` actions and
uniformly identifies any finite DAG in `PureNonlinear`. -/
theorem fullExcitation_sinksMeasured_networkIdentifiable {V : Type*} [Fintype V]
    {G : Digraph V} (hG : G.IsAcyclic) (m : V → V → ℕ+) :
    (fullExcitationSinksPattern G).numActions = Fintype.card V ∧
      NetworkIdentifiable hG m (fullExcitationSinksPattern G) PureNonlinear := by
  refine ⟨fullExcitationSinksPattern_numActions G, ?_⟩
  have hsink : ∀ v : V, G.IsSink v → v ∈ (fullExcitationSinksPattern G).measured :=
    fun _ hv ↦ mem_fullExcitationSinksPattern_measured.mpr hv
  have hcover : ∀ v : V,
      v ∈ (fullExcitationSinksPattern G).excited ∨ v ∈ (fullExcitationSinksPattern G).measured := by
    intro v
    by_cases hv : G.IsSink v
    · exact Or.inr (mem_fullExcitationSinksPattern_measured.mpr hv)
    · exact Or.inl (mem_fullExcitationSinksPattern_excited.mpr hv)
  have hfull : NetworkIdentifiable hG m (fullExcitationSinksPattern G).withFullMeasurement
      PureNonlinear := by
    refine networkIdentifiable_withFullMeasurement_of_inNeighbors_excited hG m ?_ rfl
    intro i j hij
    rw [IdentificationPattern.withFullMeasurement_excited, mem_fullExcitationSinksPattern_excited]
    exact fun hjs ↦ hjs i hij
  exact (prop_full_measurement_equivalence hG m hsink hcover).mpr hfull

/-- Every finite DAG admits an identification pattern with `Fintype.card V` actions that uniformly
identifies the network in `PureNonlinear`. -/
theorem exists_pattern_numActions_eq_card_networkIdentifiable {V : Type*} [Fintype V]
    {G : Digraph V} (hG : G.IsAcyclic) (m : V → V → ℕ+) :
    ∃ P : IdentificationPattern V,
      P.numActions = Fintype.card V ∧ NetworkIdentifiable hG m P PureNonlinear :=
  ⟨fullExcitationSinksPattern G, fullExcitation_sinksMeasured_networkIdentifiable hG m⟩

end CausalOutputSynthesis

end Papers.arxiv_2409_03559
