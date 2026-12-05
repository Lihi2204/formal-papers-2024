module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky, Marcin Kozik, Florent
   Madelaine, Barnaby Martin, Michal Wrona, "Model-checking positive equality free logic on a
   fixed structure (direttissima)", arXiv:2408.13840, https://arxiv.org/abs/2408.13840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_13840.Defs
public import Papers.arxiv_2408_13840.RandomGraphCore
public import Papers.arxiv_2408_13840.RandomGraphNP
public import CslibFrontier.Computability.Complexity.Classes.LogSpace
public import CslibFrontier.Computability.Complexity.Classes.NP
public import CslibFrontier.Computability.Complexity.Classes.Space
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.ExtensionProperty
import Papers.arxiv_2408_13840.Duality
import Papers.arxiv_2408_13840.Hardness
import Papers.arxiv_2408_13840.LogSpace
import Papers.arxiv_2408_13840.SymmetryTools
import CslibFrontier.Foundations.Combinatorics.SimpleGraph.Ramsey.Basic
import TauCeti.ModelTheory.Scott.RandomGraph

/-!
# Random Graph: Tetrachotomy, Tractability of `(ℕ; E)`, and Final Remarks (`main.tex:489-525`)

Formalizes Corollary `cor:random-graph-NP`, the Random Graph Tetrachotomy Theorem,
tractability of the pure Random Graph `(ℕ; E)`, and all three Final Remarks of Section 6:

## Main definitions

* `Papers.arxiv_2408_13840.RamseyRel`, `ramseyLang`, `ramseyStruct`: the `ℓ`-ary Ramsey reduct
  `(ℕ; S_ℓ)` of the Random Graph (`main.tex:518-522`).
* `Papers.arxiv_2408_13840.IsShop`, `IsSurjectiveHyperEndo`, `IsForallExistsShop`,
  `IsForallExistsShe`: surjective hyper-operations and `∀∃`-shes (`main.tex:524`).

## Main results

* `Papers.arxiv_2408_13840.randomGraph_not_breaksOr_NP_or_coNPHard`,
  `randomGraph_not_breaksAnd_coNP_or_NPHard`: **Corollary `cor:random-graph-NP`**
  (`main.tex:489-492`).
* `Papers.arxiv_2408_13840.randomGraph_tetrachotomy`, `randomGraph_tetrachotomy_or`:
  **Random Graph Tetrachotomy Theorem** (`main.tex:494-496`).
* `Papers.arxiv_2408_13840.allNOptimal_radoGraph`, `existsEOptimal_radoGraph`,
  `mem_L_MC_radoGraph`: optimality of `∀^N`/`∃^E` and `MC(ℕ; E) ∈ L` (`main.tex:498`).
* `Papers.arxiv_2408_13840.not_foDefinable_adj_in_ramseyStruct`,
  `breaksOr_ramseyStruct`, `not_exists_forallExistsShe_radoGraph`: Final Remarks
  (`main.tex:518-524`).
-/

public section

namespace Papers.arxiv_2408_13840

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Complexity

/-! ### `cor:random-graph-NP`, Random Graph Tetrachotomy, and `MC(ℕ; E) ∈ L` (`main.tex:489-498`) -/

section RandomGraphTetrachotomy

/-- **Corollary `cor:random-graph-NP`** (part 1, `main.tex:489-492`): for every first-order
expansion `B` of the Random Graph `(ℕ; E)`, either `∨` does not break on `B` and `MC(B) ∈ NP`,
or `MC(B)` is `coNP`-hard. -/
theorem randomGraph_not_breaksOr_NP_or_coNPHard {L : Language.{0, 0}} [L.IsRelational]
    (v : Vocabulary L) [L.Structure ℕ] (hExp : IsFOExpansionOfRandomGraph L) :
    (¬ BreaksOr L ℕ ∧ MC L ℕ ∈ NP (encPEFSentence v)) ∨
    coNPHard (encPEFSentence v) (MC L ℕ) := by
  by_cases hOr : BreaksOr L ℕ
  · exact Or.inr (coNPHard_MC_of_breaksOr v hOr)
  · have hAllN : AllNOptimal L := by
      by_contra hNot
      exact hOr (breaksOr_of_not_allNOptimal hExp hNot)
    exact Or.inl ⟨hOr, mem_NP_MC_of_isFOReductOfRandomGraph_allNOptimal v hExp.1 hAllN⟩

/-- **Corollary `cor:random-graph-NP`** (part 2, `main.tex:489-492`): for every first-order
expansion `B` of the Random Graph `(ℕ; E)`, either `∧` does not break on `B` and `MC(B) ∈ coNP`,
or `MC(B)` is `NP`-hard. -/
theorem randomGraph_not_breaksAnd_coNP_or_NPHard {L : Language.{0, 0}} [L.IsRelational]
    (v : Vocabulary L) [L.Structure ℕ] (hExp : IsFOExpansionOfRandomGraph L) :
    (¬ BreaksAnd L ℕ ∧ MC L ℕ ∈ coNP (encPEFSentence v)) ∨
    NPHard (encPEFSentence v) (MC L ℕ) := by
  by_cases hAnd : BreaksAnd L ℕ
  · exact Or.inr (npHard_MC_of_breaksAnd v hAnd)
  · have hExE : ExistsEOptimal L := by
      by_contra hNot
      exact hAnd (breaksAnd_of_not_existsEOptimal hExp hNot)
    exact Or.inl ⟨hAnd, mem_coNP_MC_of_isFOReductOfRandomGraph_existsEOptimal v hExp.1 hExE⟩

/-- **Random Graph Tetrachotomy Theorem** (`main.tex:494-496`, 4-way classification by `∧`/`∨`):
for every first-order expansion `B` of the Random Graph `(ℕ; E)` over a finite relational
vocabulary `v`:
* neither breaks: `MC(B) ∈ L`;
* only `∧` breaks: `MC(B)` is `NP`-complete;
* only `∨` breaks: `MC(B)` is `coNP`-complete;
* both break: `MC(B)` is `PSPACE`-complete. -/
theorem randomGraph_tetrachotomy {L : Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    [L.Structure ℕ] (hExp : IsFOExpansionOfRandomGraph L) :
    (¬ BreaksAnd L ℕ ∧ ¬ BreaksOr L ℕ → MC L ℕ ∈ Cslib.Complexity.L (encPEFSentence v)) ∧
    (BreaksAnd L ℕ ∧ ¬ BreaksOr L ℕ → NPComplete (encPEFSentence v) (MC L ℕ)) ∧
    (¬ BreaksAnd L ℕ ∧ BreaksOr L ℕ → coNPComplete (encPEFSentence v) (MC L ℕ)) ∧
    (BreaksAnd L ℕ ∧ BreaksOr L ℕ → PSPACEComplete (encPEFSentence v) (MC L ℕ)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rintro ⟨hAnd, hOr⟩
    exact mem_L_MC_of_not_breaksAnd_not_breaksOr v hAnd hOr
  · rintro ⟨hAnd, hOr⟩
    have hAllN : AllNOptimal L := by
      by_contra hNot; exact hOr (breaksOr_of_not_allNOptimal hExp hNot)
    exact ⟨mem_NP_MC_of_isFOReductOfRandomGraph_allNOptimal v hExp.1 hAllN,
      npHard_MC_of_breaksAnd v hAnd⟩
  · rintro ⟨hAnd, hOr⟩
    have hExE : ExistsEOptimal L := by
      by_contra hNot; exact hAnd (breaksAnd_of_not_existsEOptimal hExp hNot)
    exact ⟨mem_coNP_MC_of_isFOReductOfRandomGraph_existsEOptimal v hExp.1 hExE,
      coNPHard_MC_of_breaksOr v hOr⟩
  · rintro ⟨hAnd, hOr⟩
    exact ⟨mem_PSPACE_MC_of_isFOReductOfRandomGraph v hExp.1,
      pspaceHard_MC_of_breaksAnd_breaksOr v hAnd hOr⟩

/-- Disjunctive form of the **Random Graph Tetrachotomy Theorem** (`main.tex:494-496`). -/
theorem randomGraph_tetrachotomy_or {L : Language.{0, 0}} [L.IsRelational] (v : Vocabulary L)
    [L.Structure ℕ] (hExp : IsFOExpansionOfRandomGraph L) :
    MC L ℕ ∈ Cslib.Complexity.L (encPEFSentence v) ∨
      NPComplete (encPEFSentence v) (MC L ℕ) ∨
      coNPComplete (encPEFSentence v) (MC L ℕ) ∨
      PSPACEComplete (encPEFSentence v) (MC L ℕ) := by
  have h := randomGraph_tetrachotomy v hExp
  by_cases hAnd : BreaksAnd L ℕ <;> by_cases hOr : BreaksOr L ℕ
  · exact Or.inr (Or.inr (Or.inr (h.2.2.2 ⟨hAnd, hOr⟩)))
  · exact Or.inr (Or.inl (h.2.1 ⟨hAnd, hOr⟩))
  · exact Or.inr (Or.inr (Or.inl (h.2.2.1 ⟨hAnd, hOr⟩)))
  · exact Or.inl (h.1 ⟨hAnd, hOr⟩)

/-! #### Disjunction-splitting under `∀^N`/`∀^E` and tractability of `(ℕ; E)` (`main.tex:498`) -/

private theorem realizeAllTarget_comp_iso {L : Language.{0, 0}} [L.Structure ℕ]
    (hRed : IsFOReductOfRandomGraph L) (bTarget : Bool)
    (σ : TauCeti.radoGraph ≃g TauCeti.radoGraph) :
    ∀ (qs : List (QKind × ℕ)) (played : Finset ℕ) (φ : PEFFormula L) (ρ : ℕ → ℕ),
      RealizeAllTarget bTarget qs (played.image σ) φ (σ ∘ ρ) ↔
        RealizeAllTarget bTarget qs played φ ρ := by
  intro qs
  induction qs with
  | nil =>
    intro played φ ρ
    exact realize_comp_of_rel_inv σ.toEquiv
      (fun r a => isFOReductOfRandomGraph_aut_invariant hRed r σ a) φ ρ
  | cons q qs ih =>
    rcases q with ⟨qk, x⟩
    cases qk with
    | all =>
      intro played φ ρ
      simp only [realizeAllTarget_cons_all]
      constructor
      · intro h a ha
        have hσa : ∀ v ∈ played.image σ, σ a ≠ v ∧
            (TauCeti.radoGraph.Adj (σ a) v ↔ bTarget = true) := by
          intro v hv
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hv
          obtain ⟨hne, hadj⟩ := ha u hu
          exact ⟨fun heq => hne (σ.injective heq), σ.map_rel_iff.trans hadj⟩
        have h1 := h (σ a) hσa
        have hcomp : Function.update (σ ∘ ρ) x (σ a) = σ ∘ Function.update ρ x a := by
          funext z; by_cases hzx : z = x
          · subst hzx; simp
          · simp [Function.update_of_ne hzx]
        rw [hcomp, ← Finset.image_insert] at h1
        exact (ih (insert a played) φ (Function.update ρ x a)).mp h1
      · intro h a ha
        have ha' : ∀ u ∈ played, σ.symm a ≠ u ∧
            (TauCeti.radoGraph.Adj (σ.symm a) u ↔ bTarget = true) := by
          intro u hu
          obtain ⟨hne, hadj⟩ := ha (σ u) (Finset.mem_image_of_mem σ hu)
          refine ⟨fun heq => hne (by simpa [heq] using (σ.apply_symm_apply a).symm), ?_⟩
          rw [← σ.map_rel_iff, σ.apply_symm_apply]
          exact hadj
        have h1 := (ih (insert (σ.symm a) played) φ (Function.update ρ x (σ.symm a))).mpr
          (h (σ.symm a) ha')
        have hcomp : σ ∘ Function.update ρ x (σ.symm a) = Function.update (σ ∘ ρ) x a := by
          funext z; by_cases hzx : z = x
          · subst hzx; simp
          · simp [Function.update_of_ne hzx]
        rw [hcomp, Finset.image_insert, σ.apply_symm_apply] at h1
        exact h1
    | ex =>
      intro played φ ρ
      simp only [realizeAllTarget_cons_ex]
      constructor
      · rintro ⟨a, ha⟩
        refine ⟨σ.symm a, ?_⟩
        have hcomp : Function.update (σ ∘ ρ) x a = σ ∘ Function.update ρ x (σ.symm a) := by
          funext z; by_cases hzx : z = x
          · subst hzx; simp
          · simp [Function.update_of_ne hzx]
        have himg : insert a (played.image σ) = (insert (σ.symm a) played).image σ := by
          rw [Finset.image_insert, σ.apply_symm_apply]
        rw [hcomp, himg] at ha
        exact (ih (insert (σ.symm a) played) φ (Function.update ρ x (σ.symm a))).mp ha
      · rintro ⟨a, ha⟩
        refine ⟨σ a, ?_⟩
        have hcomp : Function.update (σ ∘ ρ) x (σ a) = σ ∘ Function.update ρ x a := by
          funext z; by_cases hzx : z = x
          · subst hzx; simp
          · simp [Function.update_of_ne hzx]
        rw [hcomp, ← Finset.image_insert]
        exact (ih (insert a played) φ (Function.update ρ x a)).mpr ha

private theorem realizeAllTarget_congr {L : Language.{0, 0}} [L.Structure ℕ] (bTarget : Bool) :
    ∀ (qs : List (QKind × ℕ)) (played : Finset ℕ) (φ : PEFFormula L) {ρ₁ ρ₂ : ℕ → ℕ},
      (∀ z ∈ (applyPrefix qs φ).freeVars, ρ₁ z = ρ₂ z) →
      (RealizeAllTarget bTarget qs played φ ρ₁ ↔ RealizeAllTarget bTarget qs played φ ρ₂) := by
  intro qs
  induction qs with
  | nil =>
    intro played φ ρ₁ ρ₂ h
    exact φ.realize_congr h
  | cons q qs ih =>
    rcases q with ⟨qk, x⟩
    cases qk with
    | all =>
      intro played φ ρ₁ ρ₂ h
      simp only [realizeAllTarget_cons_all]
      refine forall₂_congr fun a _ => ih (insert a played) φ fun z hz => ?_
      by_cases hzx : z = x
      · subst hzx; simp
      · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]
        exact h z (by simp [hzx, hz])
    | ex =>
      intro played φ ρ₁ ρ₂ h
      simp only [realizeAllTarget_cons_ex]
      refine exists_congr fun a => ih (insert a played) φ fun z hz => ?_
      by_cases hzx : z = x
      · subst hzx; simp
      · rw [Function.update_of_ne hzx, Function.update_of_ne hzx]
        exact h z (by simp [hzx, hz])

private theorem realizeAllTarget_or_iff {L : Language.{0, 0}} [L.Structure ℕ]
    (hRed : IsFOReductOfRandomGraph L) (bTarget : Bool) :
    ∀ (qs : List (QKind × ℕ)) (played : Finset ℕ) (φ₁ φ₂ : PEFFormula L) (ρ : ℕ → ℕ),
      (∀ z ∈ (applyPrefix qs (φ₁.or φ₂)).freeVars, ρ z ∈ played) →
      (RealizeAllTarget bTarget qs played (φ₁.or φ₂) ρ ↔
        RealizeAllTarget bTarget qs played φ₁ ρ ∨ RealizeAllTarget bTarget qs played φ₂ ρ) := by
  intro qs
  induction qs with
  | nil =>
    intro played φ₁ φ₂ ρ _
    rfl
  | cons q qs ih =>
    rcases q with ⟨qk, x⟩
    intro played φ₁ φ₂ ρ hsub
    have hsub' : ∀ a, ∀ z ∈ (applyPrefix qs (φ₁.or φ₂)).freeVars,
        Function.update ρ x a z ∈ insert a played := fun a z hz => by
      by_cases hzx : z = x
      · subst hzx; simp
      · rw [Function.update_of_ne hzx]
        exact Finset.mem_insert_of_mem (hsub z (by
          cases qk <;> simp [hzx, hz]))
    cases qk with
    | ex =>
      simp only [realizeAllTarget_cons_ex]
      constructor
      · rintro ⟨a, ha⟩
        rcases (ih (insert a played) φ₁ φ₂ (Function.update ρ x a) (hsub' a)).mp ha with h1 | h2
        · exact Or.inl ⟨a, h1⟩
        · exact Or.inr ⟨a, h2⟩
      · rintro (⟨a, h1⟩ | ⟨a, h2⟩)
        · exact ⟨a, (ih (insert a played) φ₁ φ₂ (Function.update ρ x a) (hsub' a)).mpr (Or.inl h1)⟩
        · exact ⟨a, (ih (insert a played) φ₁ φ₂ (Function.update ρ x a) (hsub' a)).mpr (Or.inr h2)⟩
    | all =>
      simp only [realizeAllTarget_cons_all]
      constructor
      · intro hall
        -- Pick one canonical witness `a₀` satisfying the `bTarget` guard on `played`.
        have ha₀_ex : ∃ a₀ : ℕ,
            ∀ u ∈ played, a₀ ≠ u ∧ (TauCeti.radoGraph.Adj a₀ u ↔ bTarget = true) := by
          cases bTarget
          · obtain ⟨a₀, ha_not, _, ha_nadj⟩ := SimpleGraph.hasExtensionProperty_def.mp
              TauCeti.hasExtensionProperty_radoGraph ∅ played (Finset.disjoint_empty_left played)
            exact ⟨a₀, fun u hu => ⟨fun h => ha_not (h ▸ hu),
              iff_of_false (ha_nadj u hu) Bool.false_ne_true⟩⟩
          · obtain ⟨a₀, _, ha_adj, _⟩ := SimpleGraph.hasExtensionProperty_def.mp
              TauCeti.hasExtensionProperty_radoGraph played ∅ (Finset.disjoint_empty_right played)
            exact ⟨a₀, fun u hu => ⟨fun h => TauCeti.radoGraph.loopless.irrefl u (h ▸ ha_adj u hu),
              iff_of_true (ha_adj u hu) rfl⟩⟩
        obtain ⟨a₀, ha₀⟩ := ha₀_ex
        -- Any other guarded `a` is mapped from `a₀` by an automorphism fixing `played` pointwise!
        have horbit : ∀ a : ℕ,
            (∀ u ∈ played, a ≠ u ∧ (TauCeti.radoGraph.Adj a u ↔ bTarget = true)) →
            ∃ σ : TauCeti.radoGraph ≃g TauCeti.radoGraph,
              σ a₀ = a ∧ ∀ u ∈ played, σ u = u := by
          intro a ha
          let ps := played.toList
          let m := ps.length
          let t₁ : Fin (m + 1) → ℕ := fun i => if h : i.1 < m then ps[i.1]'h else a₀
          let t₂ : Fin (m + 1) → ℕ := fun i => if h : i.1 < m then ps[i.1]'h else a
          have heq : ∀ i j : Fin (m + 1), t₁ i = t₁ j ↔ t₂ i = t₂ j := fun i j => by
            by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
            · simp [t₁, t₂, hi, hj]
            · simp only [t₁, t₂, hi, hj, ↓reduceDIte]
              have hmem : ps[i.1]'hi ∈ played := Finset.mem_toList.mp (List.getElem_mem hi)
              exact iff_of_false (ha₀ _ hmem).1.symm (ha _ hmem).1.symm
            · simp only [t₁, t₂, hi, hj, ↓reduceDIte]
              have hmem : ps[j.1]'hj ∈ played := Finset.mem_toList.mp (List.getElem_mem hj)
              exact iff_of_false (ha₀ _ hmem).1 (ha _ hmem).1
            · simp [t₁, t₂, hi, hj]
          have hadj : ∀ i j : Fin (m + 1),
              TauCeti.radoGraph.Adj (t₁ i) (t₁ j) ↔ TauCeti.radoGraph.Adj (t₂ i) (t₂ j) :=
            fun i j => by
              by_cases hi : i.1 < m <;> by_cases hj : j.1 < m
              · simp [t₁, t₂, hi, hj]
              · simp only [t₁, t₂, hi, hj, ↓reduceDIte]
                have hmem : ps[i.1]'hi ∈ played := Finset.mem_toList.mp (List.getElem_mem hi)
                rw [TauCeti.radoGraph.adj_comm _ a₀, TauCeti.radoGraph.adj_comm _ a]
                exact (ha₀ _ hmem).2.trans (ha _ hmem).2.symm
              · simp only [t₁, t₂, hi, hj, ↓reduceDIte]
                have hmem : ps[j.1]'hj ∈ played := Finset.mem_toList.mp (List.getElem_mem hj)
                exact (ha₀ _ hmem).2.trans (ha _ hmem).2.symm
              · simp only [t₁, t₂, hi, hj, ↓reduceDIte]
                exact iff_of_false (TauCeti.radoGraph.loopless.irrefl a₀)
                  (TauCeti.radoGraph.loopless.irrefl a)
          obtain ⟨σ, hσ⟩ := exists_radoGraph_iso_map_tuple t₁ t₂ heq hadj
          refine ⟨σ, ?_, fun u hu => ?_⟩
          · simpa [t₁, t₂] using hσ ⟨m, Nat.lt_succ_self m⟩
          · obtain ⟨k, hk, hku⟩ := List.getElem_of_mem (Finset.mem_toList.mpr hu)
            have hk' : k < m := hk
            have hsk := hσ ⟨k, Nat.lt_succ_of_lt hk'⟩
            dsimp only [t₁, t₂] at hsk
            rw [dite_eq_left hk', dite_eq_left hk'] at hsk
            simpa [ps, hku] using hsk
        rcases (ih (insert a₀ played) φ₁ φ₂ (Function.update ρ x a₀) (hsub' a₀)).mp (hall a₀ ha₀)
          with h1 | h2
        · left
          intro a ha
          obtain ⟨σ, hσa, hσp⟩ := horbit a ha
          have htr := (realizeAllTarget_comp_iso hRed bTarget σ qs (insert a₀ played) φ₁
            (Function.update ρ x a₀)).mpr h1
          have himg : (insert a₀ played).image σ = insert a played := by
            ext u
            simp only [Finset.image_insert, hσa, Finset.mem_insert, Finset.mem_image]
            constructor
            · rintro (rfl | ⟨v, hv, rfl⟩)
              · exact Or.inl rfl
              · exact Or.inr (by rwa [hσp v hv])
            · rintro (rfl | hu)
              · exact Or.inl rfl
              · exact Or.inr ⟨u, hu, hσp u hu⟩
          rw [himg] at htr
          refine (realizeAllTarget_congr bTarget qs (insert a played) φ₁ fun z hz => ?_).mp htr
          by_cases hzx : z = x
          · subst hzx; simp [hσa]
          · simp only [Function.comp_apply, Function.update_of_ne hzx]
            exact hσp (ρ z) (hsub z (by
              simp only [applyPrefix_cons_all, PEFFormula.freeVars_all, PEFFormula.freeVars_or,
                Finset.mem_erase, freeVars_applyPrefix_iff, Finset.mem_union] at hz ⊢
              exact ⟨hzx, Or.inl hz.1, hz.2⟩))
        · right
          intro a ha
          obtain ⟨σ, hσa, hσp⟩ := horbit a ha
          have htr := (realizeAllTarget_comp_iso hRed bTarget σ qs (insert a₀ played) φ₂
            (Function.update ρ x a₀)).mpr h2
          have himg : (insert a₀ played).image σ = insert a played := by
            ext u
            simp only [Finset.image_insert, hσa, Finset.mem_insert, Finset.mem_image]
            constructor
            · rintro (rfl | ⟨v, hv, rfl⟩)
              · exact Or.inl rfl
              · exact Or.inr (by rwa [hσp v hv])
            · rintro (rfl | hu)
              · exact Or.inl rfl
              · exact Or.inr ⟨u, hu, hσp u hu⟩
          rw [himg] at htr
          refine (realizeAllTarget_congr bTarget qs (insert a played) φ₂ fun z hz => ?_).mp htr
          by_cases hzx : z = x
          · subst hzx; simp [hσa]
          · simp only [Function.comp_apply, Function.update_of_ne hzx]
            exact hσp (ρ z) (hsub z (by
              simp only [applyPrefix_cons_all, PEFFormula.freeVars_all, PEFFormula.freeVars_or,
                Finset.mem_erase, freeVars_applyPrefix_iff, Finset.mem_union] at hz ⊢
              exact ⟨hzx, Or.inr hz.1, hz.2⟩))
      · rintro (h1 | h2) a ha
        · exact (ih (insert a played) φ₁ φ₂ (Function.update ρ x a) (hsub' a)).mpr
            (Or.inl (h1 a ha))
        · exact (ih (insert a played) φ₁ φ₂ (Function.update ρ x a) (hsub' a)).mpr
            (Or.inr (h2 a ha))

/-- On any FO reduct of `(ℕ; E)`, optimality of `∀^N` or `∀^E` implies `∨` does not break. -/
theorem not_breaksOr_of_allTargetOptimal {L : Language.{0, 0}} [L.Structure ℕ] (bTarget : Bool)
    (hRed : IsFOReductOfRandomGraph L) (hOpt : AllTargetOptimal L bTarget) :
    ¬ BreaksOr L ℕ := by
  rintro ⟨qs, φ₁, φ₂, hcl, htrue, hfalse₁, hfalse₂⟩
  have h1 := (hOpt qs (φ₁.or φ₂) hcl).mpr htrue (fun _ => 0)
  have hsplit := (realizeAllTarget_or_iff hRed bTarget qs ∅ φ₁ φ₂ (fun _ => 0)
    (fun z hz => by rw [PEFFormula.closed_iff] at hcl; simp [hcl] at hz)).mp h1
  have hcl₁ : (applyPrefix qs φ₁).Closed := by
    rw [PEFFormula.closed_iff] at hcl ⊢
    ext z
    simp only [freeVars_applyPrefix_iff, Finset.notMem_empty, iff_false]
    intro h
    have hz : z ∈ (applyPrefix qs (φ₁.or φ₂)).freeVars :=
      (freeVars_applyPrefix_iff qs (φ₁.or φ₂) z).mpr ⟨by simp [h.1], h.2⟩
    rw [hcl] at hz; exact Finset.notMem_empty z hz
  have hcl₂ : (applyPrefix qs φ₂).Closed := by
    rw [PEFFormula.closed_iff] at hcl ⊢
    ext z
    simp only [freeVars_applyPrefix_iff, Finset.notMem_empty, iff_false]
    intro h
    have hz : z ∈ (applyPrefix qs (φ₁.or φ₂)).freeVars :=
      (freeVars_applyPrefix_iff qs (φ₁.or φ₂) z).mpr ⟨by simp [h.1], h.2⟩
    rw [hcl] at hz; exact Finset.notMem_empty z hz
  rcases hsplit with hlt₁ | hlt₂
  · apply hfalse₁
    rw [← hOpt qs φ₁ hcl₁]
    intro ρ
    exact (realizeAllTarget_congr bTarget qs ∅ φ₁ fun z hz => by
      rw [PEFFormula.closed_iff] at hcl₁; simp [hcl₁] at hz).mp hlt₁
  · apply hfalse₂
    rw [← hOpt qs φ₂ hcl₂]
    intro ρ
    exact (realizeAllTarget_congr bTarget qs ∅ φ₂ fun z hz => by
      rw [PEFFormula.closed_iff] at hcl₂; simp [hcl₂] at hz).mp hlt₂

/-- On any relational FO reduct of `(ℕ; E)`, optimality of `∃^E` implies `∧` does not break. -/
theorem not_breaksAnd_of_existsEOptimal {L : Language.{0, 0}} [L.IsRelational] [S : L.Structure ℕ]
    (hRed : IsFOReductOfRandomGraph L) (hOpt : ExistsEOptimal L) :
    ¬ BreaksAnd L ℕ := by
  intro hAnd
  have hDualOr : @BreaksOr L ℕ (@dualStructure L _ ℕ S) :=
    (breaksOr_dual_iff (B := ℕ)).mpr hAnd
  exact @not_breaksOr_of_allTargetOptimal L (@dualStructure L _ ℕ S) true
    (isFOReductOfRandomGraph_dual hRed) (allEOptimal_dual_of_existsEOptimal hOpt) hDualOr

/-- Monotonicity of positive equality-free formulas on the Random Graph `(ℕ; E)`: increasing the
set of edges among the values of free variables preserves truth. -/
private theorem realize_radoGraph_mono :
    ∀ (φ : PEFFormula Language.graph) (ρ₁ ρ₂ : ℕ → ℕ),
      (∀ x ∈ φ.freeVars, ∀ y ∈ φ.freeVars,
        TauCeti.radoGraph.Adj (ρ₁ x) (ρ₁ y) → TauCeti.radoGraph.Adj (ρ₂ x) (ρ₂ y)) →
      @PEFFormula.Realize Language.graph ℕ TauCeti.radoGraph.structure φ ρ₁ →
      @PEFFormula.Realize Language.graph ℕ TauCeti.radoGraph.structure φ ρ₂ := by
  let _ : Language.graph.Structure ℕ := TauCeti.radoGraph.structure
  intro φ
  induction φ with
  | rel r args =>
    intro ρ₁ ρ₂ h h1
    cases r
    have hfv (i : Fin 2) :
        args i ∈ (PEFFormula.rel (Language.adj : Language.graph.Relations 2) args).freeVars := by
      simp
    exact h (args 0) (hfv 0) (args 1) (hfv 1) h1
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro ρ₁ ρ₂ h ⟨h1, h2⟩
    exact ⟨ih₁ ρ₁ ρ₂ (fun x hx y hy => h x (by simp [hx])
        y (by simp [hy])) h1,
      ih₂ ρ₁ ρ₂ (fun x hx y hy => h x (by simp [hx])
        y (by simp [hy])) h2⟩
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro ρ₁ ρ₂ h h12
    rcases h12 with h1 | h2
    · exact Or.inl (ih₁ ρ₁ ρ₂ (fun x hx y hy => h x (by simp [hx])
        y (by simp [hy])) h1)
    · exact Or.inr (ih₂ ρ₁ ρ₂ (fun x hx y hy => h x (by simp [hx])
        y (by simp [hy])) h2)
  | all x φ ih =>
    intro ρ₁ ρ₂ h h1 a₂
    let S := (φ.freeVars.erase x).image ρ₁
    obtain ⟨a₁, _, _, ha₁_nadj⟩ := SimpleGraph.hasExtensionProperty_def.mp
      TauCeti.hasExtensionProperty_radoGraph ∅ S (Finset.disjoint_empty_left S)
    refine ih (Function.update ρ₁ x a₁) (Function.update ρ₂ x a₂) (fun y hy z hz hadj => ?_) (h1 a₁)
    by_cases hyx : y = x <;> by_cases hzx : z = x
    · subst hyx hzx; simp only [Function.update_self] at hadj
      exact False.elim (TauCeti.radoGraph.loopless.irrefl a₁ hadj)
    · subst hyx; simp only [Function.update_self, Function.update_of_ne hzx] at hadj
      exact False.elim (ha₁_nadj (ρ₁ z) (Finset.mem_image.mpr
        ⟨z, Finset.mem_erase.mpr ⟨hzx, hz⟩, rfl⟩) hadj)
    · subst hzx; simp only [Function.update_self, Function.update_of_ne hyx] at hadj
      exact False.elim (ha₁_nadj (ρ₁ y) (Finset.mem_image.mpr
        ⟨y, Finset.mem_erase.mpr ⟨hyx, hy⟩, rfl⟩) ((TauCeti.radoGraph.adj_comm _ _).mp hadj))
    · simp only [Function.update_of_ne hyx, Function.update_of_ne hzx] at hadj ⊢
      exact h y (by simp [hyx, hy])
        z (by simp [hzx, hz]) hadj
  | ex x φ ih =>
    intro ρ₁ ρ₂ h ⟨a₁, ha₁⟩
    let S := (φ.freeVars.erase x).image ρ₂
    obtain ⟨a₂, _, ha₂_adj, _⟩ := SimpleGraph.hasExtensionProperty_def.mp
      TauCeti.hasExtensionProperty_radoGraph S ∅ (Finset.disjoint_empty_right S)
    refine ⟨a₂, ih (Function.update ρ₁ x a₁) (Function.update ρ₂ x a₂)
      (fun y hy z hz hadj => ?_) ha₁⟩
    by_cases hyx : y = x <;> by_cases hzx : z = x
    · subst hyx hzx; simp only [Function.update_self] at hadj
      exact False.elim (TauCeti.radoGraph.loopless.irrefl a₁ hadj)
    · subst hyx; simp only [Function.update_self, Function.update_of_ne hzx]
      exact ha₂_adj (ρ₂ z) (Finset.mem_image.mpr ⟨z, Finset.mem_erase.mpr ⟨hzx, hz⟩, rfl⟩)
    · subst hzx; simp only [Function.update_self, Function.update_of_ne hyx]
      exact (TauCeti.radoGraph.adj_comm _ _).mp
        (ha₂_adj (ρ₂ y) (Finset.mem_image.mpr ⟨y, Finset.mem_erase.mpr ⟨hyx, hy⟩, rfl⟩))
    · simp only [Function.update_of_ne hyx, Function.update_of_ne hzx] at hadj ⊢
      exact h y (by simp [hyx, hy])
        z (by simp [hzx, hz]) hadj

/-- On the pure Random Graph `(ℕ; E)`, the all-`N` strategy `∀^N` is optimal for Universal
(`main.tex:498`). -/
theorem allNOptimal_radoGraph : @AllNOptimal Language.graph TauCeti.radoGraph.structure := by
  let _ : Language.graph.Structure ℕ := TauCeti.radoGraph.structure
  have hstep : ∀ (qs : List (QKind × ℕ)) (playedVars P : Finset ℕ) (φ : PEFFormula Language.graph),
      (applyPrefix qs φ).freeVars ⊆ playedVars →
      ∀ ρ₁ ρ₂ : ℕ → ℕ,
        playedVars.image ρ₁ ⊆ P →
        (∀ x ∈ playedVars, ∀ y ∈ playedVars,
          TauCeti.radoGraph.Adj (ρ₁ x) (ρ₁ y) → TauCeti.radoGraph.Adj (ρ₂ x) (ρ₂ y)) →
        RealizeAllTarget false qs P φ ρ₁ →
        (applyPrefix qs φ).Realize ℕ ρ₂ := by
    intro qs
    induction qs with
    | nil =>
      intro playedVars _ φ hsub ρ₁ ρ₂ _ h h1
      exact realize_radoGraph_mono φ ρ₁ ρ₂ (fun x hx y hy => h x (hsub hx) y (hsub hy)) h1
    | cons q qs ih =>
      rcases q with ⟨qk, x⟩
      intro playedVars P φ hsub ρ₁ ρ₂ hP h h1
      have hsub' : (applyPrefix qs φ).freeVars ⊆ insert x playedVars := fun z hz => by
        by_cases hzx : z = x
        · subst hzx; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hsub (by
            cases qk <;> simp [hzx, hz]))
      have hP' : ∀ a : ℕ, (insert x playedVars).image (Function.update ρ₁ x a) ⊆ insert a P := by
        intro a u hu
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
        by_cases hzx : z = x
        · subst hzx; simp
        · rw [Function.update_of_ne hzx]
          exact Finset.mem_insert_of_mem
            (hP (Finset.mem_image.mpr ⟨z, (Finset.mem_insert.mp hz).resolve_left hzx, rfl⟩))
      cases qk with
      | all =>
        simp only [applyPrefix_cons_all, PEFFormula.realize_all]
        intro a₂
        obtain ⟨a₁, ha₁_not, _, ha₁_nadj⟩ := SimpleGraph.hasExtensionProperty_def.mp
          TauCeti.hasExtensionProperty_radoGraph ∅ P (Finset.disjoint_empty_left P)
        have hguard : ∀ u ∈ P, a₁ ≠ u ∧ (TauCeti.radoGraph.Adj a₁ u ↔ false = true) :=
          fun u hu => ⟨fun heq => ha₁_not (heq ▸ hu),
            iff_of_false (ha₁_nadj u hu) Bool.false_ne_true⟩
        refine ih (insert x playedVars) (insert a₁ P) φ hsub'
          (Function.update ρ₁ x a₁) (Function.update ρ₂ x a₂) (hP' a₁)
          (fun y hy z hz hadj => ?_) (h1 a₁ hguard)
        by_cases hyx : y = x <;> by_cases hzx : z = x
        · subst hyx hzx; simp only [Function.update_self] at hadj
          exact False.elim (TauCeti.radoGraph.loopless.irrefl a₁ hadj)
        · subst hyx; simp only [Function.update_self, Function.update_of_ne hzx] at hadj
          exact False.elim (ha₁_nadj (ρ₁ z) (hP (Finset.mem_image.mpr
            ⟨z, (Finset.mem_insert.mp hz).resolve_left hzx, rfl⟩)) hadj)
        · subst hzx; simp only [Function.update_self, Function.update_of_ne hyx] at hadj
          exact False.elim (ha₁_nadj (ρ₁ y) (hP (Finset.mem_image.mpr
            ⟨y, (Finset.mem_insert.mp hy).resolve_left hyx, rfl⟩))
            ((TauCeti.radoGraph.adj_comm _ _).mp hadj))
        · simp only [Function.update_of_ne hyx, Function.update_of_ne hzx] at hadj ⊢
          exact h y ((Finset.mem_insert.mp hy).resolve_left hyx)
            z ((Finset.mem_insert.mp hz).resolve_left hzx) hadj
      | ex =>
        simp only [applyPrefix_cons_ex, PEFFormula.realize_ex]
        obtain ⟨a₁, ha₁⟩ := h1
        obtain ⟨a₂, _, ha₂_adj, _⟩ := SimpleGraph.hasExtensionProperty_def.mp
          TauCeti.hasExtensionProperty_radoGraph (playedVars.image ρ₂) ∅
          (Finset.disjoint_empty_right _)
        refine ⟨a₂, ih (insert x playedVars) (insert a₁ P) φ hsub'
          (Function.update ρ₁ x a₁) (Function.update ρ₂ x a₂) (hP' a₁)
          (fun y hy z hz hadj => ?_) ha₁⟩
        by_cases hyx : y = x <;> by_cases hzx : z = x
        · subst hyx hzx; simp only [Function.update_self] at hadj
          exact False.elim (TauCeti.radoGraph.loopless.irrefl a₁ hadj)
        · subst hyx; simp only [Function.update_self, Function.update_of_ne hzx]
          exact ha₂_adj (ρ₂ z) (Finset.mem_image.mpr
            ⟨z, (Finset.mem_insert.mp hz).resolve_left hzx, rfl⟩)
        · subst hzx; simp only [Function.update_self, Function.update_of_ne hyx]
          exact (TauCeti.radoGraph.adj_comm _ _).mp
            (ha₂_adj (ρ₂ y) (Finset.mem_image.mpr
              ⟨y, (Finset.mem_insert.mp hy).resolve_left hyx, rfl⟩))
        · simp only [Function.update_of_ne hyx, Function.update_of_ne hzx] at hadj ⊢
          exact h y ((Finset.mem_insert.mp hy).resolve_left hyx)
            z ((Finset.mem_insert.mp hz).resolve_left hzx) hadj
  intro qs φ hcl
  exact ⟨fun hmod ρ => hstep qs ∅ ∅ φ (by rw [PEFFormula.closed_iff] at hcl; simp [hcl]) ρ ρ
      (by simp) (fun _ h => by simp at h) (hmod ρ),
    fun hmod ρ => realizeAllTarget_of_realize false qs ∅ φ ρ (hmod ρ)⟩

/-- On the pure Random Graph `(ℕ; E)`, the exists-`E` strategy `∃^E` is optimal for Existential
(`main.tex:498`). -/
theorem existsEOptimal_radoGraph : @ExistsEOptimal Language.graph TauCeti.radoGraph.structure := by
  let _ : Language.graph.Structure ℕ := TauCeti.radoGraph.structure
  have hstep : ∀ (qs : List (QKind × ℕ)) (playedVars P : Finset ℕ) (φ : PEFFormula Language.graph),
      (applyPrefix qs φ).freeVars ⊆ playedVars →
      ∀ ρ₁ ρ₂ : ℕ → ℕ,
        playedVars.image ρ₂ ⊆ P →
        (∀ x ∈ playedVars, ∀ y ∈ playedVars,
          TauCeti.radoGraph.Adj (ρ₁ x) (ρ₁ y) → TauCeti.radoGraph.Adj (ρ₂ x) (ρ₂ y)) →
        (applyPrefix qs φ).Realize ℕ ρ₁ →
        RealizeExistsE qs P φ ρ₂ := by
    intro qs
    induction qs with
    | nil =>
      intro playedVars _ φ hsub ρ₁ ρ₂ _ h h1
      exact realize_radoGraph_mono φ ρ₁ ρ₂ (fun x hx y hy => h x (hsub hx) y (hsub hy)) h1
    | cons q qs ih =>
      rcases q with ⟨qk, x⟩
      intro playedVars P φ hsub ρ₁ ρ₂ hP h h1
      have hsub' : (applyPrefix qs φ).freeVars ⊆ insert x playedVars := fun z hz => by
        by_cases hzx : z = x
        · subst hzx; exact Finset.mem_insert_self _ _
        · exact Finset.mem_insert_of_mem (hsub (by
            cases qk <;> simp [hzx, hz]))
      have hP' : ∀ a : ℕ, (insert x playedVars).image (Function.update ρ₂ x a) ⊆ insert a P := by
        intro a u hu
        obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hu
        by_cases hzx : z = x
        · subst hzx; simp
        · rw [Function.update_of_ne hzx]
          exact Finset.mem_insert_of_mem
            (hP (Finset.mem_image.mpr ⟨z, (Finset.mem_insert.mp hz).resolve_left hzx, rfl⟩))
      cases qk with
      | all =>
        simp only [realizeExistsE_cons_all]
        intro a₂
        obtain ⟨a₁, _, _, ha₁_nadj⟩ := SimpleGraph.hasExtensionProperty_def.mp
          TauCeti.hasExtensionProperty_radoGraph ∅ (playedVars.image ρ₁)
          (Finset.disjoint_empty_left _)
        refine ih (insert x playedVars) (insert a₂ P) φ hsub'
          (Function.update ρ₁ x a₁) (Function.update ρ₂ x a₂) (hP' a₂)
          (fun y hy z hz hadj => ?_) (h1 a₁)
        by_cases hyx : y = x <;> by_cases hzx : z = x
        · subst hyx hzx; simp only [Function.update_self] at hadj
          exact False.elim (TauCeti.radoGraph.loopless.irrefl a₁ hadj)
        · subst hyx; simp only [Function.update_self, Function.update_of_ne hzx] at hadj
          exact False.elim (ha₁_nadj (ρ₁ z) (Finset.mem_image.mpr
            ⟨z, (Finset.mem_insert.mp hz).resolve_left hzx, rfl⟩) hadj)
        · subst hzx; simp only [Function.update_self, Function.update_of_ne hyx] at hadj
          exact False.elim (ha₁_nadj (ρ₁ y) (Finset.mem_image.mpr
            ⟨y, (Finset.mem_insert.mp hy).resolve_left hyx, rfl⟩)
            ((TauCeti.radoGraph.adj_comm _ _).mp hadj))
        · simp only [Function.update_of_ne hyx, Function.update_of_ne hzx] at hadj ⊢
          exact h y ((Finset.mem_insert.mp hy).resolve_left hyx)
            z ((Finset.mem_insert.mp hz).resolve_left hzx) hadj
      | ex =>
        simp only [realizeExistsE_cons_ex]
        obtain ⟨a₁, ha₁⟩ := h1
        obtain ⟨a₂, _, ha₂_adj, _⟩ := SimpleGraph.hasExtensionProperty_def.mp
          TauCeti.hasExtensionProperty_radoGraph P ∅ (Finset.disjoint_empty_right P)
        refine ⟨a₂, ha₂_adj, ih (insert x playedVars) (insert a₂ P) φ hsub'
          (Function.update ρ₁ x a₁) (Function.update ρ₂ x a₂) (hP' a₂)
          (fun y hy z hz hadj => ?_) ha₁⟩
        by_cases hyx : y = x <;> by_cases hzx : z = x
        · subst hyx hzx; simp only [Function.update_self] at hadj
          exact False.elim (TauCeti.radoGraph.loopless.irrefl a₁ hadj)
        · subst hyx; simp only [Function.update_self, Function.update_of_ne hzx]
          exact ha₂_adj (ρ₂ z) (hP (Finset.mem_image.mpr
            ⟨z, (Finset.mem_insert.mp hz).resolve_left hzx, rfl⟩))
        · subst hzx; simp only [Function.update_self, Function.update_of_ne hyx]
          exact (TauCeti.radoGraph.adj_comm _ _).mp
            (ha₂_adj (ρ₂ y) (hP (Finset.mem_image.mpr
              ⟨y, (Finset.mem_insert.mp hy).resolve_left hyx, rfl⟩)))
        · simp only [Function.update_of_ne hyx, Function.update_of_ne hzx] at hadj ⊢
          exact h y ((Finset.mem_insert.mp hy).resolve_left hyx)
            z ((Finset.mem_insert.mp hz).resolve_left hzx) hadj
  intro qs φ hcl
  exact ⟨fun hmod ρ => realize_of_realizeExistsE qs ∅ φ ρ (hmod ρ),
    fun hmod ρ => hstep qs ∅ ∅ φ (by rw [PEFFormula.closed_iff] at hcl; simp [hcl]) ρ ρ
      (by simp) (fun _ h => by simp at h) (hmod ρ)⟩

/-- Model-checking positive equality-free logic on the pure Random Graph `(ℕ; E)` is in `L`
(`main.tex:498`). -/
theorem mem_L_MC_radoGraph :
    @MC Language.graph ℕ TauCeti.radoGraph.structure ∈
      Cslib.Complexity.L (encPEFSentence graphVocab) := by
  let _ : Language.graph.Structure ℕ := TauCeti.radoGraph.structure
  have hRed : IsFOReductOfRandomGraph Language.graph := by
    intro k r
    cases r
    refine ⟨Language.adj.boundedFormula₂ (Term.var (Sum.inl 0)) (Term.var (Sum.inl 1)), fun x => ?_⟩
    have hx : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
    change Structure.RelMap Language.adj x ↔ Structure.RelMap Language.adj ![x 0, x 1]
    rw [← hx]
  have hNotAnd : ¬ BreaksAnd Language.graph ℕ :=
    not_breaksAnd_of_existsEOptimal hRed existsEOptimal_radoGraph
  have hNotOr : ¬ BreaksOr Language.graph ℕ :=
    not_breaksOr_of_allTargetOptimal false hRed allNOptimal_radoGraph
  exact mem_L_MC_of_not_breaksAnd_not_breaksOr graphVocab hNotAnd hNotOr

end RandomGraphTetrachotomy

/-! ### Final Remarks: Ramsey reduct `(ℕ; S_ℓ)` and absence of `∀∃`-she (`main.tex:518-524`) -/

section FinalRemarks

/-- Single `ℓ`-ary relation symbol `S_ℓ` for the Ramsey reduct (`main.tex:518-522`). -/
inductive RamseyRel (ℓ : ℕ) : ℕ → Type
  | sym : RamseyRel ℓ ℓ

/-- Relational signature with the single `ℓ`-ary relation symbol `S_ℓ`. -/
@[expose] def ramseyLang (ℓ : ℕ) : Language.{0, 0} where
  Functions _ := Empty
  Relations := RamseyRel ℓ

/-- `ramseyLang ℓ` is purely relational. -/
instance instIsRelationalRamseyLang (ℓ : ℕ) : (ramseyLang ℓ).IsRelational :=
  fun _ => inferInstanceAs (IsEmpty Empty)

/-- The Ramsey reduct `(ℕ; S_ℓ)` of the Random Graph (`main.tex:518-519`): `S_ℓ(a₁, ..., a_ℓ)`
holds iff the tuple is non-injective or induces a monochromatic `ℓ`-clique (in `E` or in `N`). -/
@[instance_reducible, expose] def ramseyStruct (ℓ : ℕ) : (ramseyLang ℓ).Structure ℕ where
  RelMap {k} r a :=
    match k, r with
    | _, .sym =>
      ¬ Function.Injective a ∨
        (∀ i j : Fin ℓ, i ≠ j → TauCeti.radoGraph.Adj (a i) (a j)) ∨
        (∀ i j : Fin ℓ, i ≠ j → ¬ TauCeti.radoGraph.Adj (a i) (a j))

/-- The complement of the Rado graph also satisfies the extension property. -/
theorem hasExtensionProperty_radoGraph_compl : TauCeti.radoGraphᶜ.HasExtensionProperty := by
  rw [SimpleGraph.hasExtensionProperty_def]
  intro s t hst
  obtain ⟨z, hz_notS, hzT, hzS⟩ := SimpleGraph.hasExtensionProperty_def.mp
    TauCeti.hasExtensionProperty_radoGraph t s hst.symm
  have hz_notT : z ∉ t := fun hzt => TauCeti.radoGraph.loopless.irrefl z (hzT z hzt)
  refine ⟨z, hz_notT, fun u hu => ?_, fun w hw => ?_⟩
  · exact (SimpleGraph.compl_adj _ _ _).mpr ⟨fun h => hz_notS (h ▸ hu), hzS u hu⟩
  · intro h
    exact ((SimpleGraph.compl_adj _ _ _).mp h).2 (hzT w hw)

/-- **Final Remark (1)** (`main.tex:518-520`): the edge relation `E` of the Random Graph is NOT
first-order definable in `(ℕ; S_ℓ)`, because any isomorphism `(ℕ; E)ᶜ ≃g (ℕ; E)` is an automorphism
of `(ℕ; S_ℓ)` that flips edges to non-edges. -/
theorem not_foDefinable_adj_in_ramseyStruct (ℓ : ℕ) :
    ¬ ∃ φ : (ramseyLang ℓ).Formula (Fin 2), ∀ a : Fin 2 → ℕ,
      TauCeti.radoGraph.Adj (a 0) (a 1) ↔
        @Formula.Realize (ramseyLang ℓ) ℕ (ramseyStruct ℓ) _ φ a := by
  let _ : (ramseyLang ℓ).Structure ℕ := ramseyStruct ℓ
  rintro ⟨φ, hφ⟩
  obtain ⟨σ⟩ := TauCeti.nonempty_iso_radoGraph_iff.mpr hasExtensionProperty_radoGraph_compl
  have hσ_adj : ∀ x y : ℕ,
      TauCeti.radoGraph.Adj (σ x) (σ y) ↔ x ≠ y ∧ ¬ TauCeti.radoGraph.Adj x y := fun x y => by
    rw [σ.map_rel_iff, SimpleGraph.compl_adj]
  let e : ℕ ≃[ramseyLang ℓ] ℕ :=
    { toEquiv := σ.toEquiv
      map_fun' := fun f _ => Empty.elim f
      map_rel' := by
        rintro k r a
        cases r
        change (¬ Function.Injective (σ ∘ a) ∨
            (∀ i j : Fin ℓ, i ≠ j → TauCeti.radoGraph.Adj (σ (a i)) (σ (a j))) ∨
            (∀ i j : Fin ℓ, i ≠ j → ¬ TauCeti.radoGraph.Adj (σ (a i)) (σ (a j)))) ↔
          (¬ Function.Injective a ∨
            (∀ i j : Fin ℓ, i ≠ j → TauCeti.radoGraph.Adj (a i) (a j)) ∨
            (∀ i j : Fin ℓ, i ≠ j → ¬ TauCeti.radoGraph.Adj (a i) (a j)))
        have hinj : Function.Injective (σ ∘ a) ↔ Function.Injective a :=
          ⟨fun h i j hij => h (congrArg σ hij), fun h => σ.injective.comp h⟩
        by_cases ha : Function.Injective a
        · have ha' : Function.Injective (σ ∘ a) := hinj.mpr ha
          simp only [ha, ha', not_true_eq_false, false_or]
          constructor
          · rintro (hcl | hind)
            · right; intro i j hij
              exact ((hσ_adj (a i) (a j)).mp (hcl i j hij)).2
            · left; intro i j hij
              by_contra hna
              exact hind i j hij ((hσ_adj (a i) (a j)).mpr ⟨fun h => hij (ha h), hna⟩)
          · rintro (hcl | hind)
            · right; intro i j hij hadj
              exact ((hσ_adj (a i) (a j)).mp hadj).2 (hcl i j hij)
            · left; intro i j hij
              exact (hσ_adj (a i) (a j)).mpr ⟨fun h => hij (ha h), hind i j hij⟩
        · have ha' : ¬ Function.Injective (σ ∘ a) := fun h => ha (hinj.mp h)
          simp [ha, ha'] }
  -- Pick any edge `(u, 0)` in `TauCeti.radoGraph` via the extension property.
  obtain ⟨u, _, hu0, _⟩ := SimpleGraph.hasExtensionProperty_def.mp
    TauCeti.hasExtensionProperty_radoGraph {0} ∅ (Finset.disjoint_empty_right _)
  have hedge : TauCeti.radoGraph.Adj u 0 := hu0 0 (Finset.mem_singleton_self 0)
  have h1 : φ.Realize ![u, 0] := (hφ ![u, 0]).mp hedge
  have h2 : φ.Realize (σ ∘ (![u, 0] : Fin 2 → ℕ)) :=
    (StrongHomClass.realize_formula e φ).mpr h1
  have h3 : TauCeti.radoGraph.Adj (σ u) (σ 0) := (hφ (σ ∘ ![u, 0])).mpr h2
  exact ((hσ_adj u 0).mp h3).2 hedge

/-- **Final Remark (2)** (`main.tex:521-522`): for every `ℓ ≥ 3`, `∨` breaks on `(ℕ; S_ℓ)` via
Ramsey's theorem (`SimpleGraph.exists_isNClique_or_isNIndepSet`) and `lem:little-temp-1`. -/
theorem breaksOr_ramseyStruct {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    @BreaksOr (ramseyLang ℓ) ℕ (ramseyStruct ℓ) := by
  classical
  let _ : (ramseyLang ℓ).Structure ℕ := ramseyStruct ℓ
  let N := SimpleGraph.ramseyNumber ℓ ℓ
  have hℓ_le_N : ℓ ≤ N := by
    have hlt : Fintype.card (Fin (ℓ - 1)) < N := by
      rw [SimpleGraph.card_lt_ramseyNumber_iff]
      refine ⟨⊥, fun s hs => ?_, fun s hs => ?_⟩
      · have hcard := s.card_le_univ
        rw [hs.2, Fintype.card_fin] at hcard; omega
      · have hcard := s.card_le_univ
        rw [hs.2, Fintype.card_fin] at hcard; omega
    rw [Fintype.card_fin] at hlt; omega
  let atomOf (e : Fin ℓ ↪ Fin N) : PEFFormula (ramseyLang ℓ) :=
    .rel (k := ℓ) (RamseyRel.sym : (ramseyLang ℓ).Relations ℓ) (fun i => (e i).1)
  let e₀ : Fin ℓ ↪ Fin N := Fin.castLEEmb hℓ_le_N
  let embs : List (Fin ℓ ↪ Fin N) := (Finset.univ : Finset (Fin ℓ ↪ Fin N)).toList
  let Φ : PEFFormula (ramseyLang ℓ) := pefBigOr (atomOf e₀) (embs.map atomOf)
  let vs : List ℕ := List.range N
  have hclΦ : (applyPrefix (vs.map (.all, ·)) Φ).Closed := by
    rw [closed_applyPrefix_iff']
    intro z hz
    rw [mem_freeVars_pefBigOr] at hz
    have hatomFV (e : Fin ℓ ↪ Fin N) :
        (atomOf e).freeVars = Finset.univ.image (fun i => (e i).1) :=
      PEFFormula.freeVars_rel (L := ramseyLang ℓ) _ _
    have hzN : z < N := by
      rcases hz with h0 | ⟨χ, hχ, hzχ⟩
      · rw [hatomFV, Finset.mem_image] at h0
        obtain ⟨i, _, rfl⟩ := h0; exact (e₀ i).2
      · rw [List.mem_map] at hχ; obtain ⟨e, _, rfl⟩ := hχ
        rw [hatomFV, Finset.mem_image] at hzχ
        obtain ⟨i, _, rfl⟩ := hzχ; exact (e i).2
    exact ⟨(.all, z), List.mem_map.mpr ⟨z, List.mem_range.mpr hzN, rfl⟩, rfl⟩
  have htrueΦ : (applyPrefix (vs.map (.all, ·)) Φ).Models ℕ := by
    intro ρ
    have hall_list : ∀ (l : List ℕ) (ρ' : ℕ → ℕ),
        l.Nodup → (∀ f : ℕ → ℕ, (∀ z, z ∉ l → f z = ρ' z) → Φ.Realize ℕ f) →
        (applyPrefix (l.map (.all, ·)) Φ).Realize ℕ ρ' := by
      intro l
      induction l with
      | nil => intro ρ' _ h; exact h ρ' fun _ _ => rfl
      | cons v l ihL =>
        intro ρ' hnd h
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, applyPrefix_cons_all, PEFFormula.realize_all]
        intro a
        refine ihL _ hnd.2 fun f hf => h f fun z hz => ?_
        rw [List.mem_cons, not_or] at hz
        rw [hf z hz.2, Function.update_of_ne hz.1]
    refine hall_list vs ρ List.nodup_range fun f _ => ?_
    rw [realize_pefBigOr]
    let a : Fin N → ℕ := fun i => f i.1
    by_cases hinj : Function.Injective a
    · -- Injective `a`: apply Ramsey's theorem to the induced graph on `Fin N`!
      let G : SimpleGraph (Fin N) := TauCeti.radoGraph.comap a
      have hram : (∃ s, G.IsNClique ℓ s) ∨ (∃ s, G.IsNIndepSet ℓ s) :=
        SimpleGraph.exists_isNClique_or_isNIndepSet G (by rw [Fintype.card_fin])
      rcases hram with ⟨s, hs⟩ | ⟨s, hs⟩
      · let eqv : Fin ℓ ≃ s := (s.equivFinOfCardEq hs.2).symm
        let e : Fin ℓ ↪ Fin N := eqv.toEmbedding.trans (Function.Embedding.subtype _)
        refine Or.inr ⟨atomOf e,
          List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_univ e), rfl⟩, ?_⟩
        refine Or.inr (Or.inl fun i j hij => ?_)
        have hne : e i ≠ e j := fun h => hij (e.injective h)
        exact hs.1 (eqv i).2 (eqv j).2 hne
      · let eqv : Fin ℓ ≃ s := (s.equivFinOfCardEq hs.2).symm
        let e : Fin ℓ ↪ Fin N := eqv.toEmbedding.trans (Function.Embedding.subtype _)
        refine Or.inr ⟨atomOf e,
          List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_univ e), rfl⟩, ?_⟩
        refine Or.inr (Or.inr fun i j hij => ?_)
        have hne : e i ≠ e j := fun h => hij (e.injective h)
        exact hs.1 (eqv i).2 (eqv j).2 hne
    · -- Non-injective `a`: extend a colliding pair `{i, j}` to an `ℓ`-element subset of `Fin N`!
      unfold Function.Injective at hinj
      push Not at hinj
      obtain ⟨i, j, haij, hij⟩ := hinj
      let rest : Finset (Fin N) := Finset.univ \ {i, j}
      have hrest_card : ℓ - 2 ≤ rest.card := by
        have hpair : ({i, j} : Finset (Fin N)).card = 2 := Finset.card_pair hij
        have hdiff := Finset.card_sdiff (s := ({i, j} : Finset (Fin N))) (t := Finset.univ)
        rw [Finset.inter_univ, Finset.card_fin, hpair] at hdiff
        dsimp only [rest]
        omega
      obtain ⟨t, ht_sub, ht_card⟩ := Finset.exists_subset_card_eq hrest_card
      let s : Finset (Fin N) := insert i (insert j t)
      have hi_not : i ∉ insert j t := by
        rw [Finset.mem_insert, not_or]
        refine ⟨hij, fun hit => ?_⟩
        have := (Finset.mem_sdiff.mp (ht_sub hit)).2
        simp at this
      have hj_not : j ∉ t := fun hjt => by
        have := (Finset.mem_sdiff.mp (ht_sub hjt)).2
        simp at this
      have hs_card : s.card = ℓ := by
        rw [Finset.card_insert_of_notMem hi_not, Finset.card_insert_of_notMem hj_not, ht_card]
        omega
      let eqv : Fin ℓ ≃ s := (s.equivFinOfCardEq hs_card).symm
      let e : Fin ℓ ↪ Fin N := eqv.toEmbedding.trans (Function.Embedding.subtype _)
      refine Or.inr ⟨atomOf e,
        List.mem_map.mpr ⟨e, Finset.mem_toList.mpr (Finset.mem_univ e), rfl⟩, ?_⟩
      refine Or.inl fun hinj_e => ?_
      let u := eqv.symm ⟨i, Finset.mem_insert_self _ _⟩
      let w := eqv.symm ⟨j, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩
      have heu : e u = i := by simp [e, u]
      have hew : e w = j := by simp [e, w]
      have huw : u = w := hinj_e (by change f (e u).1 = f (e w).1; rw [heu, hew]; exact haij)
      exact hij (heu.symm.trans ((congrArg e huw).trans hew))
  have hfalse_each : ∀ χ ∈ atomOf e₀ :: embs.map atomOf,
      ¬ (applyPrefix (vs.map (.all, ·)) χ).Models ℕ := by
    -- Build the `ℓ`-vertex graph with a single edge `{0, 1}` (neither clique nor indep set!).
    let H : SimpleGraph (Fin ℓ) :=
      { Adj := fun u v => (u.1 = 0 ∧ v.1 = 1) ∨ (u.1 = 1 ∧ v.1 = 0)
        symm := ⟨by
          rintro u v (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [exact Or.inr ⟨h2, h1⟩; exact Or.inl ⟨h2, h1⟩]⟩
        loopless := ⟨by rintro u (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> omega⟩ }
    obtain ⟨g, hginj, hgadj⟩ := exists_radoGraph_embedding_fin H
    have hreal_all : ∀ (l : List ℕ) (θ : PEFFormula (ramseyLang ℓ)) (ρ : ℕ → ℕ),
        l.Nodup → (applyPrefix (l.map (.all, ·)) θ).Realize ℕ ρ →
        ∀ f : ℕ → ℕ, (∀ z, z ∉ l → f z = ρ z) → θ.Realize ℕ f := by
      intro l
      induction l with
      | nil =>
        intro θ ρ _ h f hf
        have : f = ρ := funext fun z => hf z (by simp)
        rwa [this]
      | cons v l ihL =>
        intro θ ρ hnd h f hf
        rw [List.nodup_cons] at hnd
        simp only [List.map_cons, applyPrefix_cons_all, PEFFormula.realize_all] at h
        refine ihL θ (Function.update ρ v (f v)) hnd.2 (h (f v)) f fun z hz => ?_
        by_cases hzv : z = v
        · subst hzv; simp
        · rw [Function.update_of_ne hzv, hf z (by simp [hzv, hz])]
    have hfalse_e : ∀ e : Fin ℓ ↪ Fin N,
        ¬ (applyPrefix (vs.map (.all, ·)) (atomOf e)).Models ℕ := by
      intro e hmod
      let f : ℕ → ℕ := fun z =>
        if h : ∃ u : Fin ℓ, (e u).1 = z then g (Classical.choose h) else 0
      have h1 := hreal_all vs (atomOf e) (fun _ => 0) List.nodup_range (hmod (fun _ => 0)) f
        fun z hz => by
          have hzge : ¬ z < N := fun h => hz (List.mem_range.mpr h)
          have hnex : ¬ ∃ u : Fin ℓ, (e u).1 = z := fun ⟨u, hu⟩ => hzge (hu ▸ (e u).2)
          simp only [f, hnex, ↓reduceDIte]
      have hfe : (fun u : Fin ℓ => f (e u).1) = g := funext fun u => by
        have hex : ∃ u' : Fin ℓ, (e u').1 = (e u).1 := ⟨u, rfl⟩
        simp only [f, hex, ↓reduceDIte]
        have hu' : Classical.choose hex = u := e.injective (Fin.ext (Classical.choose_spec hex))
        rw [hu']
      have hfe_pt : ∀ u : Fin ℓ, f (e u).1 = g u := fun u => congrFun hfe u
      change (¬ Function.Injective (fun u => f (e u).1) ∨
        (∀ i j : Fin ℓ, i ≠ j → TauCeti.radoGraph.Adj (f (e i).1) (f (e j).1)) ∨
        (∀ i j : Fin ℓ, i ≠ j → ¬ TauCeti.radoGraph.Adj (f (e i).1) (f (e j).1))) at h1
      rw [hfe] at h1
      simp_rw [hfe_pt] at h1
      rcases h1 with hninj | hcl | hind
      · exact hninj hginj
      · have h02 : (⟨0, by omega⟩ : Fin ℓ) ≠ ⟨2, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        have hadj := (hgadj ⟨0, by omega⟩ ⟨2, by omega⟩).mp (hcl _ _ h02)
        rcases hadj with ⟨_, h⟩ | ⟨h, _⟩ <;> simp at h
      · have h01 : (⟨0, by omega⟩ : Fin ℓ) ≠ ⟨1, by omega⟩ := fun h => by
          have := congrArg Fin.val h; dsimp at this; omega
        exact hind _ _ h01 ((hgadj ⟨0, by omega⟩ ⟨1, by omega⟩).mpr (Or.inl ⟨rfl, rfl⟩))
    intro χ hχ
    rcases List.mem_cons.mp hχ with rfl | hmem
    · exact hfalse_e e₀
    · rw [List.mem_map] at hmem; obtain ⟨e, _, rfl⟩ := hmem; exact hfalse_e e
  exact breaksOr_of_forall_disj_false_each vs (atomOf e₀) (embs.map atomOf) hclΦ htrueΦ hfalse_each

/-- A **surjective hyper-operation (shop)** `f : B → Set B` (`main.tex:524`): every input has at
least one image and every element lies in the image of at least one input. -/
@[expose] def IsShop {B : Type*} (f : B → Set B) : Prop :=
  (∀ x : B, ∃ y : B, y ∈ f x) ∧ (∀ y : B, ∃ x : B, y ∈ f x)

/-- A **surjective hyper-endomorphism (she)** of a graph `G` (`main.tex:524`): a shop `f` such that
every edge `(x, y)` maps every pair `(x', y') ∈ f x × f y` to an edge. -/
@[expose] def IsSurjectiveHyperEndo {B : Type*} (G : SimpleGraph B) (f : B → Set B) : Prop :=
  IsShop f ∧ ∀ x y : B, G.Adj x y → ∀ x' ∈ f x, ∀ y' ∈ f y, G.Adj x' y'

/-- A **$\forall\exists$-shop** `f : B → Set B` (`main.tex:524`): some element maps to all of `B`
and some element lies in every image `f x`. -/
@[expose] def IsForallExistsShop {B : Type*} (f : B → Set B) : Prop :=
  (∃ x : B, ∀ y : B, y ∈ f x) ∧ (∃ y : B, ∀ x : B, y ∈ f x)

/-- A **$\forall\exists$-she** of a graph `G` (`main.tex:524`). -/
@[expose] def IsForallExistsShe {B : Type*} (G : SimpleGraph B) (f : B → Set B) : Prop :=
  IsSurjectiveHyperEndo G f ∧ IsForallExistsShop f

/-- **Final Remark (3)** (`main.tex:524`): the Random Graph `(ℕ; E)` does NOT admit any
`∀∃`-surjective hyper-endomorphism (`∀∃`-she), even though `MC(ℕ; E) ∈ L`. -/
theorem not_exists_forallExistsShe_radoGraph :
    ¬ ∃ f : ℕ → Set ℕ, IsForallExistsShe TauCeti.radoGraph f := by
  rintro ⟨f, ⟨_, hpres⟩, ⟨_, y', hy'⟩⟩
  obtain ⟨u, _, hu0, _⟩ := SimpleGraph.hasExtensionProperty_def.mp
    TauCeti.hasExtensionProperty_radoGraph {0} ∅ (Finset.disjoint_empty_right _)
  have hedge : TauCeti.radoGraph.Adj u 0 := hu0 0 (Finset.mem_singleton_self 0)
  have hloop : TauCeti.radoGraph.Adj y' y' := hpres u 0 hedge y' (hy' u) y' (hy' 0)
  exact TauCeti.radoGraph.loopless.irrefl y' hloop

end FinalRemarks

end Papers.arxiv_2408_13840
