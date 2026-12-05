module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tyler Besselman, Mika Göös, Siyao Guo,
   Gilbert Maystre, Weiqiang Yuan, "Direct Sums for Parity Decision Trees", arXiv:2412.06552,
   https://arxiv.org/abs/2412.06552. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2412_06552.CompressionGeneralAlg
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# General Product-Distribution Compression Core (`Algorithm 5`)

Formalization of `Algorithm 5` (`algorithm:convert_general_distribution`), its outer-loop-capped
variant used for `theorem:main_technical`, the idealized step bound `K(T, x, ρ) ≤ q(T_ρ, x) + 1`,
and the core depth, pointwise error, and expected capped-query bounds from Section 6.2 and
Appendix A.2 of `arXiv:2412.06552`.

## Main definitions

* `convertGeneralDistAux`: `Algorithm 5` (`algorithm:convert_general_distribution`) with
  configurable outer-loop iteration budget `budget` and `FFO` subroutine family `ffo`.
* `ffoTree`: canonical `α`-error randomized parity tree family for `FFO_m` (`m ≤ n`) derived from
  `amplification_trick`.

## Main results

* `idealGeneralSteps_le_pruneWithFixing_add_one`: `K(T, x, ρ) ≤ q(T_ρ, x) + 1`.
* `depth_convertGeneralDistAux_le`: worst-case depth `≤ budget * (d_ffo + 1)`.
* `pointwiseErr_convertGeneralDistAux_le`: unified pointwise error bound for both full-budget and
  capped-budget `Algorithm 5`.
* `expectCappedQueries_convertGeneralDistAux_le`: expected capped-query bound coupled to `K`.
-/

public section

namespace Papers.arxiv_2412_06552

open scoped BigOperators ENNReal NNReal
open Cslib.Probability

section GeneralCompressionCore

variable {ι β : Type*} [Fintype ι]

/-! ### Idealized Outer-Loop Step Bound `K(T, x, ρ) ≤ q(T_ρ, x) + 1` -/

private theorem finrank_span_maskByFixing_eq_coordRank (ρ : PartialFixing ι)
    (Q : Set (ι → ZMod 2)) :
    Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (maskByFixing ρ '' Q)) =
      coordRank (Finset.univ.filter fun j : ι => ρ j = .star) (Submodule.span (ZMod 2) Q) := by
  classical
  have hlin : maskByFixingLinear ρ =
      restrictCoords (Finset.univ.filter fun j : ι => ρ j = .star) := by
    ext a j
    simp [maskByFixingLinear_apply, maskByFixing_apply, restrictCoords_apply]
  rw [coordRank_eq_finrank, ← hlin, Submodule.map_span]
  rfl

private theorem idealGeneralStepsAux_le_fuel (fuel : ℕ) (T : ParityTree ι β)
    (M : Submodule (ZMod 2) (ι → ZMod 2)) (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
    (p : PartialView ι) (x : ι → ZMod 2) (ρ : PartialFixing ι) :
    idealGeneralStepsAux fuel T M A p x ρ ≤ fuel := by
  classical
  induction fuel generalizing T M A p with
  | zero => simp [idealGeneralStepsAux_zero]
  | succ f ih =>
    simp only [idealGeneralStepsAux_succ]
    split_ifs
    · exact Nat.zero_le _
    · cases firstStarEntry ρ (buildList T M A p).1 with
      | none => dsimp only [Option.elim]; omega
      | some e =>
        dsimp only [Option.elim]
        have := ih (if dotProduct e.query x = 0 then e.child₀ else e.child₁)
          (e.spanBefore ⊔ Submodule.span (ZMod 2) {e.query})
          (e.spaceBefore ⊓ ParityTree.parityHyperplane e.query
            (if dotProduct e.query x = 0 then 0 else 1))
          e.viewAfterStar
        omega

/-- The idealized step counter never exceeds `Fintype.card ι + 1`. -/
theorem idealGeneralSteps_le_card_add_one (T : ParityTree ι β) (x : ι → ZMod 2)
    (ρ : PartialFixing ι) :
    idealGeneralSteps T x ρ ≤ Fintype.card ι + 1 :=
  idealGeneralStepsAux_le_fuel _ _ _ _ _ _ _

private theorem viewUnknown_afterStar_card_lt [DecidableEq ι] {J : List (BuildEntry ι β)}
    {p : PartialView ι} {r : ℕ} (hr : r < J.length) (hunk : ∀ e ∈ J, p e.coord = .unknown)
    (hv : ∀ k : ι, (J[r]'hr).viewAfterStar k =
      if k = (J[r]'hr).coord then TriState.star
      else if k ∈ (J.take r).map (·.coord) then TriState.zero
      else p k) :
    (viewUnknown (J[r]'hr).viewAfterStar).card < (viewUnknown p).card := by
  classical
  have hss : viewUnknown (J[r]'hr).viewAfterStar ⊂ viewUnknown p := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun k hk => ?_, fun heq => ?_⟩
    · have hu := (Finset.mem_filter.mp hk).2
      rw [hv k] at hu
      by_cases h1 : k = (J[r]'hr).coord
      · simp only [h1, ↓reduceIte] at hu; exact TriState.noConfusion hu
      · by_cases h2 : k ∈ (J.take r).map (·.coord)
        · simp only [h1, h2, ↓reduceIte] at hu; exact TriState.noConfusion hu
        · simp only [h1, h2, ↓reduceIte] at hu
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
    · have hm : (J[r]'hr).coord ∈ viewUnknown p :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunk _ (List.getElem_mem hr)⟩
      rw [← heq] at hm
      have hu := (Finset.mem_filter.mp hm).2
      simp only [hv (J[r]'hr).coord, ↓reduceIte] at hu
      exact TriState.noConfusion hu
  exact Finset.card_lt_card hss

private theorem entry_child_hyperplane {e : BuildEntry ι β} {x : ι → ZMod 2}
    (hx_sp : x ∈ e.spaceBefore) (hdir_e : e.spaceBefore.direction = orthSub e.spanBefore) :
    x ∈ ParityTree.parityHyperplane e.query (if dotProduct e.query x = 0 then 0 else 1) ∧
    (e.spaceBefore ⊓ ParityTree.parityHyperplane e.query
      (if dotProduct e.query x = 0 then 0 else 1)).direction =
      orthSub (e.spanBefore ⊔ Submodule.span (ZMod 2) {e.query}) := by
  have hb_if : (if dotProduct e.query x = 0 then (0 : ZMod 2) else 1) =
      dotProduct e.query x := by
    rcases zmod2_eq_zero_or_one (dotProduct e.query x) with h | h <;> simp [h]
  have hxH : x ∈ ParityTree.parityHyperplane e.query
      (if dotProduct e.query x = 0 then 0 else 1) :=
    (ParityTree.mem_parityHyperplane _ _ _).mpr hb_if.symm
  exact ⟨hxH, by
    rw [AffineSubspace.direction_inf_of_mem hx_sp hxH, hdir_e,
      direction_parityHyperplane hxH, ← orthSub_sup]⟩

private theorem idealGeneralStepsAux_eq_of_lt (fuel₁ fuel₂ : ℕ) (T : ParityTree ι β)
    (M : Submodule (ZMod 2) (ι → ZMod 2)) (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
    (p : PartialView ι) (x : ι → ZMod 2) (ρ : PartialFixing ι)
    (hinv : RankInvariant M p) (hdir : A.direction = orthSub M)
    (hxA : x ∈ A) (hxz : ∀ j ∈ viewZero p, x j = 0)
    (hcomp : ∀ j ∈ viewUnknown p, x j = 1 → ρ j = .star)
    (hf₁ : (viewUnknown p).card < fuel₁) (hf₂ : (viewUnknown p).card < fuel₂) :
    idealGeneralStepsAux fuel₁ T M A p x ρ = idealGeneralStepsAux fuel₂ T M A p x ρ := by
  classical
  induction fuel₁ generalizing fuel₂ T M A p with
  | zero => omega
  | succ f₁ ih =>
    cases fuel₂ with
    | zero => omega
    | succ f₂ =>
      simp only [idealGeneralStepsAux_succ]
      set J := (buildList T M A p).1
      split_ifs with hJ
      · rfl
      · cases hfs : firstStarEntry ρ J with
        | none => rfl
        | some e =>
          obtain ⟨hnd, hunk, hentry, hx_spec⟩ := buildList_spec T M A p hinv hdir ⟨x, hxA, hxz⟩
          obtain ⟨r, hr, hget, _, hpre_ρ⟩ := (firstStarEntry_some_iff ρ J hnd e).mp hfs
          obtain ⟨hinv_e, hdir_e, hv_e⟩ := hentry r hr
          have hpre_x : ∀ s (hs : s < r), x (J[s]'(lt_trans hs hr)).coord = 0 := fun s hs => by
            by_contra hx0
            have hx1 : x (J[s]'(lt_trans hs hr)).coord = 1 :=
              (zmod2_eq_zero_or_one _).resolve_left hx0
            have hu : (J[s]'(lt_trans hs hr)).coord ∈ viewUnknown p :=
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunk _ (List.getElem_mem (lt_trans hs hr))⟩
            have hρs := hcomp _ hu hx1
            rw [hpre_ρ s hs] at hρs
            exact FixingVal.noConfusion hρs
          obtain ⟨hx_sp, hxz_e, _, _⟩ := (hx_spec x hxA hxz).1 r hr hpre_x
          have hu_lt := viewUnknown_afterStar_card_lt hr hunk hv_e
          rw [hget] at hinv_e hdir_e hv_e hx_sp hxz_e hu_lt
          obtain ⟨hxH, hdir_b⟩ := entry_child_hyperplane hx_sp hdir_e
          have hcomp_e : ∀ j ∈ viewUnknown e.viewAfterStar, x j = 1 → ρ j = .star := fun j hj => by
            have hu' := (Finset.mem_filter.mp hj).2
            rw [hv_e j] at hu'
            by_cases h1 : j = e.coord
            · simp only [h1, ↓reduceIte] at hu'; exact TriState.noConfusion hu'
            · by_cases h2 : j ∈ ((buildList T M A p).1.take r).map (·.coord)
              · simp only [h1, h2, ↓reduceIte] at hu'; exact TriState.noConfusion hu'
              · simp only [h1, h2, ↓reduceIte] at hu'
                exact hcomp j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩)
          dsimp only [Option.elim]
          congr 1
          exact ih f₂ _ _ _ e.viewAfterStar hinv_e hdir_b ⟨hx_sp, hxH⟩ hxz_e hcomp_e
            (by omega) (by omega)

private theorem idealGeneralStepsAux_add_star_le (fuel : ℕ) (T : ParityTree ι β)
    (M : Submodule (ZMod 2) (ι → ZMod 2)) (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
    (p : PartialView ι) (x : ι → ZMod 2) (ρ : PartialFixing ι)
    (hinv : RankInvariant M p) (hdir : A.direction = orthSub M)
    (hxA : x ∈ A) (hxz : ∀ j ∈ viewZero p, x j = 0)
    (hcons : FixingConsistent ρ p)
    (hcomp : ∀ j ∈ viewUnknown p, x j = 1 → ρ j = .star)
    (hf : (viewUnknown p).card < fuel) :
    idealGeneralStepsAux fuel T M A p x ρ + (viewStar p).card ≤
      coordRank (Finset.univ.filter fun j : ι => ρ j = .star)
        (M ⊔ Submodule.span (ZMod 2) (pathQuerySet T x)) + 1 := by
  classical
  induction fuel generalizing T M A p with
  | zero => omega
  | succ f ih =>
    have hstar_le : (viewStar p).card ≤
        coordRank (Finset.univ.filter fun j : ι => ρ j = .star)
          (M ⊔ Submodule.span (ZMod 2) (pathQuerySet T x)) := by
      have hsub : viewStar p ⊆ Finset.univ.filter fun j : ι => ρ j = .star := fun j hj =>
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hcons j).2 (Finset.mem_filter.mp hj).2⟩
      calc
        (viewStar p).card = coordRank (viewStar p) M := hinv.2.symm
        _ ≤ coordRank (Finset.univ.filter fun j : ι => ρ j = .star) M := coordRank_mono_set hsub M
        _ ≤ coordRank (Finset.univ.filter fun j : ι => ρ j = .star)
              (M ⊔ Submodule.span (ZMod 2) (pathQuerySet T x)) :=
            coordRank_mono_sub le_sup_left
    simp only [idealGeneralStepsAux_succ]
    set J := (buildList T M A p).1
    split_ifs with hJ
    · omega
    · cases hfs : firstStarEntry ρ J with
      | none => dsimp only [Option.elim]; omega
      | some e =>
        obtain ⟨hnd, hunk, hentry, hx_spec⟩ := buildList_spec T M A p hinv hdir ⟨x, hxA, hxz⟩
        obtain ⟨r, hr, hget, hρe, hpre_ρ⟩ := (firstStarEntry_some_iff ρ J hnd e).mp hfs
        obtain ⟨hinv_e, hdir_e, hv_e⟩ := hentry r hr
        have hpre_x : ∀ s (hs : s < r), x (J[s]'(lt_trans hs hr)).coord = 0 := fun s hs => by
          by_contra hx0
          have hx1 : x (J[s]'(lt_trans hs hr)).coord = 1 :=
            (zmod2_eq_zero_or_one _).resolve_left hx0
          have hu : (J[s]'(lt_trans hs hr)).coord ∈ viewUnknown p :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunk _ (List.getElem_mem (lt_trans hs hr))⟩
          have hρs := hcomp _ hu hx1
          rw [hpre_ρ s hs] at hρs
          exact FixingVal.noConfusion hρs
        obtain ⟨hx_sp, hxz_e, _, hspan_e⟩ := (hx_spec x hxA hxz).1 r hr hpre_x
        have hu_lt := viewUnknown_afterStar_card_lt hr hunk hv_e
        rw [hget] at hinv_e hdir_e hv_e hx_sp hxz_e hspan_e hu_lt
        obtain ⟨hxH, hdir_b⟩ := entry_child_hyperplane hx_sp hdir_e
        have hcons_e : FixingConsistent ρ e.viewAfterStar := fun k => by
          rw [hv_e k]
          by_cases h1 : k = e.coord
          · subst h1; simp [hρe]
          · by_cases h2 : k ∈ ((buildList T M A p).1.take r).map (·.coord)
            · simp only [h1, h2, ↓reduceIte, true_implies,
                show TriState.zero ≠ TriState.star by decide, false_implies, and_true]
              obtain ⟨e', he', rfl⟩ := List.mem_map.mp h2
              obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp he'
              have hs_min : s < min r J.length := by simpa [List.length_take] using hs
              have hsr : s < r := by omega
              have hget_s : (J.take r)[s]'hs = J[s]'(lt_trans hsr hr) := List.getElem_take
              rw [hget_s]
              exact hpre_ρ s hsr
            · simp only [h1, h2, ↓reduceIte]; exact hcons k
        have hcomp_e : ∀ j ∈ viewUnknown e.viewAfterStar, x j = 1 → ρ j = .star := fun j hj => by
          have hu' := (Finset.mem_filter.mp hj).2
          rw [hv_e j] at hu'
          by_cases h1 : j = e.coord
          · simp only [h1, ↓reduceIte] at hu'; exact TriState.noConfusion hu'
          · by_cases h2 : j ∈ ((buildList T M A p).1.take r).map (·.coord)
            · simp only [h1, h2, ↓reduceIte] at hu'; exact TriState.noConfusion hu'
            · simp only [h1, h2, ↓reduceIte] at hu'
              exact hcomp j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩)
        have hstar_card : (viewStar e.viewAfterStar).card = (viewStar p).card + 1 := by
          have hnot : e.coord ∉ viewStar p := fun hs => by
            have h1 := (Finset.mem_filter.mp hs).2
            have h2 := hunk e (hget ▸ List.getElem_mem hr)
            rw [h1] at h2; exact TriState.noConfusion h2
          have hst_eq : viewStar e.viewAfterStar = insert e.coord (viewStar p) := by
            ext k
            simp only [mem_viewStar, Finset.mem_insert, hv_e k]
            by_cases h1 : k = e.coord
            · simp [h1]
            · by_cases h2 : k ∈ ((buildList T M A p).1.take r).map (·.coord)
              · obtain ⟨e', he', rfl⟩ := List.mem_map.mp h2
                have hu := hunk e' (List.mem_of_mem_take he')
                simp only [h1, h2, ↓reduceIte, hu, false_or]
                exact ⟨fun h => TriState.noConfusion h, fun h => TriState.noConfusion h⟩
              · simp only [h1, h2, ↓reduceIte, false_or]
          rw [hst_eq, Finset.card_insert_of_notMem hnot]
        have hspan_child :
            (e.spanBefore ⊔ Submodule.span (ZMod 2) {e.query}) ⊔
                Submodule.span (ZMod 2)
                  (pathQuerySet (if dotProduct e.query x = 0 then e.child₀ else e.child₁) x) =
              M ⊔ Submodule.span (ZMod 2) (pathQuerySet T x) := by
          rw [← hspan_e, pathQuerySet_node, Submodule.span_insert, sup_assoc]
          have hcomm : Submodule.span (ZMod 2) {e.query} ⊔
              Submodule.span (ZMod 2)
                (if dotProduct e.query x = 0 then pathQuerySet e.child₀ x
                  else pathQuerySet e.child₁ x) =
              Submodule.span (ZMod 2) {e.query} ⊔
                Submodule.span (ZMod 2)
                  (pathQuerySet (if dotProduct e.query x = 0 then e.child₀ else e.child₁) x) := by
            split_ifs <;> rfl
          rw [hcomm]
        have hih := ih (if dotProduct e.query x = 0 then e.child₀ else e.child₁)
          (e.spanBefore ⊔ Submodule.span (ZMod 2) {e.query})
          (e.spaceBefore ⊓ ParityTree.parityHyperplane e.query
            (if dotProduct e.query x = 0 then 0 else 1))
          e.viewAfterStar hinv_e hdir_b ⟨hx_sp, hxH⟩ hxz_e hcons_e hcomp_e (by omega)
        rw [hstar_card, hspan_child] at hih
        dsimp only [Option.elim]
        omega

/-- **Pointwise idealized step bound**: for every `x ∈ C_ρ`, the idealized number of outer-loop
iterations of `Algorithm 5` satisfies `K(T, x, ρ) ≤ q(T_ρ, x) + 1`. -/
theorem idealGeneralSteps_le_pruneWithFixing_add_one (T : ParityTree ι β)
    {x : ι → ZMod 2} {ρ : PartialFixing ι} (hx : x ∈ fixSubcube ρ) :
    idealGeneralSteps T x ρ ≤ (pruneWithFixing ρ T).queriesMade x + 1 := by
  have hcons : FixingConsistent ρ (fun _ => TriState.unknown) := fun _ =>
    ⟨fun h => TriState.noConfusion h, fun h => TriState.noConfusion h⟩
  have hcomp : ∀ j ∈ viewUnknown (fun _ : ι => TriState.unknown), x j = 1 → ρ j = .star := by
    intro j _ hxj
    cases hρ : ρ j
    · have := hx j hρ; rw [this] at hxj; exact ((by decide : (0 : ZMod 2) ≠ 1) hxj).elim
    · rfl
  have hcard : (viewUnknown (fun _ : ι => TriState.unknown)).card < Fintype.card ι + 1 := by
    have : viewUnknown (fun _ : ι => TriState.unknown) = Finset.univ := by
      ext j; simp [mem_viewUnknown]
    rw [this, Finset.card_univ]; omega
  have hmain := idealGeneralStepsAux_add_star_le (Fintype.card ι + 1) T ⊥ ⊤
    (fun _ => TriState.unknown) x ρ rankInvariant_root (by simp) trivial
    (fun j hj => by simp [mem_viewZero] at hj) hcons hcomp hcard
  have hst0 : (viewStar (fun _ : ι => TriState.unknown)).card = 0 := by
    have : viewStar (fun _ : ι => TriState.unknown) = ∅ := by ext j; simp [mem_viewStar]
    simp [this]
  rw [hst0, add_zero, bot_sup_eq, ← finrank_span_maskByFixing_eq_coordRank,
    ← queriesMade_pruneWithFixing_eq_finrank T hx] at hmain
  exact hmain

/-! ### `Algorithm 5` (`convertGeneralDistAux`) Depth, Error, and Capped-Query Bounds -/

/-- Recursive core of `Algorithm 5` (`algorithm:convert_general_distribution`) with outer-loop
iteration budget `budget : ℕ` and `FFO` subroutine family `ffo`. -/
@[expose] noncomputable def convertGeneralDistAux (μ : PMF (ι → ZMod 2))
    (ffo : ∀ m : ℕ, RandParityTree (Fin m) (Option (Fin m))) :
    ℕ → ParityTree ι β → Submodule (ZMod 2) (ι → ZMod 2) →
    AffineSubspace (ZMod 2) (ι → ZMod 2) → PartialView ι → RandParityTree ι β
  | 0, T, M, A, p => RandParityTree.pure (.leaf (buildList T M A p).2)
  | budget + 1, T, M, A, p =>
    let _ : DecidableEq ι := Classical.decEq ι
    let _ := Classical.propDecidable
    let res := buildList T M A p
    let J := res.1
    let leafVal := res.2
    if J = [] then RandParityTree.pure (.leaf leafVal)
    else
      composeRandTree
        (liftCoords (fun r : Fin J.length => (J[r.val]'r.isLt).coord))
        (ffo J.length)
        (fun opt =>
          forLoopGeneralAux μ leafVal
            (fun e =>
              let M' := e.spanBefore ⊔ Submodule.span (ZMod 2) {e.query}
              nodeRandTree e.query
                (convertGeneralDistAux μ ffo budget e.child₀ M'
                  (e.spaceBefore ⊓ ParityTree.parityHyperplane e.query 0) e.viewAfterStar)
                (convertGeneralDistAux μ ffo budget e.child₁ M'
                  (e.spaceBefore ⊓ ParityTree.parityHyperplane e.query 1) e.viewAfterStar))
            J (opt.map Fin.val))

private theorem convertGeneralDistAux_succ [DecidableEq ι] (μ : PMF (ι → ZMod 2))
    (ffo : ∀ m : ℕ, RandParityTree (Fin m) (Option (Fin m))) (budget : ℕ)
    (T : ParityTree ι β) (M : Submodule (ZMod 2) (ι → ZMod 2))
    (A : AffineSubspace (ZMod 2) (ι → ZMod 2)) (p : PartialView ι)
    [Decidable ((buildList T M A p).1 = [])] :
    convertGeneralDistAux μ ffo (budget + 1) T M A p =
      let res := buildList T M A p
      let J := res.1
      let leafVal := res.2
      if J = [] then RandParityTree.pure (.leaf leafVal)
      else
        composeRandTree
          (liftCoords (fun r : Fin J.length => (J[r.val]'r.isLt).coord))
          (ffo J.length)
          (fun opt =>
            forLoopGeneralAux μ leafVal
              (fun e =>
                let M' := e.spanBefore ⊔ Submodule.span (ZMod 2) {e.query}
                nodeRandTree e.query
                  (convertGeneralDistAux μ ffo budget e.child₀ M'
                    (e.spaceBefore ⊓ ParityTree.parityHyperplane e.query 0) e.viewAfterStar)
                  (convertGeneralDistAux μ ffo budget e.child₁ M'
                    (e.spaceBefore ⊓ ParityTree.parityHyperplane e.query 1) e.viewAfterStar))
              J (opt.map Fin.val)) := by
  conv_lhs => unfold convertGeneralDistAux
  by_cases hJ : (buildList T M A p).1 = []
  · exact ((@ite_eq_left_iff _ _ (Classical.propDecidable _) _ _).mpr fun hn => (hn hJ).elim).trans
      (ite_eq_left_iff.mpr fun hn => (hn hJ).elim).symm
  · refine ((@ite_eq_right_iff _ _ (Classical.propDecidable _) _ _).mpr
        fun hp => (hJ hp).elim).trans
      (Eq.trans ?_ (ite_eq_right_iff.mpr fun hp => (hJ hp).elim).symm)
    exact congrArg (fun d : DecidableEq ι =>
      let _ : DecidableEq ι := d
      let res := buildList T M A p
      let J := res.1
      let leafVal := res.2
      composeRandTree
        (liftCoords (fun r : Fin J.length => (J[r.val]'r.isLt).coord))
        (ffo J.length)
        (fun opt =>
          forLoopGeneralAux μ leafVal
            (fun e =>
              let M' := e.spanBefore ⊔ Submodule.span (ZMod 2) {e.query}
              nodeRandTree e.query
                (convertGeneralDistAux μ ffo budget e.child₀ M'
                  (e.spaceBefore ⊓ ParityTree.parityHyperplane e.query 0) e.viewAfterStar)
                (convertGeneralDistAux μ ffo budget e.child₁ M'
                  (e.spaceBefore ⊓ ParityTree.parityHyperplane e.query 1) e.viewAfterStar))
            J (opt.map Fin.val))) (Subsingleton.elim (Classical.decEq ι) ‹DecidableEq ι›)

/-- Worst-case depth bound for `convertGeneralDistAux`: at most `budget * (d_ffo + 1)`. -/
theorem depth_convertGeneralDistAux_le (μ : PMF (ι → ZMod 2))
    (ffo : ∀ m : ℕ, RandParityTree (Fin m) (Option (Fin m))) {d_ffo : ℕ}
    (hffo_dep : ∀ m : ℕ, (ffo m).depth ≤ d_ffo) (budget : ℕ) (T : ParityTree ι β)
    (M : Submodule (ZMod 2) (ι → ZMod 2)) (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
    (p : PartialView ι) :
    (convertGeneralDistAux μ ffo budget T M A p).depth ≤ budget * (d_ffo + 1) := by
  classical
  induction budget generalizing T M A p with
  | zero =>
    rw [convertGeneralDistAux, RandParityTree.depth_le_iff]
    intro T' hT'
    rw [RandParityTree.toPMF_pure, PMF.mem_support_pure_iff] at hT'
    simp [hT']
  | succ m ih =>
    simp only [convertGeneralDistAux_succ]
    split_ifs
    · rw [RandParityTree.depth_le_iff]
      intro T' hT'
      rw [RandParityTree.toPMF_pure, PMF.mem_support_pure_iff] at hT'
      simp [hT']
    · refine (depth_composeRandTree_le _ _ _ (dc := m * (d_ffo + 1) + 1) fun opt => ?_).trans ?_
      · exact depth_forLoopGeneralAux_le _ _ _ _ _ fun e _ =>
          depth_nodeRandTree_le (ih _ _ _ _) (ih _ _ _ _)
      · have hd := hffo_dep (buildList T M A p).1.length
        calc
          (ffo (buildList T M A p).1.length).depth + (m * (d_ffo + 1) + 1)
            ≤ d_ffo + (m * (d_ffo + 1) + 1) := Nat.add_le_add_right hd _
          _ = (m + 1) * (d_ffo + 1) := by ring

omit [Fintype ι] in
/-- Helper: partition of a `match firstStarEntry ρ J` sum into `r : Fin J.length` branches indexed
by `FixingConsistent ρ (J[r]).viewAfterStar`, plus the `none` branch. -/
private theorem match_firstStarEntry_eq_sum [DecidableEq ι] {J : List (BuildEntry ι β)}
    {p : PartialView ι} (hnd : (J.map (·.coord)).Nodup)
    (hv : ∀ (r : ℕ) (hr : r < J.length) (k : ι),
      (J[r]'hr).viewAfterStar k =
        if k = (J[r]'hr).coord then TriState.star
        else if k ∈ (J.take r).map (·.coord) then TriState.zero
        else p k)
    {ρ : PartialFixing ι} (hcp : FixingConsistent ρ p)
    [∀ v : PartialView ι, Decidable (FixingConsistent ρ v)]
    [Decidable (firstStarEntry ρ J = none)]
    (F : BuildEntry ι β → ℝ) (g0 : ℝ) :
    (match firstStarEntry ρ J with | some e => F e | none => g0) =
      (∑ r : Fin J.length,
        if FixingConsistent ρ (J[r.val]'r.isLt).viewAfterStar then F (J[r.val]'r.isLt) else 0) +
      (if firstStarEntry ρ J = none then g0 else 0) := by
  classical
  have hiff : ∀ r : Fin J.length,
      FixingConsistent ρ (J[r.val]'r.isLt).viewAfterStar ↔
        firstStarEntry ρ J = some (J[r.val]'r.isLt) := fun r => by
    rw [firstStarEntry_some_iff ρ J hnd (J[r.val]'r.isLt)]
    constructor
    · intro hc
      refine ⟨r.val, r.isLt, rfl, (hc _).2 (by rw [hv r.val r.isLt]; simp), fun s hs => ?_⟩
      have hne : (J[s]'(lt_trans hs r.isLt)).coord ≠ (J[r.val]'r.isLt).coord := by
        intro heq
        have hinj := List.nodup_iff_injective_getElem.mp hnd
        have hlen : (J.map (·.coord)).length = J.length := List.length_map ..
        have heq' : (J.map (·.coord))[s]'(by rw [hlen]; exact lt_trans hs r.isLt) =
            (J.map (·.coord))[r.val]'(by rw [hlen]; exact r.isLt) := by
          simpa using heq
        have hfin : (⟨s, by rw [hlen]; exact lt_trans hs r.isLt⟩ : Fin (J.map (·.coord)).length) =
            ⟨r.val, by rw [hlen]; exact r.isLt⟩ := hinj heq'
        exact (ne_of_lt hs) (congrArg (Fin.val : Fin (J.map (·.coord)).length → ℕ) hfin)
      have hmem : (J[s]'(lt_trans hs r.isLt)).coord ∈ (J.take r.val).map (·.coord) := by
        refine List.mem_map.mpr ⟨J[s]'(lt_trans hs r.isLt), ?_, rfl⟩
        rw [List.mem_iff_getElem]
        exact ⟨s, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩
      exact (hc _).1 (by rw [hv r.val r.isLt]; simp only [hne, hmem, ↓reduceIte])
    · rintro ⟨r', hr', hget, hst, hpre⟩
      have hrr' : r' = r.val := by
        have hinj := List.nodup_iff_injective_getElem.mp hnd
        have hlen : (J.map (·.coord)).length = J.length := List.length_map ..
        have heq' : (J.map (·.coord))[r']'(by rw [hlen]; exact hr') =
            (J.map (·.coord))[r.val]'(by rw [hlen]; exact r.isLt) := by
          simp [hget]
        have hfin : (⟨r', by rw [hlen]; exact hr'⟩ : Fin (J.map (·.coord)).length) =
            ⟨r.val, by rw [hlen]; exact r.isLt⟩ := hinj heq'
        exact congrArg (Fin.val : Fin (J.map (·.coord)).length → ℕ) hfin
      subst hrr'
      intro k
      rw [hv r.val r.isLt k]
      by_cases h1 : k = (J[r.val]'r.isLt).coord
      · subst h1; simp [hst]
      · by_cases h2 : k ∈ (J.take r.val).map (·.coord)
        · simp only [h1, h2, ↓reduceIte, true_implies,
            show TriState.zero ≠ TriState.star by decide, false_implies, and_true]
          obtain ⟨e', he', rfl⟩ := List.mem_map.mp h2
          obtain ⟨s, hs, rfl⟩ := List.mem_iff_getElem.mp he'
          have hs_min : s < min r.val J.length := by simpa [List.length_take] using hs
          have hsr : s < r.val := by omega
          have hgs : (J.take r.val)[s]'hs = J[s]'(lt_trans hsr r.isLt) := List.getElem_take
          rw [hgs]; exact hpre s hsr
        · simp only [h1, h2, ↓reduceIte]; exact hcp k
  simp_rw [hiff]
  by_cases hnone : firstStarEntry ρ J = none
  · simp only [hnone, ↓reduceIte]
    have h0 : ∀ r : Fin J.length, (none : Option (BuildEntry ι β)) ≠ some (J[r.val]'r.isLt) :=
      fun _ h => by cases h
    simp [h0]
  · simp only [hnone, ↓reduceIte, add_zero]
    obtain ⟨e, hfs⟩ := Option.ne_none_iff_exists'.mp hnone
    rw [hfs]
    obtain ⟨r₀, hr₀, hget₀, _, _⟩ := (firstStarEntry_some_iff ρ J hnd e).mp hfs
    rw [Finset.sum_eq_single (⟨r₀, hr₀⟩ : Fin J.length)]
    · simp [hget₀]
    · intro r _ hne
      have hene : e ≠ J[r.val]'r.isLt := by
        intro heq
        apply hne
        have hinj := List.nodup_iff_injective_getElem.mp hnd
        have hlen : (J.map (·.coord)).length = J.length := List.length_map ..
        have heq' : (J.map (·.coord))[r.val]'(by rw [hlen]; exact r.isLt) =
            (J.map (·.coord))[r₀]'(by rw [hlen]; exact hr₀) := by
          simp [← heq, hget₀]
        have hfin : (⟨r.val, by rw [hlen]; exact r.isLt⟩ : Fin (J.map (·.coord)).length) =
            ⟨r₀, by rw [hlen]; exact hr₀⟩ := hinj heq'
        exact Fin.ext (congrArg (Fin.val : Fin (J.map (·.coord)).length → ℕ) hfin)
      simp [hene]
    · intro h; exact (h (Finset.mem_univ _)).elim

/-- Helper: if `condFixingPartialWeight μ x p ρ ≠ 0`, then `FixingConsistent ρ p` and every
unknown coordinate with `x j = 1` satisfies `ρ j = .star`. -/
private theorem fixing_of_condFixingPartialWeight_ne_zero {μ : PMF (ι → ZMod 2)}
    {x : ι → ZMod 2} {p : PartialView ι} {ρ : PartialFixing ι}
    (hne : condFixingPartialWeight μ x p ρ ≠ 0) :
    FixingConsistent ρ p ∧ (∀ j ∈ viewUnknown p, x j = 1 → ρ j = .star) := by
  have hc : FixingConsistent ρ p := by
    by_contra hnc; exact hne (condFixingPartialWeight_of_not_consistent hnc)
  refine ⟨hc, fun j hj hxj => ?_⟩
  cases hρ : ρ j
  · exfalso; apply hne
    rw [condFixingPartialWeight_of_consistent hc]
    exact Finset.prod_eq_zero hj (by simp [condFixingCoordWeight_apply, hxj, hρ])
  · rfl

/-- **Unified pointwise error bound for `Algorithm 5`** (covers both
`lemma:correctness_converted_general_distribution` and the capped-budget bound in
`theorem:main_technical`). -/
theorem pointwiseErr_convertGeneralDistAux_le [DecidableEq ι] (μ : PMF (ι → ZMod 2))
    (ffo : ∀ m : ℕ, RandParityTree (Fin m) (Option (Fin m))) {α : ℝ} (hα : 0 ≤ α)
    (hffo_err : ∀ m ≤ Fintype.card ι, (ffo m).Computes α (firstOne m))
    (budget : ℕ) (T : ParityTree ι β)
    (M : Submodule (ZMod 2) (ι → ZMod 2)) (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
    (p : PartialView ι) (x : ι → ZMod 2)
    (hinv : RankInvariant M p) (hdir : A.direction = orthSub M)
    (hxA : x ∈ A) (hxz : ∀ j ∈ viewZero p, x j = 0) :
    (convertGeneralDistAux μ ffo budget T M A p).pointwiseErr T.eval x ≤
      (min budget (viewUnknown p).card : ℝ) * α +
        ∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
          if budget < idealGeneralStepsAux (Fintype.card ι +
            1) T M A p x ρ then (1 : ℝ) else 0 := by
  classical
  induction budget generalizing T M A p with
  | zero =>
    obtain ⟨_, _, _, hx_spec⟩ := buildList_spec T M A p hinv hdir ⟨x, hxA, hxz⟩
    simp only [convertGeneralDistAux, Nat.cast_zero, min_eq_left (Nat.cast_nonneg _), zero_mul,
      zero_add]
    set J := (buildList T M A p).1
    by_cases hJ : J = []
    · have hl : (buildList T M A p).2 = T.eval x := (hx_spec x hxA hxz).2 (by simp [J, hJ])
      have herr0 :
          (RandParityTree.pure
            (ParityTree.leaf (buildList T M A p).2 : ParityTree ι β)).pointwiseErr
          T.eval x = 0 := by
        rw [RandParityTree.pointwiseErr_eq_sum]
        have hs :
            (RandParityTree.pure
              (ParityTree.leaf (buildList T M A p).2 : ParityTree ι β)).supportFinset =
            {ParityTree.leaf (buildList T M A p).2} := by ext T'; simp [RandParityTree.toPMF_pure]
        rw [hs, Finset.sum_singleton, ParityTree.eval_leaf, hl]; simp
      rw [herr0]
      exact Finset.sum_nonneg fun ρ _ =>
        mul_nonneg (condFixingPartialWeight_nonneg _ _ _ _) (by split_ifs <;> norm_num)
    · have hpos : ∀ ρ : PartialFixing ι,
          0 < idealGeneralStepsAux (Fintype.card ι + 1) T M A p x ρ := fun ρ => by
        simp only [idealGeneralStepsAux_succ, show (buildList T M A p).1 = J from rfl, hJ,
          ↓reduceIte]
        cases firstStarEntry ρ J <;> dsimp only [Option.elim] <;> omega
      simp only [hpos, ↓reduceIte, mul_one, sum_condFixingPartialWeight_eq_one]
      exact RandParityTree.pointwiseErr_le_one _ _ _
  | succ m ih =>
    obtain ⟨hnd, hunk, hentry, hx_spec⟩ := buildList_spec T M A p hinv hdir ⟨x, hxA, hxz⟩
    simp only [convertGeneralDistAux_succ]
    set J := (buildList T M A p).1
    set leafVal := (buildList T M A p).2
    by_cases hJ : J = []
    · simp only [hJ, ↓reduceIte]
      have hl : leafVal = T.eval x := (hx_spec x hxA hxz).2 (by simp [J, hJ])
      have herr0 : (RandParityTree.pure (ParityTree.leaf leafVal : ParityTree ι β)).pointwiseErr
          T.eval x = 0 := by
        rw [RandParityTree.pointwiseErr_eq_sum]
        have hs : (RandParityTree.pure (ParityTree.leaf leafVal : ParityTree ι β)).supportFinset =
            {ParityTree.leaf leafVal} := by ext T'; simp [RandParityTree.toPMF_pure]
        rw [hs, Finset.sum_singleton, ParityTree.eval_leaf, hl]; simp
      rw [herr0]
      exact add_nonneg (by positivity) (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (condFixingPartialWeight_nonneg _ _ _ _) (by split_ifs <;> norm_num))
    · simp only [hJ, ↓reduceIte]
      have hJlen : J.length ≤ Fintype.card ι := by
        have h1 := List.Nodup.length_le_card hnd
        simpa using h1
      have hU_pos : 1 ≤ (viewUnknown p).card := by
        cases hJ' : J with
        | nil => exact (hJ hJ').elim
        | cons e _ =>
          have hm : e.coord ∈ viewUnknown p :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunk e (hJ' ▸ List.mem_cons_self ..)⟩
          exact Finset.card_pos.mpr ⟨e.coord, hm⟩
      let coords : Fin J.length → ι := fun r => (J[r.val]'r.isLt).coord
      let cont : BuildEntry ι β → RandParityTree ι β := fun e =>
        let M' := e.spanBefore ⊔ Submodule.span (ZMod 2) {e.query}
        nodeRandTree e.query
          (convertGeneralDistAux μ ffo m e.child₀ M'
            (e.spaceBefore ⊓ ParityTree.parityHyperplane e.query 0) e.viewAfterStar)
          (convertGeneralDistAux μ ffo m e.child₁ M'
            (e.spaceBefore ⊓ ParityTree.parityHyperplane e.query 1) e.viewAfterStar)
      have hcomp_err := composeRandTree_pointwiseErr_le (liftCoords coords) (ffo J.length)
        (fun opt => forLoopGeneralAux μ leafVal cont J (opt.map Fin.val))
        (firstOne J.length) T.eval x (fun r => x (coords r))
        (fun w => dotProduct_liftCoords coords w x)
      have hffo_le : (ffo J.length).pointwiseErr (firstOne J.length) (fun r => x (coords r)) ≤ α :=
        (RandParityTree.computes_iff _ _ _).mp (hffo_err J.length hJlen) _
      -- Expand `forLoopGeneralAux` error via `forLoopGeneralAux_expect_eq`
      have hloop_eq :
          (forLoopGeneralAux μ leafVal cont J
              ((firstOne J.length (fun r => x (coords r))).map Fin.val)).pointwiseErr T.eval x =
            ∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
              match firstStarEntry ρ J with
              | some e => (cont e).pointwiseErr T.eval x
              | none => if leafVal = T.eval x then (0 : ℝ) else 1 := by
        rw [firstOne_map_val_eq_firstOneNat]
        have h := forLoopGeneralAux_expect_eq μ leafVal cont x
          (fun T' => if T'.eval x = T.eval x then (0 : ℝ) else 1) J p hnd hunk
        simp only [← RandParityTree.pointwiseErr_eq_sum, ParityTree.eval_leaf] at h
        refine h.trans (Finset.sum_congr (by ext; simp) fun ρ _ => ?_)
        cases firstStarEntry ρ J with
        | none => by_cases hl : leafVal = T.eval x <;> simp [hl]
        | some _ => rfl
      -- Split `match` into `r : Fin J.length` + `none`, apply IH and tower property!
      have hext : ∀ r : Fin J.length, ∀ k : ι, p k ≠ .unknown →
          (J[r.val]'r.isLt).viewAfterStar k = p k := fun r k hnu => by
        rw [(hentry r.val r.isLt).2.2 k]
        have h1 : k ≠ (J[r.val]'r.isLt).coord := fun h =>
          hnu (h ▸ hunk _ (List.getElem_mem r.isLt))
        have h2 : k ∉ (J.take r.val).map (·.coord) := fun hm => by
          obtain ⟨e', he', rfl⟩ := List.mem_map.mp hm
          exact hnu (hunk e' (List.mem_of_mem_take he'))
        simp only [h1, h2, ↓reduceIte]
      -- Bound each branch `(r, ρ)` when `W p ρ ≠ 0` and `FixingConsistent ρ (J[r]).viewAfterStar`
      have hbranch : ∀ r : Fin J.length,
          (∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
            if FixingConsistent ρ (J[r.val]'r.isLt).viewAfterStar then
              (cont (J[r.val]'r.isLt)).pointwiseErr T.eval x
            else 0) ≤
          ∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
            if FixingConsistent ρ (J[r.val]'r.isLt).viewAfterStar then
              ((min m (viewUnknown (J[r.val]'r.isLt).viewAfterStar).card : ℝ) * α +
                if m + 1 < idealGeneralStepsAux (Fintype.card ι + 1) T M A p x ρ then (1 : ℝ)
                else 0)
            else 0 := by
        intro r
        set e := J[r.val]'r.isLt
        by_cases hreach : ∃ ρ₀ : PartialFixing ι,
            condFixingPartialWeight μ x p ρ₀ ≠ 0 ∧ FixingConsistent ρ₀ e.viewAfterStar
        · obtain ⟨ρ₀, hW0, hc0⟩ := hreach
          obtain ⟨hcp0, hcomp0⟩ := fixing_of_condFixingPartialWeight_ne_zero hW0
          obtain ⟨hinv_e, hdir_e, hv_e⟩ := hentry r.val r.isLt
          change ∀ k : ι, e.viewAfterStar k =
            if k = e.coord then TriState.star
            else if k ∈ (J.take r.val).map (·.coord) then TriState.zero else p k at hv_e
          have hpre_x : ∀ s (hs : s < r.val), x (J[s]'(lt_trans hs r.isLt)).coord = 0 := by
            intro s hs
            by_contra hx0
            have hx1 : x (J[s]'(lt_trans hs r.isLt)).coord = 1 :=
              (zmod2_eq_zero_or_one _).resolve_left hx0
            have hne : (J[s]'(lt_trans hs r.isLt)).coord ≠ e.coord := by
              intro heq
              have hinj := List.nodup_iff_injective_getElem.mp hnd
              have hlen : (J.map (·.coord)).length = J.length := List.length_map ..
              have heq' : (J.map (·.coord))[s]'(by rw [hlen]; exact lt_trans hs r.isLt) =
                  (J.map (·.coord))[r.val]'(by rw [hlen]; exact r.isLt) := by simpa using heq
              have hfin : (⟨s, by rw [hlen]; exact lt_trans hs r.isLt⟩ :
                  Fin (J.map (·.coord)).length) = ⟨r.val, by rw [hlen]; exact r.isLt⟩ := hinj heq'
              exact (ne_of_lt hs) (congrArg (Fin.val : Fin (J.map (·.coord)).length → ℕ) hfin)
            have hmem : (J[s]'(lt_trans hs r.isLt)).coord ∈ (J.take r.val).map (·.coord) :=
              List.mem_map.mpr ⟨J[s]'(lt_trans hs r.isLt), by
                rw [List.mem_iff_getElem]
                exact ⟨s, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩, rfl⟩
            have hρ0 : ρ₀ (J[s]'(lt_trans hs r.isLt)).coord = .zero :=
              (hc0 _).1 (by rw [hv_e]; simp only [hne, hmem, ↓reduceIte])
            have hρs := hcomp0 _ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hunk _ (List.getElem_mem (lt_trans hs r.isLt))⟩) hx1
            rw [hρ0] at hρs; exact FixingVal.noConfusion hρs
          obtain ⟨hx_sp, hxz_e, heval_e, _⟩ := (hx_spec x hxA hxz).1 r.val r.isLt hpre_x
          obtain ⟨hxH, hdir_b⟩ := entry_child_hyperplane hx_sp hdir_e
          set tChild := if dotProduct e.query x = 0 then e.child₀ else e.child₁
          set M' := e.spanBefore ⊔ Submodule.span (ZMod 2) {e.query}
          set Ab := e.spaceBefore ⊓ ParityTree.parityHyperplane e.query
            (if dotProduct e.query x = 0 then 0 else 1)
          have hcont_eq : (cont e).pointwiseErr T.eval x =
              (convertGeneralDistAux μ ffo m tChild M' Ab e.viewAfterStar).pointwiseErr
                tChild.eval x := by
            have heval_c : T.eval x = tChild.eval x := by
              rw [heval_e, ParityTree.eval_node]; simp only [tChild]; split_ifs <;> rfl
            rw [RandParityTree.pointwiseErr_eq_sum, RandParityTree.pointwiseErr_eq_sum, heval_c]
            change (∑ T' ∈ (nodeRandTree e.query _ _).supportFinset,
                ((nodeRandTree e.query _ _).toPMF T').toReal *
                  if T'.eval x = tChild.eval x then (0 : ℝ) else 1) = _
            rw [nodeRandTree_expect_eval (F := fun b => if b = tChild.eval x then (0 : ℝ) else 1)]
            simp only [tChild, Ab]
            split_ifs <;> rfl
          have hih := ih tChild M' Ab e.viewAfterStar hinv_e hdir_b ⟨hx_sp, hxH⟩ hxz_e
          rw [← hcont_eq] at hih
          have hstep1 :
              (∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
                if FixingConsistent ρ e.viewAfterStar then (cont e).pointwiseErr T.eval x else 0) ≤
              ∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
                if FixingConsistent ρ e.viewAfterStar then
                  ((min m (viewUnknown e.viewAfterStar).card : ℝ) * α +
                    ∑ ρ', condFixingPartialWeight μ x e.viewAfterStar ρ' *
                      if m < idealGeneralStepsAux (Fintype.card ι +
                        1) tChild M' Ab e.viewAfterStar x ρ'
                      then (1 : ℝ) else 0)
                else 0 :=
            Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (by
              split_ifs
              · exact hih
              · exact le_rfl) (condFixingPartialWeight_nonneg _ _ _ _)
          refine hstep1.trans_eq ?_
          have hsplit :
              (∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
                if FixingConsistent ρ e.viewAfterStar then
                  ((min m (viewUnknown e.viewAfterStar).card : ℝ) * α +
                    ∑ ρ', condFixingPartialWeight μ x e.viewAfterStar ρ' *
                      if m < idealGeneralStepsAux (Fintype.card ι +
                        1) tChild M' Ab e.viewAfterStar x ρ'
                      then (1 : ℝ) else 0)
                else 0) =
              (∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
                if FixingConsistent ρ e.viewAfterStar then
                  (min m (viewUnknown e.viewAfterStar).card : ℝ) * α else 0) +
              (∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
                if FixingConsistent ρ e.viewAfterStar then
                  ∑ ρ', condFixingPartialWeight μ x e.viewAfterStar ρ' *
                    if m < idealGeneralStepsAux (Fintype.card ι +
                      1) tChild M' Ab e.viewAfterStar x ρ'
                    then (1 : ℝ) else 0
                else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun ρ _ => by split_ifs <;> ring
          have hext_e : ∀ k : ι, p k ≠ .unknown → e.viewAfterStar k = p k := hext r
          rw [hsplit, condFixingPartialWeight_tower μ x hext_e, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          by_cases hW : condFixingPartialWeight μ x p ρ = 0
          · simp [hW]
          · by_cases hce : FixingConsistent ρ e.viewAfterStar
            · obtain ⟨_, hcomp⟩ := fixing_of_condFixingPartialWeight_ne_zero hW
              have hfs : firstStarEntry ρ J = some e := by
                rw [firstStarEntry_some_iff ρ J hnd e]
                refine ⟨r.val, r.isLt, rfl, (hce _).2 (by rw [hv_e]; simp), fun s hs => ?_⟩
                have hne : (J[s]'(lt_trans hs r.isLt)).coord ≠ e.coord := by
                  intro heq
                  have hinj := List.nodup_iff_injective_getElem.mp hnd
                  have hlen : (J.map (·.coord)).length = J.length := List.length_map ..
                  have heq' : (J.map (·.coord))[s]'(by rw [hlen]; exact lt_trans hs r.isLt) =
                      (J.map (·.coord))[r.val]'(by rw [hlen]; exact r.isLt) := by simpa using heq
                  have hfin : (⟨s, by rw [hlen]; exact lt_trans hs r.isLt⟩ :
                      Fin (J.map (·.coord)).length) = ⟨r.val, by rw [hlen]; exact r.isLt⟩ :=
                    hinj heq'
                  exact (ne_of_lt hs) (congrArg (Fin.val : Fin (J.map (·.coord)).length → ℕ) hfin)
                have hmem : (J[s]'(lt_trans hs r.isLt)).coord ∈ (J.take r.val).map (·.coord) :=
                  List.mem_map.mpr ⟨J[s]'(lt_trans hs r.isLt), by
                    rw [List.mem_iff_getElem]
                    exact ⟨s, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩, rfl⟩
                exact (hce _).1 (by rw [hv_e]; simp only [hne, hmem, ↓reduceIte])
              have hK_eq : idealGeneralStepsAux (Fintype.card ι + 1) T M A p x ρ =
                  1 + idealGeneralStepsAux (Fintype.card ι +
                    1) tChild M' Ab e.viewAfterStar x ρ := by
                rw [idealGeneralStepsAux_succ]
                simp only [show (buildList T M A p).1 = J from rfl, hJ, ↓reduceIte, hfs,
                  Option.elim_some]
                congr 1
                have hu_lt : (viewUnknown e.viewAfterStar).card < (viewUnknown p).card :=
                  viewUnknown_afterStar_card_lt r.isLt hunk hv_e
                have hu_le : (viewUnknown p).card ≤ Fintype.card ι := Finset.card_le_univ _
                have hcomp_e : ∀ j ∈ viewUnknown e.viewAfterStar, x j = 1 → ρ j = .star := by
                  intro j hj
                  have hu' := (Finset.mem_filter.mp hj).2
                  rw [hv_e j] at hu'
                  by_cases h1 : j = e.coord
                  · simp only [h1, ↓reduceIte] at hu'; exact TriState.noConfusion hu'
                  · by_cases h2 : j ∈ (J.take r.val).map (·.coord)
                    · simp only [h1, h2, ↓reduceIte] at hu'; exact TriState.noConfusion hu'
                    · simp only [h1, h2, ↓reduceIte] at hu'
                      exact hcomp j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩)
                exact idealGeneralStepsAux_eq_of_lt (Fintype.card ι) (Fintype.card ι + 1)
                  tChild M' Ab e.viewAfterStar x ρ hinv_e hdir_b ⟨hx_sp, hxH⟩ hxz_e hcomp_e
                  (by omega) (by omega)
              have hlt_iff : m < idealGeneralStepsAux (Fintype.card ι + 1) tChild M' Ab
                  e.viewAfterStar x ρ ↔
                  m + 1 < idealGeneralStepsAux (Fintype.card ι + 1) T M A p x ρ := by
                rw [hK_eq]; omega
              simp only [hce, ↓reduceIte, hlt_iff]; ring
            · simp [hce]
        · push Not at hreach
          have h0L : (∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
              if FixingConsistent ρ e.viewAfterStar then (cont e).pointwiseErr T.eval x else 0) =
                0 :=
            Finset.sum_eq_zero fun ρ _ => by
              by_cases hW : condFixingPartialWeight μ x p ρ = 0
              · simp [hW]
              · simp [hreach ρ hW]
          rw [h0L]
          exact Finset.sum_nonneg fun ρ _ => mul_nonneg (condFixingPartialWeight_nonneg _ _ _ _)
            (by split_ifs <;> positivity)
      -- Combine all `r : Fin J.length` branches and the `none` branch!
      have hnone : ∀ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ ≠ 0 →
          firstStarEntry ρ J = none → leafVal = T.eval x := by
        intro ρ hW hfs
        obtain ⟨_, hcomp⟩ := fixing_of_condFixingPartialWeight_ne_zero hW
        have hall := (firstStarEntry_none_iff ρ J).mp hfs
        refine (hx_spec x hxA hxz).2 fun e he => ?_
        by_contra hx0
        have hx1 : x e.coord = 1 := (zmod2_eq_zero_or_one _).resolve_left hx0
        have hρs := hcomp e.coord (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunk e he⟩) hx1
        rw [hall e he] at hρs; exact FixingVal.noConfusion hρs
      have hloop_bd :
          (∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
              match firstStarEntry ρ J with
              | some e => (cont e).pointwiseErr T.eval x
              | none => if leafVal = T.eval x then (0 : ℝ) else 1) ≤
            ((min (m + 1) (viewUnknown p).card : ℝ) - 1) * α +
              ∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
                if m + 1 < idealGeneralStepsAux (Fintype.card ι + 1) T M A p x ρ then (1 : ℝ)
                else 0 := by
        have hpartL :
            (∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
                match firstStarEntry ρ J with
                | some e => (cont e).pointwiseErr T.eval x
                | none => if leafVal = T.eval x then (0 : ℝ) else 1) =
              ∑ r : Fin J.length, ∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
                if FixingConsistent ρ (J[r.val]'r.isLt).viewAfterStar then
                  (cont (J[r.val]'r.isLt)).pointwiseErr T.eval x else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          by_cases hW : condFixingPartialWeight μ x p ρ = 0
          · simp [hW]
          · obtain ⟨hcp, _⟩ := fixing_of_condFixingPartialWeight_ne_zero hW
            rw [match_firstStarEntry_eq_sum hnd (fun r hr => (hentry r hr).2.2) hcp]
            have h0 : (if firstStarEntry ρ J = none then
                (if leafVal = T.eval x then (0 : ℝ) else 1) else 0) = 0 := by
              split_ifs with hfs hl
              · rfl
              · exact (hl (hnone ρ hW hfs)).elim
              · rfl
            rw [h0, add_zero, Finset.mul_sum]
        rw [hpartL]
        refine (Finset.sum_le_sum fun r _ => hbranch r).trans ?_
        rw [Finset.sum_comm]
        have hterm_le : ∀ ρ : PartialFixing ι,
            (∑ r : Fin J.length, condFixingPartialWeight μ x p ρ *
              if FixingConsistent ρ (J[r.val]'r.isLt).viewAfterStar then
                ((min m (viewUnknown (J[r.val]'r.isLt).viewAfterStar).card : ℝ) * α +
                  if m + 1 < idealGeneralStepsAux (Fintype.card ι + 1) T M A p x ρ then (1 : ℝ)
                  else 0)
              else 0) ≤
            condFixingPartialWeight μ x p ρ *
              (((min (m + 1) (viewUnknown p).card : ℝ) - 1) * α +
                if m + 1 < idealGeneralStepsAux (Fintype.card ι + 1) T M A p x ρ then (1 : ℝ)
                else 0) := by
          intro ρ
          by_cases hW : condFixingPartialWeight μ x p ρ = 0
          · simp [hW]
          · obtain ⟨hcp, _⟩ := fixing_of_condFixingPartialWeight_ne_zero hW
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (condFixingPartialWeight_nonneg _ _ _ _)
            have hle_min : ∀ r : Fin J.length,
                (min m (viewUnknown (J[r.val]'r.isLt).viewAfterStar).card : ℝ) ≤
                  (min (m + 1) (viewUnknown p).card : ℝ) - 1 := fun r => by
              have hlt := viewUnknown_afterStar_card_lt r.isLt hunk (hentry r.val r.isLt).2.2
              have hnat : min m (viewUnknown (J[r.val]'r.isLt).viewAfterStar).card + 1 ≤
                  min (m + 1) (viewUnknown p).card := by omega
              have hr : (min m (viewUnknown (J[r.val]'r.isLt).viewAfterStar).card : ℝ) + 1 ≤
                  (min (m + 1) (viewUnknown p).card : ℝ) := by exact_mod_cast hnat
              linarith
            have hstep := Finset.sum_le_sum fun (r : Fin J.length) (_ : r ∈ Finset.univ) => show
                (if FixingConsistent ρ (J[r.val]'r.isLt).viewAfterStar then
                  ((min m (viewUnknown (J[r.val]'r.isLt).viewAfterStar).card : ℝ) * α +
                    if m + 1 < idealGeneralStepsAux (Fintype.card ι + 1) T M A p x ρ then (1 : ℝ)
                    else 0) else 0) ≤
                (if FixingConsistent ρ (J[r.val]'r.isLt).viewAfterStar then
                  (((min (m + 1) (viewUnknown p).card : ℝ) - 1) * α +
                    if m + 1 < idealGeneralStepsAux (Fintype.card ι + 1) T M A p x ρ then (1 : ℝ)
                    else 0) else 0) by
              by_cases hce : FixingConsistent ρ (J[r.val]'r.isLt).viewAfterStar
              · simp only [hce, ↓reduceIte]
                linarith [mul_le_mul_of_nonneg_right (hle_min r) hα]
              · simp only [hce, ↓reduceIte, le_rfl]
            refine hstep.trans ?_
            have hm := (match_firstStarEntry_eq_sum hnd (fun r hr => (hentry r hr).2.2) hcp
              (fun _ => ((min (m + 1) (viewUnknown p).card : ℝ) - 1) * α +
                if m + 1 < idealGeneralStepsAux (Fintype.card ι + 1) T M A p x ρ then (1 : ℝ)
                else 0) 0).symm
            simp only [ite_self, add_zero] at hm
            rw [hm]
            cases firstStarEntry ρ J with
            | some _ => exact le_rfl
            | none =>
              have hmin1 : (1 : ℝ) ≤ (min (m + 1) (viewUnknown p).card : ℝ) := by
                exact_mod_cast (show 1 ≤ min (m + 1) (viewUnknown p).card by omega)
              have hnn1 : 0 ≤ ((min (m + 1) (viewUnknown p).card : ℝ) - 1) * α :=
                mul_nonneg (by linarith) hα
              have hnn2 : (0 : ℝ) ≤
                  if m + 1 < idealGeneralStepsAux (Fintype.card ι + 1) T M A p x ρ then 1 else 0 :=
                by split_ifs <;> norm_num
              linarith
        refine (Finset.sum_le_sum fun ρ _ => hterm_le ρ).trans_eq ?_
        simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
          sum_condFixingPartialWeight_eq_one, one_mul]
      refine hcomp_err.trans ?_
      rw [hloop_eq]
      have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
      rw [hm1]
      linarith

/-- **Expected capped-query bound for `Algorithm 5`** (core of
`lemma:efficiency_converted_general_distribution`). -/
theorem expectCappedQueries_convertGeneralDistAux_le [DecidableEq ι] (μ : PMF (ι → ZMod 2))
    (ffo : ∀ m : ℕ, RandParityTree (Fin m) (Option (Fin m))) {α : ℝ} (hα : 0 ≤ α)
    {d_ffo : ℕ}
    (hffo_err : ∀ m ≤ Fintype.card ι, (ffo m).Computes α (firstOne m))
    (hffo_dep : ∀ m : ℕ, (ffo m).depth ≤ d_ffo)
    (cap budget : ℕ) (T : ParityTree ι β)
    (M : Submodule (ZMod 2) (ι → ZMod 2)) (A : AffineSubspace (ZMod 2) (ι → ZMod 2))
    (p : PartialView ι) (x : ι → ZMod 2)
    (hinv : RankInvariant M p) (hdir : A.direction = orthSub M)
    (hxA : x ∈ A) (hxz : ∀ j ∈ viewZero p, x j = 0) :
    expectCappedQueries cap x (convertGeneralDistAux μ ffo budget T M A p) ≤
      (min budget (viewUnknown p).card : ℝ) * α * (cap : ℝ) +
        (∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
          (idealGeneralStepsAux (Fintype.card ι + 1) T M A p x ρ : ℝ)) * ((d_ffo : ℝ) + 1) := by
  classical
  induction budget generalizing T M A p with
  | zero =>
    simp only [convertGeneralDistAux, Nat.cast_zero, min_eq_left (Nat.cast_nonneg _), zero_mul,
      zero_add, expectCappedQueries_pure_leaf]
    exact mul_nonneg (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (condFixingPartialWeight_nonneg _ _ _ _) (Nat.cast_nonneg _)) (by positivity)
  | succ m ih =>
    obtain ⟨hnd, hunk, hentry, hx_spec⟩ := buildList_spec T M A p hinv hdir ⟨x, hxA, hxz⟩
    simp only [convertGeneralDistAux_succ]
    set J := (buildList T M A p).1
    set leafVal := (buildList T M A p).2
    by_cases hJ : J = []
    · simp only [hJ, ↓reduceIte, expectCappedQueries_pure_leaf]
      exact add_nonneg (by positivity) (mul_nonneg (Finset.sum_nonneg fun _ _ =>
        mul_nonneg (condFixingPartialWeight_nonneg _ _ _ _) (Nat.cast_nonneg _)) (by positivity))
    · simp only [hJ, ↓reduceIte]
      have hJlen : J.length ≤ Fintype.card ι := by
        have h1 := List.Nodup.length_le_card hnd
        simpa using h1
      have hU_pos : 1 ≤ (viewUnknown p).card := by
        cases hJ' : J with
        | nil => exact (hJ hJ').elim
        | cons e _ =>
          have hm : e.coord ∈ viewUnknown p :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hunk e (hJ' ▸ List.mem_cons_self ..)⟩
          exact Finset.card_pos.mpr ⟨e.coord, hm⟩
      let coords : Fin J.length → ι := fun r => (J[r.val]'r.isLt).coord
      let cont : BuildEntry ι β → RandParityTree ι β := fun e =>
        let M' := e.spanBefore ⊔ Submodule.span (ZMod 2) {e.query}
        nodeRandTree e.query
          (convertGeneralDistAux μ ffo m e.child₀ M'
            (e.spaceBefore ⊓ ParityTree.parityHyperplane e.query 0) e.viewAfterStar)
          (convertGeneralDistAux μ ffo m e.child₁ M'
            (e.spaceBefore ⊓ ParityTree.parityHyperplane e.query 1) e.viewAfterStar)
      have hcomp_q := expectCappedQueries_composeRandTree_le cap (liftCoords coords) (ffo J.length)
        (fun opt => forLoopGeneralAux μ leafVal cont J (opt.map Fin.val))
        (firstOne J.length) x (fun r => x (coords r))
        (fun w => dotProduct_liftCoords coords w x)
      have hffo_le : (ffo J.length).pointwiseErr (firstOne J.length) (fun r => x (coords r)) ≤ α :=
        (RandParityTree.computes_iff _ _ _).mp (hffo_err J.length hJlen) _
      have hffo_d : ((ffo J.length).depth : ℝ) ≤ (d_ffo : ℝ) := by exact_mod_cast hffo_dep J.length
      have hloop_eq :
          expectCappedQueries cap x (forLoopGeneralAux μ leafVal cont J
              ((firstOne J.length (fun r => x (coords r))).map Fin.val)) =
            ∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
              match firstStarEntry ρ J with
              | some e => expectCappedQueries cap x (cont e)
              | none => 0 := by
        rw [expectCappedQueries_eq_sum, firstOne_map_val_eq_firstOneNat]
        have h0 : cappedQueries cap x (ParityTree.leaf leafVal : ParityTree ι β) = 0 :=
          cappedQueries_leaf cap x leafVal
        have h := forLoopGeneralAux_expect_eq μ leafVal cont x (cappedQueries cap x) J p hnd hunk
        simp only [h0, ← expectCappedQueries_eq_sum] at h
        exact h.trans (Finset.sum_congr (by ext; simp) fun _ _ => rfl)
      have hext : ∀ r : Fin J.length, ∀ k : ι, p k ≠ .unknown →
          (J[r.val]'r.isLt).viewAfterStar k = p k := fun r k hnu => by
        rw [(hentry r.val r.isLt).2.2 k]
        have h1 : k ≠ (J[r.val]'r.isLt).coord := fun h =>
          hnu (h ▸ hunk _ (List.getElem_mem r.isLt))
        have h2 : k ∉ (J.take r.val).map (·.coord) := fun hm => by
          obtain ⟨e', he', rfl⟩ := List.mem_map.mp hm
          exact hnu (hunk e' (List.mem_of_mem_take he'))
        simp only [h1, h2, ↓reduceIte]
      have hbranch : ∀ r : Fin J.length,
          (∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
            if FixingConsistent ρ (J[r.val]'r.isLt).viewAfterStar then
              expectCappedQueries cap x (cont (J[r.val]'r.isLt))
            else 0) ≤
          ∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
            if FixingConsistent ρ (J[r.val]'r.isLt).viewAfterStar then
              (1 + (min m (viewUnknown (J[r.val]'r.isLt).viewAfterStar).card : ℝ) * α * (cap : ℝ) +
                ((idealGeneralStepsAux (Fintype.card ι + 1) T M A p x ρ : ℝ) - 1) *
                  ((d_ffo : ℝ) + 1))
            else 0 := by
        intro r
        set e := J[r.val]'r.isLt
        by_cases hreach : ∃ ρ₀ : PartialFixing ι,
            condFixingPartialWeight μ x p ρ₀ ≠ 0 ∧ FixingConsistent ρ₀ e.viewAfterStar
        · obtain ⟨ρ₀, hW0, hc0⟩ := hreach
          obtain ⟨_, hcomp0⟩ := fixing_of_condFixingPartialWeight_ne_zero hW0
          obtain ⟨hinv_e, hdir_e, hv_e⟩ := hentry r.val r.isLt
          change ∀ k : ι, e.viewAfterStar k =
            if k = e.coord then TriState.star
            else if k ∈ (J.take r.val).map (·.coord) then TriState.zero else p k at hv_e
          have hpre_x : ∀ s (hs : s < r.val), x (J[s]'(lt_trans hs r.isLt)).coord = 0 := by
            intro s hs
            by_contra hx0
            have hx1 : x (J[s]'(lt_trans hs r.isLt)).coord = 1 :=
              (zmod2_eq_zero_or_one _).resolve_left hx0
            have hne : (J[s]'(lt_trans hs r.isLt)).coord ≠ e.coord := by
              intro heq
              have hinj := List.nodup_iff_injective_getElem.mp hnd
              have hlen : (J.map (·.coord)).length = J.length := List.length_map ..
              have heq' : (J.map (·.coord))[s]'(by rw [hlen]; exact lt_trans hs r.isLt) =
                  (J.map (·.coord))[r.val]'(by rw [hlen]; exact r.isLt) := by simpa using heq
              have hfin : (⟨s, by rw [hlen]; exact lt_trans hs r.isLt⟩ :
                  Fin (J.map (·.coord)).length) = ⟨r.val, by rw [hlen]; exact r.isLt⟩ := hinj heq'
              exact (ne_of_lt hs) (congrArg (Fin.val : Fin (J.map (·.coord)).length → ℕ) hfin)
            have hmem : (J[s]'(lt_trans hs r.isLt)).coord ∈ (J.take r.val).map (·.coord) :=
              List.mem_map.mpr ⟨J[s]'(lt_trans hs r.isLt), by
                rw [List.mem_iff_getElem]
                exact ⟨s, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩, rfl⟩
            have hρ0 : ρ₀ (J[s]'(lt_trans hs r.isLt)).coord = .zero :=
              (hc0 _).1 (by rw [hv_e]; simp only [hne, hmem, ↓reduceIte])
            have hρs := hcomp0 _ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, hunk _ (List.getElem_mem (lt_trans hs r.isLt))⟩) hx1
            rw [hρ0] at hρs; exact FixingVal.noConfusion hρs
          obtain ⟨hx_sp, hxz_e, _, _⟩ := (hx_spec x hxA hxz).1 r.val r.isLt hpre_x
          obtain ⟨hxH, hdir_b⟩ := entry_child_hyperplane hx_sp hdir_e
          set tChild := if dotProduct e.query x = 0 then e.child₀ else e.child₁
          set M' := e.spanBefore ⊔ Submodule.span (ZMod 2) {e.query}
          set Ab := e.spaceBefore ⊓ ParityTree.parityHyperplane e.query
            (if dotProduct e.query x = 0 then 0 else 1)
          have hcont_le : expectCappedQueries cap x (cont e) ≤
              1 + expectCappedQueries cap x
                (convertGeneralDistAux μ ffo m tChild M' Ab e.viewAfterStar) := by
            have h1 := expectCappedQueries_nodeRandTree_le cap e.query
              (convertGeneralDistAux μ ffo m e.child₀ M'
                (e.spaceBefore ⊓ ParityTree.parityHyperplane e.query 0) e.viewAfterStar)
              (convertGeneralDistAux μ ffo m e.child₁ M'
                (e.spaceBefore ⊓ ParityTree.parityHyperplane e.query 1) e.viewAfterStar) x
            refine h1.trans_eq ?_
            simp only [tChild, Ab]; split_ifs <;> rfl
          have hih := ih tChild M' Ab e.viewAfterStar hinv_e hdir_b ⟨hx_sp, hxH⟩ hxz_e
          have hcomb : expectCappedQueries cap x (cont e) ≤
              1 + ((min m (viewUnknown e.viewAfterStar).card : ℝ) * α * (cap : ℝ) +
                (∑ ρ', condFixingPartialWeight μ x e.viewAfterStar ρ' *
                  (idealGeneralStepsAux (Fintype.card ι + 1) tChild M' Ab e.viewAfterStar x ρ'
                    : ℝ)) * ((d_ffo : ℝ) + 1)) := by linarith
          have hstep1 :
              (∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
                if FixingConsistent ρ e.viewAfterStar then
                  expectCappedQueries cap x (cont e) else 0) ≤
              ∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
                if FixingConsistent ρ e.viewAfterStar then
                  (1 + (min m (viewUnknown e.viewAfterStar).card : ℝ) * α * (cap : ℝ) +
                    (∑ ρ', condFixingPartialWeight μ x e.viewAfterStar ρ' *
                      (idealGeneralStepsAux (Fintype.card ι +
                        1) tChild M' Ab e.viewAfterStar x ρ' : ℝ)) *
                      ((d_ffo : ℝ) + 1))
                else 0 :=
            Finset.sum_le_sum fun ρ _ => mul_le_mul_of_nonneg_left (by
              split_ifs
              · linarith
              · exact le_rfl) (condFixingPartialWeight_nonneg _ _ _ _)
          refine hstep1.trans_eq ?_
          have hsplit :
              (∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
                if FixingConsistent ρ e.viewAfterStar then
                  (1 + (min m (viewUnknown e.viewAfterStar).card : ℝ) * α * (cap : ℝ) +
                    (∑ ρ', condFixingPartialWeight μ x e.viewAfterStar ρ' *
                      (idealGeneralStepsAux (Fintype.card ι +
                        1) tChild M' Ab e.viewAfterStar x ρ' : ℝ)) *
                      ((d_ffo : ℝ) + 1))
                else 0) =
              (∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
                if FixingConsistent ρ e.viewAfterStar then
                  (1 + (min m (viewUnknown e.viewAfterStar).card : ℝ) * α * (cap : ℝ)) else 0) +
              (∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
                if FixingConsistent ρ e.viewAfterStar then
                  ∑ ρ', condFixingPartialWeight μ x e.viewAfterStar ρ' *
                    ((idealGeneralStepsAux (Fintype.card ι +
                      1) tChild M' Ab e.viewAfterStar x ρ' : ℝ) *
                      ((d_ffo : ℝ) + 1))
                else 0) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun ρ _ => ?_
            split_ifs
            · rw [Finset.sum_mul]; simp_rw [mul_assoc]; ring
            · ring
          have hext_e : ∀ k : ι, p k ≠ .unknown → e.viewAfterStar k = p k := hext r
          rw [hsplit, condFixingPartialWeight_tower μ x hext_e, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          by_cases hW : condFixingPartialWeight μ x p ρ = 0
          · simp [hW]
          · by_cases hce : FixingConsistent ρ e.viewAfterStar
            · obtain ⟨_, hcomp⟩ := fixing_of_condFixingPartialWeight_ne_zero hW
              have hfs : firstStarEntry ρ J = some e := by
                rw [firstStarEntry_some_iff ρ J hnd e]
                refine ⟨r.val, r.isLt, rfl, (hce _).2 (by rw [hv_e]; simp), fun s hs => ?_⟩
                have hne : (J[s]'(lt_trans hs r.isLt)).coord ≠ e.coord := by
                  intro heq
                  have hinj := List.nodup_iff_injective_getElem.mp hnd
                  have hlen : (J.map (·.coord)).length = J.length := List.length_map ..
                  have heq' : (J.map (·.coord))[s]'(by rw [hlen]; exact lt_trans hs r.isLt) =
                      (J.map (·.coord))[r.val]'(by rw [hlen]; exact r.isLt) := by simpa using heq
                  have hfin : (⟨s, by rw [hlen]; exact lt_trans hs r.isLt⟩ :
                      Fin (J.map (·.coord)).length) = ⟨r.val, by rw [hlen]; exact r.isLt⟩ :=
                    hinj heq'
                  exact (ne_of_lt hs) (congrArg (Fin.val : Fin (J.map (·.coord)).length → ℕ) hfin)
                have hmem : (J[s]'(lt_trans hs r.isLt)).coord ∈ (J.take r.val).map (·.coord) :=
                  List.mem_map.mpr ⟨J[s]'(lt_trans hs r.isLt), by
                    rw [List.mem_iff_getElem]
                    exact ⟨s, by rw [List.length_take]; omega, by rw [List.getElem_take]⟩, rfl⟩
                exact (hce _).1 (by rw [hv_e]; simp only [hne, hmem, ↓reduceIte])
              have hK_eq : idealGeneralStepsAux (Fintype.card ι + 1) T M A p x ρ =
                  1 + idealGeneralStepsAux (Fintype.card ι +
                    1) tChild M' Ab e.viewAfterStar x ρ := by
                rw [idealGeneralStepsAux_succ]
                simp only [show (buildList T M A p).1 = J from rfl, hJ, ↓reduceIte, hfs,
                  Option.elim_some]
                congr 1
                have hu_lt : (viewUnknown e.viewAfterStar).card < (viewUnknown p).card :=
                  viewUnknown_afterStar_card_lt r.isLt hunk hv_e
                have hu_le : (viewUnknown p).card ≤ Fintype.card ι := Finset.card_le_univ _
                have hcomp_e : ∀ j ∈ viewUnknown e.viewAfterStar, x j = 1 → ρ j = .star := by
                  intro j hj
                  have hu' := (Finset.mem_filter.mp hj).2
                  rw [hv_e j] at hu'
                  by_cases h1 : j = e.coord
                  · simp only [h1, ↓reduceIte] at hu'; exact TriState.noConfusion hu'
                  · by_cases h2 : j ∈ (J.take r.val).map (·.coord)
                    · simp only [h1, h2, ↓reduceIte] at hu'; exact TriState.noConfusion hu'
                    · simp only [h1, h2, ↓reduceIte] at hu'
                      exact hcomp j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'⟩)
                exact idealGeneralStepsAux_eq_of_lt (Fintype.card ι) (Fintype.card ι + 1)
                  tChild M' Ab e.viewAfterStar x ρ hinv_e hdir_b ⟨hx_sp, hxH⟩ hxz_e hcomp_e
                  (by omega) (by omega)
              have hK_sub : ((idealGeneralStepsAux (Fintype.card ι + 1) T M A p x ρ : ℝ) - 1) =
                  (idealGeneralStepsAux (Fintype.card ι +
                    1) tChild M' Ab e.viewAfterStar x ρ : ℝ) := by
                rw [hK_eq]; push_cast; ring
              simp only [hce, ↓reduceIte, hK_sub]; ring
            · simp [hce]
        · push Not at hreach
          have h0L : (∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
              if FixingConsistent ρ e.viewAfterStar then
                expectCappedQueries cap x (cont e) else 0) = 0 :=
            Finset.sum_eq_zero fun ρ _ => by
              by_cases hW : condFixingPartialWeight μ x p ρ = 0
              · simp [hW]
              · simp [hreach ρ hW]
          rw [h0L]
          refine Finset.sum_nonneg fun ρ _ => ?_
          by_cases hW : condFixingPartialWeight μ x p ρ = 0
          · simp [hW]
          · simp [hreach ρ hW]
      have hloop_bd :
          (∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
              match firstStarEntry ρ J with
              | some e => expectCappedQueries cap x (cont e)
              | none => 0) ≤
            ((min (m + 1) (viewUnknown p).card : ℝ) - 1) * α * (cap : ℝ) +
              (∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
                (idealGeneralStepsAux (Fintype.card ι + 1) T M A p x ρ : ℝ)) *
                ((d_ffo : ℝ) + 1) - (d_ffo : ℝ) := by
        have hpartL :
            (∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
                match firstStarEntry ρ J with
                | some e => expectCappedQueries cap x (cont e)
                | none => 0) =
              ∑ r : Fin J.length, ∑ ρ : PartialFixing ι, condFixingPartialWeight μ x p ρ *
                if FixingConsistent ρ (J[r.val]'r.isLt).viewAfterStar then
                  expectCappedQueries cap x (cont (J[r.val]'r.isLt)) else 0 := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun ρ _ => ?_
          by_cases hW : condFixingPartialWeight μ x p ρ = 0
          · simp [hW]
          · obtain ⟨hcp, _⟩ := fixing_of_condFixingPartialWeight_ne_zero hW
            rw [match_firstStarEntry_eq_sum hnd (fun r hr => (hentry r hr).2.2) hcp]
            simp only [ite_self, add_zero, Finset.mul_sum]
        rw [hpartL]
        refine (Finset.sum_le_sum fun r _ => hbranch r).trans ?_
        rw [Finset.sum_comm]
        have hterm_le : ∀ ρ : PartialFixing ι,
            (∑ r : Fin J.length, condFixingPartialWeight μ x p ρ *
              if FixingConsistent ρ (J[r.val]'r.isLt).viewAfterStar then
                (1 + (min m (viewUnknown (J[r.val]'r.isLt).viewAfterStar).card : ℝ) * α *
                    (cap : ℝ) +
                  ((idealGeneralStepsAux (Fintype.card ι + 1) T M A p x ρ : ℝ) - 1) *
                    ((d_ffo : ℝ) + 1))
              else 0) ≤
            condFixingPartialWeight μ x p ρ *
              (((min (m + 1) (viewUnknown p).card : ℝ) - 1) * α * (cap : ℝ) +
                (idealGeneralStepsAux (Fintype.card ι + 1) T M A p x ρ : ℝ) * ((d_ffo : ℝ) + 1) -
                  (d_ffo : ℝ)) := by
          intro ρ
          by_cases hW : condFixingPartialWeight μ x p ρ = 0
          · simp [hW]
          · obtain ⟨hcp, _⟩ := fixing_of_condFixingPartialWeight_ne_zero hW
            rw [← Finset.mul_sum]
            refine mul_le_mul_of_nonneg_left ?_ (condFixingPartialWeight_nonneg _ _ _ _)
            have hle_min : ∀ r : Fin J.length,
                (min m (viewUnknown (J[r.val]'r.isLt).viewAfterStar).card : ℝ) ≤
                  (min (m + 1) (viewUnknown p).card : ℝ) - 1 := fun r => by
              have hlt := viewUnknown_afterStar_card_lt r.isLt hunk (hentry r.val r.isLt).2.2
              have hnat : min m (viewUnknown (J[r.val]'r.isLt).viewAfterStar).card + 1 ≤
                  min (m + 1) (viewUnknown p).card := by omega
              have hr : (min m (viewUnknown (J[r.val]'r.isLt).viewAfterStar).card : ℝ) + 1 ≤
                  (min (m + 1) (viewUnknown p).card : ℝ) := by exact_mod_cast hnat
              linarith
            have hstep := Finset.sum_le_sum fun (r : Fin J.length) (_ : r ∈ Finset.univ) => show
                (if FixingConsistent ρ (J[r.val]'r.isLt).viewAfterStar then
                  (1 + (min m (viewUnknown (J[r.val]'r.isLt).viewAfterStar).card : ℝ) * α *
                      (cap : ℝ) +
                    ((idealGeneralStepsAux (Fintype.card ι + 1) T M A p x ρ : ℝ) - 1) *
                      ((d_ffo : ℝ) + 1)) else 0) ≤
                (if FixingConsistent ρ (J[r.val]'r.isLt).viewAfterStar then
                  (((min (m + 1) (viewUnknown p).card : ℝ) - 1) * α * (cap : ℝ) +
                    (idealGeneralStepsAux (Fintype.card ι + 1) T M A p x ρ : ℝ) *
                      ((d_ffo : ℝ) + 1) - (d_ffo : ℝ)) else 0) by
              split_ifs
              · have hmul : (min m (viewUnknown (J[r.val]'r.isLt).viewAfterStar).card : ℝ) *
                    (α * (cap : ℝ)) ≤
                    ((min (m + 1) (viewUnknown p).card : ℝ) - 1) * (α * (cap : ℝ)) :=
                  mul_le_mul_of_nonneg_right (hle_min r) (by positivity)
                linarith
              · exact le_rfl
            refine hstep.trans ?_
            have hm := (match_firstStarEntry_eq_sum hnd (fun r hr => (hentry r hr).2.2) hcp
              (fun _ => ((min (m + 1) (viewUnknown p).card : ℝ) - 1) * α * (cap : ℝ) +
                (idealGeneralStepsAux (Fintype.card ι + 1) T M A p x ρ : ℝ) *
                  ((d_ffo : ℝ) + 1) - (d_ffo : ℝ)) 0).symm
            simp only [ite_self, add_zero] at hm
            rw [hm]
            cases hfs : firstStarEntry ρ J with
            | some _ => exact le_rfl
            | none =>
              have hK1 : idealGeneralStepsAux (Fintype.card ι + 1) T M A p x ρ = 1 := by
                simp [idealGeneralStepsAux_succ, show (buildList T M A p).1 = J from rfl, hJ, hfs]
              have hmin1 : (1 : ℝ) ≤ (min (m + 1) (viewUnknown p).card : ℝ) := by
                exact_mod_cast (show 1 ≤ min (m + 1) (viewUnknown p).card by omega)
              have hnn1 : 0 ≤ ((min (m + 1) (viewUnknown p).card : ℝ) - 1) * α * (cap : ℝ) :=
                mul_nonneg (mul_nonneg (by linarith) hα) (Nat.cast_nonneg _)
              rw [hK1, Nat.cast_one, one_mul]
              linarith
        refine (Finset.sum_le_sum fun ρ _ => hterm_le ρ).trans_eq ?_
        have hrew : ∀ ρ : PartialFixing ι,
            condFixingPartialWeight μ x p ρ *
              (((min (m + 1) (viewUnknown p).card : ℝ) - 1) * α * (cap : ℝ) +
                (idealGeneralStepsAux (Fintype.card ι + 1) T M A p x ρ : ℝ) * ((d_ffo : ℝ) + 1) -
                  (d_ffo : ℝ)) =
            condFixingPartialWeight μ x p ρ *
              (((min (m + 1) (viewUnknown p).card : ℝ) - 1) * α * (cap : ℝ) - (d_ffo : ℝ)) +
            (condFixingPartialWeight μ x p ρ *
              (idealGeneralStepsAux (Fintype.card ι + 1) T M A p x ρ : ℝ)) * ((d_ffo : ℝ) + 1) :=
          fun _ => by ring
        simp_rw [hrew, Finset.sum_add_distrib, ← Finset.sum_mul,
          sum_condFixingPartialWeight_eq_one, one_mul]
        ring
      have hffo_cap :
          (ffo J.length).pointwiseErr (firstOne J.length) (fun r => x (coords r)) * (cap : ℝ) ≤
            α * (cap : ℝ) :=
        mul_le_mul_of_nonneg_right hffo_le (Nat.cast_nonneg _)
      refine hcomp_q.trans ?_
      rw [hloop_eq]
      have hm1 : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
      rw [hm1]
      linarith

end GeneralCompressionCore

/-! ### Canonical `FFO` Solver Family -/

/-- Canonical `α`-error randomized parity tree family for `FFO_m` (`m ≤ n`), attaining depth
`≤ ⌊24 * (log₂(n + 2) + log₂(1 / α) + 3)⌋₊` for every `m : ℕ`. -/
noncomputable def ffoTree (n : ℕ) (α : ℝ) (hα0 : 0 < α) (m : ℕ) :
    RandParityTree (Fin m) (Option (Fin m)) :=
  if m ≤ n then
    (exists_computes_depth_eq_randComplexity (le_of_lt hα0) (firstOne m)).choose
  else
    RandParityTree.pure (.leaf none)

theorem ffoTree_computes {n : ℕ} {α : ℝ} (hα0 : 0 < α) {m : ℕ} (hm : m ≤ n) :
    (ffoTree n α hα0 m).Computes α (firstOne m) := by
  simp only [ffoTree, hm, ↓reduceIte]
  exact (exists_computes_depth_eq_randComplexity (le_of_lt hα0) (firstOne m)).choose_spec.1

theorem ffoTree_depth_le {n : ℕ} {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (m : ℕ) :
    (ffoTree n α hα0 m).depth ≤
      Nat.floor (24 * (Real.logb 2 (n + 2 : ℝ) + Real.logb 2 (1 / α) + 3)) := by
  by_cases hm : m ≤ n
  · simp only [ffoTree, hm, ↓reduceIte]
    rw [(exists_computes_depth_eq_randComplexity (le_of_lt hα0) (firstOne m)).choose_spec.2]
    refine Nat.le_floor ?_
    have hamp := amplification_trick m hα0 hα1
    have hlog : Real.logb 2 (m + 2 : ℝ) ≤ Real.logb 2 (n + 2 : ℝ) :=
      Real.logb_le_logb_of_le (by norm_num) (by positivity)
        (by exact_mod_cast Nat.add_le_add_right hm 2)
    linarith
  · simp only [ffoTree, hm, ↓reduceIte]
    have h0 :
        (RandParityTree.pure
          (ParityTree.leaf none : ParityTree (Fin m) (Option (Fin m)))).depth = 0 := by
      rw [← Nat.le_zero, RandParityTree.depth_le_iff]
      intro T hT
      rw [RandParityTree.toPMF_pure, PMF.mem_support_pure_iff] at hT
      simp [hT]
    rw [h0]
    exact Nat.zero_le _

end Papers.arxiv_2412_06552
