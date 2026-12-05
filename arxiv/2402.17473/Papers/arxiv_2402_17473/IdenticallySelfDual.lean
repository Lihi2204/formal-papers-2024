module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mahdi Ebrahimi, "A new class of
   bi-transversal matroids", arXiv:2402.17473, https://arxiv.org/abs/2402.17473. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17473.Defs

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card

/-!
# Identically Self-Dual Transversal Matroid `TM(G)` (`arXiv:2402.17473`, Theorem 1.1(a))

Formalizes Theorem 1.1(a) (`\label{main}` part a) of Mahdi Ebrahimi, *A new class of
bi-transversal matroids* (`a-new-class.tex`, `arXiv:2402.17473`).

## Main declarations

- `TM_rk_eq_maxLabelingHeight`: `(TM G).rk X = maxLabelingHeight G X` for every `X ⊆ groundSet G`.
- `isMatroidRankOn_maxLabelingHeight`: `maxLabelingHeight G` satisfies `Matroid.IsMatroidRankOn`
  on `groundSet G`.
- `ofSubmodularRank_maxLabelingHeight_eq_TM`: the matroid constructed from the rank function
  `maxLabelingHeight G` equals `TM G`.
- `TM_isTransversalMatroid`: `TM G` is a transversal matroid (`IsTransversalMatroid (TM G)`).
- `TM_rank`, `TM_eRank`: `(TM G).rank = E(G).ncard` and `(TM G).eRank = E(G).ncard`.
- `TM_compl_isBase_of_isBase`: if `B` is a base of `TM G`, then `groundSet G \ B` is also a base.
- `TM_dual_eq_self`: `TM G` is identically self-dual (`(TM G)✶ = TM G`).

## Source correspondence

- Section 1 & Section 2 (`a-new-class.tex`, lines 81–85, 109–135):
  - Proof of Theorem 1.1(a) (`\label{main}` part a). At line 129, when `X` is non-initial in `ℕ`
    at vertex `v_i`, the formal proof selects `|F_i|` elements directly from `{j | (v_i, j) ∈ X}`
    (guaranteed by `|F_i| ≤ alphaVec X v_i`).
-/

public section

open Set Function
open scoped Graph Matroid

namespace Papers.arxiv_2402_17473

section RankFormula

variable {α : Type*} {β : Type*}

/-- Upper bound `(TM G).rk X ≤ maxLabelingHeight G X` for `X ⊆ groundSet G`: any basis `B` of `X`
in `TM G` induces a labeling wrt `alphaVec X` of height `B.ncard`. -/
private lemma TM_rk_le_maxLabelingHeight {G : Graph α β} [Finite E(G)]
    {X : Set (α × ℕ)} (hX : X ⊆ groundSet G) :
    (TM G).rk X ≤ maxLabelingHeight G X := by
  classical
  have hXE : X ⊆ (TM G).E := by rwa [TM_ground]
  obtain ⟨B, hB⟩ := (TM G).exists_isBasis X hXE
  obtain ⟨hBG, g, hg_inj, hg_mem⟩ := TM_indep_iff G |>.mp hB.indep
  let φ : E(G) → Option α := fun e ↦ if h : ∃ b : B, g b = e then some h.choose.1.1 else none
  have hφ : IsLabeling G (alphaVec X) φ := by
    rw [isLabeling_iff_ncard]
    refine ⟨fun e v hv ↦ ?_, fun v _ ↦ ?_⟩
    · dsimp only [φ] at hv
      split_ifs at hv with h
      obtain rfl := Option.some.inj hv
      have hmem := (mem_edgeFamily _ _ _).mp (hg_mem h.choose)
      rw [h.choose_spec] at hmem
      exact hmem.2
    · rw [alphaVec_def]
      let f : E(G) → ℕ := fun e ↦ if h : ∃ b : B, g b = e then h.choose.1.2 else 0
      refine Set.ncard_le_ncard_of_injOn f (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ hfe ↦ ?_)
        (finite_fiber_of_subset_groundSet hX v)
      · change φ e = some v at he
        dsimp only [φ] at he
        split_ifs at he with h
        obtain rfl := Option.some.inj he
        dsimp only [f]
        split_ifs
        exact hB.subset h.choose.2
      · change φ e₁ = some v at he₁
        change φ e₂ = some v at he₂
        dsimp only [φ] at he₁ he₂
        split_ifs at he₁ with h₁
        split_ifs at he₂ with h₂
        have hv₁ : h₁.choose.1.1 = v := Option.some.inj he₁
        have hv₂ : h₂.choose.1.1 = v := Option.some.inj he₂
        dsimp only [f] at hfe
        have hfe' : h₁.choose.1.2 = h₂.choose.1.2 := by
          split_ifs at hfe
          exact hfe
        have hpair : h₁.choose.1 = h₂.choose.1 := Prod.ext (hv₁.trans hv₂.symm) hfe'
        have hsub : h₁.choose = h₂.choose := Subtype.ext hpair
        calc
          e₁ = g h₁.choose := h₁.choose_spec.symm
          _ = g h₂.choose := congrArg g hsub
          _ = e₂ := h₂.choose_spec
  have hrange : {e : E(G) | (φ e).isSome} = Set.range g := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_range, φ]
    split_ifs with h
    · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
    · simp only [Option.isSome_none, Bool.false_eq_true, false_iff]
      exact h
  have hht : labelingHeight G φ = B.ncard := by
    rw [labelingHeight_def, hrange, Set.ncard_range_of_injective hg_inj, Nat.card_coe_set_eq]
  calc
    (TM G).rk X = B.ncard := hB.rk_eq_ncard
    _ = labelingHeight G φ := hht.symm
    _ ≤ maxLabelingHeight G X := labelingHeight_le_maxLabelingHeight X hφ

/-- Construct an independent subset `I ⊆ X` of `TM G` with `I.ncard = labelingHeight G φ` from
any labeling `φ` with respect to `alphaVec X`. -/
private lemma indep_of_isLabeling {G : Graph α β} [Finite E(G)]
    {X : Set (α × ℕ)} (hX : X ⊆ groundSet G) {φ : E(G) → Option α}
    (hφ : IsLabeling G (alphaVec X) φ) :
    ∃ I ⊆ X, (TM G).Indep I ∧ I.ncard = labelingHeight G φ := by
  classical
  let E_v : α → Set E(G) := fun v ↦ {e : E(G) | φ e = some v}
  let X_v : α → Set ℕ := fun v ↦ {i : ℕ | (v, i) ∈ X}
  have hE_fin : ∀ v, (E_v v).Finite := fun v ↦ Set.toFinite _
  have hX_fin : ∀ v, (X_v v).Finite := fun v ↦ finite_fiber_of_subset_groundSet hX v
  let eE : ∀ v, E_v v ≃ Fin (Nat.card (E_v v)) := fun v ↦
    @Finite.equivFin (E_v v) (hE_fin v).to_subtype
  let eX : ∀ v, X_v v ≃ Fin (Nat.card (X_v v)) := fun v ↦
    @Finite.equivFin (X_v v) (hX_fin v).to_subtype
  have hφ_inc : ∀ e v, φ e = some v → G.Inc e.1 v := (isLabeling_def G (alphaVec X) φ).mp hφ |>.1
  have hcard_le : ∀ {e : E(G)} {v : α}, φ e = some v →
      Nat.card (E_v v) ≤ Nat.card (X_v v) := by
    intro e v hv
    have hvV : v ∈ V(G) := (hφ_inc e v hv).vertex_mem
    have hnc := (isLabeling_iff_ncard.mp hφ).2 v hvV
    rw [alphaVec_def] at hnc
    simpa only [E_v, X_v, Nat.card_coe_set_eq] using hnc
  let fiberInj : ∀ v, Nat.card (E_v v) ≤ Nat.card (X_v v) → E_v v → X_v v :=
    fun v hle e ↦ (eX v).symm ⟨(eE v e).1, lt_of_lt_of_le (eE v e).2 hle⟩
  have hfiber_inj : ∀ {v₁ v₂ : α} (hv : v₁ = v₂)
      {h₁ : Nat.card (E_v v₁) ≤ Nat.card (X_v v₁)}
      {h₂ : Nat.card (E_v v₂) ≤ Nat.card (X_v v₂)}
      {a₁ : E_v v₁} {a₂ : E_v v₂},
      (fiberInj v₁ h₁ a₁).1 = (fiberInj v₂ h₂ a₂).1 → a₁.1 = a₂.1 := by
    intro v₁ v₂ hv h₁ h₂ a₁ a₂ ha
    subst hv
    have hsub := (eX v₁).symm.injective (Subtype.ext ha)
    have hval : ((eE v₁) a₁).1 = ((eE v₁) a₂).1 := Fin.mk.inj hsub
    have heq' := (eE v₁).injective (Fin.ext hval)
    exact congrArg Subtype.val heq'
  let Dom := {e : E(G) | (φ e).isSome}
  let ι : Dom → α × ℕ := fun e ↦
    let hex := Option.isSome_iff_exists.mp e.2
    let v := hex.choose
    let hv : φ e.1 = some v := hex.choose_spec
    (v, (fiberInj v (hcard_le hv) ⟨e.1, hv⟩).1)
  have hι_mem : ∀ e : Dom, ι e ∈ X := fun e ↦ by
    let hex := Option.isSome_iff_exists.mp e.2
    exact (fiberInj _ (hcard_le hex.choose_spec) ⟨e.1, hex.choose_spec⟩).2
  have hι_inc : ∀ e : Dom, G.Inc e.1.1 (ι e).1 := fun e ↦
    hφ_inc e.1 _ (Option.isSome_iff_exists.mp e.2).choose_spec
  have hι_inj : Injective ι := by
    intro e₁ e₂ heq
    have hv : (Option.isSome_iff_exists.mp e₁.2).choose =
        (Option.isSome_iff_exists.mp e₂.2).choose := congrArg Prod.fst heq
    have h1 := hcard_le (Option.isSome_iff_exists.mp e₁.2).choose_spec
    have h2 := hcard_le (Option.isSome_iff_exists.mp e₂.2).choose_spec
    have hsnd : (fiberInj _ h1 ⟨e₁.1, _⟩).1 = (fiberInj _ h2 ⟨e₂.1, _⟩).1 := congrArg Prod.snd heq
    exact Subtype.ext (hfiber_inj hv (h₁ := h1) (h₂ := h2) hsnd)
  refine ⟨Set.range ι, Set.range_subset_iff.mpr hι_mem, ?_, ?_⟩
  · rw [TM_indep_iff]
    refine ⟨(Set.range_subset_iff.mpr hι_mem).trans hX, ?_⟩
    rw [Matroid.isPartialTransversal_def]
    let pre : Set.range ι → Dom := fun p ↦ p.2.choose
    have hpre_spec : ∀ p : Set.range ι, ι (pre p) = p.1 := fun p ↦ p.2.choose_spec
    refine ⟨fun p ↦ (pre p).1, fun p₁ p₂ hp ↦ ?_, fun p ↦ ?_⟩
    · have hdom : pre p₁ = pre p₂ := Subtype.ext hp
      exact Subtype.ext ((hpre_spec p₁).symm.trans ((congrArg ι hdom).trans (hpre_spec p₂)))
    · rw [mem_edgeFamily]
      refine ⟨hX ((hpre_spec p) ▸ hι_mem (pre p)), ?_⟩
      simpa only [← hpre_spec p] using hι_inc (pre p)
  · rw [Set.ncard_range_of_injective hι_inj, Nat.card_coe_set_eq, labelingHeight_def]

/-- Rank function identity for `TM G`: for every `X ⊆ groundSet G`,
`(TM G).rk X = maxLabelingHeight G X`. -/
theorem TM_rk_eq_maxLabelingHeight {G : Graph α β} [Finite E(G)]
    {X : Set (α × ℕ)} (hX : X ⊆ groundSet G) :
    (TM G).rk X = maxLabelingHeight G X := by
  refine le_antisymm (TM_rk_le_maxLabelingHeight hX) ?_
  obtain ⟨φ, hφ, hht⟩ := exists_isLabeling_height_eq_maxLabelingHeight G X
  obtain ⟨I, hIX, hIind, hIcard⟩ := indep_of_isLabeling hX hφ
  calc
    maxLabelingHeight G X = labelingHeight G φ := hht.symm
    _ = I.ncard := hIcard.symm
    _ = (TM G).rk I := hIind.rk_eq_ncard.symm
    _ ≤ (TM G).rk X := (TM G).rk_mono hIX

/-- `maxLabelingHeight G` satisfies the matroid rank axioms on `groundSet G`. -/
theorem isMatroidRankOn_maxLabelingHeight (G : Graph α β) [Finite E(G)] :
    Matroid.IsMatroidRankOn (groundSet G) (maxLabelingHeight G) := by
  have hrk := Matroid.isMatroidRankOn_rk (TM G)
  rw [TM_ground] at hrk
  rw [Matroid.isMatroidRankOn_def]
  refine ⟨?_, fun X hX e he ↦ ?_, fun X hX Y hY ↦ ?_⟩
  · simpa [TM_rk_eq_maxLabelingHeight (empty_subset (groundSet G))] using hrk.empty
  · rw [← TM_rk_eq_maxLabelingHeight hX, ← TM_rk_eq_maxLabelingHeight (insert_subset he hX)]
    exact ⟨hrk.le_insert hX he, hrk.insert_le hX he⟩
  · rw [← TM_rk_eq_maxLabelingHeight (inter_subset_left.trans hX),
      ← TM_rk_eq_maxLabelingHeight (union_subset hX hY),
      ← TM_rk_eq_maxLabelingHeight hX, ← TM_rk_eq_maxLabelingHeight hY]
    exact hrk.submod hX hY

/-- The matroid on `groundSet G` induced by the rank function `maxLabelingHeight G` coincides
with `TM G`. -/
theorem ofSubmodularRank_maxLabelingHeight_eq_TM (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    Matroid.ofSubmodularRank (groundSet_finite G) (maxLabelingHeight G)
      (isMatroidRankOn_maxLabelingHeight G) = TM G := by
  let _ : (TM G).Finite := TM_finite G
  refine Matroid.ext_indep (by simp [TM_ground]) fun I hI ↦ ?_
  rw [Matroid.ofSubmodularRank_ground] at hI
  rw [Matroid.ofSubmodularRank_indep_iff, and_iff_right hI, ← TM_rk_eq_maxLabelingHeight hI]
  conv_rhs => rw [Matroid.eq_ofSubmodularRank (TM G)]
  rw [Matroid.ofSubmodularRank_indep_iff, TM_ground, and_iff_right hI]

end RankFormula

section IdenticallySelfDual

variable {α : Type*} {β : Type*}

/-- `TM G` is a transversal matroid (presented by `edgeFamily G`). -/
theorem TM_isTransversalMatroid (G : Graph α β) [Finite E(G)] :
    IsTransversalMatroid (TM G) :=
  IsTransversalMatroid.of_family (edgeFamily G) (by rw [TM_ground, TM_def])

/-- The matroid `TM G` has natural-number rank `E(G).ncard`. -/
@[simp]
theorem TM_rank (G : Graph α β) [Finite E(G)] :
    (TM G).rank = E(G).ncard := by
  have hle : (TM G).rank ≤ E(G).ncard := by
    rw [TM_def]
    simpa only [Nat.card_coe_set_eq] using
      Matroid.transversalMatroid_rank_le (groundSet G) (edgeFamily G)
  have hge : E(G).ncard ≤ (TM G).rank := by
    let o : G.Orientation := Graph.Orientation.ofEdgeEnds G
    let φ : E(G) → Option α := fun e ↦ some (o.tail e).1
    have hφ : IsLabeling G (alphaVec (groundSet G)) φ := by
      rw [isLabeling_iff_ncard]
      refine ⟨fun e v hv ↦ ?_, fun v hv ↦ ?_⟩
      · obtain rfl := Option.some.inj hv
        exact o.tail_inc e
      · have hset : {e : E(G) | φ e = some v} = {e : E(G) | o.tail e = ⟨v, hv⟩} := by
          ext e
          simp only [Set.mem_ofPred_eq, Option.some.injEq, φ, Subtype.ext_iff]
        rw [hset, ← orientationOutdeg_def, alphaVec_groundSet G hv]
        exact orientationOutdeg_le_degree o ⟨v, hv⟩
    have hht : labelingHeight G φ = E(G).ncard := by
      rw [labelingHeight_def]
      have huniv : {e : E(G) | (φ e).isSome} = Set.univ := by
        ext e
        simp [φ]
      rw [huniv, Set.ncard_univ, Nat.card_coe_set_eq]
    rw [← Matroid.rk_ground, TM_ground, TM_rk_eq_maxLabelingHeight Subset.rfl, ← hht]
    exact labelingHeight_le_maxLabelingHeight (groundSet G) hφ
  exact le_antisymm hle hge

/-- The matroid `TM G` has extended rank `(E(G).ncard : ℕ∞)`. -/
@[simp]
theorem TM_eRank (G : Graph α β) [Finite E(G)] :
    (TM G).eRank = E(G).ncard := by
  rw [← Matroid.cast_rank_eq (TM G), TM_rank]

/-- If `B` is a base of `TM G`, then its complement `groundSet G \ B` is also a base of `TM G`. -/
theorem TM_compl_isBase_of_isBase {G : Graph α β} [Finite V(G)] [Finite E(G)]
    {B : Set (α × ℕ)} (hB : (TM G).IsBase B) :
    (TM G).IsBase (groundSet G \ B) := by
  classical
  cases nonempty_fintype E(G)
  have hBG : B ⊆ groundSet G := by simpa only [TM_ground] using hB.subset_ground
  have hBfin : B.Finite := (groundSet_finite G).subset hBG
  have : Finite B := hBfin.to_subtype
  cases nonempty_fintype B
  have hBcard : B.ncard = E(G).ncard := by rw [hB.ncard_eq_rank, TM_rank]
  obtain ⟨_, g, hg_inj, hg_mem⟩ := TM_indep_iff G |>.mp hB.indep
  have hg_bij : Bijective g := (Fintype.bijective_iff_injective_and_card g).mpr
    ⟨hg_inj, by rw [Set.fintypeCard_eq_ncard, Set.fintypeCard_eq_ncard, hBcard]⟩
  let τ : E(G) ≃ B := (Equiv.ofBijective g hg_bij).symm
  have hτ_mem : ∀ e : E(G), (τ e).1 ∈ groundSet G ∧ G.Inc e.1 (τ e).1.1 := fun e ↦ by
    have hge : g (τ e) = e := (Equiv.ofBijective g hg_bij).apply_symm_apply e
    have hm := hg_mem (τ e)
    rw [hge] at hm
    exact (mem_edgeFamily _ _ _).mp hm
  let o : G.Orientation := Graph.Orientation.ofHead
    (fun e ↦ ⟨(τ e).1.1, ((mem_groundSet _ _).mp (hτ_mem e).1).1⟩) (fun e ↦ (hτ_mem e).2)
  have hindeg_eq : ∀ v : V(G), o.indegree v = alphaVec B v.1 := fun v ↦ by
    rw [o.indegree_def, ← Set.ncard_coe_finset]
    have hset : (↑(Finset.univ.filter fun e : E(G) ↦ o.head e = v) : Set E(G)) =
        {e : E(G) | o.head e = v} := by
      ext e
      simp
    rw [hset, alphaVec_def]
    refine Set.ncard_congr
      (fun e _ ↦ (τ e).1.2)
      (fun e he ↦ by
        have hhead : (o.head e).1 = v.1 := congrArg Subtype.val he
        rw [Graph.Orientation.ofHead_head] at hhead
        have hp : (v.1, (τ e).1.2) = (τ e).1 := Prod.ext hhead.symm rfl
        exact hp ▸ (τ e).2)
      (fun e₁ e₂ he₁ he₂ hsnd ↦ by
        have h1 : (o.head e₁).1 = v.1 := congrArg Subtype.val he₁
        have h2 : (o.head e₂).1 = v.1 := congrArg Subtype.val he₂
        rw [Graph.Orientation.ofHead_head] at h1 h2
        have hτeq : τ e₁ = τ e₂ := Subtype.ext (Prod.ext (h1.trans h2.symm) hsnd)
        exact τ.injective hτeq)
      (fun i hi ↦ ⟨τ.symm ⟨(v.1, i), hi⟩, by
        apply Subtype.ext
        rw [Graph.Orientation.ofHead_head]
        exact congrArg (fun x : B ↦ x.1.1) (τ.apply_symm_apply ⟨(v.1, i), hi⟩),
        by simp⟩)
  have houtdeg_eq : ∀ v : V(G), orientationOutdeg o v = alphaVec (groundSet G \ B) v.1 := fun v ↦ by
    have h1 := o.indegree_add_outdegree_eq_degree v
    have h2 := alphaVec_sdiff_add_alphaVec hBG v.2
    have h3 := hindeg_eq v
    rw [orientationOutdeg_eq_outdegree]
    omega
  let φ : E(G) → Option α := fun e ↦ some (o.tail e).1
  have hφ : IsLabeling G (alphaVec (groundSet G \ B)) φ := by
    rw [isLabeling_iff_ncard]
    refine ⟨fun e v hv ↦ ?_, fun v hv ↦ ?_⟩
    · obtain rfl := Option.some.inj hv
      exact o.tail_inc e
    · have hset : {e : E(G) | φ e = some v} = {e : E(G) | o.tail e = ⟨v, hv⟩} := by
        ext e
        simp only [Set.mem_ofPred_eq, Option.some.injEq, φ, Subtype.ext_iff]
      rw [hset, ← orientationOutdeg_def, houtdeg_eq ⟨v, hv⟩]
  have hht : labelingHeight G φ = E(G).ncard := by
    rw [labelingHeight_def]
    have huniv : {e : E(G) | (φ e).isSome} = Set.univ := by
      ext e
      simp [φ]
    rw [huniv, Set.ncard_univ, Nat.card_coe_set_eq]
  have hrk_ge : E(G).ncard ≤ (TM G).rk (groundSet G \ B) := by
    rw [TM_rk_eq_maxLabelingHeight sdiff_subset, ← hht]
    exact labelingHeight_le_maxLabelingHeight (groundSet G \ B) hφ
  have hsdiff_card : (groundSet G \ B).ncard = E(G).ncard := by
    have hsum := Set.ncard_sdiff_add_ncard_of_subset hBG (groundSet_finite G)
    rw [groundSet_ncard, hBcard] at hsum
    omega
  have hsdiff_sub : groundSet G \ B ⊆ (TM G).E := by
    rw [TM_ground]
    exact sdiff_subset
  obtain ⟨B', hB'⟩ := (TM G).exists_isBasis (groundSet G \ B) hsdiff_sub
  have hB'card : B'.ncard = (groundSet G \ B).ncard := by
    have hle : (TM G).rk (groundSet G \ B) ≤ (groundSet G \ B).ncard :=
      Matroid.rk_le_ncard ((groundSet_finite G).sdiff)
    rw [← hB'.rk_eq_ncard]
    omega
  have hB'eq : B' = groundSet G \ B :=
    Set.eq_of_subset_of_ncard_le hB'.subset hB'card.ge ((groundSet_finite G).sdiff)
  have hind : (TM G).Indep (groundSet G \ B) := hB'eq ▸ hB'.indep
  obtain ⟨B₀, hB₀, hsdiff_B₀⟩ := hind.exists_isBase_superset
  have hB₀_fin : B₀.Finite :=
    (groundSet_finite G).subset (by simpa only [TM_ground] using hB₀.subset_ground)
  have hB₀_card : B₀.ncard ≤ (groundSet G \ B).ncard := by
    rw [hB₀.ncard_eq_rank, TM_rank, hsdiff_card]
  have heq : groundSet G \ B = B₀ := Set.eq_of_subset_of_ncard_le hsdiff_B₀ hB₀_card hB₀_fin
  exact heq ▸ hB₀

/-- `TM G` is identically self-dual, i.e., `(TM G)✶ = TM G`. -/
theorem TM_dual_eq_self (G : Graph α β) [Finite V(G)] [Finite E(G)] :
    (TM G)✶ = TM G := by
  refine Matroid.ext_isBase rfl fun B hB ↦ ?_
  have hBG : B ⊆ groundSet G := by simpa only [Matroid.dual_ground, TM_ground] using hB
  rw [Matroid.dual_isBase_iff (by simpa only [TM_ground] using hBG), TM_ground]
  refine ⟨fun h ↦ ?_, fun h ↦ TM_compl_isBase_of_isBase h⟩
  simpa only [sdiff_sdiff_cancel_left hBG] using TM_compl_isBase_of_isBase h

end IdenticallySelfDual

end Papers.arxiv_2402_17473
