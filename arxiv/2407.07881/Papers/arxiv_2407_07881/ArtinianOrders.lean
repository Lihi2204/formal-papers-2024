module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Nicolaides, Peter Rowley, "The
   deletion order and Coxeter groups", arXiv:2407.07881, https://arxiv.org/abs/2407.07881, DOI:
   https://doi.org/10.1016/j.jalgebra.2025.03.041. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.Coxeter.CompactHyperbolic
public import Papers.arxiv_2407_07881.CoxeterNormalForm
public import TauCeti.GroupTheory.Coxeter.Restriction
public import TauCeti.GroupTheory.Perm.Coxeter

import PaperLib.Combinatorics.CoxeterPoset.WeakOrder
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.FinCases

/-!
# Artinian Deletion Orders and Decomposition Formula

Formalization of Section 6 ("Artinian Orders") of Nicolaides and Rowley,
*The deletion order and Coxeter groups* (`arXiv:2407.07881v1`).

## Main declarations

* `Papers.arxiv_2407_07881.IsArtinian`:
  the Artinian predicate on `<_Δ^W` (`{u : W | u <_Δ^W w}` is finite for all `w : W`).
* `Papers.arxiv_2407_07881.artinianRank`:
  the zero-based deletion-order rank `L₀(w) = |{u : W | u <_Δ^W w}|`.
* `Papers.arxiv_2407_07881.isArtinian_iff_finite_parabolic_lt_max`,
  `Papers.arxiv_2407_07881.isArtinian_iff_finite_parabolic_nonmax`:
  `<_Δ^W` is Artinian iff the maximal proper parabolic subgroup `W_{< max}` is finite.
* `Papers.arxiv_2407_07881.forall_linearOrder_isArtinian_iff`:
  for an irreducible finite-rank Coxeter system, `<_Δ^W` is Artinian for every total order on
  `B` iff `W` is finite, irreducible affine, or compact hyperbolic.
* `Papers.arxiv_2407_07881.example_decompositionFormula_counterexample_S3`,
  `Papers.arxiv_2407_07881.corollary_decompositionFormula_literal_disproof`:
  counterexample on `S₃` and disproof of the literal `∑ i, L₀(δ_max(w))` display typo.
* `Papers.arxiv_2407_07881.artinianRank_of_isMinimalCosetRep_max`,
  `Papers.arxiv_2407_07881.artinianRank_eq_artinianRank_coxDeltaPart_add_coxTauStep`,
  `Papers.arxiv_2407_07881.artinianRank_eq_sum_coxDeltaPart`:
  coset-representative rank product formula, two-step top factorization, and full rank
  decomposition `L₀(w) = ∑ k : B, L₀(δ_k(w))`.

## Source correspondence

* Definition 6.1 (`main.tex:659-663`):
  `IsArtinian`, `artinianRank`, `artinianRank_lt_iff_coxDeletionLT`,
  `artinianRank_le_iff_coxDeletionLE`.
* Lemma 6.2 (`main.tex:669-676`):
  `isArtinian_iff_finite_parabolic_lt_max`, `isArtinian_iff_finite_parabolic_nonmax`.
* Theorem 1.2 / Theorem 6.3 (`main.tex:680-685`):
  `forall_linearOrder_isArtinian_iff`.
* Corollary 6.4 (`main.tex:687-693`):
  `example_decompositionFormula_counterexample_S3`,
  `corollary_decompositionFormula_literal_disproof`,
  `artinianRank_of_isMinimalCosetRep_max`,
  `artinianRank_eq_artinianRank_coxDeltaPart_add_coxTauStep`,
  `artinianRank_eq_sum_coxDeltaPart`.

## Formalization notes

Corollary 6.4 (`main.tex:689`) literally writes `L₀(w) = ∑_{i=1}^n L₀(δ_n(w))` with a fixed index
`δ_n` instead of `δ_i`. We disprove this literal equation on `S₃` at `w = s₀`
(`L₀(s₀) = 1 ≠ 0 = 2 · L₀(δ₁(s₀))`) and prove the intended decomposition
`L₀(w) = ∑ k : B, L₀(δ_k(w))`.
-/

public section

namespace Papers.arxiv_2407_07881

open CoxeterSystem

/-! ### Definition and rank API for Artinian deletion orders -/

section ArtinianDef

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [Fintype B] [LinearOrder B]

/-- The deletion order `<_Δ^W` on `W` is Artinian when every lower set
`{u : W | coxDeletionLT cs u w}` is finite. -/
def IsArtinian : Prop :=
  ∀ w : W, {u : W | coxDeletionLT cs u w}.Finite

theorem isArtinian_def :
    IsArtinian cs = ∀ w : W, {u : W | coxDeletionLT cs u w}.Finite := by
  rw [IsArtinian]

theorem isArtinian_iff :
    IsArtinian cs ↔ ∀ w : W, {u : W | coxDeletionLT cs u w}.Finite := by
  rw [isArtinian_def]

/-- The zero-based deletion-order rank `L₀(w) = |{u : W | u <_Δ^W w}|`. -/
noncomputable def artinianRank (w : W) : ℕ :=
  ({u : W | coxDeletionLT cs u w}).ncard

theorem artinianRank_def (w : W) :
    artinianRank cs w = ({u : W | coxDeletionLT cs u w}).ncard := by
  rw [artinianRank]

/-- Every finite Coxeter group has an Artinian deletion order. -/
theorem isArtinian_of_finite [Finite W] : IsArtinian cs := by
  rw [isArtinian_iff]
  intro w
  exact Set.toFinite _

/-- The identity element has Artinian rank `0`. -/
@[simp]
theorem artinianRank_one : artinianRank cs 1 = 0 := by
  rw [artinianRank_def]
  have hempty : {u : W | coxDeletionLT cs u 1} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun u hu ↦ not_coxDeletionLT_one_right cs u hu
  rw [hempty, Set.ncard_empty]

/-- When `<_Δ^W` is Artinian, `artinianRank cs` is strictly monotone with respect to
`coxDeletionLT cs`. -/
theorem artinianRank_strictMono (hArt : IsArtinian cs) {u v : W}
    (huv : coxDeletionLT cs u v) : artinianRank cs u < artinianRank cs v := by
  rw [artinianRank_def, artinianRank_def]
  refine Set.ncard_lt_ncard ?_ ((isArtinian_iff cs).mp hArt v)
  refine ⟨fun x hx ↦ coxDeletionLT_trans cs hx huv, fun hsub ↦ ?_⟩
  exact coxDeletionLT_irrefl cs u (hsub huv)

/-- When `<_Δ^W` is Artinian, strict comparison of Artinian ranks characterizes `coxDeletionLT cs`.
-/
theorem artinianRank_lt_iff_coxDeletionLT (hArt : IsArtinian cs) {u v : W} :
    artinianRank cs u < artinianRank cs v ↔ coxDeletionLT cs u v := by
  refine ⟨fun hlt ↦ ?_, artinianRank_strictMono cs hArt⟩
  rcases coxDeletionLT_trichotomous cs u v with h | rfl | h
  · exact h
  · exact absurd hlt (lt_irrefl _)
  · exact absurd (artinianRank_strictMono cs hArt h) hlt.asymm

/-- When `<_Δ^W` is Artinian, weak comparison of Artinian ranks characterizes `coxDeletionLE cs`.
-/
theorem artinianRank_le_iff_coxDeletionLE (hArt : IsArtinian cs) {u v : W} :
    artinianRank cs u ≤ artinianRank cs v ↔ coxDeletionLE cs u v := by
  rw [coxDeletionLE_iff_not_lt, ← artinianRank_lt_iff_coxDeletionLT cs hArt, not_lt]

/-- When `<_Δ^W` is Artinian, `artinianRank cs` is injective on `W`. -/
theorem artinianRank_injective (hArt : IsArtinian cs) : Function.Injective (artinianRank cs) := by
  intro u v heq
  rcases coxDeletionLT_trichotomous cs u v with h | rfl | h
  · exact absurd (artinianRank_strictMono cs hArt h) (by rw [heq]; exact lt_irrefl _)
  · rfl
  · exact absurd (artinianRank_strictMono cs hArt h) (by rw [heq]; exact lt_irrefl _)

/-- When `<_Δ^W` is Artinian, `artinianRank cs` vanishes only at `1`. -/
theorem artinianRank_eq_zero_iff (hArt : IsArtinian cs) {w : W} :
    artinianRank cs w = 0 ↔ w = 1 := by
  rw [← artinianRank_one cs, (artinianRank_injective cs hArt).eq_iff]

/-- When `<_Δ^W` is Artinian, `artinianRank cs w` is positive iff `w ≠ 1`. -/
theorem artinianRank_pos_iff (hArt : IsArtinian cs) {w : W} :
    0 < artinianRank cs w ↔ w ≠ 1 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, artinianRank_eq_zero_iff cs hArt]

omit [Fintype B] in
private lemma not_deletionLTOfSet_singleton_min :
    ∀ (s : Finset B) (a : B), a ∈ s → (∀ x ∈ s, a ≤ x) →
      ∀ {ω : List B}, (∀ x ∈ ω, x ∈ s) → ω ≠ [] → ¬ deletionLTOfSet s ω [a] := by
  intro s a ha hmin ω hω hne hlt
  have hs : s.Nonempty := ⟨a, ha⟩
  let m := s.max' hs
  by_cases hma : m = a
  · have hall : ∀ x ∈ ω, x ∈ ({a} : Finset B) := fun x hx ↦ by
      rw [Finset.mem_singleton]
      exact le_antisymm ((Finset.le_max' s x (hω x hx)).trans_eq hma) (hmin x (hω x hx))
    rw [deletionLTOfSet_eq_subset s {a} (Finset.singleton_subset_iff.mpr ha) hall (by simp),
      deletionLTOfSet_singleton_iff, List.count_eq_length.mpr (fun x hx ↦
        (Finset.mem_singleton.mp (hall x hx)).symm), List.count_cons_self, List.count_nil] at hlt
    have hpos : 0 < ω.length := List.length_pos_of_ne_nil hne
    omega
  · have hm_notMem : m ∉ ([a] : List B) := by simpa using hma
    by_cases hmω : m ∈ ω
    · rw [deletionLTOfSet_iff_shortlex hs] at hlt
      have hlen : (deletionSeq m ω).length ≤ (deletionSeq m [a]).length := by
        dsimp only [m]
        rcases List.shortlex_def.mp hlt with h | ⟨h, _⟩ <;> omega
      rw [length_deletionSeq, length_deletionSeq, List.count_eq_zero.mpr hm_notMem] at hlen
      have hpos : 0 < ω.count m := List.count_pos_iff.mpr hmω
      omega
    · rw [deletionLTOfSet_eq_of_notMem hs rfl hmω hm_notMem] at hlt
      have ha' : a ∈ s.erase m := Finset.mem_erase.mpr ⟨Ne.symm hma, ha⟩
      have hω' : ∀ x ∈ ω, x ∈ s.erase m := fun x hx ↦
        Finset.mem_erase.mpr ⟨fun e ↦ hmω (e ▸ hx), hω x hx⟩
      exact not_deletionLTOfSet_singleton_min (s.erase m) a ha'
        (fun x hx ↦ hmin x (Finset.mem_of_mem_erase hx)) hω' hne hlt
termination_by s => s.card
decreasing_by exact Finset.card_erase_lt_of_mem (Finset.max'_mem s hs)

/-- The simple reflection of the least generator always has Artinian rank `1`. -/
@[simp]
theorem artinianRank_simple_min [Nonempty B] :
    artinianRank cs (cs.simple (Finset.univ.min' Finset.univ_nonempty)) = 1 := by
  let m₀ : B := Finset.univ.min' Finset.univ_nonempty
  have hset : {u : W | coxDeletionLT cs u (cs.simple m₀)} = {1} := by
    ext u
    refine ⟨fun hu ↦ ?_, fun hu ↦ ?_⟩
    · rw [Set.mem_singleton_iff]
      by_contra hne
      have hnf : deletionNormalForm cs u ≠ [] := mt (deletionNormalForm_eq_nil_iff cs).mp hne
      rw [Set.mem_ofPred_eq, coxDeletionLT_iff, deletionNormalForm_simple,
        deletionLT_iff_ofSet] at hu
      exact not_deletionLTOfSet_singleton_min Finset.univ m₀ (Finset.mem_univ m₀)
        (fun x _ ↦ Finset.min'_le _ x (Finset.mem_univ x))
        (fun x _ ↦ Finset.mem_univ x) hnf hu
    · rw [Set.mem_singleton_iff.mp hu, Set.mem_ofPred_eq, coxDeletionLT_one_iff]
      exact cs.simple_ne_one m₀
  rw [artinianRank_def, hset, Set.ncard_singleton]

end ArtinianDef

/-! ### Characterization of Artinian deletion orders via `W_{< max}` -/

section ArtinianIffFinite

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [Fintype B] [LinearOrder B]

private lemma exists_split_of_mem_intercalate {β : Type*} (sep : List β) :
    ∀ {l : List (List β)} {b : List β}, b ∈ l →
      ∃ l₁ l₃ : List β, List.intercalate sep l = l₁ ++ b ++ l₃
  | [], _, hb => by simp at hb
  | [x], b, hb => by
    rw [List.mem_singleton] at hb; subst hb
    exact ⟨[], [], by simp [List.intercalate]⟩
  | x :: y :: ys, b, hb => by
    have hic : List.intercalate sep (x :: y :: ys) =
        x ++ sep ++ List.intercalate sep (y :: ys) := by
      simp [List.intercalate, List.intersperse]
    rw [hic]
    rcases List.mem_cons.mp hb with rfl | hb'
    · exact ⟨[], sep ++ List.intercalate sep (y :: ys), by simp [List.append_assoc]⟩
    · obtain ⟨l₁, l₃, hsplit⟩ := exists_split_of_mem_intercalate sep hb'
      exact ⟨x ++ sep ++ l₁, l₃, by rw [hsplit]; simp only [List.append_assoc]⟩

/-- The deletion order `<_Δ^W` is Artinian if and only if the standard parabolic subgroup
`cs.parabolic {i : B | i < max}` generated by all non-maximal simple reflections is finite. -/
theorem isArtinian_iff_finite_parabolic_lt_max [Nonempty B] :
    let m := Finset.univ.max' Finset.univ_nonempty
    IsArtinian cs ↔ Finite (cs.parabolic {i : B | i < m}) := by
  intro m
  constructor
  · intro hArt
    have hsub : (cs.parabolic {i : B | i < m} : Set W) ⊆
        {u : W | coxDeletionLT cs u (cs.simple m)} := by
      intro u hu
      have hnotMem : m ∉ deletionNormalForm cs u := by
        intro hm
        have hsm := cs.simple_mem_parabolic_of_isReduced (deletionNormalForm cs u)
          (isReduced_deletionNormalForm cs u) (by simpa using hu) m hm
        exact (lt_irrefl m) (cs.simple_mem_parabolic_iff.mp hsm)
      rw [Set.mem_ofPred_eq, coxDeletionLT_iff, deletionNormalForm_simple, deletionLT_iff_ofSet,
        deletionLTOfSet_iff_shortlex Finset.univ_nonempty]
      refine List.Shortlex.of_length_lt ?_
      have hm_count : (deletionNormalForm cs u).count m = 0 := List.count_eq_zero.mpr hnotMem
      dsimp only [m] at hm_count ⊢
      rw [length_deletionSeq, length_deletionSeq, hm_count, List.count_cons_self, List.count_nil]
      omega
    exact ((isArtinian_iff cs).mp hArt (cs.simple m)).subset hsub
  · intro hfin
    rw [isArtinian_iff]
    intro w
    let L := (deletionSeq m (deletionNormalForm cs w)).length
    let P := cs.parabolic {i : B | i < m}
    have hlen : ∀ v : W, coxDeletionLT cs v w →
        (deletionSeq m (deletionNormalForm cs v)).length ≤ L := by
      intro v hv
      rw [coxDeletionLT_iff, deletionLT_iff_ofSet,
        deletionLTOfSet_iff_shortlex Finset.univ_nonempty] at hv
      change (deletionSeq m (deletionNormalForm cs v)).length ≤
        (deletionSeq m (deletionNormalForm cs w)).length
      dsimp only [m] at hv ⊢
      rcases List.shortlex_def.mp hv with h | ⟨h, _⟩ <;> omega
    have hmem_par : ∀ (v : W) {b : List B},
        b ∈ deletionSeq m (deletionNormalForm cs v) → cs.wordProd b ∈ P := by
      intro v b hb
      refine cs.wordProd_mem_parabolic fun j hj ↦ ?_
      have hle : j ≤ m := Finset.le_max' Finset.univ j (Finset.mem_univ j)
      have hne : j ≠ m := fun heq ↦ notMem_of_mem_deletionSeq hb (heq ▸ hj)
      exact lt_of_le_of_ne hle hne
    let φ : {v : W // coxDeletionLT cs v w} → Σ k : Fin (L + 1), (Fin k → P) :=
      fun v ↦
        ⟨⟨(deletionSeq m (deletionNormalForm cs v.1)).length,
            Nat.lt_succ_of_le (hlen v.1 v.2)⟩,
          fun i ↦ ⟨cs.wordProd (deletionSeq m (deletionNormalForm cs v.1))[i.val],
            hmem_par v.1 (List.getElem_mem _)⟩⟩
    have hφ_inj : Function.Injective φ := by
      intro v₁ v₂ heq
      let ds₁ := deletionSeq m (deletionNormalForm cs v₁.1)
      let ds₂ := deletionSeq m (deletionNormalForm cs v₂.1)
      have hlen_eq : ds₁.length = ds₂.length := Fin.ext_iff.mp (congrArg Sigma.fst heq)
      have hmap : ds₁.map cs.wordProd = ds₂.map cs.wordProd := by
        have hlist := congrArg (fun s : Σ k : Fin (L + 1), (Fin k → P) ↦
          List.ofFn fun i : Fin s.1 ↦ (s.2 i).1) heq
        refine List.ext_getElem (by simp [hlen_eq]) fun i hi₁ hi₂ ↦ ?_
        have hget := congrArg (·[i]?) hlist
        have hi₁' : i < (List.ofFn fun j : Fin ds₁.length ↦ cs.wordProd ds₁[j.val]).length := by
          simpa [ds₁] using hi₁
        have hi₂' : i < (List.ofFn fun j : Fin ds₂.length ↦ cs.wordProd ds₂[j.val]).length := by
          simpa [ds₂] using hi₂
        dsimp only [φ] at hget
        rw [List.getElem?_eq_getElem hi₁', List.getElem?_eq_getElem hi₂',
          List.getElem_ofFn, List.getElem_ofFn] at hget
        simpa [ds₁, ds₂] using Option.some.inj hget
      have hrecover : ∀ v : W, ((deletionSeq m (deletionNormalForm cs v)).map cs.wordProd).map
            (deletionNormalForm cs) = deletionSeq m (deletionNormalForm cs v) := by
        intro v
        rw [List.map_map]
        refine (List.map_congr_left fun b hb ↦ ?_).trans (List.map_id _)
        obtain ⟨l₁, l₃, hsplit⟩ := exists_split_of_mem_intercalate [m] hb
        rw [intercalate_deletionSeq] at hsplit
        exact deletionNormalForm_wordProd_of_split cs hsplit
      have hds_eq : ds₁ = ds₂ := by
        calc ds₁ = (ds₁.map cs.wordProd).map (deletionNormalForm cs) := (hrecover v₁.1).symm
          _ = (ds₂.map cs.wordProd).map (deletionNormalForm cs) := by rw [hmap]
          _ = ds₂ := hrecover v₂.1
      exact Subtype.ext (deletionNormalForm_injective cs (deletionSeq_injective m hds_eq))
    exact Set.finite_coe_iff.mp (Finite.of_injective φ hφ_inj)

/-- General version of the Artinian criterion without `[Nonempty B]`, using the parabolic
subgroup generated by all non-maximal simple reflections `{i : B | ∃ j : B, i < j}`. -/
theorem isArtinian_iff_finite_parabolic_nonmax :
    IsArtinian cs ↔ Finite (cs.parabolic {i : B | ∃ j : B, i < j}) := by
  by_cases hB : Nonempty B
  · let m : B := Finset.univ.max' Finset.univ_nonempty
    have hset : {i : B | ∃ j : B, i < j} = {i : B | i < m} := by
      ext i
      exact ⟨fun ⟨j, hij⟩ ↦ lt_of_lt_of_le hij (Finset.le_max' Finset.univ j (Finset.mem_univ j)),
        fun him ↦ ⟨m, him⟩⟩
    rw [hset]
    exact isArtinian_iff_finite_parabolic_lt_max cs
  · have hempty : IsEmpty B := not_nonempty_iff.mp hB
    have hsub : Subsingleton W := ⟨fun x y ↦ by
      obtain ⟨ω₁, rfl⟩ := cs.wordProd_surjective x
      obtain ⟨ω₂, rfl⟩ := cs.wordProd_surjective y
      have h1 : ω₁ = [] := List.eq_nil_iff_forall_not_mem.mpr fun a _ ↦ hempty.elim a
      have h2 : ω₂ = [] := List.eq_nil_iff_forall_not_mem.mpr fun a _ ↦ hempty.elim a
      rw [h1, h2]⟩
    have hfinW : Finite W := Finite.of_subsingleton
    exact ⟨fun _ ↦ inferInstance, fun _ ↦ isArtinian_of_finite cs⟩

end ArtinianIffFinite

/-! ### Characterization across all total orders on `S` via Humphreys' classification -/

section AllLinearOrders

/-- For a finitely generated irreducible Coxeter system `cs`, the deletion order `<_Δ^W` is
Artinian for every total order on the simple reflections `B` if and only if `W` is finite,
`M` is irreducible affine, or `M` is compact hyperbolic. -/
theorem forall_linearOrder_isArtinian_iff {B W : Type*} [Group W] [Finite B]
    {M : CoxeterMatrix B} (cs : CoxeterSystem M W) (hM : M.IsIrreducible) :
    (∀ lo : LinearOrder B, @IsArtinian B W _ M cs (Fintype.ofFinite B) lo) ↔
      Finite W ∨ M.IsIrreducibleAffine ∨ M.IsCompactHyperbolic := by
  rw [← cs.forall_proper_parabolic_finite_iff hM]
  constructor
  · intro hArt J hJ
    obtain ⟨m, hm⟩ := (Set.ne_univ_iff_exists_notMem J).mp hJ
    have hne : Nonempty B := ⟨m⟩
    let _ : Fintype B := Fintype.ofFinite B
    let n : ℕ := Fintype.card B
    let topFin : Fin n := ⟨n - 1, Nat.sub_lt Fintype.card_pos Nat.one_pos⟩
    let e : B ≃ Fin n := (Fintype.equivFin B).trans (Equiv.swap (Fintype.equivFin B m) topFin)
    have hem : e m = topFin := by simp [e]
    let lo : LinearOrder B := LinearOrder.lift' e e.injective
    have hlt_m_iff : ∀ i : B, @LT.lt B lo.toLT i m ↔ i ≠ m := fun i ↦ by
      change e i < e m ↔ i ≠ m
      rw [hem]
      refine ⟨fun hlt heq ↦ (lt_irrefl topFin) (by subst heq; rwa [hem] at hlt), fun hi ↦ ?_⟩
      exact Nat.lt_of_le_of_ne (Nat.le_sub_one_of_lt (e i).isLt)
        fun hval ↦ (hem ▸ e.injective.ne hi) (Fin.ext hval)
    have hmax_eq : (@Finset.univ B (Fintype.ofFinite B)).max' Finset.univ_nonempty = m :=
      (@Finset.max'_eq_iff B lo _ _ _).mpr ⟨Finset.mem_univ m, fun b _ ↦
        if hbm : b = m then hbm ▸ le_rfl (α := B)
        else (@le_of_lt B lo.toPreorder _ _ ((hlt_m_iff b).mpr hbm))⟩
    have hfin_par :=
      (@isArtinian_iff_finite_parabolic_lt_max B W _ M cs (Fintype.ofFinite B) lo hne).mp (hArt lo)
    change Finite (cs.parabolic {i : B | @LT.lt B lo.toLT i
      ((@Finset.univ B (Fintype.ofFinite B)).max' Finset.univ_nonempty)}) at hfin_par
    rw [hmax_eq,
      show {i : B | @LT.lt B lo.toLT i m} = {i : B | i ≠ m} from Set.ext hlt_m_iff] at hfin_par
    have hle : cs.parabolic J ≤ cs.parabolic {i : B | i ≠ m} :=
      cs.parabolic_mono fun i hi heq ↦ hm (heq ▸ hi)
    exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)
  · intro hpar lo
    have hne : Nonempty B := hM.nonempty
    let _ : Fintype B := Fintype.ofFinite B
    let _ : LinearOrder B := lo
    let m : B := Finset.univ.max' Finset.univ_nonempty
    exact (@isArtinian_iff_finite_parabolic_lt_max B W _ M cs (Fintype.ofFinite B) lo hne).mpr
      (hpar _ fun heq ↦
        lt_irrefl m (show m ∈ {i : B | i < m} from heq ▸ Set.mem_univ m))

end AllLinearOrders

/-! ### Rank decomposition formula, displayed-formula counterexample, and coset-representative
product -/

section DecompositionFormula

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
  [Fintype B] [LinearOrder B]

private lemma coxDeltaPart_coxTauStep_minimalCosetRep_mul_parabolic [Nonempty B] {u x : W}
    (hu : cs.IsMinimalCosetRep {i : B | i < Finset.univ.max' Finset.univ_nonempty} u)
    (hx : x ∈ cs.parabolic {i : B | i < Finset.univ.max' Finset.univ_nonempty}) :
    let m := Finset.univ.max' Finset.univ_nonempty
    coxDeltaPart cs m (u * x) = u ∧ coxTauStep cs m (u * x) = x := by
  intro m
  obtain ⟨_, -, huniq⟩ := cs.existsUnique_isMinimalCosetRep_mul {i : B | i < m} (u * x)
  have h1 := huniq (coxDeltaPart cs m (u * x), coxTauStep cs m (u * x))
    ⟨isMinimalCosetRep_coxDeltaPart cs m (u * x), coxTauStep_mem_parabolic_max cs (u * x),
      (coxDeltaPart_mul_coxTauStep_max cs (u * x)).symm⟩
  have h2 := huniq (u, x) ⟨hu, hx, rfl⟩
  have heq := h1.trans h2.symm
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- On a product `u * x` of a minimal coset representative `u` and `x ∈ W_{< max}`, the top
factor `δ_max` recovers `u`. -/
theorem coxDeltaPart_minimalCosetRep_mul_parabolic [Nonempty B] {u x : W}
    (hu : cs.IsMinimalCosetRep {i : B | i < Finset.univ.max' Finset.univ_nonempty} u)
    (hx : x ∈ cs.parabolic {i : B | i < Finset.univ.max' Finset.univ_nonempty}) :
    coxDeltaPart cs (Finset.univ.max' Finset.univ_nonempty) (u * x) = u :=
  (coxDeltaPart_coxTauStep_minimalCosetRep_mul_parabolic cs hu hx).1

/-- On a product `u * x` of a minimal coset representative `u` and `x ∈ W_{< max}`, the tail
factor `τ_max` recovers `x`. -/
theorem coxTauStep_minimalCosetRep_mul_parabolic [Nonempty B] {u x : W}
    (hu : cs.IsMinimalCosetRep {i : B | i < Finset.univ.max' Finset.univ_nonempty} u)
    (hx : x ∈ cs.parabolic {i : B | i < Finset.univ.max' Finset.univ_nonempty}) :
    coxTauStep cs (Finset.univ.max' Finset.univ_nonempty) (u * x) = x :=
  (coxDeltaPart_coxTauStep_minimalCosetRep_mul_parabolic cs hu hx).2

private lemma mem_parabolic_lt_max_of_coxDeletionLT [Nonempty B] {x y : W}
    (hx : x ∈ cs.parabolic {i : B | i < Finset.univ.max' Finset.univ_nonempty})
    (hyx : coxDeletionLT cs y x) :
    y ∈ cs.parabolic {i : B | i < Finset.univ.max' Finset.univ_nonempty} := by
  let m : B := Finset.univ.max' Finset.univ_nonempty
  have hdx : coxDeltaPart cs m x = 1 := by
    simpa using coxDeltaPart_minimalCosetRep_mul_parabolic cs (cs.isMinimalCosetRep_one _) hx
  have hdich := coxDeletionLT_iff_deltaPart_tauStep cs y x
  dsimp only at hdich
  rw [hdich, hdx] at hyx
  rcases hyx with hbad | ⟨hdy, _⟩
  · exact absurd hbad (not_coxDeletionLT_one_right cs _)
  · have hy_eq : coxTauStep cs m y = y := by
      have hmul := coxDeltaPart_mul_coxTauStep_max cs y
      dsimp only at hmul
      rwa [hdy, one_mul] at hmul
    rw [← hy_eq]
    exact coxTauStep_mem_parabolic_max cs y

/-- **Coset-representative rank product formula**: for any minimal coset representative `c` of
`W_{< max}`, `artinianRank cs c` equals the number of minimal coset representatives strictly
below `c` in `<_Δ^W` multiplied by `|W_{< max}|`. -/
theorem artinianRank_of_isMinimalCosetRep_max [Nonempty B] {c : W}
    (hc : cs.IsMinimalCosetRep {i : B | i < Finset.univ.max' Finset.univ_nonempty} c) :
    let m := Finset.univ.max' Finset.univ_nonempty
    artinianRank cs c =
      ({u : {u : W // cs.IsMinimalCosetRep {i : B | i < m} u} | coxDeletionLT cs u.1 c}).ncard *
        Nat.card (cs.parabolic {i : B | i < m}) := by
  intro m
  let J : Set B := {i : B | i < m}
  let C := {u : W // cs.IsMinimalCosetRep J u}
  let P := cs.parabolic J
  have hdc : coxDeltaPart cs m c = c :=
    (coxDeltaPart_eq_self_iff_isMinimalCosetRep_max cs c).mpr hc
  have htc : coxTauStep cs m c = 1 := by
    simpa using coxTauStep_minimalCosetRep_mul_parabolic cs hc (one_mem P)
  have hiff : ∀ {u : W} {x : W}, cs.IsMinimalCosetRep J u → x ∈ P →
      (coxDeletionLT cs (u * x) c ↔ coxDeletionLT cs u c) := by
    intro u x hu hx
    have hdich := coxDeletionLT_iff_deltaPart_tauStep cs (u * x) c
    dsimp only at hdich
    rw [hdich, coxDeltaPart_minimalCosetRep_mul_parabolic cs hu hx,
      coxTauStep_minimalCosetRep_mul_parabolic cs hu hx, hdc, htc]
    simp only [not_coxDeletionLT_one_right, and_false, or_false]
  let e : ↥{v : W | coxDeletionLT cs v c} ≃
      ↥{u : C | coxDeletionLT cs u.1 c} × P :=
    { toFun := fun ⟨v, hv⟩ ↦
        have hv' : coxDeletionLT cs (coxDeltaPart cs m v) c := by
          have hv'' := hv
          rw [← coxDeltaPart_mul_coxTauStep_max cs v] at hv''
          exact (hiff (isMinimalCosetRep_coxDeltaPart cs m v)
            (coxTauStep_mem_parabolic_max cs v)).mp hv''
        (⟨⟨coxDeltaPart cs m v, isMinimalCosetRep_coxDeltaPart cs m v⟩, hv'⟩,
          ⟨coxTauStep cs m v, coxTauStep_mem_parabolic_max cs v⟩)
      invFun := fun ⟨⟨u, hu⟩, x⟩ ↦ ⟨u.1 * x.1, (hiff u.2 x.2).mpr hu⟩
      left_inv := fun ⟨v, _⟩ ↦ Subtype.ext (coxDeltaPart_mul_coxTauStep_max cs v)
      right_inv := fun ⟨⟨⟨u, hu⟩, _⟩, ⟨x, hx⟩⟩ ↦ by
        refine Prod.ext (Subtype.ext (Subtype.ext ?_)) (Subtype.ext ?_)
        · exact coxDeltaPart_minimalCosetRep_mul_parabolic cs hu hx
        · exact coxTauStep_minimalCosetRep_mul_parabolic cs hu hx }
  rw [artinianRank_def, ← Nat.card_coe_set_eq, Nat.card_congr e, Nat.card_prod,
    Nat.card_coe_set_eq]

/-- **Two-step top parabolic rank decomposition**: when `<_Δ^W` is Artinian,
`L₀(w) = L₀(δ_max(w)) + L₀(τ_max(w))`. -/
theorem artinianRank_eq_artinianRank_coxDeltaPart_add_coxTauStep [Nonempty B]
    (hArt : IsArtinian cs) (w : W) :
    let m := Finset.univ.max' Finset.univ_nonempty
    artinianRank cs w =
      artinianRank cs (coxDeltaPart cs m w) + artinianRank cs (coxTauStep cs m w) := by
  intro m
  let J : Set B := {i : B | i < m}
  let C := {u : W // cs.IsMinimalCosetRep J u}
  let P := cs.parabolic J
  let c := coxDeltaPart cs m w
  let x := coxTauStep cs m w
  have hc : cs.IsMinimalCosetRep J c := isMinimalCosetRep_coxDeltaPart cs m w
  have hx : x ∈ P := coxTauStep_mem_parabolic_max cs w
  have hiff : ∀ {u : W} {y : W}, cs.IsMinimalCosetRep J u → y ∈ P →
      (coxDeletionLT cs (u * y) w ↔
        coxDeletionLT cs u c ∨ (u = c ∧ coxDeletionLT cs y x)) := by
    intro u y hu hy
    have hdich := coxDeletionLT_iff_deltaPart_tauStep cs (u * y) w
    dsimp only at hdich
    rw [hdich, coxDeltaPart_minimalCosetRep_mul_parabolic cs hu hy,
      coxTauStep_minimalCosetRep_mul_parabolic cs hu hy]
  classical
  let eSum : ↥{v : W | coxDeletionLT cs v w} ≃
      (↥{u : C | coxDeletionLT cs u.1 c} × P) ⊕ ↥{y : P | coxDeletionLT cs y.1 x} :=
    { toFun := fun ⟨v, hv⟩ ↦
        if hlt : coxDeletionLT cs (coxDeltaPart cs m v) c then
          Sum.inl (⟨⟨coxDeltaPart cs m v, isMinimalCosetRep_coxDeltaPart cs m v⟩, hlt⟩,
            ⟨coxTauStep cs m v, coxTauStep_mem_parabolic_max cs v⟩)
        else
          have htail : coxDeltaPart cs m v = c ∧ coxDeletionLT cs (coxTauStep cs m v) x := by
            have hv' := hv
            rw [← coxDeltaPart_mul_coxTauStep_max cs v] at hv'
            exact ((hiff (isMinimalCosetRep_coxDeltaPart cs m v)
              (coxTauStep_mem_parabolic_max cs v)).mp hv').resolve_left hlt
          Sum.inr ⟨⟨coxTauStep cs m v, coxTauStep_mem_parabolic_max cs v⟩, htail.2⟩
      invFun := fun
        | Sum.inl (⟨u, hu⟩, y) => ⟨u.1 * y.1, (hiff u.2 y.2).mpr (Or.inl hu)⟩
        | Sum.inr ⟨y, hy⟩ => ⟨c * y.1, (hiff hc y.2).mpr (Or.inr ⟨rfl, hy⟩)⟩
      left_inv := fun ⟨v, hv⟩ ↦ by
        by_cases hlt : coxDeletionLT cs (coxDeltaPart cs m v) c
        · simp only [hlt, ↓reduceDIte]
          exact Subtype.ext (coxDeltaPart_mul_coxTauStep_max cs v)
        · simp only [hlt, ↓reduceDIte]
          have hv' := hv
          rw [← coxDeltaPart_mul_coxTauStep_max cs v] at hv'
          have hdy : coxDeltaPart cs m v = c := ((hiff (isMinimalCosetRep_coxDeltaPart cs m v)
            (coxTauStep_mem_parabolic_max cs v)).mp hv').resolve_left hlt |>.1
          exact Subtype.ext (by dsimp only; rw [← hdy, coxDeltaPart_mul_coxTauStep_max])
      right_inv := fun
        | Sum.inl (⟨u, hu⟩, y) => by
          have hdu := coxDeltaPart_minimalCosetRep_mul_parabolic cs u.2 y.2
          have htu := coxTauStep_minimalCosetRep_mul_parabolic cs u.2 y.2
          have hlt' : coxDeletionLT cs (coxDeltaPart cs m (u.1 * y.1)) c := by rwa [hdu]
          simp only [hlt', ↓reduceDIte]
          exact congrArg Sum.inl (Prod.ext (Subtype.ext (Subtype.ext hdu)) (Subtype.ext htu))
        | Sum.inr ⟨y, hy⟩ => by
          have hdc' := coxDeltaPart_minimalCosetRep_mul_parabolic cs hc y.2
          have htc' := coxTauStep_minimalCosetRep_mul_parabolic cs hc y.2
          have hnlt : ¬ coxDeletionLT cs (coxDeltaPart cs m (c * y.1)) c := by
            rw [hdc']; exact coxDeletionLT_irrefl cs c
          simp only [hnlt, ↓reduceDIte]
          exact congrArg Sum.inr (Subtype.ext (Subtype.ext htc')) }
  let eRight : ↥{y : P | coxDeletionLT cs y.1 x} ≃ ↥{v : W | coxDeletionLT cs v x} :=
    { toFun := fun ⟨y, hy⟩ ↦ ⟨y.1, hy⟩
      invFun := fun ⟨v, hv⟩ ↦ ⟨⟨v, mem_parabolic_lt_max_of_coxDeletionLT cs hx hv⟩, hv⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  have : Finite ↥{v : W | coxDeletionLT cs v c} := Set.finite_coe_iff.mp (hArt c)
  have : Finite ↥{v : W | coxDeletionLT cs v x} := Set.finite_coe_iff.mp (hArt x)
  have : Finite P := (isArtinian_iff_finite_parabolic_lt_max cs).mp hArt
  have : Finite ↥{u : C | coxDeletionLT cs u.1 c} :=
    Finite.of_injective (fun u ↦ (⟨u.1.1, u.2⟩ : ↥{v : W | coxDeletionLT cs v c}))
      fun _ _ h ↦ Subtype.ext (Subtype.ext (congrArg
        (fun z : ↥{v : W | coxDeletionLT cs v c} ↦ z.1) h))
  have : Finite (↥{u : C | coxDeletionLT cs u.1 c} × P) := inferInstance
  have : Finite ↥{y : P | coxDeletionLT cs y.1 x} := Finite.of_equiv _ eRight.symm
  rw [artinianRank_def, ← Nat.card_coe_set_eq, Nat.card_congr eSum, Nat.card_sum,
    Nat.card_prod, Nat.card_coe_set_eq, ← artinianRank_of_isMinimalCosetRep_max cs hc,
    Nat.card_congr eRight, Nat.card_coe_set_eq, ← artinianRank_def]

private lemma overlineDelta_map_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (k : α) :
    ∀ w : List α, overlineDelta (f k) (w.map f) = (overlineDelta k w).map f
  | [] => by simp
  | x :: xs => by
    by_cases h1 : k ∈ xs
    · have h1' : f k ∈ xs.map f := List.mem_map_of_mem h1
      rw [List.map_cons, overlineDelta_cons_of_mem h1', overlineDelta_cons_of_mem h1,
        List.map_cons, overlineDelta_map_of_injective hf k xs]
    · have h1' : f k ∉ xs.map f := fun h ↦ by
        obtain ⟨y, hy, hyf⟩ := List.mem_map.mp h
        exact h1 (hf hyf ▸ hy)
      by_cases h2 : x = k
      · subst h2
        simp [h1, h1']
      · have h2' : f x ≠ f k := hf.ne h2
        rw [List.map_cons, overlineDelta_cons, overlineDelta_cons]
        simp [h1, h1', h2, h2']

private lemma deltaRemainder_map_orderEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (k : α) :
    ∀ w : List α, deltaRemainder (f k) (w.map f) = (deltaRemainder k w).map f
  | [] => by simp
  | x :: xs => by
    have hall : (∀ y ∈ f x :: xs.map f, y ≤ f k) ↔ (∀ y ∈ x :: xs, y ≤ k) := by
      constructor
      · intro h y hy
        have hy' : y = x ∨ y ∈ xs := List.mem_cons.mp hy
        rcases hy' with rfl | hys
        · exact f.le_iff_le.mp (h (f y) List.mem_cons_self)
        · exact f.le_iff_le.mp (h (f y) (List.mem_cons_of_mem _ (List.mem_map_of_mem hys)))
      · intro h y hy
        rcases List.mem_cons.mp hy with rfl | hys
        · exact f.le_iff_le.mpr (h x List.mem_cons_self)
        · obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hys
          exact f.le_iff_le.mpr (h a (List.mem_cons_of_mem _ ha))
    by_cases h : ∀ y ∈ x :: xs, y ≤ k
    · rw [List.map_cons, deltaRemainder_cons, deltaRemainder_cons,
        ite_eq_left_iff.mpr (fun hn ↦ absurd (hall.mpr h) hn),
        ite_eq_left_iff.mpr (fun hn ↦ absurd h hn), List.map_cons]
    · rw [List.map_cons, deltaRemainder_cons, deltaRemainder_cons,
        ite_eq_right_iff.mpr (fun hp ↦ absurd (hall.mp hp) h),
        ite_eq_right_iff.mpr (fun hp ↦ absurd hp h), deltaRemainder_map_orderEmbedding f k xs]

private lemma deltaPart_map_orderEmbedding {α β : Type*} [LinearOrder α] [LinearOrder β]
    (f : α ↪o β) (k : α) (w : List α) :
    deltaPart (f k) (w.map f) = (deltaPart k w).map f := by
  rw [deltaPart_def, deltaPart_def, deltaRemainder_map_orderEmbedding f k w,
    overlineDelta_map_of_injective f.injective k _]

private lemma deletionLE_map_iff {α β : Type*} [Fintype α] [LinearOrder α] [Fintype β]
    [LinearOrder β] (f : α ↪o β) (u v : List α) :
    deletionLE (u.map f) (v.map f) ↔ deletionLE u v := by
  rw [deletionLE_iff_lt_or_eq, deletionLE_iff_lt_or_eq, deletionLT_map_iff f u v,
    (List.map_injective_iff.mpr f.injective).eq_iff]

private lemma artinianRank_eq_sum_coxDeltaPart_aux :
    ∀ n : ℕ, ∀ {B : Type*} {W : Type*} [Group W] {M : CoxeterMatrix B}
      (cs : CoxeterSystem M W) [Fintype B] [LinearOrder B],
      Fintype.card B = n → IsArtinian cs → ∀ w : W,
        artinianRank cs w = ∑ k : B, artinianRank cs (coxDeltaPart cs k w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro B W _ M cs _ _ hcard hArt w
    by_cases hB : Nonempty B
    · let m : B := Finset.univ.max' Finset.univ_nonempty
      let J : Set B := {i : B | i < m}
      let csJ := cs.parabolicSystem J
      let _ : Fintype J := Fintype.ofFinite J
      let f : J ↪o B := OrderEmbedding.subtype (· ∈ J)
      have hnf_map : ∀ y : cs.parabolic J,
          (deletionNormalForm csJ y).map Subtype.val = deletionNormalForm cs y.1 := by
        intro y
        rw [eq_deletionNormalForm_iff]
        refine ⟨(cs.parabolicSystem_isReduced_iff J _).mp (isReduced_deletionNormalForm csJ y),
          by rw [← cs.parabolicSystem_wordProd J, wordProd_deletionNormalForm], fun τ hτ hτp ↦ ?_⟩
        have hmem : ∀ i ∈ τ, i ∈ J := fun i hi ↦
          cs.simple_mem_parabolic_iff.mp (cs.simple_mem_parabolic_of_isReduced τ hτ
            (hτp.symm ▸ y.2) i hi)
        have hex : ∃ σ : List J, σ.map Subtype.val = τ := by
          clear hτ hτp
          induction τ with
          | nil => exact ⟨[], rfl⟩
          | cons a l ih_l =>
            obtain ⟨σ', hσ'⟩ := ih_l fun i hi ↦ hmem i (List.mem_cons_of_mem a hi)
            exact ⟨⟨a, hmem a List.mem_cons_self⟩ :: σ', by simp [hσ']⟩
        obtain ⟨σ, hσ_map⟩ := hex
        have hσ_red : csJ.IsReduced σ := by
          rw [cs.parabolicSystem_isReduced_iff J, hσ_map]
          exact hτ
        have hσ_prod : csJ.wordProd σ = y := Subtype.ext (by
          rw [cs.parabolicSystem_wordProd J, hσ_map, hτp])
        have hle := deletionLE_deletionNormalForm_of_isReduced csJ hσ_red hσ_prod
        rw [← hσ_map]
        exact (deletionLE_map_iff f _ _).mpr hle
      have hlt_iff : ∀ y₁ y₂ : cs.parabolic J,
          coxDeletionLT csJ y₁ y₂ ↔ coxDeletionLT cs y₁.1 y₂.1 := by
        intro y₁ y₂
        rw [coxDeletionLT_iff, coxDeletionLT_iff, ← hnf_map y₁, ← hnf_map y₂]
        exact (deletionLT_map_iff f _ _).symm
      have hArtJ : IsArtinian csJ := (isArtinian_iff csJ).mpr fun y ↦ by
        have : Finite ↥{v : W | coxDeletionLT cs v y.1} := Set.finite_coe_iff.mp (hArt y.1)
        exact Set.finite_coe_iff.mp (Finite.of_injective
          (fun u : ↥{u : cs.parabolic J | coxDeletionLT csJ u y} ↦
            (⟨u.1.1, (hlt_iff u.1 y).mp u.2⟩ : ↥{v : W | coxDeletionLT cs v y.1}))
          fun _ _ heq ↦ Subtype.ext (Subtype.ext (congrArg
            (fun z : ↥{v : W | coxDeletionLT cs v y.1} ↦ z.1) heq)))
      have hrankJ : ∀ y : cs.parabolic J, artinianRank csJ y = artinianRank cs y.1 := by
        intro y
        let e : ↥{u : cs.parabolic J | coxDeletionLT csJ u y} ≃
            ↥{v : W | coxDeletionLT cs v y.1} :=
          { toFun := fun ⟨u, hu⟩ ↦ ⟨u.1, (hlt_iff u y).mp hu⟩
            invFun := fun ⟨v, hv⟩ ↦
              ⟨⟨v, mem_parabolic_lt_max_of_coxDeletionLT cs y.2 hv⟩, (hlt_iff _ _).mpr hv⟩
            left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
            right_inv := fun ⟨_, _⟩ ↦ rfl }
        rw [artinianRank_def, artinianRank_def, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
          Nat.card_congr e]
      let x : cs.parabolic J := ⟨coxTauStep cs m w, coxTauStep_mem_parabolic_max cs w⟩
      have hdeltaJ : ∀ k : J, (coxDeltaPart csJ k x).1 = coxDeltaPart cs k.1 w := by
        intro k
        have hdp : deltaPart k.1 ((deletionNormalForm csJ x).map Subtype.val) =
            (deltaPart k (deletionNormalForm csJ x)).map Subtype.val :=
          deltaPart_map_orderEmbedding f k (deletionNormalForm csJ x)
        rw [coxDeltaPart_def csJ k x, cs.parabolicSystem_wordProd J, ← hdp, hnf_map x]
        have htau_nf := deletionNormalForm_coxTauStep_max cs w
        dsimp only at htau_nf
        change cs.wordProd (deltaPart k.1 (deletionNormalForm cs (coxTauStep cs m w))) =
          coxDeltaPart cs k.1 w
        rw [htau_nf, deltaPart_def, deltaRemainder_tauStep_of_lt k.2, ← deltaPart_def,
          coxDeltaPart_def]
      have hcard_lt : Fintype.card J < n := by
        rw [← hcard]
        refine Fintype.card_lt_of_injective_of_notMem (b := m) (Subtype.val : J → B)
          Subtype.val_injective ?_
        rintro ⟨⟨_, hj⟩, rfl⟩
        exact lt_irrefl m hj
      have hih := ih (Fintype.card J) hcard_lt csJ rfl hArtJ x
      rw [artinianRank_eq_artinianRank_coxDeltaPart_add_coxTauStep cs hArt w, ← hrankJ x, hih,
        Finset.sum_congr rfl fun k _ ↦ by rw [hrankJ, hdeltaJ k],
        ← Finset.add_sum_erase Finset.univ (fun k ↦ artinianRank cs (coxDeltaPart cs k w))
          (Finset.mem_univ m)]
      congr 1
      refine (Finset.sum_subtype (Finset.univ.erase m) (fun k ↦ ?_)
        (fun k ↦ artinianRank cs (coxDeltaPart cs k w))).symm
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, J, Set.mem_ofPred_eq]
      exact ⟨fun hne ↦ lt_of_le_of_ne (Finset.le_max' Finset.univ k (Finset.mem_univ k)) hne,
        ne_of_lt⟩
    · have hempty : IsEmpty B := not_nonempty_iff.mp hB
      have hw : w = 1 := by
        obtain ⟨ω, rfl⟩ := cs.wordProd_surjective w
        have hnil : ω = [] := List.eq_nil_iff_forall_not_mem.mpr fun a _ ↦ hempty.elim a
        rw [hnil, cs.wordProd_nil]
      simp [hw]

/-- **Sharp repaired decomposition formula**: when `<_Δ^W` is Artinian, the deletion-order rank
decomposes as `L₀(w) = ∑ k : B, L₀(δ_k(w))` across all parabolic factors `δ_k(w)`. -/
theorem artinianRank_eq_sum_coxDeltaPart (hArt : IsArtinian cs) (w : W) :
    artinianRank cs w = ∑ k : B, artinianRank cs (coxDeltaPart cs k w) :=
  artinianRank_eq_sum_coxDeltaPart_aux (Fintype.card B) cs rfl hArt w

/-- **Counterexample on `S₃` for the literal decomposition formula**: for
`cs = TauCeti.permCoxeterSystem 3` and `w = cs.simple 0`, `L₀(w) = 1` whereas the literal
fixed-index sum `∑ _ : Fin 2, L₀(δ_max(w))` evaluates to `0`. -/
theorem example_decompositionFormula_counterexample_S3 :
    let cs := TauCeti.permCoxeterSystem 3
    let w : Equiv.Perm (Fin 3) := cs.simple 0
    artinianRank cs w = 1 ∧ coxDeltaPart cs 1 w = 1 ∧
      (∑ _ : Fin 2, artinianRank cs (coxDeltaPart cs 1 w)) = 0 := by
  intro cs w
  have hm0 : (Finset.univ : Finset (Fin 2)).min' Finset.univ_nonempty = 0 := by decide
  have hrank_w : artinianRank cs w = 1 := by
    change artinianRank cs (cs.simple (0 : Fin 2)) = 1
    rw [← hm0]
    exact artinianRank_simple_min cs
  have hdelta : coxDeltaPart cs 1 w = 1 := by
    simp [coxDeltaPart_def, w, deltaPart_def, deltaRemainder_cons, overlineDelta_of_notMem]
  refine ⟨hrank_w, hdelta, ?_⟩
  simp [hdelta]

/-- **Disproof of the literal decomposition formula**: the literal displayed formula
`L₀(w) = ∑ i, L₀(δ_max(w))` is false, witnessed by `S₃` at `w = s₀`. -/
theorem corollary_decompositionFormula_literal_disproof :
    ¬ (∀ (n : ℕ) [NeZero n] (W : Type) [Group W] (cs : CoxeterSystem (CoxeterMatrix.A n) W),
        IsArtinian cs → ∀ w : W,
          let m : Fin n := Finset.univ.max' Finset.univ_nonempty
          artinianRank cs w = ∑ _ : Fin n, artinianRank cs (coxDeltaPart cs m w)) := by
  intro h
  let cs := TauCeti.permCoxeterSystem 3
  have hinst := h 2 (Equiv.Perm (Fin 3)) cs (isArtinian_of_finite cs) (cs.simple 0)
  have hm : (Finset.univ : Finset (Fin 2)).max' Finset.univ_nonempty = 1 := by decide
  obtain ⟨hrank, _, hsum⟩ := example_decompositionFormula_counterexample_S3
  dsimp only at hinst
  rw [hm, hrank, hsum] at hinst
  exact absurd hinst (by decide)

end DecompositionFormula

end Papers.arxiv_2407_07881
