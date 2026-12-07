module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Oothan Nweit, Daqing Yang, "On the mod $k$
   chromatic index of graphs", arXiv:2403.03614v3 (arXiv:2403.03614),
   https://arxiv.org/abs/2403.03614, DOI: https://doi.org/10.46298/dmtcs.13187. Original paper
   copyright (c) 2024 Oothan Nweit, Daqing Yang, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5 of
   CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Nat.ModEq

import PaperLib.Combinatorics.SimpleGraph.OrientationDensity

/-!
# Backward-Peeling Vertex Orderings and Partial Coloring Primitives (`arXiv:2403.03614v3`)

Develops the linear-ordering lemma and step-by-step partial star-coloring primitives for
Nweit–Yang (`arXiv:2403.03614v3`), *"On the mod $k$ chromatic index of graphs"*, proved
completely under standard Lean axioms:

1. **Backward-peeling linear ordering**:
   - `exists_linearOrder_ncard_inNeighbors_lt_le` and
     `exists_linearOrder_ncard_inNeighbors_lt_le_of_outDegree`: every finite digraph `D` whose
     out-neighborhoods have size at most `d` admits a `LinearOrder V` in which every vertex has at
     most `d` preceding in-neighbors.
2. **Greedy injective and modular partial-assignment engines**:
   - `exists_injOn_avoiding`: greedy injective color selection avoiding per-vertex forbidden sets.
   - `exists_max_modEq_mixed_partial_assignment`: maximal subset coloring in a palette `A`
     achieving multiplicity `0 mod k` on a pre-used subset `U₀ ⊆ A` and `1 mod k` on every active
     color of `A \ U₀`, leaving fewer than `A.card` unassigned vertices via bipartite double
     counting (powering Section 2's `171k - 87` remark).
   - `exists_max_modEq_partial_assignment`: the `U₀ = ∅` specialization achieving multiplicity
     `1 mod k` on every active color of `A` (powering Lemma `\label{Key}`).
3. **Partial star-coloring update and incident used-color sets**:
   - `updateStar`, `usedC1`, `usedX`, and `disjoint_inl_inr`, equipped with complete `_def` and
     `@[simp]` membership/update characterizations so downstream modules never unfold them.

## Main declarations

- `Papers.arxiv_2403_03614.exists_linearOrder_ncard_inNeighbors_lt_le`
- `Papers.arxiv_2403_03614.exists_linearOrder_ncard_inNeighbors_lt_le_of_outDegree`
- `Papers.arxiv_2403_03614.exists_injOn_avoiding`
- `Papers.arxiv_2403_03614.exists_max_modEq_mixed_partial_assignment`
- `Papers.arxiv_2403_03614.exists_max_modEq_partial_assignment`
- `Papers.arxiv_2403_03614.updateStar`
- `Papers.arxiv_2403_03614.usedC1`
- `Papers.arxiv_2403_03614.usedX`
- `Papers.arxiv_2403_03614.usedX_card_le_outNeighbors`
- `Papers.arxiv_2403_03614.disjoint_inl_inr`

## Source correspondence

- `mkkk-11-07-dmtcs-episciences.tex` (`arXiv:2403.03614v3`):
  - Section 2 Lemma `\label{HM-LL}` (`lines 232–247`):
    `exists_linearOrder_ncard_inNeighbors_lt_le`,
    `exists_linearOrder_ncard_inNeighbors_lt_le_of_outDegree`.
  - Section 2 Lemma `\label{Key}` bipartite double-counting and greedy steps (`lines 315–369`):
    `exists_injOn_avoiding`, `exists_max_modEq_partial_assignment`, `updateStar`, `usedC1`,
    `usedX`.
  - Section 2 `\remark` (`lines 413–418`) mixed `0 mod k` / `1 mod k` partial-assignment step:
    `exists_max_modEq_mixed_partial_assignment`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2403_03614

open Finset SimpleGraph

universe u

/-! ### Backward-peeling linear ordering -/

/-- Every finite digraph on a `Fintype` vertex type `V` with `D.outDegree v ≤ d` for all `v`
admits a `LinearOrder` on `V` under which every vertex `u` has at most `d` preceding
in-neighbors. -/
theorem exists_linearOrder_ncard_inNeighbors_lt_le_of_outDegree {V : Type u} [Fintype V]
    (D : Digraph V) {d : ℕ} (hout : ∀ v : V, D.outDegree v ≤ d) :
    ∃ inst : LinearOrder V,
      ∀ u : V, ({v : V | @LT.lt V inst.toLT v u ∧ D.Adj v u} : Set V).ncard ≤ d := by
  obtain ⟨σ, hin⟩ := D.exists_equiv_fin_ncard_inNeighbors_lt_le hout
  let inst : LinearOrder V := LinearOrder.lift' σ.symm σ.symm.injective
  refine ⟨inst, fun u ↦ ?_⟩
  let i : Fin (Fintype.card V) := σ.symm u
  have himg : σ.symm '' ({v : V | @LT.lt V inst.toLT v u ∧ D.Adj v u} : Set V) =
      {j : Fin (Fintype.card V) | j < i ∧ D.Adj (σ j) (σ i)} := by
    ext j
    simp only [Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨v, ⟨hlt, hadj⟩, rfl⟩
      exact ⟨hlt, by simpa [i] using hadj⟩
    · rintro ⟨hlt, hadj⟩
      refine ⟨σ j, ⟨?_, ?_⟩, σ.symm_apply_apply j⟩
      · change σ.symm (σ j) < σ.symm u
        simpa [i] using hlt
      · simpa [i] using hadj
  rw [← Set.ncard_image_of_injective _ σ.symm.injective, himg]
  exact hin i

/-- Every finite digraph `D` whose out-neighborhoods have cardinality at most `d` admits a
`LinearOrder` on `V` under which every vertex `u` has at most `d` preceding in-neighbors. -/
theorem exists_linearOrder_ncard_inNeighbors_lt_le {V : Type u} [Finite V]
    (D : Digraph V) {d : ℕ} (hout : ∀ v : V, (D.outNeighborSet v).ncard ≤ d) :
    ∃ inst : LinearOrder V,
      ∀ u : V, ({v : V | @LT.lt V inst.toLT v u ∧ D.Adj v u} : Set V).ncard ≤ d := by
  let _ : Fintype V := Fintype.ofFinite V
  refine exists_linearOrder_ncard_inNeighbors_lt_le_of_outDegree D fun v ↦ ?_
  rw [D.outDegree_eq_ncard]
  exact hout v

/-! ### Greedy injective and modular partial-assignment primitives -/

/-- Greedy injective assignment avoiding per-vertex forbidden sets: if `(forb w).card + W.card ≤
B.card` for every `w ∈ W`, then there exists `col : V → α` injective on `W` choosing a color in
`B \ forb w` for every `w ∈ W`. -/
theorem exists_injOn_avoiding {V α : Type*} [Nonempty α]
    (W : Finset V) (B : Finset α) (forb : V → Finset α)
    (hcard : ∀ w ∈ W, (forb w).card + W.card ≤ B.card) :
    ∃ col : V → α, Set.InjOn col W ∧ ∀ w ∈ W, col w ∈ B ∧ col w ∉ forb w := by
  classical
  suffices key : ∀ T : Finset V, T ⊆ W →
      ∃ col : V → α, Set.InjOn col T ∧ ∀ w ∈ T, col w ∈ B ∧ col w ∉ forb w from
    key W Subset.rfl
  intro T
  induction T using Finset.induction_on with
  | empty =>
    refine fun _ ↦ ⟨fun _ ↦ Classical.arbitrary α, ?_, fun w hw ↦ by simp at hw⟩
    intro x hx; simp at hx
  | insert w T hwT ih =>
    intro hsub
    have hTsub : T ⊆ W := (Finset.subset_insert w T).trans hsub
    obtain ⟨col, hinj, hcol⟩ := ih hTsub
    have hwW : w ∈ W := hsub (Finset.mem_insert_self w T)
    have hlt_card : T.card < W.card :=
      Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hTsub, fun h ↦ hwT (h ▸ hwW)⟩)
    have hbad_lt : (forb w ∪ T.image col).card < B.card := by
      have h1 := Finset.card_union_le (forb w) (T.image col)
      have h2 : (T.image col).card ≤ T.card := Finset.card_image_le
      have h3 := hcard w hwW
      omega
    obtain ⟨b, hbB, hbn⟩ := Finset.exists_mem_notMem_of_card_lt_card hbad_lt
    have hbn_forb : b ∉ forb w := fun h ↦ hbn (Finset.mem_union_left _ h)
    have hbn_img : b ∉ T.image col := fun h ↦ hbn (Finset.mem_union_right _ h)
    refine ⟨Function.update col w b, ?_, ?_⟩
    · intro x hx y hy heq
      rw [Finset.mem_coe, Finset.mem_insert] at hx hy
      rcases hx with rfl | hxT <;> rcases hy with rfl | hyT
      · rfl
      · exfalso
        rw [Function.update_self, Function.update_of_ne (by rintro rfl; exact hwT hyT)] at heq
        exact hbn_img (Finset.mem_image.mpr ⟨y, hyT, heq.symm⟩)
      · exfalso
        rw [Function.update_of_ne (by rintro rfl; exact hwT hxT), Function.update_self] at heq
        exact hbn_img (Finset.mem_image.mpr ⟨x, hxT, heq⟩)
      · rw [Function.update_of_ne (by rintro rfl; exact hwT hxT),
          Function.update_of_ne (by rintro rfl; exact hwT hyT)] at heq
        exact hinj hxT hyT heq
    · intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hxT
      · simp only [Function.update_self]
        exact ⟨hbB, hbn_forb⟩
      · rw [Function.update_of_ne (by rintro rfl; exact hwT hxT)]
        exact hcol x hxT

/-- Bipartite double-counting helper: if `A` is nonempty, `A.card ≤ R.card`, and every `w ∈ R` has
an available subset `avail w ⊆ A` of size at least `k + 1`, then some color `a₀ ∈ A` is available
at `k + 1` or more vertices of `R`. -/
private lemma exists_mem_card_filter_avail_ge {V α : Type*} [DecidableEq α]
    {k : ℕ} {R : Finset V} {A : Finset α} (hAne : A.Nonempty) (hge : A.card ≤ R.card)
    {avail : V → Finset α} (havail : ∀ w ∈ R, avail w ⊆ A ∧ k + 1 ≤ (avail w).card) :
    ∃ a₀ ∈ A, k + 1 ≤ (R.filter fun w ↦ a₀ ∈ avail w).card := by
  have hdouble :
      ∑ a ∈ A, (R.filter fun w ↦ a ∈ avail w).card = ∑ w ∈ R, (avail w).card := by
    calc ∑ a ∈ A, (R.filter fun w ↦ a ∈ avail w).card
        = ∑ a ∈ A, ∑ w ∈ R, if a ∈ avail w then 1 else 0 :=
            Finset.sum_congr rfl fun a _ ↦ Finset.card_filter _ _
      _ = ∑ w ∈ R, ∑ a ∈ A, if a ∈ avail w then 1 else 0 := Finset.sum_comm
      _ = ∑ w ∈ R, (A.filter fun a ↦ a ∈ avail w).card :=
            Finset.sum_congr rfl fun w _ ↦ (Finset.card_filter _ _).symm
      _ = ∑ w ∈ R, (avail w).card := by
            refine Finset.sum_congr rfl fun w hw ↦ ?_
            have hsubA := (havail w hw).1
            congr 1
            ext a
            exact ⟨fun h ↦ (Finset.mem_filter.mp h).2, fun h ↦ Finset.mem_filter.mpr ⟨hsubA h, h⟩⟩
  have hsum_ge : A.card * (k + 1) ≤ ∑ a ∈ A, (R.filter fun w ↦ a ∈ avail w).card := by
    rw [hdouble]
    calc A.card * (k + 1)
        ≤ R.card * (k + 1) := Nat.mul_le_mul_right (k + 1) hge
      _ = ∑ _w ∈ R, (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ ∑ w ∈ R, (avail w).card := Finset.sum_le_sum fun w hw ↦ (havail w hw).2
  by_contra! hlt
  have hsum_le : ∑ a ∈ A, (R.filter fun w ↦ a ∈ avail w).card ≤ A.card * k := by
    calc ∑ a ∈ A, (R.filter fun w ↦ a ∈ avail w).card
        ≤ ∑ _a ∈ A, k := Finset.sum_le_sum fun a ha ↦ Nat.le_of_lt_succ (hlt a ha)
      _ = A.card * k := by rw [Finset.sum_const, smul_eq_mul]
  have hApos : 0 < A.card := hAne.card_pos
  rw [Nat.mul_add, Nat.mul_one] at hsum_ge
  omega

/-- Fiber preservation on colors `a ≠ a₀` when extending a partial assignment from `W₁` to
`W₁ ∪ T` with constant color `a₀` on a disjoint set `T`. -/
private lemma filter_union_ite_eq_of_ne {V α : Type*} [DecidableEq V] [DecidableEq α]
    {W₁ T : Finset V} (hdisj : Disjoint W₁ T) (col₁ : V → α) {a₀ a : α} (ha : a ≠ a₀) :
    ((W₁ ∪ T).filter fun w ↦ (if w ∈ T then a₀ else col₁ w) = a) =
      W₁.filter fun w ↦ col₁ w = a := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hw1 | hwT, hcol⟩
    · have hwnot : w ∉ T := Finset.disjoint_left.mp hdisj hw1
      exact ⟨hw1, by simpa [hwnot] using hcol⟩
    · simp only [hwT, ↓reduceIte] at hcol
      exact (ha hcol.symm).elim
  · rintro ⟨hw1, hcol⟩
    have hwnot : w ∉ T := Finset.disjoint_left.mp hdisj hw1
    exact ⟨Or.inl hw1, by simpa [hwnot] using hcol⟩

/-- Fiber union identity at `a₀` when extending a partial assignment from `W₁` to `W₁ ∪ T` with
constant color `a₀` on a disjoint set `T`. -/
private lemma filter_union_ite_eq_self {V α : Type*} [DecidableEq V] [DecidableEq α]
    {W₁ T : Finset V} (hdisj : Disjoint W₁ T) (col₁ : V → α) (a₀ : α) :
    ((W₁ ∪ T).filter fun w ↦ (if w ∈ T then a₀ else col₁ w) = a₀) =
      (W₁.filter fun w ↦ col₁ w = a₀) ∪ T := by
  ext w
  simp only [Finset.mem_filter, Finset.mem_union]
  constructor
  · rintro ⟨hw1 | hwT, hcol⟩
    · have hwnot : w ∉ T := Finset.disjoint_left.mp hdisj hw1
      simp only [hwnot, ↓reduceIte] at hcol
      exact Or.inl ⟨hw1, hcol⟩
    · exact Or.inr hwT
  · rintro (⟨hw1, hcol⟩ | hwT)
    · have hwnot : w ∉ T := Finset.disjoint_left.mp hdisj hw1
      exact ⟨Or.inl hw1, by simpa [hwnot] using hcol⟩
    · exact ⟨Or.inr hwT, by simp [hwT]⟩

/-- Maximal mixed `0 mod k` / `1 mod k` partial assignment: given `1 ≤ k`, a vertex set `W`, a
nonempty color palette `A` with distinguished subset `U₀ ⊆ A`, and per-vertex available sets
`avail w ⊆ A` of cardinality at least `k + 1` on `W`, there exists `W₁ ⊆ W` with
`(W \ W₁).card < A.card` and an assignment `col₁ : V → α` choosing `col₁ w ∈ avail w` on `W₁`
such that every `a ∈ U₀` appears `0 mod k` times on `W₁` while every used `a ∈ A \ U₀` appears
`1 mod k` times on `W₁`. -/
theorem exists_max_modEq_mixed_partial_assignment {V α : Type*} [DecidableEq V] [DecidableEq α]
    {k : ℕ} (hk : 1 ≤ k) (W : Finset V) (A U₀ : Finset α) (hU₀ : U₀ ⊆ A) (hAne : A.Nonempty)
    (avail : V → Finset α) (havail : ∀ w ∈ W, avail w ⊆ A ∧ k + 1 ≤ (avail w).card) :
    ∃ (W₁ : Finset V) (col₁ : V → α),
      W₁ ⊆ W ∧
      (W \ W₁).card < A.card ∧
      (∀ w ∈ W₁, col₁ w ∈ avail w) ∧
      (∀ a ∈ U₀, (W₁.filter fun w ↦ col₁ w = a).card ≡ 0 [MOD k]) ∧
      (∀ a ∈ A \ U₀, (W₁.filter fun w ↦ col₁ w = a).Nonempty →
        (W₁.filter fun w ↦ col₁ w = a).card ≡ 1 [MOD k]) := by
  classical
  let Valid : Finset V → Prop := fun S ↦
    ∃ col : V → α,
      (∀ w ∈ S, col w ∈ avail w) ∧
      (∀ a ∈ U₀, (S.filter fun w ↦ col w = a).card ≡ 0 [MOD k]) ∧
      (∀ a ∈ A \ U₀, (S.filter fun w ↦ col w = a).Nonempty →
        (S.filter fun w ↦ col w = a).card ≡ 1 [MOD k])
  let cands : Finset (Finset V) := W.powerset.filter Valid
  have hempty_valid : Valid ∅ :=
    ⟨fun _ ↦ hAne.choose, fun w hw ↦ by simp at hw, fun _ _ ↦ by simp [Nat.ModEq],
      fun _ _ ⟨w, hw⟩ ↦ by simp at hw⟩
  obtain ⟨W₁, hW₁mem, hW₁max⟩ := Finset.exists_max_image cands Finset.card
    ⟨∅, Finset.mem_filter.mpr ⟨Finset.empty_mem_powerset W, hempty_valid⟩⟩
  obtain ⟨hW₁pow, ⟨col₁, hcol₁_avail, hcol₁_mod0, hcol₁_mod1⟩⟩ := Finset.mem_filter.mp hW₁mem
  have hW₁sub : W₁ ⊆ W := Finset.mem_powerset.mp hW₁pow
  refine ⟨W₁, col₁, hW₁sub, ?_, hcol₁_avail, hcol₁_mod0, hcol₁_mod1⟩
  by_contra! hge
  let R := W \ W₁
  obtain ⟨a₀, ha₀A, ha₀card⟩ := exists_mem_card_filter_avail_ge hAne hge
    fun w hw ↦ havail w (Finset.sdiff_subset hw)
  let S := R.filter fun w ↦ a₀ ∈ avail w
  have hSR : S ⊆ R := Finset.filter_subset _ _
  have hSW : S ⊆ W := hSR.trans Finset.sdiff_subset
  have hstep_T : ∀ {T : Finset V}, T ⊆ S → 0 < T.card →
      (a₀ ∈ U₀ →
        ((W₁ ∪ T).filter fun w ↦ (if w ∈ T then a₀ else col₁ w) = a₀).card ≡ 0 [MOD k]) →
      (a₀ ∈ A \ U₀ →
        ((W₁ ∪ T).filter fun w ↦ (if w ∈ T then a₀ else col₁ w) = a₀).card ≡ 1 [MOD k]) →
      False := by
    intro T hTS hTpos hmod0_a0 hmod1_a0
    have hTsubW : T ⊆ W := hTS.trans hSW
    have hdisj : Disjoint W₁ T := Finset.disjoint_left.mpr fun w hw1 hwT ↦
      (Finset.mem_sdiff.mp (hSR (hTS hwT))).2 hw1
    let W₂ := W₁ ∪ T
    let col₂ : V → α := fun w ↦ if w ∈ T then a₀ else col₁ w
    have hW₂valid : Valid W₂ := by
      refine ⟨col₂, fun w hw ↦ ?_, fun a ha ↦ ?_, fun a ha hne ↦ ?_⟩
      · rcases Finset.mem_union.mp hw with hw1 | hwT
        · have hwnot : w ∉ T := Finset.disjoint_left.mp hdisj hw1
          simpa [col₂, hwnot] using hcol₁_avail w hw1
        · simp only [col₂, hwT, ↓reduceIte]
          exact (Finset.mem_filter.mp (hTS hwT)).2
      · by_cases ha0 : a = a₀
        · subst ha0; exact hmod0_a0 ha
        · rw [filter_union_ite_eq_of_ne hdisj col₁ ha0]
          exact hcol₁_mod0 a ha
      · by_cases ha0 : a = a₀
        · subst ha0; exact hmod1_a0 ha
        · have hfilt_eq := filter_union_ite_eq_of_ne hdisj col₁ ha0
          rw [hfilt_eq]
          exact hcol₁_mod1 a ha (hfilt_eq ▸ hne)
    have hW₂le := hW₁max W₂ (Finset.mem_filter.mpr
      ⟨Finset.mem_powerset.mpr (Finset.union_subset hW₁sub hTsubW), hW₂valid⟩)
    rw [Finset.card_union_of_disjoint hdisj] at hW₂le
    omega
  rw [← Finset.union_sdiff_of_subset hU₀] at ha₀A
  rcases Finset.mem_union.mp ha₀A with ha₀U | ha₀diff
  · obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq ((Nat.le_succ k).trans ha₀card)
    have hdisj : Disjoint W₁ T := Finset.disjoint_left.mpr fun w hw1 hwT ↦
      (Finset.mem_sdiff.mp (hSR (hTS hwT))).2 hw1
    have hdisj_filt : Disjoint (W₁.filter fun w ↦ col₁ w = a₀) T :=
      Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hdisj
    refine hstep_T hTS (by omega) (fun _ ↦ ?_)
      (fun hd ↦ ((Finset.mem_sdiff.mp hd).2 ha₀U).elim)
    rw [filter_union_ite_eq_self hdisj col₁ a₀, Finset.card_union_of_disjoint hdisj_filt, hTcard]
    have hmod0 := hcol₁_mod0 a₀ ha₀U
    rw [Nat.ModEq, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]
    exact hmod0
  · have ha₀notU : a₀ ∉ U₀ := (Finset.mem_sdiff.mp ha₀diff).2
    by_cases hused : (W₁.filter fun w ↦ col₁ w = a₀).Nonempty
    · obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq ((Nat.le_succ k).trans ha₀card)
      have hdisj : Disjoint W₁ T := Finset.disjoint_left.mpr fun w hw1 hwT ↦
        (Finset.mem_sdiff.mp (hSR (hTS hwT))).2 hw1
      have hdisj_filt : Disjoint (W₁.filter fun w ↦ col₁ w = a₀) T :=
        Finset.disjoint_of_subset_left (Finset.filter_subset _ _) hdisj
      refine hstep_T hTS (by omega) (fun hU ↦ (ha₀notU hU).elim) (fun _ ↦ ?_)
      rw [filter_union_ite_eq_self hdisj col₁ a₀,
        Finset.card_union_of_disjoint hdisj_filt, hTcard]
      have hmod1 := hcol₁_mod1 a₀ ha₀diff hused
      rw [Nat.ModEq, Nat.add_mod, Nat.mod_self, add_zero, Nat.mod_mod]
      exact hmod1
    · obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq ha₀card
      have hdisj : Disjoint W₁ T := Finset.disjoint_left.mpr fun w hw1 hwT ↦
        (Finset.mem_sdiff.mp (hSR (hTS hwT))).2 hw1
      have hfilt_empty : (W₁.filter fun w ↦ col₁ w = a₀) = ∅ :=
        Finset.not_nonempty_iff_eq_empty.mp hused
      refine hstep_T hTS (by omega) (fun hU ↦ (ha₀notU hU).elim) (fun _ ↦ ?_)
      rw [filter_union_ite_eq_self hdisj col₁ a₀, hfilt_empty, Finset.empty_union, hTcard,
        Nat.ModEq, Nat.add_mod_left]

/-- Maximal `1 mod k` partial assignment: given `1 ≤ k`, a vertex set `W`, a nonempty palette `A`,
and per-vertex available sets `avail w ⊆ A` of cardinality at least `k + 1` on `W`, there exists
`W₁ ⊆ W` with `(W \ W₁).card < A.card` and `col₁ : V → α` choosing `col₁ w ∈ avail w` on `W₁`
such that every color of `A` used on `W₁` appears `1 mod k` times. -/
theorem exists_max_modEq_partial_assignment {V α : Type*} [DecidableEq V] [DecidableEq α]
    {k : ℕ} (hk : 1 ≤ k) (W : Finset V) (A : Finset α) (hAne : A.Nonempty)
    (avail : V → Finset α) (havail : ∀ w ∈ W, avail w ⊆ A ∧ k + 1 ≤ (avail w).card) :
    ∃ (W₁ : Finset V) (col₁ : V → α),
      W₁ ⊆ W ∧
      (W \ W₁).card < A.card ∧
      (∀ w ∈ W₁, col₁ w ∈ avail w) ∧
      (∀ a ∈ A, (W₁.filter fun w ↦ col₁ w = a).Nonempty →
        (W₁.filter fun w ↦ col₁ w = a).card ≡ 1 [MOD k]) := by
  obtain ⟨W₁, col₁, hW₁sub, hrem, havail₁, _, hmod₁⟩ :=
    exists_max_modEq_mixed_partial_assignment hk W A ∅ (Finset.empty_subset A) hAne avail havail
  refine ⟨W₁, col₁, hW₁sub, hrem, havail₁, fun a ha ↦ ?_⟩
  exact hmod₁ a (by simpa using ha)

/-! ### Partial star-coloring update and incident used-color sets -/

/-- Updates a partial edge coloring `c : Sym2 V → Option α` along the star centered at `v` over a
neighbor finset `U`, assigning `some (col w)` to each edge `s(v, w)` with `w ∈ U` and preserving
`c e` elsewhere. -/
noncomputable def updateStar {V α : Type*} (v : V) (U : Finset V) (col : V → α)
    (c : Sym2 V → Option α) (e : Sym2 V) : Option α :=
  @dite (Option α) (∃ w ∈ U, s(v, w) = e) (Classical.propDecidable _)
    (fun h ↦ some (col h.choose)) (fun _ ↦ c e)

/-- Unapplied definitional equality for `updateStar`. -/
lemma updateStar_def {V α : Type*} (v : V) (U : Finset V) (col : V → α)
    (c : Sym2 V → Option α) :
    updateStar v U col c = fun e ↦
      @dite (Option α) (∃ w ∈ U, s(v, w) = e) (Classical.propDecidable _)
        (fun h ↦ some (col h.choose)) (fun _ ↦ c e) := by
  funext e; rfl

/-- Updating along an empty neighbor set leaves the partial coloring unchanged. -/
@[simp] theorem updateStar_empty {V α : Type*} (v : V) (col : V → α)
    (c : Sym2 V → Option α) (e : Sym2 V) :
    updateStar v ∅ col c e = c e := by
  rw [updateStar, dite_eq_right_of_eq_false (eq_false fun ⟨_, hw, _⟩ ↦ by simp at hw)]

/-- Evaluating `updateStar v U col c` at a star edge `s(v, z)` with `z ∈ U` and `v ∉ U` yields
`some (col z)`. -/
theorem updateStar_mk_self {V α : Type*} {v : V} {U : Finset V}
    (hv : v ∉ U) (col : V → α) (c : Sym2 V → Option α) {z : V} (hz : z ∈ U) :
    updateStar v U col c s(v, z) = some (col z) := by
  have hex : ∃ w ∈ U, s(v, w) = s(v, z) := ⟨z, hz, rfl⟩
  rw [updateStar, dite_eq_left_of_eq_true (eq_true hex)]
  congr 2
  obtain ⟨hwU, hweq⟩ := hex.choose_spec
  rcases Sym2.eq_iff.mp hweq with ⟨_, h⟩ | ⟨_, hwv⟩
  · exact h
  · exact (hv (hwv ▸ hwU)).elim

/-- Symmetric form of `updateStar_mk_self` at `s(z, v)` with `z ∈ U` and `v ∉ U`. -/
theorem updateStar_mk_self_swap {V α : Type*} {v : V} {U : Finset V}
    (hv : v ∉ U) (col : V → α) (c : Sym2 V → Option α) {z : V} (hz : z ∈ U) :
    updateStar v U col c s(z, v) = some (col z) := by
  rw [Sym2.eq_swap]
  exact updateStar_mk_self hv col c hz

/-- Evaluating `updateStar v U col c` outside the star `{s(v, w) | w ∈ U}` preserves `c e`. -/
theorem updateStar_of_ne {V α : Type*} {v : V} {U : Finset V}
    (col : V → α) (c : Sym2 V → Option α) {e : Sym2 V} (hne : ∀ w ∈ U, s(v, w) ≠ e) :
    updateStar v U col c e = c e := by
  rw [updateStar, dite_eq_right_of_eq_false (eq_false fun ⟨w, hw, heq⟩ ↦ hne w hw heq)]

/-- Complete value characterization of `updateStar v U col c e = some a` when `v ∉ U`. -/
theorem updateStar_eq_some_iff {V α : Type*} {v : V} {U : Finset V}
    (hv : v ∉ U) (col : V → α) (c : Sym2 V → Option α) (e : Sym2 V) (a : α) :
    updateStar v U col c e = some a ↔
      (∃ w ∈ U, e = s(v, w) ∧ col w = a) ∨ ((∀ w ∈ U, s(v, w) ≠ e) ∧ c e = some a) := by
  by_cases hex : ∃ w ∈ U, s(v, w) = e
  · obtain ⟨w, hw, rfl⟩ := hex
    rw [updateStar_mk_self hv col c hw, Option.some.injEq]
    constructor
    · intro h
      exact Or.inl ⟨w, hw, rfl, h⟩
    · rintro (⟨w', hw', hweq, hw'col⟩ | ⟨hno, _⟩)
      · rcases Sym2.eq_iff.mp hweq with ⟨_, hw'eq⟩ | ⟨rfl, _⟩
        · exact hw'eq ▸ hw'col
        · exact (hv hw').elim
      · exact (hno w hw rfl).elim
  · push Not at hex
    rw [updateStar_of_ne col c hex]
    refine ⟨fun h ↦ Or.inr ⟨hex, h⟩, fun h ↦ ?_⟩
    rcases h with ⟨w, hw, heq, _⟩ | ⟨_, h⟩
    · exact (hex w hw heq.symm).elim
    · exact h

/-- Subset of colors in `C₁` already assigned by a partial coloring `c` to some edge incident with
vertex `x`. -/
noncomputable def usedC1 {V α : Type*} (C₁ : Finset α)
    (c : Sym2 V → Option α) (x : V) : Finset α :=
  @Finset.filter α (fun a ↦ ∃ y : V, c s(x, y) = some a) (Classical.decPred _) C₁

/-- Unapplied definitional equality for `usedC1`. -/
lemma usedC1_def {V α : Type*} (C₁ : Finset α) (c : Sym2 V → Option α) :
    usedC1 C₁ c = fun x ↦
      @Finset.filter α (fun a ↦ ∃ y : V, c s(x, y) = some a) (Classical.decPred _) C₁ := by
  funext x; rfl

/-- Membership characterization for `usedC1`. -/
@[simp, grind =] theorem mem_usedC1 {V α : Type*} {C₁ : Finset α} {c : Sym2 V → Option α}
    {x : V} {a : α} :
    a ∈ usedC1 C₁ c x ↔ a ∈ C₁ ∧ ∃ y : V, c s(x, y) = some a := by
  simp only [usedC1, Finset.mem_filter]

/-- Every color in `usedC1 C₁ c x` belongs to `C₁`. -/
theorem usedC1_subset {V α : Type*} (C₁ : Finset α) (c : Sym2 V → Option α) (x : V) :
    usedC1 C₁ c x ⊆ C₁ :=
  fun _ ha ↦ (mem_usedC1.mp ha).1

/-- No colors of `C₁` are used under the empty partial coloring `fun _ ↦ none`. -/
@[simp] theorem usedC1_none {V α : Type*} (C₁ : Finset α) (x : V) :
    usedC1 C₁ (fun _ : Sym2 V ↦ none) x = ∅ := by
  ext a; simp

/-- Subset of colors in `C₂` already assigned by a partial coloring `c` to some outgoing arc of
`D` from vertex `x`. -/
noncomputable def usedX {V α : Type*} (D : Digraph V) (C₂ : Finset α)
    (c : Sym2 V → Option α) (x : V) : Finset α :=
  @Finset.filter α (fun a ↦ ∃ y : V, D.Adj x y ∧ c s(x, y) = some a) (Classical.decPred _) C₂

/-- Unapplied definitional equality for `usedX`. -/
lemma usedX_def {V α : Type*} (D : Digraph V) (C₂ : Finset α) (c : Sym2 V → Option α) :
    usedX D C₂ c = fun x ↦
      @Finset.filter α (fun a ↦ ∃ y : V, D.Adj x y ∧ c s(x, y) = some a)
        (Classical.decPred _) C₂ := by
  funext x; rfl

/-- Membership characterization for `usedX`. -/
@[simp, grind =] theorem mem_usedX {V α : Type*} {D : Digraph V} {C₂ : Finset α}
    {c : Sym2 V → Option α} {x : V} {a : α} :
    a ∈ usedX D C₂ c x ↔ a ∈ C₂ ∧ ∃ y : V, D.Adj x y ∧ c s(x, y) = some a := by
  simp only [usedX, Finset.mem_filter]

/-- Every color in `usedX D C₂ c x` belongs to `C₂`. -/
theorem usedX_subset {V α : Type*} (D : Digraph V) (C₂ : Finset α)
    (c : Sym2 V → Option α) (x : V) :
    usedX D C₂ c x ⊆ C₂ :=
  fun _ ha ↦ (mem_usedX.mp ha).1

/-- No outgoing colors of `C₂` are used under the empty partial coloring `fun _ ↦ none`. -/
@[simp] theorem usedX_none {V α : Type*} (D : Digraph V) (C₂ : Finset α) (x : V) :
    usedX D C₂ (fun _ : Sym2 V ↦ none) x = ∅ := by
  ext a; simp

/-- At any vertex `v`, at most `D.outDegree v` colors of `C₂` appear on outgoing arcs of `v`. -/
theorem usedX_card_le_outNeighbors {V α : Type*} [Fintype V]
    (D : Digraph V) (C₂ : Finset α) (c₀ : Sym2 V → Option α) (v : V) :
    (usedX D C₂ c₀ v).card ≤ D.outDegree v := by
  classical
  rw [Digraph.outDegree_eq_card_filter]
  refine Finset.card_le_card_of_injOn
    (fun a ↦ if h : ∃ y, D.Adj v y ∧ c₀ s(v, y) = some a then h.choose else v) ?_ ?_
  · intro a ha
    have hex := (mem_usedX.mp (Finset.mem_coe.mp ha)).2
    simp only [hex, ↓reduceDIte, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hex.choose_spec.1
  · intro a₁ ha₁ a₂ ha₂ heq
    have hex₁ := (mem_usedX.mp (Finset.mem_coe.mp ha₁)).2
    have hex₂ := (mem_usedX.mp (Finset.mem_coe.mp ha₂)).2
    simp only [hex₁, hex₂, ↓reduceDIte] at heq
    exact Option.some.inj (hex₁.choose_spec.2.symm.trans
      (congrArg (fun y ↦ c₀ s(v, y)) heq |>.trans hex₂.choose_spec.2))

/-- `[Finite V]` form of `usedX_card_le_outNeighbors` stated via `(D.outNeighborSet v).ncard`. -/
theorem usedX_card_le_outNeighborSet {V α : Type*} [Finite V]
    (D : Digraph V) (C₂ : Finset α) (c₀ : Sym2 V → Option α) (v : V) :
    (usedX D C₂ c₀ v).card ≤ (D.outNeighborSet v).ncard := by
  let _ : Fintype V := Fintype.ofFinite V
  rw [← D.outDegree_eq_ncard]
  exact usedX_card_le_outNeighbors D C₂ c₀ v

/-- The canonical left and right embeddings of `Fin n₁` and `Fin n₂` into `Fin n₁ ⊕ Fin n₂` form
disjoint finsets. -/
theorem disjoint_inl_inr {n₁ n₂ : ℕ} :
    Disjoint (Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩ : Finset (Fin n₁ ⊕ Fin n₂))
      (Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩) := by
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  obtain ⟨_, _, rfl⟩ := Finset.mem_map.mp hx1
  obtain ⟨_, _, h⟩ := Finset.mem_map.mp hx2
  cases h

end Papers.arxiv_2403_03614
