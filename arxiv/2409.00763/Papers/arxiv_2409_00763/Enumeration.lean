module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Lyons, McCabe Olsen,
   "Self-Reachable Chip Configurations on Trees", arXiv:2409.00763 (v1),
   https://arxiv.org/abs/2409.00763v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2409_00763.MutualReachability

/-!
# Enumeration of Self-Reachable Configurations on Trees (`arXiv:2409.00763v1`)

This module formalizes Section 5 of Benjamin Lyons and McCabe Olsen, *Self-Reachable Chip
Configurations on Trees*, `arXiv:2409.00763v1` (`main.tex`),
establishing entrywise chip monotonicity for self-reachability on connected graphs, explicit
bijections for the three leaf-multiplicity classes on trees, independence of
`(selfReachableFinset T ℓ).card` from the structure of an `n`-vertex tree `T`, the initial
conditions and linear recurrence for `C_{ℓ, n}` (OEIS A049600), and concrete evaluations across
the two non-isomorphic `4`-vertex trees, proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2409_00763.isSelfReachable_of_le`
- `Papers.arxiv_2409_00763.selfReachableClassOneEquiv`,
  `Papers.arxiv_2409_00763.selfReachableClassTwoEquiv`,
  `Papers.arxiv_2409_00763.selfReachableClassThreeEquiv`
- `Papers.arxiv_2409_00763.card_selfReachableFinset_induce_le`,
  `Papers.arxiv_2409_00763.natCast_card_selfReachableFinset_leaf_rec`,
  `Papers.arxiv_2409_00763.card_selfReachableFinset_leaf_rec`
- `Papers.arxiv_2409_00763.treeSelfReachableCount`,
  `Papers.arxiv_2409_00763.card_selfReachableFinset_eq_treeSelfReachableCount`,
  `Papers.arxiv_2409_00763.card_selfReachableFinset_eq_of_isTree`,
  `Papers.arxiv_2409_00763.treeSelfReachableCount_rec`,
  `Papers.arxiv_2409_00763.treeSelfReachableCount_sub_two_le`,
  `Papers.arxiv_2409_00763.natCast_treeSelfReachableCount_rec`,
  `Papers.arxiv_2409_00763.card_selfReachableFinset_rec_of_isTree`,
  `Papers.arxiv_2409_00763.natCast_card_selfReachableFinset_rec_of_isTree`
- `Papers.arxiv_2409_00763.treeSelfReachableCount_small_values`,
  `Papers.arxiv_2409_00763.clawGraphFour`,
  `Papers.arxiv_2409_00763.four_vertex_trees_enumeration_witness`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2409.00763v1`), Section 5:
- `\label{Add Chips to SRC}` (`lines 1118–1124`): `isSelfReachable_of_le`.
- `\label{srccountingtheorem}` and `\label{eq4.1}` (`lines 1100–1110`, proved `lines 1129–1171`):
  `selfReachableClassOneEquiv`, `selfReachableClassTwoEquiv`, `selfReachableClassThreeEquiv`,
  `card_selfReachableFinset_induce_le`, `natCast_card_selfReachableFinset_leaf_rec`,
  `card_selfReachableFinset_leaf_rec`, `card_selfReachableFinset_of_card_eq_one`,
  `card_selfReachableFinset_zero_of_two_le`, `card_selfReachableFinset_one_of_card_eq_two`,
  `card_selfReachableFinset_one_of_three_le`, `treeSelfReachableCount`,
  `card_selfReachableFinset_eq_treeSelfReachableCount`, `card_selfReachableFinset_eq_of_isTree`,
  `treeSelfReachableCount_rec`, `natCast_treeSelfReachableCount_rec`,
  `card_selfReachableFinset_rec_of_isTree`, `natCast_card_selfReachableFinset_rec_of_isTree`.
- Unlabeled OEIS A049600 remark (`lines 1112–1114`): `treeSelfReachableCount_small_values`,
  `clawGraphFour`, `four_vertex_trees_enumeration_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2409_00763

open SimpleGraph

/-! ### 1. Monotonicity of Self-Reachability on Connected Graphs -/

/-- On any finite connected simple graph `G`, if `s` is self-reachable and `c` has at least as many
chips as `s` at every vertex, then `c` is self-reachable on `G`. -/
theorem isSelfReachable_of_le {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hconn : G.Connected) {s c : V → ℕ}
    (hs : IsSelfReachable G s) (hle : ∀ v, s v ≤ c v) :
    IsSelfReachable G c := by
  obtain ⟨Φ, hΦ_leg, hΦ_cnt⟩ := exists_legalFiringSeq_count_eq_one G hconn hs
  obtain ⟨v₀⟩ := hconn.nonempty
  have hΦ_ne : Φ ≠ [] :=
    List.ne_nil_of_mem (List.count_pos_iff.mp (by rw [hΦ_cnt v₀]; exact Nat.one_pos))
  have hc_leg : G.IsLegalFiringSeq c Φ := isLegalFiringSeq_of_le_on_mem G hΦ_leg fun v _ ↦ hle v
  exact (isSelfReachable_iff G).mpr
    ⟨Φ, hΦ_ne, hc_leg, fireSeq_eq_self_of_count_eq_one G hc_leg hΦ_cnt⟩

/-! ### 2. Leaf-Multiplicity Class Bijections and Direct Tree Recurrence -/

private theorem card_compl_singleton_eq {V : Type*} [Fintype V] [DecidableEq V] (u : V) :
    Fintype.card ↥({u}ᶜ : Set V) = Fintype.card V - 1 := by
  have h1 := sum_extendLeafConfig u (fun _ ↦ 1) 0
  simp only [Finset.sum_const, smul_eq_mul, mul_one, add_zero, Finset.card_univ] at h1
  have h2 : ∑ w : V, extendLeafConfig u (fun _ ↦ 1) 0 w = (Finset.univ.erase u).card := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), extendLeafConfig_self, zero_add,
      Finset.sum_congr rfl fun w hw ↦
        extendLeafConfig_of_ne (Finset.ne_of_mem_erase hw) (fun _ ↦ 1) 0]
    simp
  rw [← h1, h2, Finset.card_erase_of_mem (Finset.mem_univ u), Finset.card_univ]

private theorem sub_single_add_single {α : Type*} [DecidableEq α] (f : α → ℕ) (a : α)
    (ha : 1 ≤ f a) :
    f - Pi.single a 1 + Pi.single a 1 = f := by
  ext x
  by_cases hxa : x = a
  · subst hxa
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same]
    omega
  · simp [Pi.single_eq_of_ne hxa]

private theorem sum_update_add_eq {V : Type*} [Fintype V] [DecidableEq V] (s : V → ℕ) (u : V)
    (k : ℕ) :
    ∑ w, Function.update s u k w + s u = ∑ w, s w + k := by
  have h₁ := Finset.add_sum_erase Finset.univ (Function.update s u k) (Finset.mem_univ u)
  have h₂ := Finset.add_sum_erase Finset.univ s (Finset.mem_univ u)
  have her : ∑ w ∈ Finset.univ.erase u, Function.update s u k w = ∑ w ∈ Finset.univ.erase u, s w :=
    Finset.sum_congr rfl fun w hw ↦ Function.update_of_ne (Finset.ne_of_mem_erase hw) k s
  rw [Function.update_self, her] at h₁
  omega

private theorem card_partition_three_classes {V : Type*} (A : Finset (V → ℕ)) (u : V) :
    A.card =
      (A.filter fun s ↦ s u = 0).card +
        (A.filter fun s ↦ s u = 1).card +
        (A.filter fun s ↦ 2 ≤ s u).card := by
  have h01 := Finset.card_filter_add_card_filter_not (s := A) (fun s ↦ s u = 0)
  have h1 : (A.filter fun s ↦ ¬s u = 0) = A.filter fun s ↦ 1 ≤ s u := by
    ext s; simp only [Finset.mem_filter]; exact and_congr_right fun _ ↦ by omega
  rw [h1] at h01
  have h12 := Finset.card_filter_add_card_filter_not
    (s := A.filter fun s ↦ 1 ≤ s u) (fun s ↦ s u = 1)
  have h2a : ((A.filter fun s ↦ 1 ≤ s u).filter fun s ↦ s u = 1) = A.filter fun s ↦ s u = 1 := by
    ext s; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hs, _⟩, h⟩ ↦ ⟨hs, h⟩, fun ⟨hs, h⟩ ↦ ⟨⟨hs, by omega⟩, h⟩⟩
  have h2b : ((A.filter fun s ↦ 1 ≤ s u).filter fun s ↦ ¬s u = 1) = A.filter fun s ↦ 2 ≤ s u := by
    ext s; simp only [Finset.mem_filter]
    exact ⟨fun ⟨⟨hs, _⟩, _⟩ ↦ ⟨hs, by omega⟩, fun ⟨hs, _⟩ ↦ ⟨⟨hs, by omega⟩, by omega⟩⟩
  rw [h2a, h2b] at h12
  omega

section LeafClassBijections

variable {V : Type*} [Fintype V] [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj]

private theorem pos_at_neighbor_of_leaf_zero (hT : T.IsTree) {u v : V} (hadj : T.Adj u v)
    {s : V → ℕ} (hs : IsSelfReachable T s) (hsu : s u = 0) :
    1 ≤ s v := by
  let H := hT.pathSubgraph u v
  have hverts : H.verts = ({u, v} : Set V) := hT.verts_pathSubgraph_of_adj hadj
  have hbound := (isSelfReachable_iff_forall_isSubtree hT s).mp hs H (hT.isSubtree_pathSubgraph u v)
  have hfin : (Set.toFinite H.verts).toFinset = {u, v} := by ext w; simp [hverts]
  rw [hfin, hverts, Set.ncard_pair hadj.ne, Finset.sum_pair hadj.ne, hsu, zero_add] at hbound
  exact hbound

private theorem isTree_induce_erase_of_degree_eq_one {u : V} (hdeg : T.degree u = 1) {S : Finset V}
    (hST : (T.induce (S : Set V)).IsTree) (huS : u ∈ S) (hcard : 2 ≤ S.card) :
    (T.induce ((S.erase u : Finset V) : Set V)).IsTree := by
  let uS : ↥(S : Set V) := ⟨u, Finset.mem_coe.mpr huS⟩
  have hcardS : 2 ≤ Fintype.card ↥(S : Set V) := by simpa [Fintype.card_coe] using hcard
  have hnt : Nontrivial ↥(S : Set V) := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨x, hx⟩ := exists_ne uS
  obtain ⟨p⟩ := hST.connected uS x
  have hdeg_pos : 1 ≤ (T.induce (S : Set V)).degree uS := by
    cases p with
    | nil => exact absurd rfl hx
    | @cons _ y _ hadj_uy _ =>
      rw [← (T.induce (S : Set V)).card_neighborFinset_eq_degree]
      exact Finset.card_pos.mpr ⟨y, ((T.induce (S : Set V)).mem_neighborFinset uS y).mpr hadj_uy⟩
  have hdeg_le : (T.induce (S : Set V)).degree uS ≤ T.degree u := by
    rw [← (T.induce (S : Set V)).card_neighborFinset_eq_degree, ← T.card_neighborFinset_eq_degree,
      ← Finset.card_image_of_injective _ Subtype.val_injective]
    refine Finset.card_le_card fun w hw ↦ ?_
    rcases Finset.mem_image.mp hw with ⟨y, hy, rfl⟩
    exact (T.mem_neighborFinset u y.1).mpr (((T.induce (S : Set V)).mem_neighborFinset uS y).mp hy)
  have hcompl := isTree_induce_compl_of_degree_eq_one hST (u := uS) (by omega)
  let f : ↥({uS}ᶜ : Set ↥(S : Set V)) → ↥((S.erase u : Finset V) : Set V) := fun z ↦
    ⟨z.1.1, Finset.mem_coe.mpr (Finset.mem_erase.mpr
      ⟨fun h ↦ Set.mem_compl_singleton_iff.mp z.2 (Subtype.ext h), Finset.mem_coe.mp z.1.2⟩)⟩
  have hf : Function.Bijective f :=
    ⟨fun a b h ↦ Subtype.ext (Subtype.ext (by simpa [f] using congr_arg Subtype.val h)),
      fun w ↦ by
        rcases Finset.mem_erase.mp (Finset.mem_coe.mp w.2) with ⟨hwu, hwS⟩
        exact ⟨⟨⟨w.1, Finset.mem_coe.mpr hwS⟩,
          Set.mem_compl_singleton_iff.mpr fun h ↦ hwu (congr_arg Subtype.val h)⟩, Subtype.ext rfl⟩⟩
  let iso : (T.induce (S : Set V)).induce ({uS}ᶜ : Set ↥(S : Set V)) ≃g
      T.induce ((S.erase u : Finset V) : Set V) :=
    { toEquiv := Equiv.ofBijective f hf, map_rel_iff' := @fun _ _ ↦ Iff.rfl }
  exact iso.isTree_iff.mp hcompl

private theorem isSelfReachable_update_pred_of_leaf (hT : T.IsTree) {u : V} (hdeg : T.degree u = 1)
    {s : V → ℕ} (hs : IsSelfReachable T s) (hsu : 2 ≤ s u) :
    IsSelfReachable T (Function.update s u (s u - 1)) := by
  let s' := Function.update s u (s u - 1)
  rw [isSelfReachable_iff_forall_induce_isTree hT]
  suffices ∀ (m : ℕ) (S : Finset V), S.card = m → (T.induce (S : Set V)).IsTree →
      S.card - 1 ≤ ∑ w ∈ S, s' w from fun S hST ↦ this S.card S rfl hST
  intro m
  induction m using Nat.strongRecOn with
  | ind m ih =>
    intro S hcard hST
    by_cases huS : u ∈ S
    · by_cases hm : m ≤ 1
      · omega
      · have hST' := isTree_induce_erase_of_degree_eq_one hdeg hST huS (by omega)
        have hcard_er : (S.erase u).card = m - 1 := by rw [Finset.card_erase_of_mem huS, hcard]
        have hmin := ih (m - 1) (by omega) (S.erase u) hcard_er hST'
        have hsum_split : ∑ w ∈ S, s' w = s' u + ∑ w ∈ S.erase u, s' w := by
          rw [← Finset.add_sum_erase _ _ huS]
        have hs'u : 1 ≤ s' u := by simp only [s', Function.update_self]; omega
        rw [hcard_er] at hmin
        omega
    · rw [Finset.sum_congr rfl fun w hw ↦ Function.update_of_ne (by rintro rfl; exact huS hw) _ s]
      exact (isSelfReachable_iff_forall_induce_isTree hT s).mp hs S hST

/-- Bijection between self-reachable configurations on `T` with `ℓ` chips (`1 ≤ ℓ`) having `0`
chips at leaf `u` and self-reachable configurations on `T.induce {u}ᶜ` with `ℓ - 1` chips, sending
`s` to `(s|_{{u}ᶜ}) - e_v` and `σ` to `extendLeafConfig u (σ + e_v) 0`. -/
noncomputable def selfReachableClassOneEquiv (hT : T.IsTree) {u v : V}
    (hdeg : T.degree u = 1) (hadj : T.Adj u v) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ((selfReachableFinset T ℓ).filter fun s ↦ s u = 0) ≃
      selfReachableFinset (T.induce ({u}ᶜ : Set V)) (ℓ - 1) where
  toFun s :=
    ⟨(fun w : ↥({u}ᶜ : Set V) ↦ s.1 w.1) -
        Pi.single ⟨v, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩ 1, by
      let v' : ↥({u}ᶜ : Set V) := ⟨v, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩
      obtain ⟨hs_mem, hsu⟩ := Finset.mem_filter.mp s.2
      obtain ⟨hs_sr, hs_sum⟩ := (mem_selfReachableFinset_iff T).mp hs_mem
      let σ : ↥({u}ᶜ : Set V) → ℕ := (fun w ↦ s.1 w.1) - Pi.single v' 1
      have hσ_add : σ + Pi.single v' 1 = fun w ↦ s.1 w.1 :=
        sub_single_add_single _ v' (pos_at_neighbor_of_leaf_zero hT hadj hs_sr hsu)
      have hs_ext : extendLeafConfig u (σ + Pi.single v' 1) 0 = s.1 :=
        (by rw [hσ_add, hsu] : extendLeafConfig u (σ + Pi.single v' 1) 0 =
          extendLeafConfig u (fun w ↦ s.1 w.1) (s.1 u)).trans (extendLeafConfig_restrict u s.1)
      have hσ_sr :=
        (isSelfReachable_extendLeafConfig_add_zero_iff hT hdeg hadj σ).mp (hs_ext ▸ hs_sr)
      have hsum_ext := sum_extendLeafConfig u (σ + Pi.single v' 1) 0
      rw [hs_ext, hs_sum, add_zero] at hsum_ext
      simp only [Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single'] at hsum_ext
      dsimp only [σ, v'] at hsum_ext
      exact (mem_selfReachableFinset_iff _).mpr ⟨hσ_sr, by omega⟩⟩
  invFun σ :=
    ⟨extendLeafConfig u
        (σ.1 + Pi.single ⟨v, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩ 1) 0, by
      obtain ⟨hσ_sr, hσ_sum⟩ := (mem_selfReachableFinset_iff _).mp σ.2
      rw [Finset.mem_filter, mem_selfReachableFinset_iff]
      refine ⟨⟨(isSelfReachable_extendLeafConfig_add_zero_iff hT hdeg hadj σ.1).mpr hσ_sr, ?_⟩,
        extendLeafConfig_self _ _ _⟩
      rw [sum_extendLeafConfig, add_zero]
      simp only [Pi.add_apply, Finset.sum_add_distrib, Fintype.sum_pi_single', hσ_sum]
      omega⟩
  left_inv s := by
    let v' : ↥({u}ᶜ : Set V) := ⟨v, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩
    obtain ⟨hs_mem, hsu⟩ := Finset.mem_filter.mp s.2
    obtain ⟨hs_sr, -⟩ := (mem_selfReachableFinset_iff T).mp hs_mem
    have hσ_add := sub_single_add_single (fun w : ↥({u}ᶜ : Set V) ↦ s.1 w.1) v'
      (pos_at_neighbor_of_leaf_zero hT hadj hs_sr hsu)
    exact Subtype.ext ((by rw [hσ_add, hsu] :
      extendLeafConfig u ((fun w : ↥({u}ᶜ : Set V) ↦ s.1 w.1) - Pi.single v' 1 + Pi.single v' 1) 0 =
        extendLeafConfig u (fun w ↦ s.1 w.1) (s.1 u)).trans (extendLeafConfig_restrict u s.1))
  right_inv σ := Subtype.ext (by ext w; simp [extendLeafConfig_coe])

@[simp]
theorem coe_selfReachableClassOneEquiv_apply (hT : T.IsTree) {u v : V}
    (hdeg : T.degree u = 1) (hadj : T.Adj u v) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (s : (selfReachableFinset T ℓ).filter fun s ↦ s u = 0) :
    (selfReachableClassOneEquiv hT hdeg hadj hℓ s).1 =
      (fun w : ↥({u}ᶜ : Set V) ↦ s.1 w.1) -
        Pi.single ⟨v, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩ 1 := rfl

@[simp]
theorem coe_selfReachableClassOneEquiv_symm_apply (hT : T.IsTree) {u v : V}
    (hdeg : T.degree u = 1) (hadj : T.Adj u v) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (σ : selfReachableFinset (T.induce ({u}ᶜ : Set V)) (ℓ - 1)) :
    ((selfReachableClassOneEquiv hT hdeg hadj hℓ).symm σ).1 =
      extendLeafConfig u
        (σ.1 + Pi.single ⟨v, Set.mem_compl_singleton_iff.mpr hadj.ne.symm⟩ 1) 0 := rfl

/-- For `1 ≤ ℓ`, the number of self-reachable configurations on `T` with `ℓ` chips and `0` chips at
leaf `u` equals `(selfReachableFinset (T.induce {u}ᶜ) (ℓ - 1)).card`. -/
theorem card_filter_selfReachableFinset_eq_zero (hT : T.IsTree) {u v : V}
    (hdeg : T.degree u = 1) (hadj : T.Adj u v) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ((selfReachableFinset T ℓ).filter fun s ↦ s u = 0).card =
      (selfReachableFinset (T.induce ({u}ᶜ : Set V)) (ℓ - 1)).card := by
  simpa only [Fintype.card_coe] using
    Fintype.card_congr (selfReachableClassOneEquiv hT hdeg hadj hℓ)

/-- Bijection between self-reachable configurations on `T` with `ℓ` chips (`1 ≤ ℓ`) having `1` chip
at leaf `u` and self-reachable configurations on `T.induce {u}ᶜ` with `ℓ - 1` chips, sending `s` to
`s|_{{u}ᶜ}` and `σ` to `extendLeafConfig u σ 1`. -/
noncomputable def selfReachableClassTwoEquiv (hT : T.IsTree) {u v : V}
    (hdeg : T.degree u = 1) (hadj : T.Adj u v) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ((selfReachableFinset T ℓ).filter fun s ↦ s u = 1) ≃
      selfReachableFinset (T.induce ({u}ᶜ : Set V)) (ℓ - 1) where
  toFun s :=
    ⟨fun w : ↥({u}ᶜ : Set V) ↦ s.1 w.1, by
      obtain ⟨hs_mem, hsu⟩ := Finset.mem_filter.mp s.2
      obtain ⟨hs_sr, hs_sum⟩ := (mem_selfReachableFinset_iff T).mp hs_mem
      have hsum_ext := sum_extendLeafConfig u (fun w : ↥({u}ᶜ : Set V) ↦ s.1 w.1) (s.1 u)
      rw [extendLeafConfig_restrict, hs_sum, hsu] at hsum_ext
      exact (mem_selfReachableFinset_iff _).mpr
        ⟨isSelfReachable_induce_of_isTree hT hs_sr (isTree_induce_compl_of_degree_eq_one hT hdeg),
          by omega⟩⟩
  invFun σ :=
    ⟨extendLeafConfig u σ.1 1, by
      obtain ⟨hσ_sr, hσ_sum⟩ := (mem_selfReachableFinset_iff _).mp σ.2
      rw [Finset.mem_filter, mem_selfReachableFinset_iff]
      refine ⟨⟨(isSelfReachable_extendLeafConfig_one_iff hT hdeg hadj σ.1).mpr hσ_sr, ?_⟩,
        extendLeafConfig_self _ _ _⟩
      rw [sum_extendLeafConfig, hσ_sum]; omega⟩
  left_inv s := by
    obtain ⟨_, hsu⟩ := Finset.mem_filter.mp s.2
    exact Subtype.ext ((by rw [hsu] :
      extendLeafConfig u (fun w : ↥({u}ᶜ : Set V) ↦ s.1 w.1) 1 =
        extendLeafConfig u (fun w ↦ s.1 w.1) (s.1 u)).trans (extendLeafConfig_restrict u s.1))
  right_inv σ := Subtype.ext (funext fun w ↦ extendLeafConfig_coe u σ.1 1 w)

@[simp]
theorem coe_selfReachableClassTwoEquiv_apply (hT : T.IsTree) {u v : V}
    (hdeg : T.degree u = 1) (hadj : T.Adj u v) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (s : (selfReachableFinset T ℓ).filter fun s ↦ s u = 1) :
    (selfReachableClassTwoEquiv hT hdeg hadj hℓ s).1 = fun w : ↥({u}ᶜ : Set V) ↦ s.1 w.1 := rfl

@[simp]
theorem coe_selfReachableClassTwoEquiv_symm_apply (hT : T.IsTree) {u v : V}
    (hdeg : T.degree u = 1) (hadj : T.Adj u v) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (σ : selfReachableFinset (T.induce ({u}ᶜ : Set V)) (ℓ - 1)) :
    ((selfReachableClassTwoEquiv hT hdeg hadj hℓ).symm σ).1 = extendLeafConfig u σ.1 1 := rfl

/-- For `1 ≤ ℓ`, the number of self-reachable configurations on `T` with `ℓ` chips and `1` chip at
leaf `u` equals `(selfReachableFinset (T.induce {u}ᶜ) (ℓ - 1)).card`. -/
theorem card_filter_selfReachableFinset_eq_one (hT : T.IsTree) {u v : V}
    (hdeg : T.degree u = 1) (hadj : T.Adj u v) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ((selfReachableFinset T ℓ).filter fun s ↦ s u = 1).card =
      (selfReachableFinset (T.induce ({u}ᶜ : Set V)) (ℓ - 1)).card := by
  simpa only [Fintype.card_coe] using
    Fintype.card_congr (selfReachableClassTwoEquiv hT hdeg hadj hℓ)

/-- Bijection between self-reachable configurations on `T` with `ℓ` chips (`1 ≤ ℓ`) having at least
`2` chips at leaf `u` and self-reachable configurations on `T` with `ℓ - 1` chips having at least
`1` chip at `u`, decrementing and incrementing the chip count at `u` by `1`. -/
noncomputable def selfReachableClassThreeEquiv (hT : T.IsTree) {u : V}
    (hdeg : T.degree u = 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ((selfReachableFinset T ℓ).filter fun s ↦ 2 ≤ s u) ≃
      ((selfReachableFinset T (ℓ - 1)).filter fun σ ↦ 1 ≤ σ u) where
  toFun s :=
    ⟨Function.update s.1 u (s.1 u - 1), by
      obtain ⟨hs_mem, hsu⟩ := Finset.mem_filter.mp s.2
      obtain ⟨hs_sr, hs_sum⟩ := (mem_selfReachableFinset_iff T).mp hs_mem
      have hsum := sum_update_add_eq s.1 u (s.1 u - 1)
      rw [Finset.mem_filter, mem_selfReachableFinset_iff]
      exact ⟨⟨isSelfReachable_update_pred_of_leaf hT hdeg hs_sr hsu, by omega⟩,
        by simp only [Function.update_self]; omega⟩⟩
  invFun σ :=
    ⟨Function.update σ.1 u (σ.1 u + 1), by
      obtain ⟨hσ_mem, hσu⟩ := Finset.mem_filter.mp σ.2
      obtain ⟨hσ_sr, hσ_sum⟩ := (mem_selfReachableFinset_iff T).mp hσ_mem
      have hle : ∀ w, σ.1 w ≤ Function.update σ.1 u (σ.1 u + 1) w := fun w ↦ by
        by_cases hwu : w = u <;> simp [hwu]
      have hsum := sum_update_add_eq σ.1 u (σ.1 u + 1)
      rw [Finset.mem_filter, mem_selfReachableFinset_iff]
      exact ⟨⟨isSelfReachable_of_le hT.connected hσ_sr hle, by omega⟩,
        by simp only [Function.update_self]; omega⟩⟩
  left_inv s := by
    obtain ⟨_, hsu⟩ := Finset.mem_filter.mp s.2
    apply Subtype.ext; ext w
    by_cases hwu : w = u
    · subst hwu; simp only [Function.update_self]; omega
    · simp [Function.update_of_ne hwu]
  right_inv σ := by
    apply Subtype.ext; ext w
    by_cases hwu : w = u <;> simp [hwu]

@[simp]
theorem coe_selfReachableClassThreeEquiv_apply (hT : T.IsTree) {u : V}
    (hdeg : T.degree u = 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (s : (selfReachableFinset T ℓ).filter fun s ↦ 2 ≤ s u) :
    (selfReachableClassThreeEquiv hT hdeg hℓ s).1 = Function.update s.1 u (s.1 u - 1) := rfl

@[simp]
theorem coe_selfReachableClassThreeEquiv_symm_apply (hT : T.IsTree) {u : V}
    (hdeg : T.degree u = 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ)
    (σ : (selfReachableFinset T (ℓ - 1)).filter fun σ ↦ 1 ≤ σ u) :
    ((selfReachableClassThreeEquiv hT hdeg hℓ).symm σ).1 =
      Function.update σ.1 u (σ.1 u + 1) := rfl

/-- For `1 ≤ ℓ`, the number of self-reachable configurations on `T` with `ℓ` chips and at least `2`
chips at leaf `u` equals the number of self-reachable configurations on `T` with `ℓ - 1` chips and
at least `1` chip at `u`. -/
theorem card_filter_selfReachableFinset_two_le_eq (hT : T.IsTree) {u : V}
    (hdeg : T.degree u = 1) {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    ((selfReachableFinset T ℓ).filter fun s ↦ 2 ≤ s u).card =
      ((selfReachableFinset T (ℓ - 1)).filter fun σ ↦ 1 ≤ σ u).card := by
  simpa only [Fintype.card_coe] using Fintype.card_congr (selfReachableClassThreeEquiv hT hdeg hℓ)

/-- For `2 ≤ ℓ` and any leaf `u` of `T` adjacent to `v`, the count of `(ℓ - 2)`-chip self-reachable
configurations on `T.induce {u}ᶜ` never exceeds the count of `(ℓ - 1)`-chip self-reachable
configurations on `T`. -/
theorem card_selfReachableFinset_induce_le (hT : T.IsTree) {u v : V}
    (hdeg : T.degree u = 1) (hadj : T.Adj u v) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (selfReachableFinset (T.induce ({u}ᶜ : Set V)) (ℓ - 2)).card ≤
      (selfReachableFinset T (ℓ - 1)).card := by
  have hsub : ℓ - 1 - 1 = ℓ - 2 := by omega
  rw [← hsub, ← card_filter_selfReachableFinset_eq_zero hT hdeg hadj (by omega : 1 ≤ ℓ - 1)]
  exact Finset.card_filter_le _ _

/-- For `2 ≤ ℓ` and any leaf `u` of `T` adjacent to `v`, the number of self-reachable configurations
on `T` with `ℓ` chips and at least `2` chips at `u` equals `(selfReachableFinset T (ℓ - 1)).card -
(selfReachableFinset (T.induce {u}ᶜ) (ℓ - 2)).card`. -/
theorem card_filter_selfReachableFinset_two_le (hT : T.IsTree) {u v : V}
    (hdeg : T.degree u = 1) (hadj : T.Adj u v) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ((selfReachableFinset T ℓ).filter fun s ↦ 2 ≤ s u).card =
      (selfReachableFinset T (ℓ - 1)).card -
        (selfReachableFinset (T.induce ({u}ᶜ : Set V)) (ℓ - 2)).card := by
  rw [card_filter_selfReachableFinset_two_le_eq hT hdeg (by omega : 1 ≤ ℓ)]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := selfReachableFinset T (ℓ - 1)) (fun σ ↦ σ u = 0)
  have hneg : ((selfReachableFinset T (ℓ - 1)).filter fun σ ↦ ¬σ u = 0) =
      (selfReachableFinset T (ℓ - 1)).filter fun σ ↦ 1 ≤ σ u := by
    ext σ; simp only [Finset.mem_filter]; exact and_congr_right fun _ ↦ by omega
  rw [hneg, card_filter_selfReachableFinset_eq_zero hT hdeg hadj (by omega : 1 ≤ ℓ - 1)] at hsplit
  have hsub : ℓ - 1 - 1 = ℓ - 2 := by omega
  rw [hsub] at hsplit; omega

/-- Direct leaf-deletion recurrence in `ℤ` for `(selfReachableFinset T ℓ).card` at `2 ≤ ℓ`. -/
theorem natCast_card_selfReachableFinset_leaf_rec (hT : T.IsTree) {u v : V}
    (hdeg : T.degree u = 1) (hadj : T.Adj u v) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    ((selfReachableFinset T ℓ).card : ℤ) =
      ((selfReachableFinset T (ℓ - 1)).card : ℤ) +
        2 * ((selfReachableFinset (T.induce ({u}ᶜ : Set V)) (ℓ - 1)).card : ℤ) -
        ((selfReachableFinset (T.induce ({u}ᶜ : Set V)) (ℓ - 2)).card : ℤ) := by
  have hpart := card_partition_three_classes (selfReachableFinset T ℓ) u
  have hc1 := card_filter_selfReachableFinset_eq_zero hT hdeg hadj (by omega : 1 ≤ ℓ)
  have hc2 := card_filter_selfReachableFinset_eq_one hT hdeg hadj (by omega : 1 ≤ ℓ)
  have hc3 := card_filter_selfReachableFinset_two_le hT hdeg hadj hℓ
  have hdom := card_selfReachableFinset_induce_le hT hdeg hadj hℓ
  omega

/-- Direct leaf-deletion recurrence in `ℕ` for `(selfReachableFinset T ℓ).card` at `2 ≤ ℓ`. -/
theorem card_selfReachableFinset_leaf_rec (hT : T.IsTree) {u v : V}
    (hdeg : T.degree u = 1) (hadj : T.Adj u v) {ℓ : ℕ} (hℓ : 2 ≤ ℓ) :
    (selfReachableFinset T ℓ).card =
      (selfReachableFinset T (ℓ - 1)).card +
        2 * (selfReachableFinset (T.induce ({u}ᶜ : Set V)) (ℓ - 1)).card -
        (selfReachableFinset (T.induce ({u}ᶜ : Set V)) (ℓ - 2)).card := by
  have hz := natCast_card_selfReachableFinset_leaf_rec hT hdeg hadj hℓ
  have hdom := card_selfReachableFinset_induce_le hT hdeg hadj hℓ
  omega

end LeafClassBijections

/-! ### 3. Initial Conditions, Canonical Sequence `C_{ℓ, n}`, and Tree Independence -/

/-- Any `1`-vertex simple graph has a unique self-reachable configuration with `ℓ` chips for every
`ℓ : ℕ`. -/
theorem card_selfReachableFinset_of_card_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hcard : Fintype.card V = 1) (ℓ : ℕ) :
    (selfReachableFinset G ℓ).card = 1 := by
  obtain ⟨v₀, hv₀⟩ := Fintype.card_eq_one_iff.mp hcard
  have : Nonempty V := ⟨v₀⟩
  have : Subsingleton V := ⟨fun x y ↦ (hv₀ x).trans (hv₀ y).symm⟩
  have heq : selfReachableFinset G ℓ = {fun _ ↦ ℓ} := by
    ext s
    rw [mem_selfReachableFinset_iff, Finset.mem_singleton]
    refine ⟨fun ⟨_, hsum⟩ ↦ funext fun w ↦
      (by rw [hv₀ w, ← hsum, Fintype.sum_subsingleton s v₀]), ?_⟩
    rintro rfl
    exact ⟨isSelfReachable_of_subsingleton G _, by simp [Fintype.sum_subsingleton _ v₀]⟩
  rw [heq, Finset.card_singleton]

/-- On a finite tree `T`, there are `0` self-reachable configurations with `ℓ` chips whenever
`ℓ < Fintype.card V - 1`. -/
theorem card_selfReachableFinset_eq_zero_of_lt {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) {ℓ : ℕ}
    (hℓ : ℓ < Fintype.card V - 1) :
    (selfReachableFinset T ℓ).card = 0 := by
  rw [Finset.card_eq_zero, ← Finset.not_nonempty_iff_eq_empty, nonempty_selfReachableFinset_iff hT]
  omega

/-- On any finite tree `T` with at least `2` vertices, `(selfReachableFinset T 0).card = 0`. -/
theorem card_selfReachableFinset_zero_of_two_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    (selfReachableFinset T 0).card = 0 :=
  card_selfReachableFinset_eq_zero_of_lt hT (by omega)

/-- On any `2`-vertex tree `T`, there are exactly `2` self-reachable configurations with `1`
chip. -/
theorem card_selfReachableFinset_one_of_card_eq_two {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hcard : Fintype.card V = 2) :
    (selfReachableFinset T 1).card = 2 := by
  obtain ⟨u, v, hdeg, hadj, -⟩ := exists_leaf_adj_and_isTree_induce hT (by omega)
  have hcard' : Fintype.card ↥({u}ᶜ : Set V) = 1 := by rw [card_compl_singleton_eq, hcard]
  have hpart := card_partition_three_classes (selfReachableFinset T 1) u
  have hc1 : ((selfReachableFinset T 1).filter fun s ↦ s u = 0).card = 1 := by
    rw [card_filter_selfReachableFinset_eq_zero hT hdeg hadj (le_refl 1),
      card_selfReachableFinset_of_card_eq_one _ hcard' 0]
  have hc2 : ((selfReachableFinset T 1).filter fun s ↦ s u = 1).card = 1 := by
    rw [card_filter_selfReachableFinset_eq_one hT hdeg hadj (le_refl 1),
      card_selfReachableFinset_of_card_eq_one _ hcard' 0]
  have hc3 : ((selfReachableFinset T 1).filter fun s ↦ 2 ≤ s u).card = 0 := by
    rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro s hs hsu
    obtain ⟨-, hsum⟩ := (mem_selfReachableFinset_iff T).mp hs
    have := Finset.single_le_sum (f := s) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ u)
    omega
  omega

/-- On any finite tree `T` with at least `3` vertices, `(selfReachableFinset T 1).card = 0`. -/
theorem card_selfReachableFinset_one_of_three_le {V : Type*} [Fintype V] [DecidableEq V]
    {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (hn : 3 ≤ Fintype.card V) :
    (selfReachableFinset T 1).card = 0 :=
  card_selfReachableFinset_eq_zero_of_lt hT (by omega)

/-- Canonical number `C_{ℓ, n}` of self-reachable chip configurations with `ℓ` chips on any
`n`-vertex tree (setting `treeSelfReachableCount ℓ 0 = 0` outside the `1 ≤ n` tree domain). -/
def treeSelfReachableCount : ℕ → ℕ → ℕ
  | _, 0 => 0
  | _, 1 => 1
  | 0, _ + 2 => 0
  | 1, 2 => 2
  | 1, _ + 3 => 0
  | ℓ + 2, n + 2 =>
    treeSelfReachableCount (ℓ + 1) (n + 2) +
      2 * treeSelfReachableCount (ℓ + 1) (n + 1) -
      treeSelfReachableCount ℓ (n + 1)

@[simp]
theorem treeSelfReachableCount_zero_right (ℓ : ℕ) : treeSelfReachableCount ℓ 0 = 0 := by
  rcases ℓ with _ | _ | ℓ <;> rfl

/-- Initial condition `C_{ℓ, 1} = 1` for all `ℓ : ℕ`. -/
@[simp]
theorem treeSelfReachableCount_one_right (ℓ : ℕ) : treeSelfReachableCount ℓ 1 = 1 := by
  rcases ℓ with _ | _ | ℓ <;> rfl

@[simp]
theorem treeSelfReachableCount_zero_left_add_two (n : ℕ) :
    treeSelfReachableCount 0 (n + 2) = 0 := rfl

/-- Initial condition `C_{1, 2} = 2`. -/
@[simp]
theorem treeSelfReachableCount_one_two : treeSelfReachableCount 1 2 = 2 := rfl

@[simp]
theorem treeSelfReachableCount_one_left_add_three (n : ℕ) :
    treeSelfReachableCount 1 (n + 3) = 0 := rfl

/-- Shifted defining recurrence of `treeSelfReachableCount` at `(ℓ + 2, n + 2)`. -/
theorem treeSelfReachableCount_add_two_add_two (ℓ n : ℕ) :
    treeSelfReachableCount (ℓ + 2) (n + 2) =
      treeSelfReachableCount (ℓ + 1) (n + 2) +
        2 * treeSelfReachableCount (ℓ + 1) (n + 1) -
        treeSelfReachableCount ℓ (n + 1) := rfl

/-- Initial condition `C_{0, n} = 0` for all `2 ≤ n`. -/
theorem treeSelfReachableCount_zero_left {n : ℕ} (hn : 2 ≤ n) :
    treeSelfReachableCount 0 n = 0 := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- Initial condition `C_{1, n} = 0` for all `3 ≤ n`. -/
theorem treeSelfReachableCount_one_left {n : ℕ} (hn : 3 ≤ n) :
    treeSelfReachableCount 1 n = 0 := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hn; rfl

/-- Recurrence in `ℕ` for `treeSelfReachableCount ℓ n` whenever `2 ≤ ℓ` and `2 ≤ n`. -/
theorem treeSelfReachableCount_rec {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 2 ≤ n) :
    treeSelfReachableCount ℓ n =
      treeSelfReachableCount (ℓ - 1) n +
        2 * treeSelfReachableCount (ℓ - 1) (n - 1) -
        treeSelfReachableCount (ℓ - 2) (n - 1) := by
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hℓ
  obtain ⟨_, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-- On every finite tree `T`, `(selfReachableFinset T ℓ).card` equals
`treeSelfReachableCount ℓ (Fintype.card V)`. -/
theorem card_selfReachableFinset_eq_treeSelfReachableCount {V : Type*} [Fintype V]
    [DecidableEq V] {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree) (ℓ : ℕ) :
    (selfReachableFinset T ℓ).card = treeSelfReachableCount ℓ (Fintype.card V) := by
  induction ℓ using Nat.strongRecOn generalizing V with
  | ind ℓ ih =>
    match hcard : Fintype.card V with
    | 0 =>
      obtain ⟨v₀⟩ := hT.connected.nonempty
      exact absurd hcard (Nat.ne_of_gt (Fintype.card_pos_iff.mpr ⟨v₀⟩))
    | 1 => simpa using card_selfReachableFinset_of_card_eq_one T hcard ℓ
    | n' + 2 =>
      match ℓ with
      | 0 => simpa using card_selfReachableFinset_zero_of_two_le hT (by omega)
      | 1 =>
        cases n' with
        | zero => simpa using card_selfReachableFinset_one_of_card_eq_two hT hcard
        | succ _ => simpa using card_selfReachableFinset_one_of_three_le hT (by omega)
      | ℓ' + 2 =>
        obtain ⟨u, v, hdeg, hadj, hT'⟩ := exists_leaf_adj_and_isTree_induce hT (by omega)
        have hcard' : Fintype.card ↥({u}ᶜ : Set V) = n' + 1 := by
          rw [card_compl_singleton_eq, hcard]; omega
        rw [card_selfReachableFinset_leaf_rec hT hdeg hadj (by omega : 2 ≤ ℓ' + 2)]
        have ih₁ := ih (ℓ' + 1) (by omega) hT
        have ih₂ := ih (ℓ' + 1) (by omega) hT'
        have ih₃ := ih ℓ' (by omega) hT'
        rw [hcard] at ih₁; rw [hcard'] at ih₂ ih₃
        change (selfReachableFinset T (ℓ' + 1)).card +
            2 * (selfReachableFinset (T.induce ({u}ᶜ : Set V)) (ℓ' + 1)).card -
            (selfReachableFinset (T.induce ({u}ᶜ : Set V)) ℓ').card =
          treeSelfReachableCount (ℓ' + 2) (n' + 2)
        rw [ih₁, ih₂, ih₃, treeSelfReachableCount_add_two_add_two]

/-- Any two finite trees with the same number of vertices have the same number of self-reachable
configurations at every chip count `ℓ`. -/
theorem card_selfReachableFinset_eq_of_isTree {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {T₁ : SimpleGraph V} {T₂ : SimpleGraph W}
    [DecidableRel T₁.Adj] [DecidableRel T₂.Adj] (hT₁ : T₁.IsTree) (hT₂ : T₂.IsTree)
    (hcard : Fintype.card V = Fintype.card W) (ℓ : ℕ) :
    (selfReachableFinset T₁ ℓ).card = (selfReachableFinset T₂ ℓ).card := by
  rw [card_selfReachableFinset_eq_treeSelfReachableCount hT₁,
    card_selfReachableFinset_eq_treeSelfReachableCount hT₂, hcard]

/-- Dominance bound `C_{ℓ - 2, n - 1} ≤ C_{ℓ - 1, n}` for `2 ≤ ℓ` and `2 ≤ n`, ensuring the
subtraction in the recurrence is exact over `ℕ`. -/
theorem treeSelfReachableCount_sub_two_le {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 2 ≤ n) :
    treeSelfReachableCount (ℓ - 2) (n - 1) ≤ treeSelfReachableCount (ℓ - 1) n := by
  have hT : (pathGraph n).IsTree := isTree_pathGraph.mpr (by omega)
  have hcard : Fintype.card (Fin n) = n := Fintype.card_fin n
  obtain ⟨u, v, hdeg, hadj, hT'⟩ := exists_leaf_adj_and_isTree_induce hT (by omega)
  have hcard' : Fintype.card ↥({u}ᶜ : Set (Fin n)) = n - 1 := by
    rw [card_compl_singleton_eq, hcard]
  have hle := card_selfReachableFinset_induce_le hT hdeg hadj hℓ
  rwa [card_selfReachableFinset_eq_treeSelfReachableCount hT',
    card_selfReachableFinset_eq_treeSelfReachableCount hT, hcard', hcard] at hle

/-- Signed `ℤ` recurrence for `treeSelfReachableCount ℓ n` whenever `2 ≤ ℓ` and `2 ≤ n`. -/
theorem natCast_treeSelfReachableCount_rec {ℓ n : ℕ} (hℓ : 2 ≤ ℓ) (hn : 2 ≤ n) :
    (treeSelfReachableCount ℓ n : ℤ) =
      (treeSelfReachableCount (ℓ - 1) n : ℤ) +
        2 * (treeSelfReachableCount (ℓ - 1) (n - 1) : ℤ) -
        (treeSelfReachableCount (ℓ - 2) (n - 1) : ℤ) := by
  have hrec := treeSelfReachableCount_rec hℓ hn
  have hdom := treeSelfReachableCount_sub_two_le hℓ hn
  omega

/-- Recurrence in `ℕ` relating `(selfReachableFinset T ℓ).card` on any finite tree `T` with at
least `2` vertices to `(selfReachableFinset T' _).card` on any `(Fintype.card V - 1)`-vertex tree
`T'`, for all `2 ≤ ℓ`. -/
theorem card_selfReachableFinset_rec_of_isTree {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {T : SimpleGraph V} {T' : SimpleGraph W}
    [DecidableRel T.Adj] [DecidableRel T'.Adj] (hT : T.IsTree) (hT' : T'.IsTree)
    (hn : 2 ≤ Fintype.card V) (hcard : Fintype.card W = Fintype.card V - 1) {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) :
    (selfReachableFinset T ℓ).card =
      (selfReachableFinset T (ℓ - 1)).card +
        2 * (selfReachableFinset T' (ℓ - 1)).card -
        (selfReachableFinset T' (ℓ - 2)).card := by
  rw [card_selfReachableFinset_eq_treeSelfReachableCount hT ℓ,
    card_selfReachableFinset_eq_treeSelfReachableCount hT (ℓ - 1),
    card_selfReachableFinset_eq_treeSelfReachableCount hT' (ℓ - 1),
    card_selfReachableFinset_eq_treeSelfReachableCount hT' (ℓ - 2), hcard,
    treeSelfReachableCount_rec hℓ hn]

/-- Signed `ℤ` recurrence relating `(selfReachableFinset T ℓ).card` on any finite tree `T` with at
least `2` vertices to `(selfReachableFinset T' _).card` on any `(Fintype.card V - 1)`-vertex tree
`T'`, for all `2 ≤ ℓ`. -/
theorem natCast_card_selfReachableFinset_rec_of_isTree {V W : Type*} [Fintype V] [Fintype W]
    [DecidableEq V] [DecidableEq W] {T : SimpleGraph V} {T' : SimpleGraph W}
    [DecidableRel T.Adj] [DecidableRel T'.Adj] (hT : T.IsTree) (hT' : T'.IsTree)
    (hn : 2 ≤ Fintype.card V) (hcard : Fintype.card W = Fintype.card V - 1) {ℓ : ℕ}
    (hℓ : 2 ≤ ℓ) :
    ((selfReachableFinset T ℓ).card : ℤ) =
      ((selfReachableFinset T (ℓ - 1)).card : ℤ) +
        2 * ((selfReachableFinset T' (ℓ - 1)).card : ℤ) -
        ((selfReachableFinset T' (ℓ - 2)).card : ℤ) := by
  rw [card_selfReachableFinset_eq_treeSelfReachableCount hT ℓ,
    card_selfReachableFinset_eq_treeSelfReachableCount hT (ℓ - 1),
    card_selfReachableFinset_eq_treeSelfReachableCount hT' (ℓ - 1),
    card_selfReachableFinset_eq_treeSelfReachableCount hT' (ℓ - 2), hcard,
    natCast_treeSelfReachableCount_rec hℓ hn]

/-! ### 4. Concrete OEIS A049600 Values and Non-Isomorphic 4-Vertex Tree Witnesses -/

/-- Concrete evaluations of `treeSelfReachableCount` matching OEIS A049600 at small parameters. -/
theorem treeSelfReachableCount_small_values :
    treeSelfReachableCount 2 2 = 3 ∧
      treeSelfReachableCount 2 3 = 4 ∧
      treeSelfReachableCount 3 3 = 8 ∧
      treeSelfReachableCount 3 4 = 8 ∧
      treeSelfReachableCount 4 4 = 20 := by decide

/-- The `4`-vertex claw (star) tree on `Fin 4` with center `0` adjacent to leaves `1, 2, 3`,
realized via `SimpleGraph.starGraph (0 : Fin 4)`. -/
abbrev clawGraphFour : SimpleGraph (Fin 4) :=
  starGraph (0 : Fin 4)

/-- The `4`-vertex claw graph `clawGraphFour` is a tree. -/
theorem isTree_clawGraphFour : clawGraphFour.IsTree :=
  isTree_starGraph (0 : Fin 4)

/-- The `4`-vertex path tree `pathGraph 4` and the `4`-vertex claw tree `clawGraphFour` are not
isomorphic. -/
theorem not_nonempty_iso_pathGraph_four_clawGraphFour :
    ¬Nonempty (pathGraph 4 ≃g clawGraphFour) := by
  rintro ⟨e⟩
  have hdeg := e.symm.degree_eq 0
  have hclaw : clawGraphFour.degree 0 = 3 := by decide
  have hpath : ∀ x : Fin 4, (pathGraph 4).degree x ≤ 2 := by decide
  have hx := hpath (e.symm 0)
  omega

/-- The `4`-vertex path tree `pathGraph 4` has `20` self-reachable configurations with `4` chips. -/
theorem card_selfReachableFinset_pathGraph_four :
    (selfReachableFinset (pathGraph 4) 4).card = 20 := by
  rw [card_selfReachableFinset_eq_treeSelfReachableCount (isTree_pathGraph.mpr (by decide))]
  rfl

/-- The `4`-vertex claw tree `clawGraphFour` has `20` self-reachable configurations with `4`
chips. -/
theorem card_selfReachableFinset_clawGraphFour :
    (selfReachableFinset clawGraphFour 4).card = 20 := by
  rw [card_selfReachableFinset_eq_treeSelfReachableCount isTree_clawGraphFour]
  rfl

/-- Both non-isomorphic `4`-vertex trees `pathGraph 4` and `clawGraphFour` have `4` vertices, are
trees, are non-isomorphic, and have exactly `20` self-reachable `4`-chip configurations. -/
theorem four_vertex_trees_enumeration_witness :
    Fintype.card (Fin 4) = 4 ∧
      (pathGraph 4).IsTree ∧
      clawGraphFour.IsTree ∧
      ¬Nonempty (pathGraph 4 ≃g clawGraphFour) ∧
      (selfReachableFinset (pathGraph 4) 4).card = 20 ∧
      (selfReachableFinset clawGraphFour 4).card = 20 :=
  ⟨Fintype.card_fin 4, isTree_pathGraph.mpr (by decide), isTree_clawGraphFour,
    not_nonempty_iso_pathGraph_four_clawGraphFour, card_selfReachableFinset_pathGraph_four,
    card_selfReachableFinset_clawGraphFour⟩

end Papers.arxiv_2409_00763
