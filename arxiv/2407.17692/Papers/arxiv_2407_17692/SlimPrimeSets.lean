module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carles Cardó, "Arithmetic and
   $k$-maximality of the cyclic free magma", arXiv:2407.17692 (v1),
   https://arxiv.org/abs/2407.17692, DOI: https://doi.org/10.1007/s00012-019-0608-2.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Order.Irreducible
public import Papers.arxiv_2407_17692.FiveVertexTrees

/-!
# Slim Prime Sets, Path-Chain Representations, and Slim Closed Sets

This module formalizes single-leaf path characterizations, slim prime sets, join-irreducibility,
path-chain representations, open-interval cardinality $|(N, \mathbb{M})| = k - 1$, and the
classification of slim closed sets in Section 7 (`\label{NumberLeaves}`, Example 7.7, lines
1010–1018) of Carles Cardó, *Arithmetic and $k$-maximality of the cyclic free magma*
(`arXiv:2407.17692v1`) under standard Lean axioms.

## Main declarations

- `SimpleGraph.IsTree.nonempty_rootedTreeIso_pathGraph_of_encard_leaves_le_one`
- `Papers.arxiv_2407_17692.FreeAddMagma.IsSlimPrimeSet`,
  `FreeAddMagma.isSlimPrimeSet_iff_isChain`,
  `FreeAddMagma.ncard_Ioo_eq_sub_one_iff_isSlimPrimeSet_compl`,
  `FreeAddMagma.IsSlimPrimeSet.supIrred`
- `Papers.arxiv_2407_17692.FreeAddMagma.pmPathChain`,
  `FreeAddMagma.IsSlimPrimeSet.exists_pmPathChain`,
  `FreeAddMagma.not_isSlimPrimeSet_path_example`,
  `FreeAddMagma.isAddClosedSet_and_isSlimPrimeSet_iff_exists_two_pow`,
  `FreeAddMagma.isAddClosedSet_and_isSlimPrimeSet_iff`

## Source correspondence

- `\label{NumberLeaves}`: `FreeAddMagma.IsSlimPrimeSet`,
  `FreeAddMagma.isSlimPrimeSet_iff_isChain`,
  `FreeAddMagma.ncard_Ioo_eq_sub_one_iff_isSlimPrimeSet_compl`,
  `FreeAddMagma.IsSlimPrimeSet.supIrred`,
  `FreeAddMagma.pmPathChain`, `FreeAddMagma.IsSlimPrimeSet.exists_pmPathChain`,
  `FreeAddMagma.not_isSlimPrimeSet_path_example`,
  `FreeAddMagma.isAddClosedSet_and_isSlimPrimeSet_iff_exists_two_pow`,
  `FreeAddMagma.isAddClosedSet_and_isSlimPrimeSet_iff`.

## Formalization Notes

- **Path-chain step count and boundary slim closed sets (Example 7.7, lines 1013–1017,
  `arXiv:2407.17692v1`)**: A slim prime set of size $n \ge 1$ uses $n - 1$ signed steps from $1$
  rather than $n$ (`ncard_image_pmPathChain_Iio_succ_ne`, `IsSlimPrimeSet.exists_pmPathChain`), and
  both $\emptyset$ and $\{2^k \mid k \in \mathbb{N}\}$ are also slim closed sets alongside
  nonempty finite $[2^n]$ (`isAddClosedSet_and_isSlimPrimeSet_empty_and_range_two_pow`,
  `isAddClosedSet_and_isSlimPrimeSet_iff_exists_two_pow`,
  `isAddClosedSet_and_isSlimPrimeSet_iff`).
-/

@[expose] public section

open scoped Pointwise Papers.arxiv_2407_17692.FreeAddMagma

namespace Papers.arxiv_2407_17692

/-! ### Part 4: Slim prime sets, join-irreducibility, path-tree form, and slim closed sets -/

namespace SimpleGraph
open _root_.SimpleGraph
section SingleLeafPath
/-- In a finite rooted tree `(T, o)` with at most one rooted leaf, every vertex has at most one
child. -/
theorem IsTree.subsingleton_children_of_encard_leaves_le_one {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (o : V)
    (hleaves : {v : V | hT.IsLeaf o v}.encard ≤ 1) (u : V) : (hT.children o u).Subsingleton := by
  intro c₁ hc₁ c₂ hc₂; by_contra hne
  let hS₁ := hT.isTree_sectorGraph o c₁; let hS₂ := hT.isTree_sectorGraph o c₂
  obtain ⟨x₁, hx₁⟩ := hS₁.exists_vertexLength_eq_height (hT.sectorRoot o c₁)
  obtain ⟨x₂, hx₂⟩ := hS₂.exists_vertexLength_eq_height (hT.sectorRoot o c₂)
  have hl₁ : hT.IsLeaf o x₁.1 := (hT.isLeaf_sectorGraph_iff).mp <| hS₁.isLeaf_iff.mpr fun w hw ↦ by
    have := hS₁.vertexLength_le_height (hT.sectorRoot o c₁) w; have := hw.vertexLength_eq; omega
  have hl₂ : hT.IsLeaf o x₂.1 := (hT.isLeaf_sectorGraph_iff).mp <| hS₂.isLeaf_iff.mpr fun w hw ↦ by
    have := hS₂.vertexLength_le_height (hT.sectorRoot o c₂) w; have := hw.vertexLength_eq; omega
  have hx_ne : x₁.1 ≠ x₂.1 := fun heq ↦
    Set.disjoint_left.mp (hT.disjoint_sector_of_isChild_ne hc₁ hc₂ hne) x₁.2 (heq ▸ x₂.2)
  have h2 : (2 : ℕ∞) ≤ {v : V | hT.IsLeaf o v}.encard := by
    rw [← Set.encard_pair hx_ne]; exact Set.encard_le_encard <| by
      rintro z (rfl | rfl); exacts [hl₁, hl₂]
  exact absurd (h2.trans hleaves) (by decide)
private theorem vertexLength_injective_of_encard_leaves_le_one {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (o : V)
    (hleaves : {v : V | hT.IsLeaf o v}.encard ≤ 1) : Function.Injective (T.vertexLength o) := by
  suffices ∀ (d : ℕ) (u v : V), T.vertexLength o u = d → T.vertexLength o v = d → u = v
    from fun u v huv ↦ this (T.vertexLength o u) u v rfl huv.symm
  intro d; induction d with
  | zero =>
    intro u v hu hv
    exact (hT.vertexLength_eq_zero_iff.mp hu).trans (hT.vertexLength_eq_zero_iff.mp hv).symm
  | succ m ih =>
    intro u v hu hv
    have hu_ne : u ≠ o := by rintro rfl; rw [vertexLength_self] at hu; omega
    have hv_ne : v ≠ o := by rintro rfl; rw [vertexLength_self] at hv; omega
    have hpu : T.vertexLength o (hT.treeParent o u) = m := by
      have := hT.vertexLength_treeParent_add_one hu_ne; omega
    have hpv : T.vertexLength o (hT.treeParent o v) = m := by
      have := hT.vertexLength_treeParent_add_one hv_ne; omega
    exact IsTree.subsingleton_children_of_encard_leaves_le_one hT o hleaves (hT.treeParent o u)
      (hT.isChild_treeParent hu_ne) ((ih _ _ hpu hpv) ▸ hT.isChild_treeParent hv_ne)
private theorem vertexLength_pathGraph_zero {n : ℕ} (u : Fin (n + 1)) :
    (pathGraph (n + 1)).vertexLength 0 u = u.val := by
  obtain ⟨k, hk⟩ := u; induction k with
  | zero => exact vertexLength_self _ 0
  | succ m ih =>
    let prev : Fin (n + 1) := ⟨m, Nat.lt_of_succ_lt hk⟩
    have hadj : (pathGraph (n + 1)).Adj prev ⟨m + 1, hk⟩ := pathGraph_adj.mpr (Or.inl rfl)
    have hle : (pathGraph (n + 1)).dist 0 ⟨m + 1, hk⟩ ≤ m + 1 :=
      (isTree_pathGraph_add_one n).connected.dist_triangle.trans <| by
        rw [← vertexLength_def, ih (Nat.lt_of_succ_lt hk), dist_eq_one_iff_adj.mpr hadj]
    have hge : ∀ {x y : Fin (n + 1)} (w : (pathGraph (n + 1)).Walk x y),
        y.val ≤ x.val + w.length := by
      intro x y w; induction w with
      | nil => omega
      | cons h _ ihw =>
        rcases pathGraph_adj.mp h with h1 | h2 <;> simp only [Walk.length_cons] <;> omega
    obtain ⟨w, hw⟩ :=
      (isTree_pathGraph_add_one n).connected.exists_walk_length_eq_dist 0 ⟨m + 1, hk⟩
    have hlow := hge w; rw [Fin.val_zero, zero_add, hw] at hlow
    have hlow' : m + 1 ≤ (pathGraph (n + 1)).dist 0 ⟨m + 1, hk⟩ := hlow
    rw [vertexLength_def]; exact le_antisymm hle hlow'
/-- In `(SimpleGraph.pathGraph (n + 1), 0)`, `y` is a child of `x` iff `y.val = x.val + 1`. -/
@[scoped simp] theorem isChild_pathGraph_add_one_zero_iff {n : ℕ} {x y : Fin (n + 1)} :
    (isTree_pathGraph_add_one n).IsChild 0 x y ↔ y.val = x.val + 1 := by
  rw [(isTree_pathGraph_add_one n).isChild_iff_adj_and_dist_eq, pathGraph_adj,
    ← vertexLength_def, ← vertexLength_def, vertexLength_pathGraph_zero,
    vertexLength_pathGraph_zero]
  omega
/-- Every finite rooted tree `(T, o)` on `V` (`Nat.card V = n + 1`) with at most one rooted leaf
is isomorphic as a rooted tree to `(SimpleGraph.pathGraph (n + 1), 0)`. -/
theorem IsTree.nonempty_rootedTreeIso_pathGraph_of_encard_leaves_le_one {V : Type*} [Finite V]
    {T : SimpleGraph V} (hT : T.IsTree) (o : V) {n : ℕ} (hcard : Nat.card V = n + 1)
    (hleaves : {v : V | hT.IsLeaf o v}.encard ≤ 1) :
    Nonempty (TreeRootedIso hT o (isTree_pathGraph_add_one n) 0) := by
  have hinj := vertexLength_injective_of_encard_leaves_le_one hT o hleaves
  have hdown : ∀ k : ℕ, k + 1 ∈ Set.range (T.vertexLength o) →
      k ∈ Set.range (T.vertexLength o) := by
    rintro k ⟨v, hv⟩
    have hv_ne : v ≠ o := by rintro rfl; rw [vertexLength_self] at hv; omega
    refine ⟨hT.treeParent o v, ?_⟩; have := hT.vertexLength_treeParent_add_one hv_ne; omega
  have hlt_bound : ∀ v : V, T.vertexLength o v < n + 1 := by
    intro v
    have hsub : Set.Iic (T.vertexLength o v) ⊆ Set.range (T.vertexLength o) := by
      intro j hj; obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hj
      have hback : ∀ t : ℕ, j + t ∈ Set.range (T.vertexLength o) →
          j ∈ Set.range (T.vertexLength o) := by
        intro t; induction t with | zero => exact id | succ t iht => exact fun h ↦ iht (hdown _ h)
      exact hback d (hd ▸ ⟨v, rfl⟩)
    have hle_ncard : (Set.Iic (T.vertexLength o v)).ncard ≤ n + 1 :=
      (Set.ncard_le_ncard hsub (Set.finite_range _)).trans <| by
        rw [← hcard, ← Set.image_univ, Set.ncard_image_of_injective _ hinj, Set.ncard_univ]
    have hIic : (Set.Iic (T.vertexLength o v)).ncard = T.vertexLength o v + 1 := by
      have heq : Set.Iic (T.vertexLength o v) = (Finset.range (T.vertexLength o v + 1) : Set ℕ) :=
        by ext k; simp
      rw [heq, Set.ncard_coe_finset, Finset.card_range]
    omega
  let f : V → Fin (n + 1) := fun v ↦ ⟨T.vertexLength o v, hlt_bound v⟩
  have hf_bij : Function.Bijective f := by
    have := Fintype.ofFinite V
    have hcard_eq : Fintype.card V = Fintype.card (Fin (n + 1)) := by
      rw [← Nat.card_eq_fintype_card, hcard, Fintype.card_fin]
    exact (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨fun u v h ↦ hinj (congrArg Fin.val h), hcard_eq⟩
  exact ⟨TreeRootedIso.ofBijectiveHom ⟨f, Fin.ext (vertexLength_self T o),
    fun {x y} hxy ↦ isChild_pathGraph_add_one_zero_iff.mpr hxy.vertexLength_eq⟩ hf_bij⟩
end SingleLeafPath
end SimpleGraph

namespace FreeAddMagma
open _root_.FreeAddMagma
section SlimPrimeSets
/-- An additive prime set `p ⊆ FreeAddMagma Unit` is *slim* if
`Order.antichainWidthENat (AddPrimeSpectrum p) = 1`. -/
def IsSlimPrimeSet (p : Set (FreeAddMagma Unit)) : Prop :=
  AddMagma.IsAddPrimeSet p ∧ Order.antichainWidthENat (AddPrimeSpectrum p) = 1
theorem isSlimPrimeSet_def (p : Set (FreeAddMagma Unit)) : IsSlimPrimeSet p =
    (AddMagma.IsAddPrimeSet p ∧ Order.antichainWidthENat (AddPrimeSpectrum p) = 1) := rfl
@[simp, grind =] theorem isSlimPrimeSet_iff {p : Set (FreeAddMagma Unit)} : IsSlimPrimeSet p ↔
    AddMagma.IsAddPrimeSet p ∧ Order.antichainWidthENat (AddPrimeSpectrum p) = 1 := Iff.rfl
/-- An additive prime set `p` is slim if and only if `AddPrimeSpectrum p` is linearly ordered by
inclusion (`IsChain (· ≤ ·) Set.univ`). -/
theorem isSlimPrimeSet_iff_isChain {p : Set (FreeAddMagma Unit)} :
    IsSlimPrimeSet p ↔
      AddMagma.IsAddPrimeSet p ∧ IsChain (· ≤ ·) (Set.univ : Set (AddPrimeSpectrum p)) := by
  rw [isSlimPrimeSet_iff]; refine and_congr_right fun _ ↦ ⟨fun hw q₁ _ q₂ _ hne ↦ ?_, fun hch ↦ ?_⟩
  · by_contra hnot; push Not at hnot
    have hanti : IsAntichain (· ≤ ·) ({q₁, q₂} : Set (AddPrimeSpectrum p)) :=
      isAntichain_insert.mpr
        ⟨IsAntichain.singleton, fun _ hc _ ↦ Set.mem_singleton_iff.mp hc ▸ hnot⟩
    have hle := Order.encard_le_antichainWidthENat hanti; rw [Set.encard_pair hne, hw] at hle
    exact absurd hle (by decide)
  · classical
    have : @Std.Total (AddPrimeSpectrum p) (· ≤ ·) :=
      ⟨fun a b ↦ if hab : a = b then Or.inl hab.le else hch trivial trivial hab⟩
    exact le_antisymm (Order.antichainWidthENat_le_one_of_isTotal _)
      (Order.one_le_antichainWidthENat_iff.mpr ⟨⊥⟩)
/-- Any two elements of `AddPrimeSpectrum p` for a slim prime set `p` are comparable. -/
theorem IsSlimPrimeSet.le_or_le {p : Set (FreeAddMagma Unit)} (hp : IsSlimPrimeSet p)
    (q₁ q₂ : AddPrimeSpectrum p) : q₁ ≤ q₂ ∨ q₂ ≤ q₁ := by
  classical
  exact if h : q₁ = q₂ then Or.inl h.le else (isSlimPrimeSet_iff_isChain.mp hp).2 trivial trivial h
/-- Every additive prime subset of a slim prime set is itself slim. -/
theorem IsSlimPrimeSet.of_subset {p q : Set (FreeAddMagma Unit)} (hp : IsSlimPrimeSet p)
    (hq : AddMagma.IsAddPrimeSet q) (hsub : q ⊆ p) : IsSlimPrimeSet q :=
  isSlimPrimeSet_iff_isChain.mpr ⟨hq, fun a _ b _ _ ↦
    hp.le_or_le ⟨a.1, a.2.1.trans hsub, a.2.2⟩ ⟨b.1, b.2.1.trans hsub, b.2.2⟩⟩
/-- The empty set `∅` is a slim prime set. -/
theorem isSlimPrimeSet_empty : IsSlimPrimeSet ∅ :=
  isSlimPrimeSet_iff_isChain.mpr ⟨AddMagma.isAddPrimeSet_empty, fun a _ b _ _ ↦
    Or.inl (AddPrimeSpectrum.le_iff.mpr ((Set.subset_empty_iff.mp a.2.1).symm ▸
      Set.empty_subset b.1))⟩
/-- The singleton `{1}` is a slim prime set. -/
theorem isSlimPrimeSet_singleton_one : IsSlimPrimeSet {1} :=
  isSlimPrimeSet_iff_isChain.mpr ⟨isAddPrimeSet_singleton_one, fun a _ b _ _ ↦ by
    rcases a.1.eq_empty_or_nonempty with ha | hane
    · exact Or.inl (AddPrimeSpectrum.le_iff.mpr (ha ▸ Set.empty_subset b.1))
    · rcases b.1.eq_empty_or_nonempty with hb | _
      · exact Or.inr (AddPrimeSpectrum.le_iff.mpr (hb ▸ Set.empty_subset a.1))
      · exact Or.inr (AddPrimeSpectrum.le_iff.mpr
          (b.2.1.trans (Set.singleton_subset_iff.mpr (one_mem_of_isAddPrimeSet a.2.2 hane))))⟩
/-- For `1 ≤ k` and a $k$-maximal submagma `N` of `FreeAddMagma Unit`, the open interval
`Set.Ioo N ⊤` has `k - 1` elements if and only if `(N : Set (FreeAddMagma Unit))ᶜ` is a slim prime
set. -/
theorem ncard_Ioo_eq_sub_one_iff_isSlimPrimeSet_compl {N : AddSubsemigroup (FreeAddMagma Unit)}
    {k : ℕ} (hk : 1 ≤ k) (hmax : Order.IsKMaximal N k) :
    (Set.Ioo N ⊤).ncard = k - 1 ↔ IsSlimPrimeSet ((N : Set (FreeAddMagma Unit))ᶜ) := by
  let p : Set (FreeAddMagma Unit) := (N : Set (FreeAddMagma Unit))ᶜ
  have hp : AddMagma.IsAddPrimeSet p := AddMagma.isAddPrimeSet_compl_coe N
  obtain ⟨hfin, hp_card⟩ := isKMaximal_iff_finite_and_ncard_compl_eq.mp hmax
  have hpc : p.ncard = k := hp_card
  have hp_fin : Finite p := hfin.to_subtype
  have hspec_fin : Finite (AddPrimeSpectrum p) :=
    Finite.of_injective (fun q : AddPrimeSpectrum p ↦ (Subtype.val ⁻¹' q.1 : Set p))
      fun q₁ q₂ h ↦ AddPrimeSpectrum.ext <| Set.ext fun z ↦
        ⟨fun hz ↦ (Set.ext_iff.mp h ⟨z, q₁.2.1 hz⟩).mp hz,
          fun hz ↦ (Set.ext_iff.mp h ⟨z, q₂.2.1 hz⟩).mpr hz⟩
  let e := iciSubmagmaOrderIsoDualSpectrum N
  have he_bot : e ⟨N, Set.mem_Ici.mpr le_rfl⟩ = OrderDual.toDual (⊤ : AddPrimeSpectrum p) :=
    OrderDual.toDual_inj.mpr (AddPrimeSpectrum.top_eq_of_isAddPrimeSet hp).symm
  have he_top : e ⟨⊤, Set.mem_Ici.mpr le_top⟩ = OrderDual.toDual (⊥ : AddPrimeSpectrum p) :=
    OrderDual.toDual_inj.mpr (AddPrimeSpectrum.ext Set.compl_univ)
  have hbot_ne_top : (⊥ : AddPrimeSpectrum p) ≠ ⊤ := fun hbt ↦ by
    obtain ⟨x, hx⟩ := Set.nonempty_of_ncard_ne_zero (s := p) (by omega)
    have hmem : x ∈ (⊤ : AddPrimeSpectrum p).1 := by
      rw [AddPrimeSpectrum.coe_top_of_isAddPrimeSet hp]; exact hx
    rw [← hbt] at hmem; exact hmem
  let S : Set (AddPrimeSpectrum p) := (Set.univ : Set (AddPrimeSpectrum p)) \ {⊥, ⊤}
  let g : Set.Ioo N ⊤ → AddPrimeSpectrum p := fun M ↦ OrderDual.ofDual (e ⟨M.1, M.2.1.le⟩)
  have hg_inj : Function.Injective g := fun M₁ M₂ h ↦ Subtype.ext <|
    congrArg (fun x : Set.Ici N ↦ x.1) (e.injective (OrderDual.toDual_inj.mpr h))
  have hg_range : Set.range g = S := by
    ext q; simp only [S, Set.mem_range, Set.mem_sdiff, Set.mem_univ, true_and,
      Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨fun ⟨M, hMq⟩ ↦ ?_, fun ⟨hne_bot, hne_top⟩ ↦ ?_⟩
    · subst hMq; exact ⟨fun hb ↦ M.2.2.ne <| congrArg (fun x : Set.Ici N ↦ x.1)
          (e.injective (he_top.symm ▸ OrderDual.toDual_inj.mpr hb)),
        fun ht ↦ M.2.1.ne <| (congrArg (fun x : Set.Ici N ↦ x.1)
          (e.injective (he_bot.symm ▸ OrderDual.toDual_inj.mpr ht))).symm⟩
    · let M := e.symm (OrderDual.toDual q)
      have hgt : N < M.1 := lt_of_le_of_ne M.2 fun hNM ↦ hne_top <| by
        have h2 := congrArg e (Subtype.ext hNM : (⟨N, Set.mem_Ici.mpr le_rfl⟩ : Set.Ici N) = M)
        rw [he_bot, e.apply_symm_apply] at h2; exact (OrderDual.toDual_inj.mp h2).symm
      have hlt : M.1 < ⊤ := lt_top_iff_ne_top.mpr fun hMtop ↦ hne_bot <| by
        have h2 := congrArg e (Subtype.ext hMtop : M = (⟨⊤, Set.mem_Ici.mpr le_top⟩ : Set.Ici N))
        rw [he_top, e.apply_symm_apply] at h2; exact OrderDual.toDual_inj.mp h2
      exact ⟨⟨M.1, hgt, hlt⟩, OrderDual.toDual.injective (by
        change e ⟨M.1, hgt.le⟩ = OrderDual.toDual q; exact e.apply_symm_apply _)⟩
  have hIoo_card : (Set.Ioo N ⊤).ncard + 2 = (Set.univ : Set (AddPrimeSpectrum p)).ncard := by
    have h1 : (Set.Ioo N ⊤).ncard = S.ncard := by
      rw [← hg_range, ← Set.image_univ, Set.ncard_image_of_injective _ hg_inj, Set.ncard_univ,
        Nat.card_coe_set_eq]
    have h2 : S.ncard + 2 = (Set.univ : Set (AddPrimeSpectrum p)).ncard := by
      have hpair : ({⊥, ⊤} : Set (AddPrimeSpectrum p)).ncard = 2 := Set.ncard_pair hbot_ne_top
      have hd := Set.ncard_sdiff (Set.subset_univ ({⊥, ⊤} : Set (AddPrimeSpectrum p)))
      have hle := Set.ncard_le_ncard (Set.subset_univ ({⊥, ⊤} : Set (AddPrimeSpectrum p)))
        Set.finite_univ
      change ((Set.univ : Set (AddPrimeSpectrum p)) \ {⊥, ⊤}).ncard + 2 = _; omega
    omega
  obtain ⟨C, _, hCeq, hCchain⟩ := Set.exists_eq_chainHeight_of_finite
    (Set.univ : Set (AddPrimeSpectrum p)) (· ≤ ·) Set.finite_univ
  rw [chainHeight_addPrimeSpectrum hp hfin, ← hfin.cast_ncard_eq, hp_card] at hCeq
  have hCcard : C.ncard = k + 1 := by
    have hfinC : C.Finite := Set.toFinite C; rw [← hfinC.cast_ncard_eq] at hCeq; exact mod_cast hCeq
  rw [isSlimPrimeSet_iff_isChain]; refine ⟨fun hIoo ↦ ⟨hp, ?_⟩, fun ⟨_, huniv_ch⟩ ↦ ?_⟩
  · have huniv_card : (Set.univ : Set (AddPrimeSpectrum p)).ncard = k + 1 := by omega
    rwa [← Set.eq_of_subset_of_ncard_le (Set.subset_univ C) (by omega) Set.finite_univ]
  · have huniv_le : (Set.univ : Set (AddPrimeSpectrum p)).encard ≤ (k : ℕ∞) + 1 :=
      (Set.encard_le_chainHeight_of_isChain _ _ (Set.subset_univ _) huniv_ch).trans_eq <| by
        rw [chainHeight_addPrimeSpectrum hp hfin, ← hfin.cast_ncard_eq, hp_card]
    have huniv_ge : k + 1 ≤ (Set.univ : Set (AddPrimeSpectrum p)).ncard :=
      hCcard ▸ Set.ncard_le_ncard (Set.subset_univ C) Set.finite_univ
    have huniv_le_nat : (Set.univ : Set (AddPrimeSpectrum p)).ncard ≤ k + 1 := by
      rw [← Set.finite_univ.cast_ncard_eq] at huniv_le; exact mod_cast huniv_le
    omega
/-- Join-irreducibility of slim prime sets under binary union: if `p` is slim, `q` and `r` are
additive prime sets, and `q ∪ r = p`, then `q = p ∨ r = p`. -/
theorem IsSlimPrimeSet.eq_or_eq_of_union_eq {p q r : Set (FreeAddMagma Unit)}
    (hp : IsSlimPrimeSet p) (hq : AddMagma.IsAddPrimeSet q) (hr : AddMagma.IsAddPrimeSet r)
    (hun : q ∪ r = p) : q = p ∨ r = p := by
  let q' : AddPrimeSpectrum p := ⟨q, hun ▸ Set.subset_union_left, hq⟩
  let r' : AddPrimeSpectrum p := ⟨r, hun ▸ Set.subset_union_right, hr⟩
  rcases hp.le_or_le q' r' with hqr | hrq
  exacts [Or.inr (hun ▸ (Set.union_eq_right.mpr hqr).symm),
    Or.inl (hun ▸ (Set.union_eq_left.mpr hrq).symm)]
/-- Every nonempty slim prime set `p` defines a join-irreducible element (`SupIrred`) of the
global additive prime spectrum `AddPrimeSpectrum Set.univ`. -/
theorem IsSlimPrimeSet.supIrred {p : Set (FreeAddMagma Unit)} (hp : IsSlimPrimeSet p)
    (hne : p.Nonempty) : @SupIrred (AddPrimeSpectrum Set.univ) inferInstance
      (⟨p, Set.subset_univ p, hp.1⟩ : AddPrimeSpectrum Set.univ) := by
  let a : AddPrimeSpectrum Set.univ := ⟨p, Set.subset_univ p, hp.1⟩
  have hnotmin : ¬ IsMin a := fun hmin ↦ by
    obtain ⟨x, hx⟩ := hne
    exact AddPrimeSpectrum.le_iff.mp (hmin (bot_le : (⊥ : AddPrimeSpectrum Set.univ) ≤ a)) hx
  refine ⟨hnotmin, fun b c hbc ↦ ?_⟩
  have hun : b.1 ∪ c.1 = p := congrArg (fun q : AddPrimeSpectrum Set.univ ↦ q.1) (hbc : b ⊔ c = a)
  exact (hp.eq_or_eq_of_union_eq b.2.2 c.2.2 hun).imp AddPrimeSpectrum.ext AddPrimeSpectrum.ext

/-! #### Path-chain representation of finite slim prime sets -/

/-- Iterated signed magma sum along a path from `1`: `pmPathChain a s 0 = 1` and
`pmPathChain a s (k + 1) = pmAdd (s k) (a k) (pmPathChain a s k)`. -/
def pmPathChain (a : ℕ → FreeAddMagma Unit) (s : ℕ → Bool) : ℕ → FreeAddMagma Unit
  | 0 => 1 | k + 1 => pmAdd (s k) (a k) (pmPathChain a s k)
theorem pmPathChain_def (a : ℕ → FreeAddMagma Unit) (s : ℕ → Bool) (k : ℕ) :
    pmPathChain a s k = Nat.rec 1 (fun m prev ↦ pmAdd (s m) (a m) prev) k := by
  induction k with | zero => rfl | succ m ih => dsimp only [pmPathChain]; rw [ih]
@[simp, grind =] theorem pmPathChain_zero (a : ℕ → FreeAddMagma Unit) (s : ℕ → Bool) :
    pmPathChain a s 0 = 1 := rfl
@[simp, grind =] theorem pmPathChain_succ (a : ℕ → FreeAddMagma Unit) (s : ℕ → Bool) (k : ℕ) :
    pmPathChain a s (k + 1) = pmAdd (s k) (a k) (pmPathChain a s k) := rfl
/-- `pmPathChain a s` is strictly increasing with respect to `<` on `FreeAddMagma Unit`. -/
theorem strictMono_pmPathChain (a : ℕ → FreeAddMagma Unit) (s : ℕ → Bool) :
    StrictMono (pmPathChain a s) :=
  strictMono_nat_of_lt_succ fun k ↦ lt_pmAdd_right (s k) (a k) (pmPathChain a s k)
/-- `pmPathChain a s` is injective on `ℕ`. -/
theorem injective_pmPathChain (a : ℕ → FreeAddMagma Unit) (s : ℕ → Bool) :
    Function.Injective (pmPathChain a s) := (strictMono_pmPathChain a s).injective
/-- Every prefix image `pmPathChain a s '' Set.Iio n` is an additive prime set of cardinality
`n`. -/
theorem isAddPrimeSet_image_pmPathChain_Iio (a : ℕ → FreeAddMagma Unit) (s : ℕ → Bool) (n : ℕ) :
    AddMagma.IsAddPrimeSet (pmPathChain a s '' Set.Iio n) := by
  induction n with
  | zero =>
    have h0 : Set.Iio 0 = (∅ : Set ℕ) := by ext j; simp
    rw [h0, Set.image_empty]; exact AddMagma.isAddPrimeSet_empty
  | succ m ih =>
    rcases m with _ | k
    · have h1 : Set.Iio 1 = ({0} : Set ℕ) := by ext j; simp
      rw [h1, Set.image_singleton, pmPathChain_zero]; exact isAddPrimeSet_singleton_one
    · have hIio : Set.Iio (k + 2) = insert (k + 1) (Set.Iio (k + 1)) := by ext j; simp; omega
      rw [hIio, Set.image_insert_eq, pmPathChain_succ]
      exact isAddPrimeSet_insert_pmAdd ih ⟨k, by simp, rfl⟩ (a k) (s k)
/-- Exact cardinality of `pmPathChain a s '' Set.Iio n`: always equal to `n`. -/
@[simp] theorem ncard_image_pmPathChain_Iio (a : ℕ → FreeAddMagma Unit) (s : ℕ → Bool) (n : ℕ) :
    (pmPathChain a s '' Set.Iio n).ncard = n := by
  have heq : Set.Iio n = (Finset.range n : Set ℕ) := by ext j; simp
  rw [Set.ncard_image_of_injective _ (injective_pmPathChain a s), heq, Set.ncard_coe_finset,
    Finset.card_range]
/-- Including `1` together with `n` iterated signed sums (`Set.Iio (n + 1)`) yields cardinality
`n + 1 ≠ n`. -/
theorem ncard_image_pmPathChain_Iio_succ_ne (a : ℕ → FreeAddMagma Unit) (s : ℕ → Bool) (n : ℕ) :
    (pmPathChain a s '' Set.Iio (n + 1)).ncard = n + 1 ∧
      (pmPathChain a s '' Set.Iio (n + 1)).ncard ≠ n :=
  ⟨ncard_image_pmPathChain_Iio a s (n + 1),
    (ncard_image_pmPathChain_Iio a s (n + 1)).trans_ne (Nat.succ_ne_self n)⟩
/-- Every nonempty finite slim prime set `p` has the path-chain form
`p = pmPathChain a s '' Set.Iio p.ncard` for some `a : ℕ → FreeAddMagma Unit` and `s : ℕ → Bool`. -/
theorem IsSlimPrimeSet.exists_pmPathChain {p : Set (FreeAddMagma Unit)} (hp : IsSlimPrimeSet p)
    (hne : p.Nonempty) (hfin : p.Finite) :
    ∃ (a : ℕ → FreeAddMagma Unit) (s : ℕ → Bool),
      Set.InjOn (pmPathChain a s) (Set.Iio p.ncard) ∧
        p = pmPathChain a s '' Set.Iio p.ncard := by
  obtain ⟨V, T, hT, r, hVfin, hcard, hmem⟩ :=
    (isAddPrimeSet_iff_exists_rootedTreeFamily hne hfin).mp hp.1
  have hleaves : {v : V | hT.IsLeaf r v}.encard ≤ 1 := by
    have hle := @encard_leaves_le_antichainWidthENat_addPrimeSpectrum V hVfin T hT r p hmem
      hcard.symm
    rwa [hp.2] at hle
  have hp_pos : 0 < p.ncard := (Set.ncard_pos hfin).mpr hne
  obtain ⟨m, hm⟩ : ∃ m : ℕ, p.ncard = m + 1 := ⟨p.ncard - 1, (Nat.sub_add_cancel hp_pos).symm⟩
  obtain ⟨e⟩ := @SimpleGraph.IsTree.nonempty_rootedTreeIso_pathGraph_of_encard_leaves_le_one
    V hVfin T hT r m (hcard.trans hm) hleaves
  have hmem_path : p ∈ rootedTreeFamily (SimpleGraph.isTree_pathGraph_add_one m) 0 :=
    rootedTreeFamily_eq_of_rootedTreeIso e ▸ hmem
  obtain ⟨φ, hφ0, hφc, rfl⟩ := hmem_path; classical
  have hstep : ∀ (k : ℕ) (hk : k + 1 < m + 1), ∃ q : FreeAddMagma Unit × Bool,
      φ ⟨k + 1, hk⟩ = pmAdd q.2 q.1 (φ ⟨k, Nat.lt_of_succ_lt hk⟩) := fun k hk ↦ by
    have hchild : (SimpleGraph.isTree_pathGraph_add_one m).IsChild 0
        ⟨k, Nat.lt_of_succ_lt hk⟩ ⟨k + 1, hk⟩ :=
      SimpleGraph.isChild_pathGraph_add_one_zero_iff.mpr (by simp)
    obtain ⟨a₀, s₀, hs₀⟩ := hφc hchild; exact ⟨(a₀, s₀), hs₀⟩
  let a : ℕ → FreeAddMagma Unit := fun k ↦
    if hk : k + 1 < m + 1 then (Classical.choose (hstep k hk)).1 else 1
  let s : ℕ → Bool := fun k ↦
    if hk : k + 1 < m + 1 then (Classical.choose (hstep k hk)).2 else true
  have heval : ∀ (k : ℕ) (hk : k < m + 1), pmPathChain a s k = φ ⟨k, hk⟩ := by
    intro k; induction k with
    | zero => intro _; exact hφ0.symm
    | succ j ih =>
      intro hj; simp only [pmPathChain_succ, a, s, hj, ↓reduceDIte, ih (Nat.lt_of_succ_lt hj)]
      exact (Classical.choose_spec (hstep j hj)).symm
  refine ⟨a, s, (injective_pmPathChain a s).injOn, ?_⟩
  rw [hm]; ext z; simp only [Set.mem_range, Set.mem_image, Set.mem_Iio]
  exact ⟨fun ⟨v, hv⟩ ↦ ⟨v.val, v.isLt, (heval v.val v.isLt).trans hv⟩,
    fun ⟨k, hk, hkz⟩ ↦ ⟨⟨k, hk⟩, (heval k hk).symm.trans hkz⟩⟩
/-- Unconditional finite path-chain representation (covering `p = ∅` as `Set.Iio 0 = ∅`): every
finite slim prime set `p` equals `pmPathChain a s '' Set.Iio p.ncard` for some `a` and `s`. -/
theorem IsSlimPrimeSet.exists_pmPathChain_of_finite {p : Set (FreeAddMagma Unit)}
    (hp : IsSlimPrimeSet p) (hfin : p.Finite) :
    ∃ (a : ℕ → FreeAddMagma Unit) (s : ℕ → Bool),
      Set.InjOn (pmPathChain a s) (Set.Iio p.ncard) ∧
        p = pmPathChain a s '' Set.Iio p.ncard := by
  rcases p.eq_empty_or_nonempty with rfl | hne
  exacts [⟨fun _ ↦ 1, fun _ ↦ true, (injective_pmPathChain _ _).injOn, by simp⟩,
    hp.exists_pmPathChain hne hfin]

/-! #### Non-slim path-chain prime set `{1, two, leftComb 3, two + leftComb 3}` -/

private theorem path_example_eq_image_pmPathChain :
    let a : ℕ → FreeAddMagma Unit := fun | 0 => 1 | 1 => 1 | _ => two
    let s : ℕ → Bool := fun | 0 => true | 1 => false | _ => true
    ({1, two, leftComb 3, two + leftComb 3} : Set (FreeAddMagma Unit)) =
      pmPathChain a s '' Set.Iio 4 := by
  dsimp only; ext z
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_image, Set.mem_Iio]
  refine ⟨?_, fun ⟨k, hk, hkz⟩ ↦ ?_⟩
  · rintro (rfl | rfl | rfl | rfl)
    exacts [⟨0, by omega, rfl⟩, ⟨1, by omega, rfl⟩, ⟨2, by omega, rfl⟩, ⟨3, by omega, rfl⟩]
  · subst hkz; rcases k with _ | _ | _ | _ | k
    exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
      Or.inr (Or.inr (Or.inr rfl)), by omega]
private theorem isAddPrimeSet_path_example :
    AddMagma.IsAddPrimeSet ({1, two, leftComb 3, two + leftComb 3} : Set (FreeAddMagma Unit)) := by
  rw [path_example_eq_image_pmPathChain]; exact isAddPrimeSet_image_pmPathChain_Iio _ _ 4
/-- Non-slimness witness for path-tree prime sets: `p = {1, two, leftComb 3, two + leftComb 3}`
has path-chain form of cardinality `4`, yet `{1, leftComb 3, two + leftComb 3}` and
`{1, two, two + leftComb 3}` form a size-$2$ antichain in `AddPrimeSpectrum p`, so
`¬ IsSlimPrimeSet p`. -/
theorem not_isSlimPrimeSet_path_example :
    let p : Set (FreeAddMagma Unit) := {1, two, leftComb 3, two + leftComb 3}
    (∃ a s, p = pmPathChain a s '' Set.Iio 4) ∧ p.ncard = 4 ∧ AddMagma.IsAddPrimeSet p ∧
      (∃ q₁ q₂ : AddPrimeSpectrum p, q₁.1 = {1, leftComb 3, two + leftComb 3} ∧
        q₂.1 = {1, two, two + leftComb 3} ∧ ¬ q₁ ≤ q₂ ∧ ¬ q₂ ≤ q₁) ∧
      ¬ IsSlimPrimeSet p := by
  dsimp only; let p : Set (FreeAddMagma Unit) := {1, two, leftComb 3, two + leftComb 3}
  have hp_eq := path_example_eq_image_pmPathChain
  have hp_card : p.ncard = 4 := by
    change ({1, two, leftComb 3, two + leftComb 3} : Set _).ncard = 4
    rw [hp_eq, ncard_image_pmPathChain_Iio]
  have hp₁ : AddMagma.IsAddPrimeSet ({1, leftComb 3, two + leftComb 3} : Set _) := by
    rintro x y (h1 | h3 | h5)
    exacts [(add_ne_one x y h1).elim, Or.inr (Or.inl (add_inj.mp (h3 : x + y = two + 1)).2),
      Or.inr (Or.inr (Or.inl (add_inj.mp h5).2))]
  have hp₂ : AddMagma.IsAddPrimeSet ({1, two, two + leftComb 3} : Set _) := by
    rintro x y (h1 | h2 | h5)
    exacts [(add_ne_one x y h1).elim, Or.inl (Or.inl (add_inj.mp h2).1),
      Or.inl (Or.inr (Or.inl (add_inj.mp h5).1))]
  let q₁ : AddPrimeSpectrum p :=
    ⟨{1, leftComb 3, two + leftComb 3}, by rintro _ (rfl | rfl | rfl) <;> simp [p], hp₁⟩
  let q₂ : AddPrimeSpectrum p :=
    ⟨{1, two, two + leftComb 3}, by rintro _ (rfl | rfl | rfl) <;> simp [p], hp₂⟩
  have hnot12 : ¬ q₁ ≤ q₂ := fun h ↦ by
    rcases (h (Or.inr (Or.inl rfl)) : leftComb 3 ∈ ({1, two, two + leftComb 3} : Set _)) with
      h1 | h2 | h5
    · have hl := congrArg length h1; rw [length_leftComb (by omega), length_one] at hl; omega
    · have hl := congrArg length h2; rw [length_leftComb (by omega), length_two] at hl; omega
    · have hl := congrArg length h5
      rw [length_leftComb (by omega), length_add, length_two, length_leftComb (by omega)] at hl
      omega
  have hnot21 : ¬ q₂ ≤ q₁ := fun h ↦ by
    rcases (h (Or.inr (Or.inl rfl)) : two ∈ ({1, leftComb 3, two + leftComb 3} : Set _)) with
      h1 | h3 | h5
    · have hl := congrArg length h1; simp at hl
    · have hl := congrArg length h3; rw [length_two, length_leftComb (by omega)] at hl; omega
    · have hl := congrArg length h5
      rw [length_two, length_add, length_two, length_leftComb (by omega)] at hl; omega
  refine ⟨⟨_, _, hp_eq⟩, hp_card, isAddPrimeSet_path_example,
    ⟨q₁, q₂, rfl, rfl, hnot12, hnot21⟩, fun hslim ↦ (hslim.le_or_le q₁ q₂).elim hnot12 hnot21⟩
private theorem mem_path_example_spectrum_cases
    (q : AddPrimeSpectrum ({1, two, leftComb 3, two + leftComb 3} : Set (FreeAddMagma Unit))) :
    q.1 = ∅ ∨ q.1 = {1} ∨ q.1 = {1, two} ∨ q.1 = {1, two, leftComb 3} ∨
      q.1 = {1, two, leftComb 3, two + leftComb 3} ∨ q.1 = {1, two, two + leftComb 3} ∨
      q.1 = {1, leftComb 3} ∨ q.1 = {1, leftComb 3, two + leftComb 3} := by
  rcases q.1.eq_empty_or_nonempty with h0 | hne
  · exact Or.inl h0
  · have h1 := one_mem_of_isAddPrimeSet q.2.2 hne
    have mkEq : ∀ {s : Set (FreeAddMagma Unit)}, s ⊆ q.1 → (1 ∈ s) →
        (two ∈ q.1 → two ∈ s) → (leftComb 3 ∈ q.1 → leftComb 3 ∈ s) →
        (two + leftComb 3 ∈ q.1 → two + leftComb 3 ∈ s) → q.1 = s := by
      intro s hs hs1 h2 h3 h5; refine Set.Subset.antisymm (fun z hz ↦ ?_) hs
      rcases q.2.1 hz with rfl | rfl | rfl | rfl; exacts [hs1, h2 hz, h3 hz, h5 hz]
    by_cases h2 : two ∈ q.1 <;> by_cases h3 : leftComb 3 ∈ q.1 <;>
      by_cases h5 : two + leftComb 3 ∈ q.1
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mkEq
        (by rintro _ (rfl | rfl | rfl | rfl) <;> assumption) (by simp)
        (fun _ ↦ by simp) (fun _ ↦ by simp) (fun _ ↦ by simp))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inl (mkEq
        (by rintro _ (rfl | rfl | rfl) <;> assumption) (by simp)
        (fun _ ↦ by simp) (fun _ ↦ by simp) (fun hz ↦ (h5 hz).elim)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mkEq
        (by rintro _ (rfl | rfl | rfl) <;> assumption) (by simp)
        (fun _ ↦ by simp) (fun hz ↦ (h3 hz).elim) (fun _ ↦ by simp)))))))
    · exact Or.inr (Or.inr (Or.inl (mkEq (by rintro _ (rfl | rfl) <;> assumption)
        (by simp) (fun _ ↦ by simp) (fun hz ↦ (h3 hz).elim) (fun hz ↦ (h5 hz).elim))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (mkEq
        (by rintro _ (rfl | rfl | rfl) <;> assumption) (by simp)
        (fun hz ↦ (h2 hz).elim) (fun _ ↦ by simp) (fun _ ↦ by simp))))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (mkEq
        (by rintro _ (rfl | rfl) <;> assumption) (by simp)
        (fun hz ↦ (h2 hz).elim) (fun _ ↦ by simp) (fun hz ↦ (h5 hz).elim))))))))
    · exact ((q.2.2 h5).elim h2 h3).elim
    · exact Or.inr (Or.inl (mkEq (fun _ hz ↦ hz.symm ▸ h1) rfl
        (fun hz ↦ (h2 hz).elim) (fun hz ↦ (h3 hz).elim) (fun hz ↦ (h5 hz).elim)))
/-- Exact antichain width of `AddPrimeSpectrum {1, two, leftComb 3, two + leftComb 3}`: equal to
`3`, realized by the three $3$-element prime subsets `{1, two, leftComb 3}`,
`{1, two, two + leftComb 3}`, and `{1, leftComb 3, two + leftComb 3}`. -/
theorem antichainWidthENat_addPrimeSpectrum_path_example :
    Order.antichainWidthENat (AddPrimeSpectrum
      ({1, two, leftComb 3, two + leftComb 3} : Set (FreeAddMagma Unit))) = 3 := by
  let p : Set (FreeAddMagma Unit) := {1, two, leftComb 3, two + leftComb 3}
  let P := AddPrimeSpectrum p
  have hp₀ : AddMagma.IsAddPrimeSet ({1, two, leftComb 3} : Set (FreeAddMagma Unit)) := by
    rintro x y (h1 | h2 | h3)
    exacts [(add_ne_one x y h1).elim, Or.inl (Or.inl (add_inj.mp h2).1),
      Or.inr (Or.inl (add_inj.mp (h3 : x + y = two + 1)).2)]
  obtain ⟨_, _, _, ⟨q₁, q₂, hq₁, hq₂, hnot12, hnot21⟩, _⟩ := not_isSlimPrimeSet_path_example
  let q₀ : P := ⟨{1, two, leftComb 3}, by rintro _ (rfl | rfl | rfl) <;> simp [p], hp₀⟩
  have h5_not_q₀ : two + leftComb 3 ∉ q₀.1 := by
    rintro (h | h | h)
    · have hl := congrArg length h; rw [length_add, length_two, length_one] at hl
      have := length_pos (leftComb 3); omega
    · have hl := congrArg length h; rw [length_add, length_two] at hl
      have := length_pos (leftComb 3); omega
    · have hl := congrArg length h; rw [length_add, length_two] at hl; omega
  have hnot01 : ¬ q₀ ≤ q₁ := fun h ↦ hnot21 <| by
    rw [AddPrimeSpectrum.le_iff, hq₂]; rintro _ (rfl | rfl | rfl)
    exacts [hq₁ ▸ Or.inl rfl, h (Or.inr (Or.inl rfl)), hq₁ ▸ Or.inr (Or.inr rfl)]
  have hnot02 : ¬ q₀ ≤ q₂ := fun h ↦ hnot12 <| by
    rw [AddPrimeSpectrum.le_iff, hq₁]; rintro _ (rfl | rfl | rfl)
    exacts [hq₂ ▸ Or.inl rfl, h (Or.inr (Or.inr rfl)), hq₂ ▸ Or.inr (Or.inr rfl)]
  have hnot10 : ¬ q₁ ≤ q₀ := fun h ↦ h5_not_q₀ (h (by
    change two + leftComb 3 ∈ q₁.1; rw [hq₁]; exact Or.inr (Or.inr rfl)))
  have hnot20 : ¬ q₂ ≤ q₀ := fun h ↦ h5_not_q₀ (h (by
    change two + leftComb 3 ∈ q₂.1; rw [hq₂]; exact Or.inr (Or.inr rfl)))
  refine le_antisymm ?_ ?_
  · let C₁ : Set P :=
      {q | q.1 = ∅ ∨ q.1 = {1} ∨ q.1 = {1, two} ∨ q.1 = {1, two, leftComb 3} ∨ q.1 = p}
    let C₂ : Set P := {q₂}
    let C₃ : Set P := {q | q.1 = {1, leftComb 3} ∨ q.1 = {1, leftComb 3, two + leftComb 3}}
    have hch₁ : IsChain (· ≤ ·) C₁ := fun a ha b hb _ ↦ by
      change a.1 ⊆ b.1 ∨ b.1 ⊆ a.1
      rcases ha with ha | ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb | hb <;>
        rw [ha, hb] <;> simp [p, Set.insert_subset_iff]
    have hch₂ : IsChain (· ≤ ·) C₂ := fun _ ha _ hb hne ↦ (hne (ha.trans hb.symm)).elim
    have hch₃ : IsChain (· ≤ ·) C₃ := fun a ha b hb _ ↦ by
      change a.1 ⊆ b.1 ∨ b.1 ⊆ a.1
      rcases ha with ha | ha <;> rcases hb with hb | hb <;>
        rw [ha, hb] <;> simp [Set.insert_subset_iff]
    refine Order.antichainWidthENat_le_iff.mpr fun A hA ↦ ?_
    have hsub : A ⊆ (A ∩ C₁) ∪ ((A ∩ C₂) ∪ (A ∩ C₃)) := fun q hq ↦ by
      rcases mem_path_example_spectrum_cases q with h | h | h | h | h | h | h | h
      exacts [Or.inl ⟨hq, Or.inl h⟩, Or.inl ⟨hq, Or.inr (Or.inl h)⟩,
        Or.inl ⟨hq, Or.inr (Or.inr (Or.inl h))⟩, Or.inl ⟨hq, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩,
        Or.inl ⟨hq, Or.inr (Or.inr (Or.inr (Or.inr h)))⟩,
        Or.inr (Or.inl ⟨hq, AddPrimeSpectrum.ext (h.trans hq₂.symm)⟩),
        Or.inr (Or.inr ⟨hq, Or.inl h⟩), Or.inr (Or.inr ⟨hq, Or.inr h⟩)]
    calc A.encard
      _ ≤ ((A ∩ C₁) ∪ ((A ∩ C₂) ∪ (A ∩ C₃))).encard := Set.encard_le_encard hsub
      _ ≤ (A ∩ C₁).encard + ((A ∩ C₂) ∪ (A ∩ C₃)).encard := Set.encard_union_le _ _
      _ ≤ (A ∩ C₁).encard + ((A ∩ C₂).encard + (A ∩ C₃).encard) :=
          add_le_add_right (Set.encard_union_le _ _) _
      _ ≤ 1 + (1 + 1) := add_le_add
          (Set.encard_le_one_iff_subsingleton.mpr
            (inter_subsingleton_of_isAntichain_of_isChain hA hch₁))
          (add_le_add
            (Set.encard_le_one_iff_subsingleton.mpr
              (inter_subsingleton_of_isAntichain_of_isChain hA hch₂))
            (Set.encard_le_one_iff_subsingleton.mpr
              (inter_subsingleton_of_isAntichain_of_isChain hA hch₃)))
      _ = 3 := rfl
  · have hanti : IsAntichain (· ≤ ·) ({q₀, q₁, q₂} : Set P) := isAntichain_insert.mpr
      ⟨isAntichain_insert.mpr ⟨IsAntichain.singleton, fun _ hc _ ↦
        Set.mem_singleton_iff.mp hc ▸ ⟨hnot12, hnot21⟩⟩,
        fun c hc _ ↦ hc.elim (· ▸ ⟨hnot01, hnot10⟩) (· ▸ ⟨hnot02, hnot20⟩)⟩
    have hcard : ({q₀, q₁, q₂} : Set P).encard = 3 := by
      rw [Set.encard_insert_of_notMem (by
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨fun h ↦ hnot01 h.le, fun h ↦ hnot02 h.le⟩),
        Set.encard_pair (fun h ↦ hnot12 h.le)]; rfl
    exact hcard ▸ Order.encard_le_antichainWidthENat hanti

/-! #### Classification of slim closed sets -/

private theorem two_pow_succ_eq_add (k : ℕ) :
    (two : FreeAddMagma Unit) ^ (k + 1) = two ^ k + two ^ k := by
  rw [two_pow_eq_dyadicTree, dyadicTree_succ, ← two_pow_eq_dyadicTree]
private theorem two_pow_injective :
    Function.Injective (fun k : ℕ ↦ (two : FreeAddMagma Unit) ^ k) :=
  fun i j hij ↦ Nat.pow_right_injective (by omega : 1 < 2) <| by
    have hl := congrArg length hij; rwa [length_pow, length_pow, length_two] at hl
private theorem two_pow_downward_of_isAddPrimeSet {q : Set (FreeAddMagma Unit)}
    (hq : AddMagma.IsAddPrimeSet q) {j k : ℕ} (hjk : j ≤ k)
    (hk : (two : FreeAddMagma Unit) ^ k ∈ q) : (two : FreeAddMagma Unit) ^ j ∈ q := by
  induction k with
  | zero => rw [Nat.eq_zero_of_le_zero hjk]; exact hk
  | succ m ih =>
    rcases Nat.of_le_succ hjk with hjm | rfl
    exacts [ih hjm ((hq (two_pow_succ_eq_add m ▸ hk)).elim id id), hk]
/-- The subtree segment `subtreeSeg (two ^ n)` equals `{two ^ k | k ≤ n}` (`[2^n] = {1, 2, ...,
2^n}`). -/
theorem subtreeSeg_two_pow (n : ℕ) : subtreeSeg ((two : FreeAddMagma Unit) ^ n) =
    (fun k : ℕ ↦ (two : FreeAddMagma Unit) ^ k) '' Set.Iic n := by
  induction n with
  | zero =>
    ext y; simp only [pow_zero, mem_subtreeSeg_iff, Set.mem_image, Set.mem_Iic,
      nonpos_iff_eq_zero, exists_eq_left]
    refine ⟨fun hy ↦ ?_, fun hy ↦ hy ▸ le_rfl⟩
    have hl := length_le_of_le hy; have hp := length_pos y; rw [length_one] at hl
    exact (length_eq_one_iff.mp (by omega)).symm
  | succ m ih =>
    ext y; simp only [mem_subtreeSeg_iff, Set.mem_image, Set.mem_Iic]
    rw [two_pow_succ_eq_add m, le_add_iff, or_self, ← mem_subtreeSeg_iff, ih]
    simp only [Set.mem_image, Set.mem_Iic]; refine ⟨?_, fun ⟨k, hk, hky⟩ ↦ ?_⟩
    · rintro (rfl | ⟨k, hk, rfl⟩)
      exacts [⟨m + 1, le_rfl, two_pow_succ_eq_add m⟩, ⟨k, Nat.le_succ_of_le hk, rfl⟩]
    · subst hky; rcases Nat.of_le_succ hk with hkm | rfl
      exacts [Or.inr ⟨k, hkm, rfl⟩, Or.inl (two_pow_succ_eq_add m).symm]
/-- The infinite dyadic tower `Set.range (fun k : ℕ ↦ (two : FreeAddMagma Unit) ^ k)` is an
additive closed set. -/
theorem isAddClosedSet_range_two_pow :
    AddMagma.IsAddClosedSet (Set.range (fun k : ℕ ↦ (two : FreeAddMagma Unit) ^ k)) := by
  rintro x y ⟨k, hk⟩; dsimp only at hk; rcases k with _ | m
  · rw [pow_zero] at hk; exact (one_ne_add x y hk).elim
  · rw [two_pow_succ_eq_add m] at hk; obtain ⟨rfl, rfl⟩ := add_inj.mp hk.symm
    exact ⟨⟨m, rfl⟩, ⟨m, rfl⟩⟩
/-- The infinite dyadic tower `Set.range (fun k : ℕ ↦ (two : FreeAddMagma Unit) ^ k)` is a slim
prime set. -/
theorem isSlimPrimeSet_range_two_pow :
    IsSlimPrimeSet (Set.range (fun k : ℕ ↦ (two : FreeAddMagma Unit) ^ k)) :=
  isSlimPrimeSet_iff_isChain.mpr ⟨isAddClosedSet_range_two_pow.isAddPrimeSet, fun q₁ _ q₂ _ _ ↦ by
    by_contra hnot; push Not at hnot; rw [AddPrimeSpectrum.le_iff, AddPrimeSpectrum.le_iff] at hnot
    obtain ⟨⟨x, hx₁, hx₂⟩, ⟨y, hy₂, hy₁⟩⟩ := Set.not_subset.mp hnot.1, Set.not_subset.mp hnot.2
    obtain ⟨i, rfl⟩ := q₁.2.1 hx₁; obtain ⟨j, rfl⟩ := q₂.2.1 hy₂
    exact (le_total i j).elim (fun hij ↦ hx₂ (two_pow_downward_of_isAddPrimeSet q₂.2.2 hij hy₂))
      (fun hji ↦ hy₁ (two_pow_downward_of_isAddPrimeSet q₁.2.2 hji hx₁))⟩
/-- Every dyadic subtree segment `subtreeSeg (two ^ n)` is both an additive closed set and a slim
prime set. -/
theorem isSlimPrimeSet_subtreeSeg_two_pow (n : ℕ) :
    IsSlimPrimeSet (subtreeSeg ((two : FreeAddMagma Unit) ^ n)) :=
  have hs : AddMagma.IsAddClosedSet (subtreeSeg ((two : FreeAddMagma Unit) ^ n)) :=
    isAddClosedSet_iff_isLowerSet.mpr (IsLowerSet.Iic _)
  isSlimPrimeSet_range_two_pow.of_subset hs.isAddPrimeSet <| by
    rw [subtreeSeg_two_pow]; rintro _ ⟨k, _, rfl⟩; exact ⟨k, rfl⟩
private theorem not_isSlimPrimeSet_of_pmAdd_two_pow_mem {s : Set (FreeAddMagma Unit)}
    (hs : AddMagma.IsAddClosedSet s) (hslim : IsSlimPrimeSet s) {k m : ℕ} (hkm : k < m)
    {b : Bool} (hm : (two : FreeAddMagma Unit) ^ m ∈ s) (hk : (two : FreeAddMagma Unit) ^ k ∈ s)
    (hz : pmAdd b (two ^ m) (two ^ k) ∈ s) : False := by
  have hlow := isAddClosedSet_iff_isLowerSet.mp hs
  have hc_seg : ∀ r : ℕ, AddMagma.IsAddClosedSet (subtreeSeg ((two : FreeAddMagma Unit) ^ r)) :=
    fun _ ↦ isAddClosedSet_iff_isLowerSet.mpr (IsLowerSet.Iic _)
  let q₁ : AddPrimeSpectrum s :=
    ⟨subtreeSeg (two ^ m), fun _ hy ↦ hlow hy hm, (hc_seg m).isAddPrimeSet⟩
  let q₂ : AddPrimeSpectrum s := ⟨insert (pmAdd b (two ^ m) (two ^ k)) (subtreeSeg (two ^ k)),
    Set.insert_subset hz (fun _ hy ↦ hlow hy hk),
    isAddPrimeSet_insert_pmAdd (hc_seg k).isAddPrimeSet ((mem_subtreeSeg_iff).mpr le_rfl) _ b⟩
  have hnot12 : ¬ q₁ ≤ q₂ := fun h ↦ by
    rcases h ((mem_subtreeSeg_iff).mpr le_rfl : (two : FreeAddMagma Unit) ^ m ∈ subtreeSeg _)
      with heq | hle
    · have hl := congrArg length heq; have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
      rw [length_pmAdd, length_pow, length_pow, length_two] at hl; omega
    · have hl := length_le_of_le hle; have hlt : 2 ^ k < 2 ^ m := Nat.pow_lt_pow_right
        (by omega : 1 < 2) hkm; rw [length_pow, length_pow, length_two] at hl; omega
  have hnot21 : ¬ q₂ ≤ q₁ := fun h ↦ by
    have hl := length_le_of_le (h (Set.mem_insert _ _) : pmAdd b (two ^ m) (two ^ k) ≤ two ^ m)
    have hpos : 0 < 2 ^ k := Nat.two_pow_pos k
    rw [length_pmAdd, length_pow, length_pow, length_two] at hl; omega
  exact (hslim.le_or_le q₁ q₂).elim hnot12 hnot21
private theorem subset_range_two_pow_of_isAddClosedSet_of_isSlimPrimeSet
    {s : Set (FreeAddMagma Unit)} (hs : AddMagma.IsAddClosedSet s) (hslim : IsSlimPrimeSet s) :
    s ⊆ Set.range (fun k : ℕ ↦ (two : FreeAddMagma Unit) ^ k) := by
  suffices ∀ (n : ℕ) (z : FreeAddMagma Unit), z.length = n → z ∈ s →
      z ∈ Set.range (fun k : ℕ ↦ (two : FreeAddMagma Unit) ^ k)
    from fun z hz ↦ this z.length z rfl hz
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro z hzn hzs; rcases eq_one_or_exists_add z with rfl | ⟨x, y, rfl⟩
    · exact ⟨0, pow_zero two⟩
    · obtain ⟨hxs, hys⟩ := hs hzs
      obtain ⟨i, rfl⟩ := ih x.length (hzn ▸ Nat.lt_add_of_pos_right (length_pos y)) x rfl hxs
      have hy_lt : y.length < n :=
        hzn ▸ Nat.lt_add_of_pos_left (length_pos ((two : FreeAddMagma Unit) ^ i))
      obtain ⟨j, rfl⟩ := ih y.length hy_lt y rfl hys
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact (not_isSlimPrimeSet_of_pmAdd_two_pow_mem hs hslim hij hys hxs (b := false) hzs).elim
      · exact ⟨i + 1, two_pow_succ_eq_add i⟩
      · exact (not_isSlimPrimeSet_of_pmAdd_two_pow_mem hs hslim hji hxs hys (b := true) hzs).elim
/-- Complete unconditional classification of slim closed sets in `FreeAddMagma Unit`: `s` is both
closed and slim if and only if `s = ∅`, `s = subtreeSeg (two ^ n)` for some `n : ℕ`, or
`s = Set.range (fun k : ℕ ↦ two ^ k)`. -/
theorem isAddClosedSet_and_isSlimPrimeSet_iff {s : Set (FreeAddMagma Unit)} :
    AddMagma.IsAddClosedSet s ∧ IsSlimPrimeSet s ↔
      s = ∅ ∨ (∃ n : ℕ, s = subtreeSeg ((two : FreeAddMagma Unit) ^ n)) ∨
        s = Set.range (fun k : ℕ ↦ (two : FreeAddMagma Unit) ^ k) := by
  refine ⟨fun ⟨hs, hslim⟩ ↦ ?_, ?_⟩
  · have hsub := subset_range_two_pow_of_isAddClosedSet_of_isSlimPrimeSet hs hslim
    let I : Set ℕ := {k : ℕ | (two : FreeAddMagma Unit) ^ k ∈ s}
    have hs_eq : s = (fun k : ℕ ↦ (two : FreeAddMagma Unit) ^ k) '' I :=
      Set.ext fun z ↦ ⟨fun hzs ↦ by obtain ⟨k, rfl⟩ := hsub hzs; exact ⟨k, hzs, rfl⟩,
        fun ⟨k, hk, hkz⟩ ↦ hkz ▸ hk⟩
    rcases I.eq_empty_or_nonempty with hI0 | hIne
    · exact Or.inl (by rw [hs_eq, hI0, Set.image_empty])
    · by_cases hbdd : BddAbove I
      · let n := sSup I; have hn_mem : n ∈ I := Nat.sSup_mem hIne hbdd
        have hI_eq : I = Set.Iic n := Set.ext fun k ↦ ⟨fun hk ↦ le_csSup hbdd hk,
          fun hkn ↦ two_pow_downward_of_isAddPrimeSet hs.isAddPrimeSet hkn hn_mem⟩
        exact Or.inr (Or.inl ⟨n, by rw [hs_eq, hI_eq, ← subtreeSeg_two_pow]⟩)
      · refine Or.inr (Or.inr (Set.Subset.antisymm hsub ?_)); rintro _ ⟨k, rfl⟩
        have hex : ∃ m ∈ I, k < m := by by_contra hall; push Not at hall; exact hbdd ⟨k, hall⟩
        obtain ⟨m, hmI, hkm⟩ := hex
        exact two_pow_downward_of_isAddPrimeSet hs.isAddPrimeSet hkm.le hmI
  · rintro (rfl | ⟨n, rfl⟩ | rfl)
    exacts [⟨AddMagma.isAddClosedSet_empty, isSlimPrimeSet_empty⟩,
      ⟨isAddClosedSet_iff_isLowerSet.mpr (IsLowerSet.Iic _), isSlimPrimeSet_subtreeSeg_two_pow n⟩,
      ⟨isAddClosedSet_range_two_pow, isSlimPrimeSet_range_two_pow⟩]
/-- A nonempty finite subset `s ⊆ FreeAddMagma Unit` is both closed and slim if and only if
`s = subtreeSeg (two ^ n)` for some `n : ℕ`. -/
theorem isAddClosedSet_and_isSlimPrimeSet_iff_exists_two_pow {s : Set (FreeAddMagma Unit)}
    (hne : s.Nonempty) (hfin : s.Finite) :
    AddMagma.IsAddClosedSet s ∧ IsSlimPrimeSet s ↔
      ∃ n : ℕ, s = subtreeSeg ((two : FreeAddMagma Unit) ^ n) := by
  rw [isAddClosedSet_and_isSlimPrimeSet_iff]; refine ⟨?_, fun h ↦ Or.inr (Or.inl h)⟩
  rintro (rfl | h | rfl)
  exacts [(Set.not_nonempty_empty hne).elim, h,
    ((Set.infinite_range_of_injective two_pow_injective) hfin).elim]
/-- Both `∅` and `Set.range (fun k : ℕ ↦ two ^ k)` are closed and slim subsets of
`FreeAddMagma Unit`, while neither equals `subtreeSeg (two ^ n)` for any `n : ℕ`. -/
theorem isAddClosedSet_and_isSlimPrimeSet_empty_and_range_two_pow :
    (AddMagma.IsAddClosedSet (∅ : Set (FreeAddMagma Unit)) ∧ IsSlimPrimeSet ∅ ∧
      ∀ n : ℕ, (∅ : Set (FreeAddMagma Unit)) ≠ subtreeSeg ((two : FreeAddMagma Unit) ^ n)) ∧
    (AddMagma.IsAddClosedSet (Set.range (fun k : ℕ ↦ (two : FreeAddMagma Unit) ^ k)) ∧
      IsSlimPrimeSet (Set.range (fun k : ℕ ↦ (two : FreeAddMagma Unit) ^ k)) ∧
      ∀ n : ℕ, Set.range (fun k : ℕ ↦ (two : FreeAddMagma Unit) ^ k) ≠
        subtreeSeg ((two : FreeAddMagma Unit) ^ n)) := by
  refine ⟨⟨AddMagma.isAddClosedSet_empty, isSlimPrimeSet_empty, fun n heq ↦ ?_⟩,
    ⟨isAddClosedSet_range_two_pow, isSlimPrimeSet_range_two_pow, fun n heq ↦ ?_⟩⟩
  · have hmem : (two : FreeAddMagma Unit) ^ n ∈ subtreeSeg (two ^ n) :=
      (mem_subtreeSeg_iff).mpr le_rfl
    rw [← heq] at hmem; exact hmem
  · exact (Set.infinite_range_of_injective two_pow_injective)
      (heq ▸ finite_subtreeSeg ((two : FreeAddMagma Unit) ^ n))
end SlimPrimeSets
end FreeAddMagma

end Papers.arxiv_2407_17692
