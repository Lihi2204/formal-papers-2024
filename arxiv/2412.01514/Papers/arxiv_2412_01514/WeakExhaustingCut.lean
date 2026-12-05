module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Hamann, Karl Heuer, "An End Degree
   for Digraphs", arXiv:2412.01514, https://arxiv.org/abs/2412.01514, DOI:
   https://doi.org/10.1002/jgt.70084. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.StarComb
public import Papers.arxiv_2412_01514.WeakExhaustingHelpers

/-!
# Inductive Cut Construction for Lemma `\label{lem:weakExh}`

Constructs the next finite separating cut `W ⊆ V \ (S ∪ U_curr)` of cardinality at most
`d⁻(ω)` along `d⁻(ω)` pairwise vertex-disjoint rays in `ω` avoiding `S`, as used in
Lemma `\label{lem:weakExh}` (`arXiv:2412.01514v2`, lines 768–778), via a vertex-splitting
residual digraph and the directed star-comb lemma (`Digraph.exists_outComb_or_subdividedOutStar`).
-/

public section

namespace Papers.arxiv_2412_01514

open Digraph Finset Function Relation Set

section WeakExhaustingCut
variable {V : Type*}

/-! ### Finite Arc-Balance and Disjoint-Family Helpers -/

private lemma finite_hit_of_pairwise_inter_sub {α β : Type*} {P : α → Set β} {K F : Set β}
    (hF : F.Finite) (hinter : Pairwise fun i j ↦ P i ∩ P j ⊆ K) :
    {i : α | (P i ∩ (F \ K)).Nonempty}.Finite := by
  have hsub : {i : α | (P i ∩ (F \ K)).Nonempty} ⊆ ⋃ b ∈ F \ K, {i : α | b ∈ P i} := by
    rintro i ⟨b, hbP, hbF⟩; exact Set.mem_iUnion₂.mpr ⟨b, hbF, hbP⟩
  refine (hF.sdiff.biUnion fun b hb ↦ Set.Subsingleton.finite fun i₁ h1 i₂ h2 ↦ ?_).subset hsub
  by_contra hne; exact hb.2 (hinter hne ⟨h1, h2⟩)

private def arcBalance {α : Type*} [DecidableEq α] (E : Finset (α × α)) (v : α) : ℤ :=
  ((E.filter fun e ↦ e.1 = v).card : ℤ) - ((E.filter fun e ↦ e.2 = v).card : ℤ)

private lemma arcBalance_union {α : Type*} [DecidableEq α] {E₁ E₂ : Finset (α × α)}
    (hdisj : Disjoint E₁ E₂) (v : α) :
    arcBalance (E₁ ∪ E₂) v = arcBalance E₁ v + arcBalance E₂ v := by
  have h1 := hdisj.mono (Finset.filter_subset (fun e : α × α ↦ e.1 = v) E₁)
    (Finset.filter_subset (fun e : α × α ↦ e.1 = v) E₂)
  have h2 := hdisj.mono (Finset.filter_subset (fun e : α × α ↦ e.2 = v) E₁)
    (Finset.filter_subset (fun e : α × α ↦ e.2 = v) E₂)
  simp only [arcBalance, Finset.filter_union, Finset.card_union_of_disjoint h1,
    Finset.card_union_of_disjoint h2, Nat.cast_add]; ring

private lemma arcBalance_biUnion {α ι : Type*} [DecidableEq α]
    (s : Finset ι) (F : ι → Finset (α × α))
    (hdisj : (s : Set ι).PairwiseDisjoint F) (v : α) :
    arcBalance (s.biUnion F) v = ∑ i ∈ s, arcBalance (F i) v := by
  classical
  induction s using Finset.induction with
  | empty => simp [arcBalance]
  | @insert a s ha ih =>
    have hda : Disjoint (F a) (s.biUnion F) := by
      rw [Finset.disjoint_biUnion_right]
      exact fun b hb ↦ hdisj (by simp) (by simp [hb]) (fun h ↦ ha (h ▸ hb))
    rw [Finset.biUnion_insert, arcBalance_union hda, Finset.sum_insert ha,
      ih (hdisj.subset (by simp))]

private def pathArcs {α : Type*} [DecidableEq α] {L : ℕ} (f : Fin (L + 1) → α) : Finset (α × α) :=
  Finset.univ.image fun i : Fin L ↦ (f i.castSucc, f i.succ)

private lemma pathArcs_balance {α : Type*} [DecidableEq α] {L : ℕ} {f : Fin (L + 1) → α}
    (hf : Function.Injective f) (v : α) :
    arcBalance (pathArcs f) v =
      (if v = f 0 then (1 : ℤ) else 0) - (if v = f (Fin.last L) then 1 else 0) := by
  have hg_inj : Function.Injective (fun i : Fin L ↦ (f i.castSucc, f i.succ)) :=
    fun _ _ hij ↦ Fin.castSucc_injective L (hf (Prod.mk.inj hij).1)
  have hcard : ∀ (p : α × α → α) (g : Fin L → Fin (L + 1)),
      (∀ i, p (f i.castSucc, f i.succ) = f (g i)) → Function.Injective g →
      ((pathArcs f).filter fun e ↦ p e = v).card = if ∃ i : Fin L, f (g i) = v then 1 else 0 := by
    intro p g hpg hg
    rw [pathArcs, Finset.filter_image, Finset.card_image_of_injective _ hg_inj]
    simp only [hpg]
    split_ifs with hex
    · rcases hex with ⟨i, hi⟩
      rw [show (Finset.univ.filter fun j : Fin L ↦ f (g j) = v) = {i} by
        ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ hg (hf (h.trans hi.symm)), fun h ↦ h ▸ hi⟩, Finset.card_singleton]
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; exact fun j _ h ↦ hex ⟨j, h⟩
  rw [arcBalance, hcard Prod.fst Fin.castSucc (fun _ ↦ rfl) (Fin.castSucc_injective L),
    hcard Prod.snd Fin.succ (fun _ ↦ rfl) (Fin.succ_injective L)]
  by_cases hmem : ∃ j : Fin (L + 1), f j = v
  · rcases hmem with ⟨j, rfl⟩
    have h1 : (∃ i : Fin L, f i.castSucc = f j) ↔ f j ≠ f (Fin.last L) := by
      refine ⟨fun ⟨i, hi⟩ h ↦ ?_, fun hne ↦ ?_⟩
      · have hv := congrArg Fin.val (hf (hi.trans h)); dsimp [Fin.last] at hv; omega
      · exact ⟨⟨j.1, lt_of_le_of_ne (Nat.lt_succ_iff.mp j.2)
          (fun h ↦ hne (congrArg f (Fin.ext h)))⟩, rfl⟩
    have h2 : (∃ i : Fin L, f i.succ = f j) ↔ f j ≠ f 0 := by
      refine ⟨fun ⟨i, hi⟩ h ↦ ?_, fun hne ↦ ?_⟩
      · have hv := congrArg Fin.val (hf (hi.trans h)); dsimp at hv; omega
      · have hpos : 0 < j.1 := Nat.pos_of_ne_zero fun h ↦ hne (congrArg f (Fin.ext h))
        exact ⟨⟨j.1 - 1, by omega⟩, congrArg f (Fin.ext (by dsimp; omega))⟩
    simp only [h1, h2, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ne_eq]
    split_ifs <;> norm_num
  · have h1 : ¬∃ i : Fin L, f i.castSucc = v := fun ⟨i, hi⟩ ↦ hmem ⟨i.castSucc, hi⟩
    have h2 : ¬∃ i : Fin L, f i.succ = v := fun ⟨i, hi⟩ ↦ hmem ⟨i.succ, hi⟩
    have h0 : v ≠ f 0 := fun h ↦ hmem ⟨0, h.symm⟩
    have hl : v ≠ f (Fin.last L) := fun h ↦ hmem ⟨Fin.last L, h.symm⟩
    simp [h1, h2, h0, hl]

private lemma exists_reachable_of_arc_balance {α : Type*} [DecidableEq α]
    {E_R E_P : Finset (α × α)} {S_fin : Finset α} {T_set : Set α}
    (hno_rev : ∀ e ∈ E_P, e.swap ∉ E_R)
    (hbal_R : ∀ v : α, v ∉ T_set → arcBalance E_R v = if v ∈ S_fin then 1 else 0)
    (hbal_P_out : ∀ v : α, v ∉ S_fin → v ∉ T_set → arcBalance E_P v = 0)
    (hbal_P_S : (∑ v ∈ S_fin, arcBalance E_P v) = (S_fin.card : ℤ) + 1)
    (hdisj_ST : ∀ v ∈ S_fin, v ∉ T_set) :
    ∃ s ∈ S_fin, ∃ z ∈ T_set,
      ReflTransGen (fun u v ↦ (u, v) ∈ E_P \ E_R ∨ (v, u) ∈ E_R \ E_P) s z := by
  classical
  let E_diff : Finset (α × α) := (E_P \ E_R) ∪ (E_R \ E_P).image Prod.swap
  have hdisj_diff : Disjoint (E_P \ E_R) ((E_R \ E_P).image Prod.swap) :=
    Finset.disjoint_left.mpr fun e he1 he2 ↦ by
      rcases Finset.mem_image.mp he2 with ⟨e', he', rfl⟩
      exact hno_rev e'.swap (Finset.mem_sdiff.mp he1).1 (by simpa using (Finset.mem_sdiff.mp he').1)
  have hbal_diff : ∀ v, arcBalance E_diff v = arcBalance E_P v - arcBalance E_R v := fun v ↦ by
    have hsw : arcBalance ((E_R \ E_P).image Prod.swap) v = -arcBalance (E_R \ E_P) v := by
      simp only [arcBalance, Finset.filter_image,
        Finset.card_image_of_injective _ Prod.swap_injective]; exact by
        change (((E_R \ E_P).filter fun e ↦ e.2 = v).card : ℤ) -
          (((E_R \ E_P).filter fun e ↦ e.1 = v).card : ℤ) = _; ring
    have hA := arcBalance_union (Finset.disjoint_sdiff_inter E_P E_R) v
    have hB := arcBalance_union (Finset.disjoint_sdiff_inter E_R E_P) v
    rw [Finset.sdiff_union_inter] at hA hB
    rw [Finset.inter_comm] at hB
    rw [arcBalance_union hdisj_diff, hsw]; linarith
  let V_fin : Finset α := S_fin ∪ E_diff.image Prod.fst ∪ E_diff.image Prod.snd
  let Reach : Finset α :=
    V_fin.filter fun y ↦ ∃ s ∈ S_fin, ReflTransGen (fun u v ↦ (u, v) ∈ E_diff) s y
  have hS_sub : S_fin ⊆ Reach := fun s hs ↦ Finset.mem_filter.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hs), s, hs, .refl⟩
  have hclosed : ∀ e ∈ E_diff, e.1 ∈ Reach → e.2 ∈ Reach := fun e he h1 ↦ by
    rcases (Finset.mem_filter.mp h1).2 with ⟨s, hs, hrt⟩
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ he), s, hs, hrt.tail he⟩
  have hsum_card : ∀ (π : α × α → α),
      ∑ v ∈ Reach, (E_diff.filter fun e ↦ π e = v).card =
        (E_diff.filter fun e ↦ π e ∈ Reach).card := fun π ↦ by
    simp_rw [Finset.card_filter]; rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ ↦ by simp only [Finset.sum_ite_eq]
  have hsum_le : ∑ v ∈ Reach, arcBalance E_diff v ≤ 0 := by
    simp only [arcBalance, Finset.sum_sub_distrib, ← Nat.cast_sum, hsum_card]
    have hle : (E_diff.filter fun e ↦ e.1 ∈ Reach).card ≤
        (E_diff.filter fun e ↦ e.2 ∈ Reach).card :=
      Finset.card_le_card fun e he ↦ by
        rcases Finset.mem_filter.mp he with ⟨heE, he1⟩
        exact Finset.mem_filter.mpr ⟨heE, hclosed e heE he1⟩
    linarith [Nat.cast_le (α := ℤ).mpr hle]
  have hex_hit : ∃ z ∈ Reach, z ∈ T_set := by
    by_contra hno; push Not at hno
    have hzero : ∀ v ∈ Reach, v ∉ S_fin → arcBalance E_diff v = 0 := fun v hv hvS ↦ by
      rw [hbal_diff, hbal_P_out v hvS (hno v hv), hbal_R v (hno v hv)]
      simp [hvS]
    have hsum_eq : ∑ v ∈ Reach, arcBalance E_diff v = ∑ v ∈ S_fin, arcBalance E_diff v :=
      (Finset.sum_subset hS_sub hzero).symm
    have hR_S : ∑ v ∈ S_fin, arcBalance E_R v = (S_fin.card : ℤ) := by
      calc ∑ v ∈ S_fin, arcBalance E_R v
          = ∑ _v ∈ S_fin, (1 : ℤ) := Finset.sum_congr rfl fun v hv ↦ by
              rw [hbal_R v (hdisj_ST v hv)]; simp [hv]
        _ = (S_fin.card : ℤ) := by simp
    have hsum_S : ∑ v ∈ S_fin, arcBalance E_diff v = 1 := by
      simp_rw [hbal_diff]; rw [Finset.sum_sub_distrib, hbal_P_S, hR_S]; ring
    linarith
  rcases hex_hit with ⟨z, hzR, hzT⟩
  rcases (Finset.mem_filter.mp hzR).2 with ⟨s, hs, hrt⟩
  refine ⟨s, hs, z, hzT, reflTransGen_mono_rel (fun u v huv ↦ ?_) hrt⟩
  rcases Finset.mem_union.mp huv with h1 | h2
  · exact Or.inl h1
  · rcases Finset.mem_image.mp h2 with ⟨⟨a, b⟩, he, hsw⟩
    have hba := Prod.mk.inj hsw; exact Or.inr (hba.1 ▸ hba.2 ▸ he)

/-! ### Vertex-Splitting and Residual Digraphs -/

private abbrev SplitVert {D_del : Digraph V} {d : ℕ} (r' : Fin d → ParamRay D_del) :=
  {x : V × Bool // ¬(x.1 ∈ Set.range (fun a : Fin d ↦ r' a 0) ∧ x.2 = false)}

private def splitDigraph (D_del : Digraph V) {d : ℕ} (r' : Fin d → ParamRay D_del) :
    Digraph (SplitVert r') where
  Adj x y :=
    (x.1.2 = false ∧ y.1.2 = true ∧ x.1.1 = y.1.1) ∨
    (x.1.2 = true ∧ y.1.2 = false ∧ x.1.1 ≠ y.1.1 ∧ D_del.Adj x.1.1 y.1.1)

private def rayArc {D_del : Digraph V} {d : ℕ} (r' : Fin d → ParamRay D_del)
    (x y : SplitVert r') : Prop :=
  (∃ (a : Fin d) (j : ℕ), x.1 = (r' a j, true) ∧ y.1 = (r' a (j + 1), false)) ∨
  (∃ (a : Fin d) (j : ℕ), x.1 = (r' a (j + 1), false) ∧ y.1 = (r' a (j + 1), true))

private def resDigraph (D_del : Digraph V) {d : ℕ} (r' : Fin d → ParamRay D_del) :
    Digraph (SplitVert r') where
  Adj x y := ((splitDigraph D_del r').Adj x y ∧ ¬rayArc r' x y) ∨ rayArc r' y x

private lemma rayArc_sub_split {D_del : Digraph V} {d : ℕ} {r' : Fin d → ParamRay D_del}
    {x y : SplitVert r'} (h : rayArc r' x y) : (splitDigraph D_del r').Adj x y := by
  rcases h with ⟨a, j, hx, hy⟩ | ⟨a, j, hx, hy⟩
  · right
    refine ⟨congrArg Prod.snd hx, congrArg Prod.snd hy, fun heq ↦ ?_,
      (congrArg Prod.fst hx) ▸ (congrArg Prod.fst hy) ▸ (r' a).adj' j⟩
    exact Nat.ne_of_lt (Nat.lt_succ_self j)
      ((r' a).injective' ((congrArg Prod.fst hx).symm.trans (heq.trans (congrArg Prod.fst hy))))
  · exact Or.inl ⟨congrArg Prod.snd hx, congrArg Prod.snd hy,
      (congrArg Prod.fst hx).trans (congrArg Prod.fst hy).symm⟩

private lemma split_not_rayArc_rev {D_del : Digraph V} {d : ℕ} {r' : Fin d → ParamRay D_del}
    {x y : SplitVert r'} (h : (splitDigraph D_del r').Adj x y) : ¬rayArc r' y x := by
  rintro (⟨a, j, hy, hx⟩ | ⟨a, j, hy, hx⟩)
  · rcases h with ⟨_, _, heq⟩ | ⟨hx2, _, _, _⟩
    · exact Nat.ne_of_lt (Nat.lt_succ_self j) ((r' a).injective'
        ((congrArg Prod.fst hy).symm.trans (heq.symm.trans (congrArg Prod.fst hx))))
    · exact Bool.noConfusion ((congrArg Prod.snd hx).symm.trans hx2)
  · rcases h with ⟨_, hy2, _⟩ | ⟨_, _, hne, _⟩
    · exact Bool.noConfusion ((congrArg Prod.snd hy).symm.trans hy2)
    · exact hne ((congrArg Prod.fst hx).trans (congrArg Prod.fst hy).symm)

private lemma res_not_of_rayArc {D_del : Digraph V} {d : ℕ} {r' : Fin d → ParamRay D_del}
    {x y : SplitVert r'} (h : rayArc r' x y) : ¬(resDigraph D_del r').Adj x y := by
  rintro (⟨_, hnr⟩ | hrev)
  · exact hnr h
  · exact split_not_rayArc_rev (rayArc_sub_split h) hrev

private lemma rayArc_mem_union {D_del : Digraph V} {d : ℕ} {r' : Fin d → ParamRay D_del}
    {x y : SplitVert r'} (h : rayArc r' x y) :
    x.1.1 ∈ (⋃ a : Fin d, (r' a).toSubgraph.verts) ∧
      y.1.1 ∈ (⋃ a : Fin d, (r' a).toSubgraph.verts) := by
  rcases h with ⟨a, j, hx, hy⟩ | ⟨a, j, hx, hy⟩
  · exact ⟨Set.mem_iUnion.mpr ⟨a, j, (congrArg Prod.fst hx).symm⟩,
      Set.mem_iUnion.mpr ⟨a, j + 1, (congrArg Prod.fst hy).symm⟩⟩
  · exact ⟨Set.mem_iUnion.mpr ⟨a, j + 1, (congrArg Prod.fst hx).symm⟩,
      Set.mem_iUnion.mpr ⟨a, j + 1, (congrArg Prod.fst hy).symm⟩⟩

private lemma split_not_in_src {D_del : Digraph V} {d : ℕ} {r' : Fin d → ParamRay D_del}
    {u y : SplitVert r'} (hy : y.1.1 ∈ Set.range (fun a : Fin d ↦ r' a 0)) :
    ¬(splitDigraph D_del r').Adj u y := by
  rintro (⟨hu2, _, huy⟩ | ⟨_, hy2, _, _⟩)
  · exact u.2 ⟨huy ▸ hy, hu2⟩
  · exact y.2 ⟨hy, hy2⟩

private lemma split_walk_to_reachableAvoiding {D : Digraph V} {S : Set V}
    {d : ℕ} {r' : Fin d → ParamRay (Subgraph.deleteVertices D S).spanningCoe}
    {F : Set V} {L : ℕ} (f : Fin (L + 1) → SplitVert r')
    (hadj : ∀ i : Fin L, (splitDigraph (Subgraph.deleteVertices D S).spanningCoe r').Adj
      (f i.castSucc) (f i.succ))
    (havoid : ∀ i : Fin (L + 1), (f i).1.1 ∉ F) :
    TauCeti.ReachableAvoiding D.AdjHom F (f 0).1.1 (f (Fin.last L)).1.1 := by
  have hall : ∀ (n : ℕ) (hn : n < L + 1),
      TauCeti.ReachableAvoiding D.AdjHom F (f 0).1.1 (f ⟨n, hn⟩).1.1 := by
    intro n; induction n with
    | zero => intro _; exact TauCeti.ReachableAvoiding.refl (havoid 0)
    | succ s ih =>
      intro hs; have hprev := ih (by omega)
      rcases hadj ⟨s, by omega⟩ with ⟨_, _, heq⟩ | ⟨_, _, _, hdel⟩
      · exact heq ▸ hprev
      · exact hprev.tail ⟨hdel.2.2⟩ (havoid ⟨s + 1, hs⟩)
  exact hall L (Nat.lt_succ_self L)

/-! ### Case B Core: Extracting `d + 1` Disjoint Rays from a Residual Spine -/

private lemma extract_disjoint_rays_from_spine {D_del : Digraph V} {d : ℕ}
    {r' : Fin d → ParamRay D_del}
    (hr'_inj : ∀ a b i j, r' a i = r' b j → a = b ∧ i = j)
    (a₀ : Fin d)
    (A : ParamRay (resDigraph D_del r'))
    (hA0 : A 0 = ⟨(r' a₀ 0, true), by simp⟩) :
    ∃ (R : Option (Fin d) → ParamRay D_del)
      (R_split : Option (Fin d) → ParamRay (splitDigraph D_del r')),
      (∀ b n, R b n = (R_split b (2 * n)).1.1) ∧
      (∀ b n, R b n = (R_split b (2 * n + 1)).1.1) ∧
      (∀ b, D_del.Adj (r' (b.getD a₀) 0) (R b 0)) ∧
      (Pairwise fun b₁ b₂ ↦ (R b₁).toSubgraph.VertexDisjoint (R b₂).toSubgraph) ∧
      (∀ b n, (R_split b n).1.1 ∉ (⋃ a : Fin d, (r' a).toSubgraph.verts) →
        A.toSubgraph.Adj (R_split b n) (R_split b (n + 1))) := by
  classical
  let D_split := splitDigraph D_del r'
  let D_res := resDigraph D_del r'
  let U_set : Set V := Set.range (fun a : Fin d ↦ r' a 0)
  let U_r' : Set V := ⋃ a : Fin d, (r' a).toSubgraph.verts
  let srcOf : Fin d → SplitVert r' := fun a ↦ ⟨(r' a 0, true), by simp⟩
  let s₀ : SplitVert r' := srcOf a₀
  have hr'_pos_notU : ∀ (a : Fin d) (j : ℕ), r' a (j + 1) ∉ U_set := fun a j ⟨b, hb⟩ ↦ by
    have := (hr'_inj b a 0 (j + 1) hb).2; omega
  let H_adj (x y : SplitVert r') : Prop :=
    (rayArc r' x y ∧ ¬A.toSubgraph.Adj y x) ∨ (¬rayArc r' y x ∧ A.toSubgraph.Adj x y)
  have hH_sub_split : ∀ {x y}, H_adj x y → D_split.Adj x y := by
    rintro x y (⟨hr, _⟩ | ⟨hnr, ⟨n, rfl, rfl⟩⟩)
    · exact rayArc_sub_split hr
    · exact (A.adj' n).elim (fun h ↦ h.1) (fun h ↦ (hnr h).elim)
  have hray_out_uniq : ∀ {x y₁ y₂}, rayArc r' x y₁ → rayArc r' x y₂ → y₁ = y₂ := by
    rintro x y₁ y₂ (⟨a₁, j₁, hx1, hy1⟩ | ⟨a₁, j₁, hx1, hy1⟩)
      (⟨a₂, j₂, hx2, hy2⟩ | ⟨a₂, j₂, hx2, hy2⟩)
    · rcases hr'_inj _ _ _ _ ((congrArg Prod.fst hx1).symm.trans (congrArg Prod.fst hx2)) with
        ⟨rfl, rfl⟩; exact Subtype.ext (hy1.trans hy2.symm)
    · exact Bool.noConfusion ((congrArg Prod.snd hx2).symm.trans (congrArg Prod.snd hx1))
    · exact Bool.noConfusion ((congrArg Prod.snd hx1).symm.trans (congrArg Prod.snd hx2))
    · rcases hr'_inj _ _ _ _ ((congrArg Prod.fst hx1).symm.trans (congrArg Prod.fst hx2)) with
        ⟨rfl, hj⟩
      have hj_eq : j₁ = j₂ := by omega
      subst hj_eq; exact Subtype.ext (hy1.trans hy2.symm)
  have hray_in_uniq : ∀ {u₁ u₂ x}, rayArc r' u₁ x → rayArc r' u₂ x → u₁ = u₂ := by
    rintro u₁ u₂ x (⟨a₁, j₁, hu1, hx1⟩ | ⟨a₁, j₁, hu1, hx1⟩)
      (⟨a₂, j₂, hu2, hx2⟩ | ⟨a₂, j₂, hu2, hx2⟩)
    · rcases hr'_inj _ _ _ _ ((congrArg Prod.fst hx1).symm.trans (congrArg Prod.fst hx2)) with
        ⟨rfl, hj⟩
      have hj_eq : j₁ = j₂ := by omega
      subst hj_eq; exact Subtype.ext (hu1.trans hu2.symm)
    · exact Bool.noConfusion ((congrArg Prod.snd hx1).symm.trans (congrArg Prod.snd hx2))
    · exact Bool.noConfusion ((congrArg Prod.snd hx2).symm.trans (congrArg Prod.snd hx1))
    · rcases hr'_inj _ _ _ _ ((congrArg Prod.fst hx1).symm.trans (congrArg Prod.fst hx2)) with
        ⟨rfl, hj⟩
      have hj_eq : j₁ = j₂ := by omega
      subst hj_eq; exact Subtype.ext (hu1.trans hu2.symm)
  have hA_out_uniq : ∀ {x y₁ y₂}, A.toSubgraph.Adj x y₁ → A.toSubgraph.Adj x y₂ → y₁ = y₂ := by
    rintro _ _ _ ⟨n₁, rfl, rfl⟩ ⟨n₂, hn, rfl⟩; rw [A.injective' hn]
  have hA_in_uniq : ∀ {u₁ u₂ x}, A.toSubgraph.Adj u₁ x → A.toSubgraph.Adj u₂ x → u₁ = u₂ := by
    rintro _ _ _ ⟨n₁, rfl, h1⟩ ⟨n₂, rfl, h2⟩
    have : n₁ + 1 = n₂ + 1 := A.injective' (h1.trans h2.symm)
    have hn_eq : n₁ = n₂ := by omega
    subst hn_eq; rfl
  have hdeg_nonSrc : ∀ x : SplitVert r', x.1.1 ∉ U_set →
      (∀ u₁ u₂, H_adj u₁ x → H_adj u₂ x → u₁ = u₂) ∧
      ((∃ u, H_adj u x) → ∃! y, H_adj x y) := by
    intro x hx_notU
    by_cases hxU : x.1.1 ∈ U_r'
    · rcases Set.mem_iUnion.mp hxU with ⟨a, j0, hj0⟩
      obtain ⟨j, rfl⟩ : ∃ j, j0 = j + 1 := by
        cases j0 with | zero => exact (hx_notU ⟨a, hj0⟩).elim | succ j => exact ⟨j, rfl⟩
      have hrin_rout : ∃ rin rout : SplitVert r', rayArc r' rin x ∧ rayArc r' x rout ∧
          (x.1.2 = false → ∀ y, D_split.Adj x y → y = rout) ∧
          (x.1.2 = true → ∀ u, D_split.Adj u x → u = rin) := by
        cases hxb : x.1.2 with
        | false =>
          refine ⟨⟨(r' a j, true), by simp⟩, ⟨(r' a (j + 1), true), by simp⟩,
            Or.inl ⟨a, j, rfl, Prod.ext hj0.symm hxb⟩, Or.inr ⟨a, j, Prod.ext hj0.symm hxb, rfl⟩,
            fun _ y hy ↦ ?_, fun h ↦ Bool.noConfusion h⟩
          rcases hy with ⟨_, hy2, hxy⟩ | ⟨hx2, _, _, _⟩
          · exact Subtype.ext (Prod.ext (hxy.symm.trans hj0.symm) hy2)
          · exact Bool.noConfusion (hxb.symm.trans hx2)
        | true =>
          refine ⟨⟨(r' a (j + 1), false), fun h ↦ hr'_pos_notU a j h.1⟩,
            ⟨(r' a (j + 2), false), fun h ↦ hr'_pos_notU a (j + 1) h.1⟩,
            Or.inr ⟨a, j, rfl, Prod.ext hj0.symm hxb⟩, Or.inl ⟨a, j +
              1, Prod.ext hj0.symm hxb, rfl⟩,
            fun h ↦ Bool.noConfusion h, fun _ u hu ↦ ?_⟩
          rcases hu with ⟨hu2, _, hux⟩ | ⟨_, hx2, _, _⟩
          · exact Subtype.ext (Prod.ext (hux.trans hj0.symm) hu2)
          · exact Bool.noConfusion (hx2.symm.trans hxb)
      rcases hrin_rout with ⟨rin, rout, hrin, hrout, hfalse_out, htrue_in⟩
      by_cases hxA : ∃ n : ℕ, A n = x
      · rcases hxA with ⟨n, hn⟩
        obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := by
          cases n with
          | zero => exact (hx_notU ⟨a₀, (congrArg (fun z : SplitVert r' ↦ z.1.1)
              (hn.symm.trans hA0)).symm⟩).elim
          | succ m => exact ⟨m, rfl⟩
        have hAi : A.toSubgraph.Adj (A m) x := ⟨m, rfl, hn⟩
        have hAo : A.toSubgraph.Adj x (A (m + 2)) := ⟨m + 1, hn, rfl⟩
        cases hxb : x.1.2 with
        | false =>
          have hAo_rin : A (m + 2) = rin := (hn ▸ A.adj' (m + 1)).elim
            (fun ⟨hsp, hnr⟩ ↦ (hnr (hfalse_out hxb _ hsp ▸ hrout)).elim)
            (fun hrev ↦ hray_in_uniq hrev hrin)
          have hIn : ∀ u, H_adj u x ↔ u = A m ∧ A m ≠ rout := fun u ↦
            ⟨fun h ↦ h.elim (fun ⟨hr, hnA⟩ ↦ (hnA (hray_in_uniq hr hrin ▸ hAo_rin ▸ hAo)).elim)
              (fun ⟨hnr, hAu⟩ ↦ have hu := hA_in_uniq hAu hAi; ⟨hu, fun h ↦ hnr (hu ▸ h ▸ hrout)⟩),
             by rintro ⟨rfl, hne⟩; exact Or.inr ⟨fun hr ↦ hne (hray_out_uniq hr hrout), hAi⟩⟩
          have hOut : ∀ y, H_adj x y ↔ y = rout ∧ A m ≠ rout := fun y ↦
            ⟨fun h ↦ h.elim (fun ⟨hr, hnA⟩ ↦ have hy := hray_out_uniq hr hrout
                ⟨hy, fun h ↦ hnA (hy ▸ h ▸ hAi)⟩)
              (fun ⟨hnr, hAy⟩ ↦ (hnr (hA_out_uniq hAy hAo ▸ hAo_rin ▸ hrin)).elim),
             by rintro ⟨rfl, hne⟩; exact Or.inl ⟨hrout, fun hA ↦ hne (hA_in_uniq hA hAi).symm⟩⟩
          exact ⟨fun u₁ u₂ h1 h2 ↦ ((hIn u₁).mp h1).1.trans ((hIn u₂).mp h2).1.symm,
            fun ⟨u, hu⟩ ↦ ⟨rout, (hOut rout).mpr ⟨rfl, ((hIn u).mp hu).2⟩,
              fun y hy ↦ ((hOut y).mp hy).1⟩⟩
        | true =>
          have hAi_rout : A m = rout := (hn ▸ A.adj' m).elim
            (fun ⟨hsp, hnr⟩ ↦ (hnr (htrue_in hxb _ hsp ▸ hrin)).elim)
            (fun hrev ↦ hray_out_uniq hrev hrout)
          have hIn : ∀ u, H_adj u x ↔ u = rin ∧ A (m + 2) ≠ rin := fun u ↦
            ⟨fun h ↦ h.elim (fun ⟨hr, hnA⟩ ↦ have hu := hray_in_uniq hr hrin
                ⟨hu, fun h ↦ hnA (hu ▸ h ▸ hAo)⟩)
              (fun ⟨hnr, hAu⟩ ↦ (hnr (hA_in_uniq hAu hAi ▸ hAi_rout ▸ hrout)).elim),
             by rintro ⟨rfl, hne⟩; exact Or.inl ⟨hrin, fun hA ↦ hne (hA_out_uniq hA hAo).symm⟩⟩
          have hOut : ∀ y, H_adj x y ↔ y = A (m + 2) ∧ A (m + 2) ≠ rin := fun y ↦
            ⟨fun h ↦ h.elim (fun ⟨hr, hnA⟩ ↦ (hnA (hray_out_uniq hr hrout ▸ hAi_rout ▸ hAi)).elim)
              (fun ⟨hnr, hAy⟩ ↦ have hy := hA_out_uniq hAy hAo; ⟨hy, fun h ↦ hnr (hy ▸ h ▸ hrin)⟩),
             by rintro ⟨rfl, hne⟩; exact Or.inr ⟨fun hr ↦ hne (hray_in_uniq hr hrin), hAo⟩⟩
          exact ⟨fun u₁ u₂ h1 h2 ↦ ((hIn u₁).mp h1).1.trans ((hIn u₂).mp h2).1.symm,
            fun ⟨u, hu⟩ ↦ ⟨A (m + 2), (hOut _).mpr ⟨rfl, ((hIn u).mp hu).2⟩,
              fun y hy ↦ ((hOut y).mp hy).1⟩⟩
      · have hnoAi : ∀ u, ¬A.toSubgraph.Adj u x := fun u ⟨n, _, hn⟩ ↦ hxA ⟨n + 1, hn⟩
        have hnoAo : ∀ y, ¬A.toSubgraph.Adj x y := fun y ⟨n, hn, _⟩ ↦ hxA ⟨n, hn⟩
        exact ⟨fun _ _ h1 h2 ↦ h1.elim (fun ⟨hr1, _⟩ ↦ h2.elim (fun ⟨hr2, _⟩ ↦ hray_in_uniq hr1 hr2)
            (fun ⟨_, hA⟩ ↦ (hnoAi _ hA).elim)) (fun ⟨_, hA⟩ ↦ (hnoAi _ hA).elim),
          fun _ ↦ ⟨rout, Or.inl ⟨hrout, hnoAi rout⟩, fun _ hy ↦
            hy.elim (fun ⟨hr, _⟩ ↦ hray_out_uniq hr hrout) (fun ⟨_, hA⟩ ↦ (hnoAo _ hA).elim)⟩⟩
    · have hnoRi : ∀ u, ¬rayArc r' u x := fun _ hr ↦ hxU (rayArc_mem_union hr).2
      have hnoRo : ∀ y, ¬rayArc r' x y := fun _ hr ↦ hxU (rayArc_mem_union hr).1
      exact ⟨fun _ _ h1 h2 ↦ h1.elim (fun ⟨hr, _⟩ ↦ (hnoRi _ hr).elim)
          (fun ⟨_, hA1⟩ ↦ h2.elim (fun ⟨hr, _⟩ ↦ (hnoRi _ hr).elim) (fun ⟨_,
            hA2⟩ ↦ hA_in_uniq hA1 hA2)),
        fun ⟨_, hu⟩ ↦ hu.elim (fun ⟨hr, _⟩ ↦ (hnoRi _ hr).elim)
          (fun ⟨_, ⟨n, _, hn⟩⟩ ↦ ⟨A (n + 2), Or.inr ⟨hnoRi _, ⟨n + 1, hn, rfl⟩⟩, fun _ hy ↦
            hy.elim (fun ⟨hr, _⟩ ↦ (hnoRo _ hr).elim) (fun ⟨_, hAy⟩ ↦ hA_out_uniq hAy ⟨n +
              1, hn, rfl⟩)⟩)⟩
  -- Starting vertices for `Option (Fin d)`
  let r1₀ : SplitVert r' := ⟨(r' a₀ 1, false), fun h ↦ hr'_pos_notU a₀ 0 h.1⟩
  have hA1_ne_r1₀ : A 1 ≠ r1₀ := fun heq ↦ by
    have hR : rayArc r' s₀ (A 1) := heq ▸ Or.inl ⟨a₀, 0, rfl, rfl⟩
    have hadj : D_res.Adj s₀ (A 1) := by dsimp [s₀, srcOf]; rw [← hA0]; exact A.adj' 0
    exact res_not_of_rayArc hR hadj
  have hex_src_out : ∀ a : Fin d, ∃ w : SplitVert r', H_adj (srcOf a) w ∧ (a = a₀ → w = r1₀) := by
    intro a; by_cases ha : a = a₀
    · subst ha
      refine ⟨r1₀, Or.inl ⟨Or.inl ⟨a, 0, rfl, rfl⟩, fun ⟨n, _, hn⟩ ↦
        Nat.succ_ne_zero n (A.injective' (hn.trans hA0.symm))⟩, fun _ ↦ rfl⟩
    · by_cases hA : ∃ n : ℕ, A n = srcOf a
      · rcases hA with ⟨n, hn⟩
        exact ⟨A (n + 1), Or.inr ⟨fun hr ↦ split_not_in_src ⟨a, rfl⟩ (rayArc_sub_split hr),
          ⟨n, hn, rfl⟩⟩, fun h ↦ (ha h).elim⟩
      · exact ⟨⟨(r' a 1, false), fun h ↦ hr'_pos_notU a 0 h.1⟩,
          Or.inl ⟨Or.inl ⟨a, 0, rfl, rfl⟩, fun ⟨n, _, hn⟩ ↦ hA ⟨n + 1, hn⟩⟩, fun h ↦ (ha h).elim⟩
  choose wOf hwOf_adj hwOf_a₀ using hex_src_out
  let start : Option (Fin d) → SplitVert r' | none => A 1 | some a => wOf a
  have hstart_adj : ∀ b : Option (Fin d), H_adj (srcOf (b.getD a₀)) (start b) := fun b ↦ by
    cases b with
    | none => exact Or.inr ⟨fun hr ↦ split_not_in_src ⟨a₀, rfl⟩ (rayArc_sub_split hr), ⟨0, hA0,
      rfl⟩⟩
    | some a => exact hwOf_adj a
  have hstart_false : ∀ b, (start b).1.2 = false := fun b ↦
    (hH_sub_split (hstart_adj b)).elim (fun h ↦ Bool.noConfusion h.1) (fun h ↦ h.2.1)
  have hstart_notU : ∀ b, (start b).1.1 ∉ U_set := fun b hm ↦ (start b).2 ⟨hm, hstart_false b⟩
  have hstart_inj : Function.Injective start := fun b₁ b₂ heq ↦ by
    by_cases hp : b₁.getD a₀ = b₂.getD a₀
    · cases b₁ with
      | none => cases b₂ with
        | none => rfl
        | some a₂ => dsimp [Option.getD] at hp; subst hp
                     exact (hA1_ne_r1₀ (heq.trans (hwOf_a₀ a₀ rfl))).elim
      | some a₁ => cases b₂ with
        | none => dsimp [Option.getD] at hp; subst hp
                  exact (hA1_ne_r1₀ (heq.symm.trans (hwOf_a₀ a₁ rfl))).elim
        | some a₂ => dsimp [Option.getD] at hp; exact congrArg some hp
    · have hs := (hdeg_nonSrc (start b₁) (hstart_notU b₁)).1 _ _ (hstart_adj b₁)
        (heq ▸ hstart_adj b₂)
      exact (hp (hr'_inj _ _ 0 0 (congrArg (fun z : SplitVert r' ↦ z.1.1) hs)).1).elim
  have hstart_no_in : ∀ b u, u.1.1 ∉ U_set → ¬H_adj u (start b) := fun b u hu hux ↦
    hu ⟨b.getD a₀, (congrArg (fun z : SplitVert r' ↦ z.1.1)
      ((hdeg_nonSrc _ (hstart_notU b)).1 u _ hux (hstart_adj b))).symm⟩
  -- Iterate the unique outgoing `H_adj` step
  let State := {x : SplitVert r' // x.1.1 ∉ U_set ∧ ∃ u, H_adj u x}
  let seq : Option (Fin d) → ℕ → State := fun b ↦
    Nat.rec ⟨start b, hstart_notU b, srcOf (b.getD a₀), hstart_adj b⟩ fun _ cur ↦
      let h := (hdeg_nonSrc cur.1 cur.2.1).2 cur.2.2
      ⟨h.choose, fun hyU ↦ split_not_in_src hyU (hH_sub_split h.choose_spec.1),
        cur.1, h.choose_spec.1⟩
  have hseq_adj : ∀ b n, H_adj (seq b n).1 (seq b (n + 1)).1 := fun b n ↦
    ((hdeg_nonSrc (seq b n).1 (seq b n).2.1).2 (seq b n).2.2).choose_spec.1
  have hseq_inj : ∀ b₁ b₂ n₁ n₂, (seq b₁ n₁).1 = (seq b₂ n₂).1 → b₁ = b₂ ∧ n₁ = n₂ := by
    intro b₁ b₂ n₁; induction n₁ with
    | zero => intro n₂ heq; cases n₂ with
      | zero => exact ⟨hstart_inj heq, rfl⟩
      | succ m₂ => exact (hstart_no_in b₁ (seq b₂ m₂).1 (seq b₂ m₂).2.1
          (by rw [show start b₁ = (seq b₁ 0).1 from rfl, heq]; exact hseq_adj b₂ m₂)).elim
    | succ m₁ ih => intro n₂ heq; cases n₂ with
      | zero => exact (hstart_no_in b₂ (seq b₁ m₁).1 (seq b₁ m₁).2.1
          (by rw [show start b₂ = (seq b₂ 0).1 from rfl, ← heq]; exact hseq_adj b₁ m₁)).elim
      | succ m₂ =>
        have hp := (hdeg_nonSrc (seq b₁ (m₁ + 1)).1 (seq b₁ (m₁ + 1)).2.1).1
          (seq b₁ m₁).1 (seq b₂ m₂).1 (hseq_adj b₁ m₁) (heq ▸ hseq_adj b₂ m₂)
        rcases ih m₂ hp with ⟨rfl, rfl⟩; exact ⟨rfl, rfl⟩
  have hseq_even_false : ∀ b n, (seq b (2 * n)).1.1.2 = false := by
    intro b n; induction n with
    | zero => exact hstart_false b
    | succ k ih =>
      rcases hH_sub_split (hseq_adj b (2 * k)) with ⟨_, h1t, _⟩ | ⟨h0t, _, _, _⟩
      · rcases hH_sub_split (hseq_adj b (2 * k + 1)) with ⟨h1f, _, _⟩ | ⟨_, h2f, _, _⟩
        · exact Bool.noConfusion (h1f.symm.trans h1t)
        · exact h2f
      · exact Bool.noConfusion (ih.symm.trans h0t)
  have hseq_step : ∀ b n, (seq b (2 * n + 1)).1.1.1 = (seq b (2 * n)).1.1.1 ∧
      D_del.Adj (seq b (2 * n)).1.1.1 (seq b (2 * (n + 1))).1.1.1 := fun b n ↦ by
    rcases hH_sub_split (hseq_adj b (2 * n)) with ⟨_, h1t, h01⟩ | ⟨h0t, _, _, _⟩
    · rcases hH_sub_split (hseq_adj b (2 * n + 1)) with ⟨h1f, _, _⟩ | ⟨_, _, _, hadj⟩
      · exact Bool.noConfusion (h1f.symm.trans h1t)
      · exact ⟨h01.symm, h01.symm ▸ hadj⟩
    · exact Bool.noConfusion ((hseq_even_false b n).symm.trans h0t)
  let R_split : Option (Fin d) → ParamRay D_split := fun b ↦
    ⟨fun n ↦ (seq b n).1, fun _ _ h ↦ (hseq_inj b b _ _ h).2, fun n ↦ hH_sub_split (hseq_adj b n)⟩
  let R : Option (Fin d) → ParamRay D_del := fun b ↦
    ⟨fun n ↦ (seq b (2 * n)).1.1.1, fun n₁ n₂ h ↦ by
      have := (hseq_inj b b (2 * n₁) (2 * n₂) (Subtype.ext
        (Prod.ext h ((hseq_even_false b n₁).trans (hseq_even_false b n₂).symm)))).2; omega,
     fun n ↦ (hseq_step b n).2⟩
  refine ⟨R, R_split, fun _ _ ↦ rfl, fun b n ↦ (hseq_step b n).1.symm, fun b ↦ ?_,
    fun b₁ b₂ hne ↦ ?_, fun b n hnU ↦ ?_⟩
  · exact (hH_sub_split (hstart_adj b)).elim (fun h ↦ Bool.noConfusion h.1) (fun h ↦ h.2.2.2)
  · dsimp only; rw [Subgraph.vertexDisjoint_def, Set.disjoint_left]
    rintro v ⟨n₁, rfl⟩ ⟨n₂, h2⟩
    exact hne (hseq_inj b₁ b₂ (2 * n₁) (2 * n₂) (Subtype.ext
      (Prod.ext h2.symm ((hseq_even_false b₁ n₁).trans (hseq_even_false b₂ n₂).symm)))).1
  · exact (hseq_adj b n).elim (fun ⟨hr, _⟩ ↦ (hnU (rayArc_mem_union hr).1).elim) (fun h ↦ h.2)

/-! ### Constructing the `d + 1` Disjoint Dipaths Under Failure of a Cut -/

private lemma exists_q_seq_of_no_cut {D : Digraph V} {d : ℕ}
    (r : Fin d → ParamRay D)
    (hr_disj : Pairwise fun a b : Fin d ↦ (r a).toSubgraph.VertexDisjoint (r b).toSubgraph)
    {S : Set V} (hr_notS : ∀ a : Fin d, ∀ n : ℕ, r a n ∉ S)
    (t_curr : Fin d → ℕ)
    (hno : ¬∃ (m : ℕ), 1 + Finset.univ.sup t_curr ≤ m ∧
      ∃ W : Set V, W ⊆ (Set.univ : Set V) \ (S ∪ Set.range fun a : Fin d ↦ r a (t_curr a)) ∧
        (Subgraph.deleteVertices D S).spanningCoe.SeparatesVertices
          (Set.range fun a : Fin d ↦ r a (t_curr a))
          {z | ∃ (a : Fin d) (j : ℕ), m ≤ j ∧ r a j = z} W ∧
        W.encard ≤ (d : ℕ∞)) :
    let U_set : Set V := Set.range fun a : Fin d ↦ r a (t_curr a)
    let k : ℕ := 1 + Finset.univ.sup t_curr
    let D_del := (Subgraph.deleteVertices D S).spanningCoe
    ∃ q_seq : ℕ → Fin (d + 1) → ParamDipath D_del,
      (∀ t b i, (q_seq t b).toFun i ∉ U_set) ∧
      (∀ t b, ∃ a : Fin d, D_del.Adj (r a (t_curr a)) (q_seq t b).startVertex) ∧
      (∀ t b, (q_seq t b).endVertex ∈ {z | ∃ (a : Fin d) (j : ℕ), k + t ≤ j ∧ r a j = z}) ∧
      (∀ t b (i : Fin ((q_seq t b).len + 1)), i ≠ Fin.last _ →
        (q_seq t b).toFun i ∉ {z | ∃ (a : Fin d) (j : ℕ), k + t ≤ j ∧ r a j = z}) ∧
      (∀ t, Pairwise fun b₁ b₂ ↦
        (q_seq t b₁).toSubgraph.VertexDisjoint (q_seq t b₂).toSubgraph) := by
  classical
  intro U_set k D_del
  let G_step := weakExhStepDigraph D S r t_curr
  let V' := V ⊕ (Fin d × Fin (d + 1))
  let Source : Set V' := Set.range Sum.inr
  have hex_paths : ∀ m : ℕ, k ≤ m → ∃ P : Fin (d + 1) → Subgraph G_step,
      (∀ b, (P b).IsABDipath Source (Sum.inl '' {z | ∃ (a : Fin d) (j : ℕ), m ≤ j ∧ r a j = z})) ∧
      Pairwise fun b₁ b₂ ↦ (P b₁).VertexDisjoint (P b₂) := by
    intro m hkm
    let X_m : Set V := {z | ∃ (a : Fin d) (j : ℕ), m ≤ j ∧ r a j = z}
    have hU_disj_Xm : Disjoint U_set X_m :=
      Set.disjoint_left.mpr fun _ ⟨a₁, ha₁⟩ ⟨a₂, j₂, hj₂, ha₂⟩ ↦ by
      have ha_eq : a₁ = a₂ := by
        by_contra hne; exact Set.disjoint_left.mp (hr_disj hne) ⟨t_curr a₁, ha₁⟩ ⟨j₂, ha₂⟩
      subst ha_eq
      have := (r a₁).injective' (ha₁.trans ha₂.symm)
      have := Finset.le_sup (f := t_curr) (Finset.mem_univ a₁); omega
    rw [exists_disjoint_abDipaths_iff_forall_le_encard_separator]
    intro W' hW'_sep; by_contra hlt; push Not at hlt
    have hW'_le : W'.encard ≤ (d : ℕ∞) := Order.le_of_lt_add_one (by simpa using hlt)
    have hex_ma : ∀ a : Fin d, ∃ ma : Fin (d + 1), Sum.inr (a, ma) ∉ W' := fun a ↦ by
      by_contra hall; push Not at hall
      have hsub : (Set.range fun ma : Fin (d + 1) ↦ (Sum.inr (a, ma) : V')) ⊆ W' :=
        by rintro _ ⟨ma, rfl⟩; exact hall ma
      have hinj : Function.Injective (fun ma : Fin (d + 1) ↦ (Sum.inr (a, ma) : V')) :=
        fun _ _ h ↦ (Prod.mk.inj (Sum.inr.inj h)).2
      have hcard_le : ((d + 1 : ℕ) : ℕ∞) ≤ W'.encard := by
        have := Set.encard_le_encard hsub; rw [hinj.encard_range] at this; simpa using this
      exact not_lt_of_ge hcard_le (by simpa using hlt)
    choose mOf hmOf using hex_ma
    let W_clean : Set V := {v | Sum.inl v ∈ W'} \ (S ∪ U_set)
    have hW_clean_le : W_clean.encard ≤ (d : ℕ∞) := by
      have hinj : Set.InjOn (Sum.inl : V → V') W_clean := fun _ _ _ _ h ↦ Sum.inl.inj h
      rw [← hinj.encard_image]
      exact (Set.encard_le_encard (by rintro _ ⟨v, hv, rfl⟩; exact hv.1)).trans hW'_le
    apply hno
    refine ⟨m, hkm, W_clean, fun _ h ↦ ⟨trivial, h.2⟩, fun _ ⟨p, hp_eq, ⟨a₀, ha₀⟩, hpe,
      hp_int⟩ ↦ ?_,
      hW_clean_le⟩
    have hp_len_pos : 0 < p.len := by
      by_contra h0; have hlen0 : p.len = 0 := Nat.eq_zero_of_not_pos h0
      have heq : p.startVertex = p.endVertex :=
        congrArg p.toFun (Fin.ext (show (0 : ℕ) = p.len by omega))
      exact Set.disjoint_left.mp hU_disj_Xm ⟨a₀, ha₀⟩ (heq ▸ hpe)
    have hp_notU_pos : ∀ i : Fin p.len, p.toFun i.succ ∉ U_set := fun i ↦ by
      by_cases hil : i.succ = Fin.last p.len
      · rw [hil]; exact fun hm ↦ Set.disjoint_left.mp hU_disj_Xm hm hpe
      · exact (hp_int i.succ (Fin.succ_ne_zero i) hil).1
    have hp_notS_all : ∀ i : Fin (p.len + 1), p.toFun i ∉ S := fun i ↦ by
      by_cases hi0 : i = 0
      · subst hi0; exact (p.adj' ⟨0, hp_len_pos⟩).1
      · obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi0; exact (p.adj' i').2.1
    let liftQ : ParamDipath G_step :=
      { len := p.len,
        toFun := fun i ↦ if hi : i = 0 then .inr (a₀, mOf a₀) else .inl (p.toFun i),
        injective' := fun i j hij ↦ by
          by_cases hi : i = 0 <;> by_cases hj : j = 0 <;> simp only [hi, hj, ↓reduceDIte] at hij
          · exact hi.trans hj.symm
          · cases hij
          · cases hij
          · exact p.injective' (Sum.inl.inj hij),
        adj' := fun i ↦ by
          have hs : i.succ ≠ 0 := Fin.succ_ne_zero i
          by_cases hi0 : i.castSucc = 0
          · simp only [hi0, hs, ↓reduceDIte, G_step, weakExhStepDigraph_adj_inr_inl]
            have hadj0 := p.adj' i
            rw [hi0, show p.toFun 0 = p.startVertex from rfl, ← ha₀] at hadj0
            exact ⟨hp_notS_all i.succ, hp_notU_pos i, hadj0.2.2⟩
          · simp only [hi0, hs, ↓reduceDIte, G_step, weakExhStepDigraph_adj_inl_inl]
            obtain ⟨i', hi'⟩ := Fin.exists_succ_eq.mpr hi0
            exact ⟨hp_notS_all _, hi' ▸ hp_notU_pos i', hp_notS_all _, hp_notU_pos i,
              (p.adj' i).2.2⟩ }
    have hlift_ab : liftQ.toSubgraph.IsABDipath Source (Sum.inl '' X_m) := by
      refine ⟨liftQ, rfl, ⟨(a₀, mOf a₀), rfl⟩, ?_, fun i hi0 hil ↦ ?_⟩
      · have hne : Fin.last p.len ≠ 0 := fun h ↦ absurd (congrArg Fin.val h) (by dsimp; omega)
        change liftQ.toFun (Fin.last p.len) ∈ Sum.inl '' X_m
        simp only [liftQ, hne, ↓reduceDIte]; exact ⟨p.endVertex, hpe, rfl⟩
      · simp only [liftQ, hi0, ↓reduceDIte]
        refine ⟨by rintro ⟨p', hp'⟩; simp at hp', fun hm ↦ ?_⟩
        rcases hm with ⟨x, hxXm, hxeq⟩
        obtain rfl := Sum.inl.inj hxeq; exact (hp_int i hi0 hil).2 hxXm
    obtain ⟨_, ⟨i, rfl⟩, hw'W⟩ := hW'_sep liftQ.toSubgraph hlift_ab
    by_cases hi0 : i = 0
    · simp only [liftQ, hi0, ↓reduceDIte] at hw'W; exact (hmOf a₀ hw'W).elim
    · simp only [liftQ, hi0, ↓reduceDIte] at hw'W
      obtain ⟨i', rfl⟩ := Fin.exists_succ_eq.mpr hi0
      exact ⟨p.toFun i'.succ, hp_eq ▸ ⟨i'.succ, rfl⟩,
        ⟨hw'W, fun hSU ↦ hSU.elim (hp_notS_all _) (hp_notU_pos i')⟩⟩
  choose P_seq hP_seq_ab hP_seq_disj using fun t : ℕ ↦ hex_paths (k + t) (by omega)
  have hex_q : ∀ (t : ℕ) (b : Fin (d + 1)), ∃ q : ParamDipath D_del,
      (∀ i, q.toFun i ∉ U_set) ∧
      (∃ a : Fin d, D_del.Adj (r a (t_curr a)) q.startVertex) ∧
      q.endVertex ∈ {z | ∃ (a : Fin d) (j : ℕ), k + t ≤ j ∧ r a j = z} ∧
      (∀ i : Fin (q.len + 1), i ≠ Fin.last q.len →
        q.toFun i ∉ {z | ∃ (a : Fin d) (j : ℕ), k + t ≤ j ∧ r a j = z}) ∧
      ∀ v : V, v ∈ q.toSubgraph.verts ↔ Sum.inl v ∈ (P_seq t b).verts := by
    intro t b
    rcases hP_seq_ab t b with ⟨p, hp_eq, ⟨⟨a₀, _⟩, ha₀⟩, ⟨z_end, hz_end, hzeq⟩, hp_int⟩
    have hp_pos : 1 ≤ p.len := by
      by_contra h0; have hlen0 : p.len = 0 := by omega
      have heq0 : p.startVertex = p.endVertex :=
        congrArg p.toFun (Fin.ext (show (0 : ℕ) = p.len by omega))
      rw [← ha₀, ← hzeq] at heq0; cases heq0
    have hp_inl : ∀ (j : Fin (p.len + 1)), j ≠ 0 →
        ∃ v : V, p.toFun j = .inl v ∧ v ∉ S ∧ v ∉ U_set := by
      intro j hj0
      by_cases hjl : j = Fin.last p.len
      · rw [hjl]; refine ⟨z_end, hzeq.symm, ?_, ?_⟩
        · rcases hz_end with ⟨a₁, j₁, _, rfl⟩; exact hr_notS a₁ j₁
        · rintro ⟨a₁, ha₁⟩; rcases hz_end with ⟨a₂, j₂, hj₂, ha₂⟩
          have ha_eq : a₁ = a₂ := by
            by_contra hne; exact Set.disjoint_left.mp (hr_disj hne) ⟨t_curr a₁, ha₁⟩ ⟨j₂, ha₂⟩
          subst ha_eq; have := (r a₁).injective' (ha₁.trans ha₂.symm)
          have := Finset.le_sup (f := t_curr) (Finset.mem_univ a₁); omega
      · cases hval : p.toFun j with
        | inr s => exact ((hp_int j hj0 hjl).1 ⟨s, hval.symm⟩).elim
        | inl v =>
          refine ⟨v, rfl, ?_⟩
          obtain ⟨j', hj'⟩ := Fin.exists_succ_eq.mpr hj0
          have hadj := p.adj' ⟨j'.1, by omega⟩
          have hs_eq : (⟨j'.1, by omega⟩ : Fin p.len).succ = j := by rw [← hj']
          rw [hs_eq, hval] at hadj
          cases hprev : p.toFun (⟨j'.1, by omega⟩ : Fin p.len).castSucc with
          | inr _ => rw [hprev, weakExhStepDigraph_adj_inr_inl] at hadj; exact ⟨hadj.1, hadj.2.1⟩
          | inl _ => rw [hprev, weakExhStepDigraph_adj_inl_inl] at hadj; exact ⟨hadj.2.2.1,
            hadj.2.2.2.1⟩
    choose vOf hvOf_eq hvOf_notS hvOf_notU using hp_inl
    have hne_idx : ∀ (i : Fin (p.len - 1 + 1)), (⟨i.1 + 1, by omega⟩ : Fin (p.len + 1)) ≠ 0 :=
      fun _ ↦ Fin.ne_of_val_ne (by dsimp; omega)
    let q : ParamDipath D_del :=
      { len := p.len - 1,
        toFun := fun i ↦ vOf ⟨i.1 + 1, by omega⟩ (hne_idx i),
        injective' := fun i₁ i₂ h ↦ by
          have hv := congrArg Fin.val (p.injective'
            ((hvOf_eq _ (hne_idx i₁)).trans
              ((congrArg Sum.inl h).trans (hvOf_eq _ (hne_idx i₂)).symm)))
          dsimp at hv; exact Fin.ext (by omega),
        adj' := fun i ↦ by
          have hadj := p.adj' ⟨i.1 + 1, by omega⟩
          have hc : (⟨i.1 + 1, by omega⟩ : Fin p.len).castSucc = ⟨i.castSucc.1 + 1, by omega⟩ := rfl
          have hs : (⟨i.1 + 1, by omega⟩ : Fin p.len).succ = ⟨i.succ.1 + 1, by omega⟩ := rfl
          rw [hc, hs, hvOf_eq _ (hne_idx i.castSucc), hvOf_eq _ (hne_idx i.succ),
            weakExhStepDigraph_adj_inl_inl] at hadj
          exact ⟨hvOf_notS _ _, hvOf_notS _ _, hadj.2.2.2.2⟩ }
    refine ⟨q, fun i ↦ hvOf_notU _ _, ?_, ?_, fun i hil hm ↦ ?_, fun v ↦ ?_⟩
    · have hadj0 := p.adj' ⟨0, by omega⟩
      have hne1 : (⟨1, by omega⟩ : Fin (p.len + 1)) ≠ 0 := Fin.ne_of_val_ne (by dsimp; omega)
      rw [show (⟨0, by omega⟩ : Fin p.len).castSucc = 0 from rfl,
        show (⟨0, by omega⟩ : Fin p.len).succ = ⟨1, by omega⟩ from rfl,
        show p.toFun 0 = p.startVertex from rfl, ← ha₀, hvOf_eq _ hne1,
        weakExhStepDigraph_adj_inr_inl] at hadj0
      exact ⟨a₀, hr_notS a₀ (t_curr a₀), hvOf_notS _ hne1, hadj0.2.2⟩
    · have hne_l : (⟨(p.len - 1) + 1, by omega⟩ : Fin (p.len + 1)) ≠ 0 :=
        Fin.ne_of_val_ne (by dsimp; omega)
      have hv_last : q.endVertex = z_end := Sum.inl.inj (by
        change Sum.inl (vOf _ hne_l) = Sum.inl z_end
        rw [← hvOf_eq _ hne_l, show (⟨(p.len - 1) + 1, by omega⟩ : Fin (p.len + 1)) =
          Fin.last p.len from Fin.ext (by dsimp; omega)]; exact hzeq.symm)
      rw [hv_last]; exact hz_end
    · have hi_lt : i.1 < p.len - 1 + 1 := i.2
      have hne_l : (⟨i.1 + 1, by omega⟩ : Fin (p.len + 1)) ≠ Fin.last p.len := fun h ↦
        hil (Fin.ext (by
          have hv := congrArg Fin.val h; dsimp [Fin.last] at hv
          change i.1 = q.len; dsimp [q]; omega))
      exact (hp_int ⟨i.1 + 1, by omega⟩ (hne_idx i) hne_l).2
        ⟨q.toFun i, hm, (hvOf_eq ⟨i.1 + 1, by omega⟩ (hne_idx i)).symm⟩
    · rw [← hp_eq]; refine ⟨?_, ?_⟩
      · rintro ⟨i, rfl⟩
        have hi_lt : i.1 + 1 < p.len + 1 := by have := i.2; dsimp [q] at this; omega
        exact ⟨⟨i.1 + 1, hi_lt⟩, hvOf_eq ⟨i.1 + 1, hi_lt⟩ (Fin.ne_of_val_ne (by dsimp; omega))⟩
      · rintro ⟨j, hj⟩
        by_cases hj0 : j = 0
        · subst hj0; rw [show p.toFun 0 = p.startVertex from rfl, ← ha₀] at hj; cases hj
        · obtain ⟨j', rfl⟩ := Fin.exists_succ_eq.mpr hj0
          have hj'_lt : j'.1 < q.len + 1 := by have := j'.2; dsimp [q]; omega
          have hne_j : (⟨j'.1 + 1, by omega⟩ : Fin (p.len + 1)) ≠ 0 :=
            Fin.ne_of_val_ne (by dsimp; omega)
          exact ⟨⟨j'.1, hj'_lt⟩, Sum.inl.inj (β := Fin d × Fin (d + 1))
            ((hvOf_eq _ hne_j).symm.trans hj)⟩
  choose q_seq hq_notU hq_start hq_end hq_int hq_verts using hex_q
  refine ⟨q_seq, hq_notU, hq_start, hq_end, hq_int, fun t b₁ b₂ hne ↦ ?_⟩
  dsimp only; rw [Subgraph.vertexDisjoint_def, Set.disjoint_left]
  exact fun v hv1 hv2 ↦ Set.disjoint_left.mp (hP_seq_disj t hne)
    ((hq_verts t b₁ v).mp hv1) ((hq_verts t b₂ v).mp hv2)

/-! ### Main Inductive Cut Lemma -/

/-- Core step lemma for Lemma `\label{lem:weakExh}`: given `d = ω.inDegree` disjoint rays `r`
in `ω` avoiding `S` and past the separation thresholds, and current indices `t_curr : Fin d → ℕ`,
there exist `m ≥ 1 + sup t_curr` and a vertex set `W ⊆ V \ (S ∪ U_curr)` of size at most `d`
separating `U_curr` from `X_m` in `D - S`. -/
lemma exists_next_cut_of_rays {D : Digraph V} {ω : D.End}
    {d : ℕ} (hd_pos : 1 ≤ d) (hd_eq : ω.inDegree = d)
    (r : Fin d → ParamRay D)
    (hr_mem : ∀ a : Fin d, (r a).toSubgraph ∈ ω.rays)
    (hr_disj : Pairwise fun a b : Fin d ↦ (r a).toSubgraph.VertexDisjoint (r b).toSubgraph)
    {S : Set V} (_hS_fin : S.Finite) (hr_notS : ∀ a : Fin d, ∀ n : ℕ, r a n ∉ S)
    (hS_sep_ends : ∀ (a : Fin d) (η : D.End), η ∈ strictlyDominatedRayEnds ω →
      ∀ P ∈ η.rays, (∃ v₀ ∈ P.verts, P.inNeighborSet v₀ = ∅ ∧ v₀ ∈ (r a).toSubgraph.verts) →
      (P.verts ∩ S).Nonempty)
    (hS_sep_dom : ∀ a : Fin d,
      SeparatesVertices D (r a).toSubgraph.verts (weakDominatingVertices ω) S)
    (t_curr : Fin d → ℕ) :
    let U_set : Set V := Set.range fun a : Fin d ↦ r a (t_curr a)
    let k : ℕ := 1 + Finset.univ.sup t_curr
    ∃ (m : ℕ), k ≤ m ∧
      ∃ W : Set V, W ⊆ (Set.univ : Set V) \ (S ∪ U_set) ∧
        (Subgraph.deleteVertices D S).spanningCoe.SeparatesVertices U_set
          {z | ∃ (a : Fin d) (j : ℕ), m ≤ j ∧ r a j = z} W ∧
        W.encard ≤ (d : ℕ∞) := by
  classical
  intro U_set k
  let D_del := (Subgraph.deleteVertices D S).spanningCoe
  by_contra hno
  obtain ⟨q_seq, hq_notU, hq_start, hq_end, hq_int, hq_disj⟩ :=
    exists_q_seq_of_no_cut r hr_disj hr_notS t_curr hno
  let r' : Fin d → ParamRay D_del := fun a ↦
    ⟨fun n ↦ r a (t_curr a + n), fun _ _ h ↦ by have := (r a).injective' h; omega,
     fun n ↦ ⟨hr_notS a _, hr_notS a _,
       by rw [show t_curr a + (n + 1) = t_curr a + n + 1 by omega]; exact (r a).adj' _⟩⟩
  have hr'_inj : ∀ a b i j, r' a i = r' b j → a = b ∧ i = j := fun a b i j h ↦ by
    have hab : a = b := by
      by_contra hne; exact Set.disjoint_left.mp (hr_disj hne) ⟨t_curr a + i, rfl⟩ ⟨t_curr b +
        j, h.symm⟩
    subst hab; exact ⟨rfl, (r' a).injective' h⟩
  have hU_eq : Set.range (fun a : Fin d ↦ r' a 0) = U_set := by ext v; simp [r', U_set]
  have hr'_pos_notU : ∀ (a : Fin d) (j : ℕ),
      r' a (j + 1) ∉ Set.range (fun a : Fin d ↦ r' a 0) := fun a j ⟨b, hb⟩ ↦ by
    have := (hr'_inj b a 0 (j + 1) hb).2; omega
  let U_r' : Set V := ⋃ a : Fin d, (r' a).toSubgraph.verts
  let U_r : Set V := ⋃ a : Fin d, (r a).toSubgraph.verts
  have hUr'_sub : U_r' ⊆ U_r := fun _ hx ↦ by
    rcases Set.mem_iUnion.mp hx with ⟨a, j, rfl⟩; exact Set.mem_iUnion.mpr ⟨a, t_curr a + j, rfl⟩
  let D_split := splitDigraph D_del r'
  let D_res := resDigraph D_del r'
  let srcOf : Fin d → SplitVert r' := fun a ↦ ⟨(r' a 0, true), by simp⟩
  have hsrc_inj : Function.Injective srcOf := fun a b h ↦
    (hr'_inj a b 0 0 (congrArg (fun z : SplitVert r' ↦ z.1.1) h)).1
  -- Step 2: For every `t`, some `srcOf a` reaches `T_t` in `D_res`
  have hex_aug : ∀ t : ℕ, ∃ (a : Fin d) (z : SplitVert r'),
      z.1.2 = false ∧ z.1.1 ∈ {w | ∃ (a' : Fin d) (j : ℕ), k + t ≤ j ∧ r a' j = w} ∧
      ReflTransGen D_res.Adj (srcOf a) z := by
    intro t
    let m := k + t
    let T_t : Set (SplitVert r') :=
      {x | x.1.2 = false ∧ ∃ (a' : Fin d) (j : ℕ), m ≤ j ∧ r a' j = x.1.1}
    let Src_fin : Finset (SplitVert r') := Finset.univ.image srcOf
    have hlt_m : ∀ a : Fin d, t_curr a < m := fun a ↦ by
      have := Finset.le_sup (f := t_curr) (Finset.mem_univ a); dsimp [m, k]; omega
    let f_R : (a : Fin d) → Fin (2 * (m - t_curr a) - 1 + 1) → SplitVert r' := fun a i ↦
      if i.1 % 2 = 0 then ⟨(r' a (i.1 / 2), true), by simp⟩
      else ⟨(r' a (i.1 / 2 + 1), false), fun h ↦ hr'_pos_notU a (i.1 / 2) h.1⟩
    have hfR_inj : ∀ a, Function.Injective (f_R a) := fun a i j hij ↦ by
      dsimp [f_R] at hij; by_cases hi : i.1 % 2 = 0 <;> by_cases hj : j.1 % 2 = 0 <;>
        simp only [hi, hj, ↓reduceIte] at hij
      · have := (r' a).injective' (congrArg (fun z : SplitVert r' ↦ z.1.1) hij)
        exact Fin.ext (by omega)
      · exact Bool.noConfusion (congrArg (fun z : SplitVert r' ↦ z.1.2) hij)
      · exact Bool.noConfusion (congrArg (fun z : SplitVert r' ↦ z.1.2) hij)
      · have := (r' a).injective' (congrArg (fun z : SplitVert r' ↦ z.1.1) hij)
        exact Fin.ext (by omega)
    have hfR_end : ∀ a, f_R a (Fin.last _) ∈ T_t := fun a ↦ by
      have hlen := hlt_m a; have hodd : (2 * (m - t_curr a) - 1) % 2 ≠ 0 := by omega
      refine ⟨by dsimp [f_R, Fin.last]; simp [hodd], a, m, le_rfl, ?_⟩
      dsimp [f_R, Fin.last]; simp only [hodd, ↓reduceIte]; exact congrArg (r a) (by omega)
    let E_R : Finset (SplitVert r' × SplitVert r') := Finset.univ.biUnion fun a ↦ pathArcs (f_R a)
    have hER_disj : ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint
        fun a ↦ pathArcs (f_R a) := fun a₁ _ a₂ _ hne ↦ Finset.disjoint_left.mpr fun e he1 he2 ↦ by
      rcases Finset.mem_image.mp he1 with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨i₂, _, h2⟩
      have h1_eq := congrArg (fun p : SplitVert r' × SplitVert r' ↦ p.1.1.1) h2
      have hm1 : ∃ j₁, r' a₁ j₁ = (f_R a₁ i₁.castSucc).1.1 := by
        dsimp [f_R]; split_ifs <;> exact ⟨_, rfl⟩
      have hm2 : ∃ j₂, r' a₂ j₂ = (f_R a₂ i₂.castSucc).1.1 := by
        dsimp [f_R]; split_ifs <;> exact ⟨_, rfl⟩
      rcases hm1 with ⟨j₁, hj₁⟩; rcases hm2 with ⟨j₂, hj₂⟩
      exact hne (hr'_inj a₁ a₂ j₁ j₂ (hj₁.trans (h1_eq.symm.trans hj₂.symm))).1
    have hER_ray : ∀ e ∈ E_R, rayArc r' e.1 e.2 := fun e he ↦ by
      rcases Finset.mem_biUnion.mp he with ⟨a, _, hea⟩
      rcases Finset.mem_image.mp hea with ⟨i, _, rfl⟩
      dsimp [f_R]; by_cases hi : i.1 % 2 = 0
      · have h1 : (i.1 + 1) % 2 ≠ 0 := by omega
        have h2 : (i.1 + 1) / 2 = i.1 / 2 := by omega
        simp only [hi, h1, h2, ↓reduceIte]
        exact Or.inl ⟨a, i.1 / 2, rfl, rfl⟩
      · have h1 : (i.1 + 1) % 2 = 0 := by omega
        have h2 : (i.1 + 1) / 2 = i.1 / 2 + 1 := by omega
        simp only [hi, h1, h2, ↓reduceIte]
        exact Or.inr ⟨a, i.1 / 2, rfl, rfl⟩
    choose a_of ha_of using hq_start t
    let f_P : (b : Fin (d + 1)) → Fin (2 * (q_seq t b).len + 1 + 1) → SplitVert r' := fun b i ↦
      if hi0 : i.1 = 0 then srcOf (a_of b)
      else if i.1 % 2 = 1 then
        ⟨((q_seq t b).toFun ⟨(i.1 - 1) / 2, by omega⟩, false), fun h ↦ hq_notU t b _ (hU_eq ▸ h.1)⟩
      else ⟨((q_seq t b).toFun ⟨(i.1 - 1) / 2, by omega⟩, true), by simp⟩
    have hfP_inj : ∀ b, Function.Injective (f_P b) := fun b i j hij ↦ by
      dsimp [f_P] at hij
      by_cases hi0 : i.1 = 0 <;> by_cases hj0 : j.1 = 0 <;> simp only [hi0, hj0] at hij
      · exact Fin.ext (by omega)
      · by_cases hj1 : j.1 % 2 = 1 <;> simp only [hj1, ↓reduceIte] at hij <;>
          exact (hq_notU t b _ ⟨a_of b, congrArg (fun z : SplitVert r' ↦ z.1.1) hij⟩).elim
      · by_cases hi1 : i.1 % 2 = 1 <;> simp only [hi1, ↓reduceIte] at hij <;>
          exact (hq_notU t b _ ⟨a_of b, (congrArg (fun z : SplitVert r' ↦ z.1.1) hij).symm⟩).elim
      · by_cases hi1 : i.1 % 2 = 1 <;> by_cases hj1 : j.1 % 2 = 1 <;>
          simp only [hi1, hj1, ↓reduceIte] at hij
        · have hv := congrArg Fin.val ((q_seq t b).injective'
            (congrArg (fun z : SplitVert r' ↦ z.1.1) hij))
          dsimp at hv; exact Fin.ext (by omega)
        · exact Bool.noConfusion (congrArg (fun z : SplitVert r' ↦ z.1.2) hij)
        · exact Bool.noConfusion (congrArg (fun z : SplitVert r' ↦ z.1.2) hij)
        · have hv := congrArg Fin.val ((q_seq t b).injective'
            (congrArg (fun z : SplitVert r' ↦ z.1.1) hij))
          dsimp at hv; exact Fin.ext (by omega)
    have hfP_end : ∀ b, f_P b (Fin.last _) ∈ T_t := fun b ↦ by
      have h1 : (2 * (q_seq t b).len + 1) % 2 = 1 := by omega
      refine ⟨by dsimp [f_P, Fin.last]; simp [h1], ?_⟩
      dsimp [f_P, Fin.last]; simp only [h1, ↓reduceIte]
      have hidx : (⟨2 * (q_seq t b).len / 2, by omega⟩ : Fin ((q_seq t b).len + 1)) =
          Fin.last _ := Fin.ext (by dsimp [Fin.last]; omega)
      have heq : (q_seq t b).toFun ⟨(2 * (q_seq t b).len + 1 - 1) / 2, by omega⟩ =
          (q_seq t b).endVertex := congrArg (q_seq t b).toFun (Fin.ext (by dsimp [Fin.last]; omega))
      exact heq.symm ▸ hq_end t b
    let E_P : Finset (SplitVert r' × SplitVert r') := Finset.univ.biUnion fun b ↦ pathArcs (f_P b)
    have hEP_disj : ((Finset.univ : Finset (Fin (d + 1))) : Set (Fin (d + 1))).PairwiseDisjoint
        fun b ↦ pathArcs (f_P b) := fun b₁ _ b₂ _ hne ↦ Finset.disjoint_left.mpr fun e he1 he2 ↦ by
      rcases Finset.mem_image.mp he1 with ⟨i₁, _, rfl⟩
      rcases Finset.mem_image.mp he2 with ⟨i₂, _, h2⟩
      have h2_eq := congrArg (fun p : SplitVert r' × SplitVert r' ↦ p.2.1.1) h2
      have hm1 : (f_P b₁ i₁.succ).1.1 ∈ (q_seq t b₁).toSubgraph.verts := by
        dsimp [f_P]; split_ifs <;> exact ⟨_, rfl⟩
      have hm2 : (f_P b₂ i₂.succ).1.1 ∈ (q_seq t b₂).toSubgraph.verts := by
        dsimp [f_P]; split_ifs <;> exact ⟨_, rfl⟩
      exact Set.disjoint_left.mp (hq_disj t hne) hm1 (h2_eq.symm ▸ hm2)
    have hEP_split : ∀ e ∈ E_P, D_split.Adj e.1 e.2 := fun e he ↦ by
      rcases Finset.mem_biUnion.mp he with ⟨b, _, heb⟩
      rcases Finset.mem_image.mp heb with ⟨i, _, rfl⟩
      dsimp [f_P]
      by_cases hi0 : i.1 = 0
      · simp only [hi0, ↓reduceIte]
        refine Or.inr ⟨rfl, rfl, fun h ↦ hq_notU t b _ ⟨a_of b, h⟩, ?_⟩
        exact ha_of b
      · by_cases hi1 : i.1 % 2 = 1
        · have hs1 : (i.1 + 1) % 2 ≠ 1 := by omega
          simp only [hi0, hi1, hs1, ↓reduceIte]
          exact Or.inl ⟨rfl, rfl, congrArg (q_seq t b).toFun (Fin.ext (by dsimp; omega))⟩
        · have hs1 : (i.1 + 1) % 2 = 1 := by omega
          simp only [hi0, hi1, hs1, ↓reduceIte]
          have hstep := (q_seq t b).adj' ⟨(i.1 - 1) / 2, by omega⟩
          rw [show (⟨(i.1 - 1) / 2, by omega⟩ : Fin (q_seq t b).len).castSucc =
            ⟨(i.1 - 1) / 2, by omega⟩ from rfl,
            show (⟨(i.1 - 1) / 2, by omega⟩ : Fin (q_seq t b).len).succ =
            ⟨(i.1 + 1 - 1) / 2, by omega⟩ from Fin.ext (by dsimp; omega)] at hstep
          exact Or.inr ⟨rfl, rfl, fun h ↦ by
            have hv := congrArg Fin.val ((q_seq t b).injective' h); dsimp at hv; omega, hstep⟩
    have hEP_ray_in_ER : ∀ e ∈ E_P, rayArc r' e.1 e.2 → e ∈ E_R := fun e he hray ↦ by
      rcases Finset.mem_biUnion.mp he with ⟨b, _, heb⟩
      rcases Finset.mem_image.mp heb with ⟨i, _, rfl⟩
      have hi_lt : i.1 < 2 * (q_seq t b).len + 1 := i.2
      rcases hray with ⟨a, j, h1, h2⟩ | ⟨a, j, h1, h2⟩
      · dsimp only at h1 h2
        have hj_lt : j < m - t_curr a := by
          by_cases hi0 : i.1 = 0
          · have h0 : (f_P b i.castSucc).1.1 = r' (a_of b) 0 := by
              dsimp [f_P]; simp [hi0, srcOf]
            have := (hr'_inj (a_of b) a 0 j (h0.symm.trans (congrArg Prod.fst h1))).2
            have := hlt_m a; omega
          · have hi1 : i.1 % 2 ≠ 1 := fun hodd ↦ by
              have hf : (f_P b i.castSucc).1.2 = false := by
                dsimp [f_P]; simp [hi0, hodd]
              exact Bool.noConfusion (hf.symm.trans (congrArg Prod.snd h1))
            have hq_eq : (q_seq t b).toFun ⟨(i.1 - 1) / 2, by omega⟩ = r' a j := by
              have hfst := congrArg Prod.fst h1
              dsimp [f_P] at hfst
              simp only [hi0, hi1, ↓reduceIte] at hfst
              exact hfst
            have hne_l : (⟨(i.1 - 1) / 2, by omega⟩ : Fin ((q_seq t b).len + 1)) ≠ Fin.last _ :=
              fun h ↦ by have hv := congrArg Fin.val h; dsimp [Fin.last] at hv; omega
            by_contra hge; exact hq_int t b _ hne_l (hq_eq ▸ ⟨a, t_curr a + j, by omega, rfl⟩)
        refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_image.mpr
          ⟨⟨2 * j, by omega⟩, Finset.mem_univ _, Prod.ext ?_ ?_⟩⟩
        · apply Subtype.ext
          dsimp [f_R]
          have hev : (2 * j) % 2 = 0 := by omega
          have hdiv : (2 * j) / 2 = j := by omega
          simp only [hev, hdiv, ↓reduceIte]
          exact h1.symm
        · apply Subtype.ext
          dsimp [f_R]
          have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
          have hdiv : (2 * j + 1) / 2 = j := by omega
          simp only [hodd, hdiv, ↓reduceIte]
          exact h2.symm
      · dsimp only at h1 h2
        have hi0 : i.1 ≠ 0 := fun h0 ↦ by
          have ht : (f_P b i.castSucc).1.2 = true := by dsimp [f_P]; simp [h0, srcOf]
          exact Bool.noConfusion ((congrArg Prod.snd h1).symm.trans ht)
        have hi1 : i.1 % 2 = 1 := by
          by_contra hne
          have ht : (f_P b i.castSucc).1.2 = true := by dsimp [f_P]; simp [hi0, hne]
          exact Bool.noConfusion ((congrArg Prod.snd h1).symm.trans ht)
        have hq_eq : (q_seq t b).toFun ⟨(i.1 - 1) / 2, by omega⟩ = r' a (j + 1) := by
          have hfst := congrArg Prod.fst h1
          dsimp [f_P] at hfst
          simp only [hi0, hi1, ↓reduceIte] at hfst
          exact hfst
        have hne_l : (⟨(i.1 - 1) / 2, by omega⟩ : Fin ((q_seq t b).len + 1)) ≠ Fin.last _ :=
          fun h ↦ by have hv := congrArg Fin.val h; dsimp [Fin.last] at hv; omega
        have hj_lt : j + 1 < m - t_curr a := by
          by_contra hge; exact hq_int t b _ hne_l (hq_eq ▸ ⟨a, t_curr a + (j + 1), by omega, rfl⟩)
        refine Finset.mem_biUnion.mpr ⟨a, Finset.mem_univ a, Finset.mem_image.mpr
          ⟨⟨2 * j + 1, by omega⟩, Finset.mem_univ _, Prod.ext ?_ ?_⟩⟩
        · apply Subtype.ext
          dsimp [f_R]
          have hodd : (2 * j + 1) % 2 ≠ 0 := by omega
          have hdiv : (2 * j + 1) / 2 = j := by omega
          simp only [hodd, hdiv, ↓reduceIte]
          exact h1.symm
        · apply Subtype.ext
          dsimp [f_R]
          have hev : (2 * j + 1 + 1) % 2 = 0 := by omega
          have hdiv : (2 * j + 1 + 1) / 2 = j + 1 := by omega
          simp only [hev, hdiv, ↓reduceIte]
          exact h2.symm
    have hdisj_ST : ∀ v ∈ Src_fin, v ∉ T_t := fun v hvS hvT ↦ by
      rcases Finset.mem_image.mp hvS with ⟨a, _, rfl⟩; exact Bool.noConfusion hvT.1
    have hbal_R : ∀ v, v ∉ T_t → arcBalance E_R v = if v ∈ Src_fin then 1 else 0 := fun v hvT ↦ by
      rw [arcBalance_biUnion _ _ hER_disj]
      have ht : ∀ a, arcBalance (pathArcs (f_R a)) v = if v = srcOf a then (1 : ℤ) else 0 :=
        fun a ↦ by
        have hne : v ≠ f_R a (Fin.last _) := fun h ↦ hvT (h ▸ hfR_end a)
        rw [pathArcs_balance (hfR_inj a), show f_R a 0 = srcOf a by simp [f_R, srcOf]]
        simp [hne]
      simp_rw [ht]; by_cases hvS : v ∈ Src_fin
      · rcases Finset.mem_image.mp hvS with ⟨a, _, rfl⟩
        rw [ite_eq_left_iff.mpr (fun h ↦ (h hvS).elim), Finset.sum_eq_single a]
        · simp
        · intro b _ hba
          exact ite_eq_right_iff.mpr fun h ↦ (hba (hsrc_inj h).symm).elim
        · intro ha; exact (ha (Finset.mem_univ a)).elim
      · rw [ite_eq_right_iff.mpr (fun h ↦ (hvS h).elim)]
        exact Finset.sum_eq_zero fun a _ ↦ ite_eq_right_iff.mpr fun h ↦
          (hvS (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ a))).elim
    have hbal_P_out : ∀ v, v ∉ Src_fin → v ∉ T_t → arcBalance E_P v = 0 := fun v hvS hvT ↦ by
      rw [arcBalance_biUnion _ _ hEP_disj]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      have hne0 : v ≠ srcOf (a_of b) :=
        fun h ↦ hvS (h ▸ Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have hne1 : v ≠ f_P b (Fin.last _) := fun h ↦ hvT (h ▸ hfP_end b)
      rw [pathArcs_balance (hfP_inj b), show f_P b 0 = srcOf (a_of b) by simp [f_P]]
      simp [hne0, hne1]
    have hbal_P_S : (∑ v ∈ Src_fin, arcBalance E_P v) = (Src_fin.card : ℤ) + 1 := by
      have hcardS : Src_fin.card = d := by
        rw [Finset.card_image_of_injective _ hsrc_inj, Finset.card_fin]
      calc ∑ v ∈ Src_fin, arcBalance E_P v
          = ∑ v ∈ Src_fin, ∑ b : Fin (d + 1), (if v = srcOf (a_of b) then (1 : ℤ) else 0) :=
            Finset.sum_congr rfl fun v hvS ↦ by
              rw [arcBalance_biUnion _ _ hEP_disj]
              exact Finset.sum_congr rfl fun b _ ↦ by
                have hne1 : v ≠ f_P b (Fin.last _) := fun h ↦ hdisj_ST v hvS (h ▸ hfP_end b)
                rw [pathArcs_balance (hfP_inj b), show f_P b 0 = srcOf (a_of b) by simp [f_P]]
                simp [hne1]
        _ = ∑ b : Fin (d + 1), ∑ v ∈ Src_fin, (if v = srcOf (a_of b) then (1 : ℤ) else 0) :=
            Finset.sum_comm
        _ = ∑ _b : Fin (d + 1), (1 : ℤ) := Finset.sum_congr rfl fun b _ ↦ by
            rw [Finset.sum_ite_eq']
            exact ite_eq_left_iff.mpr fun h ↦
              (h (Finset.mem_image_of_mem _ (Finset.mem_univ _))).elim
        _ = (Src_fin.card : ℤ) + 1 := by simp [hcardS]
    obtain ⟨s, hs, z, hzT, hrt⟩ := exists_reachable_of_arc_balance
      (fun e heP heR ↦ split_not_rayArc_rev (hEP_split e heP) (hER_ray e.swap heR))
      hbal_R hbal_P_out hbal_P_S hdisj_ST
    rcases Finset.mem_image.mp hs with ⟨a, _, rfl⟩
    refine ⟨a, z, hzT.1, hzT.2, reflTransGen_mono_rel (fun u v huv ↦ ?_) hrt⟩
    rcases huv with h1 | h2
    · rcases Finset.mem_sdiff.mp h1 with ⟨hP, hnR⟩
      exact Or.inl ⟨hEP_split _ hP, fun hray ↦ hnR (hEP_ray_in_ER _ hP hray)⟩
    · exact Or.inr (hER_ray _ (Finset.mem_sdiff.mp h2).1)
  -- Step 3: Pigeonhole on `Src` and apply `Digraph.exists_outComb_or_subdividedOutStar`
  choose a_t z_t hz_false hz_Xm hz_reach using hex_aug
  obtain ⟨a₀, ha₀_inf⟩ := Finite.exists_infinite_fiber a_t
  have ha₀_set_inf : {t : ℕ | a_t t = a₀}.Infinite := Set.infinite_coe_iff.mp ha₀_inf
  let s₀ : SplitVert r' := srcOf a₀
  let Reach_s₀ : Set (SplitVert r') := {x | ReflTransGen D_res.Adj s₀ x}
  let D_res' : Digraph (SplitVert r') := (D_res.induceSubgraph Reach_s₀).spanningCoe
  let U_res : Set (SplitVert r') := {x | x ∈ Reach_s₀ ∧ x.1.2 = false ∧ x.1.1 ∈ U_r'}
  have hU_res_inf : U_res.Infinite := by
    by_contra hfin
    choose m_bd _ hm_bd using fun a : Fin d ↦
      exists_paramRay_index_gt_finite (r a) _
        ((Set.not_infinite.mp hfin).image fun x : SplitVert r' ↦ x.1.1) 0
    obtain ⟨t, ht_eq, ht_gt⟩ :=
      (ha₀_set_inf.sdiff (Set.finite_le_nat (Finset.univ.sup m_bd))).nonempty
    rcases hz_Xm t with ⟨a', j', hj', hjeq⟩
    have hlt_a' : t_curr a' < k := by
      have := Finset.le_sup (f := t_curr) (Finset.mem_univ a'); dsimp [k]; omega
    have hz_reach_s₀ : z_t t ∈ Reach_s₀ := by
      change ReflTransGen D_res.Adj (srcOf a₀) (z_t t)
      rw [← ht_eq]; exact hz_reach t
    have hz_mem : z_t t ∈ U_res := ⟨hz_reach_s₀, hz_false t,
      Set.mem_iUnion.mpr ⟨a', j' - t_curr a', by rw [← hjeq]; exact congrArg (r a') (by omega)⟩⟩
    have := hm_bd a' j' ⟨z_t t, hz_mem, hjeq.symm⟩
    have := Finset.le_sup (f := m_bd) (Finset.mem_univ a')
    have ht_lt : Finset.univ.sup m_bd < t := not_le.mp ht_gt
    dsimp [k] at hj'; omega
  have hU_res_walk : ∀ u ∈ U_res, Nonempty (TauCeti.ArrowWalk D_res'.AdjHom s₀ u) := fun u hu ↦ by
    rw [Digraph.nonempty_arrowWalk_iff_reflTransGen]
    have hrt : ReflTransGen D_res.Adj s₀ u := hu.1
    clear hu
    induction hrt with
    | refl => exact .refl
    | @tail b c hsb hbc ih => exact ih.tail ⟨hsb, hsb.tail hbc, hbc⟩
  rcases Digraph.exists_outComb_or_subdividedOutStar D_res' hU_res_inf hU_res_walk with
    ⟨C, T_teeth, hT_sub, hC⟩ | ⟨H_star, c, L, hL_sub, hstar⟩
  · -- Case B: Out-comb in `D_res'` rooted at `s₀`
    rcases hC with ⟨_, hT_inf, R_sp, P_t, _, hR_ray, hs₀_R, hs₀_in, _, hP_ab, hP_disj⟩
    let A_sub : ParamRay D_res' := (paramRayEquiv D_res').symm ⟨R_sp, hR_ray⟩
    have hA_sub_eq : A_sub.toSubgraph = R_sp :=
      congrArg Subtype.val ((paramRayEquiv D_res').apply_symm_apply ⟨R_sp, hR_ray⟩)
    let A : ParamRay D_res := ⟨A_sub.toFun, A_sub.injective', fun n ↦ (A_sub.adj' n).2.2⟩
    have hA0 : A 0 = s₀ := ((isRay_startVertex_iff A_sub s₀).mp (hA_sub_eq ▸ ⟨hs₀_R, hs₀_in⟩)).symm
    obtain ⟨R_del, R_split, hR_even, hR_odd, hR_start, hR_disj, hR_to_A⟩ :=
      extract_disjoint_rays_from_spine hr'_inj a₀ A hA0
    let R : Option (Fin d) → ParamRay D := fun b ↦
      ⟨(R_del b).toFun, (R_del b).injective', fun n ↦ ((R_del b).adj' n).2.2⟩
    have hR_mem : ∀ b : Option (Fin d), (R b).toSubgraph ∈ ω.rays := fun b ↦ by
      have hdom_ex : ∃ astar : Fin d, RayDominates D (R b).toSubgraph (r astar).toSubgraph := by
        by_cases hinf_inter : ((R b).toSubgraph.verts ∩ U_r').Infinite
        · have hex_a : ∃ astar : Fin d,
              ((R b).toSubgraph.verts ∩ (r astar).toSubgraph.verts).Infinite := by
            by_contra hall; push Not at hall
            exact hinf_inter ((Set.finite_iUnion hall).subset fun v ⟨hvR, hvU⟩ ↦ by
              rcases Set.mem_iUnion.mp (hUr'_sub hvU) with ⟨a, hva⟩
              exact Set.mem_iUnion.mpr ⟨a, hvR, hva⟩)
          rcases hex_a with ⟨astar, hastar⟩; exact ⟨astar, RayDominates.of_infinite_inter hastar⟩
        · obtain ⟨N₀, _, hN₀_disj⟩ :=
            exists_paramRay_tail_disjoint_finite (R b) (Set.not_infinite.mp hinf_inter) 0
          have hnotUr' : ∀ m ≥ 2 * N₀, (R_split b m).1.1 ∉ U_r' := fun m hm hmem ↦ by
            have hval : (R_split b m).1.1 = R b (m / 2) := by
              rcases Nat.even_or_odd' m with ⟨q, rfl | rfl⟩
              · rw [Nat.mul_div_right q (by norm_num)]; exact (hR_even b q).symm
              · rw [show (2 * q + 1) / 2 = q by omega]; exact (hR_odd b q).symm
            exact Set.disjoint_left.mp hN₀_disj (by
              rw [ParamRay.rayTail_eq]; exact ⟨m / 2 - N₀, congrArg (R b) (by omega)⟩)
              ⟨⟨m / 2, rfl⟩, hval ▸ hmem⟩
          rcases hR_to_A b (2 * N₀) (hnotUr' (2 * N₀) le_rfl) with ⟨M₀, hM₀_eq, _⟩
          have htail_eq : ∀ j : ℕ, A (M₀ + j) = R_split b (2 * N₀ + j) := fun j ↦ by
            induction j with
            | zero => exact hM₀_eq
            | succ s ih =>
              rcases hR_to_A b (2 * N₀ + s) (hnotUr' _ (by omega)) with ⟨idx, h1, h2⟩
              have : idx = M₀ + s := A.injective' (h1.trans ih.symm); subst this; exact h2
          choose p_t hp_t_eq hp_t_s hp_t_e _ using hP_ab
          have hbad_init : {t : T_teeth | (p_t t).startVertex ∈ A '' Set.Iio M₀}.Finite := by
            refine (finite_hit_of_pairwise_inter_sub (P := fun t : T_teeth ↦ (P_t t).verts)
              (K := ∅) ((Set.finite_lt_nat M₀).image A)
              (fun _ _ hne ↦ Set.disjoint_iff.mp (hP_disj hne))).subset fun t ht ↦ ?_
            exact ⟨(p_t t).startVertex, hp_t_eq t ▸ ⟨0, rfl⟩, ht, Set.notMem_empty _⟩
          let T_good : Set T_teeth :=
            Set.univ \ {t : T_teeth | (p_t t).startVertex ∈ A '' Set.Iio M₀}
          have hT_good_inf : Infinite T_good := Set.infinite_coe_iff.mpr
            ((Set.infinite_univ_iff.mpr (Set.infinite_coe_iff.mpr hT_inf)).sdiff hbad_init)
          have hex_stop : ∀ t : T_good, ∃ (i_st : Fin ((p_t t.1).len + 1)) (a_st : Fin d),
              ((p_t t.1).toFun i_st).1.1 ∈ (r a_st).toSubgraph.verts ∧
              (∀ j : Fin i_st.1, D_split.Adj ((p_t t.1).toFun ⟨j.1, by omega⟩)
                ((p_t t.1).toFun ⟨j.1 + 1, by omega⟩)) := fun t ↦ by
            let S_hit : Finset (Fin ((p_t t.1).len + 1)) :=
              Finset.univ.filter fun i ↦ ((p_t t.1).toFun i).1.1 ∈ U_r'
            have hS_ne : S_hit.Nonempty := ⟨Fin.last _, Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, by
                change (p_t t.1).endVertex.1.1 ∈ U_r'
                rw [Set.mem_singleton_iff.mp (hp_t_e t.1)]; exact (hT_sub t.1.2).2.2⟩⟩
            let i_st := S_hit.min' hS_ne
            have hmin_mem := Finset.mem_filter.mp (Finset.min'_mem S_hit hS_ne)
            rcases Set.mem_iUnion.mp (hUr'_sub hmin_mem.2) with ⟨a_st, ha_st⟩
            refine ⟨i_st, a_st, ha_st, fun j ↦ ?_⟩
            have hj_notUr' : ((p_t t.1).toFun ⟨j.1, by omega⟩).1.1 ∉ U_r' := fun hm ↦
              not_lt_of_ge (Finset.min'_le S_hit ⟨j.1, by omega⟩
                (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)) j.2
            exact ((p_t t.1).adj' ⟨j.1, by omega⟩).2.2.elim (fun h ↦ h.1)
              (fun hrev ↦ (hj_notUr' (rayArc_mem_union hrev).2).elim)
          choose i_st a_st ha_st_mem hi_st_split using hex_stop
          obtain ⟨astar, hastar_inf⟩ := Finite.exists_infinite_fiber a_st
          refine ⟨astar, ?_⟩
          rw [rayDominates_iff_forall_finite_reachableAvoiding]
          intro F hF_fin
          let F_sp : Set (SplitVert r') := {x | x.1.1 ∈ F}
          have hF_sp_fin : F_sp.Finite :=
            ((hF_fin.prod Set.finite_univ).preimage Subtype.val_injective.injOn).subset
              fun _ hx ↦ ⟨hx, trivial⟩
          have hbad_F : {t : T_good | ((P_t t.1).verts ∩ F_sp).Nonempty}.Finite := by
            simpa only [Set.sdiff_empty] using finite_hit_of_pairwise_inter_sub
              (P := fun t : T_good ↦ (P_t t.1).verts) (K := ∅) hF_sp_fin
              (fun _ _ hne ↦ Set.disjoint_iff.mp (hP_disj fun h ↦ hne (Subtype.ext h)))
          obtain ⟨t₀, ht₀_a, ht₀_notF⟩ :=
            ((Set.infinite_coe_iff.mp hastar_inf).sdiff hbad_F).nonempty
          have ht₀_av : ∀ i : Fin ((p_t t₀.1).len + 1), ((p_t t₀.1).toFun i).1.1 ∉ F :=
            fun i hiF ↦ ht₀_notF ⟨_, hp_t_eq t₀.1 ▸ ⟨i, rfl⟩, hiF⟩
          have hs_R : (p_t t₀.1).startVertex.1.1 ∈ (R b).toSubgraph.verts := by
            have hs_A : (p_t t₀.1).startVertex ∈ A.toSubgraph.verts := by
              change (p_t t₀.1).startVertex ∈ A_sub.toSubgraph.verts
              rw [hA_sub_eq]; exact hp_t_s t₀.1
            rcases hs_A with ⟨idx, hidx⟩
            obtain ⟨δ, rfl⟩ := Nat.exists_eq_add_of_le (show M₀ ≤ idx by
              by_contra hlt; exact t₀.2.2 ⟨idx, not_le.mp hlt, hidx⟩)
            rw [← hidx, htail_eq δ]
            rcases Nat.even_or_odd' (2 * N₀ + δ) with ⟨q, hq | hq⟩
            · exact ⟨q, hq ▸ hR_even b q⟩
            · exact ⟨q, hq ▸ hR_odd b q⟩
          exact ⟨(p_t t₀.1).startVertex.1.1, ⟨hs_R, ht₀_av 0⟩,
            ((p_t t₀.1).toFun (i_st t₀)).1.1, ⟨ht₀_a ▸ ha_st_mem t₀, ht₀_av (i_st t₀)⟩,
            split_walk_to_reachableAvoiding (fun j : Fin ((i_st t₀).1 + 1) ↦
              (p_t t₀.1).toFun ⟨j.1, by omega⟩) (hi_st_split t₀) (fun _ ↦ ht₀_av _)⟩
      rcases hdom_ex with ⟨astar, hdom⟩
      let η : D.End := End.mk (R b).toSubgraph (.inl (R b).isRay_toSubgraph)
      have hη_mem : (R b).toSubgraph ∈ η.rays :=
        ⟨(R b).isRay_toSubgraph, .inl (R b).isRay_toSubgraph, rfl⟩
      have hη_le : η ≤ ω := by
        rcases hr_mem astar with ⟨_, _, hmk⟩; rw [← hmk]; exact (End.mk_le_mk_iff _ _).mpr hdom
      by_cases hη_eq : η = ω
      · rw [← hη_eq]; exact hη_mem
      · exfalso
        have hη_strict : η ∈ strictlyDominatedRayEnds ω :=
          ⟨lt_of_le_of_ne hη_le hη_eq, by
            have h1 : ({(R b).toSubgraph} : Set (Subgraph D)).encard ≤ η.inDegree :=
              le_trans (le_iSup (fun _ : ({(R b).toSubgraph} : Set (Subgraph D)).Pairwise
                Subgraph.VertexDisjoint ↦ ({(R b).toSubgraph} : Set (Subgraph D)).encard)
                (Set.pairwise_singleton _ _))
                (le_iSup₂ (f := fun (G : Set (Subgraph D)) (_ : G ⊆ η.rays) ↦
                  ⨆ (_ : G.Pairwise Subgraph.VertexDisjoint), G.encard)
                  {(R b).toSubgraph} (Set.singleton_subset_iff.mpr hη_mem))
            simpa using h1⟩
        let a_par := b.getD a₀
        have hwalk : ReflTransGen (Subgraph.deleteVertices D S).Adj (r a_par 0) (R b 0) :=
          (reachableAvoiding_to_reflTransGen_deleteVertices (paramRay_avoid_step_walk (r a_par)
            (Nat.zero_le (t_curr a_par)) fun s _ _ ↦ hr_notS a_par s)).tail (hR_start b)
        obtain ⟨q, _, hq0, hq_sub, hq_end⟩ := exists_ray_starting_at_of_walk_to_ray
          (H := Subgraph.deleteVertices D S) (hr_notS a_par 0) hwalk (R b) ⟨0, rfl⟩
        obtain ⟨s, hs_q, hs_S⟩ := hS_sep_ends a_par η hη_strict q.toSubgraph
          ⟨q.isRay_toSubgraph, .inl q.isRay_toSubgraph, hq_end⟩
          ⟨r a_par 0, ⟨0, hq0⟩, hq0 ▸ ((isRay_startVertex_iff q (q 0)).mpr rfl).2, ⟨0, rfl⟩⟩
        rcases hq_sub hs_q with hdel | htail
        · exact hdel hs_S
        · rcases ((R b).toSubgraph.rayTail_le _).1 htail with ⟨n, rfl⟩
          exact ((R_del b).adj' n).1 hs_S
    let ℱ : Set (Subgraph D) := Set.range fun b : Option (Fin d) ↦ (R b).toSubgraph
    have hinj_R : Function.Injective (fun b : Option (Fin d) ↦ (R b).toSubgraph) := by
      intro b₁ b₂ hab; dsimp only at hab; by_contra hne
      have hdisj : Disjoint (R b₁).toSubgraph.verts (R b₂).toSubgraph.verts := hR_disj hne
      rw [hab] at hdisj
      exact (Set.range_nonempty (R b₂)).ne_empty (_root_.disjoint_self.mp hdisj)
    have hle : ((d + 1 : ℕ) : ℕ∞) ≤ ω.inDegree := by
      have hcard : ℱ.encard = ((d + 1 : ℕ) : ℕ∞) := by
        rw [hinj_R.encard_range]; simp
      rw [← hcard]
      refine le_trans (le_iSup (fun _ : ℱ.Pairwise Subgraph.VertexDisjoint ↦ ℱ.encard) ?_)
        (le_iSup₂ (f := fun (G : Set (Subgraph D)) (_ : G ⊆ ω.rays) ↦
          ⨆ (_ : G.Pairwise Subgraph.VertexDisjoint), G.encard) ℱ
          (by rintro _ ⟨b, rfl⟩; exact hR_mem b))
      rintro _ ⟨b₁, rfl⟩ _ ⟨b₂, rfl⟩ hne
      exact hR_disj fun h ↦ hne (congrArg (fun x : Option (Fin d) ↦ (R x).toSubgraph) h)
    rw [hd_eq] at hle; exact Nat.not_succ_le_self d (Nat.cast_le.mp hle)
  · -- Case A: Subdivided infinite out-star in `D_res'` with center `c` and leaves `L ⊆ U_res`
    rcases hstar with ⟨hL_inf, hc_not_L, P, _, hP_ab, hP_inter⟩
    choose p_ℓ hp_eq hp_s hp_e _ using hP_ab
    have hp_pos : ∀ ℓ : L, 0 < (p_ℓ ℓ).len := fun ℓ ↦ by
      by_contra h0; have hlen0 : (p_ℓ ℓ).len = 0 := Nat.eq_zero_of_not_pos h0
      have heq_se : (p_ℓ ℓ).startVertex = (p_ℓ ℓ).endVertex :=
        congrArg (p_ℓ ℓ).toFun (Fin.ext (show (0 : ℕ) = (p_ℓ ℓ).len by omega))
      exact hc_not_L (((Set.mem_singleton_iff.mp (hp_s ℓ)).symm.trans
        (heq_se.trans (Set.mem_singleton_iff.mp (hp_e ℓ)))) ▸ ℓ.2)
    have hL_coe_inf : Infinite L := Set.infinite_coe_iff.mpr hL_inf
    obtain ⟨ℓ_any⟩ := hL_coe_inf.nonempty
    have hc_reach : c ∈ Reach_s₀ :=
      (Set.mem_singleton_iff.mp (hp_s ℓ_any)) ▸ ((p_ℓ ℓ_any).adj' ⟨0, hp_pos ℓ_any⟩).1
    have hc_true : c.1.2 = true := by
      by_contra hcf; have hcb : c.1.2 = false := Bool.eq_false_iff.mpr hcf
      have hout_fin : {y : SplitVert r' | D_res.Adj c y}.Finite := by
        have h1 : {y : SplitVert r' | D_split.Adj c y}.Finite :=
          Set.Subsingleton.finite fun _ hy₁ _ hy₂ ↦
            hy₁.elim (fun ⟨_, hb1, hv1⟩ ↦ hy₂.elim (fun ⟨_, hb2, hv2⟩ ↦
              Subtype.ext (Prod.ext (hv1.symm.trans hv2) (hb1.trans hb2.symm)))
              (fun h ↦ Bool.noConfusion (hcb.symm.trans h.1)))
              (fun h ↦ Bool.noConfusion (hcb.symm.trans h.1))
        have h2 : {y : SplitVert r' | rayArc r' y c}.Finite :=
          Set.Subsingleton.finite fun _ hy₁ _ hy₂ ↦
            hy₁.elim (fun ⟨a₁, j₁, hy1, hc1⟩ ↦ hy₂.elim (fun ⟨a₂, j₂, hy2, hc2⟩ ↦ by
              rcases hr'_inj _ _ _ _ ((congrArg Prod.fst hc1).symm.trans (congrArg Prod.fst hc2))
                with ⟨rfl, hj⟩
              have hj_eq : j₁ = j₂ := by omega
              subst hj_eq; exact Subtype.ext (hy1.trans hy2.symm))
              (fun ⟨_, _, _, hc2⟩ ↦ Bool.noConfusion (hcb.symm.trans (congrArg Prod.snd hc2))))
              (fun ⟨_, _, _, hc1⟩ ↦ Bool.noConfusion (hcb.symm.trans (congrArg Prod.snd hc1)))
        exact (h1.union h2).subset fun _ hy ↦ hy.elim (fun h ↦ Or.inl h.1) Or.inr
      let wFn : L → SplitVert r' := fun ℓ ↦ (p_ℓ ℓ).toFun ⟨1, by have := hp_pos ℓ; omega⟩
      have hw_inj : Function.Injective wFn := fun ℓ₁ ℓ₂ heq ↦ by
        by_contra hne
        have hm : wFn ℓ₁ ∈ (P ℓ₁).verts ∩ (P ℓ₂).verts :=
          ⟨hp_eq ℓ₁ ▸ ⟨_, rfl⟩, hp_eq ℓ₂ ▸ ⟨_, heq.symm⟩⟩
        rw [hP_inter hne, Set.mem_singleton_iff] at hm
        have := congrArg Fin.val ((p_ℓ ℓ₁).injective'
          (hm.trans (Set.mem_singleton_iff.mp (hp_s ℓ₁)).symm))
        dsimp at this; omega
      exact (Set.infinite_range_of_injective hw_inj) (hout_fin.subset fun _ ⟨ℓ, hℓ⟩ ↦ hℓ ▸
        (Set.mem_singleton_iff.mp (hp_s ℓ)) ▸ ((p_ℓ ℓ).adj' ⟨0, hp_pos ℓ⟩).2.2)
    have hc_dom : c.1.1 ∈ weakDominatingVertices ω := by
      rw [weakDominatingVertices_def]
      refine ⟨⟨(r ⟨0, hd_pos⟩).toSubgraph, hr_mem ⟨0, hd_pos⟩⟩,
        infiniteFan_union_rays_to_ray r hr_mem
          ((Digraph.exists_infiniteFan_iff ..).mpr fun F hF_fin hcF ↦ ?_)⟩
      let F_bad : Set (SplitVert r') := {x | x.1.1 ∈ F ∪ {c.1.1}}
      have hF_bad_fin : F_bad.Finite :=
        (((hF_fin.union (Set.finite_singleton _)).prod Set.finite_univ).preimage
          Subtype.val_injective.injOn).subset fun _ hx ↦ ⟨hx, trivial⟩
      have hbad_pet : {ℓ : L | ((P ℓ).verts ∩ (F_bad \ {c})).Nonempty}.Finite :=
        finite_hit_of_pairwise_inter_sub hF_bad_fin fun _ _ hne ↦ (hP_inter hne).subset
      obtain ⟨ℓ₀, hℓ₀⟩ := ((Set.infinite_univ_iff.mpr hL_coe_inf).sdiff hbad_pet).nonempty
      let p₀ := p_ℓ ℓ₀
      have hp₀_s : p₀.toFun 0 = c := Set.mem_singleton_iff.mp (hp_s ℓ₀)
      have hp₀_notBad : ∀ i : Fin (p₀.len + 1), p₀.toFun i ∉ F_bad \ {c} :=
        fun i hiB ↦ hℓ₀.2 ⟨_, hp_eq ℓ₀ ▸ ⟨i, rfl⟩, hiB⟩
      let S_hit : Finset (Fin (p₀.len + 1)) :=
        Finset.univ.filter fun i ↦ 0 < i.1 ∧ (p₀.toFun i).1.1 ∈ U_r'
      have hS_ne : S_hit.Nonempty := ⟨Fin.last p₀.len, Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hp_pos ℓ₀, by
          change p₀.endVertex.1.1 ∈ U_r'
          rw [Set.mem_singleton_iff.mp (hp_e ℓ₀)]; exact (hL_sub ℓ₀.2).2.2⟩⟩
      let i_st := S_hit.min' hS_ne
      have hi_pos : 0 < i_st.1 := (Finset.mem_filter.mp (Finset.min'_mem S_hit hS_ne)).2.1
      have hi_Ur' : (p₀.toFun i_st).1.1 ∈ U_r' :=
        (Finset.mem_filter.mp (Finset.min'_mem S_hit hS_ne)).2.2
      have hi_split : ∀ j : Fin i_st.1,
          D_split.Adj (p₀.toFun ⟨j.1, by omega⟩) (p₀.toFun ⟨j.1 + 1, by omega⟩) := fun j ↦ by
        rcases (p₀.adj' ⟨j.1, by omega⟩).2.2 with ⟨hsp, _⟩ | hrev
        · exact hsp
        · by_cases hj0 : j.1 = 0
          · have h0 : p₀.toFun (⟨j.1, by omega⟩ : Fin p₀.len).castSucc = c := by
              rw [show (⟨j.1, by omega⟩ : Fin p₀.len).castSucc = 0 from Fin.ext hj0]; exact hp₀_s
            rw [h0] at hrev
            rcases hrev with ⟨_, _, _, hc2⟩ | ⟨_, _, hy, hc2⟩
            · exact Bool.noConfusion ((congrArg Prod.snd hc2).symm.trans hc_true)
            · exact (hp₀_notBad ⟨j.1 + 1, by omega⟩ ⟨Or.inr ((congrArg Prod.fst hy).trans
                (congrArg Prod.fst hc2).symm), fun h ↦
                Bool.noConfusion ((congrArg Prod.snd hy).symm.trans (h ▸ hc_true))⟩).elim
          · exact (not_lt_of_ge (Finset.min'_le S_hit ⟨j.1, by omega⟩ (Finset.mem_filter.mpr
              ⟨Finset.mem_univ _, Nat.pos_of_ne_zero hj0, (rayArc_mem_union hrev).2⟩)) j.2).elim
      have hi_ne_c : (p₀.toFun i_st).1.1 ≠ c.1.1 := fun heq ↦ hp₀_notBad i_st
        ⟨Or.inr heq, fun h ↦ by
          have hv := congrArg Fin.val (p₀.injective' (h.trans hp₀_s.symm))
          dsimp at hv; omega⟩
      have hi_av : ∀ j : Fin (i_st.1 + 1), (p₀.toFun ⟨j.1, by omega⟩).1.1 ∉ F := fun j hjF ↦ by
        by_cases hjc : p₀.toFun ⟨j.1, by omega⟩ = c
        · exact hcF (hjc ▸ hjF)
        · exact hp₀_notBad ⟨j.1, by omega⟩ ⟨Or.inl hjF, hjc⟩
      refine ⟨(p₀.toFun i_st).1.1, ⟨hUr'_sub hi_Ur', hi_ne_c⟩, ?_⟩
      simpa [hp₀_s] using split_walk_to_reachableAvoiding
        (fun j : Fin (i_st.1 + 1) ↦ p₀.toFun ⟨j.1, by omega⟩) hi_split hi_av
    obtain ⟨p_c, -, hp_cs, hp_ce⟩ :=
      Subgraph.exists_paramDipath_of_reflTransGen (H := (⊤ : Subgraph D_res))
        (Set.mem_univ s₀) (reflTransGen_mono_rel (fun _ _ h ↦ h) hc_reach)
    let S_last : Finset (Fin (p_c.len + 1)) :=
      Finset.univ.filter fun i ↦ (p_c.toFun i).1.1 ∈ U_r'
    have hS_last_ne : S_last.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      change p_c.startVertex.1.1 ∈ U_r'; rw [hp_cs]; exact Set.mem_iUnion.mpr ⟨a₀, 0, rfl⟩⟩⟩
    let i_last := S_last.max' hS_last_ne
    rcases Set.mem_iUnion.mp (Finset.mem_filter.mp (Finset.max'_mem S_last hS_last_ne)).2
      with ⟨a₁, j₁, hj₁⟩
    have hwalk_suf : ∀ (δ : ℕ) (hδ : i_last.1 + δ < p_c.len + 1),
        ReflTransGen D_del.Adj (p_c.toFun i_last).1.1 (p_c.toFun ⟨i_last.1 + δ, hδ⟩).1.1 := by
      intro δ; induction δ with
      | zero => intro _; exact .refl
      | succ s ih =>
        intro hs; have hprev := ih (by omega)
        have hnotUr' : (p_c.toFun ⟨i_last.1 + s + 1, hs⟩).1.1 ∉ U_r' := fun hm ↦
          not_lt_of_ge (Finset.le_max' S_last ⟨i_last.1 + s + 1, hs⟩
            (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩))
            (Fin.lt_def.mpr (show i_last.1 < i_last.1 + s + 1 by omega))
        rcases p_c.adj' ⟨i_last.1 + s, by omega⟩ with ⟨⟨_, _, heq⟩ | ⟨_, _, _, hdel⟩, _⟩ | hrev
        · exact heq ▸ hprev
        · exact hprev.tail hdel
        · exact (hnotUr' (rayArc_mem_union hrev).1).elim
    have hreach_c : ReflTransGen D_del.Adj (r a₁ 0) c.1.1 := by
      have h0_j : ReflTransGen D_del.Adj (r a₁ 0) (r' a₁ j₁) :=
        reachableAvoiding_to_reflTransGen_deleteVertices
          (paramRay_avoid_step_walk (r a₁) (Nat.zero_le _) fun s _ _ ↦ hr_notS a₁ s)
      have hto_c := hwalk_suf (p_c.len - i_last.1) (by omega)
      rw [show (⟨i_last.1 + (p_c.len - i_last.1), by omega⟩ : Fin (p_c.len + 1)) =
        Fin.last p_c.len from Fin.ext (by dsimp [Fin.last]; omega)] at hto_c
      exact h0_j.trans (hj₁ ▸ (show p_c.toFun (Fin.last p_c.len) = c from hp_ce) ▸ hto_c)
    obtain ⟨P_dom, hP_dom_ab, hP_dom_le⟩ := exists_abDipath_of_walk
      (H := Subgraph.deleteVertices D S)
      (A := (r a₁).toSubgraph.verts) (B := weakDominatingVertices ω)
      ⟨0, rfl⟩ (hr_notS a₁ 0) hc_dom hreach_c
    obtain ⟨s, hsP, hsS⟩ := hS_sep_dom a₁ P_dom hP_dom_ab
    exact hP_dom_le.1 hsP hsS

end WeakExhaustingCut
end Papers.arxiv_2412_01514
