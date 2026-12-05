module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tung Nguyen, Alex Scott, Paul Seymour,
   "Trees and near-linear stable sets", arXiv:2409.09397, https://arxiv.org/abs/2409.09397, DOI:
   https://doi.org/10.1007/s00493-025-00177-9. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_09397.BroomDegeneracy
public import Papers.arxiv_2409_09397.GraphLemmas

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Broom Expansion Lemma

Formalizes the broom expansion lemma from Section 3 of
Nguyen–Scott–Seymour, *Trees and near-linear stable sets* (`arXiv:2409.09397`).

## Source correspondence

Corresponds to `paper.tex` (`arXiv:2409.09397`):
- Section 3 (`\label{lem:broomexp}`, lines 639–763): `exists_rootedBroom_or_relDegenerate`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2409_09397

open SimpleGraph Finset

section BroomExpansion

private def valEmb {V : Type*} (s : Set V) : s ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
private noncomputable abbrev preVal {V : Type*} (s : Set V) (X : Finset V) : Finset s :=
  X.preimage Subtype.val Subtype.val_injective.injOn

private lemma mem_map_val_iff {V : Type*} {s : Set V} {A : Finset s} {x : V} :
    x ∈ A.map (valEmb s) ↔ ∃ hx : x ∈ s, ⟨x, hx⟩ ∈ A := by
  simp only [mem_map, valEmb, Function.Embedding.coeFn_mk]
  exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨h ▸ a.2, by rwa [show (⟨x, h ▸ a.2⟩ : s) = a from Subtype.ext h.symm]⟩,
    fun ⟨hx, ha⟩ ↦ ⟨⟨x, hx⟩, ha, rfl⟩⟩

private abbrev BroomExpSub {V : Type*} (G : SimpleGraph V) (k : ℕ) (d : ℝ) (w : V → ℝ) : Prop :=
  ∀ S : Finset V, (G.induce (S : Set V)).cliqueNum < k →
    ∃ I : Finset V, I ⊆ S ∧ G.IsIndepSet (I : Set V) ∧ (∑ u ∈ S, w u) / d ≤ ∑ u ∈ I, w u

private def BroomExpConc {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k ℓ m : ℕ) (d : ℝ) (w : V → ℝ) (v : V) : Prop :=
  HasRootedBroom G v ℓ m ∨
  ∃ X Y : Finset V, Disjoint X Y ∧ v ∉ X ∧ v ∉ Y ∧
    (∑ u ∈ X ∪ Y, w u) / (d * (2 : ℝ) ^ (2 * ℓ)) ≤ ∑ u ∈ X, w u ∧
    ∑ u ∈ G.neighborFinset v, w u ≤ ∑ u ∈ X ∪ Y, w u ∧
    IsRelDegenerate (G.induce (((insert v Y : Finset V) : Set V)ᶜ)) (preVal _ X) (k ^ m)

private def BroomExpInd.{u} (k m : ℕ) (d : ℝ) (ℓ : ℕ) : Prop :=
  ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
    G.cliqueNum ≤ k → ∀ {w : V → ℝ}, (∀ u, 0 ≤ w u) → BroomExpSub G k d w →
    ∀ v : V, BroomExpConc G k ℓ m d w v

private lemma isRelDegenerate_induce_nested_right {V : Type*} {G : SimpleGraph V}
    {s₁ s₂ : Set V} [Fintype s₂] {t₁ : Set s₁} [Fintype t₁] {X₁ : Finset t₁} {X₂ : Finset s₂}
    {d : ℕ} (h12 : ∀ a : t₁, a.1.1 ∈ s₂) (h21 : ∀ b : s₂, ∃ h : b.1 ∈ s₁, (⟨b.1, h⟩ : s₁) ∈ t₁)
    (hX : ∀ a : t₁, a ∈ X₁ ↔ ⟨a.1.1, h12 a⟩ ∈ X₂)
    (h : IsRelDegenerate ((G.induce s₁).induce t₁) X₁ d) : IsRelDegenerate (G.induce s₂) X₂ d :=
  isRelDegenerate_of_iso ⟨⟨fun a ↦ ⟨a.1.1, h12 a⟩,
    fun b ↦ ⟨⟨b.1, (h21 b).1⟩, (h21 b).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun {_ _} ↦ Iff.rfl⟩ hX h

private lemma isRelDegenerate_induce_nested_both {V : Type*} {G : SimpleGraph V}
    {s₁ s₂ : Set V} {t₁ : Set s₁} {t₂ : Set s₂} [Fintype t₁] [Fintype t₂]
    {X₁ : Finset t₁} {X₂ : Finset t₂} {d : ℕ}
    (h12 : ∀ a : t₁, ∃ h : a.1.1 ∈ s₂, (⟨a.1.1, h⟩ : s₂) ∈ t₂)
    (h21 : ∀ b : t₂, ∃ h : b.1.1 ∈ s₁, (⟨b.1.1, h⟩ : s₁) ∈ t₁)
    (hX : ∀ a : t₁, a ∈ X₁ ↔ ⟨⟨a.1.1, (h12 a).1⟩, (h12 a).2⟩ ∈ X₂)
    (h : IsRelDegenerate ((G.induce s₁).induce t₁) X₁ d) :
    IsRelDegenerate ((G.induce s₂).induce t₂) X₂ d :=
  isRelDegenerate_of_iso ⟨⟨fun a ↦ ⟨⟨a.1.1, (h12 a).1⟩, (h12 a).2⟩,
    fun b ↦ ⟨⟨b.1, (h21 b).1⟩, (h21 b).2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩, fun {_ _} ↦ Iff.rfl⟩ hX h

private lemma cliqueNum_induce_lt_of_subset_neighborFinset {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ} (hω : G.cliqueNum ≤ k)
    {x : V} {C : Finset V} (hC : C ⊆ G.neighborFinset x) :
    (G.induce (C : Set V)).cliqueNum < k := by
  classical
  obtain ⟨K, hK⟩ := (G.induce (C : Set V)).exists_isNClique_cliqueNum
  have hx_not : x ∉ K.map (valEmb _) := fun h ↦
    G.loopless.irrefl x ((G.mem_neighborFinset x x).mp (hC (mem_map_val_iff.mp h).1))
  have hK'_cl : G.IsClique ((insert x (K.map (valEmb _)) : Finset V) : Set V) := by
    intro a ha b hb h
    simp only [coe_insert, coe_map, valEmb, Function.Embedding.coeFn_mk, Set.mem_insert_iff,
      Set.mem_image, mem_coe] at ha hb
    rcases ha with rfl | ⟨u, hu, rfl⟩ <;> rcases hb with rfl | ⟨u', hu', rfl⟩
    · exact absurd rfl h
    · exact (G.mem_neighborFinset _ _).mp (hC u'.2)
    · exact ((G.mem_neighborFinset _ _).mp (hC u.2)).symm
    · exact hK.1 hu hu' fun heq ↦ h (congrArg Subtype.val heq)
  have hle : (G.induce (C : Set V)).cliqueNum + 1 ≤ G.cliqueNum := by
    rw [← hK.2, ← card_map (valEmb _), ← card_insert_of_notMem hx_not]
    exact hK'_cl.card_le_cliqueNum
  omega

private lemma hsub_induce {V : Type*} {G : SimpleGraph V} {k : ℕ} {d : ℝ} {w : V → ℝ}
    (hsub : BroomExpSub G k d w) (s : Set V) : BroomExpSub (G.induce s) k d (fun u ↦ w u.1) := by
  classical
  intro S hS; let S' : Finset V := S.map (valEmb s)
  let iso : (G.induce s).induce (S : Set s) ≃g G.induce (S' : Set V) :=
    ⟨⟨fun x ↦ ⟨x.1.1, mem_map.mpr ⟨x.1, x.2, rfl⟩⟩,
      fun y ↦ ⟨⟨y.1, (mem_map_val_iff.mp y.2).1⟩, (mem_map_val_iff.mp y.2).2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩, fun {_ _} ↦ Iff.rfl⟩
  obtain ⟨I', hI'S', hI'ind, hI'w⟩ := hsub S' (by rwa [← cliqueNum_congr iso])
  let I : Finset s := preVal s I'
  have hI_map : I.map (valEmb s) = I' := by
    ext x; rw [mem_map_val_iff]
    exact ⟨fun ⟨_, hx⟩ ↦ mem_preimage.mp hx,
      fun hx ↦ ⟨(mem_map_val_iff.mp (hI'S' hx)).1, mem_preimage.mpr hx⟩⟩
  refine ⟨I, fun u hu ↦ (mem_map_val_iff.mp (hI'S' (mem_preimage.mp hu))).2,
    fun _ ha _ hb hab hadj ↦ hI'ind (mem_preimage.mp ha) (mem_preimage.mp hb)
      (fun h ↦ hab (Subtype.ext h)) hadj, ?_⟩
  have h1 : ∑ u ∈ S', w u = ∑ u ∈ S, w u.1 := sum_map S _ w
  have h2 : ∑ u ∈ I', w u = ∑ u ∈ I, w u.1 := by rw [← hI_map, sum_map]; rfl
  rwa [← h1, ← h2]

private lemma extend_induced_path {V : Type*} {G : SimpleGraph V} {i : ℕ}
    (P : pathGraph (i + 1) ↪g G) {u : V} (hnot : ∀ r : Fin (i + 1), P r ≠ u)
    (hadj : G.Adj (P (Fin.last i)) u) (hno : ∀ r : Fin (i + 1), r.val < i → ¬G.Adj (P r) u) :
    ∃ P' : pathGraph (i + 2) ↪g G,
      (∀ r : Fin (i + 1), P' (Fin.castSucc r) = P r) ∧ P' (Fin.last (i + 1)) = u := by
  let fn : Fin (i + 2) → V := fun r ↦ if hr : r.val < i + 1 then P ⟨r.val, hr⟩ else u
  have hside : ∀ (a : Fin (i + 2)) (ha : a.val < i + 1) (b : Fin (i + 2)), ¬b.val < i + 1 →
      (G.Adj (fn a) (fn b) ↔ (pathGraph (i + 2)).Adj a b) := fun a ha b hb ↦ by
    simp only [fn, ha, hb, ↓reduceDIte, pathGraph_adj]
    by_cases ha_eq : a.val = i
    · rw [show (⟨a.val, ha⟩ : Fin (i + 1)) = Fin.last i from Fin.ext (by simp [ha_eq])]
      simp only [hadj, true_iff]; omega
    · simp only [hno ⟨a.val, ha⟩ (by simp; omega), false_iff]; omega
  refine ⟨⟨⟨fn, fun a b hab ↦ ?_⟩, fun {a b} ↦ ?_⟩, fun r ↦ by
    change (if hr : r.val < i + 1 then P ⟨r.val, hr⟩ else u) = P r; simp [r.isLt], by simp [fn]⟩
  · by_cases ha : a.val < i + 1 <;> by_cases hb : b.val < i + 1 <;>
      simp only [fn, ha, hb, ↓reduceDIte] at hab
    · have hval := congrArg Fin.val (P.injective hab); exact Fin.ext hval
    · exact (hnot ⟨a.val, ha⟩ hab).elim
    · exact (hnot ⟨b.val, hb⟩ hab.symm).elim
    · exact Fin.ext (by omega)
  · change G.Adj (fn a) (fn b) ↔ (pathGraph (i + 2)).Adj a b
    by_cases ha : a.val < i + 1 <;> by_cases hb : b.val < i + 1
    · simp only [fn, ha, hb, ↓reduceDIte, P.map_rel_iff, pathGraph_adj]
    · exact hside a ha b hb
    · rw [adj_comm, (pathGraph (i + 2)).adj_comm]; exact hside b hb a ha
    · simp only [fn, ha, hb, ↓reduceDIte, pathGraph_adj]
      exact ⟨fun h ↦ (G.loopless.irrefl u h).elim, fun h ↦ by omega⟩

private lemma hasRootedBroom_zero_of_indepSet_neighbors {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {u : V} {M : Finset V} {m : ℕ}
    (hMind : G.IsIndepSet (M : Set V)) (hMcard : M.card = m) (hMadj : ∀ a ∈ M, G.Adj u a) :
    HasRootedBroom (G.induce ((insert u M : Finset V) : Set V)) ⟨u, mem_insert_self u M⟩ 0 m := by
  let eM : Fin m ≃ M := (finCongr hMcard.symm).trans M.equivFin.symm
  let fn : Fin 1 ⊕ Fin m → ((insert u M : Finset V) : Set V)
    | Sum.inl _ => ⟨u, mem_insert_self u M⟩ | Sum.inr t => ⟨(eM t).1, mem_insert_of_mem (eM t).2⟩
  have hne : ∀ t, (eM t).1 ≠ u := fun t h ↦ G.loopless.irrefl u (h ▸ hMadj _ (eM t).2)
  have h0 : ∀ a : Fin 1, a = 0 := fun a ↦ Fin.ext (by omega)
  rw [hasRootedBroom_iff]
  refine ⟨⟨⟨fn, fun x y h ↦ ?_⟩, fun {x y} ↦ ?_⟩, rfl⟩
  · rcases x with a | t₁ <;> rcases y with b | t₂
    · rw [h0 a, h0 b]
    · exact (hne t₂ (congrArg Subtype.val h).symm).elim
    · exact (hne t₁ (congrArg Subtype.val h)).elim
    · exact congrArg Sum.inr (eM.injective (Subtype.ext (Subtype.mk.inj h)))
  · rcases x with a | t₁ <;> rcases y with b | t₂
    · rw [h0 a, h0 b]; simp [fn]
    · rw [h0 a]; simpa [fn, Fin.last] using hMadj _ (eM t₂).2
    · rw [h0 b]; simpa [fn, Fin.last] using (hMadj _ (eM t₁).2).symm
    · simp only [fn, broomGraph_adj_inr_inr, iff_false]
      exact fun hadj ↦ hMind (eM t₁).2 (eM t₂).2 (fun h ↦ hadj.ne (Subtype.ext h)) hadj

private lemma isRelDegenerate_biUnion_fin :
    ∀ (n : ℕ) {W : Type*} [Fintype W] [DecidableEq W] {H : SimpleGraph W} {d : ℕ}
      (S : Fin n → Finset W),
      Pairwise (fun i j ↦ Disjoint (S i) (S j)) → (∀ i : Fin n, H.IsIndepSet (S i : Set W)) →
      (∀ i : Fin n, ∀ u ∈ S i, let _ := Classical.decRel H.Adj
        (univ.filter (fun w : W ↦
          H.Adj u w ∧ (w ∉ univ.biUnion S ∨ ∃ j : Fin n, i < j ∧ w ∈ S j))).card ≤ d) →
      IsRelDegenerate H (univ.biUnion S) d := by
  intro n; induction n with
  | zero => intro _ _ _ H d _ _ _ _; simpa using isRelDegenerate_empty H d
  | succ n ih =>
    intro W _ _ H d S hdisj hind hdeg
    let Srest : Fin n → Finset W := fun i ↦ S i.succ
    have hsplit : univ.biUnion S = S 0 ∪ univ.biUnion Srest := by
      ext w; simp only [mem_biUnion, mem_univ, true_and, mem_union, Srest]
      exact ⟨fun ⟨i, hi⟩ ↦ (Fin.eq_zero_or_eq_succ i).elim (fun h ↦ Or.inl (h ▸ hi))
        fun ⟨j, h⟩ ↦ Or.inr ⟨j, h ▸ hi⟩,
        fun h ↦ h.elim (fun h0 ↦ ⟨0, h0⟩) fun ⟨j, hj⟩ ↦ ⟨j.succ, hj⟩⟩
    have hdisj0 : Disjoint (S 0) (univ.biUnion Srest) := disjoint_left.mpr fun w hw0 hwR ↦ by
      obtain ⟨j, -, hj⟩ := mem_biUnion.mp hwR
      exact disjoint_left.mp (hdisj (Fin.succ_ne_zero j).symm) hw0 hj
    have h0 : IsRelDegenerate H (S 0) d := by
      rw [isRelDegenerate_def]
      refine ⟨(S 0).equivFin.symm, fun i ↦ (card_le_card_of_injOn id ?_
        fun _ _ _ _ h ↦ h).trans (hdeg 0 ((S 0).equivFin.symm i).1 ((S 0).equivFin.symm i).2)⟩
      intro w hw; simp only [mem_coe, mem_filter, mem_univ, true_and, id_eq] at hw ⊢
      refine ⟨hw.1, ?_⟩; by_cases hwU : w ∈ univ.biUnion S
      · obtain ⟨j, -, hj⟩ := mem_biUnion.mp hwU
        exact Or.inr ⟨j, Fin.pos_of_ne_zero (by
          rintro rfl; exact hind 0 ((S 0).equivFin.symm i).2 hj hw.1.ne hw.1), hj⟩
      · exact Or.inl hwU
    let S' : Fin n → Finset ((S 0 : Set W)ᶜ : Set W) := fun i ↦ preVal _ (Srest i)
    have hbiU' : univ.biUnion S' = preVal _ (univ.biUnion Srest) := by ext w; simp [S']
    have hrest : IsRelDegenerate (H.induce (S 0 : Set W)ᶜ) (univ.biUnion S') d := by
      refine ih S' (fun i j hij ↦ disjoint_left.mpr fun w h1 h2 ↦
          disjoint_left.mp (hdisj ((Fin.succ_injective n).ne hij))
            (mem_preimage.mp h1) (mem_preimage.mp h2))
        (fun i _ ha _ hb hab hadj ↦ hind i.succ (mem_preimage.mp ha)
          (mem_preimage.mp hb) (fun h ↦ hab (Subtype.ext h)) hadj) (fun i u hu ↦ ?_)
      refine (card_le_card_of_injOn Subtype.val ?_
        fun _ _ _ _ h ↦ Subtype.ext h).trans (hdeg i.succ u.1 (mem_preimage.mp hu))
      intro w hw; simp only [mem_coe, mem_filter, mem_univ, true_and] at hw ⊢
      refine ⟨hw.1, hw.2.elim (fun hwU' ↦ Or.inl fun hwU ↦ ?_)
        fun ⟨j, hij, hjw⟩ ↦ Or.inr ⟨j.succ, Fin.succ_lt_succ_iff.mpr hij, mem_preimage.mp hjw⟩⟩
      rw [hsplit, mem_union] at hwU
      exact hwU.elim w.2 fun hr ↦ hwU' (hbiU'.symm ▸ mem_preimage.mpr hr)
    rw [hbiU'] at hrest
    rw [hsplit]; exact isRelDegenerate_union hdisj0 h0 hrest

private lemma two_mul_le_two_pow_two_mul (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : 2 * ℓ ≤ 2 ^ (2 * ℓ) := by
  induction ℓ with
  | zero => omega
  | succ n ih =>
    rcases eq_or_ne n 0 with rfl | hn; · norm_num
    · have := ih (by omega); have : 2 ^ (2 * (n + 1)) = 4 * 2 ^ (2 * n) := by ring
      omega

private lemma two_mul_le_two_pow_two_mul_sub_two (j : ℕ) (hj : 2 ≤ j) :
    2 * j ≤ 2 ^ (2 * j - 2) := by
  obtain ⟨r, rfl⟩ : ∃ r, j = r + 2 := ⟨j - 2, by omega⟩
  induction r with
  | zero => norm_num
  | succ n ih =>
    have : 2 ^ (2 * (n + 1 + 2) - 2) = 4 * 2 ^ (2 * (n + 2) - 2) := by
      rw [show 2 * (n + 1 + 2) - 2 = (2 * (n + 2) - 2) + 2 by omega, pow_add]; ring
    omega

private lemma div_mul_two_pow_le {A B C d : ℝ} {ℓ : ℕ} (hd : 0 < d) (hB : 0 ≤ B)
    (hAB : A ≤ C * (d * B)) (hC : C ≤ (2 : ℝ) ^ (2 * ℓ)) :
    A / (d * (2 : ℝ) ^ (2 * ℓ)) ≤ B := by
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < d * (2 : ℝ) ^ (2 * ℓ))]
  exact hAB.trans ((mul_le_mul_of_nonneg_right hC (mul_nonneg hd.le hB)).trans_eq (by ring))

private lemma exists_broomLayers {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {w : V → ℝ} (hw : ∀ u, 0 ≤ w u) (v : V) :
    ∃ L J R : ℕ → Finset V,
      J 0 = ∅ ∧ (∀ i, L (i + 1) = ((R i).biUnion fun r ↦ G.neighborFinset r) \ insert v (J i)) ∧
      (∀ i, J (i + 1) = J i ∪ L (i + 1)) ∧ (∀ i, R i ⊆ L i) ∧ L 1 = G.neighborFinset v ∧
      (∀ i, Disjoint (L (i + 1)) (insert v (J i))) ∧ (∀ i, v ∉ J i) ∧
      (∀ {a b}, a ≤ b → J a ⊆ J b) ∧ (∀ {i}, 1 ≤ i → L i ⊆ J i) ∧ (∀ {i}, 1 ≤ i → v ∉ L i) ∧
      (∀ {a b}, a < b → Disjoint (L a) (L b)) ∧
      (∀ i, ∀ u ∈ R i, G.neighborFinset u ⊆ insert v (J (i + 1))) ∧
      (∀ i, ∑ u ∈ L (i + 1), w u < maxWeightedDegree G w → R i = L i) ∧
      (∀ i, ∀ u ∈ L i, ∃ P : pathGraph (i + 1) ↪g G, P 0 = v ∧ P (Fin.last i) = u ∧
        (∀ r : Fin (i + 1), r.val < i → P r ∈ R r.val) ∧
        (∀ r : Fin (i + 1), P r ∈ insert v (J i))) ∧
      (∀ j : ℕ, 1 ≤ j →
        (∀ t, 1 ≤ t → t < j →
          min (∑ u ∈ L t, w u) (maxWeightedDegree G w) ≤ ∑ u ∈ L (t + 1), w u) →
        ∑ u ∈ G.neighborFinset v, w u ≤ ∑ u ∈ L j, w u ∧
        ∑ u ∈ J (j - 1), w u ≤ 2 * ((j - 1 : ℕ) : ℝ) * ∑ u ∈ L j, w u) := by
  let Δ : ℝ := maxWeightedDegree G w
  let extN : Finset V → Finset V → Finset V := fun R F ↦ (R.biUnion fun r ↦ G.neighborFinset r) \ F
  let validR : Finset V → Finset V → Finset (Finset V) :=
    fun Li Ji ↦ Li.powerset.filter fun R ↦ ∑ u ∈ extN R (insert v Ji), w u ≤ 2 * Δ
  have hvalidR_ne : ∀ Li Ji, (validR Li Ji).Nonempty := fun Li Ji ↦ ⟨∅, mem_filter.mpr
    ⟨empty_mem_powerset Li, by simp [extN]; linarith [maxWeightedDegree_nonneg G hw]⟩⟩
  let ch := fun Li Ji ↦ exists_max_image (validR Li Ji) card (hvalidR_ne Li Ji)
  let layerPair : ℕ → Finset V × Finset V := Nat.rec ({v}, ∅) fun _ p ↦
    let Lnext := extN (ch p.1 p.2).choose (insert v p.2); (Lnext, p.2 ∪ Lnext)
  let L : ℕ → Finset V := fun i ↦ (layerPair i).1
  let J : ℕ → Finset V := fun i ↦ (layerPair i).2
  let R : ℕ → Finset V := fun i ↦ (ch (L i) (J i)).choose
  have hJ0 : J 0 = ∅ := rfl
  have hR_sub : ∀ i, R i ⊆ L i := fun i ↦
    mem_powerset.mp (mem_filter.mp (ch (L i) (J i)).choose_spec.1).1
  have hL_wt_le : ∀ i, ∑ u ∈ L (i + 1), w u ≤ 2 * Δ := fun i ↦
    (mem_filter.mp (ch (L i) (J i)).choose_spec.1).2
  have hextN_v : extN {v} (insert v (J 0)) = G.neighborFinset v := by
    ext u; simp only [extN, hJ0, singleton_biUnion, mem_sdiff, mem_neighborFinset, mem_insert,
      notMem_empty, or_false]; exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, h.ne'⟩⟩
  have hR0 : R 0 = {v} := eq_of_subset_of_card_le (hR_sub 0)
    (by simpa [R] using (ch (L 0) (J 0)).choose_spec.2 {v} (mem_filter.mpr
      ⟨mem_powerset.mpr Subset.rfl, by rw [hextN_v]
                                       linarith [sum_neighborFinset_le_maxWeightedDegree G w v,
                                         maxWeightedDegree_nonneg G hw]⟩))
  have hL1 : L 1 = G.neighborFinset v := by
    change extN (R 0) (insert v (J 0)) = _; rw [hR0, hextN_v]
  have hL_disj_J : ∀ i, Disjoint (L (i + 1)) (insert v (J i)) := fun _ ↦ sdiff_disjoint
  have hv_not_J : ∀ i, v ∉ J i := fun i ↦ by
    induction i with
    | zero => exact notMem_empty v
    | succ i hi =>
      change v ∉ J i ∪ L (i + 1); rw [mem_union]; push Not
      exact ⟨hi, fun hvL ↦ disjoint_left.mp (hL_disj_J i) hvL (mem_insert_self _ _)⟩
  have hJ_mono : ∀ {a b}, a ≤ b → J a ⊆ J b := fun hab ↦ by
    induction hab with
    | refl => exact Subset.refl _ | step _ ih => exact ih.trans subset_union_left
  have hL_sub_J : ∀ {i}, 1 ≤ i → L i ⊆ J i := fun {i} hi ↦ by
    obtain ⟨r, rfl⟩ : ∃ r, i = r + 1 := ⟨i - 1, by omega⟩; exact subset_union_right
  have hv_not_L : ∀ {i}, 1 ≤ i → v ∉ L i := fun hi hvL ↦ hv_not_J _ (hL_sub_J hi hvL)
  have hR_nb_sub : ∀ i, ∀ u ∈ R i, G.neighborFinset u ⊆ insert v (J (i + 1)) := fun i u hu y hy ↦ by
    by_cases hyJ : y ∈ insert v (J i)
    · exact insert_subset_insert v (hJ_mono (Nat.le_succ i)) hyJ
    · exact mem_insert_of_mem (hL_sub_J (Nat.succ_pos i)
        (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨u, hu, hy⟩, hyJ⟩))
  have hJ_sum : ∀ r, ∑ u ∈ J r, w u = ∑ t ∈ Icc 1 r, ∑ u ∈ L t, w u := fun r ↦ by
    induction r with
    | zero => simp [hJ0]
    | succ r ihr =>
      change ∑ u ∈ J r ∪ L (r + 1), w u = _
      rw [sum_union (((hL_disj_J r).symm).mono_left (subset_insert v _)),
        ihr, sum_Icc_succ_top (by omega)]
  refine ⟨L, J, R, hJ0, fun _ ↦ rfl, fun _ ↦ rfl, hR_sub, hL1, hL_disj_J, hv_not_J, hJ_mono,
    hL_sub_J, hv_not_L, fun {a b} hab ↦ ?_, hR_nb_sub, fun i hlt ↦ ?_, fun i ↦ ?_, fun j hj hg ↦ ?_⟩
  · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
    rcases eq_or_ne a 0 with rfl | ha0
    · exact disjoint_singleton_left.mpr (hv_not_L (Nat.succ_pos b'))
    · exact ((hL_disj_J b').symm).mono_left
        ((hL_sub_J (by omega)).trans ((hJ_mono (by omega)).trans (subset_insert v _)))
  · by_contra hne
    obtain ⟨z, hzL, hzR⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hR_sub i, hne⟩)
    have hsub_ext : extN (insert z (R i)) (insert v (J i)) ⊆ L (i + 1) ∪ G.neighborFinset z := by
      intro u hu; obtain ⟨huN, hu_not⟩ := mem_sdiff.mp hu; obtain ⟨r, hr, hur⟩ := mem_biUnion.mp huN
      exact (mem_insert.mp hr).elim (fun h ↦ mem_union_right _ (h ▸ hur))
        fun hrR ↦ mem_union_left _ (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨r, hrR, hur⟩, hu_not⟩)
    have hcard := (ch (L i) (J i)).choose_spec.2 (insert z (R i)) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset hzL (hR_sub i)), by
        linarith [sum_union_inter (s₁ := L (i + 1)) (s₂ := G.neighborFinset z) (f := w),
          sum_le_sum_of_subset_of_nonneg hsub_ext fun u _ _ ↦ hw u,
          sum_nonneg (s := L (i + 1) ∩ G.neighborFinset z) fun u _ ↦ hw u,
          sum_neighborFinset_le_maxWeightedDegree G w z]⟩)
    change (insert z (R i)).card ≤ (R i).card at hcard
    rw [card_insert_of_notMem hzR] at hcard; omega
  · induction i with
    | zero =>
      intro u hu; rw [show L 0 = {v} from rfl, mem_singleton] at hu
      exact ⟨⟨⟨fun _ ↦ v, fun a b _ ↦ Fin.ext (by omega)⟩, fun {a b} ↦ by
        rw [show a = 0 from Fin.ext (by omega), show b = 0 from Fin.ext (by omega)]; simp⟩,
        rfl, hu.symm, fun _ h ↦ by omega, fun _ ↦ mem_insert_self _ _⟩
    | succ i ihi =>
      intro u hu; obtain ⟨huN, hu_notJ⟩ := mem_sdiff.mp hu
      obtain ⟨p, hpR, hpu⟩ := mem_biUnion.mp huN
      obtain ⟨P, hP0, hPlast, hPR, hP_in_J⟩ := ihi p (hR_sub i hpR)
      obtain ⟨P', hP'cast, hP'last⟩ := extend_induced_path P (u := u)
        (fun r h ↦ hu_notJ (h ▸ hP_in_J r)) (hPlast.symm ▸ (G.mem_neighborFinset p u).mp hpu)
        (fun r hr hadj ↦ hu_notJ (insert_subset_insert v (hJ_mono (by omega : r.val + 1 ≤ i))
          (hR_nb_sub r.val _ (hPR r hr) ((G.mem_neighborFinset _ u).mpr hadj))))
      refine ⟨P', by simpa [hP0] using hP'cast 0, hP'last, fun r hr ↦ ?_, fun r ↦ ?_⟩
      · let r' : Fin (i + 1) := ⟨r.val, by omega⟩
        rw [show r = Fin.castSucc r' from Fin.ext rfl, hP'cast r']
        by_cases hri : r.val < i; · exact hPR r' hri
        · rw [show r' = Fin.last i from Fin.ext (by simp [r']; omega), hPlast]
          simpa [Fin.val_castSucc, Fin.val_last] using hpR
      · by_cases hr : r.val < i + 1
        · let r' : Fin (i + 1) := ⟨r.val, hr⟩
          rw [show r = Fin.castSucc r' from Fin.ext rfl, hP'cast r']
          exact insert_subset_insert v (hJ_mono (Nat.le_succ i)) (hP_in_J r')
        · rw [show r = Fin.last (i + 1) from Fin.ext (by simp; omega), hP'last]
          exact mem_insert_of_mem (hL_sub_J (Nat.succ_pos i) hu)
  · have hge : ∀ t, 1 ≤ t → t ≤ j → ∑ u ∈ G.neighborFinset v, w u ≤ ∑ u ∈ L t, w u := fun t ↦ by
      induction t with
      | zero => intro; omega
      | succ t iht =>
        intro _ htle; rcases eq_or_ne t 0 with rfl | ht0; · rw [zero_add, hL1]
        · exact (le_min (iht (by omega) (by omega))
            (sum_neighborFinset_le_maxWeightedDegree G w v)).trans (hg t (by omega) (by omega))
    refine ⟨hge j hj le_rfl, ?_⟩; rw [hJ_sum (j - 1)]
    refine (sum_le_sum (s := Icc 1 (j - 1)) (g := fun _ ↦ 2 * ∑ u ∈ L j, w u)
      fun t ht ↦ ?_).trans_eq (by
        simp only [sum_const, Nat.card_Icc, nsmul_eq_mul]
        rw [show j - 1 + 1 - 1 = j - 1 by omega]; ring)
    have ht1 := (mem_Icc.mp ht).1; have ht2 := (mem_Icc.mp ht).2
    by_cases hΔj : Δ ≤ ∑ u ∈ L j, w u
    · obtain ⟨t', rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
      exact (hL_wt_le t').trans (by linarith)
    · push Not at hΔj
      have hmono : ∀ s a, 1 ≤ a → a + s = j → ∑ u ∈ L a, w u ≤ ∑ u ∈ L j, w u := fun s ↦ by
        induction s with
        | zero => intro a _ hs; rw [add_zero] at hs; rw [hs]
        | succ s ihs =>
          intro a ha hs; have hstep := hg a ha (by omega); have hnext := ihs (a + 1) (by omega)
          rcases le_total (∑ u ∈ L a, w u) Δ with hle | hge'
          · rw [min_eq_left hle] at hstep; exact hstep.trans (hnext (by omega))
          · rw [min_eq_right hge'] at hstep; linarith [hnext (by omega)]
      linarith [hmono (j - t) t ht1 (by omega), sum_nonneg (s := L j) fun u _ ↦ hw u]

private lemma broom_exp_step.{u} {k m : ℕ} {d : ℝ} (hd : 1 ≤ d) :
    ∀ ℓ : ℕ, 1 ≤ ℓ → (∀ ℓ' : ℕ, 1 ≤ ℓ' → ℓ' < ℓ → BroomExpInd.{u} k m d ℓ') →
      ∀ {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj],
        G.cliqueNum ≤ k → ∀ {w : V → ℝ}, (∀ u, 0 ≤ w u) → ∀ (v : V), (∀ u, u ≠ v → 0 < w u) →
        BroomExpSub G k d w → BroomExpConc G k ℓ m d w v := by
  intro ℓ hℓ ih V _ _ G _ hω w hw v hw_pos hsub
  have hd_pos : (0 : ℝ) < d := by linarith
  by_cases hB : HasRootedBroom G v ℓ m; · exact Or.inl hB
  by_cases hNv0 : ∑ u ∈ G.neighborFinset v, w u = 0
  · exact Or.inr ⟨∅, ∅, disjoint_empty_left _, notMem_empty _, notMem_empty _,
      by simp, by simp [hNv0], by simpa [preVal] using isRelDegenerate_empty _ _⟩
  have hNv_pos : 0 < ∑ u ∈ G.neighborFinset v, w u :=
    lt_of_le_of_ne (sum_nonneg fun u _ ↦ hw u) (Ne.symm hNv0)
  have hk2 : 2 ≤ k := by
    obtain ⟨u, hu⟩ : (G.neighborFinset v).Nonempty := by
      by_contra h; rw [not_nonempty_iff_eq_empty] at h; simp [h] at hNv0
    have hadj : G.Adj v u := (G.mem_neighborFinset v u).mp hu
    have hcl : G.IsClique (({v, u} : Finset V) : Set V) := fun a ha b hb hab ↦ by
      simp only [coe_insert, coe_singleton, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
        first | exact absurd rfl hab | exact hadj | exact hadj.symm
    have h2 : 2 ≤ G.cliqueNum := by simpa [card_pair hadj.ne] using hcl.card_le_cliqueNum
    omega
  obtain ⟨L, J, R, hJ0, hL_succ, hJ_succ, hR_sub, hL1, hL_disj_J, hv_not_J, hJ_mono, hL_sub_J,
    hv_not_L, hL_disj_L, hR_nb_sub, hR_eq_L_of_lt, hex_path, hlayer_bounds⟩ :=
    exists_broomLayers G hw v
  by_cases hcase1 : ∀ t, 1 ≤ t → t < ℓ →
      min (∑ u ∈ L t, w u) (maxWeightedDegree G w) ≤ ∑ u ∈ L (t + 1), w u
  · obtain ⟨hLℓ_ge, hJℓ_le⟩ := hlayer_bounds ℓ hℓ hcase1
    have hLℓ_pos : 0 < ∑ u ∈ L ℓ, w u := lt_of_lt_of_le hNv_pos hLℓ_ge
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exfalso
      obtain ⟨u, hu⟩ : (L ℓ).Nonempty := by
        by_contra h; rw [not_nonempty_iff_eq_empty] at h; simp [h] at hLℓ_pos
      obtain ⟨P, hP0, -, -, -⟩ := hex_path ℓ u hu
      let toF : Fin (ℓ + 1) ⊕ Fin 0 → Fin (ℓ + 1) | Sum.inl i => i | Sum.inr r => r.elim0
      refine hB ((hasRootedBroom_iff G v ℓ 0).mpr ⟨P.comp ⟨⟨toF, fun x y h ↦ by
        rcases x with _ | r <;> rcases y with _ | s <;>
          first | exact r.elim0 | exact s.elim0 | exact congrArg Sum.inl h⟩,
        fun {x y} ↦ by
          change (pathGraph (ℓ + 1)).Adj (toF x) (toF y) ↔ (broomGraph ℓ 0).Adj x y
          rcases x with _ | r <;> rcases y with _ | s <;>
            first | exact r.elim0 | exact s.elim0 | simp [toF, pathGraph_adj]⟩, hP0⟩)
    let enumR : Fin (R (ℓ - 1)).card ≃ R (ℓ - 1) := (R (ℓ - 1)).equivFin.symm
    let C : Fin (R (ℓ - 1)).card → Finset V := fun i ↦
      (L ℓ).filter fun u ↦ G.Adj (enumR i).1 u ∧ ∀ i', i' < i → ¬G.Adj (enumR i').1 u
    have hC_disj : Pairwise fun i₁ i₂ ↦ Disjoint (C i₁) (C i₂) := fun i₁ i₂ hne ↦
      disjoint_left.mpr fun _ hu1 hu2 ↦ (lt_or_gt_of_ne hne).elim
        (fun h ↦ (mem_filter.mp hu2).2.2 i₁ h (mem_filter.mp hu1).2.1)
        fun h ↦ (mem_filter.mp hu1).2.2 i₂ h (mem_filter.mp hu2).2.1
    have hC_union : univ.biUnion C = L ℓ := by
      ext u; simp only [mem_biUnion, mem_univ, true_and, C, mem_filter]
      refine ⟨fun ⟨_, hu, _⟩ ↦ hu, fun hu ↦ ?_⟩
      obtain ⟨r, hrR, hru⟩ := mem_biUnion.mp (mem_sdiff.mp
        (hL_succ (ℓ - 1) ▸ (show u ∈ L ((ℓ - 1) + 1) by rwa [Nat.sub_add_cancel hℓ]))).1
      let Iu := univ.filter fun i ↦ G.Adj (enumR i).1 u
      have hIu : Iu.Nonempty := ⟨enumR.symm ⟨r, hrR⟩, mem_filter.mpr
        ⟨mem_univ _, by simpa using (G.mem_neighborFinset r u).mp hru⟩⟩
      exact ⟨Iu.min' hIu, hu, (mem_filter.mp (min'_mem Iu hIu)).2, fun i' hi' hadj ↦
        not_lt_of_ge (min'_le Iu i' (mem_filter.mpr ⟨mem_univ _, hadj⟩)) hi'⟩
    have hS_ex := fun i ↦ hsub (C i) (cliqueNum_induce_lt_of_subset_neighborFinset hω
      (x := (enumR i).1) fun u hu ↦ (G.mem_neighborFinset _ u).mpr (mem_filter.mp hu).2.1)
    let S : Fin (R (ℓ - 1)).card → Finset V := fun i ↦ (hS_ex i).choose
    have hS_disj : Pairwise fun i₁ i₂ ↦ Disjoint (S i₁) (S i₂) := fun _ _ hne ↦
      (hC_disj hne).mono (hS_ex _).choose_spec.1 (hS_ex _).choose_spec.1
    let Sall : Finset V := univ.biUnion S; let Y : Finset V := J (ℓ - 1) ∪ (L ℓ \ Sall)
    have hSall_sub : Sall ⊆ L ℓ := hC_union ▸ biUnion_subset.mpr fun i _ ↦
      (hS_ex i).choose_spec.1.trans (subset_biUnion_of_mem C (mem_univ i))
    have hSall_wt : (∑ u ∈ L ℓ, w u) / d ≤ ∑ u ∈ Sall, w u := by
      rw [← hC_union, sum_biUnion (fun _ _ _ _ h ↦ hC_disj h), sum_div,
        sum_biUnion (fun _ _ _ _ h ↦ hS_disj h)]
      exact sum_le_sum fun i _ ↦ (hS_ex i).choose_spec.2.2
    have hJℓ_eq : J ℓ = J (ℓ - 1) ∪ L ℓ := by
      have := hJ_succ (ℓ - 1); rwa [Nat.sub_add_cancel hℓ] at this
    have hSall_Y : Sall ∪ Y = J ℓ := by
      rw [hJℓ_eq]; ext u; simp only [Y, mem_union, mem_sdiff]
      exact ⟨fun h ↦ h.elim (fun hS ↦ Or.inr (hSall_sub hS))
        (fun h' ↦ h'.elim Or.inl fun hL ↦ Or.inr hL.1),
        fun h ↦ h.elim (fun hJ ↦ Or.inr (Or.inl hJ)) fun hL ↦
          (em (u ∈ Sall)).elim Or.inl fun hn ↦ Or.inr (Or.inr ⟨hL, hn⟩)⟩
    let Q : Fin (R (ℓ - 1)).card → Finset V := fun i ↦
      (univ.filter fun j ↦ i < j).biUnion S ∪ (univ \ insert v (J ℓ))
    have hQ_deg : ∀ i, ∀ u ∈ S i, (Q i ∩ G.neighborFinset u).card < k ^ m := by
      intro i u huS; by_contra hge; push Not at hge
      let A : Finset V := Q i ∩ G.neighborFinset u
      obtain ⟨Ms, hMind, hMcard⟩ := exists_isNIndepSet_of_cliqueNum_le_of_pow_le hk2 hm_pos
        ((G.cliqueNum_induce_le (A : Set V)).trans hω) (by simpa [Fintype.card_coe] using hge)
      let M : Finset V := Ms.map (valEmb _)
      have hu_notJ : u ∉ insert v (J (ℓ - 1)) := disjoint_left.mp (hL_disj_J (ℓ - 1))
        (by rw [Nat.sub_add_cancel hℓ]; exact hSall_sub (mem_biUnion.mpr ⟨i, mem_univ i, huS⟩))
      obtain ⟨Pp, hPp0, hPplast, hPpR, hPp_in_J⟩ :=
        hex_path (ℓ - 1) (enumR i).1 (hR_sub (ℓ - 1) (enumR i).2)
      obtain ⟨Pu, hPucast, hPulast⟩ := extend_induced_path Pp (u := u)
        (fun r h ↦ hu_notJ (h ▸ hPp_in_J r))
        (hPplast.symm ▸ (mem_filter.mp ((hS_ex i).choose_spec.1 huS)).2.1)
        (fun r hr hadj ↦ hu_notJ (insert_subset_insert v (hJ_mono (by omega : r.val + 1 ≤ ℓ - 1))
          (hR_nb_sub r.val _ (hPpR r hr) ((G.mem_neighborFinset _ u).mpr hadj))))
      have hQ_notJ : ∀ a ∈ Q i, a ∉ insert v (J (ℓ - 1)) := fun a ha ↦ by
        simp only [Q, mem_union, mem_biUnion, mem_filter, mem_univ, true_and, mem_sdiff] at ha
        rcases ha with ⟨j, _, haj⟩ | ha_not
        · exact disjoint_left.mp (hL_disj_J (ℓ - 1)) (by
            rw [Nat.sub_add_cancel hℓ]; exact (mem_filter.mp ((hS_ex j).choose_spec.1 haj)).1)
        · exact fun hm ↦ ha_not (insert_subset_insert v (hJ_mono (Nat.sub_le ℓ 1)) hm)
      have hQ_not_adj : ∀ a ∈ Q i, ∀ r : Fin ((ℓ - 1) + 1), ¬G.Adj (Pp r) a := fun a ha r hd ↦ by
        by_cases hrl : r.val < ℓ - 1
        · exact hQ_notJ a ha (insert_subset_insert v (hJ_mono (by omega : r.val + 1 ≤ ℓ - 1))
            (hR_nb_sub r.val _ (hPpR r hrl) ((G.mem_neighborFinset _ a).mpr hd)))
        · rw [show r = Fin.last (ℓ - 1) from Fin.ext (by simp; omega), hPplast] at hd
          simp only [Q, mem_union, mem_biUnion, mem_filter, mem_univ, true_and, mem_sdiff] at ha
          rcases ha with ⟨j, hij, haj⟩ | ha_not
          · exact (mem_filter.mp ((hS_ex j).choose_spec.1 haj)).2.2 i hij hd
          · have hnb := hR_nb_sub (ℓ - 1) _ (enumR i).2 ((G.mem_neighborFinset _ a).mpr hd)
            rw [Nat.sub_add_cancel hℓ] at hnb; exact ha_not hnb
      have hM_Q : ∀ a ∈ M, a ∈ Q i := fun a ha ↦ (mem_inter.mp (mem_map_val_iff.mp ha).1).1
      have hrcast : ∀ r : Fin ((ℓ - 1) + 1 + 1), r ≠ Fin.last ((ℓ - 1) + 1) →
          ∃ r' : Fin ((ℓ - 1) + 1), Pu r = Pp r' := fun r hr ↦ by
        let r' : Fin ((ℓ - 1) + 1) := ⟨r.val, by
          have := r.isLt; by_contra; exact hr (Fin.ext (by simp; omega))⟩
        exact ⟨r', by rw [show r = Fin.castSucc r' from Fin.ext rfl, hPucast r']⟩
      exact hB ((show ((ℓ - 1) + 1) + 0 = ℓ by omega) ▸ HasRootedBroom.of_path_add_broom
        (mem_insert_self u M) Pu (by simpa [hPp0] using hPucast 0) hPulast
        (fun r hr hm ↦ by
          obtain ⟨r', hr'⟩ := hrcast r hr; rw [hr'] at hm
          exact (mem_insert.mp hm).elim (fun h ↦ hu_notJ (h ▸ hPp_in_J r'))
            fun hM ↦ hQ_notJ _ (hM_Q _ hM) (hPp_in_J r'))
        (fun r hr a ha hau ↦ by
          obtain ⟨r', hr'⟩ := hrcast r hr; rw [hr']
          exact hQ_not_adj a (hM_Q a ((mem_insert.mp ha).resolve_left hau)) r')
        (hasRootedBroom_zero_of_indepSet_neighbors (m := m)
          (fun _ ha _ hb hab hadj ↦ hMind (mem_map_val_iff.mp ha).2 (mem_map_val_iff.mp hb).2
            (fun h ↦ hab (congrArg Subtype.val h)) hadj) ((card_map _).trans hMcard)
          (fun a ha ↦ (G.mem_neighborFinset u a).mp (mem_inter.mp (mem_map_val_iff.mp ha).1).2)))
    have hdisjJL : Disjoint (J (ℓ - 1)) (L ℓ) := by
      have h1 := (hL_disj_J (ℓ - 1)).symm; rw [Nat.sub_add_cancel hℓ] at h1
      exact h1.mono_left (subset_insert v _)
    refine Or.inr ⟨Sall, Y,
      disjoint_union_right.mpr ⟨hdisjJL.symm.mono_left hSall_sub, disjoint_sdiff⟩,
      fun hvS ↦ hv_not_L hℓ (hSall_sub hvS), ?_, ?_, ?_, ?_⟩
    · simp only [Y, mem_union, mem_sdiff]
      exact fun h ↦ h.elim (hv_not_J _) (fun h' ↦ hv_not_L hℓ h'.1)
    · have hL_le : ∑ u ∈ L ℓ, w u ≤ d * ∑ u ∈ Sall, w u := by
        rwa [div_le_iff₀ hd_pos, mul_comm] at hSall_wt
      refine div_mul_two_pow_le hd_pos (sum_nonneg fun u _ ↦ hw u) (C := 2 * (ℓ : ℝ)) ?_
        (by exact_mod_cast two_mul_le_two_pow_two_mul ℓ hℓ)
      rw [hSall_Y, hJℓ_eq, sum_union hdisjJL]; rw [Nat.cast_sub hℓ, Nat.cast_one] at hJℓ_le
      nlinarith [hL_le]
    · rw [hSall_Y]
      exact hLℓ_ge.trans (sum_le_sum_of_subset_of_nonneg (hL_sub_J hℓ) fun u _ _ ↦ hw u)
    · let W' : Set V := ((insert v Y : Finset V) : Set V)ᶜ
      let S' : Fin (R (ℓ - 1)).card → Finset W' := fun i ↦ preVal W' (S i)
      have hbiU' : univ.biUnion S' = preVal W' Sall := by ext u; simp [S', Sall]
      rw [← hbiU']
      refine isRelDegenerate_biUnion_fin (R (ℓ - 1)).card S'
        (fun _ _ hne ↦ disjoint_left.mpr fun _ h1 h2 ↦
          disjoint_left.mp (hS_disj hne) (mem_preimage.mp h1) (mem_preimage.mp h2))
        (fun i _ ha _ hb hab hadj ↦ (hS_ex i).choose_spec.2.1 (mem_preimage.mp ha)
          (mem_preimage.mp hb) (fun h ↦ hab (Subtype.ext h)) hadj) (fun i u hu ↦ ?_)
      refine (card_le_card_of_injOn Subtype.val ?_ fun _ _ _ _ h ↦ Subtype.ext h).trans
        (hQ_deg i u.1 (mem_preimage.mp hu)).le
      intro z hz; simp only [mem_coe, mem_filter, mem_univ, true_and] at hz ⊢
      refine mem_inter.mpr ⟨hz.2.elim (fun hzU ↦ mem_union_right _
        (mem_sdiff.mpr ⟨mem_univ _, fun hzJ ↦ ?_⟩))
        (fun ⟨j, hij, hzj⟩ ↦ mem_union_left _ (mem_biUnion.mpr
          ⟨j, mem_filter.mpr ⟨mem_univ _, hij⟩, mem_preimage.mp hzj⟩)),
        (G.mem_neighborFinset u.1 z.1).mpr hz.1⟩
      have hz2 : z.1 ∉ insert v Y := z.2
      rw [hbiU', mem_preimage] at hzU
      rw [← hSall_Y, mem_insert, mem_union] at hzJ
      rcases hzJ with hzv | hzS | hzY
      · exact hz2 (mem_insert.mpr (Or.inl hzv))
      · exact hzU hzS
      · exact hz2 (mem_insert.mpr (Or.inr hzY))
  · push Not at hcase1
    let bad : Finset ℕ := (Ico 1 ℓ).filter fun t ↦
      ∑ u ∈ L (t + 1), w u < min (∑ u ∈ L t, w u) (maxWeightedDegree G w)
    have hbad_ne : bad.Nonempty := let ⟨t, ht1, htℓ, hlt⟩ := hcase1
      ⟨t, mem_filter.mpr ⟨mem_Ico.mpr ⟨ht1, htℓ⟩, hlt⟩⟩
    let j : ℕ := bad.min' hbad_ne; have hj_mem := mem_filter.mp (min'_mem bad hbad_ne)
    have hj1 : 1 ≤ j := (mem_Ico.mp hj_mem.1).1; have hjℓ : j < ℓ := (mem_Ico.mp hj_mem.1).2
    have hLj1_lt_Lj : ∑ u ∈ L (j + 1), w u < ∑ u ∈ L j, w u :=
      lt_of_lt_of_le hj_mem.2 (min_le_left _ _)
    have hLj1_lt_Δ : ∑ u ∈ L (j + 1), w u < maxWeightedDegree G w :=
      lt_of_lt_of_le hj_mem.2 (min_le_right _ _)
    obtain ⟨hLj_ge, hJj_le⟩ := hlayer_bounds j hj1 fun t ht1 htj ↦ by
      by_contra hlt; push Not at hlt
      have := min'_le bad t (mem_filter.mpr ⟨mem_Ico.mpr ⟨ht1, lt_trans htj hjℓ⟩, hlt⟩); omega
    have hLj_nb : ∀ u ∈ L j, G.neighborFinset u ⊆ insert v (J (j + 1)) := fun u hu ↦
      hR_nb_sub j u ((hR_eq_L_of_lt j hLj1_lt_Δ).symm ▸ hu)
    rcases eq_or_lt_of_le hj1 with hj_eq | hj2
    · have hL2_lt : ∑ u ∈ L 2, w u < ∑ u ∈ L 1, w u := by simpa [← hj_eq] using hLj1_lt_Lj
      have hL1_nb : ∀ u ∈ L 1, G.neighborFinset u ⊆ insert v (J 2) := by
        simpa [← hj_eq] using hLj_nb
      obtain ⟨S, hSL1, hSind, hSwt⟩ := hsub (L 1)
        (cliqueNum_induce_lt_of_subset_neighborFinset hω (x := v) (hL1 ▸ Subset.refl _))
      let Y : Finset V := (L 1 \ S) ∪ L 2
      have hSUY : S ∪ Y = L 1 ∪ L 2 := by
        ext u; simp only [Y, mem_union, mem_sdiff]
        exact ⟨fun h ↦ h.elim (fun hS ↦ Or.inl (hSL1 hS))
          (fun h' ↦ h'.elim (fun h1 ↦ Or.inl h1.1) Or.inr),
          fun h ↦ h.elim (fun h1 ↦ (em (u ∈ S)).elim Or.inl fun hn ↦ Or.inr (Or.inl ⟨h1, hn⟩))
            fun h2 ↦ Or.inr (Or.inr h2)⟩
      have hdisj12 : Disjoint (L 1) (L 2) := hL_disj_L (show 1 < 2 by omega)
      refine Or.inr ⟨S, Y, disjoint_union_right.mpr ⟨disjoint_sdiff, hdisj12.mono_left hSL1⟩,
        fun hvS ↦ hv_not_L le_rfl (hSL1 hvS),
        (by simp only [Y, mem_union, mem_sdiff]
            exact fun h ↦ h.elim (fun h1 ↦ hv_not_L le_rfl h1.1) (hv_not_L (by omega))),
        ?_, ?_, ?_⟩
      · have hS_le : ∑ u ∈ L 1, w u ≤ d * ∑ u ∈ S, w u := by
          rwa [div_le_iff₀ hd_pos, mul_comm] at hSwt
        refine div_mul_two_pow_le hd_pos (sum_nonneg fun u _ ↦ hw u) (C := 2)
          (by rw [hSUY, sum_union hdisj12]; linarith)
          (by exact_mod_cast (show 2 ≤ 2 * ℓ by omega).trans (two_mul_le_two_pow_two_mul ℓ hℓ))
      · rw [hSUY, ← hL1]; exact sum_le_sum_of_subset_of_nonneg subset_union_left fun u _ _ ↦ hw u
      · refine isRelDegenerate_mono_d
          (isRelDegenerate_zero_of_forall_not_adj fun x hx z hadj ↦ ?_) (Nat.zero_le _)
        have huS : x.1 ∈ S := mem_preimage.mp hx
        have hzJ2 : z.1 ∈ insert v (J 2) :=
          hL1_nb _ (hSL1 huS) ((G.mem_neighborFinset _ z.1).mpr hadj)
        rw [show J 2 = L 1 ∪ L 2 by rw [hJ_succ 1, hJ_succ 0, hJ0, empty_union], ← hSUY] at hzJ2
        have hz2 : z.1 ∉ insert v Y := z.2
        have hzS : z.1 ∈ S := by
          rcases mem_insert.mp hzJ2 with hzv | hzSUY
          · exact absurd (mem_insert.mpr (Or.inl hzv)) hz2
          · exact (mem_union.mp hzSUY).resolve_right fun hzY ↦
              hz2 (mem_insert.mpr (Or.inr hzY))
        exact hSind huS hzS (fun h ↦ hadj.ne (Subtype.ext h)) hadj
    · let ℓ' : ℕ := ℓ - j + 1
      let Ppred : Finset V × Finset V → Prop := fun p ↦ Disjoint p.1 p.2 ∧
        IsRelDegenerate (G.induce (((L j \ p.2 : Finset V) : Set V))) (preVal _ p.1) (k ^ m) ∧
        ∑ u ∈ p.1 ∪ p.2, w u ≤ (2 : ℝ) ^ (2 * ℓ') * d * ∑ u ∈ p.1, w u
      let _ := Classical.decPred Ppred
      let P_set : Finset (Finset V × Finset V) := ((L j).powerset ×ˢ (L j).powerset).filter Ppred
      have hP_ne : P_set.Nonempty := ⟨(∅, ∅), mem_filter.mpr
        ⟨mem_product.mpr ⟨empty_mem_powerset _, empty_mem_powerset _⟩, disjoint_empty_left _,
          by simpa [preVal] using isRelDegenerate_empty _ _, by simp⟩⟩
      obtain ⟨⟨X, Y'⟩, hXY'_mem, hXY'_max⟩ :=
        exists_max_image P_set (fun p ↦ (p.1 ∪ p.2).card) hP_ne
      obtain ⟨hXY'_prod, hXY'_disj, hXY'_deg, hXY'_wt⟩ := mem_filter.mp hXY'_mem
      dsimp only [Ppred] at hXY'_disj hXY'_deg hXY'_wt; dsimp only at hXY'_max
      have hX_sub : X ⊆ L j := mem_powerset.mp (mem_product.mp hXY'_prod).1
      have hY'_sub : Y' ⊆ L j := mem_powerset.mp (mem_product.mp hXY'_prod).2
      have hdisj_Lj_J1 : Disjoint (L j) (insert v (J (j - 1))) := by
        have h1 := hL_disj_J (j - 1); rwa [Nat.sub_add_cancel (by omega)] at h1
      have hXY'_eq : X ∪ Y' = L j := by
        by_contra hne
        obtain ⟨q, hqLj, hq_not⟩ := exists_of_ssubset
          (Finset.ssubset_iff_subset_ne.mpr ⟨union_subset hX_sub hY'_sub, hne⟩)
        obtain ⟨p, hpR, hpq⟩ := mem_biUnion.mp (mem_sdiff.mp
          (hL_succ (j - 1) ▸ (show q ∈ L ((j - 1) + 1) by rwa [Nat.sub_add_cancel (by omega)]))).1
        let S' : Finset V := insert p (L j \ (X ∪ Y'))
        let V' := ↥(S' : Set V); let G' := G.induce (S' : Set V)
        let w' : V' → ℝ := fun u ↦ w u.1; let p' : V' := ⟨p, mem_insert_self _ _⟩
        have hp_not_Lj : p ∉ L j := disjoint_right.mp hdisj_Lj_J1
          (mem_insert_of_mem (hL_sub_J (by omega) (hR_sub (j - 1) hpR)))
        rcases ih ℓ' (by omega) (by omega) ((G.cliqueNum_induce_le _).trans hω) (fun u ↦ hw u.1)
            (hsub_induce hsub (S' : Set V)) p' with
          hB' | ⟨X''s, Y''s, hdisj'', hpX'', hpY'', hwt'', hnb'', hdeg''⟩
        · obtain ⟨Pp, hPp0, hPplast, hPpR, hPp_in_J⟩ := hex_path (j - 1) p (hR_sub (j - 1) hpR)
          exact hB ((show (j - 1) + ℓ' = ℓ by omega) ▸ HasRootedBroom.of_path_add_broom
            (mem_insert_self p _) Pp hPp0 hPplast
            (fun r hr hm ↦ disjoint_left.mp hdisj_Lj_J1
              (mem_sdiff.mp ((mem_insert.mp hm).resolve_left
                fun h ↦ hr (Pp.injective (h.trans hPplast.symm)))).1 (hPp_in_J r))
            (fun r hr u hu hup hadj ↦ by
              have hlt : r.val < j - 1 := by
                have := r.isLt; by_contra; exact hr (Fin.ext (by simp; omega))
              exact disjoint_left.mp hdisj_Lj_J1
                (mem_sdiff.mp ((mem_insert.mp hu).resolve_left hup)).1
                (insert_subset_insert v (hJ_mono (by omega : r.val + 1 ≤ j - 1))
                  (hR_nb_sub r.val _ (hPpR r hlt) ((G.mem_neighborFinset _ u).mpr hadj)))) hB')
        · let X'' : Finset V := X''s.map (valEmb _); let Y'' : Finset V := Y''s.map (valEmb _)
          have hsub_rem : ∀ A : Finset V', p' ∉ A → A.map (valEmb _) ⊆ L j \ (X ∪ Y') :=
            fun A hpA u hu ↦ let ⟨huS, huA⟩ := mem_map_val_iff.mp hu
              (mem_insert.mp huS).resolve_left fun h ↦
                hpA ((Subtype.ext h : (⟨u, huS⟩ : V') = p') ▸ huA)
          have hX''_sub := hsub_rem X''s hpX''; have hY''_sub := hsub_rem Y''s hpY''
          have hdisj_XX'' : Disjoint X X'' := disjoint_sdiff.mono subset_union_left hX''_sub
          have hdisj_XY'' : Disjoint X Y'' := disjoint_sdiff.mono subset_union_left hY''_sub
          have hdisjU : Disjoint (X ∪ Y') (X'' ∪ Y'') :=
            disjoint_sdiff.mono Subset.rfl (union_subset hX''_sub hY''_sub)
          have hrearr : (X ∪ X'') ∪ (Y' ∪ Y'') = (X ∪ Y') ∪ (X'' ∪ Y'') := by
            ext u; simp only [mem_union]; exact ⟨fun h ↦ by rcases h with (h | h) | (h | h) <;>
              simp [h], fun h ↦ by rcases h with (h | h) | (h | h) <;> simp [h]⟩
          have hsumU : ∑ u ∈ X'' ∪ Y'', w u = ∑ u ∈ X''s ∪ Y''s, w' u := by
            rw [← map_union, sum_map]; rfl
          let sNew : Set V := ((L j \ (Y' ∪ Y'') : Finset V) : Set V)
          have hdeg_new : IsRelDegenerate (G.induce sNew) (preVal sNew (X ∪ X'')) (k ^ m) := by
            let Xn : Finset sNew := preVal sNew X; let X''n : Finset sNew := preVal sNew X''
            rw [show preVal sNew (X ∪ X'') = Xn ∪ X''n by
              ext a; simp only [Xn, X''n, preVal, mem_union, Finset.mem_preimage]]
            refine isRelDegenerate_union (disjoint_left.mpr fun _ h1 h2 ↦
              disjoint_left.mp hdisj_XX'' (mem_preimage.mp h1) (mem_preimage.mp h2)) ?_ ?_
            · let t1 : Set ((L j \ Y' : Finset V) : Set V) := {u | u.1 ∉ Y''}
              refine isRelDegenerate_induce_nested_right (t₁ := t1)
                (fun a ↦ by
                  have h1 := a.1.2; have h2 := a.2
                  simp only [t1, Set.mem_ofPred_eq, mem_coe, mem_sdiff, mem_union] at h1 h2 ⊢
                  exact ⟨h1.1, fun h ↦ h.elim h1.2 h2⟩)
                (fun b ↦ by
                  have h1 := b.2
                  simp only [t1, Set.mem_ofPred_eq, mem_coe, mem_sdiff, mem_union] at h1 ⊢
                  exact ⟨⟨h1.1, fun h ↦ h1.2 (Or.inl h)⟩, fun h ↦ h1.2 (Or.inr h)⟩)
                (fun _ ↦ by simp [Xn, mem_preimage]) (isRelDegenerate_induce_of_subset (s := t1)
                  (fun _ hu ↦ disjoint_left.mp hdisj_XY'' (mem_preimage.mp hu)) hXY'_deg)
            · refine isRelDegenerate_induce_nested_both ?_ ?_ ?_ hdeg''
              · intro a; have ha1 := a.1.2; have ha2 := a.2
                simp only [S', mem_coe, mem_insert, mem_sdiff, mem_union] at ha1
                simp only [Set.mem_compl_iff, mem_coe, mem_insert, Subtype.ext_iff, p'] at ha2
                have hne_p : a.1.1 ≠ p := fun h ↦ ha2 (Or.inl h)
                have hrem : a.1.1 ∈ L j ∧ ¬(a.1.1 ∈ X ∨ a.1.1 ∈ Y') := ha1.resolve_left hne_p
                refine ⟨mem_sdiff.mpr ⟨hrem.1, fun hm ↦ (mem_union.mp hm).elim
                  (fun h1 ↦ hrem.2 (Or.inr h1))
                  fun h2 ↦ ha2 (Or.inr (mem_map_val_iff.mp h2).2)⟩,
                  fun hx ↦ hrem.2 (Or.inl (by simpa [Xn] using hx))⟩
              · intro b; have hb1 := b.1.2; have hb2 := b.2
                simp only [sNew, mem_coe, mem_sdiff, mem_union] at hb1
                simp only [Set.mem_compl_iff, mem_coe, Xn, mem_preimage] at hb2
                have huS' : b.1.1 ∈ S' := mem_insert_of_mem (mem_sdiff.mpr
                  ⟨hb1.1, fun hm ↦ (mem_union.mp hm).elim hb2 fun h1 ↦ hb1.2 (Or.inl h1)⟩)
                refine ⟨huS', fun hm ↦ (mem_insert.mp hm).elim
                  (fun hp_eq ↦ hp_not_Lj ((show b.1.1 = p from congrArg Subtype.val hp_eq) ▸ hb1.1))
                  fun h2 ↦ hb1.2 (Or.inr (mem_map_val_iff.mpr ⟨huS', h2⟩))⟩
              · intro a; simp only [X''n, X'', mem_preimage, mem_map_val_iff]
                exact ⟨fun ha ↦ ⟨a.1.2, ha⟩, fun ⟨_, hb⟩ ↦ hb⟩
          have hwt_X'' : ∑ u ∈ X'' ∪ Y'', w u ≤ (2 : ℝ) ^ (2 * ℓ') * d * ∑ u ∈ X'', w u := by
            rw [hsumU, show ∑ u ∈ X'', w u = ∑ u ∈ X''s, w' u by rw [sum_map]; rfl]
            rw [div_le_iff₀ (by positivity : (0 : ℝ) < d * (2 : ℝ) ^ (2 * ℓ'))] at hwt''; linarith
          have hnew_mem : (X ∪ X'', Y' ∪ Y'') ∈ P_set := mem_filter.mpr
            ⟨mem_product.mpr ⟨mem_powerset.mpr (union_subset hX_sub (hX''_sub.trans sdiff_subset)),
               mem_powerset.mpr (union_subset hY'_sub (hY''_sub.trans sdiff_subset))⟩,
             disjoint_union_left.mpr ⟨disjoint_union_right.mpr ⟨hXY'_disj, hdisj_XY''⟩,
               disjoint_union_right.mpr ⟨(disjoint_sdiff.mono subset_union_right hX''_sub).symm,
                 disjoint_left.mpr fun _ h1 h2 ↦
                   disjoint_left.mp hdisj'' (mem_map_val_iff.mp h1).2 (mem_map_val_iff.mp h2).2⟩⟩,
             hdeg_new, by rw [hrearr, sum_union hdisjU, sum_union hdisj_XX'']; linarith⟩
          have hne'' : (X'' ∪ Y'').Nonempty := by
            have hq_pos : 0 < w q := hw_pos q fun hqv ↦ hv_not_L (by omega) (hqv ▸ hqLj)
            have hq_le : w q ≤ ∑ u ∈ X'' ∪ Y'', w u := by
              rw [hsumU]; exact (single_le_sum (fun u _ ↦ hw u.1) ((G'.mem_neighborFinset p'
                ⟨q, mem_insert_of_mem (mem_sdiff.mpr ⟨hqLj, hq_not⟩)⟩).mpr
                ((G.mem_neighborFinset p q).mp hpq))).trans hnb''
            by_contra h; rw [not_nonempty_iff_eq_empty] at h; rw [h, sum_empty] at hq_le; linarith
          have hcard_max := hXY'_max (X ∪ X'', Y' ∪ Y'') hnew_mem
          rw [hrearr, card_union_of_disjoint hdisjU] at hcard_max; have := card_pos.mpr hne''; omega
      let Y : Finset V := Y' ∪ J (j - 1) ∪ L (j + 1)
      have hdisj_Lj_J : Disjoint (L j) (J (j - 1)) := hdisj_Lj_J1.mono_right (subset_insert v _)
      have hdisj_Lj_L1 : Disjoint (L j) (L (j + 1)) := hL_disj_L (Nat.lt_succ_self j)
      have hdisj_J_L1 : Disjoint (J (j - 1)) (L (j + 1)) :=
        ((hL_disj_J j).symm).mono_left ((hJ_mono (Nat.sub_le j 1)).trans (subset_insert v _))
      have hXUY : X ∪ Y = L j ∪ J (j - 1) ∪ L (j + 1) := by
        ext u; simp only [Y, mem_union, ← hXY'_eq]
        exact ⟨fun h ↦ by rcases h with h | ((h | h) | h) <;> simp [h],
          fun h ↦ by rcases h with ((h | h) | h) | h <;> simp [h]⟩
      refine Or.inr ⟨X, Y, disjoint_union_right.mpr
        ⟨disjoint_union_right.mpr ⟨hXY'_disj, hdisj_Lj_J.mono_left hX_sub⟩,
         hdisj_Lj_L1.mono_left hX_sub⟩,
        fun hvX ↦ hv_not_L (by omega) (hX_sub hvX),
        (by simp only [Y, mem_union]
            exact fun h ↦ h.elim
              (fun h' ↦ h'.elim (fun hvY' ↦ hv_not_L (by omega) (hY'_sub hvY')) (hv_not_J _))
              (hv_not_L (by omega))), ?_, ?_, ?_⟩
      · have hwt_XUY : ∑ u ∈ X ∪ Y, w u ≤ 2 * (j : ℝ) * ∑ u ∈ L j, w u := by
          rw [hXUY, sum_union (disjoint_union_left.mpr ⟨hdisj_Lj_L1, hdisj_J_L1⟩),
            sum_union hdisj_Lj_J]
          rw [Nat.cast_sub (by omega : 1 ≤ j), Nat.cast_one] at hJj_le; linarith
        have hexp : 2 * (j : ℝ) * (2 : ℝ) ^ (2 * ℓ') ≤ (2 : ℝ) ^ (2 * ℓ) := by
          exact_mod_cast (Nat.mul_le_mul_right _ (two_mul_le_two_pow_two_mul_sub_two j hj2)).trans
            (by rw [← pow_add, show 2 * j - 2 + 2 * ℓ' = 2 * ℓ by dsimp only [ℓ']; omega])
        rw [hXY'_eq] at hXY'_wt
        refine div_mul_two_pow_le hd_pos (sum_nonneg fun u _ ↦ hw u) ?_ hexp
        nlinarith [mul_le_mul_of_nonneg_left hXY'_wt (by positivity : (0 : ℝ) ≤ 2 * (j : ℝ))]
      · rw [hXUY]; exact hLj_ge.trans (sum_le_sum_of_subset_of_nonneg
          (subset_union_left.trans subset_union_left) fun u _ _ ↦ hw u)
      · let W' : Set V := ((insert v Y : Finset V) : Set V)ᶜ
        let sW : Set W' := {z | z.1 ∈ L j \ Y'}
        refine isRelDegenerate_of_induce_of_adj_mem (s := sW)
          (fun _ hz ↦ mem_sdiff.mpr
            ⟨hX_sub (mem_preimage.mp hz), disjoint_left.mp hXY'_disj (mem_preimage.mp hz)⟩)
          (fun x hx z hadj ↦ by
            have hzJ : z.1 ∈ insert v (J (j + 1)) := hLj_nb x.1
              (hX_sub (mem_preimage.mp hx)) ((G.mem_neighborFinset _ z.1).mpr hadj)
            have hJ_eq : J (j + 1) = J (j - 1) ∪ L j ∪ L (j + 1) := by
              have h1 := hJ_succ (j - 1); rw [Nat.sub_add_cancel (by omega)] at h1; rw [hJ_succ, h1]
            have hz2 := z.2; rw [hJ_eq] at hzJ
            simp only [W', Y, Set.mem_compl_iff, mem_coe, mem_insert, mem_union, sW,
              Set.mem_ofPred_eq, mem_sdiff] at hz2 hzJ ⊢
            rcases hzJ with hzv | ((hzJ1 | hzLj) | hzL1)
            · exact absurd (Or.inl hzv) hz2
            · exact absurd (Or.inr (Or.inl (Or.inr hzJ1))) hz2
            · exact ⟨hzLj, fun hzY' ↦ hz2 (Or.inr (Or.inl (Or.inl hzY')))⟩
            · exact absurd (Or.inr (Or.inr hzL1)) hz2) ?_
        let toW : ((L j \ Y' : Finset V) : Set V) → sW := fun a ↦ ⟨⟨a.1, fun hm ↦ by
          have ha := a.2; simp only [mem_coe, mem_sdiff] at ha
          have h1 := hv_not_L (by omega : 1 ≤ j)
          have h2 := disjoint_left.mp hdisj_Lj_J ha.1; have h3 := disjoint_left.mp hdisj_Lj_L1 ha.1
          simp only [Y, mem_coe, mem_insert, mem_union] at hm
          rcases hm with rfl | ((h | h) | h)
          · exact h1 ha.1
          · exact ha.2 h
          · exact h2 h
          · exact h3 h⟩, a.2⟩
        exact isRelDegenerate_of_iso ⟨⟨toW, fun b ↦ ⟨b.1.1, b.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
          fun {_ _} ↦ Iff.rfl⟩ (fun _ ↦ by simp only [mem_preimage]; rfl) hXY'_deg

/-- **Broom expansion lemma.** Let $k, \ell \ge 1$, $m \ge 0$, and
$d \ge 1$. Let $G$ be a finite graph with $\omega(G) \le k$, $w : V(G) \to \mathbb{R}_{\ge 0}$,
and $v \in V(G)$ (so $1 \le k$ follows automatically from $v \in V(G)$ and $\omega(G) \le k$).
Suppose every induced subgraph $G[S]$ with $\omega(G[S]) < k$ contains a stable set $I \subseteq S$
of weight at least $w(S) / d$. Then either $G$ contains an induced $(\ell, m)$-broom rooted at $v$,
or there exist disjoint $X, Y \subseteq V(G) \setminus \{v\}$ with
$w(X) \ge w(X \cup Y) / (d \, 2^{2\ell})$ and $w(X \cup Y) \ge w(N_G(v))$ such that $X$ is
$k^m$-degenerate in $G \setminus (Y \cup \{v\})$. -/
theorem exists_rootedBroom_or_relDegenerate
    {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {k ℓ m : ℕ} (hℓ : 1 ≤ ℓ)
    {d : ℝ} (hd : 1 ≤ d)
    (hω : G.cliqueNum ≤ k)
    {w : V → ℝ} (hw : ∀ u : V, 0 ≤ w u)
    (hsub : ∀ S : Finset V, (G.induce (S : Set V)).cliqueNum < k →
      ∃ I : Finset V, I ⊆ S ∧ G.IsIndepSet (I : Set V) ∧
        (∑ u ∈ S, w u) / d ≤ ∑ u ∈ I, w u)
    (v : V) :
    HasRootedBroom G v ℓ m ∨
    ∃ X Y : Finset V,
      Disjoint X Y ∧ v ∉ X ∧ v ∉ Y ∧
      (∑ u ∈ X ∪ Y, w u) / (d * (2 : ℝ) ^ (2 * ℓ)) ≤ ∑ u ∈ X, w u ∧
      ∑ u ∈ G.neighborFinset v, w u ≤ ∑ u ∈ X ∪ Y, w u ∧
      IsRelDegenerate (G.induce (((insert v Y : Finset V) : Set V)ᶜ))
        (X.preimage Subtype.val (Subtype.val_injective.injOn)) (k ^ m) := by
  suffices ∀ (ℓ₀ : ℕ), 1 ≤ ℓ₀ → BroomExpInd k m d ℓ₀ from this ℓ hℓ hω hw hsub v
  intro ℓ₀; induction ℓ₀ using Nat.strong_induction_on with
  | ind ℓ₀ ih =>
    intro hℓ₀ V₀ _ _ G₀ _ hω₀ w₀ hw₀ hsub₀ v₀
    let S₀ : Finset V₀ := univ.filter fun u ↦ u = v₀ ∨ 0 < w₀ u
    let Z₀ : Finset V₀ := univ.filter fun u ↦ u ≠ v₀ ∧ w₀ u = 0
    have hZ₀_compl : ∀ u : V₀, u ∈ Z₀ ↔ u ∉ S₀ := fun u ↦ by
      simp only [Z₀, S₀, mem_filter, mem_univ, true_and, not_or]
      exact ⟨fun ⟨hne, h0⟩ ↦ ⟨hne, by linarith⟩,
        fun ⟨hne, hle⟩ ↦ ⟨hne, le_antisymm (not_lt.mp hle) (hw₀ u)⟩⟩
    have hv₀S : v₀ ∈ S₀ := mem_filter.mpr ⟨mem_univ _, Or.inl rfl⟩
    let V₁ := ↥(S₀ : Set V₀); let G₁ := G₀.induce (S₀ : Set V₀)
    let w₁ : V₁ → ℝ := fun u ↦ w₀ u.1; let v₁ : V₁ := ⟨v₀, hv₀S⟩
    rcases broom_exp_step hd ℓ₀ hℓ₀ (fun ℓ' hℓ' hlt ↦ ih ℓ' hlt hℓ')
        ((G₀.cliqueNum_induce_le _).trans hω₀) (fun u ↦ hw₀ u.1) v₁
        (fun u hu ↦ ((mem_filter.mp u.2).2).resolve_left fun h ↦ hu (Subtype.ext h))
        (hsub_induce hsub₀ (S₀ : Set V₀)) with
      hB₁ | ⟨X₁, Y₁, hdisj₁, hvX₁, hvY₁, hwt₁, hnb₁, hdeg₁⟩
    · exact Or.inl hB₁.of_induce
    · let X : Finset V₀ := X₁.map (valEmb _); let Y : Finset V₀ := Y₁.map (valEmb _) ∪ Z₀
      have hdisj_mapZ : ∀ A : Finset V₁, Disjoint (A.map (valEmb _)) Z₀ := fun A ↦
        disjoint_left.mpr fun u huA huZ ↦ (hZ₀_compl u).mp huZ (mem_map_val_iff.mp huA).1
      have hsum_XY : ∑ u ∈ X ∪ Y, w₀ u = ∑ u ∈ X₁ ∪ Y₁, w₁ u := by
        rw [show X ∪ Y = (X₁ ∪ Y₁).map (valEmb _) ∪ Z₀ by rw [map_union, union_assoc],
          sum_union (hdisj_mapZ (X₁ ∪ Y₁)), sum_eq_zero (s := Z₀) fun u hu ↦ (mem_filter.mp hu).2.2,
          add_zero, sum_map]; rfl
      have hsum_nb : ∑ u ∈ G₀.neighborFinset v₀, w₀ u = ∑ u ∈ G₁.neighborFinset v₁, w₁ u := by
        have hmap_nb : (G₁.neighborFinset v₁).map (valEmb _) =
            (G₀.neighborFinset v₀).filter (· ∈ S₀) := by
          ext u; simp only [mem_map_val_iff, mem_neighborFinset, mem_filter]
          exact ⟨fun ⟨huS, hadj⟩ ↦ ⟨hadj, huS⟩, fun ⟨hadj, huS⟩ ↦ ⟨huS, hadj⟩⟩
        rw [(sum_filter_add_sum_filter_not (G₀.neighborFinset v₀) (· ∈ S₀) w₀).symm,
          sum_eq_zero fun u hu ↦ (mem_filter.mp ((hZ₀_compl u).mpr (mem_filter.mp hu).2)).2.2,
          add_zero, ← hmap_nb, sum_map]; rfl
      refine Or.inr ⟨X, Y, disjoint_union_right.mpr ⟨disjoint_left.mpr fun _ h1 h2 ↦
          disjoint_left.mp hdisj₁ (mem_map_val_iff.mp h1).2 (mem_map_val_iff.mp h2).2,
          hdisj_mapZ X₁⟩,
        fun hvX ↦ hvX₁ (mem_map_val_iff.mp hvX).2,
        (by simp only [Y, mem_union]; push Not
            exact ⟨fun hvY ↦ hvY₁ (mem_map_val_iff.mp hvY).2,
              fun hvZ ↦ (hZ₀_compl v₀).mp hvZ hv₀S⟩),
        by rwa [hsum_XY, show ∑ u ∈ X, w₀ u = ∑ u ∈ X₁, w₁ u by rw [sum_map]; rfl],
        by rwa [hsum_nb, hsum_XY], ?_⟩
      refine isRelDegenerate_induce_nested_right (t₁ := (((insert v₁ Y₁ : Finset V₁) : Set V₁)ᶜ))
        (fun a hm ↦ by
          have ha2 := a.2; have hcomp := (hZ₀_compl a.1.1).mp
          simp only [Set.mem_compl_iff, mem_coe, mem_insert, Subtype.ext_iff, v₁] at ha2
          simp only [Y, mem_coe, mem_insert, mem_union, mem_map_val_iff] at hm
          rcases hm with h | ⟨_, h⟩ | h <;> [exact ha2 (Or.inl h); exact ha2 (Or.inr h);
            exact hcomp h a.1.2])
        (fun b ↦ by
          have huS : b.1 ∈ S₀ := by
            by_contra h
            exact b.2 (mem_insert.mpr (Or.inr (mem_union_right _ ((hZ₀_compl b.1).mpr h))))
          exact ⟨huS, fun hm ↦ (mem_insert.mp hm).elim
            (fun huv ↦ b.2 (mem_insert.mpr (Or.inl (congrArg Subtype.val huv))))
            fun h1 ↦ b.2 (mem_insert.mpr (Or.inr (mem_union_left _
              (mem_map_val_iff.mpr ⟨huS, h1⟩))))⟩)
        (fun a ↦ by
          simp only [X, mem_preimage, mem_map_val_iff]
          exact ⟨fun ha ↦ ⟨a.1.2, ha⟩, fun ⟨_, hb⟩ ↦ hb⟩) hdeg₁

end BroomExpansion

end Papers.arxiv_2409_09397
