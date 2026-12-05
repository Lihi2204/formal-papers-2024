module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mandala von Westenholz, Martin Atzmueller,
   Tim Römer, "Simplicial complexes in network intrusion profiling", arXiv:2408.09788,
   https://arxiv.org/abs/2408.09788. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2408_09788.Adjacency
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SetFamily.LYM

/-!
# Simplicial Degree and Closeness Centrality

Formalizes Sections 4.1–4.2 (`\label{Section: Simplicial centrality measures}`,
`main.tex:591–866`) of `arXiv:2408.09788` under standard Lean axioms.

## Formalization Notes
- `\label{Lem: degree centrality}` (`main.tex:655–662`): `ppDegreeCentrality_mul_choose_le`,
  `ppDegreeCentrality_le_choose`, `ppDegreeCentrality_pos_of_le`.
- `\label{Eq: computational efford degree centrality}` (`main.tex:666`):
  `maxDegreeCentrality_le_mul_of_le`, `maxDegreeCentrality_le_choose_half`,
  `maxDegreeCentrality_le_two_pow_sub_one`.
- `\label{Exa: degree centrality}` (`main.tex:704`): vertex `0` has `8` edges (`16`, not `12`).
- `main.tex:806–866`: edge vs vertex walk length, harmonic `5` vs `1 / ∑ d_p`, `d_2(1, 9) = ∞`.
-/

public section

namespace Papers.arxiv_2408_09788

section DegreeCentralityDefs
variable {V : Type*}

/-- The `p`-degree centrality `c_v^{D^p} = \deg_U^p({v})` (`main.tex:603–607`). -/
noncomputable def degreeCentrality (Δ : AbstractSimplicialComplex V) (p : ℕ) (v : V) : ℕ :=
  upperDeg Δ p {v}
/-- Definitional equation for `degreeCentrality`. -/
theorem degreeCentrality_def (Δ : AbstractSimplicialComplex V) (p : ℕ) (v : V) :
    degreeCentrality Δ p v = upperDeg Δ p {v} := by rfl

/-- The maximal simplicial degree centrality `c_v^{D^*} = \deg^*({v})` (`main.tex:606`). -/
noncomputable def maxDegreeCentrality (Δ : AbstractSimplicialComplex V) (v : V) : ℕ :=
  maxSimplicialDeg Δ {v}
/-- Definitional equation for `maxDegreeCentrality`. -/
theorem maxDegreeCentrality_def (Δ : AbstractSimplicialComplex V) (v : V) :
    maxDegreeCentrality Δ v = maxSimplicialDeg Δ {v} := by rfl

/-- The `(p, p)`-degree centrality `c_v^{D^{(p,p)}} = \deg_U^{(p,p)}({v})` (`main.tex:632`). -/
noncomputable def ppDegreeCentrality (Δ : AbstractSimplicialComplex V) (p : ℕ) (v : V) : ℕ :=
  hpUpperDeg Δ p p {v}
/-- Definitional equation for `ppDegreeCentrality`. -/
theorem ppDegreeCentrality_def (Δ : AbstractSimplicialComplex V) (p : ℕ) (v : V) :
    ppDegreeCentrality Δ p v = hpUpperDeg Δ p p {v} := by rfl

/-- The strict `(p, p)`-degree centrality `c_v^{D^{(p,p)^*}}` (`main.tex:632`). -/
noncomputable def strictPpDegreeCentrality (Δ : AbstractSimplicialComplex V)
    (p : ℕ) (v : V) : ℕ := strictHpUpperDeg Δ p p {v}
/-- Definitional equation for `strictPpDegreeCentrality`. -/
theorem strictPpDegreeCentrality_def (Δ : AbstractSimplicialComplex V) (p : ℕ) (v : V) :
    strictPpDegreeCentrality Δ p v = strictHpUpperDeg Δ p p {v} := by rfl

/-- Equation `\label{Eq: max simpl degree and ppdegree}` (`main.tex:636–638`). -/
theorem maxDegreeCentrality_eq_sum (Δ : AbstractSimplicialComplex V) (v : V) :
    maxDegreeCentrality Δ v =
      ∑ p ∈ Finset.Icc 1 (simplicialDim Δ), strictPpDegreeCentrality Δ p v := by
  rw [maxDegreeCentrality_def, maxSimplicialDeg_vertex_eq, maxUpperDeg_def]
  simp [strictPpDegreeCentrality_def]

private lemma card_upperAdj_vertex_iff (Δ : AbstractSimplicialComplex V) {p : ℕ} (hp : 1 ≤ p)
    (v : V) (τ : Finset V) :
    (τ.card = p + 1 ∧ UpperAdj Δ p τ {v}) ↔ τ ∈ Δ ∧ τ.card = p + 1 ∧ v ∈ τ := by
  rw [upperAdj_iff]
  refine ⟨fun ⟨hc, hτ, _, _, η, _, _, hτη, hvη⟩ ↦ ⟨hτ, hc, Finset.singleton_subset_iff.mp
    ((Finset.eq_of_subset_of_card_le hτη (by omega)) ▸ hvη)⟩, fun ⟨hτ, hc, hvτ⟩ ↦ ⟨hc, hτ,
    Δ.singleton_mem v, fun h ↦ by simp [h] at hc; omega, τ, hτ, hc, Finset.Subset.rfl, by simpa⟩⟩

/-- For `1 ≤ p`, `ppDegreeCentrality Δ p v` counts `p`-simplices of `Δ` containing `v`. -/
theorem ppDegreeCentrality_eq_ncard (Δ : AbstractSimplicialComplex V) {p : ℕ} (hp : 1 ≤ p)
    (v : V) :
    ppDegreeCentrality Δ p v = Set.ncard {τ : Finset V | τ ∈ Δ ∧ τ.card = p + 1 ∧ v ∈ τ} := by
  rw [ppDegreeCentrality_def, hpUpperDeg_def]; congr 1; ext τ
  simpa only [Set.mem_ofPred_eq, Finset.card_singleton, Nat.sub_self, zero_add] using
    card_upperAdj_vertex_iff Δ hp v τ

/-- For `1 ≤ p`, `strictPpDegreeCentrality Δ p v` counts maximal `p`-simplices at `v`. -/
theorem strictPpDegreeCentrality_eq_ncard (Δ : AbstractSimplicialComplex V) {p : ℕ} (hp : 1 ≤ p)
    (v : V) :
    strictPpDegreeCentrality Δ p v = Set.ncard {τ : Finset V |
      τ ∈ Δ ∧ τ.card = p + 1 ∧ v ∈ τ ∧ ¬ ∃ η ∈ Δ, η.card = p + 2 ∧ τ ⊆ η} := by
  rw [strictPpDegreeCentrality_def, strictHpUpperDeg_def]; congr 1; ext τ
  simp only [Set.mem_ofPred_eq, Finset.card_singleton, Nat.sub_self, zero_add, strictUpperAdj_iff]
  rw [← and_assoc, card_upperAdj_vertex_iff Δ hp v τ, and_assoc, and_assoc]
  refine and_congr_right fun hτ ↦ and_congr_right fun hc ↦ and_congr_right fun hvτ ↦ ?_
  rw [upperAdj_iff]; exact not_congr ⟨fun ⟨_, _, _, η, hη, hηc, hτη, _⟩ ↦ ⟨η, hη, hηc, hτη⟩,
    fun ⟨η, hη, hηc, hτη⟩ ↦ ⟨hτ, Δ.singleton_mem v, fun h ↦ by simp [h] at hc; omega,
      η, hη, hηc, hτη, (Finset.singleton_subset_iff.mpr hvτ).trans hτη⟩⟩

end DegreeCentralityDefs

section DegreeCentralityBounds
variable {V : Type*}

private lemma ncard_eq_card_filter {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    Set.ncard {x : α | P x} = (Finset.univ.filter P).card := by
  rw [← Set.ncard_coe_finset]; congr 1; ext x; simp

private lemma upperAdj_one_of_mem {Δ : AbstractSimplicialComplex V} {τ : Finset V} {w v : V}
    (hτ : τ ∈ Δ) (hw : w ∈ τ) (hv : v ∈ τ) (hne : w ≠ v) : UpperAdj Δ 1 {w} {v} := by
  let _ := Classical.decEq V; exact upperAdj_iff.mpr ⟨Δ.singleton_mem w, Δ.singleton_mem v,
    Finset.singleton_inj.ne.mpr hne, {w, v}, (Δ.isRelLowerSet_faces hτ).2
      (Finset.insert_subset hw (by simpa)) (Finset.insert_nonempty w {v}),
    Finset.card_pair hne, by simp, by simp⟩

private lemma hpUpperDeg_zero_one_eq_ncard (Δ : AbstractSimplicialComplex V) (v : V) :
    hpUpperDeg Δ 0 1 {v} = Set.ncard {w : V | UpperAdj Δ 1 {w} {v}} := by
  rw [hpUpperDeg_def]; symm
  refine Set.ncard_congr (fun w _ ↦ ({w} : Finset V)) (fun w hw ↦ ⟨by simp, hw⟩)
    (fun _ _ _ _ h ↦ Finset.singleton_injective h) fun τ ⟨hc, hadj⟩ ↦ ?_
  obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp (by simpa using hc); exact ⟨w, hadj, rfl⟩

private lemma ppDegreeCentrality_one_eq_ncard (Δ : AbstractSimplicialComplex V) (v : V) :
    ppDegreeCentrality Δ 1 v = Set.ncard {w : V | UpperAdj Δ 1 {w} {v}} := by classical
  rw [ppDegreeCentrality_eq_ncard Δ le_rfl v]; symm
  refine Set.ncard_congr (fun w _ ↦ ({v, w} : Finset V)) (fun w hw ↦ by
    rcases upperAdj_iff.mp hw with ⟨_, _, hne, η, hη, _, hwη, hvη⟩
    exact ⟨(Δ.isRelLowerSet_faces hη).2 (Finset.insert_subset (Finset.singleton_subset_iff.mp hvη)
      hwη) (by simp), Finset.card_pair (Finset.singleton_inj.ne.mp hne).symm, by simp⟩)
    (fun w₁ w₂ hw₁ _ heq ↦ by
      rcases Finset.mem_insert.mp (heq ▸ by simp : w₁ ∈ ({v, w₂} : Finset V)) with rfl | h
      · exact absurd rfl (Finset.singleton_inj.ne.mp (upperAdj_iff.mp hw₁).2.2.1).symm
      · simpa using h) fun τ ⟨hτ, hc, hvτ⟩ ↦ by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem hvτ, hc])
      have hm : w ∈ τ.erase v := hw ▸ by simp
      exact ⟨w, upperAdj_one_of_mem hτ (Finset.mem_of_mem_erase hm) hvτ
        (Finset.ne_of_mem_erase hm), by rw [← Finset.insert_erase hvτ, hw]⟩

private lemma ncard_upperAdj_one_eq_card_sub_one [Fintype V]
    (Δ : AbstractSimplicialComplex V) (v : V) (h : ∀ w, w ≠ v → UpperAdj Δ 1 {w} {v}) :
    Set.ncard {w : V | UpperAdj Δ 1 {w} {v}} = Fintype.card V - 1 := by classical
  rw [ncard_eq_card_filter, show Finset.univ.filter (fun w ↦ UpperAdj Δ 1 {w} {v}) =
    Finset.univ.erase v from Finset.ext fun w ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
      exact ⟨fun hw he ↦ (upperAdj_iff.mp hw).2.2.1 (by simp [he]), h w⟩,
    Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ]

private lemma sum_Icc_le_mul_dim {M : Type*} [AddCommMonoid M] [Preorder M]
    [IsOrderedAddMonoid M] (f : ℕ → M) (d : ℕ) (c : M) (h : ∀ p ∈ Finset.Icc 1 d, f p ≤ c) :
    ∑ p ∈ Finset.Icc 1 d, f p ≤ d • c :=
  (Finset.sum_le_sum h).trans_eq (by rw [Finset.sum_const, Nat.card_Icc]; simp)

/-- Theorem `\label{Thm: bound degree centrality}` (`main.tex:610–619`). -/
theorem degreeCentrality_le_sum_choose [Finite V] (Δ : AbstractSimplicialComplex V) (p : ℕ)
    (v : V) :
    degreeCentrality Δ p v ≤
      ∑ j ∈ Finset.Icc 1 (p + 1), (hpUpperDeg Δ 0 1 {v} + 1).choose j - 1 := by classical
  let _ := Fintype.ofFinite V
  rw [degreeCentrality_def, upperDeg_def, ncard_eq_card_filter,
    hpUpperDeg_zero_one_eq_ncard, ncard_eq_card_filter]
  let N := Finset.univ.filter (fun w : V ↦ UpperAdj Δ 1 {w} {v}); let S := insert v N
  refine (Finset.card_le_card (fun τ hτ ↦ ?_ : Finset.univ.filter (UpperAdj Δ p {v} ·) ⊆
    ((Finset.Icc 1 (p + 1)).biUnion (S.powersetCard ·)).erase {v})).trans_eq ?_
  · rcases upperAdj_iff.mp (Finset.mem_filter.mp hτ).2 with ⟨_, hτΔ, hne, _, hη, hηc, hvη, hτη⟩
    exact Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_biUnion.mpr ⟨τ.card, Finset.mem_Icc.mpr
      ⟨(Δ.isRelLowerSet_faces hτΔ).1.card_pos, (Finset.card_le_card hτη).trans hηc.le⟩,
      Finset.mem_powersetCard.mpr ⟨fun w hw ↦ if hwv : w = v then hwv ▸ by simp [S]
        else Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          upperAdj_one_of_mem hη (hτη hw) (Finset.singleton_subset_iff.mp hvη) hwv⟩), rfl⟩⟩⟩
  · have hSc : S.card = N.card + 1 := Finset.card_insert_of_notMem
      fun h ↦ (upperAdj_iff.mp (Finset.mem_filter.mp h).2).2.2.1 rfl
    rw [Finset.card_erase_of_mem (Finset.mem_biUnion.mpr ⟨1, Finset.mem_Icc.mpr
      ⟨le_rfl, Nat.le_add_left 1 p⟩, Finset.mem_powersetCard.mpr ⟨by simp [S], by simp⟩⟩),
      Finset.card_biUnion fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun s h1 h2 ↦
        hij ((Finset.mem_powersetCard.mp h1).2.symm.trans (Finset.mem_powersetCard.mp h2).2)]
    congr 1; exact Finset.sum_congr rfl fun j _ ↦ by rw [Finset.card_powersetCard, hSc]

/-- Remark (`main.tex:644–648`): `c_v^{D^p} ≤ c_v^{D^{(p,p)}} * (2 ^ (p + 1) - 2)`. -/
theorem degreeCentrality_le_ppDegreeCentrality_mul [Finite V] (Δ : AbstractSimplicialComplex V)
    (p : ℕ) (v : V) :
    degreeCentrality Δ p v ≤ ppDegreeCentrality Δ p v * (2 ^ (p + 1) - 2) := by classical
  let _ := Fintype.ofFinite V
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · rw [degreeCentrality_def, upperDeg_def, show {τ : Finset V | UpperAdj Δ 0 {v} τ} = ∅ from
      Set.eq_empty_of_forall_notMem fun _ h ↦ by have := h.one_le; omega, Set.ncard_empty]
    exact Nat.zero_le _
  rw [degreeCentrality_def, upperDeg_def, ppDegreeCentrality_eq_ncard Δ hp v,
    ncard_eq_card_filter, ncard_eq_card_filter]
  let P := Finset.univ.filter (fun η : Finset V ↦ η ∈ Δ ∧ η.card = p + 1 ∧ v ∈ η)
  refine (Finset.card_le_card (fun τ hτ ↦ ?_ : Finset.univ.filter (UpperAdj Δ p {v} ·) ⊆
    P.biUnion fun η ↦ (η.powerset.erase ∅).erase {v})).trans (Finset.card_biUnion_le.trans ?_)
  · rcases upperAdj_iff.mp (Finset.mem_filter.mp hτ).2 with ⟨_, hτΔ, hne, η, hη, hηc, hvη, hτη⟩
    exact Finset.mem_biUnion.mpr ⟨η, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, hη, hηc, Finset.singleton_subset_iff.mp hvη⟩, Finset.mem_erase.mpr
      ⟨hne.symm, Finset.mem_erase.mpr ⟨(Δ.isRelLowerSet_faces hτΔ).1.ne_empty, by simpa⟩⟩⟩
  · refine (Finset.sum_le_sum fun η hη ↦ le_of_eq ?_).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul])
    have hη' := (Finset.mem_filter.mp hη).2
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Finset.singleton_ne_empty v,
      Finset.mem_powerset.mpr (by simpa using hη'.2.2)⟩), Finset.card_erase_of_mem (by simp),
      Finset.card_powerset, hη'.2.1, Nat.sub_sub]

/-- Simple graph for the Remark (`main.tex:651`) family. -/
def remarkGraph (t : ℕ) : SimpleGraph (Fin (4 + t)) :=
  ⟨fun u v ↦ u ≠ v ∧ ((u.val < 4 ∧ v.val < 4) ∨ (u = 0 ∧ 4 ≤ v.val) ∨ (v = 0 ∧ 4 ≤ u.val)),
    ⟨fun _ _ ⟨hne, h⟩ ↦ ⟨hne.symm, by tauto⟩⟩, ⟨fun _ h ↦ h.1 rfl⟩⟩

/-- Adjacency characterization for `remarkGraph`. -/
@[simp, grind =] theorem remarkGraph_adj {t : ℕ} {u v : Fin (4 + t)} :
    (remarkGraph t).Adj u v ↔
      u ≠ v ∧ ((u.val < 4 ∧ v.val < 4) ∨ (u = 0 ∧ 4 ≤ v.val) ∨ (v = 0 ∧ 4 ≤ u.val)) := by rfl

/-- Simplicial complex for Remark `main.tex:651`. -/
def remarkComplex (t : ℕ) : AbstractSimplicialComplex (Fin (4 + t)) :=
  (remarkGraph t).cliqueComplex
/-- Definitional equation for `remarkComplex`. -/
theorem remarkComplex_def (t : ℕ) : remarkComplex t = (remarkGraph t).cliqueComplex := by rfl

/-- Remark (`main.tex:651`): for `p = 3` in `remarkComplex t`, the second bound is constantly `14`
while `hpUpperDeg Δ 0 1 {0} = 3 + t`. -/
theorem remark_second_bound_better_example (t : ℕ) :
    ppDegreeCentrality (remarkComplex t) 3 0 = 1 ∧
      ppDegreeCentrality (remarkComplex t) 3 0 * (2 ^ (3 + 1) - 2) = 14 ∧
      hpUpperDeg (remarkComplex t) 0 1 {0} = 3 + t ∧
      (1 ≤ t → 14 < ∑ j ∈ Finset.Icc 1 (3 + 1),
        (hpUpperDeg (remarkComplex t) 0 1 {0} + 1).choose j - 1) := by classical
  let tet : Finset (Fin (4 + t)) := (Finset.univ : Finset (Fin 4)).map (Fin.castAddEmb t)
  have htet : tet ∈ remarkComplex t := remarkComplex_def t ▸ SimpleGraph.mem_cliqueComplex_iff.mpr
    ⟨by simp [tet], fun u hu v hv hne ↦ by
      rcases Finset.mem_map.mp hu, Finset.mem_map.mp hv with ⟨⟨u', _, rfl⟩, ⟨v', _, rfl⟩⟩
      exact remarkGraph_adj.mpr ⟨hne, Or.inl ⟨u'.isLt, v'.isLt⟩⟩⟩
  have hpp3 : ppDegreeCentrality (remarkComplex t) 3 0 = 1 := by
    rw [ppDegreeCentrality_eq_ncard _ (by omega) 0]
    refine (congrArg Set.ncard ?_).trans (Set.ncard_singleton tet)
    ext τ; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    refine ⟨fun ⟨hτ, hc, _⟩ ↦ Finset.eq_of_subset_of_card_le (fun x hx ↦ by_contra fun hnot ↦
      ?_) (by simp [tet, hc]), fun h ↦ h ▸ ⟨htet, by simp [tet], Finset.mem_map.mpr ⟨0,
        Finset.mem_univ _, rfl⟩⟩⟩
    have hx4 : ¬ x.val < 4 :=
      fun hlt ↦ hnot (Finset.mem_map.mpr ⟨⟨x.val, hlt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    have hsub : τ ⊆ {0, x} := fun y hy ↦ if hyx : y = x then hyx ▸ by simp else by
      rcases (remarkGraph_adj.mp ((SimpleGraph.mem_cliqueComplex_iff.mp
        (remarkComplex_def t ▸ hτ)).2 hx hy (Ne.symm hyx))).2 with _ | ⟨_, _⟩ | ⟨_, _⟩ <;>
        simp_all
    have := (Finset.card_le_card hsub).trans (Finset.card_insert_le 0 {x}); simp [hc] at this
  have h01 : hpUpperDeg (remarkComplex t) 0 1 {0} = 3 + t := by
    rw [hpUpperDeg_zero_one_eq_ncard, ncard_upperAdj_one_eq_card_sub_one _ 0 fun w hw ↦ by
      rw [remarkComplex_def, ← graphAdj_iff_upperAdj_one, remarkGraph_adj]
      exact ⟨hw, if hw4 : w.val < 4 then Or.inl ⟨hw4, by simp⟩
        else Or.inr (Or.inr ⟨rfl, by omega⟩)⟩, Fintype.card_fin]; omega
  refine ⟨hpp3, by rw [hpp3]; norm_num, h01, fun ht ↦ ?_⟩
  have := (show ∑ j ∈ Finset.Icc 1 (3 + 1), (5 : ℕ).choose j = 30 by decide) ▸
    Finset.sum_le_sum fun j _ ↦ Nat.choose_le_choose j (show 5 ≤ 3 + t + 1 by omega)
  rw [h01]; omega

/-- Double-counting repair of `\label{Lem: degree centrality}` (`main.tex:655–662`). -/
theorem ppDegreeCentrality_mul_choose_le [Finite V] (Δ : AbstractSimplicialComplex V) {q p : ℕ}
    (hq : 1 ≤ q) (hqp : q ≤ p) (v : V) :
    ppDegreeCentrality Δ p v * p.choose q ≤
      (ppDegreeCentrality Δ 1 v - q).choose (p - q) * ppDegreeCentrality Δ q v := by classical
  let _ := Fintype.ofFinite V
  rw [ppDegreeCentrality_eq_ncard Δ (hq.trans hqp) v, ppDegreeCentrality_eq_ncard Δ hq v,
    ppDegreeCentrality_one_eq_ncard Δ v]; simp only [ncard_eq_card_filter]
  let P := Finset.univ.filter (fun τ : Finset V ↦ τ ∈ Δ ∧ τ.card = p + 1 ∧ v ∈ τ)
  let Q := Finset.univ.filter (fun σ : Finset V ↦ σ ∈ Δ ∧ σ.card = q + 1 ∧ v ∈ σ)
  let E := Finset.univ.filter (fun w : V ↦ UpperAdj Δ 1 {w} {v})
  refine (Finset.card_mul_le_card_mul (fun τ σ ↦ σ ⊆ τ) (fun τ hτ ↦ ?_)
    (fun σ hσ ↦ ?_)).trans_eq (mul_comm _ _)
  · rcases (Finset.mem_filter.mp hτ).2 with ⟨hτΔ, hτc, hvτ⟩
    rw [show p.choose q = ((τ.erase v).powersetCard q).card by
      rw [Finset.card_powersetCard, Finset.card_erase_of_mem hvτ, hτc]; simp]
    refine Finset.card_le_card_of_injOn (insert v) (fun s hs ↦ ?_) fun s₁ h₁ s₂ h₂ h ↦ ?_
    · obtain ⟨hs1, hs2⟩ := Finset.mem_powersetCard.mp hs
      have hsub := Finset.insert_subset hvτ (hs1.trans (Finset.erase_subset v τ))
      exact Finset.mem_coe.mpr ((Finset.mem_bipartiteAbove _).mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, (Δ.isRelLowerSet_faces hτΔ).2 hsub (by simp), by rw
          [Finset.card_insert_of_notMem fun hv ↦ Finset.notMem_erase v τ (hs1 hv), hs2],
        by simp⟩, hsub⟩)
    · have hv {s} (hs : s ∈ (↑((τ.erase v).powersetCard q) : Set (Finset V))) : v ∉ s :=
        fun hv ↦ Finset.notMem_erase v τ ((Finset.mem_powersetCard.mp hs).1 hv)
      have h' := congrArg (Finset.erase · v) h
      rwa [Finset.erase_insert (hv h₁), Finset.erase_insert (hv h₂)] at h'
  · rcases (Finset.mem_filter.mp hσ).2 with ⟨hσΔ, hσc, hvσ⟩
    rw [← show (E \ σ.erase v).card = E.card - q by
      rw [Finset.card_sdiff_of_subset fun w hw ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        upperAdj_one_of_mem hσΔ (Finset.mem_of_mem_erase hw) hvσ (Finset.ne_of_mem_erase hw)⟩,
        Finset.card_erase_of_mem hvσ, hσc, Nat.add_sub_cancel], ← Finset.card_powersetCard]
    refine Finset.card_le_card_of_injOn (· \ σ) (fun τ hτ ↦ ?_) fun τ₁ h₁ τ₂ h₂ heq ↦ ?_
    · obtain ⟨hτP, hστ⟩ := (Finset.mem_bipartiteBelow _).mp (Finset.mem_coe.mp hτ)
      rcases (Finset.mem_filter.mp hτP).2 with ⟨hτΔ, hτc, hvτ⟩
      exact Finset.mem_coe.mpr <| Finset.mem_powersetCard.mpr ⟨fun w hw ↦ by
        rcases Finset.mem_sdiff.mp hw with ⟨hwτ, hwσ⟩
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, upperAdj_one_of_mem
          hτΔ hwτ hvτ fun h ↦ hwσ (h ▸ hvσ)⟩, fun h ↦ hwσ (Finset.mem_of_mem_erase h)⟩,
        by rw [Finset.card_sdiff_of_subset hστ, hτc, hσc]; omega⟩
    · dsimp only at heq; rw [Finset.mem_coe, Finset.mem_bipartiteBelow] at h₁ h₂
      rw [← Finset.union_sdiff_of_subset h₁.2, heq, Finset.union_sdiff_of_subset h₂.2]

/-- Binomial upper bound on `ppDegreeCentrality`. -/
theorem ppDegreeCentrality_le_choose [Finite V] (Δ : AbstractSimplicialComplex V) (p : ℕ)
    (v : V) : ppDegreeCentrality Δ p v ≤ (ppDegreeCentrality Δ 1 v).choose p := by
  rcases p with _ | k
  · rw [ppDegreeCentrality_def, hpUpperDeg_def, show {τ : Finset V |
      τ.card = ({v} : Finset V).card - 1 + 0 + 1 ∧ UpperAdj Δ 0 τ {v}} = ∅ from
      Set.eq_empty_of_forall_notMem fun _ h ↦ by have := h.2.one_le; omega, Set.ncard_empty]
    exact Nat.zero_le _
  · have h := ppDegreeCentrality_mul_choose_le Δ (q := 1) (p := k + 1) le_rfl (by omega) v
    rw [Nat.choose_one_right, k.add_sub_cancel] at h
    rcases hn : ppDegreeCentrality Δ 1 v with _ | n
    · simp [hn] at h; simp [h]
    · rw [hn, Nat.succ_sub_one, mul_comm (n.choose k), Nat.add_one_mul_choose_eq] at h
      exact Nat.le_of_mul_le_mul_right h (Nat.succ_pos k)

/-- Positivity monotonicity for `ppDegreeCentrality`. -/
theorem ppDegreeCentrality_pos_of_le [Finite V] (Δ : AbstractSimplicialComplex V) {q p : ℕ}
    (hq : 1 ≤ q) (hqp : q ≤ p) (v : V) (hp : 0 < ppDegreeCentrality Δ p v) :
    0 < ppDegreeCentrality Δ q v := by classical
  rw [ppDegreeCentrality_eq_ncard Δ (hq.trans hqp) v] at hp
  obtain ⟨τ, hτΔ, hτc, hvτ⟩ := Set.nonempty_of_ncard_ne_zero hp.ne'
  obtain ⟨s, hs, hsc⟩ := Finset.exists_subset_card_eq
    (by rw [Finset.card_erase_of_mem hvτ, hτc]; omega : q ≤ (τ.erase v).card)
  exact ppDegreeCentrality_eq_ncard Δ hq v ▸ (Set.ncard_pos (Set.toFinite _)).mpr ⟨insert v s,
    (Δ.isRelLowerSet_faces hτΔ).2 (Finset.insert_subset hvτ (hs.trans (Finset.erase_subset v τ)))
      (by simp), by rw [Finset.card_insert_of_notMem fun hv ↦ Finset.notMem_erase v τ (hs hv),
        hsc], by simp⟩

/-- Strict `(p, p)`-degree centrality is bounded above by `(p, p)`-degree centrality. -/
theorem strictPpDegreeCentrality_le_ppDegreeCentrality [Finite V]
    (Δ : AbstractSimplicialComplex V) (p : ℕ) (v : V) :
    strictPpDegreeCentrality Δ p v ≤ ppDegreeCentrality Δ p v := by
  rw [strictPpDegreeCentrality_def, strictHpUpperDeg_def, ppDegreeCentrality_def, hpUpperDeg_def]
  exact Set.ncard_le_ncard (fun _ ⟨hc, h⟩ ↦ ⟨hc, (strictUpperAdj_iff.mp h).1⟩) (Set.toFinite _)

/-- Conditional repair of `\label{Eq: computational efford degree centrality}`
(`main.tex:666`). -/
theorem maxDegreeCentrality_le_mul_of_le [Finite V] (Δ : AbstractSimplicialComplex V) (v : V)
    (hmono : ∀ p ∈ Finset.Icc 1 (simplicialDim Δ),
      ppDegreeCentrality Δ p v ≤ ppDegreeCentrality Δ 1 v) :
    maxDegreeCentrality Δ v ≤ ppDegreeCentrality Δ 1 v * simplicialDim Δ := by
  rw [maxDegreeCentrality_eq_sum]
  exact (sum_Icc_le_mul_dim (strictPpDegreeCentrality Δ · v) (simplicialDim Δ)
    (ppDegreeCentrality Δ 1 v) fun p hp ↦ (strictPpDegreeCentrality_le_ppDegreeCentrality Δ p
      v).trans (hmono p hp)).trans_eq (by simp [mul_comm])

private lemma maxDegreeCentrality_antichain [Finite V] (Δ : AbstractSimplicialComplex V)
    (v : V) : ∃ 𝒜 : Finset (Finset {w : V // UpperAdj Δ 1 {w} {v}}),
      𝒜.card = maxDegreeCentrality Δ v ∧ IsAntichain (· ⊆ ·) (SetLike.coe 𝒜) ∧ ∅ ∉ 𝒜 := by
  classical
  let _ := Fintype.ofFinite V
  let F := (Finset.Icc 1 (simplicialDim Δ)).biUnion fun p : ℕ ↦ Finset.univ.filter
    fun τ : Finset V ↦ τ ∈ Δ ∧ τ.card = p + 1 ∧ v ∈ τ ∧ ¬ ∃ η ∈ Δ, η.card = p + 2 ∧ τ ⊆ η
  have hF {τ} (hτ : τ ∈ F) :
      τ ∈ Δ ∧ 2 ≤ τ.card ∧ v ∈ τ ∧ ¬ ∃ η ∈ Δ, η.card = τ.card + 1 ∧ τ ⊆ η := by
    rcases Finset.mem_biUnion.mp hτ with ⟨p, hp, h1⟩; rw [Finset.mem_filter] at h1
    have := (Finset.mem_Icc.mp hp).1; exact ⟨h1.2.1, by omega, h1.2.2.2.1, h1.2.2.1 ▸ h1.2.2.2.2⟩
  let g : Finset V → Finset {w : V // UpperAdj Δ 1 {w} {v}} := fun τ ↦ (τ.erase v).subtype _
  have hmap {τ} (hτ : τ ∈ F) : (g τ).map (Function.Embedding.subtype _) = τ.erase v :=
    (Finset.subtype_map _).trans <| Finset.filter_eq_self.mpr fun w hw ↦ upperAdj_one_of_mem
      (hF hτ).1 (Finset.mem_of_mem_erase hw) (hF hτ).2.2.1 (Finset.ne_of_mem_erase hw)
  refine ⟨F.image g, ?_, fun s₁ hs₁ s₂ hs₂ hne hsub ↦ ?_, fun hmem ↦ ?_⟩
  · rw [Finset.card_image_of_injOn fun τ₁ h₁ τ₂ h₂ heq ↦ by
      have hm := hmap h₁ ▸ hmap h₂ ▸ congrArg (Finset.map (Function.Embedding.subtype _)) heq
      rw [← Finset.insert_erase (hF h₁).2.2.1, hm, Finset.insert_erase (hF h₂).2.2.1],
      maxDegreeCentrality_eq_sum, Finset.card_biUnion fun p₁ _ p₂ _ hne ↦ Finset.disjoint_left.mpr
        fun τ h1 h2 ↦ hne (by simp only [Finset.mem_filter] at h1 h2; omega)]
    exact Finset.sum_congr rfl fun p hp ↦ by
      rw [strictPpDegreeCentrality_eq_ncard Δ (Finset.mem_Icc.mp hp).1 v, ncard_eq_card_filter]
  · rcases Finset.mem_image.mp hs₁, Finset.mem_image.mp hs₂ with ⟨⟨τ₁, h₁, rfl⟩, ⟨τ₂, h₂, rfl⟩⟩
    have hτsub : τ₁ ⊆ τ₂ := (Finset.insert_erase (hF h₁).2.2.1).symm ▸
      (Finset.insert_erase (hF h₂).2.2.1).symm ▸ Finset.insert_subset_insert v
        (hmap h₁ ▸ hmap h₂ ▸ Finset.map_subset_map.mpr hsub)
    obtain ⟨y, hy⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr
      ⟨hτsub, fun h ↦ hne (congrArg g h)⟩)
    exact (hF h₁).2.2.2 ⟨insert y τ₁, (Δ.isRelLowerSet_faces (hF h₂).1).2
      (Finset.insert_subset hy.1 hτsub) (Finset.insert_nonempty y τ₁),
      Finset.card_insert_of_notMem hy.2, Finset.subset_insert y τ₁⟩
  · rcases Finset.mem_image.mp hmem with ⟨τ, hτ, heq⟩
    have hc := Finset.card_erase_of_mem (hF hτ).2.2.1; have := (hF hτ).2.1
    rw [← hmap hτ, heq, Finset.map_empty, Finset.card_empty] at hc; omega

/-- Sperner repair of `\label{Eq: computational efford degree centrality}` (`main.tex:666`)
via LYM inequality `Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose`. -/
theorem maxDegreeCentrality_le_choose_half [Finite V] (Δ : AbstractSimplicialComplex V)
    (v : V) :
    maxDegreeCentrality Δ v ≤
      (ppDegreeCentrality Δ 1 v).choose (ppDegreeCentrality Δ 1 v / 2) := by classical
  let _ := Fintype.ofFinite V
  rw [ppDegreeCentrality_one_eq_ncard Δ v, ncard_eq_card_filter,
    ← Fintype.card_subtype (fun w : V ↦ UpperAdj Δ 1 {w} {v})]
  obtain ⟨𝒜, hcard, h𝒜, _⟩ := maxDegreeCentrality_antichain Δ v
  set n := Fintype.card {w : V // UpperAdj Δ 1 {w} {v}}
  have hmid := (Nat.cast_pos (α := ℚ)).mpr (Nat.choose_pos (Nat.div_le_self n 2))
  have hsum : (𝒜.card : ℚ) / (n.choose (n / 2) : ℚ) ≤ 1 := by
    rw [div_eq_mul_inv, ← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum fun t _ ↦ inv_anti₀ (Nat.cast_pos.mpr (Nat.choose_pos
      (Finset.card_le_univ t))) (Nat.cast_le.mpr (Nat.choose_le_middle t.card n))).trans
      (Finset.lubell_yamamoto_meshalkin_inequality_sum_inv_choose (𝕜 := ℚ) h𝒜)
  exact Nat.cast_le.mp (hcard ▸ (div_le_one hmid).mp hsum)

/-- Unconditional exponential repair of `\label{Eq: computational efford degree centrality}`
(`main.tex:666`): `maxDegreeCentrality Δ v ≤ 2 ^ ppDegreeCentrality Δ 1 v - 1`. -/
theorem maxDegreeCentrality_le_two_pow_sub_one [Finite V] (Δ : AbstractSimplicialComplex V)
    (v : V) : maxDegreeCentrality Δ v ≤ 2 ^ ppDegreeCentrality Δ 1 v - 1 := by classical
  let _ := Fintype.ofFinite V
  obtain ⟨𝒜, hcard, _, hne⟩ := maxDegreeCentrality_antichain Δ v
  rw [ppDegreeCentrality_one_eq_ncard Δ v, ncard_eq_card_filter,
    ← Fintype.card_subtype (fun w : V ↦ UpperAdj Δ 1 {w} {v}), ← hcard]
  exact (Finset.card_le_card (t := Finset.univ.erase ∅) fun s hs ↦ Finset.mem_erase.mpr
    ⟨fun h ↦ hne (h ▸ hs), by simp⟩).trans_eq (by simp [Finset.card_erase_of_mem])

end DegreeCentralityBounds

section ExampleDegreeCentrality

/-- Left complex of `\label{Exa: degree centrality}` (`main.tex:696–793`): tetrahedron on
`Fin 4`, with vertex `0` representing `\sigma_1`. -/
def exaDegreeLeft : AbstractSimplicialComplex (Fin 4) := ⊤
/-- Definitional equation for `exaDegreeLeft`. -/
theorem exaDegreeLeft_def : exaDegreeLeft = (⊤ : AbstractSimplicialComplex (Fin 4)) := by rfl

private def exaRightAdj (u v : Fin 9) : Bool :=
  (u == 0 && v != 0) || (v == 0 && u != 0) ||
  ((u == 1 && v == 2) || (u == 2 && v == 1)) || ((u == 2 && v == 3) || (u == 3 && v == 2)) ||
  ((u == 4 && v == 5) || (u == 5 && v == 4)) || ((u == 5 && v == 6) || (u == 6 && v == 5)) ||
  ((u == 6 && v == 7) || (u == 7 && v == 6)) || ((u == 7 && v == 8) || (u == 8 && v == 7))

/-- Graph underlying the right complex of `\label{Exa: degree centrality}`
(`main.tex:768–785`). -/
def exaDegreeRightGraph : SimpleGraph (Fin 9) :=
  ⟨fun u v ↦ exaRightAdj u v = true, ⟨by decide⟩, ⟨by decide⟩⟩
private lemma exaDegreeRightGraph_adj {u v : Fin 9} :
    exaDegreeRightGraph.Adj u v ↔ exaRightAdj u v = true := Iff.rfl
/-- Right complex of `\label{Exa: degree centrality}` (`main.tex:696–793`). -/
def exaDegreeRight : AbstractSimplicialComplex (Fin 9) := exaDegreeRightGraph.cliqueComplex
/-- Definitional equation for `exaDegreeRight`. -/
theorem exaDegreeRight_def : exaDegreeRight = exaDegreeRightGraph.cliqueComplex := by rfl

private lemma strictPp_eq_zero {V : Type*} (Δ : AbstractSimplicialComplex V) {p : ℕ}
    (hp : 1 ≤ p) (v : V)
    (h : ∀ τ ∈ Δ, τ.card = p + 1 → v ∈ τ → ∃ η ∈ Δ, η.card = p + 2 ∧ τ ⊆ η) :
    strictPpDegreeCentrality Δ p v = 0 := by
  rw [strictPpDegreeCentrality_eq_ncard Δ hp v]
  refine (congrArg Set.ncard ?_).trans (Set.ncard_empty (Finset V)); ext τ; simpa using h τ

private lemma cliqueComplex_card_le_three {n : ℕ} {G : SimpleGraph (Fin (n + 1))}
    {adj : Fin (n + 1) → Fin (n + 1) → Bool} (hadj : ∀ {u v}, G.Adj u v ↔ adj u v = true)
    (h0 : ∀ a b c : Fin (n + 1), a ≠ 0 → b ≠ 0 → c ≠ 0 → a ≠ b → a ≠ c → b ≠ c →
      ¬ (adj a b = true ∧ adj a c = true ∧ adj b c = true))
    {σ : Finset (Fin (n + 1))} (hσ : σ ∈ G.cliqueComplex) : σ.card ≤ 3 := by
  rw [SimpleGraph.mem_cliqueComplex_iff] at hσ; by_contra! h4
  obtain ⟨η, hηsub, hηc⟩ := Finset.exists_subset_card_eq
    (by have := Finset.pred_card_le_card_erase (a := 0) (s := σ); omega : 3 ≤ (σ.erase 0).card)
  obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hηc
  have hm {x} (hx : x ∈ ({a, b, c} : Finset _)) : x ∈ σ ∧ x ≠ 0 :=
    ⟨Finset.erase_subset 0 σ (hηsub hx), Finset.ne_of_mem_erase (hηsub hx)⟩
  exact h0 a b c (hm (by simp)).2 (hm (by simp)).2 (hm (by simp)).2 hab hac hbc
    ⟨hadj.mp (hσ.2 (hm (by simp)).1 (hm (by simp)).1 hab),
     hadj.mp (hσ.2 (hm (by simp)).1 (hm (by simp)).1 hac),
     hadj.mp (hσ.2 (hm (by simp)).1 (hm (by simp)).1 hbc)⟩

/-- `simplicialDim exaDegreeLeft = 3`. -/
theorem simplicialDim_exaDegreeLeft : simplicialDim exaDegreeLeft = 3 :=
  le_antisymm (simplicialDim_le_iff.mpr fun σ _ ↦ (Finset.card_le_univ σ).trans (by decide)) <| by
    simpa using card_sub_one_le_simplicialDim (show (Finset.univ : Finset (Fin 4)) ∈
      exaDegreeLeft from exaDegreeLeft_def ▸ Finset.univ_nonempty)

/-- `ppDegreeCentrality exaDegreeLeft 1 0 = 3`. -/
theorem ppDegreeCentrality_exaDegreeLeft_one : ppDegreeCentrality exaDegreeLeft 1 0 = 3 := by
  rw [ppDegreeCentrality_one_eq_ncard, ncard_upperAdj_one_eq_card_sub_one _ 0 fun w hw ↦
    upperAdj_one_of_mem (show ({w, 0} : Finset (Fin 4)) ∈ exaDegreeLeft from
      exaDegreeLeft_def ▸ Finset.insert_nonempty w {0}) (by simp) (by simp) hw, Fintype.card_fin]

private lemma strictPp_exaDegreeLeft_lt {p : ℕ} (hp1 : 1 ≤ p) (hp3 : p < 3) :
    strictPpDegreeCentrality exaDegreeLeft p 0 = 0 :=
  strictPp_eq_zero exaDegreeLeft hp1 0 fun τ _ hc _ ↦ by
    obtain ⟨x, hx⟩ : ∃ x : Fin 4, x ∉ τ := by_contra fun h ↦ by
      push Not at h; have := Finset.eq_univ_iff_forall.mpr h ▸ hc; simp at this; omega
    exact ⟨insert x τ, Finset.insert_nonempty x τ,
      by rw [Finset.card_insert_of_notMem hx, hc], Finset.subset_insert _ _⟩

/-- `strictPpDegreeCentrality exaDegreeLeft 2 0 = 0`. -/
theorem strictPpDegreeCentrality_exaDegreeLeft_two :
    strictPpDegreeCentrality exaDegreeLeft 2 0 = 0 :=
  strictPp_exaDegreeLeft_lt (by omega) (by omega)

/-- `strictPpDegreeCentrality exaDegreeLeft 3 0 = 1`. -/
theorem strictPpDegreeCentrality_exaDegreeLeft_three :
    strictPpDegreeCentrality exaDegreeLeft 3 0 = 1 := by
  rw [strictPpDegreeCentrality_eq_ncard exaDegreeLeft (by omega) 0]
  refine (congrArg Set.ncard ?_).trans (Set.ncard_singleton Finset.univ)
  ext τ; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
  exact ⟨fun ⟨_, hc, _, _⟩ ↦ Finset.eq_univ_of_card τ (by simpa using hc), fun h ↦ h ▸
    ⟨Finset.univ_nonempty, by decide, Finset.mem_univ 0, fun ⟨η, _, hc, _⟩ ↦
      absurd (hc ▸ Finset.card_le_univ η) (by decide)⟩⟩

/-- `maxDegreeCentrality exaDegreeLeft 0 = 1`. -/
theorem maxDegreeCentrality_exaDegreeLeft : maxDegreeCentrality exaDegreeLeft 0 = 1 := by
  rw [maxDegreeCentrality_eq_sum, simplicialDim_exaDegreeLeft,
    show Finset.Icc 1 3 = {1, 2, 3} from by decide]
  simp [strictPp_exaDegreeLeft_lt, strictPpDegreeCentrality_exaDegreeLeft_three]

private lemma exaRight_clique3 {a b c : Fin 9} (hab : exaRightAdj a b = true)
    (hac : exaRightAdj a c = true) (hbc : exaRightAdj b c = true) :
    ({a, b, c} : Finset (Fin 9)) ∈ exaDegreeRight := by
  rw [exaDegreeRight_def, SimpleGraph.mem_cliqueComplex_iff]
  refine ⟨by simp, fun u hu v hv hne ↦ exaDegreeRightGraph_adj.mpr ?_⟩
  have hsym : ∀ x y : Fin 9, exaRightAdj x y = exaRightAdj y x := by decide
  simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;> first
    | exact absurd rfl hne | assumption | exact (hsym _ _).trans ‹_›

private lemma exaRight_no_k4 (σ : Finset (Fin 9)) (hσ : σ ∈ exaDegreeRight) : σ.card ≤ 3 :=
  cliqueComplex_card_le_three exaDegreeRightGraph_adj (by decide) (exaDegreeRight_def ▸ hσ)

/-- `simplicialDim exaDegreeRight = 2`. -/
theorem simplicialDim_exaDegreeRight : simplicialDim exaDegreeRight = 2 :=
  le_antisymm (simplicialDim_le_iff.mpr exaRight_no_k4) <| by
    simpa using card_sub_one_le_simplicialDim
      (exaRight_clique3 (a := 0) (b := 1) (c := 2) (by decide) (by decide) (by decide))

/-- `ppDegreeCentrality exaDegreeRight 1 0 = 8`. -/
theorem ppDegreeCentrality_exaDegreeRight_one : ppDegreeCentrality exaDegreeRight 1 0 = 8 := by
  rw [ppDegreeCentrality_one_eq_ncard, ncard_upperAdj_one_eq_card_sub_one _ 0 fun w hw ↦ by
    rw [exaDegreeRight_def, ← graphAdj_iff_upperAdj_one, exaDegreeRightGraph_adj]
    revert w hw; decide, Fintype.card_fin]

private def exaRightZeroTriangles : Finset (Finset (Fin 9)) :=
  {{0, 1, 2}, {0, 2, 3}, {0, 4, 5}, {0, 5, 6}, {0, 6, 7}, {0, 7, 8}}

/-- `strictPpDegreeCentrality exaDegreeRight 2 0 = 6`. -/
theorem strictPpDegreeCentrality_exaDegreeRight_two :
    strictPpDegreeCentrality exaDegreeRight 2 0 = 6 := by
  rw [strictPpDegreeCentrality_eq_ncard exaDegreeRight (by omega) 0]
  refine (congrArg Set.ncard ?_).trans
    ((Set.ncard_coe_finset exaRightZeroTriangles).trans (by decide))
  ext τ; simp only [Set.mem_ofPred_eq, Finset.mem_coe]; refine ⟨?_, fun hτ ↦ ?_⟩
  · rintro ⟨hτ, hc, h0τ, _⟩
    obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.mp (by rw [Finset.card_erase_of_mem h0τ, hc])
    have hm {x} (hx : x ∈ ({a, b} : Finset _)) := Finset.mem_erase.mp (h ▸ hx)
    rw [← Finset.insert_erase h0τ, h]
    exact (by decide : ∀ x y : Fin 9, x ≠ 0 → y ≠ 0 → x ≠ y → exaRightAdj x y = true →
      ({0, x, y} : Finset (Fin 9)) ∈ exaRightZeroTriangles) a b (hm (by simp)).1
      (hm (by simp)).1 hab ((SimpleGraph.mem_cliqueComplex_iff.mp
        (exaDegreeRight_def ▸ hτ)).2 (hm (by simp)).2 (hm (by simp)).2 hab)
  · simp only [exaRightZeroTriangles, Finset.mem_insert, Finset.mem_singleton] at hτ
    rcases hτ with rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨exaRight_clique3
      (by decide) (by decide) (by decide), by decide, by decide,
      fun ⟨η, hη, _, _⟩ ↦ by have := exaRight_no_k4 η hη; omega⟩

/-- `strictPpDegreeCentrality exaDegreeRight 3 0 = 0`. -/
theorem strictPpDegreeCentrality_exaDegreeRight_three :
    strictPpDegreeCentrality exaDegreeRight 3 0 = 0 :=
  strictPp_eq_zero exaDegreeRight (by omega) 0 fun τ hτ _ _ ↦
    False.elim (by have := exaRight_no_k4 τ hτ; omega)

/-- `maxDegreeCentrality exaDegreeRight 0 = 6`. -/
theorem maxDegreeCentrality_exaDegreeRight : maxDegreeCentrality exaDegreeRight 0 = 6 := by
  rw [maxDegreeCentrality_eq_sum, simplicialDim_exaDegreeRight,
    show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide),
    strictPp_eq_zero exaDegreeRight le_rfl 0 fun τ _ hc h0τ ↦ by
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp (by rw [Finset.card_erase_of_mem h0τ, hc])
      have hw0 : w ≠ 0 := Finset.ne_of_mem_erase (hw ▸ by simp : w ∈ τ.erase 0)
      obtain ⟨u, hu0, hux, h0w, h0u, hwu⟩ := (by decide : ∀ x : Fin 9, x ≠ 0 → ∃ u, u ≠ 0 ∧
        u ≠ x ∧ exaRightAdj 0 x = true ∧ exaRightAdj 0 u = true ∧ exaRightAdj x u = true) w hw0
      exact ⟨{0, w, u}, exaRight_clique3 h0w h0u hwu,
        by rw [Finset.card_insert_of_notMem (by simp [hw0.symm, hu0.symm]),
          Finset.card_pair hux.symm], by rw [← Finset.insert_erase h0τ, hw]; simp⟩,
    zero_add, strictPpDegreeCentrality_exaDegreeRight_two]

/-- Summary of `\label{Exa: degree centrality}` (`main.tex:696–705`). -/
theorem exaDegree_comparison :
    strictPpDegreeCentrality exaDegreeLeft 3 0 = 1 ∧
      strictPpDegreeCentrality exaDegreeRight 3 0 = 0 ∧
      strictPpDegreeCentrality exaDegreeLeft 2 0 = 0 ∧
      strictPpDegreeCentrality exaDegreeRight 2 0 = 6 ∧
      maxDegreeCentrality exaDegreeLeft 0 = 1 ∧ maxDegreeCentrality exaDegreeRight 0 = 6 ∧
      ppDegreeCentrality exaDegreeLeft 1 0 = 3 ∧ ppDegreeCentrality exaDegreeRight 1 0 = 8 :=
  ⟨strictPpDegreeCentrality_exaDegreeLeft_three, strictPpDegreeCentrality_exaDegreeRight_three,
    strictPpDegreeCentrality_exaDegreeLeft_two, strictPpDegreeCentrality_exaDegreeRight_two,
    maxDegreeCentrality_exaDegreeLeft, maxDegreeCentrality_exaDegreeRight,
    ppDegreeCentrality_exaDegreeLeft_one, ppDegreeCentrality_exaDegreeRight_one⟩

end ExampleDegreeCentrality

section ClosenessCentrality
variable {V : Type*}

/-- Two vertices `u, v` are `p`-connected (`main.tex:797–800`). -/
def IsPConnected (Δ : AbstractSimplicialComplex V) (p : ℕ) (u v : V) : Prop :=
  (pUpperAdjGraph Δ p).Reachable u v
/-- Definitional equation for `IsPConnected`. -/
theorem isPConnected_def (Δ : AbstractSimplicialComplex V) (p : ℕ) (u v : V) :
    IsPConnected Δ p u v = (pUpperAdjGraph Δ p).Reachable u v := by rfl
/-- Characterization of `IsPConnected`. -/
@[simp, grind =] theorem isPConnected_iff {Δ : AbstractSimplicialComplex V} {p : ℕ} {u v : V} :
    IsPConnected Δ p u v ↔ (pUpperAdjGraph Δ p).Reachable u v := by rfl

/-- The `p`-distance `d_p(u, v)` (`main.tex:811`), defined as `(pUpperAdjGraph Δ p).edist u v`. -/
noncomputable def pDist (Δ : AbstractSimplicialComplex V) (p : ℕ) (u v : V) : ℕ∞ :=
  (pUpperAdjGraph Δ p).edist u v
/-- Definitional equation for `pDist`. -/
theorem pDist_def (Δ : AbstractSimplicialComplex V) (p : ℕ) (u v : V) :
    pDist Δ p u v = (pUpperAdjGraph Δ p).edist u v := by rfl
/-- For `1 ≤ p`, `pDist Δ 1 u v ≤ pDist Δ p u v` (`main.tex:844`). -/
theorem pDist_one_le (Δ : AbstractSimplicialComplex V) {p : ℕ} (hp : 1 ≤ p) (u v : V) :
    pDist Δ 1 u v ≤ pDist Δ p u v :=
  SimpleGraph.edist_anti (pUpperAdjGraph_le_of_le Δ le_rfl hp)

/-- Literal mixed `p`-walk (`main.tex:802–811`). -/
inductive MixedPWalk (Δ : AbstractSimplicialComplex V) : ℕ → V → V → Type _
  /-- Single `q`-upper-adjacent step. -/
  | single {u v : V} (q : ℕ) (hq : 1 ≤ q) (h : UpperAdj Δ q {u} {v}) : MixedPWalk Δ q u v
  /-- Prepend a `q`-upper-adjacent step to a walk. -/
  | cons {u w v : V} {m : ℕ} (q : ℕ) (hq : 1 ≤ q) (h : UpperAdj Δ q {u} {w})
      (rest : MixedPWalk Δ m w v) : MixedPWalk Δ (max q m) u v

/-- Number of edges in a `MixedPWalk`. -/
def MixedPWalk.length {Δ : AbstractSimplicialComplex V} {p : ℕ} {u v : V} :
    MixedPWalk Δ p u v → ℕ
  | .single _ _ _ => 1
  | .cons _ _ _ rest => rest.length + 1
/-- Every `MixedPWalk` has positive edge length. -/
theorem MixedPWalk.length_pos {Δ : AbstractSimplicialComplex V} {p : ℕ} {u v : V}
    (w : MixedPWalk Δ p u v) : 0 < w.length := by cases w <;> simp [MixedPWalk.length]

/-- Forget step dimensions of a `MixedPWalk` to obtain a walk in `pUpperAdjGraph Δ 1`. -/
def MixedPWalk.toOneWalk {Δ : AbstractSimplicialComplex V} {p : ℕ} {u v : V} :
    MixedPWalk Δ p u v → (pUpperAdjGraph Δ 1).Walk u v
  | .single _ hq h => .cons (pUpperAdjGraph_adj.mpr (h.vertex_downward le_rfl hq)) .nil
  | .cons _ hq h rest =>
      .cons (pUpperAdjGraph_adj.mpr (h.vertex_downward le_rfl hq)) rest.toOneWalk
/-- `MixedPWalk.toOneWalk` preserves length. -/
@[simp] theorem MixedPWalk.length_toOneWalk {Δ : AbstractSimplicialComplex V} {p : ℕ} {u v : V}
    (w : MixedPWalk Δ p u v) : w.toOneWalk.length = w.length := by
  induction w <;> simp [MixedPWalk.toOneWalk, MixedPWalk.length, *]

/-- Lift any nonempty walk in `pUpperAdjGraph Δ 1` to a `MixedPWalk Δ 1 u v` of equal length. -/
def MixedPWalk.ofOneWalk {Δ : AbstractSimplicialComplex V} :
    ∀ {u v : V} (w : (pUpperAdjGraph Δ 1).Walk u v), 0 < w.length → MixedPWalk Δ 1 u v
  | _, _, .nil, h => absurd h (Nat.lt_irrefl 0)
  | _, _, .cons hadj .nil, _ => .single 1 le_rfl (pUpperAdjGraph_adj.mp hadj)
  | _, _, .cons hadj (.cons hadj' rest), _ => .cons 1 le_rfl (pUpperAdjGraph_adj.mp hadj)
      (MixedPWalk.ofOneWalk (.cons hadj' rest) (Nat.succ_pos _))
/-- `MixedPWalk.ofOneWalk` preserves length. -/
@[simp] theorem MixedPWalk.length_ofOneWalk {Δ : AbstractSimplicialComplex V} :
    ∀ {u v : V} (w : (pUpperAdjGraph Δ 1).Walk u v) (hw : 0 < w.length),
      (MixedPWalk.ofOneWalk w hw).length = w.length
  | _, _, .nil, hw => absurd hw (Nat.lt_irrefl 0)
  | _, _, .cons _ .nil, _ => rfl
  | _, _, .cons _ (.cons _ _), _ => congrArg (· + 1) (MixedPWalk.length_ofOneWalk _ _)

/-- Distance under `MixedPWalk` (`main.tex:811`). -/
noncomputable def mixedPDist (Δ : AbstractSimplicialComplex V) (p : ℕ) (u v : V) : ℕ∞ :=
  ⨅ w : MixedPWalk Δ p u v, (w.length : ℕ∞)
/-- Definitional equation for `mixedPDist`. -/
theorem mixedPDist_def (Δ : AbstractSimplicialComplex V) (p : ℕ) (u v : V) :
    mixedPDist Δ p u v = ⨅ w : MixedPWalk Δ p u v, (w.length : ℕ∞) := by rfl
/-- Every mixed `p`-walk distance is at least the mixed `1`-walk distance. -/
theorem mixedPDist_one_le (Δ : AbstractSimplicialComplex V) (p : ℕ) (u v : V) :
    mixedPDist Δ 1 u v ≤ mixedPDist Δ p u v :=
  le_iInf fun w ↦ (iInf_le (fun w' : MixedPWalk Δ 1 u v ↦ (w'.length : ℕ∞))
    (MixedPWalk.ofOneWalk w.toOneWalk (by simpa using w.length_pos))).trans_eq (by simp)

/-- Reciprocal map `ℕ∞ → ℝ` with `1 / ∞ = 0` (`main.tex:821`). -/
noncomputable def invENat (x : ℕ∞) : ℝ := if x = ⊤ then 0 else 1 / (x.toNat : ℝ)
/-- Definitional equation for `invENat`. -/
theorem invENat_def (x : ℕ∞) : invENat x = if x = ⊤ then 0 else 1 / (x.toNat : ℝ) := by rfl
/-- `invENat ⊤ = 0`. -/
@[simp] theorem invENat_top : invENat ⊤ = 0 := by simp [invENat_def]
/-- `invENat (n : ℕ∞) = 1 / (n : ℝ)`. -/
@[simp] theorem invENat_coe (n : ℕ) : invENat (n : ℕ∞) = 1 / (n : ℝ) := by simp [invENat_def]

private lemma invENat_anti_of_pos {x y : ℕ∞} (hx : 0 < x) (hxy : x ≤ y) :
    invENat y ≤ invENat x := by
  rcases eq_or_ne y ⊤ with rfl | hy
  · rw [invENat_top, invENat_def]; split_ifs <;> positivity
  · obtain ⟨_, rfl⟩ := ENat.ne_top_iff_exists.mp (fun h ↦ hy (top_le_iff.mp (h ▸ hxy)))
    obtain ⟨_, rfl⟩ := ENat.ne_top_iff_exists.mp hy; rw [invENat_coe, invENat_coe]
    exact one_div_le_one_div_of_le (Nat.cast_pos.mpr (by exact_mod_cast hx))
      (Nat.cast_le.mpr (by exact_mod_cast hxy))

/-- The `p`-closeness centrality `c_v^{C^p}` (`\label{Def: closeness centrality}`,
`main.tex:820`). -/
noncomputable def closenessCentrality [Finite V] (Δ : AbstractSimplicialComplex V) (p : ℕ)
    (v : V) : ℝ :=
  let _ := Fintype.ofFinite V; let _ := Classical.decEq V
  invENat (∑ w ∈ Finset.univ.erase v, pDist Δ p v w)
/-- Evaluational equation for `closenessCentrality`. -/
theorem closenessCentrality_def [Fintype V] [DecidableEq V] (Δ : AbstractSimplicialComplex V)
    (p : ℕ) (v : V) :
    closenessCentrality Δ p v = invENat (∑ w ∈ Finset.univ.erase v, pDist Δ p v w) := by
  rw [closenessCentrality]; convert rfl

/-- The maximal closeness centrality `c_v^{C^*}` (`main.tex:822`). -/
noncomputable def maxClosenessCentrality [Finite V] (Δ : AbstractSimplicialComplex V)
    (v : V) : ℝ := ∑ p ∈ Finset.Icc 1 (simplicialDim Δ), closenessCentrality Δ p v
/-- Definitional equation for `maxClosenessCentrality`. -/
theorem maxClosenessCentrality_def [Finite V] (Δ : AbstractSimplicialComplex V) (v : V) :
    maxClosenessCentrality Δ v =
      ∑ p ∈ Finset.Icc 1 (simplicialDim Δ), closenessCentrality Δ p v := by rfl

/-- The mixed-walk `p`-closeness centrality (using `mixedPDist`). -/
noncomputable def mixedClosenessCentrality [Finite V] (Δ : AbstractSimplicialComplex V) (p : ℕ)
    (v : V) : ℝ :=
  let _ := Fintype.ofFinite V; let _ := Classical.decEq V
  invENat (∑ w ∈ Finset.univ.erase v, mixedPDist Δ p v w)
/-- Evaluational equation for `mixedClosenessCentrality`. -/
theorem mixedClosenessCentrality_def [Fintype V] [DecidableEq V]
    (Δ : AbstractSimplicialComplex V) (p : ℕ) (v : V) :
    mixedClosenessCentrality Δ p v =
      invENat (∑ w ∈ Finset.univ.erase v, mixedPDist Δ p v w) := by
  rw [mixedClosenessCentrality]; convert rfl

/-- The mixed-walk maximal closeness centrality. -/
noncomputable def mixedMaxClosenessCentrality [Finite V] (Δ : AbstractSimplicialComplex V)
    (v : V) : ℝ := ∑ p ∈ Finset.Icc 1 (simplicialDim Δ), mixedClosenessCentrality Δ p v
/-- Definitional equation for `mixedMaxClosenessCentrality`. -/
theorem mixedMaxClosenessCentrality_def [Finite V] (Δ : AbstractSimplicialComplex V) (v : V) :
    mixedMaxClosenessCentrality Δ v =
      ∑ p ∈ Finset.Icc 1 (simplicialDim Δ), mixedClosenessCentrality Δ p v := by rfl

private lemma invENat_sum_le_of_dist_le [Fintype V] [DecidableEq V] (v : V) (d₁ d₂ : V → ℕ∞)
    (hpos : ∀ w ≠ v, 0 < d₁ w) (hle : ∀ w, d₁ w ≤ d₂ w) :
    invENat (∑ w ∈ Finset.univ.erase v, d₂ w) ≤ invENat (∑ w ∈ Finset.univ.erase v, d₁ w) := by
  rcases (Finset.univ.erase v).eq_empty_or_nonempty with he | ⟨w₀, hw₀⟩
  · simp [he]
  · exact invENat_anti_of_pos (lt_of_lt_of_le (hpos w₀ (Finset.ne_of_mem_erase hw₀))
      (Finset.single_le_sum (fun _ _ ↦ bot_le) hw₀)) (Finset.sum_le_sum fun w _ ↦ hle w)

/-- For `1 ≤ p`, `c_v^{C^p} ≤ c_v^{C^1}` (`main.tex:838`). -/
theorem closenessCentrality_le_one [Finite V] (Δ : AbstractSimplicialComplex V) {p : ℕ}
    (hp : 1 ≤ p) (v : V) : closenessCentrality Δ p v ≤ closenessCentrality Δ 1 v := by
  let _ := Fintype.ofFinite V; let _ := Classical.decEq V
  rw [closenessCentrality_def, closenessCentrality_def]; exact invENat_sum_le_of_dist_le v _ _
    (fun _ hw ↦ SimpleGraph.edist_pos_of_ne hw.symm) (fun w ↦ pDist_one_le Δ hp v w)

/-- Theorem `\label{Thm: computational efford closeness centrality}` (`main.tex:829–846`). -/
theorem maxClosenessCentrality_le [Finite V] (Δ : AbstractSimplicialComplex V) (v : V) :
    maxClosenessCentrality Δ v ≤ closenessCentrality Δ 1 v * (simplicialDim Δ : ℝ) :=
  (sum_Icc_le_mul_dim (closenessCentrality Δ · v) (simplicialDim Δ) _ fun _ hp ↦
    closenessCentrality_le_one Δ (Finset.mem_Icc.mp hp).1 v).trans_eq (by simp [mul_comm])

/-- Mixed-walk analogue of `closenessCentrality_le_one`. -/
theorem mixedClosenessCentrality_le_one [Finite V] (Δ : AbstractSimplicialComplex V) (p : ℕ)
    (v : V) : mixedClosenessCentrality Δ p v ≤ mixedClosenessCentrality Δ 1 v := by
  let _ := Fintype.ofFinite V; let _ := Classical.decEq V
  rw [mixedClosenessCentrality_def, mixedClosenessCentrality_def]; exact invENat_sum_le_of_dist_le
    v _ _ (fun _ _ ↦ lt_of_lt_of_le zero_lt_one (le_iInf fun w' ↦ Nat.cast_le.mpr w'.length_pos))
    (fun w ↦ mixedPDist_one_le Δ p v w)

/-- Mixed-walk analogue of `\label{Thm: computational efford closeness centrality}`. -/
theorem mixedMaxClosenessCentrality_le [Finite V] (Δ : AbstractSimplicialComplex V) (v : V) :
    mixedMaxClosenessCentrality Δ v ≤ mixedClosenessCentrality Δ 1 v * (simplicialDim Δ : ℝ) :=
  (sum_Icc_le_mul_dim (mixedClosenessCentrality Δ · v) (simplicialDim Δ) _
    fun p _ ↦ mixedClosenessCentrality_le_one Δ p v).trans_eq (by rw [nsmul_eq_mul, mul_comm])

end ClosenessCentrality

section ExampleClosenessCentrality

private def exaLeafAdj (u v : Fin 10) : Bool :=
  if hu : u.val < 9 then if hv : v.val < 9 then exaRightAdj ⟨u.val, hu⟩ ⟨v.val, hv⟩ else u == 1
  else v == 1

/-- Graph for `\Delta_1` in the closeness example (`main.tex:855–865`). -/
def exaDegreeRightPlusLeafGraph : SimpleGraph (Fin 10) :=
  ⟨fun u v ↦ exaLeafAdj u v = true, ⟨by decide⟩, ⟨by decide⟩⟩
private lemma exaDegreeRightPlusLeafGraph_adj {u v : Fin 10} :
    exaDegreeRightPlusLeafGraph.Adj u v ↔ exaLeafAdj u v = true := Iff.rfl
/-- Leaf-augmented simplicial complex `\Delta_1` (`main.tex:855–865`). -/
def exaDegreeRightPlusLeaf : AbstractSimplicialComplex (Fin 10) :=
  exaDegreeRightPlusLeafGraph.cliqueComplex
/-- Definitional equation for `exaDegreeRightPlusLeaf`. -/
theorem exaDegreeRightPlusLeaf_def :
    exaDegreeRightPlusLeaf = exaDegreeRightPlusLeafGraph.cliqueComplex := by rfl

/-- `simplicialDim exaDegreeRightPlusLeaf = 2`. -/
theorem simplicialDim_exaDegreeRightPlusLeaf : simplicialDim exaDegreeRightPlusLeaf = 2 := by
  refine le_antisymm (simplicialDim_le_iff.mpr fun σ hσ ↦ cliqueComplex_card_le_three
    exaDegreeRightPlusLeafGraph_adj (by decide) (exaDegreeRightPlusLeaf_def ▸ hσ)) ?_
  simpa using card_sub_one_le_simplicialDim (show ({0, 1, 2} : Finset (Fin 10)) ∈
    exaDegreeRightPlusLeaf from exaDegreeRightPlusLeaf_def ▸ SimpleGraph.mem_cliqueComplex_iff.mpr
      ⟨by decide, fun u hu v hv hne ↦ by
        rw [exaDegreeRightPlusLeafGraph_adj]; revert u v hne hu hv; decide⟩)

private lemma pUpperAdjGraph_one_clique {W : Type*} (G : SimpleGraph W) :
    pUpperAdjGraph G.cliqueComplex 1 = G := by
  rw [pUpperAdjGraph_one_eq_oneSkeleton, SimpleGraph.oneSkeleton_cliqueComplex]

private lemma pUpperAdjGraph_exaRight_two_eq :
    pUpperAdjGraph exaDegreeRight 2 = exaDegreeRightGraph := by
  refine le_antisymm ((pUpperAdjGraph_le_of_le exaDegreeRight le_rfl (by omega)).trans_eq
    (exaDegreeRight_def ▸ pUpperAdjGraph_one_clique _)) fun u v huv ↦ ?_
  obtain ⟨c, hac, hbc, ha_c, hb_c⟩ := (by decide : ∀ a b : Fin 9, exaRightAdj a b = true →
    ∃ c, a ≠ c ∧ b ≠ c ∧ exaRightAdj a c = true ∧ exaRightAdj b c = true) u v huv
  exact pUpperAdjGraph_adj.mpr <| upperAdj_iff.mpr ⟨exaDegreeRight.singleton_mem u,
    exaDegreeRight.singleton_mem v, Finset.singleton_inj.ne.mpr huv.ne, {u, v, c},
    exaRight_clique3 huv ha_c hb_c, by rw [Finset.card_insert_of_notMem (by simp [huv.ne, hac]),
      Finset.card_pair hbc], by simp, by simp⟩

private lemma edist_one_eq_ite {n : ℕ} (G : SimpleGraph (Fin n)) {adj : Fin n → Fin n → Bool}
    (hadj : ∀ a b, G.Adj a b ↔ adj a b = true) (m u w : Fin n) (hne : u ≠ w)
    (hm : adj u w = true ∨ (adj u m = true ∧ adj w m = true)) :
    G.edist u w = if adj u w = true then (1 : ℕ∞) else 2 := by
  split_ifs with h
  · exact SimpleGraph.edist_eq_one_iff_adj.mpr ((hadj u w).mpr h)
  · obtain ⟨h1, h2⟩ := hm.resolve_left h; exact SimpleGraph.edist_eq_two_iff.mpr
      ⟨hne, fun h' ↦ h ((hadj u w).mp h'), m, (hadj u m).mpr h1, (hadj w m).mpr h2⟩

private lemma pDist_exaDegreeRight {p : ℕ} (hp : p = 1 ∨ p = 2) (w : Fin 9) (hw : w ≠ 1) :
    pDist exaDegreeRight p 1 w = if exaRightAdj 1 w = true then 1 else 2 := by
  have hG : pUpperAdjGraph exaDegreeRight p = exaDegreeRightGraph := hp.elim
    (· ▸ exaDegreeRight_def ▸ pUpperAdjGraph_one_clique _) (· ▸ pUpperAdjGraph_exaRight_two_eq)
  exact pDist_def .. ▸ hG ▸ edist_one_eq_ite exaDegreeRightGraph
    (fun _ _ ↦ exaDegreeRightGraph_adj) 0 1 w hw.symm ((by decide : ∀ x : Fin 9, x ≠ 1 →
      exaRightAdj 1 x = true ∨ (exaRightAdj 1 0 = true ∧ exaRightAdj x 0 = true)) w hw)

private lemma closenessCentrality_exaDegreeRight_eq {p : ℕ} (hp : p = 1 ∨ p = 2) :
    closenessCentrality exaDegreeRight p 1 = 1 / 14 := by
  rw [closenessCentrality_def, (by rw [Finset.sum_congr rfl fun w hw ↦
    pDist_exaDegreeRight hp w (Finset.ne_of_mem_erase hw)]; decide :
    ∑ w ∈ Finset.univ.erase (1 : Fin 9), pDist exaDegreeRight p 1 w = ((14 : ℕ) : ℕ∞)),
    invENat_coe]; norm_num

/-- `closenessCentrality exaDegreeRight 1 1 = 1 / 14`. -/
theorem closenessCentrality_exaDegreeRight_one :
    closenessCentrality exaDegreeRight 1 1 = 1 / 14 :=
  closenessCentrality_exaDegreeRight_eq (Or.inl rfl)
/-- `closenessCentrality exaDegreeRight 2 1 = 1 / 14`. -/
theorem closenessCentrality_exaDegreeRight_two :
    closenessCentrality exaDegreeRight 2 1 = 1 / 14 :=
  closenessCentrality_exaDegreeRight_eq (Or.inr rfl)

/-- Harmonic closeness sum `∑ 1 / d_p(1, w) = 5` in `exaDegreeRight` (`main.tex:853`). -/
theorem harmonicCloseness_exaDegreeRight :
    (∑ w ∈ Finset.univ.erase (1 : Fin 9), invENat (pDist exaDegreeRight 1 1 w) = 5) ∧
      (∑ w ∈ Finset.univ.erase (1 : Fin 9), invENat (pDist exaDegreeRight 2 1 w) = 5) := by
  have hfun (p) (hp : p = 1 ∨ p = 2) :
      ∑ w ∈ Finset.univ.erase (1 : Fin 9), invENat (pDist exaDegreeRight p 1 w) = 5 := by
    have hterm (w) (hw : w ∈ Finset.univ.erase (1 : Fin 9)) :
        invENat (pDist exaDegreeRight p 1 w) =
          if exaRightAdj 1 w = true then (1 : ℝ) else 1 / 2 := by
      rw [pDist_exaDegreeRight hp w (Finset.ne_of_mem_erase hw)]
      cases exaRightAdj 1 w <;> simp [invENat_def]
    rw [Finset.sum_congr rfl hterm, show Finset.univ.erase (1 : Fin 9) =
      {0, 2, 3, 4, 5, 6, 7, 8} from by decide]; simp [exaRightAdj]; norm_num
  exact ⟨hfun 1 (Or.inl rfl), hfun 2 (Or.inr rfl)⟩

/-- `closenessCentrality exaDegreeRightPlusLeaf 1 1 = 1 / 15` (`main.tex:857`). -/
theorem closenessCentrality_exaDegreeRightPlusLeaf_one :
    closenessCentrality exaDegreeRightPlusLeaf 1 1 = 1 / 15 := by
  have hfun : ∀ w ∈ Finset.univ.erase (1 : Fin 10), pDist exaDegreeRightPlusLeaf 1 1 w =
      if exaLeafAdj 1 w = true then (1 : ℕ∞) else 2 := fun w hw ↦
    pDist_def .. ▸ exaDegreeRightPlusLeaf_def ▸ pUpperAdjGraph_one_clique _ ▸
      edist_one_eq_ite _ (fun _ _ ↦ exaDegreeRightPlusLeafGraph_adj) 0 1 w
        (Finset.ne_of_mem_erase hw).symm ((by decide : ∀ x : Fin 10, x ≠ 1 → exaLeafAdj 1 x =
          true ∨ (exaLeafAdj 1 0 = true ∧ exaLeafAdj x 0 = true)) w (Finset.ne_of_mem_erase hw))
  rw [closenessCentrality_def, (by rw [Finset.sum_congr rfl hfun]; decide :
    ∑ w ∈ Finset.univ.erase (1 : Fin 10), pDist exaDegreeRightPlusLeaf 1 1 w = ((15 : ℕ) : ℕ∞)),
    invENat_coe]; norm_num

/-- In `exaDegreeRightPlusLeaf`, vertex `9` lies in no `2`-simplex, so
`closenessCentrality exaDegreeRightPlusLeaf 2 1 = 0`. -/
theorem closenessCentrality_exaDegreeRightPlusLeaf_two :
    closenessCentrality exaDegreeRightPlusLeaf 2 1 = 0 := by
  have hiso : ∀ v : Fin 10, ¬ (pUpperAdjGraph exaDegreeRightPlusLeaf 2).Adj v 9 := fun v hv ↦ by
    rcases (upperAdj_iff.mp (pUpperAdjGraph_adj.mp hv)).2.2.2 with ⟨τ, hτ, hc, _, h9⟩
    have hτG := (SimpleGraph.mem_cliqueComplex_iff.mp (exaDegreeRightPlusLeaf_def ▸ hτ)).2
    have hle := (Finset.card_le_card (show τ ⊆ {1, 9} from fun x hx ↦ if hx9 : x = 9 then
      hx9 ▸ by simp else by rw [(by decide : ∀ y : Fin 10, exaLeafAdj 9 y = true → y = 1) x
        (hτG (Finset.singleton_subset_iff.mp h9) hx (Ne.symm hx9))]; simp)).trans
      (Finset.card_insert_le 1 {9}); simp [hc] at hle
  have hnr : ¬ (pUpperAdjGraph exaDegreeRightPlusLeaf 2).Reachable 1 9 := fun ⟨w⟩ ↦
    hiso _ (w.adj_penultimate (SimpleGraph.Walk.not_nil_of_ne (by decide : (1 : Fin 10) ≠ 9)))
  have htop : ∑ w ∈ Finset.univ.erase (1 : Fin 10), pDist exaDegreeRightPlusLeaf 2 1 w = ⊤ :=
    top_le_iff.mp ((SimpleGraph.edist_eq_top_of_not_reachable hnr) ▸
      Finset.single_le_sum (fun _ _ ↦ bot_le) (by decide : (9 : Fin 10) ∈ Finset.univ.erase 1))
  rw [closenessCentrality_def, htop, invENat_top]

/-- Strict inequality in the leaf-augmented example (`main.tex:864`). -/
theorem maxClosenessCentrality_exaDegreeRightPlusLeaf_lt :
    maxClosenessCentrality exaDegreeRightPlusLeaf 1 <
      2 * closenessCentrality exaDegreeRightPlusLeaf 1 1 := by
  rw [maxClosenessCentrality_def, simplicialDim_exaDegreeRightPlusLeaf,
    show Finset.Icc 1 2 = {1, 2} from by decide, Finset.sum_pair (by decide),
    closenessCentrality_exaDegreeRightPlusLeaf_one,
    closenessCentrality_exaDegreeRightPlusLeaf_two]; norm_num

end ExampleClosenessCentrality

end Papers.arxiv_2408_09788
