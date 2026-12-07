module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chris Jones, Lucas Pesenti, "Fourier
   Analysis of Iterative Algorithms", arXiv:2404.07881v2, https://arxiv.org/abs/2404.07881.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_07881.JointMomentGoodPairs

import Mathlib.Data.Fintype.CardEmbedding

/-!
# Non-Asymptotic Joint Moment Bound for Tree Diagrams

Formalizes Appendix B.1 (`app-classification.tex:4-130`) of Jones and Pesenti, *"Fourier Analysis
of Iterative Algorithms"* (`arXiv:2404.07881v2`):

- `joint_moment_oneBranch_unlabeledTree_bound`: non-asymptotic $O(n^{-1/2})$ joint moment
  estimate for arbitrary finite tuples of one-branch trees $(Z_{\sigma_p, i_p})$ and rescaled
  scalar trees $(n^{-1/2} Z_{\tau_p})$, uniform in the root indices $i_p$.
- `oneBranchTree_tendstoInDistribution_gaussian`,
  `unlabeledTree_tendstoInDistribution_gaussian` (Lemma `lem:Ztau-normal`):
  $Z_{\sigma, i} \overset{d}{\longrightarrow} \mathcal{N}(0, |\mathrm{Aut}(\sigma)|)$ and
  $n^{-1/2} Z_{\tau} \overset{d}{\longrightarrow} \mathcal{N}(0, |\mathrm{Aut}(\tau)|)$.
- `oneBranch_unlabeledTree_asymptoticallyIndependent` (Lemma `lem:Ztau-indpt`):
  asymptotic independence of $\{Z_{\sigma, i} : \sigma \in S_0, i \in [n]\} \cup
  \{n^{-1/2} Z_\tau : \tau \in T_0\}$ for any finite sets $S_0 \subseteq \mathcal{S}$,
  $T_0 \subseteq \mathcal{T}_{\mathrm{scalar}}$.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped ENNReal NNReal Topology BigOperators

namespace Papers.arxiv_2404_07881

/-! ### Section 1: Equivalence Between Paired Embeddings and Canonical Pairing Data -/

theorem dataMatchesPhi_injective {n q r : ℕ}
    {a : Fin q → VectorDiagram} {b : Fin r → ScalarDiagram}
    {σ : Fin q → OneBranchTree} {i : Fin q → Fin n} {τ : Fin r → UnlabeledTree}
    (ha_one : ∀ p : Fin q, (a p).IsOneBranchTree)
    (hb_tree : ∀ p : Fin r, (b p).IsTree)
    {Φ : PhiType a b i} (hΦ : IsPairedPhi Φ)
    {D₁ D₂ : GoodPairData a b σ i τ}
    (h₁ : DataMatchesPhi Φ D₁) (h₂ : DataMatchesPhi Φ D₂) :
    D₁ = D₂ := by
  classical
  rcases D₁ with ⟨M_V1, M_S1, F_V1, F_S1, H1⟩
  rcases D₂ with ⟨M_V2, M_S2, F_V2, F_S2, H2⟩
  have hfib2 := hΦ.2.1
  have hno_root := hΦ.1
  have hv_pair_eq : ∀ p : Fin q,
      (({(findPairV M_V1 p).1.1.1, (findPairV M_V1 p).1.1.2} : Finset (Fin q)) =
        {(findPairV M_V2 p).1.1.1, (findPairV M_V2 p).1.1.2}) := by
    intro p
    let u₀ : Fin (a p).numNonRoot := ⟨0, oneBranchTree_one_le_numNonRoot (ha_one p)⟩
    have hex_other : ∀ (M_V : MatchCompat (Finset.univ : Finset (Fin q)) (fun p ↦ (σ p, i p)))
        (F_V : ∀ e : OrderedEdgeV M_V, VectorDiagram.Iso (a e.1.1) (a e.1.2))
        (_ : ∀ (e : OrderedEdgeV M_V) (x : Fin ((a e.1.1).numNonRoot + 1)),
          (Φ.1 e.1.2).1 ((F_V e).toEquiv x) = (Φ.1 e.1.1).1 x),
        ∃ p' : Fin q, p' ≠ p ∧
          {(findPairV M_V p).1.1.1, (findPairV M_V p).1.1.2} = ({p, p'} : Finset (Fin q)) ∧
          ∃ u' : Fin (a p').numNonRoot, (Φ.1 p').1 u'.succ = (Φ.1 p).1 u₀.succ := by
      intro M_V F_V hm
      let fp := findPairV M_V p
      rcases fp.2 with hp | hp
      · have hstep1 : ∀ (e' : OrderedEdgeV M_V), p = e'.1.1 →
            ∃ p' : Fin q, p' ≠ p ∧ ({e'.1.1, e'.1.2} : Finset (Fin q)) = {p, p'} ∧
              ∃ u' : Fin (a p').numNonRoot, (Φ.1 p').1 u'.succ = (Φ.1 p).1 u₀.succ := by
          intro ⟨⟨p₁, p₂⟩, hlt, he⟩ hp1
          dsimp only at hp1
          cases hp1
          have hu_ne : (F_V ⟨(p, p₂), hlt, he⟩).toEquiv u₀.succ ≠ 0 := fun h0 ↦ by
            have h1 := (F_V ⟨(p, p₂), hlt, he⟩).toEquiv.injective
              (h0.trans (F_V ⟨(p, p₂), hlt, he⟩).map_root.symm)
            exact Fin.succ_ne_zero u₀ h1
          obtain ⟨u', hu'⟩ := Fin.exists_succ_eq.mpr hu_ne
          refine ⟨p₂, hlt.ne', rfl, u', ?_⟩
          rw [hu']
          exact hm ⟨(p, p₂), hlt, he⟩ u₀.succ
        exact hstep1 fp.1 hp
      · have hstep2 : ∀ (e' : OrderedEdgeV M_V), p = e'.1.2 →
            ∃ p' : Fin q, p' ≠ p ∧ ({e'.1.1, e'.1.2} : Finset (Fin q)) = {p, p'} ∧
              ∃ u' : Fin (a p').numNonRoot, (Φ.1 p').1 u'.succ = (Φ.1 p).1 u₀.succ := by
          intro ⟨⟨p₁, p₂⟩, hlt, he⟩ hp2
          dsimp only at hp2
          cases hp2
          have hu_ne : (F_V ⟨(p₁, p), hlt, he⟩).toEquiv.symm u₀.succ ≠ 0 := fun h0 ↦ by
            have h1 := (F_V ⟨(p₁, p), hlt, he⟩).toEquiv.symm_apply_eq.mp h0
            rw [(F_V ⟨(p₁, p), hlt, he⟩).map_root] at h1
            exact Fin.succ_ne_zero u₀ h1
          obtain ⟨u', hu'⟩ := Fin.exists_succ_eq.mpr hu_ne
          refine ⟨p₁, hlt.ne, Finset.pair_comm p₁ p, u', ?_⟩
          rw [hu']
          have hcomp := hm ⟨(p₁, p), hlt, he⟩ ((F_V ⟨(p₁, p), hlt, he⟩).toEquiv.symm u₀.succ)
          rw [Equiv.apply_symm_apply] at hcomp
          exact hcomp.symm
        exact hstep2 fp.1 hp
    obtain ⟨p₁, hp1_ne, hpair1, u₁, hu₁⟩ := hex_other M_V1 F_V1 h₁.1
    obtain ⟨p₂, hp2_ne, hpair2, u₂, hu₂⟩ := hex_other M_V2 F_V2 h₂.1
    have hw_mem : gPhi Φ (Sum.inl ⟨p, u₀⟩) ∈ sOut Φ :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hno_root _⟩
    have hc2 := hfib2 _ hw_mem
    let S := Finset.univ.filter fun x : VAll a b ↦ gPhi Φ x = gPhi Φ (Sum.inl ⟨p, u₀⟩)
    have hm0 : (Sum.inl ⟨p, u₀⟩ : VAll a b) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hm1 : (Sum.inl ⟨p₁, u₁⟩ : VAll a b) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₁⟩
    have hm2 : (Sum.inl ⟨p₂, u₂⟩ : VAll a b) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₂⟩
    have hne1 : (Sum.inl ⟨p₁, u₁⟩ : VAll a b) ≠ Sum.inl ⟨p, u₀⟩ := fun h ↦
      hp1_ne (Sum.inl.inj (congrArg (fun x : VAll a b ↦ match x with
        | Sum.inl ⟨q', _⟩ => Sum.inl q' | Sum.inr ⟨s', _⟩ => Sum.inr s') h))
    have hne2 : (Sum.inl ⟨p₂, u₂⟩ : VAll a b) ≠ Sum.inl ⟨p, u₀⟩ := fun h ↦
      hp2_ne (Sum.inl.inj (congrArg (fun x : VAll a b ↦ match x with
        | Sum.inl ⟨q', _⟩ => Sum.inl q' | Sum.inr ⟨s', _⟩ => Sum.inr s') h))
    have heq12 : (Sum.inl ⟨p₁, u₁⟩ : VAll a b) = Sum.inl ⟨p₂, u₂⟩ := by
      by_contra h12
      have hc3 : ({Sum.inl ⟨p, u₀⟩, Sum.inl ⟨p₁, u₁⟩, Sum.inl ⟨p₂, u₂⟩} : Finset (VAll a b)).card =
          3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne1.symm, hne2.symm]), Finset.card_pair h12]
      have hsub : {Sum.inl ⟨p, u₀⟩, Sum.inl ⟨p₁, u₁⟩, Sum.inl ⟨p₂, u₂⟩} ⊆ S := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hle : 3 ≤ 2 := hc3 ▸ (Finset.card_le_card hsub).trans_eq hc2
      omega
    have hp12 : p₁ = p₂ := Sum.inl.inj (congrArg (fun x : VAll a b ↦ match x with
      | Sum.inl ⟨q', _⟩ => Sum.inl q' | Sum.inr ⟨s', _⟩ => Sum.inr s') heq12)
    rw [hpair1, hpair2, hp12]
  have hs_pair_eq : ∀ p : Fin r,
      (({(findPairS M_S1 p).1.1.1, (findPairS M_S1 p).1.1.2} : Finset (Fin r)) =
        {(findPairS M_S2 p).1.1.1, (findPairS M_S2 p).1.1.2}) := by
    intro p
    let v₀ : Fin (b p).numVerts := ⟨0, (hb_tree p).edges1_card_add_one.2⟩
    have hex_other : ∀ (M_S : MatchCompat (Finset.univ : Finset (Fin r)) τ)
        (F_S : ∀ e : OrderedEdgeS M_S, ScalarDiagram.Iso (b e.1.1) (b e.1.2))
        (_ : ∀ (e : OrderedEdgeS M_S) (v : Fin (b e.1.1).numVerts),
          (Φ.2 e.1.2) ((F_S e).toEquiv v) = (Φ.2 e.1.1) v),
        ∃ p' : Fin r, p' ≠ p ∧
          {(findPairS M_S p).1.1.1, (findPairS M_S p).1.1.2} = ({p, p'} : Finset (Fin r)) ∧
          ∃ v' : Fin (b p').numVerts, (Φ.2 p') v' = (Φ.2 p) v₀ := by
      intro M_S F_S hm
      let fp := findPairS M_S p
      rcases fp.2 with hp | hp
      · have hstep1 : ∀ (e' : OrderedEdgeS M_S), p = e'.1.1 →
            ∃ p' : Fin r, p' ≠ p ∧ ({e'.1.1, e'.1.2} : Finset (Fin r)) = {p, p'} ∧
              ∃ v' : Fin (b p').numVerts, (Φ.2 p') v' = (Φ.2 p) v₀ := by
          intro ⟨⟨p₁, p₂⟩, hlt, he⟩ hp1
          dsimp only at hp1
          cases hp1
          exact ⟨p₂, hlt.ne', rfl, (F_S ⟨(p, p₂), hlt, he⟩).toEquiv v₀,
            hm ⟨(p, p₂), hlt, he⟩ v₀⟩
        exact hstep1 fp.1 hp
      · have hstep2 : ∀ (e' : OrderedEdgeS M_S), p = e'.1.2 →
            ∃ p' : Fin r, p' ≠ p ∧ ({e'.1.1, e'.1.2} : Finset (Fin r)) = {p, p'} ∧
              ∃ v' : Fin (b p').numVerts, (Φ.2 p') v' = (Φ.2 p) v₀ := by
          intro ⟨⟨p₁, p₂⟩, hlt, he⟩ hp2
          dsimp only at hp2
          cases hp2
          refine ⟨p₁, hlt.ne, Finset.pair_comm p₁ p,
            (F_S ⟨(p₁, p), hlt, he⟩).toEquiv.symm v₀, ?_⟩
          have hcomp := hm ⟨(p₁, p), hlt, he⟩ ((F_S ⟨(p₁, p), hlt, he⟩).toEquiv.symm v₀)
          rw [Equiv.apply_symm_apply] at hcomp
          exact hcomp.symm
        exact hstep2 fp.1 hp
    obtain ⟨p₁, hp1_ne, hpair1, v₁, hv₁⟩ := hex_other M_S1 F_S1 h₁.2.1
    obtain ⟨p₂, hp2_ne, hpair2, v₂, hv₂⟩ := hex_other M_S2 F_S2 h₂.2.1
    have hw_mem : gPhi Φ (Sum.inr ⟨p, v₀⟩) ∈ sOut Φ :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hno_root _⟩
    have hc2 := hfib2 _ hw_mem
    let S := Finset.univ.filter fun x : VAll a b ↦ gPhi Φ x = gPhi Φ (Sum.inr ⟨p, v₀⟩)
    have hm0 : (Sum.inr ⟨p, v₀⟩ : VAll a b) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
    have hm1 : (Sum.inr ⟨p₁, v₁⟩ : VAll a b) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₁⟩
    have hm2 : (Sum.inr ⟨p₂, v₂⟩ : VAll a b) ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv₂⟩
    have hne1 : (Sum.inr ⟨p₁, v₁⟩ : VAll a b) ≠ Sum.inr ⟨p, v₀⟩ := fun h ↦
      hp1_ne (Sum.inr.inj (congrArg (fun x : VAll a b ↦ match x with
        | Sum.inl ⟨q', _⟩ => Sum.inl q' | Sum.inr ⟨s', _⟩ => Sum.inr s') h))
    have hne2 : (Sum.inr ⟨p₂, v₂⟩ : VAll a b) ≠ Sum.inr ⟨p, v₀⟩ := fun h ↦
      hp2_ne (Sum.inr.inj (congrArg (fun x : VAll a b ↦ match x with
        | Sum.inl ⟨q', _⟩ => Sum.inl q' | Sum.inr ⟨s', _⟩ => Sum.inr s') h))
    have heq12 : (Sum.inr ⟨p₁, v₁⟩ : VAll a b) = Sum.inr ⟨p₂, v₂⟩ := by
      by_contra h12
      have hc3 : ({Sum.inr ⟨p, v₀⟩, Sum.inr ⟨p₁, v₁⟩, Sum.inr ⟨p₂, v₂⟩} : Finset (VAll a b)).card =
          3 := by
        rw [Finset.card_insert_of_notMem (by simp [hne1.symm, hne2.symm]), Finset.card_pair h12]
      have hsub : {Sum.inr ⟨p, v₀⟩, Sum.inr ⟨p₁, v₁⟩, Sum.inr ⟨p₂, v₂⟩} ⊆ S := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl <;> assumption
      have hle : 3 ≤ 2 := hc3 ▸ (Finset.card_le_card hsub).trans_eq hc2
      omega
    have hp12 : p₁ = p₂ := Sum.inr.inj (congrArg (fun x : VAll a b ↦ match x with
      | Sum.inl ⟨q', _⟩ => Sum.inl q' | Sum.inr ⟨s', _⟩ => Sum.inr s') heq12)
    rw [hpair1, hpair2, hp12]
  have hMV_eq : M_V1 = M_V2 := by
    apply Subtype.ext; apply PerfectMatching.ext; ext e
    constructor <;> intro he
    · have hc := M_V1.1.card_eq_two e he
      obtain ⟨p₁, p₂, hlt, rfl⟩ := finset_card_eq_two_ordered e hc
      let e' : OrderedEdgeV M_V1 := ⟨(p₁, p₂), hlt, he⟩
      have hfp : (findPairV M_V1 p₁).1 = e' :=
        uniq_pairV M_V1 p₁ e' (Finset.mem_insert_self p₁ _)
      have heq := hv_pair_eq p₁
      rw [hfp] at heq
      rw [heq]
      exact (findPairV M_V2 p₁).1.2.2
    · have hc := M_V2.1.card_eq_two e he
      obtain ⟨p₁, p₂, hlt, rfl⟩ := finset_card_eq_two_ordered e hc
      let e' : OrderedEdgeV M_V2 := ⟨(p₁, p₂), hlt, he⟩
      have hfp : (findPairV M_V2 p₁).1 = e' :=
        uniq_pairV M_V2 p₁ e' (Finset.mem_insert_self p₁ _)
      have heq := (hv_pair_eq p₁).symm
      rw [hfp] at heq
      rw [heq]
      exact (findPairV M_V1 p₁).1.2.2
  have hMS_eq : M_S1 = M_S2 := by
    apply Subtype.ext; apply PerfectMatching.ext; ext e
    constructor <;> intro he
    · have hc := M_S1.1.card_eq_two e he
      obtain ⟨p₁, p₂, hlt, rfl⟩ := finset_card_eq_two_ordered e hc
      let e' : OrderedEdgeS M_S1 := ⟨(p₁, p₂), hlt, he⟩
      have hfp : (findPairS M_S1 p₁).1 = e' :=
        uniq_pairS M_S1 p₁ e' (Finset.mem_insert_self p₁ _)
      have heq := hs_pair_eq p₁
      rw [hfp] at heq
      rw [heq]
      exact (findPairS M_S2 p₁).1.2.2
    · have hc := M_S2.1.card_eq_two e he
      obtain ⟨p₁, p₂, hlt, rfl⟩ := finset_card_eq_two_ordered e hc
      let e' : OrderedEdgeS M_S2 := ⟨(p₁, p₂), hlt, he⟩
      have hfp : (findPairS M_S2 p₁).1 = e' :=
        uniq_pairS M_S2 p₁ e' (Finset.mem_insert_self p₁ _)
      have heq := (hs_pair_eq p₁).symm
      rw [hfp] at heq
      rw [heq]
      exact (findPairS M_S1 p₁).1.2.2
  subst hMV_eq hMS_eq
  have hFV_eq : F_V1 = F_V2 := by
    funext e
    apply VectorDiagram.Iso.ext; apply Equiv.ext; intro x
    apply (Φ.1 e.1.2).1.injective
    exact (h₁.1 e x).trans (h₂.1 e x).symm
  have hFS_eq : F_S1 = F_S2 := by
    funext e
    apply ScalarDiagram.Iso.ext; apply Equiv.ext; intro v
    apply (Φ.2 e.1.2).injective
    exact (h₁.2.1 e v).trans (h₂.2.1 e v).symm
  have hH_eq : H1 = H2 := by
    apply Function.Embedding.ext
    rintro (⟨e, u⟩ | ⟨e, v⟩) <;> apply Subtype.ext
    · exact (h₁.2.2.1 e u).trans (h₂.2.2.1 e u).symm
    · exact (h₁.2.2.2 e v).trans (h₂.2.2.2 e v).symm
  subst hFV_eq hFS_eq hH_eq
  rfl

theorem phi_eq_of_dataMatchesPhi {n q r : ℕ}
    {a : Fin q → VectorDiagram} {b : Fin r → ScalarDiagram}
    {σ : Fin q → OneBranchTree} {i : Fin q → Fin n} {τ : Fin r → UnlabeledTree}
    {Φ₁ Φ₂ : PhiType a b i} {D : GoodPairData a b σ i τ}
    (h₁ : DataMatchesPhi Φ₁ D) (h₂ : DataMatchesPhi Φ₂ D) :
    Φ₁ = Φ₂ := by
  ext1
  · funext p; apply Subtype.ext; apply Function.Embedding.ext; intro x
    let fp := findPairV D.1 p
    let e := fp.1
    rcases Fin.eq_zero_or_eq_succ x with rfl | ⟨u, rfl⟩
    · exact (Φ₁.1 p).2.trans (Φ₂.1 p).2.symm
    · rcases fp.2 with hp | hp
      · have hstep : ∀ (e' : OrderedEdgeV D.1) (hp' : p = e'.1.1),
            (Φ₁.1 p).1 u.succ = (Φ₂.1 p).1 u.succ := fun e' hp' ↦ by
          subst hp'
          exact (h₁.2.2.1 e' u).symm.trans (h₂.2.2.1 e' u)
        exact hstep e hp
      · have hstep : ∀ (e' : OrderedEdgeV D.1) (hp' : p = e'.1.2),
            (Φ₁.1 p).1 u.succ = (Φ₂.1 p).1 u.succ := fun e' hp' ↦ by
          subst hp'
          let y := (D.2.2.1 e').toEquiv.symm u.succ
          have hy_eq : (D.2.2.1 e').toEquiv y = u.succ := Equiv.apply_symm_apply _ _
          have hy_ne : y ≠ 0 := fun hy0 ↦ by
            have h0 := congrArg (D.2.2.1 e').toEquiv hy0
            rw [hy_eq, (D.2.2.1 e').map_root] at h0
            exact Fin.succ_ne_zero u h0
          obtain ⟨u', hu'⟩ := Fin.exists_succ_eq.mpr hy_ne
          rw [← hy_eq, ← hu']
          exact (h₁.1 e' u'.succ).trans ((h₁.2.2.1 e' u').symm.trans
            ((h₂.2.2.1 e' u').trans (h₂.1 e' u'.succ).symm))
        exact hstep e hp
  · funext p; apply Function.Embedding.ext; intro v
    let fp := findPairS D.2.1 p
    let e := fp.1
    rcases fp.2 with hp | hp
    · have hstep : ∀ (e' : OrderedEdgeS D.2.1) (hp' : p = e'.1.1),
          (Φ₁.2 p) v = (Φ₂.2 p) v := fun e' hp' ↦ by
        subst hp'
        exact (h₁.2.2.2 e' v).symm.trans (h₂.2.2.2 e' v)
      exact hstep e hp
    · have hstep : ∀ (e' : OrderedEdgeS D.2.1) (hp' : p = e'.1.2),
          (Φ₁.2 p) v = (Φ₂.2 p) v := fun e' hp' ↦ by
        subst hp'
        let v' := (D.2.2.2.1 e').toEquiv.symm v
        have hv_eq : (D.2.2.2.1 e').toEquiv v' = v := Equiv.apply_symm_apply _ _
        rw [← hv_eq]
        exact (h₁.2.1 e' v').trans ((h₁.2.2.2 e' v').symm.trans
          ((h₂.2.2.2 e' v').trans (h₂.2.1 e' v').symm))
      exact hstep e hp

/-- Bijection between paired diagram embeddings and `GoodPairData`. -/
noncomputable def pairedPhiEquivGoodPairData {n q r : ℕ}
    {a : Fin q → VectorDiagram} {b : Fin r → ScalarDiagram}
    {σ : Fin q → OneBranchTree} {i : Fin q → Fin n} {τ : Fin r → UnlabeledTree}
    (ha_one : ∀ p : Fin q, (a p).IsOneBranchTree)
    (hb_tree : ∀ p : Fin r, (b p).IsTree)
    (hσ_iso : ∀ p₁ p₂ : Fin q, σ p₁ = σ p₂ ↔ Nonempty (VectorDiagram.Iso (a p₁) (a p₂)))
    (hτ_iso : ∀ p₁ p₂ : Fin r, τ p₁ = τ p₂ ↔ Nonempty (ScalarDiagram.Iso (b p₁) (b p₂))) :
    { Φ : PhiType a b i // IsPairedPhi Φ } ≃ GoodPairData a b σ i τ where
  toFun Φ := (pairedPhiToDataWithSpec ha_one hb_tree hσ_iso hτ_iso Φ).1
  invFun D := (dataToPairedPhiWithSpec ha_one hb_tree D).1
  left_inv Φ := by
    apply Subtype.ext
    have hfwd := (pairedPhiToDataWithSpec ha_one hb_tree hσ_iso hτ_iso Φ).2
    have hinv := (dataToPairedPhiWithSpec ha_one hb_tree
      (pairedPhiToDataWithSpec ha_one hb_tree hσ_iso hτ_iso Φ).1).2
    exact phi_eq_of_dataMatchesPhi hinv hfwd
  right_inv D := by
    have hinv := (dataToPairedPhiWithSpec ha_one hb_tree D).2
    have hΦ := (dataToPairedPhiWithSpec ha_one hb_tree D).1.2
    have hfwd := (pairedPhiToDataWithSpec ha_one hb_tree hσ_iso hτ_iso
      (dataToPairedPhiWithSpec ha_one hb_tree D).1).2
    exact dataMatchesPhi_injective ha_one hb_tree hΦ hfwd hinv

private noncomputable def orderedEdgeEquiv {k : ℕ} {S : Finset (Fin k)} (M : PerfectMatching S) :
    { e : Finset (Fin k) // e ∈ M.edges } ≃
      { p : Fin k × Fin k // p.1 < p.2 ∧ ({p.1, p.2} : Finset (Fin k)) ∈ M.edges } where
  toFun e :=
    let hex := finset_card_eq_two_ordered e.1 (M.card_eq_two e.1 e.2)
    ⟨(hex.choose, hex.choose_spec.choose), hex.choose_spec.choose_spec.1,
      hex.choose_spec.choose_spec.2 ▸ e.2⟩
  invFun e := ⟨{e.1.1, e.1.2}, e.2.2⟩
  left_inv e := Subtype.ext
    (finset_card_eq_two_ordered e.1 (M.card_eq_two e.1 e.2)).choose_spec.choose_spec.2.symm
  right_inv e := by
    rcases e with ⟨⟨p₁, p₂⟩, hp, he⟩
    apply Subtype.ext
    let hex := finset_card_eq_two_ordered ({p₁, p₂} : Finset (Fin k)) (M.card_eq_two _ he)
    have h12 : ∀ a b : Fin k, a < b → ({p₁, p₂} : Finset (Fin k)) = {a, b} → (a, b) = (p₁, p₂) :=
      fun a b hlt1 hpair ↦ by
        have hm1 : a ∈ ({p₁, p₂} : Finset (Fin k)) := by rw [hpair]; simp
        have hm2 : b ∈ ({p₁, p₂} : Finset (Fin k)) := by rw [hpair]; simp
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
        rcases hm1 with h1 | h1 <;> rcases hm2 with h2 | h2
        · have hlt : p₁ < p₁ := by rw [h1, h2] at hlt1; exact hlt1
          exact False.elim (lt_irrefl _ hlt)
        · exact Prod.ext h1 h2
        · have hlt : p₂ < p₁ := by rw [h1, h2] at hlt1; exact hlt1
          exact False.elim (lt_asymm hp hlt)
        · have hlt : p₂ < p₂ := by rw [h1, h2] at hlt1; exact hlt1
          exact False.elim (lt_irrefl _ hlt)
    exact h12 hex.choose hex.choose_spec.choose hex.choose_spec.choose_spec.1
      hex.choose_spec.choose_spec.2

private lemma matching_edge_sum_double {k : ℕ} {S : Finset (Fin k)} (M : PerfectMatching S)
    (f : Fin k → ℕ) (hf : ∀ e : { p : Fin k × Fin k // p.1 < p.2 ∧
      ({p.1, p.2} : Finset (Fin k)) ∈ M.edges },
      f e.1.1 = f e.1.2) :
    2 * ∑ e : { p : Fin k × Fin k // p.1 < p.2 ∧ ({p.1, p.2} : Finset (Fin k)) ∈ M.edges },
        f e.1.1 = ∑ x ∈ S, f x := by
  classical
  let OE := { p : Fin k × Fin k // p.1 < p.2 ∧ ({p.1, p.2} : Finset (Fin k)) ∈ M.edges }
  have hpart : (∑ x ∈ S, f x) = ∑ e ∈ M.edges, ∑ x ∈ e, f x := by
    calc ∑ x ∈ S, f x = ∑ x ∈ M.toPartialMatching.covered, f x := by rw [M.covered_eq]
      _ = ∑ x ∈ M.edges.biUnion id, f x := rfl
      _ = ∑ e ∈ M.edges, ∑ x ∈ e, f x :=
          Finset.sum_biUnion fun e₁ h₁ e₂ h₂ hne ↦ M.disjoint_edges e₁ h₁ e₂ h₂ hne
  have hsum_eq : (∑ e ∈ M.edges, ∑ x ∈ e, f x) =
      ∑ e : OE, ∑ x ∈ ({e.1.1, e.1.2} : Finset (Fin k)), f x := by
    rw [← Finset.sum_coe_sort M.edges]
    refine Fintype.sum_equiv (orderedEdgeEquiv M) _ _ fun ⟨e, he⟩ ↦ ?_
    have hpair : e = {((orderedEdgeEquiv M) ⟨e, he⟩).1.1,
        ((orderedEdgeEquiv M) ⟨e, he⟩).1.2} :=
      (finset_card_eq_two_ordered e (M.card_eq_two e he)).choose_spec.choose_spec.2
    exact Finset.sum_congr hpair fun _ _ ↦ rfl
  rw [hpart, hsum_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [Finset.sum_pair e.2.1.ne, ← hf e, two_mul]

private lemma goodPairData_card_eq {n q r : ℕ}
    {a : Fin q → VectorDiagram} {b : Fin r → ScalarDiagram}
    {σ : Fin q → OneBranchTree} {i : Fin q → Fin n} {τ : Fin r → UnlabeledTree}
    (ha_one : ∀ p : Fin q, (a p).IsOneBranchTree)
    (hb_tree : ∀ p : Fin r, (b p).IsTree)
    (hσ_iso : ∀ p₁ p₂ : Fin q, σ p₁ = σ p₂ ↔ Nonempty (VectorDiagram.Iso (a p₁) (a p₂)))
    (hτ_iso : ∀ p₁ p₂ : Fin r, τ p₁ = τ p₂ ↔ Nonempty (ScalarDiagram.Iso (b p₁) (b p₂)))
    (ha_aut : ∀ p : Fin q, (a p).autCard = (σ p).1.autCard)
    (hb_aut : ∀ p : Fin r, (b p).autCard = (τ p).1.autCard) :
    let E_tot := (∑ p : Fin q, (a p).edges1.card) + (∑ p : Fin r, (b p).edges1.card)
    let M_all := E_tot + r
    let GaussProd :=
      (∏ key ∈ (Finset.univ : Finset (Fin q)).image (fun p ↦ (σ p, i p)),
        ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin q)).filter fun p ↦ (σ p, i p) = key).card
          ∂gaussianReal 0 ⟨(key.1.1.autCard : ℝ), Nat.cast_nonneg _⟩) *
      (∏ v ∈ (Finset.univ : Finset (Fin r)).image τ,
        ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin r)).filter fun p ↦ τ p = v).card
          ∂gaussianReal 0 ⟨(v.1.autCard : ℝ), Nat.cast_nonneg _⟩)
    0 ≤ GaussProd ∧
      (Fintype.card (GoodPairData a b σ i τ) : ℝ) =
        (((n - (rootSet i).card).descFactorial (M_all / 2) : ℕ) : ℝ) * GaussProd := by
  classical
  intro E_tot M_all GaussProd
  have ha_ecard : ∀ p : Fin q, (a p).edges1.card = (a p).numNonRoot :=
    fun p ↦ (ha_one p).1.edges1_card
  have hb_ecard : ∀ p : Fin r, (b p).edges1.card + 1 = (b p).numVerts :=
    fun p ↦ ((hb_tree p).edges1_card_add_one).1
  have hM_all_sum : M_all = (∑ p : Fin q, (a p).numNonRoot) + ∑ p : Fin r, (b p).numVerts := by
    have h1 : (∑ p : Fin q, (a p).edges1.card) = ∑ p : Fin q, (a p).numNonRoot :=
      Finset.sum_congr rfl fun p _ ↦ ha_ecard p
    have h2 : (∑ p : Fin r, (b p).edges1.card) + r = ∑ p : Fin r, (b p).numVerts := by
      calc (∑ p : Fin r, (b p).edges1.card) + r
        _ = (∑ p : Fin r, (b p).edges1.card) + ∑ _ : Fin r, 1 := by simp
        _ = ∑ p : Fin r, ((b p).edges1.card + 1) := Finset.sum_add_distrib.symm
        _ = ∑ p : Fin r, (b p).numVerts := Finset.sum_congr rfl fun p _ ↦ hb_ecard p
    dsimp only [M_all, E_tot]; omega
  let wV : OneBranchTree × Fin n → ℝ≥0 := fun key ↦ ⟨(key.1.1.autCard : ℝ), Nat.cast_nonneg _⟩
  let wS : UnlabeledTree → ℝ≥0 := fun v ↦ ⟨(v.1.autCard : ℝ), Nat.cast_nonneg _⟩
  have hmatchV := matchCompat_sum_prod (Finset.univ : Finset (Fin q)) (fun p ↦ (σ p, i p)) wV
  have hmatchS := matchCompat_sum_prod (Finset.univ : Finset (Fin r)) τ wS
  have hGP_eq : GaussProd =
      (∑ M_V : MatchCompat (Finset.univ : Finset (Fin q)) (fun p ↦ (σ p, i p)),
        ∏ e ∈ M_V.1.edges, edgeWeightByColor (fun p ↦ (σ p, i p)) (fun b ↦ (wV b : ℝ)) e) *
      (∑ M_S : MatchCompat (Finset.univ : Finset (Fin r)) τ,
        ∏ e ∈ M_S.1.edges, edgeWeightByColor τ (fun b ↦ (wS b : ℝ)) e) := by
    convert congrArg₂ (· * ·) hmatchV.symm hmatchS.symm
  have hGP_nn : 0 ≤ GaussProd := by
    rw [hGP_eq]
    refine mul_nonneg (Finset.sum_nonneg fun M _ ↦ Finset.prod_nonneg fun e _ ↦ ?_)
      (Finset.sum_nonneg fun M _ ↦ Finset.prod_nonneg fun e _ ↦ ?_)
    · exact edgeWeightByColor_nonneg _ (fun _ ↦ Nat.cast_nonneg _) _
    · exact edgeWeightByColor_nonneg _ (fun _ ↦ Nat.cast_nonneg _) _
  refine ⟨hGP_nn, ?_⟩
  have hcard_target : Fintype.card { y : Fin n // y ∉ rootSet i } = n - (rootSet i).card := by
    rw [Fintype.card_subtype]
    have hfilt : (Finset.univ : Finset (Fin n)).filter (fun y ↦ y ∉ rootSet i) =
        Finset.univ \ rootSet i := by
      ext y; simp [Finset.mem_sdiff]
    rw [hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_fin]
  have hpair_prod : ∀ (M_V : MatchCompat (Finset.univ : Finset (Fin q)) (fun p ↦ (σ p, i p)))
      (M_S : MatchCompat (Finset.univ : Finset (Fin r)) τ),
      ((Fintype.card (∀ e : OrderedEdgeV M_V, VectorDiagram.Iso (a e.1.1) (a e.1.2)) : ℕ) : ℝ) *
      ((Fintype.card (∀ e : OrderedEdgeS M_S, ScalarDiagram.Iso (b e.1.1) (b e.1.2)) : ℕ) : ℝ) *
      ((Fintype.card ((Σ e : OrderedEdgeV M_V, Fin (a e.1.1).numNonRoot) ⊕
          (Σ e : OrderedEdgeS M_S, Fin (b e.1.1).numVerts) ↪
        { y : Fin n // y ∉ rootSet i }) : ℕ) : ℝ) =
      (((n - (rootSet i).card).descFactorial (M_all / 2) : ℕ) : ℝ) *
        ((∏ e ∈ M_V.1.edges, edgeWeightByColor (fun p ↦ (σ p, i p)) (fun b ↦ (wV b : ℝ)) e) *
         (∏ e ∈ M_S.1.edges, edgeWeightByColor τ (fun b ↦ (wS b : ℝ)) e)) := by
    intro M_V M_S
    have hV_prod : ((Fintype.card (∀ e : OrderedEdgeV M_V,
          VectorDiagram.Iso (a e.1.1) (a e.1.2)) : ℕ) : ℝ) =
        ∏ e ∈ M_V.1.edges, edgeWeightByColor (fun p ↦ (σ p, i p)) (fun b ↦ (wV b : ℝ)) e := by
      rw [Fintype.card_pi, Nat.cast_prod]
      let hhe : { e : Finset (Fin q) // e ∈ M_V.1.edges } ≃ OrderedEdgeV M_V :=
        orderedEdgeEquiv M_V.1
      refine (Fintype.prod_equiv hhe.symm _ (fun e ↦
          edgeWeightByColor (fun p ↦ (σ p, i p)) (fun b ↦ (wV b : ℝ)) e.1) fun e ↦ ?_).trans
          (Finset.prod_coe_sort M_V.1.edges _)
      have hcomp : σ e.1.1 = σ e.1.2 :=
        congrArg Prod.fst (M_V.2 {e.1.1, e.1.2} e.2.2 e.1.1 (by simp) e.1.2 (by simp))
      have hne : Nonempty (VectorDiagram.Iso (a e.1.1) (a e.1.2)) := (hσ_iso e.1.1 e.1.2).mp hcomp
      rw [vectorDiagram_iso_autCard hne, ha_aut e.1.1]
      have hew := edgeWeightByColor_eq (c := fun p ↦ (σ p, i p)) (fun b ↦ (wV b : ℝ))
        (e := ({e.1.1, e.1.2} : Finset (Fin q))) e.1.1 (by simp)
        (M_V.2 {e.1.1, e.1.2} e.2.2)
      change ((σ e.1.1).1.autCard : ℝ) =
        edgeWeightByColor (fun p ↦ (σ p, i p)) (fun b ↦ (wV b : ℝ)) {e.1.1, e.1.2}
      rw [hew]; rfl
    have hS_prod : ((Fintype.card (∀ e : OrderedEdgeS M_S,
          ScalarDiagram.Iso (b e.1.1) (b e.1.2)) : ℕ) : ℝ) =
        ∏ e ∈ M_S.1.edges, edgeWeightByColor τ (fun b ↦ (wS b : ℝ)) e := by
      rw [Fintype.card_pi, Nat.cast_prod]
      let hhe : { e : Finset (Fin r) // e ∈ M_S.1.edges } ≃ OrderedEdgeS M_S :=
        orderedEdgeEquiv M_S.1
      refine (Fintype.prod_equiv hhe.symm _ (fun e ↦
          edgeWeightByColor τ (fun b ↦ (wS b : ℝ)) e.1) fun e ↦ ?_).trans
          (Finset.prod_coe_sort M_S.1.edges _)
      have hcomp : τ e.1.1 = τ e.1.2 :=
        M_S.2 {e.1.1, e.1.2} e.2.2 e.1.1 (by simp) e.1.2 (by simp)
      have hne : Nonempty (ScalarDiagram.Iso (b e.1.1) (b e.1.2)) := (hτ_iso e.1.1 e.1.2).mp hcomp
      rw [scalarDiagram_iso_autCard hne, hb_aut e.1.1]
      have hew := edgeWeightByColor_eq (c := τ) (fun b ↦ (wS b : ℝ))
        (e := ({e.1.1, e.1.2} : Finset (Fin r))) e.1.1 (by simp)
        (M_S.2 {e.1.1, e.1.2} e.2.2)
      change ((τ e.1.1).1.autCard : ℝ) =
        edgeWeightByColor τ (fun b ↦ (wS b : ℝ)) {e.1.1, e.1.2}
      rw [hew]; rfl
    have hV_num : 2 * ∑ e : OrderedEdgeV M_V, (a e.1.1).numNonRoot =
        ∑ p : Fin q, (a p).numNonRoot := by
      refine matching_edge_sum_double M_V.1 (fun p ↦ (a p).numNonRoot) fun e ↦ ?_
      have hcomp := congrArg Prod.fst (M_V.2 {e.1.1, e.1.2} e.2.2 e.1.1 (by simp) e.1.2 (by simp))
      obtain ⟨f⟩ := (hσ_iso e.1.1 e.1.2).mp hcomp
      exact f.numNonRoot_eq
    have hS_num : 2 * ∑ e : OrderedEdgeS M_S, (b e.1.1).numVerts =
        ∑ p : Fin r, (b p).numVerts := by
      refine matching_edge_sum_double M_S.1 (fun p ↦ (b p).numVerts) fun e ↦ ?_
      have hcomp := M_S.2 {e.1.1, e.1.2} e.2.2 e.1.1 (by simp) e.1.2 (by simp)
      obtain ⟨f⟩ := (hτ_iso e.1.1 e.1.2).mp hcomp
      exact f.numVerts_eq
    have hdom_card : Fintype.card ((Σ e : OrderedEdgeV M_V, Fin (a e.1.1).numNonRoot) ⊕
        (Σ e : OrderedEdgeS M_S, Fin (b e.1.1).numVerts)) = M_all / 2 := by
      rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
      simp_rw [Fintype.card_fin]
      omega
    rw [hV_prod, hS_prod, Fintype.card_embedding_eq, hdom_card, hcard_target]
    ring
  have hcard_eq : Fintype.card (GoodPairData a b σ i τ) =
      ∑ M_V : MatchCompat (Finset.univ : Finset (Fin q)) (fun p ↦ (σ p, i p)),
        ∑ M_S : MatchCompat (Finset.univ : Finset (Fin r)) τ,
          Fintype.card ((∀ e : OrderedEdgeV M_V, VectorDiagram.Iso (a e.1.1) (a e.1.2)) ×
            (∀ e : OrderedEdgeS M_S, ScalarDiagram.Iso (b e.1.1) (b e.1.2)) ×
            ((Σ e : OrderedEdgeV M_V, Fin (a e.1.1).numNonRoot) ⊕
              (Σ e : OrderedEdgeS M_S, Fin (b e.1.1).numVerts) ↪
              { y : Fin n // y ∉ rootSet i })) := by
    let instB : ∀ M_V : MatchCompat (Finset.univ : Finset (Fin q)) (fun p ↦ (σ p, i p)),
        Fintype (Σ (M_S : MatchCompat (Finset.univ : Finset (Fin r)) τ),
          (∀ e : OrderedEdgeV M_V, VectorDiagram.Iso (a e.1.1) (a e.1.2)) ×
          (∀ e : OrderedEdgeS M_S, ScalarDiagram.Iso (b e.1.1) (b e.1.2)) ×
          ((Σ e : OrderedEdgeV M_V, Fin (a e.1.1).numNonRoot) ⊕
            (Σ e : OrderedEdgeS M_S, Fin (b e.1.1).numVerts) ↪
            { y : Fin n // y ∉ rootSet i })) := fun _ ↦
      @Sigma.instFintype _ _ (fun _ ↦ inferInstance) inferInstance
    let eqv : GoodPairData a b σ i τ ≃
        Σ (M_V : MatchCompat (Finset.univ : Finset (Fin q)) (fun p ↦ (σ p, i p)))
          (M_S : MatchCompat (Finset.univ : Finset (Fin r)) τ),
          (∀ e : OrderedEdgeV M_V, VectorDiagram.Iso (a e.1.1) (a e.1.2)) ×
          (∀ e : OrderedEdgeS M_S, ScalarDiagram.Iso (b e.1.1) (b e.1.2)) ×
          ((Σ e : OrderedEdgeV M_V, Fin (a e.1.1).numNonRoot) ⊕
            (Σ e : OrderedEdgeS M_S, Fin (b e.1.1).numVerts) ↪
            { y : Fin n // y ∉ rootSet i }) := Equiv.refl _
    rw [@Fintype.card_congr _ _ _ (@Sigma.instFintype _ _ instB inferInstance) eqv,
      @Fintype.card_sigma _ _ inferInstance instB]
    exact Finset.sum_congr rfl fun M_V _ ↦
      @Fintype.card_sigma _ _ inferInstance fun _ ↦ inferInstance
  rw [hcard_eq]
  simp_rw [Fintype.card_prod]
  push_cast
  simp_rw [← mul_assoc, hpair_prod, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hGP_eq]

/-! ### Section 2: Non-Asymptotic Joint Moment Bound -/

/-- Non-asymptotic joint moment bound for arbitrary finite collections of one-branch rooted trees
and rescaled unlabeled scalar trees, uniform across all root indices `i : Fin q → Fin n`. -/
theorem joint_moment_oneBranch_unlabeledTree_bound
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {μ μ₀ : Measure ℝ}
    {n q r : ℕ} (hn : 0 < n) {A : Ω → Matrix (Fin n) (Fin n) ℝ}
    (hA : IsWignerMatrix P μ μ₀ n A)
    (σ : Fin q → OneBranchTree) (i : Fin q → Fin n) (τ : Fin r → UnlabeledTree)
    {B : ℕ}
    (hBσ : ∀ p : Fin q, Quotient.liftOn (σ p).1 VectorDiagram.numNonRoot
      (fun _ _ ⟨f⟩ ↦ f.numNonRoot_eq) ≤ B)
    (hBτ : ∀ p : Fin r, Quotient.liftOn (τ p).1 ScalarDiagram.numVerts
      (fun _ _ ⟨f⟩ ↦ f.numVerts_eq) ≤ B) :
    |∫ ω, (∏ p : Fin q, (σ p).1.evalVector (A ω) (i p)) *
        (∏ p : Fin r, (n : ℝ) ^ (-(1 / 2 : ℝ)) * (τ p).1.evalScalar (A ω)) ∂P -
      (∏ key ∈ (Finset.univ : Finset (Fin q)).image (fun p ↦ (σ p, i p)),
          ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin q)).filter
            fun p ↦ (σ p, i p) = key).card
              ∂gaussianReal 0 ⟨(key.1.1.autCard : ℝ), Nat.cast_nonneg _⟩) *
        (∏ v ∈ (Finset.univ : Finset (Fin r)).image τ,
          ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin r)).filter fun p ↦ τ p = v).card
            ∂gaussianReal 0 ⟨(v.1.autCard : ℝ), Nat.cast_nonneg _⟩)| ≤
      ((1 + wignerMomentBound μ μ₀ ((q + r) * B)) * (((q + r) * B + 1 : ℕ) : ℝ) *
        (((q + (q + r) * B : ℕ) : ℝ) ^ ((q + r) * B)) +
      (∏ key ∈ (Finset.univ : Finset (Fin q)).image (fun p ↦ (σ p, i p)),
          ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin q)).filter
            fun p ↦ (σ p, i p) = key).card
              ∂gaussianReal 0 ⟨(key.1.1.autCard : ℝ), Nat.cast_nonneg _⟩) *
        (∏ v ∈ (Finset.univ : Finset (Fin r)).image τ,
          ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin r)).filter fun p ↦ τ p = v).card
            ∂gaussianReal 0 ⟨(v.1.autCard : ℝ), Nat.cast_nonneg _⟩) *
        (((q + r) * B * (q + (q + r) * B) : ℕ) : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
  classical
  have : IsProbabilityMeasure P := hA.1
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  choose a ha_rep using fun p : Fin q ↦ Quotient.exists_rep (σ p).1
  choose b hb_rep using fun p : Fin r ↦ Quotient.exists_rep (τ p).1
  have ha_one : ∀ p : Fin q, (a p).IsOneBranchTree := fun p ↦ by
    have h := (σ p).2; rw [← ha_rep p] at h; exact h
  have hb_tree : ∀ p : Fin r, (b p).IsTree := fun p ↦ by
    have h := (τ p).2; rw [← hb_rep p] at h; exact h
  have ha_prop : ∀ p : Fin q, (a p).IsProper := fun p ↦ (ha_one p).1.1
  have hb_prop : ∀ p : Fin r, (b p).IsProper := fun p ↦ (hb_tree p).1
  have ha_aut : ∀ p : Fin q, (a p).autCard = (σ p).1.autCard := fun p ↦ by
    rw [← ha_rep p]; rfl
  have hb_aut : ∀ p : Fin r, (b p).autCard = (τ p).1.autCard := fun p ↦ by
    rw [← hb_rep p]; rfl
  have hσ_iso : ∀ p₁ p₂ : Fin q, σ p₁ = σ p₂ ↔ Nonempty (VectorDiagram.Iso (a p₁) (a p₂)) :=
    fun p₁ p₂ ↦ by rw [Subtype.ext_iff, ← ha_rep p₁, ← ha_rep p₂]; exact Quotient.eq
  have hτ_iso : ∀ p₁ p₂ : Fin r, τ p₁ = τ p₂ ↔ Nonempty (ScalarDiagram.Iso (b p₁) (b p₂)) :=
    fun p₁ p₂ ↦ by rw [Subtype.ext_iff, ← hb_rep p₁, ← hb_rep p₂]; exact Quotient.eq
  let E_vec : ℕ := ∑ p : Fin q, (a p).edges1.card
  let E_sc : ℕ := ∑ p : Fin r, (b p).edges1.card
  let E_tot : ℕ := E_vec + E_sc
  have ha_ecard : ∀ p : Fin q, (a p).edges1.card = (a p).numNonRoot :=
    fun p ↦ (ha_one p).1.edges1_card
  have hb_ecard : ∀ p : Fin r, (b p).edges1.card + 1 = (b p).numVerts :=
    fun p ↦ ((hb_tree p).edges1_card_add_one).1
  have ha_num_le : ∀ p : Fin q, (a p).numNonRoot ≤ B := fun p ↦ by
    have h := hBσ p; rw [← ha_rep p] at h; exact h
  have hb_num_le : ∀ p : Fin r, (b p).numVerts ≤ B := fun p ↦ by
    have h := hBτ p; rw [← hb_rep p] at h; exact h
  have hE_all_card : ∀ Φ : PhiType a b i, (eAll Φ).card = E_tot := fun Φ ↦ by
    dsimp only [eAll_eq, E_tot, E_vec, E_sc]
    rw [Multiset.card_add, Multiset.card_sum, Multiset.card_sum]
    simp_rw [Multiset.card_map]
  have hE_tot_le : E_tot ≤ (q + r) * B := by
    have h1 : E_vec ≤ q * B := by
      calc E_vec = ∑ p : Fin q, (a p).numNonRoot := Finset.sum_congr rfl fun p _ ↦ ha_ecard p
        _ ≤ ∑ _ : Fin q, B := Finset.sum_le_sum fun p _ ↦ ha_num_le p
        _ = q * B := by simp
    have h2 : E_sc ≤ r * B := by
      calc E_sc ≤ ∑ p : Fin r, (b p).numVerts := Finset.sum_le_sum fun p _ ↦ by
            have := hb_ecard p; omega
        _ ≤ ∑ _ : Fin r, B := Finset.sum_le_sum fun p _ ↦ hb_num_le p
        _ = r * B := by simp
    calc E_tot = E_vec + E_sc := rfl
      _ ≤ q * B + r * B := Nat.add_le_add h1 h2
      _ = (q + r) * B := by ring
  have hE_no_diag : ∀ (Φ : PhiType a b i) (e : Sym2 (Fin n)), e ∈ eAll Φ → ¬ e.IsDiag :=
    fun Φ e he ↦ by
    rcases Multiset.mem_add.mp he with h1 | h2
    · obtain ⟨p, _, hp⟩ := Multiset.mem_sum.mp h1
      obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp hp
      exact mt (sym2_isDiag_map_iff (Φ.1 p).1.injective).mp ((ha_prop p).2.2 e₀ he₀)
    · obtain ⟨p, _, hp⟩ := Multiset.mem_sum.mp h2
      obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp hp
      exact mt (sym2_isDiag_map_iff (Φ.2 p).injective).mp ((hb_prop p).2.2 e₀ he₀)
  have hexpand : ∀ ω,
      (∏ p : Fin q, (σ p).1.evalVector (A ω) (i p)) *
        (∏ p : Fin r, (n : ℝ) ^ (-(1 / 2 : ℝ)) * (τ p).1.evalScalar (A ω)) =
      (n : ℝ) ^ (-(r : ℝ) / 2) *
        ∑ Φ : PhiType a b i, ((eAll Φ).map (sym2Entry (A ω))).prod := by
    intro ω
    have hvec : (∏ p : Fin q, (σ p).1.evalVector (A ω) (i p)) =
        ∏ p : Fin q, ∑ φ : VecEmb a i p,
          ((a p).edges1.map (fun e ↦ sym2Entry (A ω) (e.map φ.1))).prod := by
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [← ha_rep p]
      change (a p).evalVector (A ω) (i p) = _
      simp only [VectorDiagram.evalVector_eq]
      simp only [(ha_prop p).1, Multiset.map_zero, Multiset.prod_zero, mul_one]
      rw [← Finset.sum_subtype (Finset.univ.filter fun φ : Fin ((a p).numNonRoot + 1) ↪ Fin n ↦
        φ 0 = i p) (by intro φ; simp)
        (fun φ ↦ ((a p).edges1.map (fun e ↦ sym2Entry (A ω) (e.map φ))).prod)]
    have hsc : (∏ p : Fin r, (n : ℝ) ^ (-(1 / 2 : ℝ)) * (τ p).1.evalScalar (A ω)) =
        (n : ℝ) ^ (-(r : ℝ) / 2) * ∏ p : Fin r, ∑ ψ : Fin (b p).numVerts ↪ Fin n,
          ((b p).edges1.map (fun e ↦ sym2Entry (A ω) (e.map ψ))).prod := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      congr 1
      · rw [← Real.rpow_natCast, ← Real.rpow_mul hn_pos.le]
        congr 1; ring
      · refine Finset.prod_congr rfl fun p _ ↦ ?_
        rw [← hb_rep p]
        change (b p).evalScalar (A ω) = _
        simp only [ScalarDiagram.evalScalar_eq]
        simp only [(hb_prop p).1, Multiset.map_zero, Multiset.prod_zero, mul_one]
    rw [hvec, hsc, mul_left_comm]
    congr 1
    rw [Fintype.prod_sum, Fintype.prod_sum, Finset.sum_mul, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun φ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ψ _ ↦ ?_
    dsimp only [eAll_eq]
    rw [Multiset.map_add, Multiset.prod_add]
    congr 1
    · have hp : ∀ M : Fin q → Multiset (Sym2 (Fin n)),
          ((∑ p : Fin q, M p).map (sym2Entry (A ω))).prod =
          ∏ p : Fin q, ((M p).map (sym2Entry (A ω))).prod := by
        intro M
        induction (Finset.univ : Finset (Fin q)) using Finset.induction_on with
        | empty => simp
        | @insert p₀ s hp₀ ih =>
          rw [Finset.sum_insert hp₀, Multiset.map_add, Multiset.prod_add, Finset.prod_insert hp₀,
            ih]
      rw [hp]; refine Finset.prod_congr rfl fun p _ ↦ ?_; simp [Multiset.map_map]
    · have hp : ∀ M : Fin r → Multiset (Sym2 (Fin n)),
          ((∑ p : Fin r, M p).map (sym2Entry (A ω))).prod =
          ∏ p : Fin r, ((M p).map (sym2Entry (A ω))).prod := by
        intro M
        induction (Finset.univ : Finset (Fin r)) using Finset.induction_on with
        | empty => simp
        | @insert p₀ s hp₀ ih =>
          rw [Finset.sum_insert hp₀, Multiset.map_add, Multiset.prod_add, Finset.prod_insert hp₀,
            ih]
      rw [hp]; refine Finset.prod_congr rfl fun p _ ↦ ?_; simp [Multiset.map_map]
  have hint_Φ : ∀ Φ : PhiType a b i,
      Integrable (fun ω ↦ ((eAll Φ).map (sym2Entry (A ω))).prod) P := fun Φ ↦ by
    simpa only [Multiset.map_zero, Multiset.prod_zero, mul_one] using
      wigner_integrable_multiset_prod hn hA (eAll Φ) 0
  have hint_sum :
      ∫ ω, (∏ p : Fin q, (σ p).1.evalVector (A ω) (i p)) *
        (∏ p : Fin r, (n : ℝ) ^ (-(1 / 2 : ℝ)) * (τ p).1.evalScalar (A ω)) ∂P =
      (n : ℝ) ^ (-(r : ℝ) / 2) * ∑ Φ : PhiType a b i,
        ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P := by
    simp_rw [hexpand]
    rw [integral_const_mul, integral_finsetSum Finset.univ fun Φ _ ↦ hint_Φ Φ]
  let M_all : ℕ := Fintype.card (VAll a b)
  have hM_all_eq : M_all = E_tot + r := by
    dsimp only [M_all, E_tot, E_vec, E_sc]
    rw [card_VAll]
    have h1 : (∑ p : Fin q, (a p).numNonRoot) = ∑ p : Fin q, (a p).edges1.card :=
      Finset.sum_congr rfl fun p _ ↦ (ha_ecard p).symm
    have h2 : (∑ p : Fin r, (b p).numVerts) = (∑ p : Fin r, (b p).edges1.card) + r := by
      calc (∑ p : Fin r, (b p).numVerts)
        _ = ∑ p : Fin r, ((b p).edges1.card + 1) :=
            Finset.sum_congr rfl fun p _ ↦ (hb_ecard p).symm
        _ = (∑ p : Fin r, (b p).edges1.card) + ∑ _ : Fin r, 1 := Finset.sum_add_distrib
        _ = (∑ p : Fin r, (b p).edges1.card) + r := by simp
    omega
  have hM_all_le : M_all ≤ (q + r) * B := by
    have hV_vec : (∑ p : Fin q, (a p).numNonRoot) ≤ q * B := by
      calc _ ≤ ∑ _ : Fin q, B := Finset.sum_le_sum fun p _ ↦ ha_num_le p
        _ = q * B := by simp
    have hV_sc : (∑ p : Fin r, (b p).numVerts) ≤ r * B := by
      calc _ ≤ ∑ _ : Fin r, B := Finset.sum_le_sum fun p _ ↦ hb_num_le p
        _ = r * B := by simp
    dsimp only [M_all]
    rw [card_VAll]
    calc (∑ p : Fin q, (a p).numNonRoot) + ∑ p : Fin r, (b p).numVerts
      _ ≤ q * B + r * B := Nat.add_le_add hV_vec hV_sc
      _ = (q + r) * B := by ring
  have hRoot_le : (rootSet i).card ≤ q := (Finset.card_image_le).trans_eq (by simp)
  let NZ : Finset (PhiType a b i) := Finset.univ.filter fun Φ ↦
    ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P ≠ 0
  let IsGood (Φ : PhiType a b i) : Prop :=
    Φ ∈ NZ ∧
    (∀ x : VAll a b, gPhi Φ x ∉ rootSet i) ∧
    (∀ w ∈ sOut Φ, (Finset.univ.filter fun x : VAll a b ↦ gPhi Φ x = w).card = 2)
  let Good : Finset (PhiType a b i) := NZ.filter IsGood
  let Bad : Finset (PhiType a b i) := NZ.filter (fun Φ ↦ ¬ IsGood Φ)
  have hsum_NZ :
      (∑ Φ : PhiType a b i, ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P) =
      (∑ Φ ∈ Good, ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P) +
        (∑ Φ ∈ Bad, ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P) := by
    have h1 : (∑ Φ : PhiType a b i, ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P) =
        ∑ Φ ∈ NZ, ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P := by
      rw [← Finset.sum_subset (Finset.subset_univ NZ)]
      intro Φ _ hnot
      simp only [NZ, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
      exact hnot
    have hGB : Good ∪ Bad = NZ := by
      ext Φ; simp only [Good, Bad, Finset.mem_union, Finset.mem_filter]; tauto
    have hdisj : Disjoint Good Bad := Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
    rw [h1, ← hGB, Finset.sum_union hdisj]
  have hedge_ge2 : ∀ Φ ∈ NZ, ∀ e ∈ eAll Φ, 2 ≤ (eAll Φ).count e := fun Φ hΦ e he ↦ by
    have hne0 : ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P ≠ 0 := (Finset.mem_filter.mp hΦ).2
    by_contra hlt
    have hc1 : (eAll Φ).count e = 1 := by
      have hp := Multiset.count_pos.mpr he
      omega
    have hzero := wigner_integral_multiset_eq_zero_of_lone_edge hn hA (eAll Φ) 0
      ⟨e, hE_no_diag Φ e he, Or.inl ⟨hc1, by simp⟩⟩
    simp only [Multiset.map_zero, Multiset.prod_zero, mul_one] at hzero
    exact hne0 hzero
  have hfib_ge2 : ∀ Φ ∈ NZ, ∀ w ∈ sOut Φ,
      2 ≤ (Finset.univ.filter fun x : VAll a b ↦ gPhi Φ x = w).card := fun Φ hΦ w hw ↦ by
    have hw_img := (Finset.mem_sdiff.mp hw).1
    have hw_not_root := (Finset.mem_sdiff.mp hw).2
    obtain ⟨x, _, hgx⟩ := Finset.mem_image.mp hw_img
    have hpos : 0 < (Finset.univ.filter fun y : VAll a b ↦ gPhi Φ y = w).card :=
      Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgx⟩⟩
    by_contra hlt
    have h1 : (Finset.univ.filter fun y : VAll a b ↦ gPhi Φ y = w).card = 1 := by omega
    have huniq : ∀ y : VAll a b, gPhi Φ y = w → y = x := fun y hy ↦ by
      have hsub : {x, y} ⊆ Finset.univ.filter (fun z : VAll a b ↦ gPhi Φ z = w) := by
        intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ‹_›⟩
      by_contra hne
      have hc2 : ({x, y} : Finset (VAll a b)).card = 2 := Finset.card_pair (Ne.symm hne)
      have := Finset.card_le_card hsub
      omega
    have hcnt1 : ∃ e₀ ∈ eAll Φ, (eAll Φ).count e₀ = 1 := by
      rcases x with ⟨p, u⟩ | ⟨p, v⟩
      · obtain ⟨e, he, hmem⟩ := (a p).no_isolated_nonroot u.succ (Fin.succ_ne_zero u)
        have he1 : e ∈ (a p).edges1 := by
          rcases Multiset.mem_add.mp he with h | h
          · exact h
          · rw [(ha_prop p).1] at h; exact False.elim (Multiset.notMem_zero _ h)
        let e₀ := e.map (Φ.1 p).1
        have he₀_mem : e₀ ∈ eAll Φ := Multiset.mem_add.mpr (Or.inl (Multiset.mem_sum.mpr
          ⟨p, Finset.mem_univ _, Multiset.mem_map_of_mem _ he1⟩))
        have hw_mem_e₀ : w ∈ e₀ := by
          rw [← hgx]; exact Sym2.mem_map.mpr ⟨u.succ, hmem, rfl⟩
        have hcount_le : (eAll Φ).count e₀ ≤ 1 := by
          have hvec0 : ∀ p' : Fin q, p' ≠ p →
              ((a p').edges1.map (Sym2.map (Φ.1 p').1)).count e₀ = 0 := fun p' hpp' ↦ by
            rw [Multiset.count_eq_zero]
            intro hm
            obtain ⟨e', _, heq'⟩ := Multiset.mem_map.mp hm
            have hw' : w ∈ e'.map (Φ.1 p').1 := heq'.symm ▸ hw_mem_e₀
            obtain ⟨z, _, hgz⟩ := Sym2.mem_map.mp hw'
            rcases Fin.exists_succ_eq.mpr (show z ≠ 0 by
                intro hz0; subst hz0; exact hw_not_root (Finset.mem_image.mpr ⟨p',
                  Finset.mem_univ _,
                  by rw [← hgz]; exact (Φ.1 p').2.symm⟩)) with ⟨u', rfl⟩
            have hy := huniq (Sum.inl ⟨p', u'⟩) hgz
            cases hy; exact hpp' rfl
          have hsc0 : ∀ p' : Fin r, ((b p').edges1.map (Sym2.map (Φ.2 p'))).count e₀ = 0 :=
            fun p' ↦ by
              rw [Multiset.count_eq_zero]
              intro hm
              obtain ⟨e', _, heq'⟩ := Multiset.mem_map.mp hm
              have hw' : w ∈ e'.map (Φ.2 p') := heq'.symm ▸ hw_mem_e₀
              obtain ⟨v', _, hgz⟩ := Sym2.mem_map.mp hw'
              have hy := huniq (Sum.inr ⟨p', v'⟩) hgz
              cases hy
          have hnod : ((a p).edges1.map (Sym2.map (Φ.1 p).1)).Nodup :=
            (multiset_nodup_map_iff (Sym2.map.injective (Φ.1 p).1.injective) _).mpr (ha_prop p).2.1
          have hself : ((a p).edges1.map (Sym2.map (Φ.1 p).1)).count e₀ ≤ 1 :=
            Multiset.nodup_iff_count_le_one.mp hnod e₀
          have hsum_vec : (∑ p' : Fin q, (a p').edges1.map (Sym2.map (Φ.1 p').1)).count e₀ =
              ((a p).edges1.map (Sym2.map (Φ.1 p).1)).count e₀ := by
            rw [Multiset.count_sum']
            exact Finset.sum_eq_single p (fun p' _ hne ↦ hvec0 p' hne)
              (fun h ↦ False.elim (h (Finset.mem_univ _)))
          have hsum_sc : (∑ p' : Fin r, (b p').edges1.map (Sym2.map (Φ.2 p'))).count e₀ = 0 := by
            rw [Multiset.count_sum']; exact Finset.sum_eq_zero fun p' _ ↦ hsc0 p'
          dsimp only [eAll_eq]
          rw [Multiset.count_add, hsum_vec, hsum_sc, add_zero]
          exact hself
        exact ⟨e₀, he₀_mem, le_antisymm hcount_le (Multiset.count_pos.mpr he₀_mem)⟩
      · obtain ⟨e, he, hmem⟩ := (b p).no_isolated v
        have he1 : e ∈ (b p).edges1 := by
          rcases Multiset.mem_add.mp he with h | h
          · exact h
          · rw [(hb_prop p).1] at h; exact False.elim (Multiset.notMem_zero _ h)
        let e₀ := e.map (Φ.2 p)
        have he₀_mem : e₀ ∈ eAll Φ := Multiset.mem_add.mpr (Or.inr (Multiset.mem_sum.mpr
          ⟨p, Finset.mem_univ _, Multiset.mem_map_of_mem _ he1⟩))
        have hw_mem_e₀ : w ∈ e₀ := by
          rw [← hgx]; exact Sym2.mem_map.mpr ⟨v, hmem, rfl⟩
        have hcount_le : (eAll Φ).count e₀ ≤ 1 := by
          have hvec0 : ∀ p' : Fin q, ((a p').edges1.map (Sym2.map (Φ.1 p').1)).count e₀ = 0 :=
            fun p' ↦ by
              rw [Multiset.count_eq_zero]
              intro hm
              obtain ⟨e', _, heq'⟩ := Multiset.mem_map.mp hm
              have hw' : w ∈ e'.map (Φ.1 p').1 := heq'.symm ▸ hw_mem_e₀
              obtain ⟨z, _, hgz⟩ := Sym2.mem_map.mp hw'
              rcases Fin.exists_succ_eq.mpr (show z ≠ 0 by
                  intro hz0; subst hz0; exact hw_not_root (Finset.mem_image.mpr
                    ⟨p', Finset.mem_univ _, by rw [← hgz]; exact (Φ.1 p').2.symm⟩)) with ⟨u', rfl⟩
              have hy := huniq (Sum.inl ⟨p', u'⟩) hgz
              cases hy
          have hsc0 : ∀ p' : Fin r, p' ≠ p →
              ((b p').edges1.map (Sym2.map (Φ.2 p'))).count e₀ = 0 := fun p' hpp' ↦ by
            rw [Multiset.count_eq_zero]
            intro hm
            obtain ⟨e', _, heq'⟩ := Multiset.mem_map.mp hm
            have hw' : w ∈ e'.map (Φ.2 p') := heq'.symm ▸ hw_mem_e₀
            obtain ⟨v', _, hgz⟩ := Sym2.mem_map.mp hw'
            have hy := huniq (Sum.inr ⟨p', v'⟩) hgz
            cases hy; exact hpp' rfl
          have hnod : ((b p).edges1.map (Sym2.map (Φ.2 p))).Nodup :=
            (multiset_nodup_map_iff (Sym2.map.injective (Φ.2 p).injective) _).mpr (hb_prop p).2.1
          have hself : ((b p).edges1.map (Sym2.map (Φ.2 p))).count e₀ ≤ 1 :=
            Multiset.nodup_iff_count_le_one.mp hnod e₀
          have hsum_vec : (∑ p' : Fin q, (a p').edges1.map (Sym2.map (Φ.1 p').1)).count e₀ = 0 := by
            rw [Multiset.count_sum']; exact Finset.sum_eq_zero fun p' _ ↦ hvec0 p'
          have hsum_sc : (∑ p' : Fin r, (b p').edges1.map (Sym2.map (Φ.2 p'))).count e₀ =
              ((b p).edges1.map (Sym2.map (Φ.2 p))).count e₀ := by
            rw [Multiset.count_sum']
            exact Finset.sum_eq_single p (fun p' _ hne ↦ hsc0 p' hne)
              (fun h ↦ False.elim (h (Finset.mem_univ _)))
          dsimp only [eAll_eq]
          rw [Multiset.count_add, hsum_vec, hsum_sc, zero_add]
          exact hself
        exact ⟨e₀, he₀_mem, le_antisymm hcount_le (Multiset.count_pos.mpr he₀_mem)⟩
    obtain ⟨e₀, he₀, hc1⟩ := hcnt1
    have h2 := hedge_ge2 Φ hΦ e₀ he₀
    omega
  -- Step A: Bound the Bad sum by C_bad * n^{-1/2}
  have hbad_bound :
      |(n : ℝ) ^ (-(r : ℝ) / 2) * ∑ Φ ∈ Bad, ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P| ≤
        ((1 + wignerMomentBound μ μ₀ ((q + r) * B)) * (((q + r) * B + 1 : ℕ) : ℝ) *
          (((q + (q + r) * B : ℕ) : ℝ) ^ ((q + r) * B))) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    have hbad_k_bound : ∀ Φ ∈ Bad, 2 * (sOut Φ).card ≤ M_all - 1 := fun Φ hΦ ↦ by
      have hNZ := (Finset.mem_filter.mp hΦ).1
      have hnot := (Finset.mem_filter.mp hΦ).2
      have h2f := hfib_ge2 Φ hNZ
      have hsum_fib : (Finset.univ.filter fun x : VAll a b ↦ gPhi Φ x ∉ rootSet i).card =
          ∑ w ∈ sOut Φ, (Finset.univ.filter fun x : VAll a b ↦ gPhi Φ x = w).card := by
        rw [Finset.card_eq_sum_card_fiberwise (f := gPhi Φ) (t := sOut Φ)
          (fun x hx ↦ Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _),
            (Finset.mem_filter.mp hx).2⟩)]
        refine Finset.sum_congr rfl fun w hw ↦ ?_
        congr 1; ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨by rw [h]; exact (Finset.mem_sdiff.mp hw).2, h⟩⟩
      have h2sum : 2 * (sOut Φ).card ≤
          (Finset.univ.filter fun x : VAll a b ↦ gPhi Φ x ∉ rootSet i).card := by
        rw [hsum_fib]
        calc 2 * (sOut Φ).card = ∑ _ ∈ sOut Φ, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
          _ ≤ ∑ w ∈ sOut Φ, (Finset.univ.filter fun x : VAll a b ↦ gPhi Φ x = w).card :=
              Finset.sum_le_sum fun w hw ↦ h2f w hw
      by_cases hall : ∀ x : VAll a b, gPhi Φ x ∉ rootSet i
      · have hex : ∃ w ∈ sOut Φ,
            3 ≤ (Finset.univ.filter fun x : VAll a b ↦ gPhi Φ x = w).card := by
          by_contra hno; push Not at hno
          exact hnot ⟨hNZ, hall, fun w hw ↦ by have := h2f w hw; have := hno w hw; omega⟩
        obtain ⟨w₀, hw₀, hw₀3⟩ := hex
        have hsum_ge : 2 * (sOut Φ).card + 1 ≤
            ∑ w ∈ sOut Φ, (Finset.univ.filter fun x : VAll a b ↦ gPhi Φ x = w).card := by
          rw [← Finset.sum_erase_add _ _ hw₀]
          have hrest : 2 * ((sOut Φ).erase w₀).card ≤
              ∑ w ∈ (sOut Φ).erase w₀,
                (Finset.univ.filter fun x : VAll a b ↦ gPhi Φ x = w).card := by
            calc 2 * ((sOut Φ).erase w₀).card
              _ = ∑ _ ∈ (sOut Φ).erase w₀, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
              _ ≤ ∑ w ∈ (sOut Φ).erase w₀,
                    (Finset.univ.filter fun x : VAll a b ↦ gPhi Φ x = w).card :=
                  Finset.sum_le_sum fun w hw ↦ h2f w (Finset.mem_erase.mp hw).2
          have hc_er := Finset.card_erase_add_one hw₀
          omega
        have hleM : (Finset.univ.filter fun x : VAll a b ↦ gPhi Φ x ∉ rootSet i).card ≤ M_all :=
          (Finset.card_filter_le _ _).trans_eq (by simp [M_all])
        omega
      · push Not at hall
        obtain ⟨x₀, hx₀⟩ := hall
        have hlt : (Finset.univ.filter fun x : VAll a b ↦ gPhi Φ x ∉ rootSet i).card < M_all := by
          have hsub : Finset.univ.filter (fun x : VAll a b ↦ gPhi Φ x ∉ rootSet i) ⊂
              Finset.univ := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, fun heq ↦ ?_⟩
            have hx_mem : x₀ ∈ Finset.univ.filter (fun x : VAll a b ↦ gPhi Φ x ∉ rootSet i) := by
              rw [heq]; exact Finset.mem_univ _
            exact (Finset.mem_filter.mp hx_mem).2 hx₀
          simpa [M_all] using Finset.card_lt_card hsub
        omega
    have hbad_card_k : ∀ k : ℕ, 2 * k + 1 ≤ M_all →
        (Bad.filter fun Φ ↦ (sOut Φ).card = k).card ≤ (q + k) ^ M_all * n ^ k := by
      intro k hk_leM
      rcases Nat.eq_zero_or_pos (q + k) with hqk0 | hqk_pos
      · have hq0 : q = 0 := by omega
        have hk0 : k = 0 := by omega
        subst hk0
        have hfil0 : Bad.filter (fun Φ ↦ (sOut Φ).card = 0) = ∅ := by
          refine Finset.eq_empty_iff_forall_notMem.mpr fun Φ hΦ ↦ ?_
          have hNZ := (Finset.mem_filter.mp (Finset.mem_filter.mp hΦ).1).1
          have hnot := (Finset.mem_filter.mp (Finset.mem_filter.mp hΦ).1).2
          have hs0 : (sOut Φ).card = 0 := (Finset.mem_filter.mp hΦ).2
          have hroot0 : rootSet i = ∅ := by
            rw [Finset.eq_empty_iff_forall_notMem]
            intro w hw; obtain ⟨p, _⟩ := Finset.mem_image.mp hw; have := p.isLt; omega
          have hno_x : ∀ x : VAll a b, gPhi Φ x ∉ rootSet i := by
            intro x; rw [hroot0]; simp
          have hs_emp : sOut Φ = ∅ := Finset.card_eq_zero.mp hs0
          exact hnot ⟨hNZ, hno_x, fun w hw ↦ by rw [hs_emp] at hw; simp at hw⟩
        rw [hfil0]; simp
      · let Target := (VAll a b → Fin q ⊕ Fin k) × (Fin k → Fin n)
        have hcardT : Fintype.card Target = (q + k) ^ M_all * n ^ k := by
          dsimp only [Target]
          rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin,
            Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
        let defaultSum : Fin q ⊕ Fin k :=
          if hq : 0 < q then Sum.inl ⟨0, hq⟩ else Sum.inr ⟨0, by omega⟩
        rw [← hcardT, ← Finset.card_univ]
        refine Finset.card_le_card_of_injOn
          (fun Φ : PhiType a b i ↦
            if h : (sOut Φ).card = k then
              let iso := (sOut Φ).orderIsoOfFin h
              ((fun x : VAll a b ↦
                if hr : gPhi Φ x ∈ rootSet i then
                  Sum.inl (Finset.mem_image.mp hr).choose
                else
                  Sum.inr (iso.symm ⟨gPhi Φ x, Finset.mem_sdiff.mpr
                    ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hr⟩⟩)),
               fun j : Fin k ↦ (iso j).1)
            else (fun _ ↦ defaultSum, fun _ ↦ ⟨0, hn⟩))
          (fun _ _ ↦ Finset.mem_univ _) ?_
        intro Φ₁ hΦ₁ Φ₂ hΦ₂ heq
        have hk1 : (sOut Φ₁).card = k := (Finset.mem_filter.mp hΦ₁).2
        have hk2 : (sOut Φ₂).card = k := (Finset.mem_filter.mp hΦ₂).2
        dsimp only at heq
        rw [dite_eq_left hk1, dite_eq_left hk2] at heq
        obtain ⟨hc_eq, htup_eq⟩ := Prod.mk.inj heq
        have hg_eq : gPhi Φ₁ = gPhi Φ₂ := by
          funext x
          have hcx := congrFun hc_eq x
          by_cases h1 : gPhi Φ₁ x ∈ rootSet i <;> by_cases h2 : gPhi Φ₂ x ∈ rootSet i
          · rw [dite_eq_left h1, dite_eq_left h2] at hcx
            have hp1 := (Finset.mem_image.mp h1).choose_spec.2
            have hp2 := (Finset.mem_image.mp h2).choose_spec.2
            have hchoose := Sum.inl.inj hcx
            rw [← hp1, ← hp2, hchoose]
          · rw [dite_eq_left h1, dite_eq_right h2] at hcx; cases hcx
          · rw [dite_eq_right h1, dite_eq_left h2] at hcx; cases hcx
          · rw [dite_eq_right h1, dite_eq_right h2] at hcx
            have hj := Sum.inr.inj hcx
            have h1' := congrFun htup_eq
              (((sOut Φ₁).orderIsoOfFin hk1).symm ⟨gPhi Φ₁ x, Finset.mem_sdiff.mpr
                ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), h1⟩⟩)
            have h2' := congrArg (fun idx ↦ ((sOut Φ₂).orderIsoOfFin hk2 idx).1) hj
            rw [OrderIso.apply_symm_apply] at h1'
            rw [OrderIso.apply_symm_apply] at h2'
            exact h1'.trans h2'
        ext1
        · funext p; apply Subtype.ext; apply Function.Embedding.ext; intro v
          refine Fin.cases ?_ (fun u ↦ ?_) v
          · exact (Φ₁.1 p).2.trans (Φ₂.1 p).2.symm
          · exact congrFun hg_eq (Sum.inl ⟨p, u⟩)
        · funext p; apply Function.Embedding.ext; intro v
          exact congrFun hg_eq (Sum.inr ⟨p, v⟩)
    have hbad_card : (Bad.card : ℝ) ≤
        ((M_all + 1 : ℕ) : ℝ) * (((q + M_all : ℕ) : ℝ) ^ M_all) *
          (n : ℝ) ^ ((M_all : ℝ) / 2 - 1 / 2) := by
      by_cases hM0 : M_all = 0
      · have hBad0 : Bad = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun Φ hΦ ↦ by
          have hM0' : IsEmpty (VAll a b) := Fintype.card_eq_zero_iff.mp hM0
          have hNZ := (Finset.mem_filter.mp hΦ).1
          have hnot := (Finset.mem_filter.mp hΦ).2
          refine hnot ⟨hNZ, fun x ↦ hM0'.elim x, fun w hw ↦ ?_⟩
          obtain ⟨x, _⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hw).1
          exact hM0'.elim x
        rw [hBad0, Finset.card_empty, Nat.cast_zero]; positivity
      · have hBad_sub : Bad ⊆ Finset.biUnion (Finset.range M_all)
            (fun k ↦ Bad.filter fun Φ ↦ (sOut Φ).card = k) := fun Φ hΦ ↦ by
          have h2k := hbad_k_bound Φ hΦ
          exact Finset.mem_biUnion.mpr ⟨(sOut Φ).card,
            Finset.mem_range.mpr (by omega), Finset.mem_filter.mpr ⟨hΦ, rfl⟩⟩
        have hBad_le : Bad.card ≤ ∑ k ∈ Finset.range M_all,
            if 2 * k + 1 ≤ M_all then (q + k) ^ M_all * n ^ k else 0 := by
          calc Bad.card ≤ (Finset.biUnion (Finset.range M_all)
                (fun k ↦ Bad.filter fun Φ ↦ (sOut Φ).card = k)).card := Finset.card_le_card hBad_sub
            _ ≤ ∑ k ∈ Finset.range M_all, (Bad.filter fun Φ ↦ (sOut Φ).card = k).card :=
                Finset.card_biUnion_le
            _ ≤ ∑ k ∈ Finset.range M_all,
                if 2 * k + 1 ≤ M_all then (q + k) ^ M_all * n ^ k else 0 := by
                refine Finset.sum_le_sum fun k _ ↦ ?_
                by_cases hk : 2 * k + 1 ≤ M_all
                · rw [ite_eq_left hk]; exact hbad_card_k k hk
                · rw [ite_eq_right hk]
                  have hfil : Bad.filter (fun Φ ↦ (sOut Φ).card = k) = ∅ :=
                    Finset.eq_empty_iff_forall_notMem.mpr fun Φ hΦ ↦ by
                      have h1 := hbad_k_bound Φ (Finset.mem_filter.mp hΦ).1
                      have h2 := (Finset.mem_filter.mp hΦ).2
                      omega
                  simp [hfil]
        have hterm_le : ∀ k ∈ Finset.range M_all,
            ((if 2 * k + 1 ≤ M_all then (q + k) ^ M_all * n ^ k else 0 : ℕ) : ℝ) ≤
              (((q + M_all : ℕ) : ℝ) ^ M_all) * (n : ℝ) ^ ((M_all : ℝ) / 2 - 1 / 2) := by
          intro k _
          by_cases h2k : 2 * k + 1 ≤ M_all
          · rw [ite_eq_left h2k]; push_cast
            refine mul_le_mul (pow_le_pow_left₀ (by positivity)
              (by exact_mod_cast (by omega : q + k ≤
                q + M_all)) _) ?_ (by positivity) (by positivity)
            rw [← Real.rpow_natCast (n : ℝ) k]
            refine Real.rpow_le_rpow_of_exponent_le hn_ge1 ?_
            have h2kR : 2 * (k : ℝ) + 1 ≤ (M_all : ℝ) := by exact_mod_cast h2k
            linarith
          · rw [ite_eq_right h2k, Nat.cast_zero]; positivity
        calc (Bad.card : ℝ) ≤ ∑ k ∈ Finset.range M_all,
              ((if 2 * k + 1 ≤ M_all then (q + k) ^ M_all * n ^ k else 0 : ℕ) : ℝ) := by
              exact_mod_cast hBad_le
          _ ≤ ∑ _ ∈ Finset.range M_all,
              (((q + M_all : ℕ) : ℝ) ^ M_all) * (n : ℝ) ^ ((M_all : ℝ) / 2 - 1 / 2) :=
              Finset.sum_le_sum hterm_le
          _ = (M_all : ℝ) * (((q + M_all : ℕ) : ℝ) ^ M_all) *
              (n : ℝ) ^ ((M_all : ℝ) / 2 - 1 / 2) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
          _ ≤ ((M_all + 1 : ℕ) : ℝ) * (((q + M_all : ℕ) : ℝ) ^ M_all) *
              (n : ℝ) ^ ((M_all : ℝ) / 2 - 1 / 2) := by
              gcongr; exact_mod_cast Nat.le_succ M_all
    have heach_bad : ∀ Φ : PhiType a b i,
        |∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P| ≤
          (1 + wignerMomentBound μ μ₀ ((q + r) * B)) * (n : ℝ) ^ (-(E_tot : ℝ) / 2) := fun Φ ↦ by
      have h1 := wigner_integral_prod_sym2Entry_abs_le hn hA (eAll Φ)
      rw [hE_all_card Φ] at h1
      exact h1.trans (mul_le_mul_of_nonneg_right
        (wignerMomentBound_le_one_add hA.2.1 hA.2.2.1 hE_tot_le) (Real.rpow_nonneg hn_pos.le _))
    have hpow_combine : (n : ℝ) ^ (-(r : ℝ) / 2) *
        ((n : ℝ) ^ ((M_all : ℝ) / 2 - 1 / 2) * (n : ℝ) ^ (-(E_tot : ℝ) / 2)) =
        (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_add hn_pos, ← Real.rpow_add hn_pos]; congr 1
      have hMR : (M_all : ℝ) = (E_tot : ℝ) + (r : ℝ) := by exact_mod_cast hM_all_eq
      linarith
    have hmono_M : ((M_all + 1 : ℕ) : ℝ) * (((q + M_all : ℕ) : ℝ) ^ M_all) ≤
        (((q + r) * B + 1 : ℕ) : ℝ) * (((q + (q + r) * B : ℕ) : ℝ) ^ ((q + r) * B)) := by
      refine mul_le_mul (by exact_mod_cast Nat.succ_le_succ hM_all_le) ?_ (by positivity)
        (by positivity)
      calc (((q + M_all : ℕ) : ℝ) ^ M_all)
        _ ≤ (((q + (q + r) * B : ℕ) : ℝ) ^ M_all) :=
            pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.add_le_add_left hM_all_le q) _
        _ ≤ (((q + (q + r) * B : ℕ) : ℝ) ^ ((q + r) * B)) := by
            rcases Nat.eq_zero_or_pos M_all with h0 | hpos
            · rw [h0, pow_zero]
              rcases Nat.eq_zero_or_pos ((q + r) * B) with hB0 | _
              · simp [hB0]
              · exact one_le_pow₀ (by exact_mod_cast (by omega : 1 ≤ q + (q + r) * B))
            · exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ q + (q + r) * B)) hM_all_le
    calc |(n : ℝ) ^ (-(r : ℝ) / 2) * ∑ Φ ∈ Bad, ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P|
      _ = (n : ℝ) ^ (-(r : ℝ) / 2) *
            |∑ Φ ∈ Bad, ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P| := by
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hn_pos.le _)]
      _ ≤ (n : ℝ) ^ (-(r : ℝ) / 2) *
            ∑ Φ ∈ Bad, |∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P| :=
          mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Real.rpow_nonneg hn_pos.le _)
      _ ≤ (n : ℝ) ^ (-(r : ℝ) / 2) *
            ((Bad.card : ℝ) * ((1 + wignerMomentBound μ μ₀ ((q + r) * B)) *
              (n : ℝ) ^ (-(E_tot : ℝ) / 2))) := by
          refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hn_pos.le _)
          calc ∑ Φ ∈ Bad, |∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P|
            _ ≤ ∑ _ ∈ Bad, (1 + wignerMomentBound μ μ₀ ((q + r) * B)) *
                  (n : ℝ) ^ (-(E_tot : ℝ) / 2) :=
                Finset.sum_le_sum fun Φ _ ↦ heach_bad Φ
            _ = (Bad.card : ℝ) * ((1 + wignerMomentBound μ μ₀ ((q + r) * B)) *
                  (n : ℝ) ^ (-(E_tot : ℝ) / 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (n : ℝ) ^ (-(r : ℝ) / 2) *
            ((((M_all + 1 : ℕ) : ℝ) * (((q + M_all : ℕ) : ℝ) ^ M_all) *
              (n : ℝ) ^ ((M_all : ℝ) / 2 - 1 / 2)) *
              ((1 + wignerMomentBound μ μ₀ ((q + r) * B)) * (n : ℝ) ^ (-(E_tot : ℝ) / 2))) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hbad_card
              (mul_nonneg (by linarith [wignerMomentBound_nonneg μ μ₀ ((q + r) * B)])
                (Real.rpow_nonneg hn_pos.le _)))
            (Real.rpow_nonneg hn_pos.le _)
      _ = (1 + wignerMomentBound μ μ₀ ((q + r) * B)) *
            (((M_all + 1 : ℕ) : ℝ) * (((q + M_all : ℕ) : ℝ) ^ M_all)) *
            ((n : ℝ) ^ (-(r : ℝ) / 2) *
              ((n : ℝ) ^ ((M_all : ℝ) / 2 - 1 / 2) * (n : ℝ) ^ (-(E_tot : ℝ) / 2))) := by ring
      _ ≤ (1 + wignerMomentBound μ μ₀ ((q + r) * B)) *
            ((((q + r) * B + 1 : ℕ) : ℝ) * (((q + (q + r) * B : ℕ) : ℝ) ^ ((q + r) * B))) *
            (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          rw [hpow_combine]; gcongr; linarith [wignerMomentBound_nonneg μ μ₀ ((q + r) * B)]
      _ = ((1 + wignerMomentBound μ μ₀ ((q + r) * B)) * (((q + r) * B + 1 : ℕ) : ℝ) *
            (((q + (q + r) * B : ℕ) : ℝ) ^ ((q + r) * B))) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
  -- Step B: Exact evaluation of Good terms and bijection with GoodPairData
  have hGood_he2 : ∀ Φ ∈ Good, ∀ e ∈ eAll Φ, (eAll Φ).count e = 2 := fun Φ hΦ e he ↦ by
    have hNZ := (Finset.mem_filter.mp hΦ).1
    obtain ⟨_, hno_root, hfib2⟩ := (Finset.mem_filter.mp hΦ).2
    have hx₀ : ∃ x₀ : VAll a b, gPhi Φ x₀ ∈ e := by
      rcases Multiset.mem_add.mp he with h1 | h2
      · obtain ⟨p, _, hp⟩ := Multiset.mem_sum.mp h1
        obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp hp
        induction e₀ using Sym2.ind with | _ u v =>
        rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨u', rfl⟩
        · rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨v', rfl⟩
          · exact False.elim ((ha_prop p).2.2 s(0, 0) he₀ (by simp))
          · exact ⟨Sum.inl ⟨p, v'⟩, by simp⟩
        · exact ⟨Sum.inl ⟨p, u'⟩, by simp⟩
      · obtain ⟨p, _, hp⟩ := Multiset.mem_sum.mp h2
        obtain ⟨e₀, he₀, rfl⟩ := Multiset.mem_map.mp hp
        induction e₀ using Sym2.ind with | _ u v =>
        exact ⟨Sum.inr ⟨p, u⟩, by simp⟩
    obtain ⟨x₀, hx₀e⟩ := hx₀
    let w₀ := gPhi Φ x₀
    have hw₀_out : w₀ ∈ sOut Φ :=
      Finset.mem_sdiff.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), hno_root x₀⟩
    have hcnt_vec : ∀ p : Fin q,
        ((a p).edges1.map (Sym2.map (Φ.1 p).1)).count e ≤
          (Finset.univ.filter fun u : Fin (a p).numNonRoot ↦ (Φ.1 p).1 u.succ = w₀).card := by
      intro p
      have hnod : ((a p).edges1.map (Sym2.map (Φ.1 p).1)).Nodup :=
        (multiset_nodup_map_iff (Sym2.map.injective (Φ.1 p).1.injective) _).mpr (ha_prop p).2.1
      by_cases hm : e ∈ (a p).edges1.map (Sym2.map (Φ.1 p).1)
      · have hle1 := Multiset.nodup_iff_count_le_one.mp hnod e
        obtain ⟨e₀, _, heq⟩ := Multiset.mem_map.mp hm
        have hw0 : w₀ ∈ e₀.map (Φ.1 p).1 := heq.symm ▸ hx₀e
        obtain ⟨z, _, hgz⟩ := Sym2.mem_map.mp hw0
        rcases Fin.eq_zero_or_eq_succ z with rfl | ⟨u, rfl⟩
        · exact False.elim (hno_root x₀ (Finset.mem_image.mpr ⟨p, Finset.mem_univ _,
            (Φ.1 p).2.symm.trans hgz⟩))
        · exact hle1.trans (Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgz⟩⟩)
      · rw [Multiset.count_eq_zero.mpr hm]; exact Nat.zero_le _
    have hcnt_sc : ∀ p : Fin r,
        ((b p).edges1.map (Sym2.map (Φ.2 p))).count e ≤
          (Finset.univ.filter fun v : Fin (b p).numVerts ↦ (Φ.2 p) v = w₀).card := by
      intro p
      have hnod : ((b p).edges1.map (Sym2.map (Φ.2 p))).Nodup :=
        (multiset_nodup_map_iff (Sym2.map.injective (Φ.2 p).injective) _).mpr (hb_prop p).2.1
      by_cases hm : e ∈ (b p).edges1.map (Sym2.map (Φ.2 p))
      · have hle1 := Multiset.nodup_iff_count_le_one.mp hnod e
        obtain ⟨e₀, _, heq⟩ := Multiset.mem_map.mp hm
        have hw0 : w₀ ∈ e₀.map (Φ.2 p) := heq.symm ▸ hx₀e
        obtain ⟨v, _, hgv⟩ := Sym2.mem_map.mp hw0
        exact hle1.trans (Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgv⟩⟩)
      · rw [Multiset.count_eq_zero.mpr hm]; exact Nat.zero_le _
    have hsum_le : (eAll Φ).count e ≤
        (Finset.univ.filter fun x : VAll a b ↦ gPhi Φ x = w₀).card := by
      have hfib_split : (Finset.univ.filter fun x : VAll a b ↦ gPhi Φ x = w₀).card =
          (∑ p : Fin q,
            (Finset.univ.filter fun u : Fin (a p).numNonRoot ↦ (Φ.1 p).1 u.succ = w₀).card) +
          (∑ p : Fin r,
            (Finset.univ.filter fun v : Fin (b p).numVerts ↦ (Φ.2 p) v = w₀).card) := by
        rw [← Fintype.card_subtype]
        have heqv : { x : VAll a b // gPhi Φ x = w₀ } ≃
            (Σ p : Fin q, { u : Fin (a p).numNonRoot // (Φ.1 p).1 u.succ = w₀ }) ⊕
            (Σ p : Fin r, { v : Fin (b p).numVerts // (Φ.2 p) v = w₀ }) :=
          { toFun := fun ⟨x, hx⟩ ↦ match x, hx with
              | Sum.inl ⟨p, u⟩, hx => Sum.inl ⟨p, ⟨u, hx⟩⟩
              | Sum.inr ⟨p, v⟩, hx => Sum.inr ⟨p, ⟨v, hx⟩⟩
            invFun := fun
              | Sum.inl ⟨p, ⟨u, hx⟩⟩ => ⟨Sum.inl ⟨p, u⟩, hx⟩
              | Sum.inr ⟨p, ⟨v, hx⟩⟩ => ⟨Sum.inr ⟨p, v⟩, hx⟩
            left_inv := fun ⟨x, _⟩ ↦ by rcases x with ⟨p, u⟩ | ⟨p, v⟩ <;> rfl
            right_inv := fun y ↦ by rcases y with ⟨p, ⟨u, hx⟩⟩ | ⟨p, ⟨v, hx⟩⟩ <;> rfl }
        rw [Fintype.card_congr heqv, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
        simp_rw [Fintype.card_subtype]
      dsimp only [eAll_eq]
      rw [Multiset.count_add, Multiset.count_sum', Multiset.count_sum', hfib_split]
      exact Nat.add_le_add (Finset.sum_le_sum fun p _ ↦ hcnt_vec p)
        (Finset.sum_le_sum fun p _ ↦ hcnt_sc p)
    exact le_antisymm (hsum_le.trans (hfib2 w₀ hw₀_out).le) (hedge_ge2 Φ hNZ e he)
  have he2_val : ∀ Φ : PhiType a b i, (∀ e ∈ eAll Φ, (eAll Φ).count e = 2) →
      ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P = ((n : ℝ)⁻¹) ^ (E_tot / 2) ∧
      E_tot = 2 * (eAll Φ).toFinset.card := by
    intro Φ he2
    have hcard_mul : (eAll Φ).card = 2 * (eAll Φ).toFinset.card := by
      have hid := (Multiset.toFinset_sum_count_eq (eAll Φ)).symm
      rw [hid, Finset.sum_congr rfl fun e he ↦ he2 e (Multiset.mem_toFinset.mp he),
        Finset.sum_const, smul_eq_mul, mul_comm]
    have hEtot2 : E_tot = 2 * (eAll Φ).toFinset.card := by rw [← hE_all_card Φ, hcard_mul]
    refine ⟨?_, hEtot2⟩
    have hdiv : (eAll Φ).toFinset.card = E_tot / 2 := by omega
    have hint_eq : ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P =
        ∏ e : Sym2 (Fin n), ∫ ω, sym2Entry (A ω) e ^ (eAll Φ).count e ∂P := by
      have h := wigner_integral_multiset_eq_prod hA (eAll Φ) 0
      simpa only [Multiset.map_zero, Multiset.prod_zero, mul_one, Multiset.count_zero,
        pow_zero] using h
    rw [hint_eq]
    have hprod_eq : (∏ e : Sym2 (Fin n), ∫ ω, sym2Entry (A ω) e ^ (eAll Φ).count e ∂P) =
        ∏ _e ∈ (eAll Φ).toFinset, (n : ℝ)⁻¹ := by
      rw [← Finset.prod_subset (Finset.subset_univ (eAll Φ).toFinset)]
      · refine Finset.prod_congr rfl fun e he ↦ ?_
        have hmem := Multiset.mem_toFinset.mp he
        rw [he2 e hmem]
        exact wigner_sym2Entry_integral_sq hn hA (hE_no_diag Φ e hmem)
      · intro e _ hnot
        have h0 : (eAll Φ).count e = 0 :=
          Multiset.count_eq_zero.mpr (fun hm ↦ hnot (Multiset.mem_toFinset.mpr hm))
        simp [h0, probReal_univ]
    rw [hprod_eq, Finset.prod_const, hdiv]
  -- Step C: Combine Good sum via GoodPairData cardinality and Bad bound
  have hGood_eq_paired : ∀ Φ : PhiType a b i, Φ ∈ Good ↔ IsPairedPhi Φ := by
    intro Φ
    constructor
    · intro hΦ
      have hg := (Finset.mem_filter.mp hΦ).2
      exact ⟨hg.2.1, hg.2.2, hGood_he2 Φ hΦ⟩
    · intro hp
      have hne0 : Φ ∈ NZ := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        rw [(he2_val Φ hp.2.2).1]
        exact pow_ne_zero _ (inv_ne_zero hn_pos.ne')
      exact Finset.mem_filter.mpr ⟨hne0, hne0, hp.1, hp.2.1⟩
  let eqGood : { Φ : PhiType a b i // Φ ∈ Good } ≃ GoodPairData a b σ i τ :=
    (Equiv.subtypeEquivRight hGood_eq_paired).trans
      (pairedPhiEquivGoodPairData ha_one hb_tree hσ_iso hτ_iso)
  have hGood_card : Good.card = Fintype.card (GoodPairData a b σ i τ) := by
    rw [← Fintype.card_coe Good]
    exact Fintype.card_congr eqGood
  obtain ⟨hGP_nn, hGP_card⟩ :=
    goodPairData_card_eq (n := n) (i := i) ha_one hb_tree hσ_iso hτ_iso ha_aut hb_aut
  have hGood_term : (n : ℝ) ^ (-(r : ℝ) / 2) *
      ∑ Φ ∈ Good, ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P =
      (((n - (rootSet i).card).descFactorial (M_all / 2) : ℕ) : ℝ) / (n : ℝ) ^ (M_all / 2) *
        ((∏ key ∈ (Finset.univ : Finset (Fin q)).image (fun p ↦ (σ p, i p)),
            ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin q)).filter
              fun p ↦ (σ p, i p) = key).card
                ∂gaussianReal 0 ⟨(key.1.1.autCard : ℝ), Nat.cast_nonneg _⟩) *
          (∏ v ∈ (Finset.univ : Finset (Fin r)).image τ,
            ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin r)).filter fun p ↦ τ p = v).card
              ∂gaussianReal 0 ⟨(v.1.autCard : ℝ), Nat.cast_nonneg _⟩)) := by
    have hsum_good : ∑ Φ ∈ Good, ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P =
        (Good.card : ℝ) * ((n : ℝ)⁻¹) ^ (E_tot / 2) := by
      have hcongr : ∑ Φ ∈ Good, ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P =
          ∑ _Φ ∈ Good, ((n : ℝ)⁻¹) ^ (E_tot / 2) :=
        Finset.sum_congr rfl fun Φ hΦ ↦ (he2_val Φ (hGood_he2 Φ hΦ)).1
      rw [hcongr, Finset.sum_const, nsmul_eq_mul]
    let GP :=
      (∏ key ∈ (Finset.univ : Finset (Fin q)).image (fun p ↦ (σ p, i p)),
          ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin q)).filter
            fun p ↦ (σ p, i p) = key).card
              ∂gaussianReal 0 ⟨(key.1.1.autCard : ℝ), Nat.cast_nonneg _⟩) *
        (∏ v ∈ (Finset.univ : Finset (Fin r)).image τ,
          ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin r)).filter fun p ↦ τ p = v).card
            ∂gaussianReal 0 ⟨(v.1.autCard : ℝ), Nat.cast_nonneg _⟩)
    have hGP_card' : (Fintype.card (GoodPairData a b σ i τ) : ℝ) =
        (((n - (rootSet i).card).descFactorial (M_all / 2) : ℕ) : ℝ) * GP := by
      convert hGP_card
    change (n : ℝ) ^ (-(r : ℝ) / 2) *
        ∑ Φ ∈ Good, ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P =
      (((n - (rootSet i).card).descFactorial (M_all / 2) : ℕ) : ℝ) / (n : ℝ) ^ (M_all / 2) * GP
    rw [hsum_good, hGood_card]
    by_cases hG0 : Fintype.card (GoodPairData a b σ i τ) = 0
    · have h0 : (((n - (rootSet i).card).descFactorial (M_all / 2) : ℕ) : ℝ) * GP = 0 := by
        rw [← hGP_card', hG0, Nat.cast_zero]
      rw [hG0, Nat.cast_zero, zero_mul, mul_zero, div_mul_eq_mul_div, h0, zero_div]
    · rw [hGP_card']
      obtain ⟨⟨M_V, M_S, _⟩⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hG0)
      have hr_even : r = 2 * M_S.1.edges.card := by
        have := M_S.1.two_mul_card
        rw [Finset.card_univ, Fintype.card_fin] at this
        exact this.symm
      have hEtot_even : E_tot = 2 * (E_tot / 2) := by
        obtain ⟨Φ, hΦ⟩ := Finset.card_pos.mp (hGood_card ▸ Nat.pos_of_ne_zero hG0)
        have := (he2_val Φ (hGood_he2 Φ hΦ)).2
        omega
      have hMall_div : M_all / 2 = E_tot / 2 + M_S.1.edges.card := by
        rw [hM_all_eq]; omega
      have hpow_eq : (n : ℝ) ^ (-(r : ℝ) / 2) * ((n : ℝ)⁻¹) ^ (E_tot / 2) =
          ((n : ℝ) ^ (M_all / 2))⁻¹ := by
        rw [hr_even, show -(↑(2 * M_S.1.edges.card) : ℝ) / 2 = -(M_S.1.edges.card : ℝ) by
          push_cast; ring, Real.rpow_neg hn_pos.le, Real.rpow_natCast, inv_pow, ← mul_inv,
          ← pow_add, add_comm M_S.1.edges.card, ← hMall_div]
      calc (n : ℝ) ^ (-(r : ℝ) / 2) *
            ((((n - (rootSet i).card).descFactorial (M_all / 2) : ℕ) : ℝ) * GP *
              (n : ℝ)⁻¹ ^ (E_tot / 2))
        _ = (((n - (rootSet i).card).descFactorial (M_all / 2) : ℕ) : ℝ) *
              ((n : ℝ) ^ (-(r : ℝ) / 2) * (n : ℝ)⁻¹ ^ (E_tot / 2)) * GP := by ring
        _ = (((n - (rootSet i).card).descFactorial (M_all / 2) : ℕ) : ℝ) *
              ((n : ℝ) ^ (M_all / 2))⁻¹ * GP := by rw [hpow_eq]
        _ = (((n - (rootSet i).card).descFactorial (M_all / 2) : ℕ) : ℝ) /
              (n : ℝ) ^ (M_all / 2) * GP := by rw [div_eq_mul_inv]
  let GaussProd :=
    (∏ key ∈ (Finset.univ : Finset (Fin q)).image (fun p ↦ (σ p, i p)),
        ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin q)).filter
          fun p ↦ (σ p, i p) = key).card
            ∂gaussianReal 0 ⟨(key.1.1.autCard : ℝ), Nat.cast_nonneg _⟩) *
      (∏ v ∈ (Finset.univ : Finset (Fin r)).image τ,
        ∫ z : ℝ, z ^ ((Finset.univ : Finset (Fin r)).filter fun p ↦ τ p = v).card
          ∂gaussianReal 0 ⟨(v.1.autCard : ℝ), Nat.cast_nonneg _⟩)
  have hGood_err :
      |(n : ℝ) ^ (-(r : ℝ) / 2) *
          ∑ Φ ∈ Good, ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P - GaussProd| ≤
        GaussProd * (((q + r) * B * (q + (q + r) * B) : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [hGood_term]
    change |(((n - (rootSet i).card).descFactorial (M_all / 2) : ℕ) : ℝ) /
        (n : ℝ) ^ (M_all / 2) * GaussProd - GaussProd| ≤ _
    rw [show (((n - (rootSet i).card).descFactorial (M_all / 2) : ℕ) : ℝ) /
        (n : ℝ) ^ (M_all / 2) * GaussProd - GaussProd =
        GaussProd * ((((n - (rootSet i).card).descFactorial (M_all / 2) : ℕ) : ℝ) /
          (n : ℝ) ^ (M_all / 2) - 1) by ring, abs_mul, abs_of_nonneg hGP_nn]
    have hlow := descFactorial_shift_lower (a := (rootSet i).card) (k := M_all / 2) hn
    have hup := descFactorial_shift_upper (a := (rootSet i).card) (k := M_all / 2) hn
    have habs : |(((n - (rootSet i).card).descFactorial (M_all / 2) : ℕ) : ℝ) /
          (n : ℝ) ^ (M_all / 2) - 1| ≤
        (((M_all / 2 * ((rootSet i).card + M_all / 2) : ℕ) : ℝ) / (n : ℝ)) := by
      rw [abs_of_nonpos (sub_nonpos.mpr hup), neg_sub]
      linarith
    have hmono : (((M_all / 2 * ((rootSet i).card + M_all / 2) : ℕ) : ℝ) / (n : ℝ)) ≤
        (((q + r) * B * (q + (q + r) * B) : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
      have hk_le : M_all / 2 ≤ (q + r) * B := le_trans (Nat.div_le_self _ _) hM_all_le
      have hprod_le : M_all / 2 * ((rootSet i).card + M_all / 2) ≤
        (q + r) * B * (q + (q + r) * B) :=
        Nat.mul_le_mul hk_le (Nat.add_le_add hRoot_le hk_le)
      have hinv_le : (n : ℝ)⁻¹ ≤ (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        rw [← Real.rpow_neg_one (n : ℝ)]
        exact Real.rpow_le_rpow_of_exponent_le hn_ge1 (by norm_num)
      rw [div_eq_mul_inv]
      exact mul_le_mul (by exact_mod_cast hprod_le) hinv_le (inv_nonneg.mpr hn_pos.le)
        (by positivity)
    calc GaussProd * |(((n - (rootSet i).card).descFactorial (M_all / 2) : ℕ) : ℝ) /
          (n : ℝ) ^ (M_all / 2) - 1|
      _ ≤ GaussProd * ((((M_all / 2 * ((rootSet i).card + M_all / 2) : ℕ) : ℝ) / (n : ℝ))) :=
          mul_le_mul_of_nonneg_left habs hGP_nn
      _ ≤ GaussProd * ((((q + r) * B * (q + (q + r) * B) : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_left hmono hGP_nn
      _ = GaussProd * (((q + r) * B * (q + (q + r) * B) : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
          ring
  rw [hint_sum, hsum_NZ, mul_add]
  have hsplit : (n : ℝ) ^ (-(r : ℝ) / 2) * ∑ Φ ∈ Good, ∫ ω,
    ((eAll Φ).map (sym2Entry (A ω))).prod ∂P +
      (n : ℝ) ^ (-(r : ℝ) / 2) * ∑ Φ ∈ Bad, ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P -
      GaussProd =
      ((n : ℝ) ^ (-(r : ℝ) / 2) * ∑ Φ ∈ Good, ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P -
        GaussProd) +
      (n : ℝ) ^ (-(r : ℝ) / 2) * ∑ Φ ∈ Bad, ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P := by
    ring
  change |(n : ℝ) ^ (-(r : ℝ) / 2) * ∑ Φ ∈ Good, ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P +
      (n : ℝ) ^ (-(r : ℝ) / 2) * ∑ Φ ∈ Bad, ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P -
      GaussProd| ≤
    ((1 + wignerMomentBound μ μ₀ ((q + r) * B)) * (((q + r) * B + 1 : ℕ) : ℝ) *
      (((q + (q + r) * B : ℕ) : ℝ) ^ ((q + r) * B)) +
    GaussProd * (((q + r) * B * (q + (q + r) * B) : ℕ) : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ))
  rw [hsplit]
  calc |_ + _|
    _ ≤ |(n : ℝ) ^ (-(r : ℝ) / 2) * ∑ Φ ∈ Good, ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P -
          GaussProd| +
        |(n : ℝ) ^ (-(r : ℝ) / 2) * ∑ Φ ∈ Bad, ∫ ω, ((eAll Φ).map (sym2Entry (A ω))).prod ∂P| :=
        abs_add_le _ _
    _ ≤ GaussProd * (((q + r) * B * (q + (q + r) * B) : ℕ) : ℝ) * (n : ℝ) ^ (-(1 / 2 : ℝ)) +
        ((1 + wignerMomentBound μ μ₀ ((q + r) * B)) * (((q + r) * B + 1 : ℕ) : ℝ) *
          (((q + (q + r) * B : ℕ) : ℝ) ^ ((q + r) * B))) * (n : ℝ) ^ (-(1 / 2 : ℝ)) :=
        add_le_add hGood_err hbad_bound
    _ = ((1 + wignerMomentBound μ μ₀ ((q + r) * B)) * (((q + r) * B + 1 : ℕ) : ℝ) *
          (((q + (q + r) * B : ℕ) : ℝ) ^ ((q + r) * B)) +
        GaussProd * (((q + r) * B * (q + (q + r) * B) : ℕ) : ℝ)) * (n : ℝ) ^ (-(1 / 2 : ℝ)) := by
        ring


end Papers.arxiv_2404_07881
