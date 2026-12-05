module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Aronov, Mark de Berg, Leonidas
   Theocharous, "A Clique-Based Separator for Intersection Graphs of Geodesic Disks in
   $\mathbb{R}^2$", arXiv:2403.04905, https://arxiv.org/abs/2403.04905. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_04905.ProperPathSet
import Papers.arxiv_2403_04905.ChordUncrossing
import PaperLib.Combinatorics.StructuralDecomposition.EulerFormula
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# Crossing Lemma and Subquadratic Edge Bounds for Low-Ply Disk Graphs

Formalizes Section 2.1 (Lemma 2.1, Observation 1, Claim 1, Lemma 2.2 `\label{subquadratic}`) and
Section 2.2 (Lemma 2.4 `\label{subquadratic-better}`) of `arXiv:2403.04905`:

- `crossingConst` (`= 1 / 64`) and `crossing_lemma` (**Lemma 2.1**): proved from Euler's planar
  edge bound (`SimpleGraph.IsTopologicallyPlanar.euler_edge_bounds`) and discrete uniform sampling
  over `V → Fin m` without measure theory;
- `observation_1_halfEdge_disk`: half-edge distance labeling (Observation 1) feeding the Claim 1
  total-ply double-counting argument via `ProperPathSet.lemma_2_7_perturb`;
- `diskIntersectionGraph_edge_bound_of_ply_and_maxDeg`: unified edge bound for low-ply,
  bounded-degree geodesic disk intersection graphs;
- `lemma_2_2_subquadratic` (**Lemma 2.2**) and `lemma_2_4_subquadratic_better` (**Lemma 2.4**).
-/

open scoped unitInterval

namespace Papers.arxiv_2403_04905

public section

namespace EdgeBound

open SimpleGraph ProperPathSet

/-! ### 1. Lemma 2.1: The Crossing Lemma -/

/-- Explicit Crossing Lemma constant `c = 1 / 64`. -/
@[expose] noncomputable def crossingConst : ℝ := 1 / 64

lemma crossingConst_pos : 0 < crossingConst := by
  unfold crossingConst; norm_num

lemma sqrt_four_div_crossingConst : Real.sqrt (4 / crossingConst) = 16 := by
  unfold crossingConst
  rw [show (4 : ℝ) / (1 / 64) = 16 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

private lemma planar_edge_le_three_card {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hP : G.IsTopologicallyPlanar) : G.edgeSet.ncard ≤ 3 * Fintype.card V := by
  classical
  by_cases h3 : 3 ≤ Fintype.card V
  · have hE := hP.euler_edge_bounds.1 (by rwa [Nat.card_eq_fintype_card])
    rw [Nat.card_eq_fintype_card] at hE
    omega
  · have hhand : 2 * G.edgeSet.ncard ≤ Fintype.card V * (Fintype.card V - 1) := by
      have hsum := G.sum_degrees_eq_twice_card_edges
      have hcard : G.edgeFinset.card = G.edgeSet.ncard := by
        rw [← Set.ncard_coe_finset]; simp [SimpleGraph.coe_edgeFinset]
      rw [hcard] at hsum
      have hdeg : ∀ v : V, G.degree v ≤ Fintype.card V - 1 := fun v ↦ by
        have h1 := G.degree_lt_card_verts v; omega
      have hle : ∑ v : V, G.degree v ≤ ∑ _v : V, (Fintype.card V - 1) :=
        Finset.sum_le_sum fun v _ ↦ hdeg v
      simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
      omega
    have hlt : Fintype.card V ≤ 2 := by omega
    interval_cases h : Fintype.card V <;> omega

private lemma edge_le_three_card_add_crossings {V : Type*} [Fintype V]
    {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hdraw : IsGoodDrawing G ν γ) :
    G.edgeSet.ncard ≤ 3 * Fintype.card V + pairCrossingCount G ν γ := by
  classical
  -- Strong induction on `pairCrossingCount G ν γ`
  suffices h : ∀ k : ℕ, ∀ (G : SimpleGraph V)
      (γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)),
      IsGoodDrawing G ν γ → pairCrossingCount G ν γ = k →
      G.edgeSet.ncard ≤ 3 * Fintype.card V + k by
    exact h (pairCrossingCount G ν γ) G γ hdraw rfl
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro G γ hdraw hcr
    by_cases hk0 : k = 0
    · subst hk0
      have hno_cross : ∀ ⦃u v u' v' : V⦄ (h : G.Adj u v) (h' : G.Adj u' v'),
          s(u, v) ≠ s(u', v') →
          Disjoint (γ h '' Set.Ioo (0 : I) 1) (γ h' '' Set.Ioo (0 : I) 1) := by
        intro u v u' v' h h' hne
        rw [Set.disjoint_iff_inter_eq_empty, ← Set.not_nonempty_iff_eq_empty]
        intro hne_int
        have hmem : s(s(u, v), s(u', v')) ∈ {p : Sym2 (Sym2 V) | EdgePairCrosses G ν γ p} :=
          ⟨u, v, u', v', h, h', rfl, hne, hne_int⟩
        have hpos : 0 < pairCrossingCount G ν γ :=
          Set.ncard_pos (Set.toFinite _) |>.mpr ⟨_, hmem⟩
        omega
      have hplan : G.IsPlanarDrawing ν γ :=
        SimpleGraph.isPlanarDrawing_iff.mpr
          ⟨hdraw.1, hdraw.2.1, hdraw.2.2.1, hdraw.2.2.2.1, hno_cross⟩
      simpa using planar_edge_le_three_card hplan.isTopologicallyPlanar
    · have hpos : 0 < pairCrossingCount G ν γ := by omega
      obtain ⟨p, hp⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
      obtain ⟨u, v, u', v', huv, hu'v', rfl, hne, hint⟩ := hp
      let H := G.deleteEdges {s(u, v)}
      let γH : ∀ ⦃a b : V⦄, H.Adj a b → _root_.Path (ν a) (ν b) := fun _ _ hab ↦ γ hab.1
      have hdrawH : IsGoodDrawing H ν γH :=
        ⟨hdraw.1, fun _ _ hab ↦ hdraw.2.1 hab.1, fun _ _ hab ↦ hdraw.2.2.1 hab.1,
         fun _ _ hab w ↦ hdraw.2.2.2.1 hab.1 w,
         fun _ _ _ _ h1 h2 hne' hinc ↦ hdraw.2.2.2.2 h1.1 h2.1 hne' hinc⟩
      have hsub_cr : {q : Sym2 (Sym2 V) | EdgePairCrosses H ν γH q} ⊂
          {q : Sym2 (Sym2 V) | EdgePairCrosses G ν γ q} := by
        refine Set.ssubset_iff_subset_ne.mpr ⟨?_, ?_⟩
        · rintro q ⟨a, b, c, d, h1, h2, rfl, hne', hi'⟩
          exact ⟨a, b, c, d, h1.1, h2.1, rfl, hne', hi'⟩
        · intro heq
          have hm : EdgePairCrosses H ν γH s(s(u, v), s(u', v')) :=
            (Set.ext_iff.mp heq _).mpr ⟨u, v, u', v', huv, hu'v', rfl, hne, hint⟩
          obtain ⟨a, b, c, d, h1, h2, hpeq, _, _⟩ := hm
          rw [Sym2.eq_iff] at hpeq
          rcases hpeq with ⟨h1', _⟩ | ⟨h2', _⟩
          · exact h1.2 ⟨Set.mem_singleton_iff.mpr h1'.symm, h1.1.ne⟩
          · exact h2.2 ⟨Set.mem_singleton_iff.mpr h2'.symm, h2.1.ne⟩
      have hcr_lt : pairCrossingCount H ν γH < k := by
        rw [← hcr]; exact Set.ncard_lt_ncard hsub_cr (Set.toFinite _)
      have hIH := ih (pairCrossingCount H ν γH) hcr_lt H γH hdrawH rfl
      have hH_edges : H.edgeSet = G.edgeSet \ {s(u, v)} := G.edgeSet_deleteEdges {s(u, v)}
      have hmem_e : s(u, v) ∈ G.edgeSet := huv
      have hcard_H : H.edgeSet.ncard + 1 = G.edgeSet.ncard := by
        rw [hH_edges, ← Set.ncard_insert_of_notMem (a := s(u, v)) (by simp) (Set.toFinite _),
          Set.insert_sdiff_singleton, Set.insert_eq_of_mem hmem_e]
      omega

private lemma card_filter_lt_on_finset {V : Type*} [Fintype V] [DecidableEq V]
    {m k : ℕ} (hk : k ≤ m) (A : Finset V) :
    (Finset.univ.filter (fun f : V → Fin m ↦ ∀ v ∈ A, (f v).1 < k)).card =
      k ^ A.card * m ^ (Fintype.card V - A.card) := by
  classical
  let T := (A → Fin k) × ({v : V // v ∉ A} → Fin m)
  have hcardT : Fintype.card T = k ^ A.card * m ^ (Fintype.card V - A.card) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe]
    congr 2
    have hcomp : Fintype.card {v : V // v ∉ A} = Aᶜ.card := by
      rw [← Fintype.card_coe]
      exact Fintype.card_congr
        { toFun := fun x ↦ ⟨x.1, Finset.mem_compl.mpr x.2⟩
          invFun := fun x ↦ ⟨x.1, Finset.mem_compl.mp x.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
    rw [hcomp, Finset.card_compl]
  rw [← hcardT, ← Finset.card_univ]
  refine Finset.card_bij
    (fun f hf ↦
      (fun a : A ↦ ⟨(f a.1).1, (Finset.mem_filter.mp hf).2 a.1 a.2⟩,
       fun b : {v : V // v ∉ A} ↦ f b.1)) ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro f₁ hf₁ f₂ hf₂ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    dsimp only at h1 h2
    funext v
    by_cases hv : v ∈ A
    · have := congrFun h1 ⟨v, hv⟩
      exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) this)
    · exact congrFun h2 ⟨v, hv⟩
  · rintro ⟨g, h⟩ _
    let f : V → Fin m := fun v ↦
      if hv : v ∈ A then ⟨(g ⟨v, hv⟩).1, lt_of_lt_of_le (g ⟨v, hv⟩).2 hk⟩
      else h ⟨v, hv⟩
    have hf : f ∈ Finset.univ.filter (fun f : V → Fin m ↦ ∀ v ∈ A, (f v).1 < k) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun v hv ↦ ?_⟩
      simp only [f, hv, ↓reduceDIte]; exact (g ⟨v, hv⟩).2
    refine ⟨f, hf, ?_⟩
    apply Prod.ext
    · funext ⟨v, hv⟩; apply Fin.ext; simp [f, hv]
    · funext ⟨v, hv⟩; simp [f, hv]

/-- **Lemma 2.1 (Crossing Lemma)**: every good drawing `(ν, γ)` of a finite simple graph `G`
on `n` vertices and `m ≥ 4n` edges contains at least `crossingConst * m^3 / n^2` crossing
edge-pairs (with `crossingConst = 1 / 64`). -/
theorem crossing_lemma {V : Type*} [Fintype V] {G : SimpleGraph V} {ν : V → ℂ}
    {γ : ∀ ⦃u v : V⦄, G.Adj u v → _root_.Path (ν u) (ν v)}
    (hdraw : IsGoodDrawing G ν γ)
    (hm : 4 * Fintype.card V ≤ G.edgeSet.ncard) :
    crossingConst * (G.edgeSet.ncard : ℝ) ^ 3 / (Fintype.card V : ℝ) ^ 2 ≤
      (pairCrossingCount G ν γ : ℝ) := by
  classical
  set n := Fintype.card V
  set m := G.edgeSet.ncard
  by_cases hn0 : n = 0
  · rw [hn0]; simp
  have hn_pos : 0 < n := Nat.pos_of_ne_zero hn0
  have hhand : 2 * m ≤ n * (n - 1) := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hcard : G.edgeFinset.card = m := by
      rw [← Set.ncard_coe_finset]; simp [m, SimpleGraph.coe_edgeFinset]
    rw [hcard] at hsum
    have hle : ∑ v : V, G.degree v ≤ ∑ _v : V, (n - 1) :=
      Finset.sum_le_sum fun v _ ↦ by have := G.degree_lt_card_verts v; omega
    simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul] at hle
    have hcard_n : Fintype.card V = n := rfl
    rw [hcard_n] at hle
    omega
  have hn4 : 4 ≤ n := by
    by_contra hlt; push Not at hlt
    interval_cases n <;> omega
  have hm_pos : 0 < m := by omega
  let k : ℕ := 4 * n
  have hk_le : k ≤ m := hm
  let Ω := V → Fin m
  let S : Ω → Finset V := fun f ↦ Finset.univ.filter (fun v ↦ (f v).1 < k)
  let crossSet : Finset (Sym2 (Sym2 V)) :=
    (Set.toFinite {p : Sym2 (Sym2 V) | EdgePairCrosses G ν γ p}).toFinset
  have hcrossSet_card : crossSet.card = pairCrossingCount G ν γ := by
    rw [pairCrossingCount_eq_ncard]
    rw [← Set.ncard_coe_finset]
    congr 1; ext p; exact Set.Finite.mem_toFinset _
  have hedgeFin_card : G.edgeFinset.card = m := by
    rw [← Set.ncard_coe_finset]; simp [m, SimpleGraph.coe_edgeFinset]
  let Pcross : Ω → Sym2 (Sym2 V) → Prop := fun f p ↦
    ∃ (a b c d : (S f : Set V)) (h1 : (G.induce (S f : Set V)).Adj a b)
      (h2 : (G.induce (S f : Set V)).Adj c d),
      p = s(s(a.1, b.1), s(c.1, d.1)) ∧ s(a, b) ≠ s(c, d) ∧
      ((γ h1 '' Set.Ioo (0 : I) 1) ∩ (γ h2 '' Set.Ioo (0 : I) 1)).Nonempty
  -- Extract 4 distinct vertices for every crossing pair `p ∈ crossSet`
  have hcr_verts : ∀ p ∈ crossSet, ∃ A : Finset V, A.card = 4 ∧
      ∀ (f : Ω), Pcross f p ↔ ∀ v ∈ A, (f v).1 < k := by
    intro p hp
    have hp' : EdgePairCrosses G ν γ p := (Set.Finite.mem_toFinset _).mp hp
    obtain ⟨u₁, v₁, u₂, v₂, h1, h2, rfl, hne, hint⟩ := hp'
    have hdisj_ends : ∀ w : V, w ∈ s(u₁, v₁) → w ∈ s(u₂, v₂) → False := fun w hw1 hw2 ↦
      Set.disjoint_left.mp (hdraw.2.2.2.2 h1 h2 hne ⟨w, hw1, hw2⟩)
        hint.choose_spec.1 hint.choose_spec.2
    have hu1v1 : u₁ ≠ v₁ := h1.ne
    have hu2v2 : u₂ ≠ v₂ := h2.ne
    have hu1u2 : u₁ ≠ u₂ := fun h ↦ hdisj_ends u₁ (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_left _ _)
    have hu1v2 : u₁ ≠ v₂ := fun h ↦ hdisj_ends u₁ (Sym2.mem_mk_left _ _) (h ▸ Sym2.mem_mk_right _ _)
    have hv1u2 : v₁ ≠ u₂ := fun h ↦ hdisj_ends v₁ (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_left _ _)
    have hv1v2 : v₁ ≠ v₂ :=
      fun h ↦ hdisj_ends v₁ (Sym2.mem_mk_right _ _) (h ▸ Sym2.mem_mk_right _ _)
    let A : Finset V := {u₁, v₁, u₂, v₂}
    have hA_card : A.card = 4 := by
      simp [A, hu1v1, hu1u2, hu1v2, hv1u2, hv1v2, hu2v2]
    refine ⟨A, hA_card, fun f ↦ ⟨?_, ?_⟩⟩
    · rintro ⟨a, b, c, d, _, _, heq, _, _⟩ v hv
      have hmem_v : ∀ x ∈ A, x ∈ ({a.1, b.1, c.1, d.1} : Finset V) := by
        intro x hx
        have hex : ∃ e ∈ s(s(u₁, v₁), s(u₂, v₂)), x ∈ e := by
          simp only [A, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact ⟨s(x, v₁), Sym2.mem_mk_left _ _, Sym2.mem_mk_left _ _⟩
          · exact ⟨s(u₁, x), Sym2.mem_mk_left _ _, Sym2.mem_mk_right _ _⟩
          · exact ⟨s(x, v₂), Sym2.mem_mk_right _ _, Sym2.mem_mk_left _ _⟩
          · exact ⟨s(u₂, x), Sym2.mem_mk_right _ _, Sym2.mem_mk_right _ _⟩
        rw [heq] at hex
        obtain ⟨e, he, hxe⟩ := hex
        rw [Sym2.mem_iff] at he
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rcases he with rfl | rfl
        · rw [Sym2.mem_iff] at hxe; rcases hxe with rfl | rfl <;> simp
        · rw [Sym2.mem_iff] at hxe; rcases hxe with rfl | rfl <;> simp
      have hv' := hmem_v v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv'
      rcases hv' with rfl | rfl | rfl | rfl
      · exact (Finset.mem_filter.mp a.2).2
      · exact (Finset.mem_filter.mp b.2).2
      · exact (Finset.mem_filter.mp c.2).2
      · exact (Finset.mem_filter.mp d.2).2
    · intro hall
      have hu1S : u₁ ∈ S f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall u₁ (by simp [A])⟩
      have hv1S : v₁ ∈ S f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall v₁ (by simp [A])⟩
      have hu2S : u₂ ∈ S f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall u₂ (by simp [A])⟩
      have hv2S : v₂ ∈ S f := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall v₂ (by simp [A])⟩
      refine ⟨⟨u₁, hu1S⟩, ⟨v₁, hv1S⟩, ⟨u₂, hu2S⟩, ⟨v₂, hv2S⟩, h1, h2, rfl, ?_, hint⟩
      intro heq
      apply hne
      have hmap := congrArg (Sym2.map Subtype.val) heq
      simpa using hmap
  -- For every `f : Ω`, apply `edge_le_three_card_add_crossings` to `G.induce (S f : Set V)`!
  have hpointwise : ∀ f : Ω,
      (G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, (f v).1 < k)).card ≤
        3 * (S f).card + (crossSet.filter (Pcross f)).card := by
    intro f
    let T : Set V := S f
    let H := G.induce T
    let νS : T → ℂ := fun x ↦ ν x.1
    let γS : ∀ ⦃a b : T⦄, H.Adj a b → _root_.Path (νS a) (νS b) := fun _ _ h ↦ γ h
    have hdrawS : IsGoodDrawing H νS γS :=
      ⟨fun a b h ↦ Subtype.ext (hdraw.1 h), fun _ _ h ↦ hdraw.2.1 h,
       fun _ _ h ↦ hdraw.2.2.1 h, fun _ _ h w ↦ hdraw.2.2.2.1 h w.1,
       fun _ _ _ _ h1 h2 hne ⟨w, hw1, hw2⟩ ↦
         hdraw.2.2.2.2 h1 h2 (fun heq ↦ hne (by
           rw [Sym2.eq_iff] at heq ⊢
           rcases heq with ⟨hA, hB⟩ | ⟨hA, hB⟩
           · exact Or.inl ⟨Subtype.ext hA, Subtype.ext hB⟩
           · exact Or.inr ⟨Subtype.ext hA, Subtype.ext hB⟩))
           ⟨w.1, Sym2.mem_iff.mpr (by
              rw [Sym2.mem_iff] at hw1
              rcases hw1 with rfl | rfl <;> simp),
            Sym2.mem_iff.mpr (by
              rw [Sym2.mem_iff] at hw2
              rcases hw2 with rfl | rfl <;> simp)⟩⟩
    have hbase := edge_le_three_card_add_crossings hdrawS
    have hcardT : Fintype.card T = (S f).card := by dsimp only [T]; exact Fintype.card_coe (S f)
    rw [hcardT] at hbase
    have hE_eq : H.edgeSet.ncard = (G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, (f v).1 < k)).card := by
      rw [← Set.ncard_coe_finset]
      have hcardH : H.edgeSet.ncard = H.edgeFinset.card := by
        rw [← Set.ncard_coe_finset]; simp [SimpleGraph.coe_edgeFinset]
      rw [hcardH, Set.ncard_coe_finset]
      refine Finset.card_bij (fun e _ ↦ e.map Subtype.val) ?_ ?_ ?_
      · intro e he
        rw [SimpleGraph.mem_edgeFinset] at he
        refine Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr ?_, ?_⟩
        · induction e using Sym2.ind with | _ a b => exact he
        · induction e using Sym2.ind with
          | _ a b =>
            intro v hv; change v ∈ s(a.1, b.1) at hv; rw [Sym2.mem_iff] at hv
            rcases hv with rfl | rfl
            · exact (Finset.mem_filter.mp a.2).2
            · exact (Finset.mem_filter.mp b.2).2
      · intro e₁ _ e₂ _ heq
        exact Sym2.map.injective Subtype.val_injective heq
      · intro e he
        obtain ⟨heG, hall⟩ := Finset.mem_filter.mp he
        rw [SimpleGraph.mem_edgeFinset] at heG
        induction e using Sym2.ind with
        | _ u v =>
          have hu : u ∈ S f :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall u (Sym2.mem_mk_left _ _)⟩
          have hv : v ∈ S f :=
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, hall v (Sym2.mem_mk_right _ _)⟩
          exact ⟨s(⟨u, hu⟩, ⟨v, hv⟩), SimpleGraph.mem_edgeFinset.mpr heG, rfl⟩
    have hC_eq : pairCrossingCount H νS γS = (crossSet.filter (Pcross f)).card := by
      let cH : Finset (Sym2 (Sym2 T)) :=
        (Set.toFinite {q : Sym2 (Sym2 T) | EdgePairCrosses H νS γS q}).toFinset
      have hcH_card : cH.card = pairCrossingCount H νS γS := by
        rw [pairCrossingCount_eq_ncard]
        rw [← Set.ncard_coe_finset]; congr 1; ext q
        exact Set.Finite.mem_toFinset _
      rw [← hcH_card]
      refine Finset.card_bij (fun q _ ↦ q.map (Sym2.map Subtype.val)) ?_ ?_ ?_
      · intro q hq
        have hq' : EdgePairCrosses H νS γS q := (Set.Finite.mem_toFinset _).mp hq
        obtain ⟨a, b, c, d, h1, h2, rfl, hne, hint⟩ := hq'
        refine Finset.mem_filter.mpr ⟨?_, a, b, c, d, h1, h2, rfl, hne, hint⟩
        exact (Set.Finite.mem_toFinset _).mpr
          ⟨a.1, b.1, c.1, d.1, h1, h2, rfl,
           fun heq ↦ hne (Sym2.map.injective Subtype.val_injective heq), hint⟩
      · intro q₁ _ q₂ _ heq
        exact Sym2.map.injective (Sym2.map.injective Subtype.val_injective) heq
      · intro p hp
        obtain ⟨_, a, b, c, d, h1, h2, rfl, hne, hint⟩ := Finset.mem_filter.mp hp
        refine ⟨s(s(a, b), s(c, d)), ?_, rfl⟩
        exact (Set.Finite.mem_toFinset _).mpr ⟨a, b, c, d, h1, h2, rfl, hne, hint⟩
    rw [← hE_eq, ← hC_eq]; exact hbase
  -- Sum `hpointwise` over all `f : Ω` and swap sums!
  have hsum_le := Finset.sum_le_sum fun f (_ : f ∈ Finset.univ) ↦ hpointwise f
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hsum_le
  have hsum_V : ∑ f : Ω, (S f).card = n * (k * m ^ (n - 1)) := by
    have h1 : ∀ f : Ω, (S f).card = ∑ v : V, if (f v).1 < k then 1 else 0 := fun f ↦ by
      simp only [S, Finset.card_filter]
    simp_rw [h1]; rw [Finset.sum_comm]
    have hinner : ∀ v : V, ∑ f : Ω, (if (f v).1 < k then 1 else 0) = k * m ^ (n - 1) := by
      intro v
      rw [← Finset.card_filter]
      have heq := card_filter_lt_on_finset (V := V) hk_le ({v} : Finset V)
      simp only [Finset.mem_singleton, forall_eq, Finset.card_singleton, pow_one] at heq
      exact heq
    simp only [hinner, Finset.sum_const, Finset.card_univ, smul_eq_mul, n]
  have hsum_E : ∑ f : Ω, (G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, (f v).1 < k)).card =
      m * (k ^ 2 * m ^ (n - 2)) := by
    have h1 : ∀ f : Ω, (G.edgeFinset.filter (fun e ↦ ∀ v ∈ e, (f v).1 < k)).card =
        ∑ e ∈ G.edgeFinset, if ∀ v ∈ e, (f v).1 < k then 1 else 0 := fun f ↦ by
      simp only [Finset.card_filter]
    simp_rw [h1]; rw [Finset.sum_comm]
    have hinner : ∀ e ∈ G.edgeFinset,
        ∑ f : Ω, (if ∀ v ∈ e, (f v).1 < k then 1 else 0) = k ^ 2 * m ^ (n - 2) := by
      intro e he
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : u ≠ v := he.ne
        rw [← Finset.card_filter]
        have heq := card_filter_lt_on_finset (V := V) hk_le ({u, v} : Finset V)
        rw [Finset.card_pair huv] at heq
        convert heq using 2
        ext f; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert, Finset.mem_singleton, Sym2.mem_iff]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, hedgeFin_card, smul_eq_mul]
  have hsum_C : ∑ f : Ω, (crossSet.filter (Pcross f)).card =
      pairCrossingCount G ν γ * (k ^ 4 * m ^ (n - 4)) := by
    have h1 : ∀ f : Ω, (crossSet.filter (Pcross f)).card =
        ∑ p ∈ crossSet, if Pcross f p then 1 else 0 :=
      fun _ ↦ by simp only [Finset.card_filter]
    simp_rw [h1]; rw [Finset.sum_comm]
    have hinner : ∀ p ∈ crossSet,
        (∑ f : Ω, if Pcross f p then 1 else 0) = k ^ 4 * m ^ (n - 4) := by
      intro p hp
      obtain ⟨A, hA_card, hA_iff⟩ := hcr_verts p hp
      simp_rw [hA_iff]
      rw [← Finset.card_filter, card_filter_lt_on_finset hk_le A, hA_card]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, hcrossSet_card, smul_eq_mul]
  rw [hsum_E, hsum_V, hsum_C] at hsum_le
  -- Cancel `m ^ (n - 4) > 0` in `ℕ`!
  have hm1 : m ^ (n - 1) = m ^ 3 * m ^ (n - 4) := by rw [← pow_add]; congr 1; omega
  have hm2 : m ^ (n - 2) = m ^ 2 * m ^ (n - 4) := by rw [← pow_add]; congr 1; omega
  rw [hm1, hm2] at hsum_le
  have hfac : (m * k ^ 2 * m ^ 2) * m ^ (n - 4) ≤
      (3 * n * k * m ^ 3 + pairCrossingCount G ν γ * k ^ 4) * m ^ (n - 4) := by
    linarith
  have hnat : m * k ^ 2 * m ^ 2 ≤ 3 * n * k * m ^ 3 + pairCrossingCount G ν γ * k ^ 4 :=
    Nat.le_of_mul_le_mul_right hfac (pow_pos hm_pos _)
  have hnat' : 4 * n ^ 2 * m ^ 3 ≤ 256 * n ^ 4 * pairCrossingCount G ν γ := by
    dsimp [k] at hnat; nlinarith
  have hreal : (4 : ℝ) * (n : ℝ) ^ 2 * (m : ℝ) ^ 3 ≤
      256 * (n : ℝ) ^ 4 * (pairCrossingCount G ν γ : ℝ) := by exact_mod_cast hnat'
  have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
  unfold crossingConst
  rw [div_le_iff₀ (sq_pos_of_pos hn_r)]
  nlinarith [sq_pos_of_pos hn_r]

/-! ### 2. Half-Edge Labeling, Observation 1, Claim 1, and Unified Edge Bound -/

/-- Exact distance additivity along a shortest walk: if `w₁, w₂` lie on a shortest walk `p`
from `a` to `b` with `M.dist a w₁ ≤ M.dist a w₂`, then
`M.dist w₁ w₂ = M.dist a w₂ - M.dist a w₁`. -/
private lemma dist_between_on_shortestWalk {F : Set Plane} {M : ShortestPathMetric F}
    {V : Finset F} {G : SimpleGraph V} {a b : V} (p : G.Walk a b) (hp : p.IsPath)
    (hlen : M.walkMetricLength p = M.dist a.1 b.1)
    {w₁ w₂ : V} (hw₁ : w₁ ∈ p.support) (hw₂ : w₂ ∈ p.support)
    (hle : M.dist a.1 w₁.1 ≤ M.dist a.1 w₂.1) :
    M.dist w₁.1 w₂.1 = M.dist a.1 w₂.1 - M.dist a.1 w₁.1 := by
  classical
  have hsplit : ∀ {x : V} (hx : x ∈ p.support),
      M.walkMetricLength (p.takeUntil x hx) = M.dist a.1 x.1 ∧
      M.walkMetricLength (p.dropUntil x hx) = M.dist x.1 b.1 := fun {x} hx ↦
    M.walkMetricLength_eq_of_append_eq (p.takeUntil x hx) (p.dropUntil x hx)
      ((SimpleGraph.Walk.take_spec p hx).symm ▸ hlen)
  by_cases h12 : w₁ = w₂
  · subst h12; simp [M.dist_self]
  by_cases hafter : w₂ ∈ (p.dropUntil w₁ hw₁).support
  · have hdrop_len := (hsplit hw₁).2
    have hsub := M.walkMetricLength_eq_of_append_eq
      ((p.dropUntil w₁ hw₁).takeUntil w₂ hafter) ((p.dropUntil w₁ hw₁).dropUntil w₂ hafter)
      ((SimpleGraph.Walk.take_spec (p.dropUntil w₁ hw₁) hafter).symm ▸ hdrop_len)
    have htake1 := (hsplit hw₁).1
    have htake2 := (hsplit hw₂).1
    have hdrop2 := (hsplit hw₂).2
    have hsum1 : M.dist a.1 w₁.1 + M.dist w₁.1 b.1 = M.dist a.1 b.1 := by
      rw [← htake1, ← hdrop_len, ← M.walkMetricLength_append, SimpleGraph.Walk.take_spec, hlen]
    have hsum2 : M.dist a.1 w₂.1 + M.dist w₂.1 b.1 = M.dist a.1 b.1 := by
      rw [← htake2, ← hdrop2, ← M.walkMetricLength_append, SimpleGraph.Walk.take_spec, hlen]
    have hsum12 : M.dist w₁.1 w₂.1 + M.dist w₂.1 b.1 = M.dist w₁.1 b.1 := by
      rw [← hsub.1, ← hsub.2, ← M.walkMetricLength_append, SimpleGraph.Walk.take_spec, hdrop_len]
    linarith
  · have hw1_after : w₁ ∈ (p.dropUntil w₂ hw₂).support :=
      isPath_dropUntil_of_not_dropUntil p hp hw₁ hw₂ h12 hafter
    have hdrop_len := (hsplit hw₂).2
    have hsub := M.walkMetricLength_eq_of_append_eq
      ((p.dropUntil w₂ hw₂).takeUntil w₁ hw1_after) ((p.dropUntil w₂ hw₂).dropUntil w₁ hw1_after)
      ((SimpleGraph.Walk.take_spec (p.dropUntil w₂ hw₂) hw1_after).symm ▸ hdrop_len)
    have hsum1 : M.dist a.1 w₁.1 + M.dist w₁.1 b.1 = M.dist a.1 b.1 := by
      rw [← (hsplit hw₁).1, ← (hsplit hw₁).2, ← M.walkMetricLength_append,
        SimpleGraph.Walk.take_spec, hlen]
    have hsum2 : M.dist a.1 w₂.1 + M.dist w₂.1 b.1 = M.dist a.1 b.1 := by
      rw [← (hsplit hw₂).1, ← (hsplit hw₂).2, ← M.walkMetricLength_append,
        SimpleGraph.Walk.take_spec, hlen]
    have hsum21 : M.dist w₂.1 w₁.1 + M.dist w₁.1 b.1 = M.dist w₂.1 b.1 := by
      rw [← hsub.1, ← hsub.2, ← M.walkMetricLength_append, SimpleGraph.Walk.take_spec, hdrop_len]
    have hnn := M.dist_nonneg w₂.1 w₁.1
    rw [M.dist_comm w₁.1 w₂.1]
    linarith

/-- **Observation 1 (`main.tex:621-624`)**: Consider a crossing vertex `w` shared by half-edge
`h₁ = (i, j)` (length `L₁ ≤ r_i`) and half-edge `h₂ = (k, l)` (length `L₂ ≤ r_k`) along canonical
shortest paths `optPath W`. If the remaining distance from `w` to the split point of `h₂` is at
most that of `h₁` (`L₂ - d(p_k, w) ≤ L₁ - d(p_i, w)`), then EVERY vertex `w'` on half-edge `h₂`
between `w` and the split point (`d(p_k, w) ≤ d(p_k, w') ≤ L₂`) belongs to disk `D_i`! -/
theorem observation_1_halfEdge_disk {F : Set Plane} {M : ShortestPathMetric F}
    {P : Finset F} {W : WellBehavedShortestPathSystem M P} {ι : Type*}
    (D : ι → GeodesicDisk M) (hP : ∀ i : ι, (D i).center ∈ P)
    {i k l : ι} {L₁ L₂ : ℝ} (hL₁ : L₁ ≤ (D i).radius)
    {w w' : W.V}
    (hw_kl : w ∈ (optPath W ⟨(D k).center, hP k⟩ ⟨(D l).center, hP l⟩).1.support)
    (hw'_kl : w' ∈ (optPath W ⟨(D k).center, hP k⟩ ⟨(D l).center, hP l⟩).1.support)
    (hcmp : L₂ - M.dist (D k).center w.1 ≤ L₁ - M.dist (D i).center w.1)
    (hord : M.dist (D k).center w.1 ≤ M.dist (D k).center w'.1)
    (hw'_in : M.dist (D k).center w'.1 ≤ L₂) :
    w'.1 ∈ (D i).carrier := by
  rw [GeodesicDisk.mem_carrier_iff, M.dist_comm]
  have hdist_ww' := dist_between_on_shortestWalk
    (optPath W ⟨(D k).center, hP k⟩ ⟨(D l).center, hP l⟩).1
    (optPath W ⟨(D k).center, hP k⟩ ⟨(D l).center, hP l⟩).2
    (optPath_length W ⟨(D k).center, hP k⟩ ⟨(D l).center, hP l⟩)
    hw_kl hw'_kl hord
  have htri := M.dist_triangle (D i).center w.1 w'.1
  linarith

/-- Disregarding the `L` elements of a finite set `S` with smallest `f`-values leaves every
remaining element `x ∈ S \ Bad` with at least `L + 1` elements `y ∈ S` satisfying `f y ≤ f x`! -/
private lemma exists_small_prefix_finset {α : Type*}
    (S : Finset α) (f : α → ℝ) (L : ℕ) :
    ∃ Bad : Finset α, Bad ⊆ S ∧ Bad.card ≤ L ∧
      ∀ x ∈ S, x ∉ Bad → L + 1 ≤ (S.filter (fun y ↦ f y ≤ f x)).card := by
  classical
  -- Strong induction on `L`: peel off one global minimum of `f` on `S` at each step!
  induction L generalizing S with
  | zero =>
    refine ⟨∅, Finset.empty_subset S, le_refl 0, fun x hx _ ↦ ?_⟩
    exact Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, le_refl _⟩⟩
  | succ L ih =>
    by_cases hSne : S.Nonempty
    · obtain ⟨m, hmS, hm_min⟩ := S.exists_min_image f hSne
      obtain ⟨Bad', hBad'_sub, hBad'_card, hBad'_lb⟩ := ih (S.erase m)
      refine ⟨insert m Bad', Finset.insert_subset_iff.mpr
        ⟨hmS, hBad'_sub.trans (Finset.erase_subset m S)⟩, ?_, ?_⟩
      · exact (Finset.card_insert_le m Bad').trans (Nat.succ_le_succ hBad'_card)
      · intro x hx hx_not
        have hxm : x ≠ m := fun h ↦ hx_not (h ▸ Finset.mem_insert_self m Bad')
        have hx_er : x ∈ S.erase m := Finset.mem_erase.mpr ⟨hxm, hx⟩
        have hx_not' : x ∉ Bad' := fun h ↦ hx_not (Finset.mem_insert_of_mem h)
        have hlb' := hBad'_lb x hx_er hx_not'
        have hsub : insert m ((S.erase m).filter (fun y ↦ f y ≤ f x)) ⊆
            S.filter (fun y ↦ f y ≤ f x) := by
          intro y hy
          rcases Finset.mem_insert.mp hy with rfl | hy'
          · exact Finset.mem_filter.mpr ⟨hmS, hm_min x hx⟩
          · obtain ⟨hy1, hy2⟩ := Finset.mem_filter.mp hy'
            exact Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hy1, hy2⟩
        have hm_not : m ∉ (S.erase m).filter (fun y ↦ f y ≤ f x) := fun hm ↦
          (Finset.notMem_erase m S) (Finset.mem_filter.mp hm).1
        have hcard_ins : (insert m ((S.erase m).filter (fun y ↦ f y ≤ f x))).card =
            ((S.erase m).filter (fun y ↦ f y ≤ f x)).card + 1 := Finset.card_insert_of_notMem hm_not
        have := Finset.card_le_card hsub
        omega
    · rw [Finset.not_nonempty_iff_eq_empty] at hSne; subst hSne
      exact ⟨∅, Finset.empty_subset _, Nat.zero_le _, fun _ hx ↦ (Finset.notMem_empty _ hx).elim⟩

/-- **Unified Ply + Max-Degree Edge Bound** (unifying **Lemma 2.2** and **Lemma 2.4** of
`arXiv:2403.04905`): for any collection `D` of geodesic disks in a well-behaved shortest-path
system `W`, if `|ι| ≤ N_bound`, `diskPly D < plyBound`, every vertex has degree `≤ degBound`, and
`1 ≤ 4 * plyBound * degBound`, then
`|E| ≤ √(4 / c) * N_bound * √(4 * plyBound * degBound)`. -/
theorem diskIntersectionGraph_edge_bound_of_ply_and_maxDeg {F : Set Plane}
    {M : ShortestPathMetric F} {ι : Type*} [Fintype ι]
    (D : ι → GeodesicDisk M) (P : Finset F) (hP : ∀ i : ι, (D i).center ∈ P)
    (W : WellBehavedShortestPathSystem M P)
    {N_bound plyBound degBound : ℝ}
    (hN_pos : 0 < N_bound) (hN_le : (Fintype.card ι : ℝ) ≤ N_bound)
    (hply_pos : 0 < plyBound) (hply : (diskPly D : ℝ) < plyBound)
    (hdeg_pos : 0 < degBound)
    (hdeg : ∀ i : ι, ((@SimpleGraph.degree _ (diskIntersectionGraph D) i
      (Fintype.ofFinite _)) : ℝ) ≤ degBound)
    (hT_ge1 : 1 ≤ 4 * plyBound * degBound) :
    ((diskIntersectionGraph D).edgeSet.ncard : ℝ) ≤
      Real.sqrt (4 / crossingConst) * N_bound * Real.sqrt (4 * plyBound * degBound) := by
  classical
  let G := diskIntersectionGraph D
  set n := Fintype.card ι
  set m := G.edgeSet.ncard
  set T : ℝ := 4 * plyBound * degBound
  have hT_pos : 0 < T := by positivity
  by_contra hgt; push Not at hgt
  have hsqrt16 : Real.sqrt (4 / crossingConst) = 16 := sqrt_four_div_crossingConst
  have hsqrtT_ge1 : 1 ≤ Real.sqrt T := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hT_ge1
  have hm_gt16 : 16 * N_bound * Real.sqrt T < (m : ℝ) := by rwa [hsqrt16] at hgt
  -- (1) Verify `4 * n ≤ m` and apply Lemma 2.7 + Crossing Lemma!
  have h4n_le_m : 4 * n ≤ m := by
    have h1 : (4 * n : ℝ) ≤ 16 * N_bound * Real.sqrt T := by nlinarith
    have h2 : ((4 * n : ℕ) : ℝ) < (m : ℝ) := by push_cast; linarith
    exact le_of_lt (Nat.cast_lt.mp h2)
  have hn_pos : 0 < n := by
    by_contra h0; push Not at h0
    have hn0 : n = 0 := Nat.eq_zero_of_le_zero h0
    have : IsEmpty ι := Fintype.card_eq_zero_iff.mp hn0
    have hm0 : m = 0 := by
      change G.edgeSet.ncard = 0
      rw [Set.ncard_eq_zero (Set.toFinite _), Set.eq_empty_iff_forall_notMem]
      intro e; induction e using Sym2.ind with | _ i _ => exact IsEmpty.elim ‹IsEmpty ι› i
    rw [hm0] at hm_gt16
    simp only [Nat.cast_zero] at hm_gt16
    have : (0 : ℝ) < 16 * N_bound * Real.sqrt T := by positivity
    linarith
  obtain ⟨ν, γ, hprop, hcross_lift⟩ := lemma_2_7_perturb D P hP W
  have hcr_lb := crossing_lemma hprop.1 h4n_le_m
  let X : Finset (Sym2 (Sym2 ι)) :=
    (Set.toFinite {p : Sym2 (Sym2 ι) | EdgePairCrosses G ν γ p}).toFinset
  have hX_card : X.card = pairCrossingCount G ν γ := by
    rw [pairCrossingCount_eq_ncard]
    rw [← Set.ncard_coe_finset]; congr 1; ext p; simp [X]
  -- Lower bound `4 * m * T < X.card`
  have hX_gt : 4 * (m : ℝ) * T < (X.card : ℝ) := by
    rw [hX_card]
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := by
      have : (0 : ℝ) < 16 * N_bound * Real.sqrt T := by positivity
      linarith
    have hn_r : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hsq_m : 256 * N_bound ^ 2 * T < (m : ℝ) ^ 2 := by
      have h1 : (16 * N_bound * Real.sqrt T) ^ 2 < (m : ℝ) ^ 2 :=
        pow_lt_pow_left₀ hm_gt16 (by positivity) (by norm_num)
      have h2 : (16 * N_bound * Real.sqrt T) ^ 2 = 256 * N_bound ^ 2 * T := by
        rw [mul_pow, mul_pow, Real.sq_sqrt (le_of_lt hT_pos)]; ring
      linarith
    have hdiv_ge : crossingConst * (m : ℝ) ^ 3 / N_bound ^ 2 ≤
        crossingConst * (m : ℝ) ^ 3 / (n : ℝ) ^ 2 :=
      div_le_div_of_nonneg_left
        (mul_nonneg (le_of_lt crossingConst_pos) (by positivity))
        (sq_pos_of_pos hn_r) (pow_le_pow_left₀ (le_of_lt hn_r) hN_le 2)
    have h4mT : 4 * (m : ℝ) * T < crossingConst * (m : ℝ) ^ 3 / N_bound ^ 2 := by
      unfold crossingConst
      rw [lt_div_iff₀ (sq_pos_of_pos hN_pos)]
      nlinarith
    exact lt_of_lt_of_le h4mT (hdiv_ge.trans hcr_lb)
  -- (2) Half-edge decomposition along `optPath W`!
  -- Directed half-edges `H := {h : ι × ι // G.Adj h.1 h.2}` (cardinality `2 * m`)
  let HE := {h : ι × ι // G.Adj h.1 h.2}
  let ctr : ι → W.V := fun i ↦ ⟨(D i).center, W.subset_V (hP i)⟩
  let opt : ∀ i j : ι, W.graph.Path (ctr i) (ctr j) :=
    fun i j ↦ optPath W ⟨(D i).center, hP i⟩ ⟨(D j).center, hP j⟩
  -- Canonical orientation for every undirected edge `e : G.edgeFinset` to define the split length
  have hed_or : ∀ e : {e : Sym2 ι // e ∈ G.edgeSet},
      ∃ p : ι × ι, G.Adj p.1 p.2 ∧ s(p.1, p.2) = e.1 := by
    intro ⟨e, he⟩; induction e using Sym2.ind with | _ i j => exact ⟨(i, j), he, rfl⟩
  choose eOr eAdj eEq using hed_or
  -- Split length `halfLen h ≤ (D h.1.1).radius` so `halfLen (i, j) + halfLen (j, i) = d(p_i, p_j)`!
  let halfLen : HE → ℝ := fun h ↦
    let e : {e : Sym2 ι // e ∈ G.edgeSet} := ⟨s(h.1.1, h.1.2), h.2⟩
    let s0 := min (D (eOr e).1).radius (M.dist (D (eOr e).1).center (D (eOr e).2).center)
    if h.1.1 = (eOr e).1 then s0 else M.dist (D (eOr e).1).center (D (eOr e).2).center - s0
  have hhalfLen_le : ∀ h : HE, halfLen h ≤ (D h.1.1).radius := by
    intro ⟨⟨i, j⟩, hij⟩
    let e : {e : Sym2 ι // e ∈ G.edgeSet} := ⟨s(i, j), hij⟩
    dsimp only [halfLen]
    split_ifs with hi
    · exact (min_le_left _ _).trans_eq (congrArg (fun x ↦ (D x).radius) hi.symm)
    · have hj : i = (eOr e).2 ∧ j = (eOr e).1 := by
        have hp : s(i, j) = s((eOr e).1, (eOr e).2) := (eEq e).symm
        rw [Sym2.eq_iff] at hp
        rcases hp with ⟨h1, _⟩ | ⟨h1, h2⟩
        · exact (hi h1).elim
        · exact ⟨h1, h2⟩
      have hdist_le : M.dist (D (eOr e).1).center (D (eOr e).2).center ≤
          (D (eOr e).1).radius + (D (eOr e).2).radius :=
        GeodesicDisk.dist_centers_le_of_inter_nonempty (diskIntersectionGraph_adj.mp (eAdj e)).2
      have hrad_eq : (D i).radius = (D (eOr e).2).radius :=
        congrArg (fun x ↦ (D x).radius) hj.1
      rw [hrad_eq]
      rcases le_total (D (eOr e).1).radius
          (M.dist (D (eOr e).1).center (D (eOr e).2).center) with h1 | h1
      · rw [min_eq_left h1]; linarith
      · rw [min_eq_right h1, sub_self]; exact (D (eOr e).2).radius_nonneg
  have hhalfLen_sum : ∀ (i j : ι) (hij : G.Adj i j),
      halfLen ⟨(i, j), hij⟩ + halfLen ⟨(j, i), hij.symm⟩ = M.dist (D i).center (D j).center := by
    intro i j hij
    let e : {e : Sym2 ι // e ∈ G.edgeSet} := ⟨s(i, j), hij⟩
    let s0 : ℝ := min (D (eOr e).1).radius (M.dist (D (eOr e).1).center (D (eOr e).2).center)
    let d0 : ℝ := M.dist (D (eOr e).1).center (D (eOr e).2).center
    have he_symm : (⟨s(j, i), hij.symm⟩ : {e : Sym2 ι // e ∈ G.edgeSet}) = e :=
      Subtype.ext Sym2.eq_swap
    have hfirst : halfLen ⟨(i, j), hij⟩ = if i = (eOr e).1 then s0 else d0 - s0 := rfl
    have hsecond : halfLen ⟨(j, i), hij.symm⟩ = if j = (eOr e).1 then s0 else d0 - s0 := by
      dsimp only [halfLen, s0, d0]; rw [he_symm]
    rw [hfirst, hsecond]
    have hp : s(i, j) = s((eOr e).1, (eOr e).2) := (eEq e).symm
    rw [Sym2.eq_iff] at hp
    rcases hp with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · have hne : j ≠ (eOr e).1 := fun hj ↦ hij.ne (h1.trans hj.symm)
      have hd : M.dist (D i).center (D j).center = d0 := by dsimp only [d0]; rw [h1, h2]
      rw [hd]; simp only [h1, hne, ↓reduceIte]; ring
    · have hne : i ≠ (eOr e).1 := fun hi ↦ hij.ne (hi.trans h2.symm)
      have hd : M.dist (D i).center (D j).center = d0 := by
        dsimp only [d0]; rw [h1, h2, M.dist_comm]
      rw [hd]; simp only [h2, hne, ↓reduceIte]; ring
  -- Distance additivity along `opt i j`:
  have hopt_add : ∀ (i j : ι) (w : W.V), w ∈ (opt i j).1.support →
      M.dist (D i).center w.1 + M.dist (D j).center w.1 = M.dist (D i).center (D j).center := by
    intro i j w hw
    have hp := optPath_length W ⟨(D i).center, hP i⟩ ⟨(D j).center, hP j⟩
    have hsp := M.walkMetricLength_eq_of_append_eq ((opt i j).1.takeUntil w hw)
      ((opt i j).1.dropUntil w hw) ((SimpleGraph.Walk.take_spec (opt i j).1 hw).symm ▸ hp)
    have hsum :
        M.dist (D i).center w.1 + M.dist w.1 (D j).center = M.dist (D i).center (D j).center := by
      rw [← hsp.1, ← hsp.2, ← M.walkMetricLength_append, SimpleGraph.Walk.take_spec, hp]
    rwa [M.dist_comm (D j).center w.1]
  -- Assign every crossing `x ∈ X` a lifted vertex `wX x : W.V` and two half-edges `h1, h2 : HE`:
  have hX_data : ∀ x ∈ X, ∃ (h1 h2 : HE) (w : W.V),
      x = s(s(h1.1.1, h1.1.2), s(h2.1.1, h2.1.2)) ∧
      s(h1.1.1, h1.1.2) ≠ s(h2.1.1, h2.1.2) ∧
      w ∈ (opt h1.1.1 h1.1.2).1.support ∧ w ∈ (opt h2.1.1 h2.1.2).1.support ∧
      M.dist (D h1.1.1).center w.1 ≤ halfLen h1 ∧
      M.dist (D h2.1.1).center w.1 ≤ halfLen h2 := by
    intro x hx
    have hx' : EdgePairCrosses G ν γ x := by simpa [X] using hx
    obtain ⟨i₁, j₁, i₂, j₂, h₁, h₂, rfl, hne, hint⟩ := hx'
    obtain ⟨w, hw1, hw2⟩ := hcross_lift h₁ h₂ hne hint
    have hpick : ∀ (i j : ι) (hij : G.Adj i j), w ∈ (opt i j).1.support →
        ∃ h : HE, s(h.1.1, h.1.2) = s(i, j) ∧ w ∈ (opt h.1.1 h.1.2).1.support ∧
          M.dist (D h.1.1).center w.1 ≤ halfLen h := by
      intro i j hij hw
      by_cases hle : M.dist (D i).center w.1 ≤ halfLen ⟨(i, j), hij⟩
      · exact ⟨⟨(i, j), hij⟩, rfl, hw, hle⟩
      · have hsum := hhalfLen_sum i j hij
        have hadd := hopt_add i j w hw
        have hw_rev : w ∈ (opt j i).1.support := by
          have hrev := optPath_reverse W ⟨(D i).center, hP i⟩ ⟨(D j).center, hP j⟩
          change w ∈ (optPath W ⟨(D j).center, hP j⟩ ⟨(D i).center, hP i⟩).1.support
          rw [← hrev]; simpa [SimpleGraph.Walk.support_reverse] using hw
        exact ⟨⟨(j, i), hij.symm⟩, Sym2.eq_swap, hw_rev, by linarith⟩
    obtain ⟨h1, hs1, hw1', hd1⟩ := hpick i₁ j₁ h₁ hw1
    obtain ⟨h2, hs2, hw2', hd2⟩ := hpick i₂ j₂ h₂ hw2
    exact ⟨h1, h2, w, by rw [hs1, hs2], by rw [hs1, hs2]; exact hne, hw1', hw2', hd1, hd2⟩
  choose h1X h2X wX hX_eq hX_ne hX_w1 hX_w2 hX_d1 hX_d2 using hX_data
  -- Distance to split point along half-edge `h` for a vertex `w`
  let δ : HE → W.V → ℝ := fun h w ↦ halfLen h - M.dist (D h.1.1).center w.1
  -- Set of crossings incident to a half-edge `h : HE`
  let Xh : HE → Finset (Sym2 (Sym2 ι)) := fun h ↦
    X.attach.filter (fun x ↦ h1X x.1 x.2 = h ∨ h2X x.1 x.2 = h) |>.image Subtype.val
  have hmem_Xh : ∀ h x (hx : x ∈ X), x ∈ Xh h ↔ h1X x hx = h ∨ h2X x hx = h := by
    intro h x hx
    simp only [Xh, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and, Subtype.exists]
    constructor
    · rintro ⟨x', hx', hor, rfl⟩; exact hor
    · intro hor; exact ⟨x, hx, hor, rfl⟩
  have hXh_sub : ∀ h, Xh h ⊆ X := fun h x hx ↦ by
    rcases Finset.mem_image.mp hx with ⟨⟨x', hx'⟩, _, rfl⟩; exact hx'
  have hwX_on_h : ∀ h x (hx : x ∈ X), x ∈ Xh h →
      wX x hx ∈ (opt h.1.1 h.1.2).1.support ∧ M.dist (D h.1.1).center (wX x hx).1 ≤ halfLen h := by
    intro h x hx hxh
    rcases (hmem_Xh h x hx).mp hxh with rfl | rfl
    · exact ⟨hX_w1 x hx, hX_d1 x hx⟩
    · exact ⟨hX_w2 x hx, hX_d2 x hx⟩
  -- For each `x ∈ X`, define `f_h(x) = δ h (wX x)` (using a default `0` outside `X`)
  let δX : HE → Sym2 (Sym2 ι) → ℝ := fun h x ↦
    if hx : x ∈ X then δ h (wX x hx) else 0
  -- Label `λ_h(x) = #{y ∈ Xh h | δX h y ≤ δX h x}`
  let lam : HE → Sym2 (Sym2 ι) → ℕ := fun h x ↦
    (Xh h).filter (fun y ↦ δX h y ≤ δX h x) |>.card
  -- Disregard first `L := Nat.floor T` crossings per half-edge!
  let L : ℕ := Nat.floor T
  have hL_le : (L : ℝ) ≤ T := Nat.floor_le (le_of_lt hT_pos)
  have hT_lt_L1 : T < (L : ℝ) + 1 := Nat.lt_floor_add_one T
  choose Bad hBad_sub hBad_card hBad_lb using
    fun h : HE ↦ exists_small_prefix_finset (Xh h) (δX h) L
  let Xstar : Finset (Sym2 (Sym2 ι)) := X \ (Finset.univ.biUnion Bad)
  have hXstar_sub : Xstar ⊆ X := Finset.sdiff_subset
  -- Bound `|HE| = 2 * m`
  have hHE_card : Fintype.card HE = 2 * m := by
    have hsum := G.sum_degrees_eq_twice_card_edges
    have hcard_e : G.edgeFinset.card = m := by
      rw [← Set.ncard_coe_finset]; simp [m, SimpleGraph.coe_edgeFinset]
    rw [hcard_e] at hsum
    have hbij : Fintype.card HE = ∑ i : ι, G.degree i := by
      have h1 : Fintype.card HE =
          (Finset.univ.sigma fun i : ι ↦ G.neighborFinset i).card := by
        rw [← Finset.card_univ]
        refine Finset.card_bij (fun h _ ↦ ⟨h.1.1, h.1.2⟩) ?_ ?_ ?_
        · intro h _
          exact Finset.mem_sigma.mpr ⟨Finset.mem_univ _, (G.mem_neighborFinset _ _).mpr h.2⟩
        · intro ⟨⟨a, b⟩, _⟩ _ ⟨⟨c, d⟩, _⟩ _ heq
          cases heq; rfl
        · rintro ⟨i, j⟩ hij
          have hadj : G.Adj i j := (G.mem_neighborFinset _ _).mp (Finset.mem_sigma.mp hij).2
          exact ⟨⟨(i, j), hadj⟩, Finset.mem_univ _, rfl⟩
      rw [h1, Finset.card_sigma]
      exact Finset.sum_congr rfl fun i _ ↦ G.card_neighborFinset_eq_degree i
    rw [hbij, hsum]
  have hBad_union_card : (Finset.univ.biUnion Bad).card ≤ 2 * m * L := by
    calc (Finset.univ.biUnion Bad).card
        ≤ ∑ h : HE, (Bad h).card := Finset.card_biUnion_le
      _ ≤ ∑ _h : HE, L := Finset.sum_le_sum fun h _ ↦ hBad_card h
      _ = Fintype.card HE * L := by simp
      _ = 2 * m * L := by rw [hHE_card]
  have hXstar_lb : (X.card : ℝ) / 2 < (Xstar.card : ℝ) := by
    have h1 : X.card ≤ Xstar.card + (Finset.univ.biUnion Bad).card := by
      have := Finset.card_sdiff_add_card_inter X (Finset.univ.biUnion Bad)
      have hle : (X ∩ Finset.univ.biUnion Bad).card ≤ (Finset.univ.biUnion Bad).card :=
        Finset.card_le_card Finset.inter_subset_right
      dsimp only [Xstar]; omega
    have h2 : ((Finset.univ.biUnion Bad).card : ℝ) ≤ 2 * (m : ℝ) * T := by
      have hle_r : ((Finset.univ.biUnion Bad).card : ℝ) ≤ ((2 * m * L : ℕ) : ℝ) :=
        Nat.cast_le.mpr hBad_union_card
      push_cast at hle_r
      nlinarith
    have h1_r : (X.card : ℝ) ≤ (Xstar.card : ℝ) + ((Finset.univ.biUnion Bad).card : ℝ) := by
      exact_mod_cast h1
    linarith
  -- (3) Claim 1 double-counting: assign each `x ∈ Xstar` to `D_i` and count `y ∈ D_i`.
  -- For `x ∈ X`, pick the winning half-edge `winH x` and other half-edge `othH x`:
  -- If `δ (h2 x) (wX x) ≤ δ (h1 x) (wX x)`, assign `x` to `h1.1.1` (`winH = h1, othH = h2`),
  -- else assign `x` to `h2.1.1` (`winH = h2, othH = h1`).
  let winH : ∀ x ∈ X, HE := fun x hx ↦
    if δ (h2X x hx) (wX x hx) ≤ δ (h1X x hx) (wX x hx) then h1X x hx else h2X x hx
  let othH : ∀ x ∈ X, HE := fun x hx ↦
    if δ (h2X x hx) (wX x hx) ≤ δ (h1X x hx) (wX x hx) then h2X x hx else h1X x hx
  have hwin_oth : ∀ x (hx : x ∈ X),
      δ (othH x hx) (wX x hx) ≤ δ (winH x hx) (wX x hx) ∧
      x ∈ Xh (othH x hx) ∧
      x = s(s((winH x hx).1.1, (winH x hx).1.2), s((othH x hx).1.1, (othH x hx).1.2)) := by
    intro x hx; dsimp only [winH, othH]
    split_ifs with hcmp
    · exact ⟨hcmp, (hmem_Xh _ x hx).mpr (Or.inr rfl), hX_eq x hx⟩
    · push Not at hcmp
      exact ⟨le_of_lt hcmp, (hmem_Xh _ x hx).mpr (Or.inl rfl), (hX_eq x hx).trans Sym2.eq_swap⟩
  -- By Observation 1, for `x ∈ X` and `y ∈ Xh (othH x)` with `δX (othH x) y ≤ δX (othH x) x`,
  -- `wX y ∈ (D (winH x).1.1).carrier`.
  have hobs : ∀ x (hx : x ∈ X) (y : Sym2 (Sym2 ι)) (hy : y ∈ X),
      y ∈ Xh (othH x hx) → δX (othH x hx) y ≤ δX (othH x hx) x →
      (wX y hy).1 ∈ (D (winH x hx).1.1).carrier := by
    intro x hx y hy hyh hδ
    have hδ' : δ (othH x hx) (wX y hy) ≤ δ (othH x hx) (wX x hx) := by
      simpa only [δX, hx, hy, ↓reduceDIte] using hδ
    have hw_in := hwX_on_h (othH x hx) x hx (hwin_oth x hx).2.1
    have hy_in := hwX_on_h (othH x hx) y hy hyh
    have hord : M.dist (D (othH x hx).1.1).center (wX x hx).1 ≤
        M.dist (D (othH x hx).1.1).center (wX y hy).1 := by
      dsimp only [δ] at hδ'; linarith
    exact observation_1_halfEdge_disk D hP (hhalfLen_le (winH x hx)) hw_in.1 hy_in.1
      (hwin_oth x hx).1 hord hy_in.2
  -- For EVERY `x ∈ Xstar`, `L + 1 ≤ lam (othH x hx) x`!
  have hlam_star : ∀ x (hx : x ∈ Xstar), L + 1 ≤ lam (othH x (hXstar_sub hx)) x := by
    intro x hx
    have hxX := hXstar_sub hx
    have hx_not_bad : x ∉ Bad (othH x hxX) := fun hm ↦
      (Finset.mem_sdiff.mp hx).2 (Finset.mem_biUnion.mpr ⟨othH x hxX, Finset.mem_univ _, hm⟩)
    exact hBad_lb (othH x hxX) x (hwin_oth x hxX).2.1 hx_not_bad
  -- Count triples `(x, y)` with `x ∈ Xstar`, `y ∈ Xh (othH x)`, `δX (othH x) y ≤ δX (othH x) x`
  -- grouped by `i = (winH x).1.1`!
  have hK_disk : ∀ i : ι,
      ∑ x ∈ Xstar.attach.filter (fun x ↦ (winH x.1 (hXstar_sub x.2)).1.1 = i),
        lam (othH x.1 (hXstar_sub x.2)) x.1 ≤
      2 * G.degree i * (X.attach.filter (fun y ↦ (wX y.1 y.2).1 ∈ (D i).carrier)).card := by
    intro i
    let Xi := Xstar.attach.filter (fun x ↦ (winH x.1 (hXstar_sub x.2)).1.1 = i)
    let Yi := X.attach.filter (fun y ↦ (wX y.1 y.2).1 ∈ (D i).carrier)
    -- Rewrite LHS as sum over `(x, y) ∈ Xi ×ˢ Yi` of indicator `y ∈ (Xh (othH x)).filter (...)`
    have hlhs : ∑ x ∈ Xi, lam (othH x.1 (hXstar_sub x.2)) x.1 =
        ∑ x ∈ Xi, ∑ y ∈ Yi,
          if y.1 ∈ Xh (othH x.1 (hXstar_sub x.2)) ∧
             δX (othH x.1 (hXstar_sub x.2)) y.1 ≤ δX (othH x.1 (hXstar_sub x.2)) x.1
          then 1 else 0 := by
      refine Finset.sum_congr rfl fun x hx ↦ ?_
      have hi_eq : (winH x.1 (hXstar_sub x.2)).1.1 = i := (Finset.mem_filter.mp hx).2
      dsimp only [lam]
      rw [← Finset.card_filter]
      refine Finset.card_bij (fun y hy ↦ ⟨y, hXh_sub _ (Finset.mem_filter.mp hy).1⟩) ?_ ?_ ?_
      · intro y hy
        obtain ⟨hyh, hδ⟩ := Finset.mem_filter.mp hy
        have hyX := hXh_sub _ hyh
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, ?_⟩, hyh, hδ⟩
        rw [← hi_eq]; exact hobs x.1 (hXstar_sub x.2) y hyX hyh hδ
      · intro y₁ _ y₂ _ heq; exact congrArg Subtype.val heq
      · rintro ⟨y, hyX⟩ hy
        obtain ⟨_, hyh, hδ⟩ := Finset.mem_filter.mp hy
        exact ⟨y, Finset.mem_filter.mpr ⟨hyh, hδ⟩, rfl⟩
    rw [hlhs, Finset.sum_comm]
    -- For each `y ∈ Yi`, how many `x ∈ Xi` satisfy `y.1 ∈ Xh (othH x)`? At most `2 * G.degree i`:
    -- `(winH x).1.2 ∈ G.neighborFinset i` (`deg i` choices) and `othH x ∈ {h1X y, h2X y}` (2),
    -- and `x = s(s(i, j), s(oth.1.1, oth.1.2))` is uniquely determined.
    have hinner : ∀ y ∈ Yi,
        (∑ x ∈ Xi,
          if y.1 ∈ Xh (othH x.1 (hXstar_sub x.2)) ∧
             δX (othH x.1 (hXstar_sub x.2)) y.1 ≤ δX (othH x.1 (hXstar_sub x.2)) x.1
          then 1 else 0) ≤ 2 * G.degree i := by
      intro y _
      rw [← Finset.card_filter]
      let target : Finset (ι × Bool) := G.neighborFinset i ×ˢ {true, false}
      have hcard_tgt : target.card = 2 * G.degree i := by
        rw [Finset.card_product, G.card_neighborFinset_eq_degree,
          Finset.card_pair (by decide), mul_comm]
      rw [← hcard_tgt]
      refine Finset.card_le_card_of_injOn
        (fun x ↦
          if hx : x ∈ Xi then
            ((winH x.1 (hXstar_sub x.2)).1.2, decide (othH x.1 (hXstar_sub x.2) = h1X y.1 y.2))
          else (i, true)) ?_ ?_
      · intro x hx
        have hxXi : x ∈ Xi := (Finset.mem_filter.mp hx).1
        simp only [hxXi, ↓reduceDIte]
        refine Finset.mem_product.mpr ⟨(G.mem_neighborFinset _ _).mpr ?_, ?_⟩
        · have hi_eq : (winH x.1 (hXstar_sub x.2)).1.1 = i := (Finset.mem_filter.mp hxXi).2
          rw [← hi_eq]; exact (winH x.1 (hXstar_sub x.2)).2
        · cases decide (othH x.1 (hXstar_sub x.2) = h1X y.1 y.2) <;> simp
      · intro x₁ hx₁ x₂ hx₂ heq
        have hx1Xi : x₁ ∈ Xi := (Finset.mem_filter.mp hx₁).1
        have hx2Xi : x₂ ∈ Xi := (Finset.mem_filter.mp hx₂).1
        have hy1 : y.1 ∈ Xh (othH x₁.1 (hXstar_sub x₁.2)) := (Finset.mem_filter.mp hx₁).2.1
        have hy2 : y.1 ∈ Xh (othH x₂.1 (hXstar_sub x₂.2)) := (Finset.mem_filter.mp hx₂).2.1
        simp only [hx1Xi, hx2Xi, ↓reduceDIte, Prod.mk.injEq] at heq
        have hj_eq : (winH x₁.1 (hXstar_sub x₁.2)).1.2 = (winH x₂.1 (hXstar_sub x₂.2)).1.2 := heq.1
        have hi1 : (winH x₁.1 (hXstar_sub x₁.2)).1.1 = i := (Finset.mem_filter.mp hx1Xi).2
        have hi2 : (winH x₂.1 (hXstar_sub x₂.2)).1.1 = i := (Finset.mem_filter.mp hx2Xi).2
        have hoth_eq : othH x₁.1 (hXstar_sub x₁.2) = othH x₂.1 (hXstar_sub x₂.2) := by
          rcases (hmem_Xh _ y.1 y.2).mp hy1 with hA1 | hA1 <;>
            rcases (hmem_Xh _ y.1 y.2).mp hy2 with hA2 | hA2
          · exact hA1.symm.trans hA2
          · by_cases heq12 : h1X y.1 y.2 = h2X y.1 y.2
            · exact hA1.symm.trans (heq12.trans hA2)
            · have hdec := heq.2
              rw [← hA1, ← hA2] at hdec
              simp only [decide_true] at hdec
              exact (heq12 (of_decide_eq_true hdec.symm).symm).elim
          · by_cases heq12 : h1X y.1 y.2 = h2X y.1 y.2
            · exact hA1.symm.trans (heq12.symm.trans hA2)
            · have hdec := heq.2
              rw [← hA1, ← hA2] at hdec
              simp only [decide_true] at hdec
              exact (heq12 (of_decide_eq_true hdec).symm).elim
          · exact hA1.symm.trans hA2
        apply Subtype.ext
        rw [(hwin_oth x₁.1 (hXstar_sub x₁.2)).2.2, (hwin_oth x₂.1 (hXstar_sub x₂.2)).2.2,
          hi1, hi2, hj_eq, hoth_eq]
    calc (∑ y ∈ Yi, ∑ x ∈ Xi,
            if y.1 ∈ Xh (othH x.1 (hXstar_sub x.2)) ∧
               δX (othH x.1 (hXstar_sub x.2)) y.1 ≤ δX (othH x.1 (hXstar_sub x.2)) x.1
            then 1 else 0)
        ≤ ∑ _y ∈ Yi, (2 * G.degree i) := Finset.sum_le_sum hinner
      _ = 2 * G.degree i * Yi.card := by simp [mul_comm]
  -- Sum `hK_disk` over all `i : ι`!
  have hsum_K_nat :
      ∑ x ∈ Xstar.attach, lam (othH x.1 (hXstar_sub x.2)) x.1 ≤
        ∑ i : ι, 2 * G.degree i *
          (X.attach.filter (fun y ↦ (wX y.1 y.2).1 ∈ (D i).carrier)).card := by
    have hpart : ∑ x ∈ Xstar.attach, lam (othH x.1 (hXstar_sub x.2)) x.1 =
        ∑ i : ι, ∑ x ∈ Xstar.attach.filter (fun x ↦ (winH x.1 (hXstar_sub x.2)).1.1 = i),
          lam (othH x.1 (hXstar_sub x.2)) x.1 := by
      rw [← Finset.sum_fiberwise_of_maps_to
        (g := fun x : Xstar ↦ (winH x.1 (hXstar_sub x.2)).1.1) (fun _ _ ↦ Finset.mem_univ _)]
    rw [hpart]
    exact Finset.sum_le_sum fun i _ ↦ hK_disk i
  -- Compare LHS `≥ |Xstar| * (L + 1)` and RHS `≤ 2 * degBound * ∑_{y ∈ X} pointPly D (wX y)`!
  have hlhs_lb : Xstar.card * (L + 1) ≤
      ∑ x ∈ Xstar.attach, lam (othH x.1 (hXstar_sub x.2)) x.1 := by
    calc Xstar.card * (L + 1) = ∑ _x ∈ Xstar.attach, (L + 1) := by simp
      _ ≤ ∑ x ∈ Xstar.attach, lam (othH x.1 (hXstar_sub x.2)) x.1 :=
          Finset.sum_le_sum fun x _ ↦ hlam_star x.1 x.2
  have hK_total_eq :
      ∑ i : ι, (X.attach.filter (fun y ↦ (wX y.1 y.2).1 ∈ (D i).carrier)).card =
        ∑ y ∈ X.attach, pointPly D (wX y.1 y.2).1 := by
    have h1 : ∀ i : ι, (X.attach.filter (fun y ↦ (wX y.1 y.2).1 ∈ (D i).carrier)).card =
        ∑ y ∈ X.attach, if (wX y.1 y.2).1 ∈ (D i).carrier then 1 else 0 := fun _ ↦
      Finset.card_filter _ _
    simp_rw [h1]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [← Finset.card_filter]
    change _ = (disksAt D _).card
    congr 1; ext i; simp [mem_disksAt_iff]
  have hrhs_ub :
      (∑ i : ι, (2 * (G.degree i : ℝ)) *
        ((X.attach.filter (fun y ↦ (wX y.1 y.2).1 ∈ (D i).carrier)).card : ℝ)) ≤
      2 * degBound * ∑ y ∈ X.attach, (pointPly D (wX y.1 y.2).1 : ℝ) := by
    calc (∑ i : ι, (2 * (G.degree i : ℝ)) *
            ((X.attach.filter (fun y ↦ (wX y.1 y.2).1 ∈ (D i).carrier)).card : ℝ))
        ≤ ∑ i : ι, (2 * degBound) *
            ((X.attach.filter (fun y ↦ (wX y.1 y.2).1 ∈ (D i).carrier)).card : ℝ) := by
          refine Finset.sum_le_sum fun i _ ↦ ?_
          have hdi_eq : G.degree i =
              @SimpleGraph.degree _ (diskIntersectionGraph D) i (Fintype.ofFinite _) := by
            unfold SimpleGraph.degree; congr 1; ext j
            simp only [G, SimpleGraph.mem_neighborFinset]
          have hdi : (G.degree i : ℝ) ≤ degBound := by
            rw [hdi_eq]; exact hdeg i
          exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
      _ = 2 * degBound *
            ∑ i : ι, ((X.attach.filter (fun y ↦ (wX y.1 y.2).1 ∈ (D i).carrier)).card : ℝ) := by
          rw [← Finset.mul_sum]
      _ = 2 * degBound * ∑ y ∈ X.attach, (pointPly D (wX y.1 y.2).1 : ℝ) := by
          congr 1; exact_mod_cast hK_total_eq
  have hmid_real : (Xstar.card : ℝ) * ((L : ℝ) + 1) ≤
      2 * degBound * ∑ y ∈ X.attach, (pointPly D (wX y.1 y.2).1 : ℝ) := by
    have h1 : ((Xstar.card * (L + 1) : ℕ) : ℝ) ≤
        ((∑ i : ι, 2 * G.degree i *
          (X.attach.filter (fun y ↦ (wX y.1 y.2).1 ∈ (D i).carrier)).card : ℕ) : ℝ) :=
      Nat.cast_le.mpr (hlhs_lb.trans hsum_K_nat)
    push_cast at h1
    exact h1.trans hrhs_ub
  -- Meanwhile every point `wX y` has `pointPly D (wX y) < plyBound`!
  have hX_pos_r : (0 : ℝ) < (X.card : ℝ) := by
    have hm_pos_r : (0 : ℝ) < (m : ℝ) := by
      have : (0 : ℝ) < 16 * N_bound * Real.sqrt T := by positivity
      linarith
    have : (0 : ℝ) < 4 * (m : ℝ) * T := by positivity
    linarith
  have hply_sum_lt : ∑ y ∈ X.attach, (pointPly D (wX y.1 y.2).1 : ℝ) < (X.card : ℝ) * plyBound := by
    have hX_ne : X.attach.Nonempty := by
      have hpos : 0 < X.card := Nat.cast_pos.mp hX_pos_r
      obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
      exact ⟨⟨x, hx⟩, Finset.mem_attach _ _⟩
    have hlt := Finset.sum_lt_sum_of_nonempty hX_ne fun y _ ↦
      (diskPly_lt_iff_of_pos D hply_pos).mp hply (wX y.1 y.2).1
    simpa [Finset.sum_const, smul_eq_mul] using hlt
  have h1 : (X.card : ℝ) / 2 * T < (Xstar.card : ℝ) * ((L : ℝ) + 1) := by
    have hXstar_pos : (0 : ℝ) < (Xstar.card : ℝ) := by linarith
    have hA : (X.card : ℝ) / 2 * T < (Xstar.card : ℝ) * T :=
      mul_lt_mul_of_pos_right hXstar_lb hT_pos
    have hB : (Xstar.card : ℝ) * T < (Xstar.card : ℝ) * ((L : ℝ) + 1) :=
      mul_lt_mul_of_pos_left hT_lt_L1 hXstar_pos
    linarith
  have h2 : (X.card : ℝ) / 2 * T = 2 * degBound * ((X.card : ℝ) * plyBound) := by
    dsimp [T]; ring
  nlinarith

/-! ### 3. Lemma 2.2 and Lemma 2.4 -/

/-- **Lemma 2.2**: Let `D₁` be a collection of at most `n` geodesic disks
in a well-behaved shortest-path metric `M` such that `diskPly D₁ < (1 / 4) * n^α` (with `1 ≤ n`
and `0 ≤ α`). Then `|E₁| ≤ √(4 / c) * n^{(3 + α) / 2}` (where `c = crossingConst = 1 / 64`). -/
theorem lemma_2_2_subquadratic {F : Set Plane} {M : ShortestPathMetric F}
    (hM : IsWellBehavedMetric M) {ι : Type*} [Fintype ι]
    (D : ι → GeodesicDisk M) {n α : ℝ} (hn : 1 ≤ n) (hcard : (Fintype.card ι : ℝ) ≤ n)
    (hα : 0 ≤ α) (hply : (diskPly D : ℝ) < (1 / 4) * n ^ α) :
    ((diskIntersectionGraph D).edgeSet.ncard : ℝ) ≤
      Real.sqrt (4 / crossingConst) * n ^ ((3 + α) / 2) := by
  classical
  let P : Finset F := Finset.univ.image (fun i : ι ↦ (D i).center)
  have hP : ∀ i : ι, (D i).center ∈ P := fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨W⟩ := hM P
  have hn_pos : 0 < n := by linarith
  have hna_ge1 : 1 ≤ n ^ α := Real.one_le_rpow hn hα
  have hply_pos : 0 < (1 / 4) * n ^ α := by positivity
  have hT_eq : 4 * ((1 / 4) * n ^ α) * n = n ^ (1 + α) := by
    rw [Real.rpow_add hn_pos, Real.rpow_one]; ring
  have hT_ge1 : 1 ≤ 4 * ((1 / 4) * n ^ α) * n := by
    rw [hT_eq]; exact Real.one_le_rpow hn (by linarith)
  have hdeg : ∀ i : ι, ((@SimpleGraph.degree _ (diskIntersectionGraph D) i
      (Fintype.ofFinite _)) : ℝ) ≤ n := fun i ↦ by
    have h1 : (@SimpleGraph.degree _ (diskIntersectionGraph D) i (Fintype.ofFinite _)) ≤
        Fintype.card ι := by
      unfold SimpleGraph.degree
      exact (Finset.card_le_univ _).trans_eq Finset.card_univ
    exact (Nat.cast_le.mpr h1).trans hcard
  have hbound := diskIntersectionGraph_edge_bound_of_ply_and_maxDeg D P hP W
    hn_pos hcard hply_pos hply hn_pos hdeg hT_ge1
  have hrhs_eq : n * Real.sqrt (4 * ((1 / 4) * n ^ α) * n) = n ^ ((3 + α) / 2) := by
    rw [hT_eq, Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hn_pos)]
    conv_lhs => arg 1; rw [← Real.rpow_one n]
    rw [← Real.rpow_add hn_pos]
    congr 1; ring
  calc ((diskIntersectionGraph D).edgeSet.ncard : ℝ)
      ≤ Real.sqrt (4 / crossingConst) * n * Real.sqrt (4 * ((1 / 4) * n ^ α) * n) := hbound
    _ = Real.sqrt (4 / crossingConst) * (n * Real.sqrt (4 * ((1 / 4) * n ^ α) * n)) := by ring
    _ = Real.sqrt (4 / crossingConst) * n ^ ((3 + α) / 2) := by rw [hrhs_eq]

/-- **Lemma 2.4**: Let `D₂` be a collection of at most `n` geodesic
disks in a well-behaved shortest-path metric `M` such that `diskPly D₂ < (1 / 4) * n^α` and every
vertex of `diskIntersectionGraph D₂` has degree `≤ n^β` (with `1 ≤ n`, `0 ≤ α`, `0 ≤ β`).
Then `|E₂| ≤ √(4 / c) * n^{1 + (α + β) / 2}` (where `c = crossingConst = 1 / 64`). -/
theorem lemma_2_4_subquadratic_better {F : Set Plane} {M : ShortestPathMetric F}
    (hM : IsWellBehavedMetric M) {ι : Type*} [Fintype ι]
    (D : ι → GeodesicDisk M) {n α β : ℝ} (hn : 1 ≤ n) (hcard : (Fintype.card ι : ℝ) ≤ n)
    (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hply : (diskPly D : ℝ) < (1 / 4) * n ^ α)
    (hdeg : ∀ i : ι, ((@SimpleGraph.degree _ (diskIntersectionGraph D) i
      (Fintype.ofFinite _)) : ℝ) ≤ n ^ β) :
    ((diskIntersectionGraph D).edgeSet.ncard : ℝ) ≤
      Real.sqrt (4 / crossingConst) * n ^ (1 + (α + β) / 2) := by
  classical
  let P : Finset F := Finset.univ.image (fun i : ι ↦ (D i).center)
  have hP : ∀ i : ι, (D i).center ∈ P := fun i ↦ Finset.mem_image_of_mem _ (Finset.mem_univ i)
  obtain ⟨W⟩ := hM P
  have hn_pos : 0 < n := by linarith
  have hply_pos : 0 < (1 / 4) * n ^ α := by positivity
  have hdeg_pos : 0 < n ^ β := Real.rpow_pos_of_pos hn_pos β
  have hT_eq : 4 * ((1 / 4) * n ^ α) * n ^ β = n ^ (α + β) := by
    rw [Real.rpow_add hn_pos]; ring
  have hT_ge1 : 1 ≤ 4 * ((1 / 4) * n ^ α) * n ^ β := by
    rw [hT_eq]; exact Real.one_le_rpow hn (by linarith)
  have hbound := diskIntersectionGraph_edge_bound_of_ply_and_maxDeg D P hP W
    hn_pos hcard hply_pos hply hdeg_pos hdeg hT_ge1
  have hrhs_eq : n * Real.sqrt (4 * ((1 / 4) * n ^ α) * n ^ β) = n ^ (1 + (α + β) / 2) := by
    rw [hT_eq, Real.sqrt_eq_rpow, ← Real.rpow_mul (le_of_lt hn_pos)]
    conv_lhs => arg 1; rw [← Real.rpow_one n]
    rw [← Real.rpow_add hn_pos]
    congr 1; ring
  calc ((diskIntersectionGraph D).edgeSet.ncard : ℝ)
      ≤ Real.sqrt (4 / crossingConst) * n * Real.sqrt (4 * ((1 / 4) * n ^ α) * n ^ β) := hbound
    _ = Real.sqrt (4 / crossingConst) * (n * Real.sqrt (4 * ((1 / 4) * n ^ α) * n ^ β)) := by ring
    _ = Real.sqrt (4 / crossingConst) * n ^ (1 + (α + β) / 2) := by rw [hrhs_eq]

end EdgeBound

end

end Papers.arxiv_2403_04905
