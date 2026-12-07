module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhifei Yan, "The chromatic number of very
   dense random graphs", arXiv:2405.13914 (v1), https://arxiv.org/abs/2405.13914v1. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2405_13914.RucinskiCLT

/-!
# Sufficiency Direction and Equivalence of Ruciński's Subgraph Central Limit Theorem

This module proves the sufficiency direction of Ruciński's 1988 subgraph central limit theorem
(`rucinski_clt_sufficiency`) via joint cumulant bounds, connected cluster-tree scaling
induction, and the Fréchet–Shohat cumulant central limit theorem, and combines it with
`rucinski_clt_necessity` (`RucinskiCLT`) to obtain the full `↔` characterization
(`tendstoInDistribution_copyCount_iff`) and its triangle specialization
(`tendstoInDistribution_triangleCount_iff`).

## Main declarations

- `Papers.«arxiv-2405.13914».abs_jointCumulant_centered_subgraphInd_le`: joint cumulant bound for
  centered topological subgraph indicators under `G(V, p)`.
- `Papers.«arxiv-2405.13914».rucinski_clt_sufficiency`: if `n * p(n) ^ H.maximalDensity → ∞`
  and `n ^ 2 * (1 - p(n)) → ∞` for `H ≠ ⊥`, then standardized `copyCount H` converges in
  distribution to `gaussianReal 0 1`.
- `Papers.«arxiv-2405.13914».tendstoInDistribution_copyCount_iff`: Ruciński's subgraph central
  limit theorem (`↔`) for arbitrary graphs `H` with `H ≠ ⊥`.
- `Papers.«arxiv-2405.13914».tendstoInDistribution_triangleCount_iff`: specialization to
  `G.triangleCount`.

## Source correspondence

Corresponds to Section 5 (Theorem 5.1 `\label{lem:Rucinski}`, Corollary 5.2 `\label{cor:xnormal}`)
of `arXiv:2405.13914v2`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2405_13914

open Asymptotics Filter MeasureTheory ProbabilityTheory Real SimpleGraph
open scoped ENNReal Finset NNReal ProbabilityTheory SimpleGraph Topology

/-! ### 1. Joint Cumulants of Edge-Connected Subgraph Tuples -/

private lemma ncard_edgeSet_and_verts_topCopy' {V W : Type*} {H : SimpleGraph W}
    (G' : TopCopy V H) :
    G'.1.spanningCoe.edgeSet.ncard = H.edgeSet.ncard ∧
      G'.1.verts.ncard = Nat.card W := by
  obtain ⟨e⟩ := G'.2
  refine ⟨?_, ?_⟩
  · rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
    have h1 : Nat.card G'.1.spanningCoe.edgeSet = Nat.card G'.1.coe.edgeSet := by
      refine Nat.card_congr
        { toFun := fun x ↦ ⟨Sym2.pmap (fun u hu ↦ (⟨u, hu⟩ : G'.1.verts)) x.1
              (by
                obtain ⟨e_val, he_val⟩ := x
                induction e_val using Sym2.ind with | _ a b =>
                have hab : G'.1.Adj a b := G'.1.spanningCoe.mem_edgeSet.mp he_val
                intro z hz
                rcases Sym2.mem_iff.mp hz with rfl | rfl
                · exact G'.1.edge_vert hab
                · exact G'.1.edge_vert hab.symm),
            by
              obtain ⟨e_val, he_val⟩ := x
              induction e_val using Sym2.ind with | _ a b =>
              exact he_val⟩
          invFun := fun y ↦ ⟨Sym2.map Subtype.val y.1, by
              obtain ⟨e_val, he_val⟩ := y
              induction e_val using Sym2.ind with | _ a b =>
              exact he_val⟩
          left_inv := fun x ↦ Subtype.ext <| by
            obtain ⟨e_val, _⟩ := x
            induction e_val using Sym2.ind with | _ a b => rfl
          right_inv := fun y ↦ Subtype.ext <| by
            obtain ⟨e_val, _⟩ := y
            induction e_val using Sym2.ind with | _ a b => rfl }
    exact h1.trans (Nat.card_congr e.symm.mapEdgeSet)
  · rw [← Nat.card_coe_set_eq]
    exact Nat.card_congr e.toEquiv.symm

private lemma edgeSet_biSup_eq {α V : Type*} (s : Finset α) (G : α → SimpleGraph V) :
    (⨆ i ∈ s, G i).edgeSet = ⋃ i ∈ s, (G i).edgeSet := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have hsup : (⨆ i ∈ insert a t, G i) = G a ⊔ (⨆ i ∈ t, G i) := Finset.iSup_insert a t G
    have hunion : (⋃ i ∈ insert a t, (G i).edgeSet) =
        (G a).edgeSet ∪ (⋃ i ∈ t, (G i).edgeSet) := by ext e; simp
    rw [hsup, SimpleGraph.edgeSet_sup, ih, hunion]

private lemma finset_prod_sub_eq {α : Type*} [DecidableEq α] (K : Finset α) (a b : α → ℝ) :
    (∏ i ∈ K, (a i - b i)) =
      ∑ A ∈ K.powerset, ((-1 : ℝ) ^ #(K \ A) * ∏ i ∈ K \ A, b i) * ∏ i ∈ A, a i := by
  induction K using Finset.induction with
  | empty => simp
  | insert x s hxs ih =>
    have hdisj_ps : Disjoint s.powerset (s.powerset.image (insert x)) :=
      Finset.disjoint_left.mpr fun A hA himg ↦ by
        obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp himg
        exact hxs (Finset.mem_powerset.mp hA (Finset.mem_insert_self x B))
    have hinj_ins : ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, insert x A = insert x B → A = B := by
      intro A hA B hB h
      have hxA : x ∉ A := fun hx ↦ hxs (Finset.mem_powerset.mp hA hx)
      have hxB : x ∉ B := fun hx ↦ hxs (Finset.mem_powerset.mp hB hx)
      have he := congrArg (fun T : Finset α ↦ T.erase x) h
      rwa [Finset.erase_insert hxA, Finset.erase_insert hxB] at he
    rw [Finset.prod_insert hxs, ih, sub_mul, Finset.mul_sum, Finset.mul_sum,
      Finset.powerset_insert, Finset.sum_union hdisj_ps, Finset.sum_image hinj_ins]
    rw [add_comm, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hxA : x ∉ A := fun hx ↦ hxs (Finset.mem_powerset.mp hA hx)
      have hsdiff : insert x s \ insert x A = s \ A := by
        ext z; simp only [Finset.mem_sdiff, Finset.mem_insert]
        constructor
        · rintro ⟨hz | hz, hna⟩
          · exfalso; exact hna (Or.inl hz)
          · exact ⟨hz, fun hA' ↦ hna (Or.inr hA')⟩
        · rintro ⟨hz, hna⟩
          exact ⟨Or.inr hz, fun h ↦ h.elim (fun hzx ↦ hxs (hzx ▸ hz)) hna⟩
      rw [hsdiff, Finset.prod_insert hxA]
      ring
    · refine Finset.sum_congr rfl fun A hA ↦ ?_
      have hxA : x ∉ A := fun hx ↦ hxs (Finset.mem_powerset.mp hA hx)
      have hsdiff : insert x s \ A = insert x (s \ A) := Finset.insert_sdiff_of_notMem s hxA
      have hx_sdiff : x ∉ s \ A := fun h ↦ hxs (Finset.mem_sdiff.mp h).1
      rw [hsdiff, Finset.card_insert_of_notMem hx_sdiff, pow_succ,
        Finset.prod_insert hx_sdiff]
      ring

private def edgeDepGraph {V : Type*} {r : ℕ} (u : Fin r → (⊤ : SimpleGraph V).Subgraph) :
    SimpleGraph (Fin r) where
  Adj i j := i ≠ j ∧ ¬ Disjoint (u i).spanningCoe.edgeSet (u j).spanningCoe.edgeSet
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, fun hd ↦ h.2 hd.symm⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma jointCumulant_centered_subgraphInd_eq_zero_of_not_connected
    {V : Type*} [Finite V] {r : ℕ} (hr : 1 ≤ r) (p : unitInterval)
    (u : Fin r → (⊤ : SimpleGraph V).Subgraph)
    (hconn : ¬ (edgeDepGraph u).Connected) :
    jointCumulant (Finset.univ : Finset (Fin r))
      (fun i (G : SimpleGraph V) ↦
        subgraphInd (u i) G - ∫ G', subgraphInd (u i) G' ∂G(V, p)) G(V, p) = 0 := by
  classical
  let i₀ : Fin r := ⟨0, hr⟩
  have : Nonempty (Fin r) := ⟨i₀⟩
  let M : Finset (Fin r) := Finset.univ.filter (fun j : Fin r ↦ (edgeDepGraph u).Reachable i₀ j)
  let N : Finset (Fin r) := Finset.univ \ M
  have hM_ne : M.Nonempty := ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, Reachable.refl i₀⟩⟩
  have hN_ne : N.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
    refine hconn ⟨fun i j ↦ ?_⟩
    have hi : (edgeDepGraph u).Reachable i₀ i := (Finset.mem_filter.mp (hemp (Finset.mem_univ i))).2
    have hj : (edgeDepGraph u).Reachable i₀ j := (Finset.mem_filter.mp (hemp (Finset.mem_univ j))).2
    exact hi.symm.trans hj
  have hMN_disj : Disjoint M N := disjoint_sdiff_self_right
  have hMN_union : M ∪ N = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ M)
  have hedge_disj : ∀ i ∈ M, ∀ j ∈ N,
      Disjoint (u i).spanningCoe.edgeSet (u j).spanningCoe.edgeSet := by
    intro i hi j hj
    have hreach_i := (Finset.mem_filter.mp hi).2
    have hnreach_j : ¬ (edgeDepGraph u).Reachable i₀ j := fun hrj ↦
      (Finset.mem_sdiff.mp hj).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hrj⟩)
    have hne_ij : i ≠ j := fun h ↦ hnreach_j (h ▸ hreach_i)
    by_contra hndisj
    have hadj : (edgeDepGraph u).Adj i j := ⟨hne_ij, hndisj⟩
    exact hnreach_j (hreach_i.trans hadj.reachable)
  rw [jointCumulant_def]
  refine setCumulant_eq_zero_of_mul_disjoint hMN_disj hM_ne hN_ne hMN_union ?_
  intro I hI J hJ
  rw [jointMomentSetFun_def, jointMomentSetFun_def, jointMomentSetFun_def]
  have hprod_IJ : ∀ G : SimpleGraph V,
      (∏ i ∈ I ∪ J, (subgraphInd (u i) G - ∫ G', subgraphInd (u i) G' ∂G(V, p))) =
        (∏ i ∈ I, (subgraphInd (u i) G - ∫ G', subgraphInd (u i) G' ∂G(V, p))) *
          (∏ i ∈ J, (subgraphInd (u i) G - ∫ G', subgraphInd (u i) G' ∂G(V, p))) :=
    fun G ↦ Finset.prod_union (hMN_disj.mono hI hJ)
  simp_rw [hprod_IJ]
  let m (i : Fin r) : ℝ := ∫ G', subgraphInd (u i) G' ∂G(V, p)
  have hexp_IJ : ∀ G : SimpleGraph V,
      (∏ i ∈ I, (subgraphInd (u i) G - m i)) * (∏ i ∈ J, (subgraphInd (u i) G - m i)) =
        ∑ A ∈ I.powerset, ∑ B ∈ J.powerset,
          (((-1 : ℝ) ^ #(I \ A) * ∏ i ∈ I \ A, m i) * ∏ i ∈ A, subgraphInd (u i) G) *
          (((-1 : ℝ) ^ #(J \ B) * ∏ i ∈ J \ B, m i) * ∏ i ∈ B, subgraphInd (u i) G) := by
    intro G
    rw [finset_prod_sub_eq I (fun i ↦ subgraphInd (u i) G) m,
      finset_prod_sub_eq J (fun i ↦ subgraphInd (u i) G) m, Finset.sum_mul_sum]
  change (∫ G, (∏ i ∈ I, (subgraphInd (u i) G - m i)) *
      (∏ i ∈ J, (subgraphInd (u i) G - m i)) ∂G(V, p)) =
    (∫ G, ∏ i ∈ I, (subgraphInd (u i) G - m i) ∂G(V, p)) *
      (∫ G, ∏ i ∈ J, (subgraphInd (u i) G - m i) ∂G(V, p))
  simp_rw [hexp_IJ, finset_prod_sub_eq I _ m, finset_prod_sub_eq J _ m]
  rw [integral_finsetSum I.powerset fun _ _ ↦ Integrable.of_finite]
  simp_rw [integral_finsetSum J.powerset fun _ _ ↦ Integrable.of_finite]
  rw [integral_finsetSum I.powerset fun _ _ ↦ Integrable.of_finite, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun A hA ↦ Finset.sum_congr rfl fun B hB ↦ ?_
  have hAB_M : A ⊆ M := (Finset.mem_powerset.mp hA).trans hI
  have hAB_N : B ⊆ N := (Finset.mem_powerset.mp hB).trans hJ
  have hdisj_AB : Disjoint (⨆ i ∈ A, (u i).spanningCoe).edgeSet
      (⨆ j ∈ B, (u j).spanningCoe).edgeSet := by
    rw [edgeSet_biSup_eq, edgeSet_biSup_eq, Set.disjoint_iUnion_left]
    intro i; rw [Set.disjoint_iUnion_left]; intro hi
    rw [Set.disjoint_iUnion_right]; intro j; rw [Set.disjoint_iUnion_right]; intro hj
    exact hedge_disj i (hAB_M hi) j (hAB_N hj)
  have hfact : ∫ G, (∏ i ∈ A, subgraphInd (u i) G) * (∏ j ∈ B, subgraphInd (u j) G) ∂G(V, p) =
      (∫ G, ∏ i ∈ A, subgraphInd (u i) G ∂G(V, p)) *
        (∫ G, ∏ j ∈ B, subgraphInd (u j) G ∂G(V, p)) := by
    have hprod_AB : ∀ G : SimpleGraph V,
        (∏ i ∈ A, subgraphInd (u i) G) * (∏ j ∈ B, subgraphInd (u j) G) =
          ∏ i ∈ A ∪ B, subgraphInd (u i) G :=
      fun G ↦ (Finset.prod_union (hMN_disj.mono hAB_M hAB_N)).symm
    simp_rw [hprod_AB]
    rw [integral_prod_subgraphInd_binomialRandom, integral_prod_subgraphInd_binomialRandom,
      integral_prod_subgraphInd_binomialRandom, ← pow_add, Finset.iSup_union,
      SimpleGraph.edgeSet_sup, Set.ncard_union_eq hdisj_AB (Set.toFinite _) (Set.toFinite _)]
  have hint_const : ∀ G : SimpleGraph V,
      (((-1 : ℝ) ^ #(I \ A) * ∏ i ∈ I \ A, m i) * ∏ i ∈ A, subgraphInd (u i) G) *
        (((-1 : ℝ) ^ #(J \ B) * ∏ i ∈ J \ B, m i) * ∏ i ∈ B, subgraphInd (u i) G) =
      (((-1 : ℝ) ^ #(I \ A) * ∏ i ∈ I \ A, m i) * ((-1 : ℝ) ^ #(J \ B) * ∏ i ∈ J \ B, m i)) *
        ((∏ i ∈ A, subgraphInd (u i) G) * (∏ i ∈ B, subgraphInd (u i) G)) := fun _ ↦ by ring
  simp_rw [hint_const]
  rw [integral_const_mul, integral_const_mul, integral_const_mul, hfact]
  ring

private lemma sum_powerset_neg_one_pow_sdiff_eq_zero {α : Type*} [DecidableEq α]
    {I : Finset α} (hI : I.Nonempty) :
    (∑ A ∈ I.powerset, (-1 : ℝ) ^ #(I \ A)) = 0 := by
  obtain ⟨x₀, hx₀⟩ := hI
  have hprod := finset_prod_sub_eq I (fun _ ↦ (1 : ℝ)) (fun _ ↦ (1 : ℝ))
  simp only [sub_self, Finset.prod_const_one, mul_one] at hprod
  rw [Finset.prod_eq_zero hx₀ rfl] at hprod
  exact hprod.symm

private lemma ncard_biUnion_le_sum {α β : Type*}
    (s : Finset α) (E : α → Set β) :
    (⋃ i ∈ s, E i).ncard ≤ ∑ i ∈ s, (E i).ncard := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a t hat ih =>
    have hunion : (⋃ i ∈ insert a t, E i) = E a ∪ (⋃ i ∈ t, E i) := by ext x; simp
    rw [hunion, Finset.sum_insert hat]
    exact (Set.ncard_union_le (E a) (⋃ i ∈ t, E i)).trans (Nat.add_le_add_left ih _)

private lemma finset_prod_pow_eq_pow_sum {α : Type*} (s : Finset α) (a : ℝ) (f : α → ℕ) :
    (∏ i ∈ s, a ^ f i) = a ^ (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x t hxt ih => rw [Finset.prod_insert hxt, Finset.sum_insert hxt, ih, pow_add]

private lemma finset_prod_le_prod_real {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    (∏ i ∈ s, f i) ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.prod_insert hxt, Finset.prod_insert hxt]
    have hft : ∀ i ∈ t, 0 ≤ f i := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hfgt : ∀ i ∈ t, f i ≤ g i := fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)
    have hgx : 0 ≤ g x := (hf x (Finset.mem_insert_self x t)).trans
      (hfg x (Finset.mem_insert_self x t))
    exact mul_le_mul (hfg x (Finset.mem_insert_self x t)) (ih hft hfgt)
      (Finset.prod_nonneg hft) hgx

private lemma abs_integral_prod_centered_subgraphInd_le
    {V W : Type*} [Finite V] {H : SimpleGraph W} {r : ℕ}
    (p : unitInterval) (u : Fin r → TopCopy V H) {I : Finset (Fin r)} (hI : I.Nonempty) :
    let Y (i : Fin r) (G : SimpleGraph V) :=
      subgraphInd (u i).1 G - ∫ G', subgraphInd (u i).1 G' ∂G(V, p)
    let EI := (⨆ i ∈ I, (u i).1.spanningCoe).edgeSet.ncard
    |∫ G, ∏ i ∈ I, Y i G ∂G(V, p)| ≤ (2 : ℝ) ^ #I * (p : ℝ) ^ EI ∧
      |∫ G, ∏ i ∈ I, Y i G ∂G(V, p)| ≤
        (2 : ℝ) ^ #I * ((#I * H.edgeSet.ncard : ℕ) : ℝ) * (p : ℝ) ^ EI * (1 - (p : ℝ)) := by
  classical
  intro Y EI
  let eH := H.edgeSet.ncard
  have hm_eq : ∀ i : Fin r, ∫ G', subgraphInd (u i).1 G' ∂G(V, p) = (p : ℝ) ^ eH := by
    intro i
    have h1 := integral_prod_subgraphInd_binomialRandom (V := V) p ({i} : Finset (Fin r))
      (fun j ↦ (u j).1)
    have hprod_one : ∀ G : SimpleGraph V,
        (∏ j ∈ ({i} : Finset (Fin r)), subgraphInd (u j).1 G) = subgraphInd (u i).1 G :=
      fun G ↦ Finset.prod_singleton (fun j ↦ subgraphInd (u j).1 G) i
    simp_rw [hprod_one, Finset.iSup_singleton] at h1
    rw [h1, (ncard_edgeSet_and_verts_topCopy' (u i)).1]
  have hexp_int : ∫ G, ∏ i ∈ I, Y i G ∂G(V, p) =
      ∑ A ∈ I.powerset, (-1 : ℝ) ^ #(I \ A) *
        (p : ℝ) ^ ((⨆ i ∈ A, (u i).1.spanningCoe).edgeSet.ncard + #(I \ A) * eH) := by
    simp_rw [Y, finset_prod_sub_eq I]
    rw [integral_finsetSum I.powerset fun _ _ ↦ Integrable.of_finite]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [integral_const_mul, integral_prod_subgraphInd_binomialRandom]
    have hprod_m : (∏ i ∈ I \ A, ∫ G', subgraphInd (u i).1 G' ∂G(V, p)) =
        (p : ℝ) ^ (#(I \ A) * eH) := by
      rw [Finset.prod_congr rfl fun i _ ↦ hm_eq i, Finset.prod_const, ← pow_mul, mul_comm]
    rw [hprod_m, mul_assoc, ← pow_add, add_comm]
  have hexp_bounds : ∀ A ∈ I.powerset,
      EI ≤ (⨆ i ∈ A, (u i).1.spanningCoe).edgeSet.ncard + #(I \ A) * eH ∧
        (⨆ i ∈ A, (u i).1.spanningCoe).edgeSet.ncard + #(I \ A) * eH ≤ #I * eH := by
    intro A hA
    have hAI : A ⊆ I := Finset.mem_powerset.mp hA
    refine ⟨?_, ?_⟩
    · have hsub : (⨆ i ∈ I, (u i).1.spanningCoe).edgeSet ⊆
          (⨆ i ∈ A, (u i).1.spanningCoe).edgeSet ∪
            ⋃ i ∈ I \ A, (u i).1.spanningCoe.edgeSet := by
        rw [edgeSet_biSup_eq, edgeSet_biSup_eq]
        intro e he
        simp only [Set.mem_iUnion, Set.mem_union, Finset.mem_sdiff] at he ⊢
        obtain ⟨i, hi, hei⟩ := he
        by_cases hiA : i ∈ A
        · exact Or.inl ⟨i, hiA, hei⟩
        · exact Or.inr ⟨i, ⟨hi, hiA⟩, hei⟩
      have h1 := Set.ncard_le_ncard hsub (Set.toFinite _)
      have h2 := Set.ncard_union_le (⨆ i ∈ A, (u i).1.spanningCoe).edgeSet
        (⋃ i ∈ I \ A, (u i).1.spanningCoe.edgeSet)
      have h3 := ncard_biUnion_le_sum (I \ A) (fun i ↦ (u i).1.spanningCoe.edgeSet)
      have h4 : (∑ i ∈ I \ A, (u i).1.spanningCoe.edgeSet.ncard) = #(I \ A) * eH := by
        rw [Finset.sum_congr rfl fun i _ ↦ (ncard_edgeSet_and_verts_topCopy' (u i)).1,
          Finset.sum_const, smul_eq_mul]
      exact h1.trans (h2.trans (Nat.add_le_add_left (h3.trans_eq h4) _))
    · have hA_ub : (⨆ i ∈ A, (u i).1.spanningCoe).edgeSet.ncard ≤ #A * eH := by
        rw [edgeSet_biSup_eq]
        have h1 := ncard_biUnion_le_sum A (fun i ↦ (u i).1.spanningCoe.edgeSet)
        have h2 : (∑ i ∈ A, (u i).1.spanningCoe.edgeSet.ncard) = #A * eH := by
          rw [Finset.sum_congr rfl fun i _ ↦ (ncard_edgeSet_and_verts_topCopy' (u i)).1,
            Finset.sum_const, smul_eq_mul]
        exact h1.trans_eq h2
      have hcard_split : #A + #(I \ A) = #I := by
        have hs := Finset.card_sdiff_add_card_eq_card hAI; omega
      calc (⨆ i ∈ A, (u i).1.spanningCoe).edgeSet.ncard + #(I \ A) * eH
          ≤ #A * eH + #(I \ A) * eH := Nat.add_le_add_right hA_ub _
        _ = (#A + #(I \ A)) * eH := (Nat.add_mul _ _ _).symm
        _ = #I * eH := by rw [hcard_split]
  let d (A : Finset (Fin r)) : ℕ :=
    ((⨆ i ∈ A, (u i).1.spanningCoe).edgeSet.ncard + #(I \ A) * eH) - EI
  have hfactor : ∫ G, ∏ i ∈ I, Y i G ∂G(V, p) =
      (p : ℝ) ^ EI * ∑ A ∈ I.powerset, (-1 : ℝ) ^ #(I \ A) * (p : ℝ) ^ d A := by
    rw [hexp_int, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hle := (hexp_bounds A hA).1
    have hpow : (p : ℝ) ^ ((⨆ i ∈ A, (u i).1.spanningCoe).edgeSet.ncard + #(I \ A) * eH) =
        (p : ℝ) ^ EI * (p : ℝ) ^ d A := by
      rw [← pow_add]; congr 1; dsimp only [d]; omega
    rw [hpow]; ring
  refine ⟨?_, ?_⟩
  · rw [hfactor, abs_mul, abs_of_nonneg (pow_nonneg p.2.1 EI), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg p.2.1 EI)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc (∑ A ∈ I.powerset, |(-1 : ℝ) ^ #(I \ A) * (p : ℝ) ^ d A|)
        ≤ ∑ _A ∈ I.powerset, (1 : ℝ) := Finset.sum_le_sum fun A _ ↦ by
            rw [abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (pow_nonneg p.2.1 _)]
            exact pow_le_one₀ p.2.1 p.2.2
      _ = (2 : ℝ) ^ #I := by
          rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, mul_one, Nat.cast_pow,
            Nat.cast_ofNat]
  · have hsub0 : (∑ A ∈ I.powerset, (-1 : ℝ) ^ #(I \ A) * (p : ℝ) ^ d A) =
        ∑ A ∈ I.powerset, (-1 : ℝ) ^ #(I \ A) * ((p : ℝ) ^ d A - 1) := by
      simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib,
        sum_powerset_neg_one_pow_sdiff_eq_zero hI, sub_zero]
    rw [hfactor, hsub0, abs_mul, abs_of_nonneg (pow_nonneg p.2.1 EI)]
    have h1_sub_pow : ∀ m : ℕ, 1 - (p : ℝ) ^ m ≤ (m : ℝ) * (1 - (p : ℝ)) := by
      intro m
      induction m with
      | zero => simp
      | succ m ih =>
        have hstep : 1 - (p : ℝ) ^ (m + 1) = (1 - (p : ℝ)) + (p : ℝ) * (1 - (p : ℝ) ^ m) := by
          ring
        rw [hstep, Nat.cast_succ]
        have hpm : (p : ℝ) * (1 - (p : ℝ) ^ m) ≤ 1 * ((m : ℝ) * (1 - (p : ℝ))) :=
          mul_le_mul p.2.2 ih (sub_nonneg.mpr (pow_le_one₀ p.2.1 p.2.2)) zero_le_one
        linarith
    have hsum_abs : |∑ A ∈ I.powerset, (-1 : ℝ) ^ #(I \ A) * ((p : ℝ) ^ d A - 1)| ≤
        (2 : ℝ) ^ #I * ((#I * eH : ℕ) : ℝ) * (1 - (p : ℝ)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc (∑ A ∈ I.powerset, |(-1 : ℝ) ^ #(I \ A) * ((p : ℝ) ^ d A - 1)|)
          ≤ ∑ _A ∈ I.powerset, ((#I * eH : ℕ) : ℝ) * (1 - (p : ℝ)) :=
            Finset.sum_le_sum fun A hA ↦ by
              rw [abs_mul, abs_neg_one_pow, one_mul, abs_sub_comm,
                abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ p.2.1 p.2.2))]
              have hd_le : d A ≤ #I * eH := by
                have hb := (hexp_bounds A hA).2
                dsimp only [d]; omega
              exact (h1_sub_pow (d A)).trans
                (mul_le_mul_of_nonneg_right (by exact_mod_cast hd_le) (sub_nonneg.mpr p.2.2))
        _ = (2 : ℝ) ^ #I * ((#I * eH : ℕ) : ℝ) * (1 - (p : ℝ)) := by
            rw [Finset.sum_const, Finset.card_powerset, nsmul_eq_mul, Nat.cast_pow,
              Nat.cast_ofNat, mul_assoc]
    calc (p : ℝ) ^ EI * |∑ A ∈ I.powerset, (-1 : ℝ) ^ #(I \ A) * ((p : ℝ) ^ d A - 1)|
        ≤ (p : ℝ) ^ EI * ((2 : ℝ) ^ #I * ((#I * eH : ℕ) : ℝ) * (1 - (p : ℝ))) :=
          mul_le_mul_of_nonneg_left hsum_abs (pow_nonneg p.2.1 EI)
      _ = (2 : ℝ) ^ #I * ((#I * eH : ℕ) : ℝ) * (p : ℝ) ^ EI * (1 - (p : ℝ)) := by ring

/-- **Joint cumulant upper bound for centered subgraph indicators**:
for `r ≥ 2` and any `u : Fin r → TopCopy V H`,
`|jointCumulant Finset.univ Y G(V, p)| ≤ C_{r, H} * p ^ (⨆ i, u i).edgeSet.ncard * (1 - p)`. -/
theorem abs_jointCumulant_centered_subgraphInd_le
    {V W : Type*} [Finite V] {H : SimpleGraph W} {r : ℕ} (hr : 2 ≤ r)
    (p : unitInterval) (u : Fin r → TopCopy V H) :
    |jointCumulant (Finset.univ : Finset (Fin r))
      (fun i (G : SimpleGraph V) ↦
        subgraphInd (u i).1 G - ∫ G', subgraphInd (u i).1 G' ∂G(V, p)) G(V, p)| ≤
    (∑ P : Finpartition (Finset.univ : Finset (Fin r)),
      ((P.parts.card - 1).factorial : ℝ) * (2 : ℝ) ^ r * ((r * H.edgeSet.ncard : ℕ) : ℝ)) *
      (p : ℝ) ^ (⨆ i : Fin r, (u i).1.spanningCoe).edgeSet.ncard * (1 - (p : ℝ)) := by
  classical
  let Y (i : Fin r) (G : SimpleGraph V) :=
    subgraphInd (u i).1 G - ∫ G', subgraphInd (u i).1 G' ∂G(V, p)
  let Euniv := (⨆ i : Fin r, (u i).1.spanningCoe).edgeSet.ncard
  rw [jointCumulant_eq_sum_finpartition]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_le_sum fun P _ ↦ ?_
  rw [abs_mul, abs_mul, abs_neg_one_pow, one_mul, abs_of_nonneg (Nat.cast_nonneg _),
    Finset.abs_prod]
  have hne_univ : (Finset.univ : Finset (Fin r)) ≠ ⊥ := by
    have : Nonempty (Fin r) := ⟨⟨0, by omega⟩⟩
    exact Finset.univ_nonempty.ne_empty
  obtain ⟨I₀, hI₀⟩ := P.parts_nonempty hne_univ
  have hI₀_ne : I₀.Nonempty := P.nonempty_of_mem_parts hI₀
  rw [← Finset.mul_prod_erase P.parts _ hI₀]
  have hb₀ := (abs_integral_prod_centered_subgraphInd_le p u hI₀_ne).2
  have hprod_erase : (∏ J ∈ P.parts.erase I₀, |∫ ω, ∏ i ∈ J, Y i ω ∂G(V, p)|) ≤
      ∏ J ∈ P.parts.erase I₀,
        ((2 : ℝ) ^ #J * (p : ℝ) ^ (⨆ i ∈ J, (u i).1.spanningCoe).edgeSet.ncard) :=
    finset_prod_le_prod_real (P.parts.erase I₀) _ _ (fun _ _ ↦ abs_nonneg _) fun J hJ ↦
      (abs_integral_prod_centered_subgraphInd_le p u
        (P.nonempty_of_mem_parts (Finset.mem_erase.mp hJ).2)).1
  have hprod_all : |∫ ω, ∏ i ∈ I₀, Y i ω ∂G(V, p)| *
      (∏ J ∈ P.parts.erase I₀, |∫ ω, ∏ i ∈ J, Y i ω ∂G(V, p)|) ≤
      (2 : ℝ) ^ r * ((r * H.edgeSet.ncard : ℕ) : ℝ) * (p : ℝ) ^ Euniv * (1 - (p : ℝ)) := by
    have h1 := mul_le_mul hb₀ hprod_erase (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
      (by
        have : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
        have : 0 ≤ (p : ℝ) := p.2.1
        positivity)
    refine h1.trans ?_
    rw [Finset.prod_mul_distrib]
    have hpow2 : (2 : ℝ) ^ #I₀ * (∏ J ∈ P.parts.erase I₀, (2 : ℝ) ^ #J) = (2 : ℝ) ^ r := by
      rw [Finset.mul_prod_erase P.parts (fun J ↦ (2 : ℝ) ^ #J) hI₀,
        finset_prod_pow_eq_pow_sum, P.sum_card_parts, Finset.card_univ, Fintype.card_fin]
    have hpow_p : (p : ℝ) ^ (⨆ i ∈ I₀, (u i).1.spanningCoe).edgeSet.ncard *
        (∏ J ∈ P.parts.erase I₀, (p : ℝ) ^ (⨆ i ∈ J, (u i).1.spanningCoe).edgeSet.ncard) ≤
        (p : ℝ) ^ Euniv := by
      rw [Finset.mul_prod_erase P.parts
        (fun J ↦ (p : ℝ) ^ (⨆ i ∈ J, (u i).1.spanningCoe).edgeSet.ncard) hI₀,
        finset_prod_pow_eq_pow_sum]
      refine pow_le_pow_of_le_one p.2.1 p.2.2 ?_
      have hsub : (⨆ i : Fin r, (u i).1.spanningCoe).edgeSet ⊆
          ⋃ J ∈ P.parts, (⨆ i ∈ J, (u i).1.spanningCoe).edgeSet := by
        rw [SimpleGraph.edgeSet_iSup]
        intro e he
        obtain ⟨i, hei⟩ := Set.mem_iUnion.mp he
        have hi_mem : i ∈ P.part i := P.mem_part_self.mpr (Finset.mem_univ i)
        have hpart_mem : P.part i ∈ P.parts := P.part_mem.mpr (Finset.mem_univ i)
        refine Set.mem_biUnion hpart_mem ?_
        rw [edgeSet_biSup_eq]
        exact Set.mem_biUnion hi_mem hei
      exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans
        (ncard_biUnion_le_sum P.parts (fun J ↦ (⨆ i ∈ J, (u i).1.spanningCoe).edgeSet))
    have hI₀_le_r : #I₀ ≤ r := by
      have hle := Finset.card_le_card (P.le hI₀)
      rwa [Finset.card_univ, Fintype.card_fin] at hle
    have hmul_eH : ((#I₀ * H.edgeSet.ncard : ℕ) : ℝ) ≤ ((r * H.edgeSet.ncard : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_right H.edgeSet.ncard hI₀_le_r
    calc (2 : ℝ) ^ #I₀ * ((#I₀ * H.edgeSet.ncard : ℕ) : ℝ) *
            (p : ℝ) ^ (⨆ i ∈ I₀, (u i).1.spanningCoe).edgeSet.ncard * (1 - (p : ℝ)) *
          ((∏ J ∈ P.parts.erase I₀, (2 : ℝ) ^ #J) *
            ∏ J ∈ P.parts.erase I₀, (p : ℝ) ^ (⨆ i ∈ J, (u i).1.spanningCoe).edgeSet.ncard)
        = ((2 : ℝ) ^ #I₀ * ∏ J ∈ P.parts.erase I₀, (2 : ℝ) ^ #J) *
          ((#I₀ * H.edgeSet.ncard : ℕ) : ℝ) *
          ((p : ℝ) ^ (⨆ i ∈ I₀, (u i).1.spanningCoe).edgeSet.ncard *
            ∏ J ∈ P.parts.erase I₀, (p : ℝ) ^ (⨆ i ∈ J, (u i).1.spanningCoe).edgeSet.ncard) *
          (1 - (p : ℝ)) := by ring
      _ = (2 : ℝ) ^ r * ((#I₀ * H.edgeSet.ncard : ℕ) : ℝ) *
          ((p : ℝ) ^ (⨆ i ∈ I₀, (u i).1.spanningCoe).edgeSet.ncard *
            ∏ J ∈ P.parts.erase I₀, (p : ℝ) ^ (⨆ i ∈ J, (u i).1.spanningCoe).edgeSet.ncard) *
          (1 - (p : ℝ)) := by rw [hpow2]
      _ ≤ (2 : ℝ) ^ r * ((r * H.edgeSet.ncard : ℕ) : ℝ) *
            (p : ℝ) ^ Euniv * (1 - (p : ℝ)) := by
          have h1p : 0 ≤ 1 - (p : ℝ) := sub_nonneg.mpr p.2.2
          have hp_nn : 0 ≤ (p : ℝ) ^ (⨆ i ∈ I₀, (u i).1.spanningCoe).edgeSet.ncard *
              ∏ J ∈ P.parts.erase I₀,
                (p : ℝ) ^ (⨆ i ∈ J, (u i).1.spanningCoe).edgeSet.ncard := by
            have : 0 ≤ (p : ℝ) := p.2.1
            exact mul_nonneg (pow_nonneg this _) (Finset.prod_nonneg fun _ _ ↦ pow_nonneg this _)
          refine mul_le_mul_of_nonneg_right ?_ h1p
          exact mul_le_mul (mul_le_mul_of_nonneg_left hmul_eH (by positivity)) hpow_p hp_nn
            (by positivity)
  have hfact_nn : 0 ≤ ((P.parts.card - 1).factorial : ℝ) := Nat.cast_nonneg _
  calc ((P.parts.card - 1).factorial : ℝ) *
        (|∫ ω, ∏ i ∈ I₀, Y i ω ∂G(V, p)| *
          ∏ J ∈ P.parts.erase I₀, |∫ ω, ∏ i ∈ J, Y i ω ∂G(V, p)|)
      ≤ ((P.parts.card - 1).factorial : ℝ) *
        ((2 : ℝ) ^ r * ((r * H.edgeSet.ncard : ℕ) : ℝ) * (p : ℝ) ^ Euniv * (1 - (p : ℝ))) :=
        mul_le_mul_of_nonneg_left hprod_all hfact_nn
    _ = ((P.parts.card - 1).factorial : ℝ) * (2 : ℝ) ^ r * ((r * H.edgeSet.ncard : ℕ) : ℝ) *
        (p : ℝ) ^ Euniv * (1 - (p : ℝ)) := by ring

/-! ### 2. Cluster-Tree Induction and Tuples Bound -/

private lemma exists_erasable_vertex_of_connected {α : Type*} [Finite α] [DecidableEq α]
    {Γ : SimpleGraph α} {I : Finset α} (hI : 2 ≤ #I)
    (hconn : ∀ x (hx : x ∈ I) y (hy : y ∈ I),
      (Γ.induce (I : Set α)).Reachable ⟨x, Finset.mem_coe.mpr hx⟩ ⟨y, Finset.mem_coe.mpr hy⟩) :
    ∃ z ∈ I, (∃ y ∈ I.erase z, Γ.Adj y z) ∧
      ∀ x (hx : x ∈ I.erase z) y (hy : y ∈ I.erase z),
        (Γ.induce ((I.erase z : Finset α) : Set α)).Reachable
          ⟨x, Finset.mem_coe.mpr hx⟩ ⟨y, Finset.mem_coe.mpr hy⟩ := by
  let _ : Fintype α := Fintype.ofFinite α
  let ΓI := Γ.induce (I : Set α)
  have hI_ne : I.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨x₀, hx₀⟩ := hI_ne
  have hatt_ne : I.attach.Nonempty := ⟨⟨x₀, hx₀⟩, Finset.mem_attach _ _⟩
  obtain ⟨⟨z, hz⟩, _, hmax⟩ := I.attach.exists_max_image
    (fun v : {x // x ∈ I} ↦ ΓI.dist ⟨x₀, Finset.mem_coe.mpr hx₀⟩ ⟨v.1, Finset.mem_coe.mpr v.2⟩)
    hatt_ne
  have hz_ne_x₀ : z ≠ x₀ := by
    intro heq
    subst heq
    obtain ⟨w, hw_er⟩ : (I.erase z).Nonempty := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hz]; omega)
    have hw : w ∈ I := Finset.mem_of_mem_erase hw_er
    have hw_ne : w ≠ z := (Finset.mem_erase.mp hw_er).1
    have hreach_w := hconn z hz w hw
    have hd_pos : 0 < ΓI.dist ⟨z, Finset.mem_coe.mpr hz⟩ ⟨w, Finset.mem_coe.mpr hw⟩ :=
      hreach_w.pos_dist_of_ne (Subtype.coe_ne_coe.mp hw_ne.symm)
    have hd_le : ΓI.dist ⟨z, Finset.mem_coe.mpr hz⟩ ⟨w, Finset.mem_coe.mpr hw⟩ ≤
        ΓI.dist ⟨z, Finset.mem_coe.mpr hz⟩ ⟨z, Finset.mem_coe.mpr hz⟩ :=
      hmax ⟨w, hw⟩ (Finset.mem_attach _ _)
    rw [SimpleGraph.dist_self] at hd_le
    omega
  have hx₀_erase : x₀ ∈ I.erase z := Finset.mem_erase.mpr ⟨hz_ne_x₀.symm, hx₀⟩
  obtain ⟨p_z, hp_len⟩ := (hconn x₀ hx₀ z hz).exists_walk_length_eq_dist
  have hd_pos : 0 < p_z.length := by
    rw [hp_len]
    exact (hconn x₀ hx₀ z hz).pos_dist_of_ne (Subtype.coe_ne_coe.mp hz_ne_x₀.symm)
  let y_sub := p_z.getVert (p_z.length - 1)
  have hy_adj : ΓI.Adj y_sub ⟨z, Finset.mem_coe.mpr hz⟩ := by
    have h1 := p_z.adj_getVert_succ (i := p_z.length - 1) (by omega)
    have h2 : p_z.length - 1 + 1 = p_z.length := by omega
    rw [h2, p_z.getVert_length] at h1
    exact h1
  have hy_ne_z : y_sub.1 ≠ z := Subtype.coe_ne_coe.mpr (ΓI.ne_of_adj hy_adj)
  have hy_erase : y_sub.1 ∈ I.erase z := Finset.mem_erase.mpr ⟨hy_ne_z, Finset.mem_coe.mp y_sub.2⟩
  have hreach_x₀ : ∀ v (hv : v ∈ I.erase z),
      (Γ.induce ((I.erase z : Finset α) : Set α)).Reachable
        ⟨x₀, Finset.mem_coe.mpr hx₀_erase⟩ ⟨v, Finset.mem_coe.mpr hv⟩ := by
    intro v hv
    have hvI : v ∈ I := Finset.mem_of_mem_erase hv
    have hv_ne_z : v ≠ z := (Finset.mem_erase.mp hv).1
    obtain ⟨q, hq_len⟩ := (hconn x₀ hx₀ v hvI).exists_walk_length_eq_dist
    have hq_len' : q.length = ΓI.dist ⟨x₀, Finset.mem_coe.mpr hx₀⟩ ⟨v, Finset.mem_coe.mpr hvI⟩ :=
      hq_len
    have hz_not_mem : (⟨z, Finset.mem_coe.mpr hz⟩ : (I : Set α)) ∉ q.support := by
      intro hmem
      let q₁ := q.takeUntil ⟨z, Finset.mem_coe.mpr hz⟩ hmem
      have hlt : q₁.length < q.length := q.length_takeUntil_lt_length hmem
        (Subtype.coe_ne_coe.mp hv_ne_z.symm)
      have hd_z_le : ΓI.dist ⟨x₀, Finset.mem_coe.mpr hx₀⟩ ⟨z, Finset.mem_coe.mpr hz⟩ ≤ q₁.length :=
        SimpleGraph.dist_le q₁
      have hd_v_le : ΓI.dist ⟨x₀, Finset.mem_coe.mpr hx₀⟩ ⟨v, Finset.mem_coe.mpr hvI⟩ ≤
          ΓI.dist ⟨x₀, Finset.mem_coe.mpr hx₀⟩ ⟨z, Finset.mem_coe.mpr hz⟩ :=
        hmax ⟨v, hvI⟩ (Finset.mem_attach _ _)
      omega
    have hmap_walk : ∀ {a b : (I : Set α)} (w : ΓI.Walk a b),
        (⟨z, Finset.mem_coe.mpr hz⟩ : (I : Set α)) ∉ w.support →
        ∀ (ha : a.1 ∈ I.erase z) (hb : b.1 ∈ I.erase z),
          (Γ.induce ((I.erase z : Finset α) : Set α)).Reachable
            ⟨a.1, Finset.mem_coe.mpr ha⟩ ⟨b.1, Finset.mem_coe.mpr hb⟩ := by
      intro a b w
      induction w with
      | nil => intro _ _ _; exact Reachable.refl _
      | @cons u₁ u₂ u₃ hadj w' ih =>
        intro hnot ha hc
        simp only [Walk.support_cons, List.mem_cons, not_or] at hnot
        have hu₂_ne : u₂.1 ≠ z := fun heq ↦
          hnot.2 ((Subtype.ext heq : u₂ = ⟨z, Finset.mem_coe.mpr hz⟩) ▸ w'.start_mem_support)
        have hu₂_er : u₂.1 ∈ I.erase z :=
          Finset.mem_erase.mpr ⟨hu₂_ne, Finset.mem_coe.mp u₂.2⟩
        have hadj_er : (Γ.induce ((I.erase z : Finset α) : Set α)).Adj
            ⟨u₁.1, Finset.mem_coe.mpr ha⟩ ⟨u₂.1, Finset.mem_coe.mpr hu₂_er⟩ := hadj
        exact hadj_er.reachable.trans (ih hnot.2 hu₂_er hc)
    exact hmap_walk q hz_not_mem hx₀_erase hv
  refine ⟨z, hz, ⟨y_sub.1, hy_erase, hy_adj⟩, fun x hx y hy ↦ ?_⟩
  exact (hreach_x₀ x hx).symm.trans (hreach_x₀ y hy)

private lemma cluster_scale_mul_minSubgraphScale_pow_le
    {V W : Type*} [Fintype V] [Fintype W] {H : SimpleGraph W} (hH : H ≠ ⊥)
    {r : ℕ} (hr : 1 ≤ r) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (u : Fin r → TopCopy V H)
    (hconn : (edgeDepGraph (fun i ↦ (u i).1)).Connected) :
    ((Fintype.card V : ℝ) ^ (⋃ i : Fin r, (u i).1.verts).ncard *
        p ^ (⨆ i : Fin r, (u i).1.spanningCoe).edgeSet.ncard) *
      (minSubgraphScale H (Fintype.card V) p) ^ (r - 1) ≤
    ((Fintype.card V : ℝ) ^ Fintype.card W * p ^ H.edgeSet.ncard) ^ r := by
  classical
  let n := Fintype.card V
  let k := Fintype.card W
  let eH := H.edgeSet.ncard
  let Γ := edgeDepGraph (fun i ↦ (u i).1)
  suffices hrec : ∀ (m : ℕ) (I : Finset (Fin r)), #I = m → 1 ≤ m →
      (∀ x (hx : x ∈ I) y (hy : y ∈ I),
        (Γ.induce (I : Set (Fin r))).Reachable
          ⟨x, Finset.mem_coe.mpr hx⟩ ⟨y, Finset.mem_coe.mpr hy⟩) →
      ((n : ℝ) ^ (⋃ i ∈ I, (u i).1.verts).ncard *
          p ^ (⨆ i ∈ I, (u i).1.spanningCoe).edgeSet.ncard) *
        (minSubgraphScale H n p) ^ (m - 1) ≤
      ((n : ℝ) ^ k * p ^ eH) ^ m by
    have huniv_conn : ∀ x (hx : x ∈ (Finset.univ : Finset (Fin r)))
        y (hy : y ∈ (Finset.univ : Finset (Fin r))),
        (Γ.induce ((Finset.univ : Finset (Fin r)) : Set (Fin r))).Reachable
          ⟨x, Finset.mem_coe.mpr hx⟩ ⟨y, Finset.mem_coe.mpr hy⟩ := by
      intro x hx y hy
      obtain ⟨w⟩ := hconn.preconnected x y
      have hw : ∀ {a b : Fin r} (q : Γ.Walk a b)
          (ha : a ∈ (Finset.univ : Finset (Fin r))) (hb : b ∈ (Finset.univ : Finset (Fin r))),
          (Γ.induce ((Finset.univ : Finset (Fin r)) : Set (Fin r))).Reachable
            ⟨a, Finset.mem_coe.mpr ha⟩ ⟨b, Finset.mem_coe.mpr hb⟩ := by
        intro a b q
        induction q with
        | nil => intro _ _; exact Reachable.refl _
        | @cons a₁ a₂ a₃ hadj q' ih =>
          intro ha₁ ha₃
          have ha₂ : a₂ ∈ (Finset.univ : Finset (Fin r)) := Finset.mem_univ a₂
          have hadj' : (Γ.induce ((Finset.univ : Finset (Fin r)) : Set (Fin r))).Adj
              ⟨a₁, Finset.mem_coe.mpr ha₁⟩ ⟨a₂, Finset.mem_coe.mpr ha₂⟩ := hadj
          exact hadj'.reachable.trans (ih ha₂ ha₃)
      exact hw w hx hy
    have hcard_univ : #(Finset.univ : Finset (Fin r)) = r := by simp
    have h := hrec r Finset.univ hcard_univ hr huniv_conn
    have hv_eq : (⋃ i ∈ (Finset.univ : Finset (Fin r)), (u i).1.verts) =
        ⋃ i : Fin r, (u i).1.verts := by ext v; simp
    have he_eq : (⨆ i ∈ (Finset.univ : Finset (Fin r)), (u i).1.spanningCoe) =
        ⨆ i : Fin r, (u i).1.spanningCoe := by simp
    rwa [hv_eq, he_eq] at h
  intro m
  induction m with
  | zero => intro _ _ hm; omega
  | succ m' ih =>
    intro I hIm hm1 hI_conn
    rcases eq_or_ne m' 0 with rfl | hm'_pos
    · obtain ⟨i₀, rfl⟩ := Finset.card_eq_one.mp hIm
      rw [Nat.zero_add, Nat.sub_self, pow_zero, mul_one, pow_one, Finset.iSup_singleton]
      have hv_u : (⋃ i ∈ ({i₀} : Finset (Fin r)), (u i).1.verts) = (u i₀).1.verts := by
        ext x; simp
      have hv := (ncard_edgeSet_and_verts_topCopy' (u i₀)).2
      rw [Nat.card_eq_fintype_card] at hv
      have he := (ncard_edgeSet_and_verts_topCopy' (u i₀)).1
      rw [hv_u, hv, he]
    · have hI2 : 2 ≤ #I := by omega
      obtain ⟨z, hzI, ⟨y, hy_er, hyz_adj⟩, her_conn⟩ :=
        exists_erasable_vertex_of_connected hI2 hI_conn
      let J := I.erase z
      have hJ_card : #J = m' := by rw [Finset.card_erase_of_mem hzI, hIm]; omega
      have hm'_ge1 : 1 ≤ m' := by omega
      have hIH := ih J hJ_card hm'_ge1 her_conn
      let VJ : Set V := ⋃ i ∈ J, (u i).1.verts
      let EJ : Set (Sym2 V) := (⨆ i ∈ J, (u i).1.spanningCoe).edgeSet
      obtain ⟨φ⟩ := (u z).2
      let S : Finset W := Finset.univ.filter (fun w : W ↦ (φ w).1 ∈ VJ)
      have hS_card : #S = (VJ ∩ (u z).1.verts).ncard := by
        rw [← Set.ncard_coe_finset, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        refine Nat.card_congr
          { toFun := fun w ↦ ⟨(φ w.1).1, ⟨(Finset.mem_filter.mp w.2).2, (φ w.1).2⟩⟩
            invFun := fun v ↦ ⟨φ.symm ⟨v.1, v.2.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [φ.apply_symm_apply]; exact v.2.1⟩⟩
            left_inv := fun w ↦ Subtype.ext (φ.symm_apply_apply w.1)
            right_inv := fun v ↦ Subtype.ext <| by
              change (φ (φ.symm ⟨v.1, v.2.2⟩)).1 = v.1
              exact congrArg Subtype.val (φ.apply_symm_apply ⟨v.1, v.2.2⟩) }
      have he_inter_le : (EJ ∩ (u z).1.spanningCoe.edgeSet).ncard ≤
          (H.induce (S : Set W)).edgeSet.ncard := by
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        have : Finite (H.induce (S : Set W)).edgeSet := Set.toFinite _
        refine Nat.card_le_card_of_injective
          (fun e ↦ by
            rcases e with ⟨e_val, he_mem⟩
            exact ⟨Sym2.pmap
              (fun (v : V) (hv : v ∈ VJ ∧ v ∈ (u z).1.verts) ↦
                (⟨φ.symm ⟨v, hv.2⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr
                  ⟨Finset.mem_univ _, by rw [φ.apply_symm_apply]; exact hv.1⟩)⟩ : (S : Set W)))
              e_val
              (fun v hv ↦ by
                have hvJ : v ∈ VJ := by
                  have hmemJ := he_mem.1
                  dsimp only [EJ] at hmemJ
                  rw [edgeSet_biSup_eq] at hmemJ
                  obtain ⟨j, hjJ, hej⟩ := Set.mem_iUnion₂.mp hmemJ
                  induction e_val using Sym2.ind with | _ a b =>
                  rw [mem_edgeSet, Subgraph.spanningCoe_adj] at hej
                  refine Set.mem_biUnion hjJ ?_
                  rcases Sym2.mem_iff.mp hv with rfl | rfl
                  · exact (u j).1.edge_vert hej
                  · exact (u j).1.edge_vert hej.symm
                have hvz : v ∈ (u z).1.verts := by
                  have hmemz := he_mem.2
                  induction e_val using Sym2.ind with | _ a b =>
                  rw [mem_edgeSet, Subgraph.spanningCoe_adj] at hmemz
                  rcases Sym2.mem_iff.mp hv with rfl | rfl
                  · exact (u z).1.edge_vert hmemz
                  · exact (u z).1.edge_vert hmemz.symm
                exact ⟨hvJ, hvz⟩),
              by
                induction e_val using Sym2.ind with | _ a b =>
                have h2 := he_mem.2
                rw [mem_edgeSet, Subgraph.spanningCoe_adj] at h2
                simp only [Sym2.pmap_pair, mem_edgeSet, induce_adj]
                exact φ.symm.map_rel_iff.mpr h2⟩)
          (fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h ↦ by
            have hsym := Subtype.ext_iff.mp h
            induction e₁ using Sym2.ind with | _ a₁ b₁ =>
            induction e₂ using Sym2.ind with | _ a₂ b₂ =>
            simp only [Sym2.pmap_pair, Sym2.eq, Sym2.rel_iff', Prod.mk.injEq,
              Prod.swap_prod_mk, Subtype.ext_iff, EmbeddingLike.apply_eq_iff_eq] at hsym
            exact Subtype.ext (Sym2.eq.mpr (by simpa [Sym2.rel_iff'] using hsym)))
      have he_inter_pos : 1 ≤ (EJ ∩ (u z).1.spanningCoe.edgeSet).ncard := by
        obtain ⟨e₀, he₀y, he₀z⟩ := Set.not_disjoint_iff.mp hyz_adj.2
        have he₀J : e₀ ∈ EJ := by
          dsimp only [EJ]
          rw [edgeSet_biSup_eq]
          exact Set.mem_biUnion hy_er he₀y
        exact Nat.one_le_iff_ne_zero.mpr
          (Set.ncard_ne_zero_of_mem (Set.mem_inter he₀J he₀z))
      have hS_e1 : 1 ≤ (H.induce (S : Set W)).edgeSet.ncard := he_inter_pos.trans he_inter_le
      have hΦ_le := minSubgraphScale_le H n p hS_e1
      have hΦ_nn : 0 ≤ minSubgraphScale H n p := by
        obtain ⟨S₀, _, hS₀⟩ := exists_eq_minSubgraphScale hH n p
        rw [← hS₀]
        exact mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (pow_nonneg hp0 _)
      have hI_ins : I = insert z J := (Finset.insert_erase hzI).symm
      have hVI_eq : (⋃ i ∈ I, (u i).1.verts).ncard + #S = VJ.ncard + k := by
        have hunion : (⋃ i ∈ I, (u i).1.verts) = VJ ∪ (u z).1.verts := by
          rw [hI_ins]; ext x; simp [VJ, or_comm]
        have hvz := (ncard_edgeSet_and_verts_topCopy' (u z)).2
        rw [Nat.card_eq_fintype_card] at hvz
        rw [hunion, hS_card, Set.ncard_union_add_ncard_inter VJ (u z).1.verts
          (Set.toFinite _) (Set.toFinite _), hvz]
      have hEI_eq : (⨆ i ∈ I, (u i).1.spanningCoe).edgeSet.ncard +
          (EJ ∩ (u z).1.spanningCoe.edgeSet).ncard = EJ.ncard + eH := by
        have hsup : (⨆ i ∈ I, (u i).1.spanningCoe).edgeSet =
            EJ ∪ (u z).1.spanningCoe.edgeSet := by
          rw [hI_ins, Finset.iSup_insert, SimpleGraph.edgeSet_sup, Set.union_comm]
        have hez := (ncard_edgeSet_and_verts_topCopy' (u z)).1
        rw [hsup, Set.ncard_union_add_ncard_inter EJ (u z).1.spanningCoe.edgeSet
          (Set.toFinite _) (Set.toFinite _), hez]
      have hEI_add : EJ.ncard + eH ≤
          (⨆ i ∈ I, (u i).1.spanningCoe).edgeSet.ncard +
            (H.induce (S : Set W)).edgeSet.ncard := by omega
      have hmul_one : ((n : ℝ) ^ (⋃ i ∈ I, (u i).1.verts).ncard *
            p ^ (⨆ i ∈ I, (u i).1.spanningCoe).edgeSet.ncard) * minSubgraphScale H n p ≤
          ((n : ℝ) ^ VJ.ncard * p ^ EJ.ncard) * ((n : ℝ) ^ k * p ^ eH) := by
        calc ((n : ℝ) ^ (⋃ i ∈ I, (u i).1.verts).ncard *
              p ^ (⨆ i ∈ I, (u i).1.spanningCoe).edgeSet.ncard) * minSubgraphScale H n p
            ≤ ((n : ℝ) ^ (⋃ i ∈ I, (u i).1.verts).ncard *
              p ^ (⨆ i ∈ I, (u i).1.spanningCoe).edgeSet.ncard) *
              ((n : ℝ) ^ #S * p ^ (H.induce (S : Set W)).edgeSet.ncard) :=
                mul_le_mul_of_nonneg_left hΦ_le
                  (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (pow_nonneg hp0 _))
          _ = (n : ℝ) ^ ((⋃ i ∈ I, (u i).1.verts).ncard + #S) *
              p ^ ((⨆ i ∈ I, (u i).1.spanningCoe).edgeSet.ncard +
                (H.induce (S : Set W)).edgeSet.ncard) := by
                rw [pow_add, pow_add]; ring
          _ ≤ (n : ℝ) ^ (VJ.ncard + k) * p ^ (EJ.ncard + eH) := by
                rw [hVI_eq]
                exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hp0 hp1 hEI_add)
                  (pow_nonneg (Nat.cast_nonneg n) _)
          _ = ((n : ℝ) ^ VJ.ncard * p ^ EJ.ncard) * ((n : ℝ) ^ k * p ^ eH) := by
                rw [pow_add, pow_add]; ring
      have hm_sub : m' + 1 - 1 = (m' - 1) + 1 := by omega
      rw [hm_sub, pow_succ', ← mul_assoc]
      calc (((n : ℝ) ^ (⋃ i ∈ I, (u i).1.verts).ncard *
              p ^ (⨆ i ∈ I, (u i).1.spanningCoe).edgeSet.ncard) * minSubgraphScale H n p) *
            minSubgraphScale H n p ^ (m' - 1)
          ≤ (((n : ℝ) ^ VJ.ncard * p ^ EJ.ncard) * ((n : ℝ) ^ k * p ^ eH)) *
            minSubgraphScale H n p ^ (m' - 1) :=
              mul_le_mul_of_nonneg_right hmul_one (pow_nonneg hΦ_nn _)
        _ = (((n : ℝ) ^ VJ.ncard * p ^ EJ.ncard) * minSubgraphScale H n p ^ (m' - 1)) *
            ((n : ℝ) ^ k * p ^ eH) := by ring
        _ ≤ ((n : ℝ) ^ k * p ^ eH) ^ m' * ((n : ℝ) ^ k * p ^ eH) :=
              mul_le_mul_of_nonneg_right hIH
                (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (pow_nonneg hp0 _))
        _ = ((n : ℝ) ^ k * p ^ eH) ^ (m' + 1) := (pow_succ _ _).symm

private lemma card_tuples_with_verts_ncard_le
    {V W : Type*} [Fintype V] [Fintype W] (H : SimpleGraph W) [Fintype (TopCopy V H)]
    (r v : ℕ) :
    (#(Finset.univ.filter (fun u : Fin r → TopCopy V H ↦
        (⋃ i : Fin r, (u i).1.verts).ncard = v)) : ℝ) ≤
      (((r * Fintype.card W : ℕ) : ℝ) ^ (r * Fintype.card W)) * (Fintype.card V : ℝ) ^ v := by
  classical
  let k := Fintype.card W
  let n := Fintype.card V
  by_cases hvk : v ≤ r * k
  · let toMap (G' : TopCopy V H) : W → V := fun w ↦ (G'.2.some w).1
    have htoMap_inj : Function.Injective toMap := by
      intro G₁ G₂ hfg
      have heq_fun : ∀ w : W, (G₁.2.some w).1 = (G₂.2.some w).1 := congrFun hfg
      refine Subtype.ext ?_
      have hverts : G₁.1.verts = G₂.1.verts := by
        ext x; constructor <;> intro hx
        · have hw := G₁.2.some.apply_symm_apply ⟨x, hx⟩
          have hx_eq : x = (G₂.2.some (G₁.2.some.symm ⟨x, hx⟩)).1 := by
            rw [← heq_fun]; exact (Subtype.ext_iff.mp hw).symm
          rw [hx_eq]; exact (G₂.2.some _).2
        · have hw := G₂.2.some.apply_symm_apply ⟨x, hx⟩
          have hx_eq : x = (G₁.2.some (G₂.2.some.symm ⟨x, hx⟩)).1 := by
            rw [heq_fun]; exact (Subtype.ext_iff.mp hw).symm
          rw [hx_eq]; exact (G₁.2.some _).2
      refine Subgraph.ext hverts ?_
      ext x y
      constructor <;> intro hadj
      · have hx1 : x ∈ G₁.1.verts := G₁.1.edge_vert hadj
        have hy1 : y ∈ G₁.1.verts := G₁.1.edge_vert hadj.symm
        have hadj_H : H.Adj (G₁.2.some.symm ⟨x, hx1⟩) (G₁.2.some.symm ⟨y, hy1⟩) :=
          G₁.2.some.symm.map_rel_iff.mpr hadj
        have hadj2 := G₂.2.some.map_rel_iff.mpr hadj_H
        have hx_eq : (G₂.2.some (G₁.2.some.symm ⟨x, hx1⟩)).1 = x := by
          rw [← heq_fun]; exact Subtype.ext_iff.mp (G₁.2.some.apply_symm_apply ⟨x, hx1⟩)
        have hy_eq : (G₂.2.some (G₁.2.some.symm ⟨y, hy1⟩)).1 = y := by
          rw [← heq_fun]; exact Subtype.ext_iff.mp (G₁.2.some.apply_symm_apply ⟨y, hy1⟩)
        have hcoe2 : G₂.1.Adj (G₂.2.some (G₁.2.some.symm ⟨x, hx1⟩)).1
            (G₂.2.some (G₁.2.some.symm ⟨y, hy1⟩)).1 := hadj2
        rwa [hx_eq, hy_eq] at hcoe2
      · have hx2 : x ∈ G₂.1.verts := G₂.1.edge_vert hadj
        have hy2 : y ∈ G₂.1.verts := G₂.1.edge_vert hadj.symm
        have hadj_H : H.Adj (G₂.2.some.symm ⟨x, hx2⟩) (G₂.2.some.symm ⟨y, hy2⟩) :=
          G₂.2.some.symm.map_rel_iff.mpr hadj
        have hadj1 := G₁.2.some.map_rel_iff.mpr hadj_H
        have hx_eq : (G₁.2.some (G₂.2.some.symm ⟨x, hx2⟩)).1 = x := by
          rw [heq_fun]; exact Subtype.ext_iff.mp (G₂.2.some.apply_symm_apply ⟨x, hx2⟩)
        have hy_eq : (G₁.2.some (G₂.2.some.symm ⟨y, hy2⟩)).1 = y := by
          rw [heq_fun]; exact Subtype.ext_iff.mp (G₂.2.some.apply_symm_apply ⟨y, hy2⟩)
        have hcoe1 : G₁.1.Adj (G₁.2.some (G₂.2.some.symm ⟨x, hx2⟩)).1
            (G₁.2.some (G₂.2.some.symm ⟨y, hy2⟩)).1 := hadj1
        rwa [hx_eq, hy_eq] at hcoe1
    let toBigMap (u : Fin r → TopCopy V H) : Fin r × W → V := fun p ↦ toMap (u p.1) p.2
    have hbig_inj : Function.Injective toBigMap := by
      intro u₁ u₂ h
      refine funext fun i ↦ htoMap_inj (funext fun w ↦ ?_)
      exact congrFun h (i, w)
    have himg_eq : ∀ u : Fin r → TopCopy V H,
        ((Finset.univ.image (toBigMap u) : Finset V) : Set V) = ⋃ i : Fin r, (u i).1.verts := by
      intro u
      ext x
      simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
        Set.mem_iUnion, Prod.exists, toBigMap, toMap]
      constructor
      · rintro ⟨i, w, rfl⟩; exact ⟨i, ((u i).2.some w).2⟩
      · rintro ⟨i, hx⟩
        exact ⟨i, (u i).2.some.symm ⟨x, hx⟩,
          congrArg Subtype.val ((u i).2.some.apply_symm_apply ⟨x, hx⟩)⟩
    let Target := (S : (Finset.univ : Finset V).powersetCard v) × (Fin r × W → S.1)
    have hcard_le : #(Finset.univ.filter (fun u : Fin r → TopCopy V H ↦
        (⋃ i : Fin r, (u i).1.verts).ncard = v)) ≤ Fintype.card Target := by
      rw [← Fintype.card_subtype]
      refine Fintype.card_le_of_injective
        (fun u ↦
          let S_u : Finset V := Finset.univ.image (toBigMap u.1)
          have hS_card : #S_u = v := by
            rw [← Set.ncard_coe_finset, himg_eq u.1]
            exact u.2
          ⟨⟨S_u, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ S_u, hS_card⟩⟩,
           fun p ↦ ⟨toBigMap u.1 p, Finset.mem_image.mpr ⟨p, Finset.mem_univ p, rfl⟩⟩⟩)
        (fun u₁ u₂ h ↦ Subtype.ext <| hbig_inj <| funext fun p ↦ by
          have h2 := (Sigma.ext_iff.mp h).2
          have hval : ∀ {A B : (Finset.univ : Finset V).powersetCard v}
              {g₁ : Fin r × W → A.1} {g₂ : Fin r × W → B.1},
              A = B → HEq g₁ g₂ → (g₁ p).1 = (g₂ p).1 := by
            rintro A _ g₁ g₂ rfl hg
            rw [eq_of_heq hg]
          exact hval (Sigma.ext_iff.mp h).1 h2)
    have hTarget_eq : Fintype.card Target = n.choose v * v ^ (r * k) := by
      dsimp only [Target]
      rw [Fintype.card_sigma]
      have hterm : ∀ S : (Finset.univ : Finset V).powersetCard v,
          Fintype.card (Fin r × W → S.1) = v ^ (r * k) := fun S ↦ by
        rw [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
          (Finset.mem_powersetCard.mp S.2).2]
      rw [Finset.sum_congr rfl fun S _ ↦ hterm S, Finset.sum_const, Finset.card_univ,
        Fintype.card_coe, Finset.card_powersetCard, Finset.card_univ, smul_eq_mul]
    have hchoose_le : n.choose v ≤ n ^ v := by
      calc n.choose v ≤ n.descFactorial v := Nat.choose_le_descFactorial n v
        _ ≤ n ^ v := Nat.descFactorial_le_pow n v
    have hv_pow_le : v ^ (r * k) ≤ (r * k) ^ (r * k) := Nat.pow_le_pow_left hvk (r * k)
    have hnat_bound : #(Finset.univ.filter (fun u : Fin r → TopCopy V H ↦
        (⋃ i : Fin r, (u i).1.verts).ncard = v)) ≤ (r * k) ^ (r * k) * n ^ v := by
      rw [hTarget_eq] at hcard_le
      exact hcard_le.trans ((Nat.mul_le_mul hchoose_le hv_pow_le).trans_eq (Nat.mul_comm _ _))
    exact_mod_cast hnat_bound
  · push Not at hvk
    have hemp : Finset.univ.filter (fun u : Fin r → TopCopy V H ↦
        (⋃ i : Fin r, (u i).1.verts).ncard = v) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun u _ hcard ↦ ?_
      have hunion_univ : (⋃ i : Fin r, (u i).1.verts) =
          ⋃ i ∈ (Finset.univ : Finset (Fin r)), (u i).1.verts := by ext x; simp
      have hle := ncard_biUnion_le_sum (Finset.univ : Finset (Fin r)) (fun i ↦ (u i).1.verts)
      rw [← hunion_univ] at hle
      have hsum_rk : (∑ i ∈ (Finset.univ : Finset (Fin r)), (u i).1.verts.ncard) = r * k := by
        have h1 : ∀ i : Fin r, (u i).1.verts.ncard = k := fun i ↦ by
          have hc := (ncard_edgeSet_and_verts_topCopy' (u i)).2
          rwa [Nat.card_eq_fintype_card] at hc
        rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, smul_eq_mul]
      rw [hsum_rk, hcard] at hle
      omega
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity

/-! ### 3. Finite Multilinearity of Diagonal Cumulants and Complete Ruciński CLT -/

/-- Multilinearity of `diagCumulant r` for a finite sum of random variables on a finite
probability space. -/
private lemma diagCumulant_fintype_sum_eq {ι Ω : Type*} [Fintype ι] [Finite Ω]
    [MeasurableSpace Ω] [MeasurableSingletonClass Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (g : ι → Ω → ℝ) (r : ℕ) :
    diagCumulant r (fun ω ↦ ∑ a : ι, g a ω) μ =
      ∑ u : Fin r → ι, jointCumulant Finset.univ (fun i ↦ g (u i)) μ := by
  let _ : Fintype Ω := Fintype.ofFinite Ω
  let _ : MeasurableSpace ι := ⊤
  have _ : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  let ν : Measure ι := Measure.count
  have hsum_eq : (fun ω ↦ ∑ a : ι, g a ω) = fun ω ↦ ∫ a : ι, g a ω ∂ν := by
    ext ω
    rw [integral_fintype (Integrable.of_finite)]
    simp [ν]
  have hg_meas : AEStronglyMeasurable (Function.uncurry g) (ν.prod μ) :=
    (measurable_of_countable (Function.uncurry g)).aestronglyMeasurable
  have hg_bdd : ∃ M : ℝ, ∀ᵐ p ∂(ν.prod μ), |Function.uncurry g p| ≤ M := by
    by_cases hne : Nonempty (ι × Ω)
    · obtain ⟨M, hM⟩ := Set.Finite.bddAbove
        (Set.toFinite (Set.range fun p : ι × Ω ↦ |Function.uncurry g p|))
      exact ⟨M, ae_of_all _ fun p ↦ hM ⟨p, rfl⟩⟩
    · exact ⟨0, ae_of_all _ fun p ↦ absurd ⟨p⟩ hne⟩
  rw [hsum_eq, diagCumulant_integral_eq hg_meas hg_bdd r]
  have hpi_count : (Measure.pi fun _ : Fin r ↦ ν) = Measure.count := by
    refine Measure.pi_eq fun s _ ↦ ?_
    classical
    rw [Measure.count_apply_finite _ (Set.toFinite _)]
    have hcard : (Set.univ.pi s).ncard = ∏ i : Fin r, (s i).ncard := by
      have heq_coe : Set.univ.pi s =
          ((Fintype.piFinset fun i : Fin r ↦ (Set.toFinite (s i)).toFinset : Finset (Fin r → ι)) :
            Set (Fin r → ι)) := by
        ext u; simp
      rw [heq_coe, Set.ncard_coe_finset, Fintype.card_piFinset]
      refine Finset.prod_congr rfl fun i _ ↦ ?_
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    change (((Set.toFinite (Set.univ.pi s)).toFinset.card : ℕ) : ℝ≥0∞) = ∏ i : Fin r, ν (s i)
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset, hcard, Nat.cast_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [Measure.count_apply_finite (s i) (Set.toFinite _),
      ← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
  rw [hpi_count, integral_fintype (Integrable.of_finite)]
  simp

private lemma diagCumulant_const_mul {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (c : ℝ) (X : Ω → ℝ) (r : ℕ) :
    diagCumulant r (fun ω ↦ c * X ω) μ = c ^ r * diagCumulant r X μ := by
  classical
  rw [diagCumulant_def, diagCumulant_def, jointCumulant_eq_sum_finpartition,
    jointCumulant_eq_sum_finpartition, Finset.mul_sum]
  refine Finset.sum_congr rfl fun P _ ↦ ?_
  have hprod_c : (∏ I ∈ P.parts, ∫ ω, ∏ _i ∈ I, (c * X ω) ∂μ) =
      c ^ r * ∏ I ∈ P.parts, ∫ ω, ∏ _i ∈ I, X ω ∂μ := by
    have h1 : ∀ I ∈ P.parts, (∫ ω, ∏ _i ∈ I, (c * X ω) ∂μ) =
        c ^ #I * ∫ ω, ∏ _i ∈ I, X ω ∂μ := by
      intro I _
      have hfun : (fun ω ↦ ∏ _i ∈ I, (c * X ω)) = fun ω ↦ c ^ #I * ∏ _i ∈ I, X ω := by
        ext ω; rw [Finset.prod_mul_distrib, Finset.prod_const]
      rw [hfun, integral_const_mul]
    rw [Finset.prod_congr rfl h1, Finset.prod_mul_distrib, finset_prod_pow_eq_pow_sum,
      P.sum_card_parts, Finset.card_univ, Fintype.card_fin]
  rw [hprod_c]; ring

/-- **Sufficiency direction of Ruciński's Subgraph Central Limit Theorem**:
for any finite graph `H` with `H ≠ ⊥` and any edge-probability sequence `p : ℕ → unitInterval`, if
`n * (p n) ^ H.maximalDensity → ∞` and `n ^ 2 * (1 - p n) → ∞`, then the standardized copy count
`(G.copyCount H - E[X_H]) / √Var(X_H)` in `G(Fin n, p n)` converges in distribution to the standard
normal distribution `gaussianReal 0 1`. -/
theorem rucinski_clt_sufficiency {W : Type*} [Finite W] {H : SimpleGraph W} (hH : H ≠ ⊥)
    {p : ℕ → unitInterval} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P')
    (hdens : Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ H.maximalDensity) atTop atTop)
    (h1p : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop) :
    TendstoInDistribution
      (fun n (G : SimpleGraph (Fin n)) ↦
        ((G.copyCount H : ℝ) - ∫ G', (G'.copyCount H : ℝ) ∂G(Fin n, p n)) /
          √(Var[fun G' : SimpleGraph (Fin n) ↦ (G'.copyCount H : ℝ); G(Fin n, p n)]))
      atTop Z (fun n ↦ G(Fin n, p n)) P' := by
  classical
  let _ : Fintype W := Fintype.ofFinite W
  let k := Fintype.card W
  let eH := H.edgeSet.ncard
  have hW_ne : Nonempty W := by
    obtain ⟨e, _⟩ := H.edgeSet_nonempty.mpr hH
    induction e using Sym2.ind with | _ a _ => exact ⟨a⟩
  have hm_pos : 0 < H.maximalDensity := by
    obtain ⟨e, he⟩ := H.edgeSet_nonempty.mpr hH
    have hiso : H.induce ((Finset.univ : Finset W) : Set W) ≃g H := by
      rw [Finset.coe_univ]; exact H.induceUnivIso
    have h1 : 1 ≤ H.edgeSet.ncard := Nat.one_le_iff_ne_zero.mpr (Set.ncard_ne_zero_of_mem he)
    have h2 : (H.induce ((Finset.univ : Finset W) : Set W)).edgeSet.ncard = H.edgeSet.ncard := by
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_congr hiso.mapEdgeSet
    have huniv_pos : 0 < ((H.induce ((Finset.univ : Finset W) : Set W)).edgeSet.ncard : ℝ) := by
      exact_mod_cast (h2 ▸ h1)
    have hcard_pos : (0 : ℝ) < #(Finset.univ : Finset W) :=
      Nat.cast_pos.mpr Finset.univ_nonempty.card_pos
    exact lt_of_lt_of_le (div_pos huniv_pos hcard_pos)
      (H.ncard_edgeSet_induce_div_le_maximalDensity Finset.univ_nonempty)
  have hΦ_tendsto : Tendsto (fun n : ℕ ↦ minSubgraphScale H n (p n : ℝ)) atTop atTop :=
    (tendsto_minSubgraphScale_atTop_iff hH
      (Filter.Eventually.of_forall fun n ↦ (p n).2.1)).mpr hdens
  obtain ⟨c_var, hc_var_pos, hc_var⟩ := variance_copyCount_ge_of_induce H
  have hΦ_mul_1p_tendsto : Tendsto
      (fun n : ℕ ↦ minSubgraphScale H n (p n : ℝ) * (1 - (p n : ℝ))) atTop atTop := by
    rw [tendsto_atTop_atTop]
    intro B
    let M : ℝ := max B 1
    obtain ⟨N₁, hN₁⟩ := tendsto_atTop_atTop.mp hΦ_tendsto (2 * M)
    obtain ⟨N₂, hN₂⟩ := tendsto_atTop_atTop.mp h1p ((2 : ℝ) ^ eH * M)
    refine ⟨max N₁ N₂, fun n hn ↦ ?_⟩
    have hn1 : N₁ ≤ n := (le_max_left N₁ N₂).trans hn
    have hn2 : N₂ ≤ n := (le_max_right N₁ N₂).trans hn
    have hB_le : B ≤ M := le_max_left B 1
    by_cases hp_half : (p n : ℝ) ≤ 1 / 2
    · have h1p_ge : (1 : ℝ) / 2 ≤ 1 - (p n : ℝ) := by linarith
      have hΦ_ge : 2 * M ≤ minSubgraphScale H n (p n : ℝ) := hN₁ n hn1
      have hΦ_nn : 0 ≤ minSubgraphScale H n (p n : ℝ) := by linarith [le_max_right B 1]
      nlinarith
    · push Not at hp_half
      obtain ⟨S₀, hS₀_e1, hS₀_eq⟩ := exists_eq_minSubgraphScale hH n (p n : ℝ)
      have hS₀_card_ge2 : 2 ≤ #S₀ := by
        obtain ⟨e, he⟩ := Set.nonempty_of_ncard_ne_zero (by omega :
          (H.induce (S₀ : Set W)).edgeSet.ncard ≠ 0)
        induction e using Sym2.ind with | _ a b =>
        have hab : a.1 ≠ b.1 := H.ne_of_adj he
        exact Finset.one_lt_card.mpr ⟨a.1, Finset.mem_coe.mp a.2, b.1, Finset.mem_coe.mp b.2, hab⟩
      have heS₀_le_eH : (H.induce (S₀ : Set W)).edgeSet.ncard ≤ eH := by
        change (H.induce (S₀ : Set W)).edgeSet.ncard ≤ H.edgeSet.ncard
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        have : Finite H.edgeSet := Set.toFinite _
        refine Nat.card_le_card_of_injective
          (fun e ↦ ⟨Sym2.map Subtype.val e.1, by
            rcases e with ⟨ev, hev⟩
            induction ev using Sym2.ind with | _ a b => exact hev⟩)
          (fun ⟨e₁, _⟩ ⟨e₂, _⟩ h ↦ Subtype.ext <|
            Sym2.map.injective Subtype.val_injective (Subtype.ext_iff.mp h))
      have hn_ge1 : 1 ≤ n := by
        by_contra hn0
        have hnz : n = 0 := by omega
        have h1pn := hN₂ n hn2
        rw [hnz, Nat.cast_zero, zero_pow (by norm_num), zero_mul] at h1pn
        have : 0 < (2 : ℝ) ^ eH * M := by positivity
        linarith
      have hn_pow : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ #S₀ :=
        pow_le_pow_right₀ (by exact_mod_cast hn_ge1) hS₀_card_ge2
      have hp_pow : ((1 : ℝ) / 2) ^ eH ≤ (p n : ℝ) ^ (H.induce (S₀ : Set W)).edgeSet.ncard := by
        calc ((1 : ℝ) / 2) ^ eH
            ≤ ((1 : ℝ) / 2) ^ (H.induce (S₀ : Set W)).edgeSet.ncard :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) heS₀_le_eH
          _ ≤ (p n : ℝ) ^ (H.induce (S₀ : Set W)).edgeSet.ncard :=
              pow_le_pow_left₀ (by norm_num) hp_half.le _
      have hΦ_ge_n2 : (n : ℝ) ^ 2 * ((1 : ℝ) / 2) ^ eH ≤ minSubgraphScale H n (p n : ℝ) := by
        rw [← hS₀_eq]
        exact mul_le_mul hn_pow hp_pow (by positivity) (by positivity)
      have hprod_ge : ((n : ℝ) ^ 2 * (1 - (p n : ℝ))) / (2 : ℝ) ^ eH ≤
          minSubgraphScale H n (p n : ℝ) * (1 - (p n : ℝ)) := by
        have hmul := mul_le_mul_of_nonneg_right hΦ_ge_n2 (sub_nonneg.mpr (p n).2.2)
        refine le_trans (le_of_eq ?_) hmul
        rw [one_div_pow]; ring
      have h1pn_ge : (2 : ℝ) ^ eH * M ≤ (n : ℝ) ^ 2 * (1 - (p n : ℝ)) := hN₂ n hn2
      have hM_le_div : M ≤ ((n : ℝ) ^ 2 * (1 - (p n : ℝ))) / (2 : ℝ) ^ eH := by
        rwa [le_div_iff₀ (by positivity), mul_comm]
      exact hB_le.trans (hM_le_div.trans hprod_ge)
  have hvar_lb_ev : ∀ᶠ n : ℕ in atTop,
      0 < minSubgraphScale H n (p n : ℝ) ∧ 0 < 1 - (p n : ℝ) ∧ 0 < (p n : ℝ) ∧ 4 * k ≤ n ∧
        c_var * (((n : ℝ) ^ k * (p n : ℝ) ^ eH) ^ 2 / minSubgraphScale H n (p n : ℝ)) *
          (1 - (p n : ℝ)) ≤
          Var[fun G' : SimpleGraph (Fin n) ↦ (G'.copyCount H : ℝ); G(Fin n, p n)] ∧
        0 < Var[fun G' : SimpleGraph (Fin n) ↦ (G'.copyCount H : ℝ); G(Fin n, p n)] := by
    filter_upwards [eventually_atTop.mpr (tendsto_atTop_atTop.mp hΦ_mul_1p_tendsto 1),
      eventually_atTop.mpr (tendsto_atTop_atTop.mp hdens 1),
      eventually_ge_atTop (max (4 * k) 1)] with n hΦ1p hdn hn4k
    have hn4k' : 4 * k ≤ n := (le_max_left _ _).trans hn4k
    have hn1 : 1 ≤ n := (le_max_right _ _).trans hn4k
    obtain ⟨S₀, hS₀_e1, hS₀_eq⟩ := exists_eq_minSubgraphScale hH n (p n : ℝ)
    have hΦ_nn : 0 ≤ minSubgraphScale H n (p n : ℝ) := by
      rw [← hS₀_eq]
      exact mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (pow_nonneg (p n).2.1 _)
    have h1p_nn : 0 ≤ 1 - (p n : ℝ) := sub_nonneg.mpr (p n).2.2
    have hΦ_pos : 0 < minSubgraphScale H n (p n : ℝ) := by
      by_contra h0
      have heq0 : minSubgraphScale H n (p n : ℝ) = 0 := le_antisymm (not_lt.mp h0) hΦ_nn
      rw [heq0, zero_mul] at hΦ1p
      linarith
    have h1p_pos : 0 < 1 - (p n : ℝ) := by
      by_contra h0
      have heq0 : 1 - (p n : ℝ) = 0 := le_antisymm (not_lt.mp h0) h1p_nn
      rw [heq0, mul_zero] at hΦ1p
      linarith
    have hpn_pos : 0 < (p n : ℝ) := by
      by_contra h0
      have heq0 : (p n : ℝ) = 0 := le_antisymm (not_lt.mp h0) (p n).2.1
      rw [heq0, Real.zero_rpow hm_pos.ne', mul_zero] at hdn
      linarith
    have hS₀_le_k : #S₀ ≤ k := Finset.card_le_univ S₀
    have heS₀_le_eH : (H.induce (S₀ : Set W)).edgeSet.ncard ≤ eH := by
      change (H.induce (S₀ : Set W)).edgeSet.ncard ≤ H.edgeSet.ncard
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      have : Finite H.edgeSet := Set.toFinite _
      refine Nat.card_le_card_of_injective
        (fun e ↦ ⟨Sym2.map Subtype.val e.1, by
          rcases e with ⟨ev, hev⟩
          induction ev using Sym2.ind with | _ a b => exact hev⟩)
        (fun ⟨e₁, _⟩ ⟨e₂, _⟩ h ↦ Subtype.ext <|
          Sym2.map.injective Subtype.val_injective (Subtype.ext_iff.mp h))
    have hvar_S₀ := hc_var S₀ hS₀_e1 n (p n) hn4k'
    have hident : ((n : ℝ) ^ (2 * k - #S₀) *
        (p n : ℝ) ^ (2 * eH - (H.induce (S₀ : Set W)).edgeSet.ncard)) *
        minSubgraphScale H n (p n : ℝ) = ((n : ℝ) ^ k * (p n : ℝ) ^ eH) ^ 2 := by
      rw [← hS₀_eq]
      calc ((n : ℝ) ^ (2 * k - #S₀) *
              (p n : ℝ) ^ (2 * eH - (H.induce (S₀ : Set W)).edgeSet.ncard)) *
            ((n : ℝ) ^ #S₀ * (p n : ℝ) ^ (H.induce (S₀ : Set W)).edgeSet.ncard)
          = ((n : ℝ) ^ (2 * k - #S₀) * (n : ℝ) ^ #S₀) *
            ((p n : ℝ) ^ (2 * eH - (H.induce (S₀ : Set W)).edgeSet.ncard) *
              (p n : ℝ) ^ (H.induce (S₀ : Set W)).edgeSet.ncard) := by ring
        _ = (n : ℝ) ^ (2 * k) * (p n : ℝ) ^ (2 * eH) := by
            rw [← pow_add, ← pow_add, Nat.sub_add_cancel (by omega : #S₀ ≤ 2 * k),
              Nat.sub_add_cancel (by omega : (H.induce (S₀ : Set W)).edgeSet.ncard ≤ 2 * eH)]
        _ = ((n : ℝ) ^ k * (p n : ℝ) ^ eH) ^ 2 := by
            rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm k 2, mul_comm eH 2]
    have hdiv_eq : (((n : ℝ) ^ k * (p n : ℝ) ^ eH) ^ 2 / minSubgraphScale H n (p n : ℝ)) =
        (n : ℝ) ^ (2 * k - #S₀) *
          (p n : ℝ) ^ (2 * eH - (H.induce (S₀ : Set W)).edgeSet.ncard) := by
      rw [div_eq_iff hΦ_pos.ne', mul_comm, hident]
      ring
    have hvar_lb : c_var * (((n : ℝ) ^ k * (p n : ℝ) ^ eH) ^ 2 / minSubgraphScale H n (p n : ℝ)) *
        (1 - (p n : ℝ)) ≤
        Var[fun G' : SimpleGraph (Fin n) ↦ (G'.copyCount H : ℝ); G(Fin n, p n)] := by
      rw [hdiv_eq]
      refine le_trans (le_of_eq ?_) hvar_S₀
      dsimp only [k, eH]; ring
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
    have hvar_pos : 0 < Var[fun G' : SimpleGraph (Fin n) ↦ (G'.copyCount H : ℝ); G(Fin n, p n)] :=
      lt_of_lt_of_le (by positivity) hvar_lb
    exact ⟨hΦ_pos, h1p_pos, hpn_pos, hn4k', hvar_lb, hvar_pos⟩
  let Z_n (n : ℕ) (G : SimpleGraph (Fin n)) : ℝ :=
    ((G.copyCount H : ℝ) - ∫ G', (G'.copyCount H : ℝ) ∂G(Fin n, p n)) /
      √(Var[fun G' : SimpleGraph (Fin n) ↦ (G'.copyCount H : ℝ); G(Fin n, p n)])
  refine tendstoInDistribution_gaussianReal_of_cumulants (X := Z_n) 1
    (fun n ↦ (measurable_of_countable (Z_n n)).aemeasurable)
    (by simpa using hZ)
    (fun m ↦ Filter.Eventually.of_forall fun n ↦ Integrable.of_finite)
    ?_ ?_ ?_
  · refine tendsto_const_nhds.congr' (Filter.Eventually.of_forall fun n ↦ ?_)
    dsimp only [Z_n]
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, integral_sub Integrable.of_finite (integrable_const _),
      integral_const, probReal_univ, one_smul, sub_self, zero_mul]
  · rw [NNReal.coe_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hvar_lb_ev] with n ⟨_, _, _, _, _, hvar_pos⟩
    dsimp only [Z_n]
    have hsq_eq : ∀ G : SimpleGraph (Fin n),
        (((G.copyCount H : ℝ) - ∫ G', (G'.copyCount H : ℝ) ∂G(Fin n, p n)) /
          √(Var[fun G' : SimpleGraph (Fin n) ↦ (G'.copyCount H : ℝ); G(Fin n, p n)])) ^ 2 =
        ((G.copyCount H : ℝ) - ∫ G', (G'.copyCount H : ℝ) ∂G(Fin n, p n)) ^ 2 /
          Var[fun G' : SimpleGraph (Fin n) ↦ (G'.copyCount H : ℝ); G(Fin n, p n)] := by
      intro G
      rw [div_pow, Real.sq_sqrt hvar_pos.le]
    simp_rw [hsq_eq, div_eq_mul_inv]
    rw [integral_mul_const]
    have hvar_eq : (∫ G, ((G.copyCount H : ℝ) -
        ∫ G', (G'.copyCount H : ℝ) ∂G(Fin n, p n)) ^ 2 ∂G(Fin n, p n)) =
        Var[fun G' : SimpleGraph (Fin n) ↦ (G'.copyCount H : ℝ); G(Fin n, p n)] :=
      (variance_eq_integral (measurable_of_countable _).aemeasurable).symm
    rw [hvar_eq, mul_inv_cancel₀ hvar_pos.ne']
  · intro r hr
    have hr1 : 1 ≤ r := by omega
    have hr2 : 2 ≤ r := by omega
    let C_cum : ℝ := ∑ P : Finpartition (Finset.univ : Finset (Fin r)),
      ((P.parts.card - 1).factorial : ℝ) * (2 : ℝ) ^ r * ((r * eH : ℕ) : ℝ)
    let C_vert : ℝ := ((r * k + 1 : ℕ) : ℝ) * (((r * k : ℕ) : ℝ) ^ (r * k))
    let K_r : ℝ := (C_cum * C_vert) / c_var ^ ((r : ℝ) / 2)
    have hexp_neg : (r : ℝ) / 2 - 1 > 0 := by
      have : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      linarith
    have hzero_lim : Tendsto
        (fun n : ℕ ↦ K_r * (minSubgraphScale H n (p n : ℝ) * (1 - (p n : ℝ))) ^
          (-((r : ℝ) / 2 - 1))) atTop (𝓝 0) := by
      have hrpow_zero : Tendsto (fun x : ℝ ↦ x ^ (-((r : ℝ) / 2 - 1))) atTop (𝓝 0) :=
        tendsto_rpow_neg_atTop hexp_neg
      have hc := (hrpow_zero.comp hΦ_mul_1p_tendsto).const_mul K_r
      simpa only [Function.comp_apply, mul_zero] using hc
    refine squeeze_zero_norm' ?_ hzero_lim
    filter_upwards [hvar_lb_ev] with n ⟨hΦ_pos, h1p_pos, _, hn4k, hvar_lb, hvar_pos⟩
    rw [Real.norm_eq_abs]
    let _ : Fintype (TopCopy (Fin n) H) := Fintype.ofFinite _
    let σ := √(Var[fun G' : SimpleGraph (Fin n) ↦ (G'.copyCount H : ℝ); G(Fin n, p n)])
    have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hvar_pos
    let Y_n (G' : TopCopy (Fin n) H) (G : SimpleGraph (Fin n)) : ℝ :=
      subgraphInd G'.1 G - ∫ G'', subgraphInd G'.1 G'' ∂G(Fin n, p n)
    have hZn_sum : Z_n n = fun G : SimpleGraph (Fin n) ↦
        σ⁻¹ * ∑ G' : TopCopy (Fin n) H, Y_n G' G := by
      ext G
      dsimp only [Z_n, σ, Y_n]
      rw [copyCount_eq_sum_topCopy G H]
      have hint_sum : (∫ G', (G'.copyCount H : ℝ) ∂G(Fin n, p n)) =
          ∑ G' : TopCopy (Fin n) H, ∫ G'', subgraphInd G'.1 G'' ∂G(Fin n, p n) := by
        simp_rw [fun G' : SimpleGraph (Fin n) ↦ copyCount_eq_sum_topCopy G' H]
        exact integral_finsetSum Finset.univ fun _ _ ↦ Integrable.of_finite
      rw [hint_sum, ← Finset.sum_sub_distrib, div_eq_inv_mul]
    rw [hZn_sum, diagCumulant_const_mul _ σ⁻¹ _ r, diagCumulant_fintype_sum_eq,
      abs_mul, abs_of_pos (pow_pos (inv_pos.mpr hσ_pos) r)]
    have hsum_conn : |∑ u : Fin r → TopCopy (Fin n) H,
          jointCumulant Finset.univ (fun i ↦ Y_n (u i)) G(Fin n, p n)| ≤
        ∑ u ∈ Finset.univ.filter (fun u : Fin r → TopCopy (Fin n) H ↦
            (edgeDepGraph (fun i ↦ (u i).1)).Connected),
          C_cum * (p n : ℝ) ^ (⨆ i : Fin r, (u i).1.spanningCoe).edgeSet.ncard *
            (1 - (p n : ℝ)) := by
      have hfilter_eq : (∑ u : Fin r → TopCopy (Fin n) H,
            jointCumulant Finset.univ (fun i ↦ Y_n (u i)) G(Fin n, p n)) =
          ∑ u ∈ Finset.univ.filter (fun u : Fin r → TopCopy (Fin n) H ↦
              (edgeDepGraph (fun i ↦ (u i).1)).Connected),
            jointCumulant Finset.univ (fun i ↦ Y_n (u i)) G(Fin n, p n) := by
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun u : Fin r → TopCopy (Fin n) H ↦ (edgeDepGraph (fun i ↦ (u i).1)).Connected)]
        have hnot_zero : (∑ u ∈ Finset.univ.filter (fun u : Fin r → TopCopy (Fin n) H ↦
              ¬ (edgeDepGraph (fun i ↦ (u i).1)).Connected),
            jointCumulant Finset.univ (fun i ↦ Y_n (u i)) G(Fin n, p n)) = 0 :=
          Finset.sum_eq_zero fun u hu ↦
            jointCumulant_centered_subgraphInd_eq_zero_of_not_connected hr1 (p n)
              (fun i ↦ (u i).1) (Finset.mem_filter.mp hu).2
        rw [hnot_zero, add_zero]
      rw [hfilter_eq]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ ↦ ?_)
      exact abs_jointCumulant_centered_subgraphInd_le hr2 (p n) u
    have hn_pos : (0 : ℝ) < n := by
      have hk1 : 1 ≤ k := Fintype.card_pos
      exact_mod_cast (by omega : 0 < n)
    have hconn_term : ∀ u ∈ Finset.univ.filter (fun u : Fin r → TopCopy (Fin n) H ↦
          (edgeDepGraph (fun i ↦ (u i).1)).Connected),
        (p n : ℝ) ^ (⨆ i : Fin r, (u i).1.spanningCoe).edgeSet.ncard ≤
          (((n : ℝ) ^ k * (p n : ℝ) ^ eH) ^ r / minSubgraphScale H n (p n : ℝ) ^ (r - 1)) /
            (n : ℝ) ^ (⋃ i : Fin r, (u i).1.verts).ncard := by
      intro u hu
      have hcluster := cluster_scale_mul_minSubgraphScale_pow_le hH hr1 (p n).2.1 (p n).2.2 u
        (Finset.mem_filter.mp hu).2
      rw [Fintype.card_fin] at hcluster
      rw [le_div_iff₀ (pow_pos hn_pos _), le_div_iff₀ (pow_pos hΦ_pos _)]
      calc (p n : ℝ) ^ (⨆ i : Fin r, (u i).1.spanningCoe).edgeSet.ncard *
            (n : ℝ) ^ (⋃ i : Fin r, (u i).1.verts).ncard *
            minSubgraphScale H n (p n : ℝ) ^ (r - 1)
          = ((n : ℝ) ^ (⋃ i : Fin r, (u i).1.verts).ncard *
            (p n : ℝ) ^ (⨆ i : Fin r, (u i).1.spanningCoe).edgeSet.ncard) *
            minSubgraphScale H n (p n : ℝ) ^ (r - 1) := by ring
        _ ≤ ((n : ℝ) ^ k * (p n : ℝ) ^ eH) ^ r := hcluster
    let ScaleNum : ℝ :=
      (((n : ℝ) ^ k * (p n : ℝ) ^ eH) ^ r / minSubgraphScale H n (p n : ℝ) ^ (r - 1)) *
        (1 - (p n : ℝ))
    have hC_cum_nn : 0 ≤ C_cum := Finset.sum_nonneg fun _ _ ↦ by positivity
    have hsum_bound : (∑ u ∈ Finset.univ.filter (fun u : Fin r → TopCopy (Fin n) H ↦
            (edgeDepGraph (fun i ↦ (u i).1)).Connected),
          C_cum * (p n : ℝ) ^ (⨆ i : Fin r, (u i).1.spanningCoe).edgeSet.ncard *
            (1 - (p n : ℝ))) ≤ C_cum * C_vert * ScaleNum := by
      calc (∑ u ∈ Finset.univ.filter (fun u : Fin r → TopCopy (Fin n) H ↦
              (edgeDepGraph (fun i ↦ (u i).1)).Connected),
            C_cum * (p n : ℝ) ^ (⨆ i : Fin r, (u i).1.spanningCoe).edgeSet.ncard *
              (1 - (p n : ℝ)))
          ≤ ∑ u ∈ Finset.univ.filter (fun u : Fin r → TopCopy (Fin n) H ↦
              (edgeDepGraph (fun i ↦ (u i).1)).Connected),
            C_cum * (ScaleNum / (n : ℝ) ^ (⋃ i : Fin r, (u i).1.verts).ncard) := by
              refine Finset.sum_le_sum fun u hu ↦ ?_
              have h1 := mul_le_mul_of_nonneg_right (hconn_term u hu) h1p_pos.le
              have h2 := mul_le_mul_of_nonneg_left h1 hC_cum_nn
              refine (le_of_eq (by ring)).trans (h2.trans (le_of_eq ?_))
              dsimp only [ScaleNum]; ring
        _ ≤ ∑ u : Fin r → TopCopy (Fin n) H,
            C_cum * (ScaleNum / (n : ℝ) ^ (⋃ i : Fin r, (u i).1.verts).ncard) :=
              Finset.sum_le_univ_sum_of_nonneg fun u ↦ by
                have : 0 ≤ ScaleNum := by dsimp only [ScaleNum]; positivity
                positivity
        _ = ∑ v ∈ Finset.range (r * k + 1),
            (#(Finset.univ.filter (fun u : Fin r → TopCopy (Fin n) H ↦
              (⋃ i : Fin r, (u i).1.verts).ncard = v)) : ℝ) *
              (C_cum * (ScaleNum / (n : ℝ) ^ v)) := by
              rw [← Finset.sum_fiberwise_of_maps_to
                (g := fun u : Fin r → TopCopy (Fin n) H ↦ (⋃ i : Fin r, (u i).1.verts).ncard)
                (t := Finset.range (r * k + 1)) (fun u _ ↦ by
                  rw [Finset.mem_range]
                  have hunion_univ : (⋃ i : Fin r, (u i).1.verts) =
                      ⋃ i ∈ (Finset.univ : Finset (Fin r)), (u i).1.verts := by ext x; simp
                  have hle := ncard_biUnion_le_sum (Finset.univ : Finset (Fin r))
                    (fun i ↦ (u i).1.verts)
                  rw [← hunion_univ] at hle
                  have hsum_rk : (∑ i ∈ (Finset.univ : Finset (Fin r)), (u i).1.verts.ncard) =
                      r * k := by
                    have h1 : ∀ i : Fin r, (u i).1.verts.ncard = k := fun i ↦ by
                      have hc := (ncard_edgeSet_and_verts_topCopy' (u i)).2
                      rwa [Nat.card_eq_fintype_card] at hc
                    rw [Finset.sum_congr rfl fun i _ ↦ h1 i, Finset.sum_const, Finset.card_univ,
                      Fintype.card_fin, smul_eq_mul]
                  omega)]
              refine Finset.sum_congr rfl fun v _ ↦ ?_
              rw [Finset.sum_congr rfl fun u hu ↦ by rw [(Finset.mem_filter.mp hu).2],
                Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ _v ∈ Finset.range (r * k + 1),
            (((r * k : ℕ) : ℝ) ^ (r * k)) * C_cum * ScaleNum := by
              refine Finset.sum_le_sum fun v _ ↦ ?_
              have hcard_v := card_tuples_with_verts_ncard_le (V := Fin n) H r v
              rw [Fintype.card_fin] at hcard_v
              have hScale_nn : 0 ≤ C_cum * (ScaleNum / (n : ℝ) ^ v) := by
                have : 0 ≤ ScaleNum := by dsimp only [ScaleNum]; positivity
                positivity
              have hmul := mul_le_mul_of_nonneg_right hcard_v hScale_nn
              refine hmul.trans (le_of_eq ?_)
              have hn_ne : (n : ℝ) ^ v ≠ 0 := (pow_pos hn_pos v).ne'
              dsimp only [k]
              field_simp [hn_ne]
        _ = C_cum * C_vert * ScaleNum := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
              dsimp only [C_vert]; ring
    have hσ_r_ge : c_var ^ ((r : ℝ) / 2) *
        (((n : ℝ) ^ k * (p n : ℝ) ^ eH) ^ r /
          minSubgraphScale H n (p n : ℝ) ^ ((r : ℝ) / 2)) *
        (1 - (p n : ℝ)) ^ ((r : ℝ) / 2) ≤ σ ^ r := by
      have hσ_r_eq : σ ^ r =
          (Var[fun G' : SimpleGraph (Fin n) ↦ (G'.copyCount H : ℝ); G(Fin n, p n)]) ^
            ((r : ℝ) / 2) := by
        dsimp only [σ]
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hvar_pos.le, one_div_mul_eq_div]
      rw [hσ_r_eq]
      have hrpow_lb := Real.rpow_le_rpow (by positivity) hvar_lb
        (by positivity : (0 : ℝ) ≤ (r : ℝ) / 2)
      refine (le_of_eq ?_).trans hrpow_lb
      have hbase_pos : 0 < (n : ℝ) ^ k * (p n : ℝ) ^ eH := by positivity
      rw [Real.mul_rpow (by positivity) h1p_pos.le,
        Real.mul_rpow hc_var_pos.le (by positivity),
        Real.div_rpow (by positivity) hΦ_pos.le]
      have hpow2_r : (((n : ℝ) ^ k * (p n : ℝ) ^ eH) ^ 2) ^ ((r : ℝ) / 2) =
          ((n : ℝ) ^ k * (p n : ℝ) ^ eH) ^ r := by
        rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hbase_pos.le, Nat.cast_ofNat,
          mul_div_cancel₀ _ two_ne_zero, Real.rpow_natCast]
      rw [hpow2_r]
    have hratio_le : σ⁻¹ ^ r * (C_cum * C_vert * ScaleNum) ≤
        K_r * (minSubgraphScale H n (p n : ℝ) * (1 - (p n : ℝ))) ^ (-((r : ℝ) / 2 - 1)) := by
      rw [inv_pow, inv_mul_le_iff₀ (pow_pos hσ_pos r)]
      let Den := c_var ^ ((r : ℝ) / 2) *
        (((n : ℝ) ^ k * (p n : ℝ) ^ eH) ^ r /
          minSubgraphScale H n (p n : ℝ) ^ ((r : ℝ) / 2)) *
        (1 - (p n : ℝ)) ^ ((r : ℝ) / 2)
      have hDen_le : Den * (K_r * (minSubgraphScale H n (p n : ℝ) * (1 - (p n : ℝ))) ^
          (-((r : ℝ) / 2 - 1))) ≤
          σ ^ r * (K_r * (minSubgraphScale H n (p n : ℝ) * (1 - (p n : ℝ))) ^
            (-((r : ℝ) / 2 - 1))) :=
        mul_le_mul_of_nonneg_right hσ_r_ge (by
          have : 0 < (minSubgraphScale H n (p n : ℝ) * (1 - (p n : ℝ))) ^ (-((r : ℝ) / 2 - 1)) :=
            Real.rpow_pos_of_pos (mul_pos hΦ_pos h1p_pos) _
          have : 0 ≤ K_r := by
            have : 0 ≤ C_cum := Finset.sum_nonneg fun _ _ ↦ by positivity
            have : 0 ≤ C_vert := by positivity
            have : 0 < c_var ^ ((r : ℝ) / 2) := Real.rpow_pos_of_pos hc_var_pos _
            positivity
          positivity)
      refine (le_of_eq ?_).trans hDen_le
      dsimp only [Den, K_r, ScaleNum]
      rw [Real.mul_rpow hΦ_pos.le h1p_pos.le]
      have hΦ_combine : minSubgraphScale H n (p n : ℝ) ^ (-((r : ℝ) / 2 - 1)) /
          minSubgraphScale H n (p n : ℝ) ^ ((r : ℝ) / 2) =
          (minSubgraphScale H n (p n : ℝ) ^ (r - 1))⁻¹ := by
        rw [← Real.rpow_sub hΦ_pos, show -((r : ℝ) / 2 - 1) - (r : ℝ) / 2 = -((r - 1 : ℕ) : ℝ) by
            rw [Nat.cast_sub hr1, Nat.cast_one]; ring,
          Real.rpow_neg hΦ_pos.le, Real.rpow_natCast]
      have h1p_combine : (1 - (p n : ℝ)) ^ ((r : ℝ) / 2) *
          (1 - (p n : ℝ)) ^ (-((r : ℝ) / 2 - 1)) = 1 - (p n : ℝ) := by
        rw [← Real.rpow_add h1p_pos, show (r : ℝ) / 2 + -((r : ℝ) / 2 - 1) = 1 by ring,
          Real.rpow_one]
      have hc_ne : c_var ^ ((r : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hc_var_pos _).ne'
      calc C_cum * C_vert *
            (((n : ℝ) ^ k * (p n : ℝ) ^ eH) ^ r / minSubgraphScale H n (p n : ℝ) ^ (r - 1) *
              (1 - (p n : ℝ)))
          = (c_var ^ ((r : ℝ) / 2) * ((C_cum * C_vert) / c_var ^ ((r : ℝ) / 2))) *
            ((n : ℝ) ^ k * (p n : ℝ) ^ eH) ^ r *
            (minSubgraphScale H n (p n : ℝ) ^ (r - 1))⁻¹ * (1 - (p n : ℝ)) := by
              field_simp [hc_ne]
        _ = (c_var ^ ((r : ℝ) / 2) * ((C_cum * C_vert) / c_var ^ ((r : ℝ) / 2))) *
            ((n : ℝ) ^ k * (p n : ℝ) ^ eH) ^ r *
            (minSubgraphScale H n (p n : ℝ) ^ (-((r : ℝ) / 2 - 1)) /
              minSubgraphScale H n (p n : ℝ) ^ ((r : ℝ) / 2)) *
            ((1 - (p n : ℝ)) ^ ((r : ℝ) / 2) * (1 - (p n : ℝ)) ^ (-((r : ℝ) / 2 - 1))) := by
              rw [hΦ_combine, h1p_combine]
        _ = c_var ^ ((r : ℝ) / 2) *
            (((n : ℝ) ^ k * (p n : ℝ) ^ eH) ^ r /
              minSubgraphScale H n (p n : ℝ) ^ ((r : ℝ) / 2)) *
            (1 - (p n : ℝ)) ^ ((r : ℝ) / 2) *
            (C_cum * C_vert / c_var ^ ((r : ℝ) / 2) *
              (minSubgraphScale H n (p n : ℝ) ^ (-((r : ℝ) / 2 - 1)) *
                (1 - (p n : ℝ)) ^ (-((r : ℝ) / 2 - 1)))) := by ring
    exact (mul_le_mul_of_nonneg_left (hsum_conn.trans hsum_bound)
      (pow_nonneg (inv_nonneg.mpr hσ_pos.le) r)).trans hratio_le

/-- **Ruciński's Subgraph Central Limit Theorem (Full Equivalence)**:
for any finite graph `H` with at least one edge (`H ≠ ⊥`) and any edge-probability sequence
`p : ℕ → unitInterval`, the standardized copy count
`(G.copyCount H - E[X_H]) / √Var(X_H)` in `G(Fin n, p n)` converges in distribution to the
standard normal distribution `gaussianReal 0 1` if and only if
`n * (p n) ^ H.maximalDensity → ∞` and `n ^ 2 * (1 - p n) → ∞`. -/
theorem tendstoInDistribution_copyCount_iff {W : Type*} [Finite W] {H : SimpleGraph W}
    (hH : H ≠ ⊥) {p : ℕ → unitInterval} {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n (G : SimpleGraph (Fin n)) ↦
        ((G.copyCount H : ℝ) - ∫ G', (G'.copyCount H : ℝ) ∂G(Fin n, p n)) /
          √(Var[fun G' : SimpleGraph (Fin n) ↦ (G'.copyCount H : ℝ); G(Fin n, p n)]))
      atTop Z (fun n ↦ G(Fin n, p n)) P' ↔
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ) ^ H.maximalDensity) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop :=
  ⟨rucinski_clt_necessity hH hZ, fun ⟨hdens, h1p⟩ ↦ rucinski_clt_sufficiency hH hZ hdens h1p⟩

/-- Maximal density of the triangle graph `⊤ : SimpleGraph (Fin 3)` equals `1`. -/
theorem maximalDensity_top_fin_three : (⊤ : SimpleGraph (Fin 3)).maximalDensity = 1 := by
  rw [SimpleGraph.maximalDensity_top, Fintype.card_fin]
  norm_num

/-- **Ruciński's Triangle Central Limit Theorem (Full Equivalence across All Regimes)**:
for any edge-probability sequence `p : ℕ → unitInterval`, the standardized triangle count
`(G.triangleCount - E[X_3]) / √Var(X_3)` in `G(Fin n, p n)` converges in distribution to the
standard normal distribution `gaussianReal 0 1` if and only if
`n * p n → ∞` and `n ^ 2 * (1 - p n) → ∞`. -/
theorem tendstoInDistribution_triangleCount_iff {p : ℕ → unitInterval}
    {Ω' : Type*} [MeasurableSpace Ω'] {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {Z : Ω' → ℝ} (hZ : HasLaw Z (gaussianReal 0 1) P') :
    TendstoInDistribution
      (fun n (G : SimpleGraph (Fin n)) ↦ by
        classical
        exact ((G.triangleCount : ℝ) - ∫ G', (G'.triangleCount : ℝ) ∂G(Fin n, p n)) /
          √(Var[fun G' : SimpleGraph (Fin n) ↦ (G'.triangleCount : ℝ); G(Fin n, p n)]))
      atTop Z (fun n ↦ G(Fin n, p n)) P' ↔
    Tendsto (fun n : ℕ ↦ (n : ℝ) * (p n : ℝ)) atTop atTop ∧
      Tendsto (fun n : ℕ ↦ (n : ℝ) ^ 2 * (1 - (p n : ℝ))) atTop atTop := by
  have htop_ne : (⊤ : SimpleGraph (Fin 3)) ≠ ⊥ := by
    intro h
    have hadj : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by decide
    rw [h] at hadj; exact hadj
  have hiff := tendstoInDistribution_copyCount_iff htop_ne (p := p) hZ
  rw [maximalDensity_top_fin_three] at hiff
  simp only [Real.rpow_one] at hiff
  convert hiff using 2
  ext n G
  classical
  simp_rw [copyCount_completeGraph_three_eq_triangleCount]

end Papers.arxiv_2405_13914
