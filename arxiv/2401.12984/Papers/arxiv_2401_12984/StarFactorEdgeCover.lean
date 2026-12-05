module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jin Cai, Bo Zhou, "Spectral conditions for
   graphs in which every edge belongs to a factor", arXiv:2401.12984 (v1),
   https://arxiv.org/abs/2401.12984v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_12984.StarFactorCover

/-!
# Chen–Egawa–Kano Edge-Covering Star-Factor Characterization and Violator Extraction

This module proves the Chen–Egawa–Kano characterization for $S(k)$-factors containing every edge in
a $K_{1,1}$ or $K_{1,2}$ component ($k \ge 2$) and the accompanying violator/partition extraction
lemma for `Papers/arxiv-2401.12984` under standard Lean axioms:

1. **Chen–Egawa–Kano characterization (`hasStarFactorWithEdgeInK11OrK12_iff`)**: for $k \ge 2$,
   a finite simple graph $G$ satisfies `HasStarFactorWithEdgeInK11OrK12 k G` if and only if for
   every proper subset $S \subset V(G)$, $i(G - S) \le k |S|$ when $G[S]$ is empty and
   $i(G - S) + 2 k \le k |S| + 1$ otherwise.
2. **Violator and vertex-partition extraction
   (`exists_violator_of_not_hasStarFactorWithEdgeInK11OrK12`)**: when a finite graph with no
   isolated vertices fails `HasStarFactorWithEdgeInK11OrK12 k G` ($k \ge 2$), extracts a partition
   $V(G) = S \sqcup V_1 \sqcup V_2$ with no vertex of $V_1$ adjacent outside $S$, in either the
   independent-$S$ case ($|S| \ge 1$, $|V_1| = k |S| + 1$) or the non-independent-$S$ case
   ($|S| \ge 2$, $|V_1| = k |S| - 2k + 2$).

## Main declarations

- `Papers.arxiv_2401_12984.hasStarFactorWithEdgeInK11OrK12_iff`
- `Papers.arxiv_2401_12984.exists_violator_of_not_hasStarFactorWithEdgeInK11OrK12`

## Source correspondence

Corresponds to `main.tex` (`arXiv:2401.12984v1`):
- Section 4, `\label{CEK}` (`lines 446–454`): `hasStarFactorWithEdgeInK11OrK12_iff`.
- Section 4 (`lines 571–587, 731–747`): `exists_violator_of_not_hasStarFactorWithEdgeInK11OrK12`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2401_12984

section ChenEgawaKano

variable {V : Type*}

/-- Deleting a subset `A : Set V` from `G` relates `isolatedCount` on `G.induce Aᶜ` to
`isolatedCount` on `G`: for every `T : Finset ↑Aᶜ` and `S : Finset V` representing `A ∪ T`,
`isolatedCount (G.induce Aᶜ) T = isolatedCount G S`. -/
private lemma isolatedCount_induce_compl_eq [Fintype V] {G : SimpleGraph V} {A : Set V}
    [Fintype ↥Aᶜ] (T : Finset ↥Aᶜ) (S : Finset V)
    (hS : ∀ x : V, x ∈ S ↔ x ∈ A ∨ ∃ hx : x ∈ Aᶜ, (⟨x, hx⟩ : ↥Aᶜ) ∈ T) :
    isolatedCount (G.induce Aᶜ) T = isolatedCount G S := by
  rw [isolatedCount_eq_ncard, isolatedCount_eq_ncard]
  refine Set.ncard_congr (fun x _ ↦ x.1) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ Subtype.ext h) (fun v hv ↦ ?_)
  · obtain ⟨hxT, hxno⟩ := hx
    refine ⟨fun hxS ↦ ((hS x.1).mp hxS).elim x.2 (fun ⟨_, h⟩ ↦ hxT h), fun w hwS hadj ↦ ?_⟩
    have hwA : w ∈ Aᶜ := fun hw ↦ hwS ((hS w).mpr (Or.inl hw))
    have hwT : (⟨w, hwA⟩ : ↥Aᶜ) ∉ T := fun h ↦ hwS ((hS w).mpr (Or.inr ⟨hwA, h⟩))
    exact hxno ⟨w, hwA⟩ hwT hadj
  · obtain ⟨hvS, hvno⟩ := hv
    have hvA : v ∈ Aᶜ := fun h ↦ hvS ((hS v).mpr (Or.inl h))
    have hvT : (⟨v, hvA⟩ : ↥Aᶜ) ∉ T := fun h ↦ hvS ((hS v).mpr (Or.inr ⟨hvA, h⟩))
    exact ⟨⟨v, hvA⟩, ⟨hvT, fun y hyT hadj ↦
      hvno y.1 (fun hyS ↦ ((hS y.1).mp hyS).elim y.2 (fun ⟨_, h⟩ ↦ hyT h)) hadj⟩, rfl⟩

/-- Extending an `S(k)`-factor on `(Aᶜ)` by a star on `A` centered at `u` or `v` of size `2` or `3`
produces an `S(k)`-factor of `G` containing edge `uv` in a component of order `≤ 3`. -/
private lemma exists_starFactor_covering_of_induce [Finite V] {k : ℕ} (hk : 2 ≤ k)
    {G : SimpleGraph V} {u v : V} (huv : G.Adj u v) {A : Set V} (huA : u ∈ A) (hvA : v ∈ A)
    (hcardA : A.ncard = 2 ∨ A.ncard = 3)
    {r : V} (hr_uv : r = u ∨ r = v) (hradj : ∀ x ∈ A, x ≠ r → G.Adj x r)
    (hF' : ∃ F' : SimpleGraph ↥Aᶜ, IsStarFactor k (G.induce Aᶜ) F') :
    ∃ F : SimpleGraph V, IsStarFactor k G F ∧ F.Adj u v ∧
      (F.connectedComponentMk u).supp.ncard ≤ 3 := by
  classical
  have hrA : r ∈ A := hr_uv.elim (fun h ↦ h ▸ huA) (fun h ↦ h ▸ hvA)
  obtain ⟨F', hF'fac⟩ := hF'
  obtain ⟨c', hc'_idem, hc'_adj, hc'_card⟩ :=
    exists_isStarFactor_iff_exists_centerAssignment.mp ⟨F', hF'fac⟩
  let c : V → V := fun x ↦ if hx : x ∈ A then r else (c' ⟨x, hx⟩).1
  have hc_idem : ∀ x : V, c (c x) = c x := fun x ↦ by
    by_cases hx : x ∈ A
    · simp [c, hx, hrA]
    · have hc'notA : (c' ⟨x, hx⟩).1 ∉ A := (c' ⟨x, hx⟩).2
      simp only [c, hx, hc'notA, ↓reduceDIte]
      exact congrArg Subtype.val (hc'_idem ⟨x, hx⟩)
  have hc_adj : ∀ x : V, c x ≠ x → G.Adj x (c x) := fun x hne ↦ by
    by_cases hx : x ∈ A
    · simp only [c, hx, ↓reduceDIte] at hne ⊢
      exact hradj x hx hne.symm
    · simp only [c, hx, ↓reduceDIte] at hne ⊢
      exact hc'_adj ⟨x, hx⟩ (fun h ↦ hne (congrArg Subtype.val h))
  have hc_card : ∀ q : V, c q = q →
      1 ≤ {x : V | x ≠ q ∧ c x = q}.ncard ∧ {x : V | x ≠ q ∧ c x = q}.ncard ≤ k := by
    intro q hcq
    by_cases hqA : q ∈ A
    · have hqr : r = q := by simpa [c, hqA] using hcq
      subst hqr
      have hset : {x : V | x ≠ r ∧ c x = r} = A \ {r} := by
        ext x; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, Set.mem_singleton_iff]
        by_cases hxA : x ∈ A
        · simp [c, hxA]
        · refine ⟨fun ⟨_, hcx⟩ ↦ ?_, fun ⟨h, _⟩ ↦ (hxA h).elim⟩
          simp only [c, hxA, ↓reduceDIte] at hcx
          exact ((c' ⟨x, hxA⟩).2 (hcx ▸ hrA)).elim
      rw [hset, Set.ncard_sdiff_singleton_of_mem hrA]
      omega
    · let q' : ↥Aᶜ := ⟨q, hqA⟩
      have hcq' : c' q' = q' := Subtype.ext (by simpa [c, hqA] using hcq)
      have hnc : {x : V | x ≠ q ∧ c x = q}.ncard = {x' : ↥Aᶜ | x' ≠ q' ∧ c' x' = q'}.ncard := by
        refine Set.ncard_congr (fun x hx ↦ ⟨x, ?_⟩) (fun x hx ↦ ?_)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h) (fun x' hx' ↦ ?_)
        · obtain ⟨_, hcx⟩ := hx
          intro hxA; simp only [c, hxA, ↓reduceDIte] at hcx; exact hqA (hcx ▸ hrA)
        · obtain ⟨hne, hcx⟩ := hx
          have hxnotA : x ∉ A := fun hxA ↦ by
            simp only [c, hxA, ↓reduceDIte] at hcx; exact hqA (hcx ▸ hrA)
          exact ⟨fun h ↦ hne (congrArg Subtype.val h), Subtype.ext (by simpa [c, hxnotA] using hcx)⟩
        · obtain ⟨hne', hcx'⟩ := hx'
          exact ⟨x'.1, ⟨fun h ↦ hne' (Subtype.ext h),
            by simpa [c, (show x'.1 ∉ A from x'.2)] using congrArg Subtype.val hcx'⟩, rfl⟩
      rw [hnc]; exact hc'_card q' hcq'
  obtain ⟨hF, hsupp⟩ := isStarFactor_centerGraph c hc_idem hc_adj hc_card
  have hsupp_eq : ((centerGraph c).connectedComponentMk u).supp = A := by
    rw [hsupp u]
    ext x; simp only [Set.mem_ofPred_eq]
    by_cases hxA : x ∈ A
    · simp [c, hxA, huA]
    · simp only [c, hxA, huA, ↓reduceDIte, iff_false]
      exact fun hEq ↦ (c' ⟨x, hxA⟩).2 (hEq ▸ hrA)
  refine ⟨centerGraph c, hF, ?_, ?_⟩
  · rw [centerGraph_adj]
    refine ⟨huv.ne, ?_⟩
    rcases hr_uv with rfl | rfl
    · exact Or.inr (by simp [c, hvA])
    · exact Or.inl (by simp [c, huA])
  · rw [hsupp_eq]; omega

/-- Necessity in the Chen–Egawa–Kano characterization (`k ≥ 2`). -/
private lemma cek_necessity [Fintype V] {k : ℕ} {G : SimpleGraph V}
    (hcov_all : HasStarFactorWithEdgeInK11OrK12 k G) :
    ∀ S : Finset V, S ≠ Finset.univ →
      ((G.IsIndepSet (S : Set V) → isolatedCount G S ≤ k * S.card) ∧
       (¬ G.IsIndepSet (S : Set V) → isolatedCount G S + 2 * k ≤ k * S.card + 1)) := by
  classical
  rw [hasStarFactorWithEdgeInK11OrK12_iff_def] at hcov_all
  obtain ⟨⟨F₀, hF₀⟩, hcov⟩ := hcov_all
  intro S _
  refine ⟨fun _ ↦ isolatedCount_le_mul_card_of_isStarFactor hF₀ S, fun hnot_indep ↦ ?_⟩
  have hex_edge : ∃ u ∈ S, ∃ v ∈ S, G.Adj u v := by
    by_contra! hnone
    exact hnot_indep fun x hx y hy _ hadj ↦ hnone x hx y hy hadj
  obtain ⟨u, huS, v, hvS, huv⟩ := hex_edge
  obtain ⟨F, hF, huvF, hcard3⟩ := hcov huv
  let C := F.connectedComponentMk u
  have huC : u ∈ C.supp := rfl
  have hvC : v ∈ C.supp := (C.mem_supp_congr_adj huvF).mp huC
  obtain ⟨h2, _, _, c, hcC, hcadj, hnonadj⟩ := hF.component_structure C
  have hdeg_le_two : ∀ x ∈ C.supp, F.degree x ≤ 2 := fun x hxC ↦ by
    by_cases hxc : x = c
    · subst hxc
      have hEq : (F.neighborFinset x : Set V) = C.supp \ {x} := by
        ext y; simp only [Finset.mem_coe, SimpleGraph.mem_neighborFinset, Set.mem_sdiff,
          Set.mem_singleton_iff]
        exact ⟨fun hy ↦ ⟨(C.mem_supp_congr_adj hy).mp hxC, hy.ne'⟩,
          fun ⟨hyC, hyne⟩ ↦ hcadj y hyC hyne⟩
      have hnc : (F.neighborFinset x : Set V).ncard = C.supp.ncard - 1 := by
        rw [hEq, Set.ncard_sdiff_singleton_of_mem hxC]
      rw [Set.ncard_coe_finset, SimpleGraph.card_neighborFinset_eq_degree] at hnc
      have hc3 : C.supp.ncard ≤ 3 := hcard3
      omega
    · have hEq : F.neighborFinset x = {c} := by
        ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
        refine ⟨fun hy ↦ ?_, fun hyc ↦ hyc ▸ (hcadj x hxC hxc).symm⟩
        by_contra hyc
        exact hnonadj x hxC y ((C.mem_supp_congr_adj hy).mp hxC) hxc hyc hy
      rw [← SimpleGraph.card_neighborFinset_eq_degree, hEq, Finset.card_singleton]
      omega
  have huv_sum : F.degree u + F.degree v ≤ 3 := by
    have hne_uv : u ≠ v := F.ne_of_adj huvF
    by_cases huc : u = c
    · have hvc : v ≠ c := fun h ↦ hne_uv (huc.trans h.symm)
      have hdv1 : F.degree v = 1 := by
        have hEq : F.neighborFinset v = {c} := by
          ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          refine ⟨fun hy ↦ ?_, fun hyc ↦ hyc ▸ (hcadj v hvC hvc).symm⟩
          by_contra hyc
          exact hnonadj v hvC y ((C.mem_supp_congr_adj hy).mp hvC) hvc hyc hy
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hEq, Finset.card_singleton]
      have := hdeg_le_two u huC; omega
    · have hdu1 : F.degree u = 1 := by
        have hEq : F.neighborFinset u = {c} := by
          ext y; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
          refine ⟨fun hy ↦ ?_, fun hyc ↦ hyc ▸ (hcadj u huC huc).symm⟩
          by_contra hyc
          exact hnonadj u huC y ((C.mem_supp_congr_adj hy).mp huC) huc hyc hy
        rw [← SimpleGraph.card_neighborFinset_eq_degree, hEq, Finset.card_singleton]
      have := hdeg_le_two v hvC; omega
  let S' := (S.erase u).erase v
  have hv_er : v ∈ S.erase u := Finset.mem_erase.mpr ⟨(G.ne_of_adj huv).symm, hvS⟩
  have hS_eq : S = insert u (insert v S') := by
    rw [Finset.insert_erase hv_er, Finset.insert_erase huS]
  have hu_not_ins : u ∉ insert v S' := by
    rw [Finset.insert_erase hv_er]; exact Finset.notMem_erase u S
  have hv_not_S' : v ∉ S' := Finset.notMem_erase v (S.erase u)
  have hcard_S : S.card = S'.card + 2 := by
    rw [hS_eq, Finset.card_insert_of_notMem hu_not_ins, Finset.card_insert_of_notMem hv_not_S']
  have hsum_S' : ∑ t ∈ S', F.degree t ≤ k * S'.card := by
    calc ∑ t ∈ S', F.degree t ≤ ∑ _t ∈ S', k :=
          Finset.sum_le_sum fun t _ ↦ (hF.degree_bounds t).2
      _ = k * S'.card := by simp [Nat.mul_comm]
  have hmul_S : k * S.card = k * S'.card + 2 * k := by
    rw [hcard_S, Nat.mul_add, Nat.mul_comm k 2]
  let I := Finset.univ.filter fun x : V ↦ x ∉ S ∧ ∀ w : V, w ∉ S → ¬ G.Adj x w
  have hiso_I : isolatedCount G S = I.card := by rw [isolatedCount_eq_card_filter]
  have hsub_I : ∀ x ∈ I, F.neighborFinset x ⊆ S := by
    intro x hxI w hw
    rw [SimpleGraph.mem_neighborFinset] at hw
    by_contra hwS
    exact (Finset.mem_filter.mp hxI).2.2 w hwS (((isStarFactor_iff _ _ _).mp hF).1 hw)
  have hI_le : I.card ≤ ∑ t ∈ S, (I.filter fun x ↦ F.Adj x t).card := by
    have h1 : I.card ≤ ∑ x ∈ I, (F.neighborFinset x).card := by
      calc I.card = ∑ _x ∈ I, 1 := by simp
        _ ≤ ∑ x ∈ I, (F.neighborFinset x).card := Finset.sum_le_sum fun x _ ↦ by
          rw [SimpleGraph.card_neighborFinset_eq_degree]; exact (hF.degree_bounds x).1
    have h2 : ∑ x ∈ I, (F.neighborFinset x).card =
        ∑ x ∈ I, (S.filter fun t ↦ F.Adj x t).card := by
      refine Finset.sum_congr rfl fun x hxI ↦ ?_
      congr 1; ext t; simp only [SimpleGraph.mem_neighborFinset, Finset.mem_filter]
      exact ⟨fun hadj ↦ ⟨hsub_I x hxI ((SimpleGraph.mem_neighborFinset F x t).mpr hadj), hadj⟩,
        fun ⟨_, hadj⟩ ↦ hadj⟩
    have h3 : ∑ x ∈ I, (S.filter fun t ↦ F.Adj x t).card =
        ∑ t ∈ S, (I.filter fun x ↦ F.Adj x t).card := by
      simp_rw [Finset.card_filter]; exact Finset.sum_comm
    omega
  have h_erase_le : ∀ a b : V, F.Adj a b → b ∈ S →
      (I.filter fun x ↦ F.Adj x a).card + 1 ≤ F.degree a := by
    intro a b hab hbS
    have hsub_er : (I.filter fun x ↦ F.Adj x a) ⊆ (F.neighborFinset a).erase b := by
      intro x hx
      obtain ⟨hxI, hxa⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_erase.mpr ⟨fun hxb ↦ (Finset.mem_filter.mp hxI).2.1 (hxb ▸ hbS),
        (SimpleGraph.mem_neighborFinset F a x).mpr hxa.symm⟩
    have hb_mem : b ∈ F.neighborFinset a := (SimpleGraph.mem_neighborFinset F a b).mpr hab
    have hle := Finset.card_le_card hsub_er
    have hc := Finset.card_erase_add_one hb_mem
    rw [SimpleGraph.card_neighborFinset_eq_degree] at hc
    omega
  have hu_bound := h_erase_le u v huvF hvS
  have hv_bound := h_erase_le v u huvF.symm huS
  have hS'_bound : ∑ t ∈ S', (I.filter fun x ↦ F.Adj x t).card ≤ k * S'.card := by
    calc ∑ t ∈ S', (I.filter fun x ↦ F.Adj x t).card ≤ ∑ t ∈ S', F.degree t := by
          refine Finset.sum_le_sum fun t _ ↦ ?_
          rw [← SimpleGraph.card_neighborFinset_eq_degree]
          exact Finset.card_le_card fun x hx ↦
            (SimpleGraph.mem_neighborFinset F t x).mpr (Finset.mem_filter.mp hx).2.symm
      _ ≤ k * S'.card := hsum_S'
  have hsplit_f : ∑ t ∈ S, (I.filter fun x ↦ F.Adj x t).card =
      (I.filter fun x ↦ F.Adj x u).card + (I.filter fun x ↦ F.Adj x v).card +
        ∑ t ∈ S', (I.filter fun x ↦ F.Adj x t).card := by
    rw [hS_eq, Finset.sum_insert hu_not_ins, Finset.sum_insert hv_not_S', Nat.add_assoc]
  omega

/-- Auxiliary case-split lemma for Chen–Egawa–Kano sufficiency: given a minimal Amahashi–Kano
violator `T` for `G - {u, v}` (`S = insert u (insert v T_V)`, `|I_S| = k |T| + 1`) and a vertex
`w ∈ I_S` adjacent to `u` or `v`, the remaining graph `G - {u, v, w}` satisfies the
Amahashi–Kano bound. -/
private lemma cek_ak_after_k12 [Fintype V] [DecidableEq V] {k : ℕ} (hk : 2 ≤ k)
    (G : SimpleGraph V)
    (hCEK : ∀ S : Finset V, S ≠ Finset.univ →
      (G.IsIndepSet (S : Set V) → isolatedCount G S ≤ k * S.card) ∧
      (¬ G.IsIndepSet (S : Set V) → isolatedCount G S + 2 * k ≤ k * S.card + 1))
    {u v w : V} (huv : G.Adj u v) (hwu : w ≠ u) (hwv : w ≠ v)
    {T_V I_S : Finset V} {tCard : ℕ} (hTV_card : T_V.card = tCard)
    (hu_not_TV : u ∉ T_V) (hv_not_TV : v ∉ T_V) (hw_not_TV : w ∉ T_V)
    (hIS_mem : ∀ x : V, x ∈ I_S ↔
      x ∉ insert u (insert v T_V) ∧ ∀ z : V, z ∉ insert u (insert v T_V) → ¬ G.Adj x z)
    (hcIS : I_S.card = k * tCard + 1) (hwIS : w ∈ I_S)
    (hmin_V : ∀ U : Finset V, u ∉ U → v ∉ U → U.card < tCard →
      isolatedCount G (insert u (insert v U)) ≤ k * U.card)
    [Fintype ↥({u, v, w}ᶜ : Set V)] :
    ∀ Q' : Finset ↥({u, v, w}ᶜ : Set V),
      isolatedCount (G.induce ({u, v, w}ᶜ : Set V)) Q' ≤ k * Q'.card := by
  classical
  let A3 : Set V := {u, v, w}
  let S : Finset V := insert u (insert v T_V)
  have huv_ne : u ≠ v := G.ne_of_adj huv
  have hw_not_S : w ∉ S := ((hIS_mem w).mp hwIS).1
  have hw_no_out : ∀ z : V, z ∉ S → ¬ G.Adj w z := ((hIS_mem w).mp hwIS).2
  intro Q'
  by_contra hQ'_gt_neg
  have hQ'_gt : k * Q'.card < isolatedCount (G.induce A3ᶜ) Q' := by
    change ¬ isolatedCount (G.induce A3ᶜ) Q' ≤ k * Q'.card at hQ'_gt_neg
    omega
  let Q : Finset V := Q'.image Subtype.val
  have hQ_card : Q.card = Q'.card := Finset.card_image_of_injective _ Subtype.val_injective
  have huQ : u ∉ Q := fun h ↦ by
    obtain ⟨⟨x, hx⟩, _, hxEq⟩ := Finset.mem_image.mp h
    exact hx (hxEq ▸ Or.inl rfl)
  have hvQ : v ∉ Q := fun h ↦ by
    obtain ⟨⟨x, hx⟩, _, hxEq⟩ := Finset.mem_image.mp h
    exact hx (hxEq ▸ Or.inr (Or.inl rfl))
  have hwQ : w ∉ Q := fun h ↦ by
    obtain ⟨⟨x, hx⟩, _, hxEq⟩ := Finset.mem_image.mp h
    exact hx (hxEq ▸ Or.inr (Or.inr rfl))
  let R : Finset V := insert u (insert v (insert w Q))
  have hR_iff : ∀ x : V, x ∈ R ↔ x ∈ A3 ∨ ∃ hx : x ∈ A3ᶜ, (⟨x, hx⟩ : ↥A3ᶜ) ∈ Q' := by
    intro x
    simp only [R, Q, A3, Finset.mem_insert, Finset.mem_image, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · rintro (rfl | rfl | rfl | ⟨y, hyQ, rfl⟩)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inl (Or.inr (Or.inr rfl))
      · exact Or.inr ⟨y.2, hyQ⟩
    · rintro ((rfl | rfl | rfl) | ⟨hx, hxQ⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr ⟨⟨x, hx⟩, hxQ, rfl⟩))
  have hiso_R : isolatedCount (G.induce A3ᶜ) Q' = isolatedCount G R :=
    isolatedCount_induce_compl_eq Q' R hR_iff
  let I_R := Finset.univ.filter fun x : V ↦ x ∉ R ∧ ∀ z : V, z ∉ R → ¬ G.Adj x z
  have hcIR : k * Q.card + 1 ≤ I_R.card := by
    rw [← isolatedCount_eq_card_filter, ← hiso_R, hQ_card]; omega
  have hIS_disj_S : Disjoint I_S S :=
    Finset.disjoint_left.mpr fun x hx hxS ↦ ((hIS_mem x).mp hx).1 hxS
  have hIR_disj_R : Disjoint I_R R :=
    Finset.disjoint_left.mpr fun x hx hxR ↦ (Finset.mem_filter.mp hx).2.1 hxR
  by_cases h_ab : (I_R ∩ T_V).card ≤ (I_S ∩ Q).card
  · let X₁ : Finset V := S ∪ (Q \ I_S)
    let IX₁ := Finset.univ.filter fun x : V ↦ x ∉ X₁ ∧ ∀ z : V, z ∉ X₁ → ¬ G.Adj x z
    have hIS_or_IRT_sub : I_S ∪ (I_R \ T_V) ⊆ IX₁ := by
      intro x hx
      rw [Finset.mem_filter]
      rcases Finset.mem_union.mp hx with hxIS | hxIRT
      · obtain ⟨hxnotS, hxnoS⟩ := (hIS_mem x).mp hxIS
        refine ⟨Finset.mem_univ _, fun hmem ↦ ?_, fun z hzX₁ hadj ↦ ?_⟩
        · rcases Finset.mem_union.mp hmem with hS | hQ
          · exact hxnotS hS
          · exact (Finset.mem_sdiff.mp hQ).2 hxIS
        · exact hxnoS z (fun hzS ↦ hzX₁ (Finset.mem_union_left _ hzS)) hadj
      · obtain ⟨hxIR, hxnotTV⟩ := Finset.mem_sdiff.mp hxIRT
        obtain ⟨_, hxnotR, hxnoR⟩ := Finset.mem_filter.mp hxIR
        have hxnotS : x ∉ S := by
          simp only [S, Finset.mem_insert]
          rintro (rfl | rfl | hxTV)
          · exact hxnotR (by simp [R])
          · exact hxnotR (by simp [R])
          · exact hxnotTV hxTV
        have hxnotQ : x ∉ Q := fun hxQ ↦ hxnotR (by simp [R, hxQ])
        refine ⟨Finset.mem_univ _, by simp [X₁, hxnotS, hxnotQ], fun z hzX₁ hadj ↦ ?_⟩
        have hzR : z ∈ R := by by_contra hznotR; exact hxnoR z hznotR hadj
        simp only [R, Finset.mem_insert] at hzR
        rcases hzR with rfl | rfl | rfl | hzQ
        · exact hzX₁ (Finset.mem_union_left _ (by simp [S]))
        · exact hzX₁ (Finset.mem_union_left _ (by simp [S]))
        · exact hw_no_out x hxnotS hadj.symm
        · have hzIS : z ∈ I_S := by
            by_contra hznotIS
            exact hzX₁ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzQ, hznotIS⟩))
          exact ((hIS_mem z).mp hzIS).2 x hxnotS hadj.symm
    have hX₁_not_univ : X₁ ≠ Finset.univ := fun hXu ↦
      (Finset.mem_filter.mp (hIS_or_IRT_sub (Finset.mem_union_left _ hwIS))).2.1
        (hXu ▸ Finset.mem_univ w)
    have hX₁_not_indep : ¬ G.IsIndepSet (X₁ : Set V) := fun hind ↦
      hind (Finset.mem_union_left _ (by simp [S]))
        (Finset.mem_union_left _ (by simp [S])) huv_ne huv
    have hCEK_X₁ : IX₁.card + 2 * k ≤ k * X₁.card + 1 := by
      rw [← isolatedCount_eq_card_filter]; exact (hCEK X₁ hX₁_not_univ).2 hX₁_not_indep
    have hX₁_eq : X₁ = insert u (insert v ((T_V ∪ Q) \ (I_S ∩ Q))) := by
      ext x
      simp only [X₁, S, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_inter]
      by_cases hxu : x = u
      · subst hxu; simp
      · by_cases hxv : x = v
        · subst hxv; simp
        · simp only [hxu, hxv, false_or]
          by_cases hxTV : x ∈ T_V
          · have hxnotIS : x ∉ I_S := Finset.disjoint_right.mp hIS_disj_S (by simp [S, hxTV])
            simp [hxTV, hxnotIS]
          · by_cases hxQ : x ∈ Q <;> simp [hxTV, hxQ]
    have hISQ_sub : I_S ∩ Q ⊆ T_V ∪ Q := Finset.inter_subset_right.trans Finset.subset_union_right
    have hX₁_card : X₁.card + (I_S ∩ Q).card + (T_V ∩ Q).card = T_V.card + Q.card + 2 := by
      have hu_not : u ∉ insert v ((T_V ∪ Q) \ (I_S ∩ Q)) := by
        simp [huv_ne, hu_not_TV, huQ]
      have hv_not : v ∉ (T_V ∪ Q) \ (I_S ∩ Q) := by simp [hv_not_TV, hvQ]
      have hc1 : X₁.card = ((T_V ∪ Q) \ (I_S ∩ Q)).card + 2 := by
        rw [hX₁_eq, Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hv_not]
      have hc2 := Finset.card_sdiff_add_card_eq_card hISQ_sub
      have hc3 := Finset.card_union_add_card_inter T_V Q
      omega
    by_cases hTQ_sub : T_V ⊆ Q
    · have hTQ_eq : T_V ∩ Q = T_V := Finset.inter_eq_left.mpr hTQ_sub
      have hIRT_empty : I_R ∩ T_V = ∅ := by
        rw [Finset.eq_empty_iff_forall_notMem]
        intro x hx
        obtain ⟨hxIR, hxTV⟩ := Finset.mem_inter.mp hx
        exact (Finset.mem_filter.mp hxIR).2.1 (by simp [R, hTQ_sub hxTV])
      have hIRT_sdiff : I_R \ T_V = I_R := by
        rw [Finset.sdiff_eq_self_iff_disjoint]
        exact Finset.disjoint_iff_inter_eq_empty.mpr hIRT_empty
      have hinter_sub : I_S ∩ I_R ⊆ (I_S.erase w) \ (I_S ∩ Q) := by
        intro x hx
        obtain ⟨hxIS, hxIR⟩ := Finset.mem_inter.mp hx
        have hxnotR := (Finset.mem_filter.mp hxIR).2.1
        have hxw : x ≠ w := fun h ↦ hxnotR (by simp [R, h])
        have hxnotQ : x ∉ Q := fun h ↦ hxnotR (by simp [R, h])
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_erase.mpr ⟨hxw, hxIS⟩, by simp [hxnotQ]⟩
      have hc_er : ((I_S.erase w) \ (I_S ∩ Q)).card + (I_S ∩ Q).card + 1 = I_S.card := by
        have hsub_er : I_S ∩ Q ⊆ I_S.erase w := fun x hx ↦ by
          obtain ⟨hxIS, hxQ⟩ := Finset.mem_inter.mp hx
          exact Finset.mem_erase.mpr ⟨fun h ↦ hwQ (h ▸ hxQ), hxIS⟩
        have hc1 := Finset.card_sdiff_add_card_eq_card hsub_er
        have hc2 := Finset.card_erase_add_one hwIS
        omega
      have hle_inter := Finset.card_le_card hinter_sub
      have hle_union : (I_S ∪ I_R).card ≤ IX₁.card := by
        rw [← hIRT_sdiff]; exact Finset.card_le_card hIS_or_IRT_sub
      have hc_ie := Finset.card_union_add_card_inter I_S I_R
      have hX₁_c' : X₁.card + (I_S ∩ Q).card = Q.card + 2 := by
        rw [hTQ_eq] at hX₁_card; omega
      have hmul_X₁ : k * X₁.card + k * (I_S ∩ Q).card = k * Q.card + 2 * k := by
        calc k * X₁.card + k * (I_S ∩ Q).card = k * (X₁.card + (I_S ∩ Q).card) :=
              (Nat.mul_add _ _ _).symm
          _ = k * (Q.card + 2) := by rw [hX₁_c']
          _ = k * Q.card + 2 * k := by rw [Nat.mul_add, Nat.mul_comm k 2]
      have hk_a : 2 * (I_S ∩ Q).card ≤ k * (I_S ∩ Q).card := Nat.mul_le_mul_right _ hk
      have h1 : I_S.card + I_R.card ≤ IX₁.card + ((I_S.erase w) \ (I_S ∩ Q)).card := by omega
      have h2 : IX₁.card + 2 * k + k * (I_S ∩ Q).card ≤ k * Q.card + 2 * k + 1 := by omega
      have h3 : k * tCard + 1 + (k * Q.card + 1) ≤ I_S.card + I_R.card := by omega
      have h4 : ((I_S.erase w) \ (I_S ∩ Q)).card + (I_S ∩ Q).card = k * tCard := by omega
      omega
    · have hTQ_lt : (T_V ∩ Q).card < tCard := by
        have hssub : T_V ∩ Q ⊂ T_V := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.inter_subset_left, fun hEq ↦ hTQ_sub (Finset.inter_eq_left.mp hEq)⟩
        rw [← hTV_card]; exact Finset.card_lt_card hssub
      let Y := insert u (insert v (T_V ∩ Q))
      have hIY_le : (Finset.univ.filter fun x : V ↦
          x ∉ Y ∧ ∀ z : V, z ∉ Y → ¬ G.Adj x z).card ≤ k * (T_V ∩ Q).card := by
        rw [← isolatedCount_eq_card_filter]
        exact hmin_V (T_V ∩ Q) (by simp [hu_not_TV]) (by simp [hv_not_TV]) hTQ_lt
      have hinter_sub_IY : I_S ∩ (I_R \ T_V) ⊆
          Finset.univ.filter (fun x : V ↦ x ∉ Y ∧ ∀ z : V, z ∉ Y → ¬ G.Adj x z) := by
        intro x hx
        obtain ⟨hxIS, hxIRT⟩ := Finset.mem_inter.mp hx
        obtain ⟨hxIR, _⟩ := Finset.mem_sdiff.mp hxIRT
        obtain ⟨hxnotS, hxnoS⟩ := (hIS_mem x).mp hxIS
        obtain ⟨_, hxnotR, hxnoR⟩ := Finset.mem_filter.mp hxIR
        rw [Finset.mem_filter]
        have hxnotY : x ∉ Y := fun hxY ↦ hxnotS (by
          simp only [Y, Finset.mem_insert, Finset.mem_inter] at hxY ⊢; tauto)
        refine ⟨Finset.mem_univ _, hxnotY, fun z hzY hadj ↦ ?_⟩
        have hzS : z ∈ S := by by_contra h; exact hxnoS z h hadj
        have hzR : z ∈ R := by by_contra h; exact hxnoR z h hadj
        simp only [S, Finset.mem_insert] at hzS
        rcases hzS with rfl | rfl | hzTV
        · exact hzY (by simp [Y])
        · exact hzY (by simp [Y])
        · simp only [R, Finset.mem_insert] at hzR
          rcases hzR with rfl | rfl | rfl | hzQ
          · exact hzY (by simp [Y])
          · exact hzY (by simp [Y])
          · exact hw_not_TV hzTV
          · exact hzY (by simp [Y, hzTV, hzQ])
      have hle_X₁ := Finset.card_le_card hIS_or_IRT_sub
      have hle_Y := (Finset.card_le_card hinter_sub_IY).trans hIY_le
      have hc_ie := Finset.card_union_add_card_inter I_S (I_R \ T_V)
      have hc_sdiff := Finset.card_sdiff_add_card_inter I_R T_V
      have hmul_X₁ : k * X₁.card + k * (I_S ∩ Q).card + k * (T_V ∩ Q).card =
          k * tCard + k * Q.card + 2 * k := by
        calc k * X₁.card + k * (I_S ∩ Q).card + k * (T_V ∩ Q).card =
              k * (X₁.card + (I_S ∩ Q).card + (T_V ∩ Q).card) := by
              simp [Nat.mul_add, Nat.add_assoc]
          _ = k * (T_V.card + Q.card + 2) := by rw [hX₁_card]
          _ = k * tCard + k * Q.card + 2 * k := by
              rw [hTV_card, Nat.mul_add, Nat.mul_add, Nat.mul_comm k 2]
      have hk_a : 2 * (I_S ∩ Q).card ≤ k * (I_S ∩ Q).card := Nat.mul_le_mul_right _ hk
      have h1 : I_S.card + I_R.card ≤ IX₁.card + k * (T_V ∩ Q).card + (I_R ∩ T_V).card := by omega
      have h2 : IX₁.card + k * (T_V ∩ Q).card + 2 * k + k * (I_S ∩ Q).card ≤
          k * tCard + k * Q.card + 2 * k + 1 := by omega
      omega
  · have hb_pos : 1 ≤ (I_R ∩ T_V).card := by omega
    by_cases hb1 : (I_R ∩ T_V).card = 1
    · have ha0 : I_S ∩ Q = ∅ := Finset.card_eq_zero.mp (by omega)
      obtain ⟨z, hz_mem⟩ := Finset.card_eq_one.mp hb1
      have hz_in : z ∈ I_R ∩ T_V := hz_mem ▸ Finset.mem_singleton_self z
      obtain ⟨hzIR, hzTV⟩ := Finset.mem_inter.mp hz_in
      obtain ⟨_, _, hznoR⟩ := Finset.mem_filter.mp hzIR
      let T' := T_V.erase z
      have hc_T' : T'.card + 1 = T_V.card := Finset.card_erase_add_one hzTV
      have hT'_lt : T'.card < tCard := by omega
      have huT' : u ∉ T' := fun h ↦ hu_not_TV (Finset.mem_of_mem_erase h)
      have hvT' : v ∉ T' := fun h ↦ hv_not_TV (Finset.mem_of_mem_erase h)
      have hIS_er_sub : I_S.erase w ⊆ Finset.univ.filter
          (fun x : V ↦ x ∉ insert u (insert v T') ∧
            ∀ y : V, y ∉ insert u (insert v T') → ¬ G.Adj x y) := by
        intro x hx
        obtain ⟨hxw, hxIS⟩ := Finset.mem_erase.mp hx
        obtain ⟨hxnotS, hxnoS⟩ := (hIS_mem x).mp hxIS
        have hxnotS' : x ∉ insert u (insert v T') := fun h ↦ hxnotS (by
          simp only [Finset.mem_insert] at h ⊢
          rcases h with rfl | rfl | hxT'
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Finset.mem_of_mem_erase hxT')))
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, hxnotS', fun y hyS' hadj ↦ ?_⟩
        have hyS : y ∈ S := by by_contra h; exact hxnoS y h hadj
        simp only [S, Finset.mem_insert] at hyS
        rcases hyS with rfl | rfl | hyTV
        · exact hyS' (by simp)
        · exact hyS' (by simp)
        · have hyz : y = z := by
            by_contra hyz
            exact hyS' (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
              (Finset.mem_erase.mpr ⟨hyz, hyTV⟩)))
          subst hyz
          have hxnotR : x ∉ R := by
            simp only [R, Finset.mem_insert]
            rintro (rfl | rfl | rfl | hxQ)
            · exact hxnotS (by simp)
            · exact hxnotS (by simp)
            · exact hxw rfl
            · have hm : x ∈ I_S ∩ Q := Finset.mem_inter.mpr ⟨hxIS, hxQ⟩
              rw [ha0] at hm; exact Finset.notMem_empty x hm
          exact hznoR x hxnotR hadj.symm
      have hle1 : (I_S.erase w).card ≤ isolatedCount G (insert u (insert v T')) := by
        rw [isolatedCount_eq_card_filter]; exact Finset.card_le_card hIS_er_sub
      have hle2 := hmin_V T' huT' hvT' hT'_lt
      have hc_er := Finset.card_erase_add_one hwIS
      have hmul_T' : k * tCard = k * T'.card + k := by
        rw [← hTV_card, ← hc_T', Nat.mul_add, Nat.mul_one]
      omega
    · have hb_ge2 : 2 ≤ (I_R ∩ T_V).card := by omega
      have hTQ_lt : (T_V ∩ Q).card < tCard := by
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (I_R ∩ T_V).card)
        obtain ⟨hzIR, hzTV⟩ := Finset.mem_inter.mp hz
        have hznotQ : z ∉ Q := fun hzQ ↦ (Finset.mem_filter.mp hzIR).2.1 (by simp [R, hzQ])
        have hssub : T_V ∩ Q ⊂ T_V := Finset.ssubset_iff_subset_ne.mpr
          ⟨Finset.inter_subset_left, fun hEq ↦ hznotQ (Finset.mem_inter.mp (hEq ▸ hzTV)).2⟩
        rw [← hTV_card]; exact Finset.card_lt_card hssub
      let X₂ : Finset V := R ∪ (T_V \ I_R)
      let IX₂ := Finset.univ.filter fun x : V ↦ x ∉ X₂ ∧ ∀ z : V, z ∉ X₂ → ¬ G.Adj x z
      have hIR_or_ISQ_sub : I_R ∪ ((I_S.erase w) \ Q) ⊆ IX₂ := by
        intro x hx
        rw [Finset.mem_filter]
        rcases Finset.mem_union.mp hx with hxIR | hxISQ
        · obtain ⟨_, hxnotR, hxnoR⟩ := Finset.mem_filter.mp hxIR
          refine ⟨Finset.mem_univ _, by simp [X₂, hxnotR, hxIR], fun z hzX₂ hadj ↦ ?_⟩
          exact hxnoR z (fun hzR ↦ hzX₂ (Finset.mem_union_left _ hzR)) hadj
        · obtain ⟨hxISw, hxnotQ⟩ := Finset.mem_sdiff.mp hxISQ
          obtain ⟨hxw, hxIS⟩ := Finset.mem_erase.mp hxISw
          obtain ⟨hxnotS, hxnoS⟩ := (hIS_mem x).mp hxIS
          have hxnotR : x ∉ R := by
            simp only [R, Finset.mem_insert]
            rintro (rfl | rfl | rfl | hxQ)
            · exact hxnotS (by simp)
            · exact hxnotS (by simp)
            · exact hxw rfl
            · exact hxnotQ hxQ
          have hxnotTV : x ∉ T_V := fun h ↦ hxnotS (by simp [h])
          refine ⟨Finset.mem_univ _, by simp [X₂, hxnotR, hxnotTV], fun z hzX₂ hadj ↦ ?_⟩
          have hzS : z ∈ S := by by_contra h; exact hxnoS z h hadj
          simp only [S, Finset.mem_insert] at hzS
          rcases hzS with rfl | rfl | hzTV
          · exact hzX₂ (Finset.mem_union_left _ (by simp [R]))
          · exact hzX₂ (Finset.mem_union_left _ (by simp [R]))
          · have hzIR : z ∈ I_R := by
              by_contra hznotIR
              exact hzX₂ (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨hzTV, hznotIR⟩))
            exact (Finset.mem_filter.mp hzIR).2.2 x hxnotR hadj.symm
      have hX₂_not_univ : X₂ ≠ Finset.univ := by
        intro hXu
        obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < I_R.card)
        have hx₀_IX₂ : x₀ ∈ IX₂ := hIR_or_ISQ_sub (Finset.mem_union_left _ hx₀)
        exact (Finset.mem_filter.mp hx₀_IX₂).2.1 (hXu ▸ Finset.mem_univ x₀)
      have hX₂_not_indep : ¬ G.IsIndepSet (X₂ : Set V) := fun hind ↦
        hind (Finset.mem_union_left _ (by simp [R]))
          (Finset.mem_union_left _ (by simp [R])) huv_ne huv
      have hCEK_X₂ : IX₂.card + 2 * k ≤ k * X₂.card + 1 := by
        rw [← isolatedCount_eq_card_filter]; exact (hCEK X₂ hX₂_not_univ).2 hX₂_not_indep
      have hX₂_eq : X₂ = insert u (insert v (insert w ((T_V ∪ Q) \ (I_R ∩ T_V)))) := by
        ext x
        simp only [X₂, R, Finset.mem_union, Finset.mem_insert, Finset.mem_sdiff, Finset.mem_inter]
        by_cases hxu : x = u
        · subst hxu; simp
        · by_cases hxv : x = v
          · subst hxv; simp
          · by_cases hxw : x = w
            · subst hxw; simp
            · simp only [hxu, hxv, hxw, false_or]
              by_cases hxQ : x ∈ Q
              · have hxnotIR : x ∉ I_R :=
                  Finset.disjoint_right.mp hIR_disj_R (by simp [R, hxQ])
                simp [hxQ, hxnotIR]
              · by_cases hxTV : x ∈ T_V <;> simp [hxQ, hxTV]
      have hIRT_sub : I_R ∩ T_V ⊆ T_V ∪ Q :=
        Finset.inter_subset_right.trans Finset.subset_union_left
      have hX₂_card : X₂.card + (I_R ∩ T_V).card + (T_V ∩ Q).card = T_V.card + Q.card + 3 := by
        have hu_not : u ∉ insert v (insert w ((T_V ∪ Q) \ (I_R ∩ T_V))) := by
          simp [huv_ne, hwu.symm, hu_not_TV, huQ]
        have hv_not : v ∉ insert w ((T_V ∪ Q) \ (I_R ∩ T_V)) := by
          simp [hwv.symm, hv_not_TV, hvQ]
        have hw_not : w ∉ (T_V ∪ Q) \ (I_R ∩ T_V) := by simp [hw_not_TV, hwQ]
        have hc1 : X₂.card = ((T_V ∪ Q) \ (I_R ∩ T_V)).card + 3 := by
          rw [hX₂_eq, Finset.card_insert_of_notMem hu_not,
            Finset.card_insert_of_notMem hv_not, Finset.card_insert_of_notMem hw_not]
        have hc2 := Finset.card_sdiff_add_card_eq_card hIRT_sub
        have hc3 := Finset.card_union_add_card_inter T_V Q
        omega
      let Y := insert u (insert v (T_V ∩ Q))
      have hIY_le : (Finset.univ.filter fun x : V ↦
          x ∉ Y ∧ ∀ z : V, z ∉ Y → ¬ G.Adj x z).card ≤ k * (T_V ∩ Q).card := by
        rw [← isolatedCount_eq_card_filter]
        exact hmin_V (T_V ∩ Q) (by simp [hu_not_TV]) (by simp [hv_not_TV]) hTQ_lt
      have hinter_sub_IY : I_R ∩ ((I_S.erase w) \ Q) ⊆
          Finset.univ.filter (fun x : V ↦ x ∉ Y ∧ ∀ z : V, z ∉ Y → ¬ G.Adj x z) := by
        intro x hx
        obtain ⟨hxIR, hxISQ⟩ := Finset.mem_inter.mp hx
        obtain ⟨hxISw, _⟩ := Finset.mem_sdiff.mp hxISQ
        obtain ⟨_, hxIS⟩ := Finset.mem_erase.mp hxISw
        obtain ⟨hxnotS, hxnoS⟩ := (hIS_mem x).mp hxIS
        obtain ⟨_, _, hxnoR⟩ := Finset.mem_filter.mp hxIR
        rw [Finset.mem_filter]
        have hxnotY : x ∉ Y := fun hxY ↦ hxnotS (by
          simp only [Y, Finset.mem_insert, Finset.mem_inter] at hxY ⊢; tauto)
        refine ⟨Finset.mem_univ _, hxnotY, fun z hzY hadj ↦ ?_⟩
        have hzS : z ∈ S := by by_contra h; exact hxnoS z h hadj
        have hzR : z ∈ R := by by_contra h; exact hxnoR z h hadj
        simp only [S, Finset.mem_insert] at hzS
        rcases hzS with rfl | rfl | hzTV
        · exact hzY (by simp [Y])
        · exact hzY (by simp [Y])
        · simp only [R, Finset.mem_insert] at hzR
          rcases hzR with rfl | rfl | rfl | hzQ
          · exact hzY (by simp [Y])
          · exact hzY (by simp [Y])
          · exact hw_not_TV hzTV
          · exact hzY (by simp [Y, hzTV, hzQ])
      have hc_ISQ : ((I_S.erase w) \ Q).card + (I_S ∩ Q).card + 1 = I_S.card := by
        have hEq_inter : (I_S.erase w) ∩ Q = I_S ∩ Q := by
          ext x; simp only [Finset.mem_inter, Finset.mem_erase]
          exact ⟨fun ⟨⟨_, hxIS⟩, hxQ⟩ ↦ ⟨hxIS, hxQ⟩,
            fun ⟨hxIS, hxQ⟩ ↦ ⟨⟨fun h ↦ hwQ (h ▸ hxQ), hxIS⟩, hxQ⟩⟩
        have hc1 := Finset.card_sdiff_add_card_inter (I_S.erase w) Q
        have hc2 := Finset.card_erase_add_one hwIS
        rw [hEq_inter] at hc1; omega
      have hle_X₂ := Finset.card_le_card hIR_or_ISQ_sub
      have hle_Y := (Finset.card_le_card hinter_sub_IY).trans hIY_le
      have hc_ie := Finset.card_union_add_card_inter I_R ((I_S.erase w) \ Q)
      have hmul_X₂ : k * X₂.card + k * (I_R ∩ T_V).card + k * (T_V ∩ Q).card =
          k * tCard + k * Q.card + 3 * k := by
        calc k * X₂.card + k * (I_R ∩ T_V).card + k * (T_V ∩ Q).card =
              k * (X₂.card + (I_R ∩ T_V).card + (T_V ∩ Q).card) := by
              simp [Nat.mul_add, Nat.add_assoc]
          _ = k * (T_V.card + Q.card + 3) := by rw [hX₂_card]
          _ = k * tCard + k * Q.card + 3 * k := by
              rw [hTV_card, Nat.mul_add, Nat.mul_add, Nat.mul_comm k 3]
      have hk_bm1 : 2 * ((I_R ∩ T_V).card - 1) ≤ k * ((I_R ∩ T_V).card - 1) :=
        Nat.mul_le_mul_right _ hk
      have hk_b_split : k * (I_R ∩ T_V).card = k * ((I_R ∩ T_V).card - 1) + k := by
        have hb_eq : (I_R ∩ T_V).card = ((I_R ∩ T_V).card - 1) + 1 := by omega
        conv_lhs => rw [hb_eq]
        rw [Nat.mul_add, Nat.mul_one]
      have h1 : I_R.card + ((I_S.erase w) \ Q).card ≤ IX₂.card + k * (T_V ∩ Q).card := by omega
      have h2 : IX₂.card + k * (T_V ∩ Q).card + 2 * k + k * (I_R ∩ T_V).card ≤
          k * tCard + k * Q.card + 3 * k + 1 := by omega
      have h3 : (I_S.erase w \ Q).card + (I_S ∩ Q).card = k * tCard := by omega
      have h4 : k * tCard + k * Q.card + 1 + 2 * k + k * (I_R ∩ T_V).card ≤
          k * tCard + k * Q.card + 3 * k + 1 + (I_S ∩ Q).card := by omega
      omega

/-- **Chen–Egawa–Kano Star-Factor Edge-Covering Theorem** ($k \ge 2$): a finite simple graph $G$
has an $S(k)$-factor in which a component isomorphic to $K_{1,1}$ or $K_{1,2}$ contains any given
edge if and only if for every proper subset $S \subset V(G)$, $i(G - S) \le k |S|$ when $G[S]$ is
empty and $i(G - S) + 2 k \le k |S| + 1$ otherwise. -/
theorem hasStarFactorWithEdgeInK11OrK12_iff [Fintype V] {k : ℕ} (hk : 2 ≤ k) (G : SimpleGraph V) :
    HasStarFactorWithEdgeInK11OrK12 k G ↔
      ∀ S : Finset V, S ≠ Finset.univ →
        ((G.IsIndepSet (S : Set V) → isolatedCount G S ≤ k * S.card) ∧
         (¬ G.IsIndepSet (S : Set V) → isolatedCount G S + 2 * k ≤ k * S.card + 1)) := by
  classical
  refine ⟨cek_necessity, fun hCEK ↦ ?_⟩
  rw [hasStarFactorWithEdgeInK11OrK12_iff_def]
  have hAK_G : ∀ T : Finset V, isolatedCount G T ≤ k * T.card := by
    intro T
    by_cases hT_univ : T = Finset.univ
    · rw [hT_univ, isolatedCount_univ]; simp
    · by_cases hind : G.IsIndepSet (T : Set V)
      · exact (hCEK T hT_univ).1 hind
      · have h := (hCEK T hT_univ).2 hind; omega
  refine ⟨exists_isStarFactor_of_forall_isolatedCount_le hk G hAK_G, fun u v huv ↦ ?_⟩
  let A2 : Set V := {u, v}
  by_cases hAK2 : ∀ T : Finset ↥A2ᶜ, isolatedCount (G.induce A2ᶜ) T ≤ k * T.card
  · refine exists_starFactor_covering_of_induce hk huv (Or.inl rfl) (Or.inr rfl)
      (Or.inl (Set.ncard_pair huv.ne)) (Or.inl rfl)
      (fun x hx hxu ↦ by
        rcases hx with rfl | rfl
        · exact (hxu rfl).elim
        · exact huv.symm)
      (exists_isStarFactor_of_forall_isolatedCount_le hk _ hAK2)
  · push Not at hAK2
    obtain ⟨T₀, hT₀_gt⟩ := hAK2
    let badTs : Finset (Finset ↥A2ᶜ) := Finset.univ.filter fun X ↦
      k * X.card < isolatedCount (G.induce A2ᶜ) X
    have hT₀_bad : T₀ ∈ badTs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hT₀_gt⟩
    obtain ⟨T, hT_bad, hT_min⟩ := Finset.exists_min_image badTs Finset.card ⟨T₀, hT₀_bad⟩
    have hT_gt : k * T.card < isolatedCount (G.induce A2ᶜ) T := (Finset.mem_filter.mp hT_bad).2
    have hmin_le : ∀ X : Finset ↥A2ᶜ, X.card < T.card →
        isolatedCount (G.induce A2ᶜ) X ≤ k * X.card := by
      intro X hlt; by_contra hgt
      exact Nat.not_le.mpr hlt (hT_min X (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩))
    let T_V : Finset V := T.image Subtype.val
    let S : Finset V := insert u (insert v T_V)
    have huv_ne : u ≠ v := G.ne_of_adj huv
    have hu_not_TV : u ∉ T_V := fun h ↦ by
      obtain ⟨⟨x, hxA⟩, _, hxEq⟩ := Finset.mem_image.mp h
      exact hxA (by simpa [A2] using congrArg (· ∈ A2) (hxEq : x = u))
    have hv_not_TV : v ∉ T_V := fun h ↦ by
      obtain ⟨⟨x, hxA⟩, _, hxEq⟩ := Finset.mem_image.mp h
      exact hxA (by simpa [A2] using congrArg (· ∈ A2) (hxEq : x = v))
    have hTV_card : T_V.card = T.card := Finset.card_image_of_injective _ Subtype.val_injective
    have hS_card : S.card = T.card + 2 := by
      have hu_not : u ∉ insert v T_V := by simp [huv_ne, hu_not_TV]
      rw [Finset.card_insert_of_notMem hu_not, Finset.card_insert_of_notMem hv_not_TV, hTV_card]
    have hS_iff : ∀ x : V, x ∈ S ↔ x ∈ A2 ∨ ∃ hx : x ∈ A2ᶜ, (⟨x, hx⟩ : ↥A2ᶜ) ∈ T := by
      intro x
      simp only [S, T_V, A2, Finset.mem_insert, Finset.mem_image, Set.mem_insert_iff,
        Set.mem_singleton_iff]
      exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl (Or.inl h)) (fun h ↦ h.elim
          (fun h ↦ Or.inl (Or.inr h)) (fun ⟨y, hyT, hyx⟩ ↦ Or.inr ⟨hyx ▸ y.2, hyx ▸ hyT⟩)),
        fun h ↦ h.elim (fun h ↦ h.elim Or.inl (fun h ↦ Or.inr (Or.inl h)))
          (fun ⟨hx, hxT⟩ ↦ Or.inr (Or.inr ⟨⟨x, hx⟩, hxT, rfl⟩))⟩
    have hiso_eq : isolatedCount (G.induce A2ᶜ) T = isolatedCount G S :=
      isolatedCount_induce_compl_eq T S hS_iff
    have hS_not_univ : S ≠ Finset.univ := fun hSu ↦ by
      rw [hiso_eq, hSu, isolatedCount_univ] at hT_gt; omega
    have hS_not_indep : ¬ G.IsIndepSet (S : Set V) := fun hind ↦
      hind (by simp [S]) (by simp [S]) huv_ne huv
    have hCEK_S := (hCEK S hS_not_univ).2 hS_not_indep
    have hmul_S : k * S.card = k * T.card + 2 * k := by
      rw [hS_card, Nat.mul_add, Nat.mul_comm k 2]
    have hiso_exact : isolatedCount G S = k * T.card + 1 := by omega
    have hmin_V : ∀ U : Finset V, u ∉ U → v ∉ U → U.card < T.card →
        isolatedCount G (insert u (insert v U)) ≤ k * U.card := by
      intro U huU hvU hU_lt
      let U' : Finset ↥A2ᶜ := Finset.univ.filter fun y ↦ y.1 ∈ U
      have hU'_card : U'.card = U.card := by
        apply Finset.card_bij (fun y _ ↦ y.1)
        · exact fun y hy ↦ (Finset.mem_filter.mp hy).2
        · exact fun _ _ _ _ h ↦ Subtype.ext h
        · intro x hxU
          have hxA2 : x ∈ A2ᶜ := by
            rintro (hxu | hxv)
            · exact huU (hxu ▸ hxU)
            · exact hvU (hxv ▸ hxU)
          exact ⟨⟨x, hxA2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxU⟩, rfl⟩
      have hiffU : ∀ x : V, x ∈ insert u (insert v U) ↔
          x ∈ A2 ∨ ∃ hx : x ∈ A2ᶜ, (⟨x, hx⟩ : ↥A2ᶜ) ∈ U' := by
        intro x
        simp only [A2, U', Finset.mem_insert, Set.mem_insert_iff, Set.mem_singleton_iff,
          Finset.mem_filter, Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | rfl | hxU)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inl (Or.inr rfl)
          · have hxA2 : x ∈ A2ᶜ := by
              rintro (hxu | hxv)
              · exact huU (hxu ▸ hxU)
              · exact hvU (hxv ▸ hxU)
            exact Or.inr ⟨hxA2, hxU⟩
        · rintro ((rfl | rfl) | ⟨_, hxU⟩)
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr hxU)
      rw [← isolatedCount_induce_compl_eq U' _ hiffU, ← hU'_card]
      exact hmin_le U' (hU'_card ▸ hU_lt)
    let I_S := Finset.univ.filter fun x : V ↦ x ∉ S ∧ ∀ z : V, z ∉ S → ¬ G.Adj x z
    have hcIS : I_S.card = k * T.card + 1 := by
      rw [← hiso_exact, isolatedCount_eq_card_filter]
    have hex_leaf : ∃ w ∈ I_S, G.Adj u w ∨ G.Adj v w := by
      by_contra! hnone
      have hIS_sub : I_S ⊆ Finset.univ.filter
          (fun x : V ↦ x ∉ T_V ∧ ∀ z : V, z ∉ T_V → ¬ G.Adj x z) := by
        intro x hx
        obtain ⟨_, hxS, hxno⟩ := Finset.mem_filter.mp hx
        rw [Finset.mem_filter]
        refine ⟨Finset.mem_univ _, fun hxTV ↦ hxS (by simp [S, hxTV]), fun z hzTV hadj ↦ ?_⟩
        by_cases hzu : z = u
        · subst hzu; exact (hnone x hx).1 hadj.symm
        · by_cases hzv : z = v
          · subst hzv; exact (hnone x hx).2 hadj.symm
          · exact hxno z (by simp [S, hzu, hzv, hzTV]) hadj
      have hTV_iso : I_S.card ≤ isolatedCount G T_V := by
        rw [isolatedCount_eq_card_filter]; exact Finset.card_le_card hIS_sub
      have hAK_TV : isolatedCount G T_V ≤ k * T.card := by
        rw [← hTV_card]; exact hAK_G T_V
      omega
    obtain ⟨w, hwIS, hw_adj⟩ := hex_leaf
    obtain ⟨_, hw_not_S, _⟩ := Finset.mem_filter.mp hwIS
    have hwu : w ≠ u := fun h ↦ hw_not_S (by simp [S, h])
    have hwv : w ≠ v := fun h ↦ hw_not_S (by simp [S, h])
    have hw_not_TV : w ∉ T_V := fun h ↦ hw_not_S (by simp [S, h])
    let A3 : Set V := {u, v, w}
    have hA3_card : A3.ncard = 3 := by
      have hw_not_uv : w ∉ ({u, v} : Set V) := by simp [hwu, hwv]
      have hA3_eq : A3 = insert w ({u, v} : Set V) := by
        ext x; simp [A3, or_left_comm, or_comm]
      rw [hA3_eq, Set.ncard_insert_of_notMem hw_not_uv, Set.ncard_pair huv_ne]
    have hAK3 := cek_ak_after_k12 hk G hCEK huv hwu hwv hTV_card hu_not_TV hv_not_TV
      hw_not_TV (fun x ↦ by simp [I_S, S]) hcIS hwIS hmin_V
    rcases hw_adj with huw | hvw
    · refine exists_starFactor_covering_of_induce hk huv (Or.inl rfl) (Or.inr (Or.inl rfl))
        (Or.inr hA3_card) (Or.inl rfl)
        (fun x hx hxu ↦ by
          rcases hx with rfl | rfl | rfl
          · exact (hxu rfl).elim
          · exact huv.symm
          · exact huw.symm)
        (exists_isStarFactor_of_forall_isolatedCount_le hk _ hAK3)
    · refine exists_starFactor_covering_of_induce hk huv (Or.inl rfl) (Or.inr (Or.inl rfl))
        (Or.inr hA3_card) (Or.inr rfl)
        (fun x hx hxv ↦ by
          rcases hx with rfl | rfl | rfl
          · exact huv
          · exact (hxv rfl).elim
          · exact hvw.symm)
        (exists_isStarFactor_of_forall_isolatedCount_le hk _ hAK3)

/-- **Violator and Partition Extraction Lemma**: if a finite graph $G$ with no isolated vertices
fails `HasStarFactorWithEdgeInK11OrK12 k G` ($k \ge 2$), then there exist a proper subset $S$ of
size $s = |S| \ge 1$ and a vertex partition $V = S \sqcup V_1 \sqcup V_2$ such that no vertex of
$V_1$ is adjacent to any vertex outside $S$, where either:
1. $G[S]$ is empty (`G.IsIndepSet S`), $s \ge 1$, $|V_1| = k s + 1$,
   $|V_2| = |V| - (k + 1) s - 1$, and $|V| \ge (k + 1) s + 1$; or
2. $G[S]$ is non-empty (`¬ G.IsIndepSet S`), $s \ge 2$, $|V_1| = k s - 2 k + 2$,
   $|V_2| = |V| + 2 k - (k + 1) s - 2$, and $|V| + 2 k \ge (k + 1) s + 2$. -/
theorem exists_violator_of_not_hasStarFactorWithEdgeInK11OrK12 [Fintype V] {k : ℕ}
    (hk : 2 ≤ k) (G : SimpleGraph V)
    (hno_iso : ∀ v : V, ∃ w : V, G.Adj v w)
    (hnot : ¬ HasStarFactorWithEdgeInK11OrK12 k G) :
    ∃ (S V₁ V₂ : Finset V),
      Disjoint S V₁ ∧ Disjoint S V₂ ∧ Disjoint V₁ V₂ ∧
      (∀ v : V, v ∈ S ∨ v ∈ V₁ ∨ v ∈ V₂) ∧
      (∀ ⦃x⦄, x ∈ V₁ → ∀ ⦃w⦄, w ∉ S → ¬ G.Adj x w) ∧
      ((G.IsIndepSet (S : Set V) ∧ 1 ≤ S.card ∧ V₁.card = k * S.card + 1 ∧
          V₂.card = Fintype.card V - (k + 1) * S.card - 1 ∧
          (k + 1) * S.card + 1 ≤ Fintype.card V) ∨
       (¬ G.IsIndepSet (S : Set V) ∧ 2 ≤ S.card ∧ V₁.card = k * S.card - 2 * k + 2 ∧
          V₂.card = Fintype.card V + 2 * k - (k + 1) * S.card - 2 ∧
          (k + 1) * S.card + 2 ≤ Fintype.card V + 2 * k)) := by
  classical
  rw [hasStarFactorWithEdgeInK11OrK12_iff hk G] at hnot
  have hex : ∃ S : Finset V, S ≠ Finset.univ ∧
      ((G.IsIndepSet (S : Set V) ∧ k * S.card < isolatedCount G S) ∨
       (¬ G.IsIndepSet (S : Set V) ∧ k * S.card + 1 < isolatedCount G S + 2 * k)) := by
    by_contra hall
    refine hnot fun S hS ↦ ⟨fun hind ↦ ?_, fun hnind ↦ ?_⟩
    · by_contra hgt
      exact hall ⟨S, hS, Or.inl ⟨hind, by omega⟩⟩
    · by_contra hgt
      exact hall ⟨S, hS, Or.inr ⟨hnind, by omega⟩⟩
  obtain ⟨S, _, hS_cases⟩ := hex
  have hS_pos : 1 ≤ S.card := by
    by_contra hS0
    have hSe : S = ∅ := Finset.card_eq_zero.mp (by omega)
    subst hSe
    have hiso0 : isolatedCount G ∅ = 0 := by
      rw [isolatedCount_eq_card_filter, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro v hv; obtain ⟨w, hvw⟩ := hno_iso v
      exact (Finset.mem_filter.mp hv).2.2 w (Finset.notMem_empty w) hvw
    have hind0 : G.IsIndepSet ((∅ : Finset V) : Set V) := by simp [SimpleGraph.IsIndepSet]
    rcases hS_cases with ⟨_, hgt⟩ | ⟨hnind, _⟩
    · rw [hiso0] at hgt; simp at hgt
    · exact hnind hind0
  let I_S := Finset.univ.filter fun v : V ↦ v ∉ S ∧ ∀ w : V, w ∉ S → ¬ G.Adj v w
  have hiso_I : isolatedCount G S = I_S.card := by rw [isolatedCount_eq_card_filter]
  have hIS_disj_S : Disjoint S I_S :=
    Finset.disjoint_right.mpr fun x hx hxS ↦ (Finset.mem_filter.mp hx).2.1 hxS
  have hbuild : ∀ m : ℕ, m ≤ I_S.card →
      ∃ V₁ V₂ : Finset V,
        V₁.card = m ∧ V₂.card = Fintype.card V - S.card - m ∧
        Disjoint S V₁ ∧ Disjoint S V₂ ∧ Disjoint V₁ V₂ ∧
        (∀ v : V, v ∈ S ∨ v ∈ V₁ ∨ v ∈ V₂) ∧
        (∀ ⦃x⦄, x ∈ V₁ → ∀ ⦃w⦄, w ∉ S → ¬ G.Adj x w) ∧
        S.card + m ≤ Fintype.card V := by
    intro m hm
    obtain ⟨V₁, hV₁_sub, hV₁_card⟩ := Finset.exists_subset_card_eq hm
    let V₂ := Finset.univ \ (S ∪ V₁)
    have hSV₁ : Disjoint S V₁ := hIS_disj_S.mono_right hV₁_sub
    have hSV₂ : Disjoint S V₂ := Finset.disjoint_sdiff.mono_left Finset.subset_union_left
    have hV₁V₂ : Disjoint V₁ V₂ := Finset.disjoint_sdiff.mono_left Finset.subset_union_right
    have hunion : S ∪ V₁ ∪ V₂ = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
    have hcov : ∀ v : V, v ∈ S ∨ v ∈ V₁ ∨ v ∈ V₂ := fun v ↦ by
      have hv : v ∈ S ∪ V₁ ∪ V₂ := hunion.symm ▸ Finset.mem_univ v
      simpa [Finset.mem_union, or_assoc] using hv
    have hiso_V₁ : ∀ ⦃x⦄, x ∈ V₁ → ∀ ⦃w⦄, w ∉ S → ¬ G.Adj x w := fun x hx w hwS ↦
      (Finset.mem_filter.mp (hV₁_sub hx)).2.2 w hwS
    have hc_SV₁ : (S ∪ V₁).card = S.card + m := by
      rw [Finset.card_union_of_disjoint hSV₁, hV₁_card]
    have hle_univ : S.card + m ≤ Fintype.card V := by
      have hle := Finset.card_le_univ (S ∪ V₁)
      omega
    have hV₂_card : V₂.card = Fintype.card V - S.card - m := by
      have hsum : (S ∪ V₁ ∪ V₂).card = Fintype.card V := by rw [hunion, Finset.card_univ]
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hSV₂, hV₁V₂⟩),
        hc_SV₁] at hsum
      omega
    exact ⟨V₁, V₂, hV₁_card, hV₂_card, hSV₁, hSV₂, hV₁V₂, hcov, hiso_V₁, hle_univ⟩
  rcases hS_cases with ⟨hind, hgt⟩ | ⟨hnind, hgt⟩
  · rw [hiso_I] at hgt
    obtain ⟨V₁, V₂, hV₁_c, hV₂_c, h1, h2, h3, h4, h5, hle_n⟩ :=
      hbuild (k * S.card + 1) (by omega)
    have hmul : (k + 1) * S.card = k * S.card + S.card := by rw [Nat.add_mul, Nat.one_mul]
    refine ⟨S, V₁, V₂, h1, h2, h3, h4, h5, Or.inl ⟨hind, hS_pos, hV₁_c, ?_, by omega⟩⟩
    omega
  · rw [hiso_I] at hgt
    have hS2 : 2 ≤ S.card := by
      by_contra hlt2
      have hS1 : S.card = 1 := by omega
      obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp hS1
      refine hnind ?_
      intro a ha b hb hne _
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at ha hb
      exact (hne (ha.trans hb.symm)).elim
    have h2k_le : 2 * k ≤ k * S.card := by
      calc 2 * k = k * 2 := Nat.mul_comm 2 k
        _ ≤ k * S.card := Nat.mul_le_mul_left k hS2
    obtain ⟨V₁, V₂, hV₁_c, hV₂_c, h1, h2, h3, h4, h5, hle_n⟩ :=
      hbuild (k * S.card - 2 * k + 2) (by omega)
    have hmul : (k + 1) * S.card = k * S.card + S.card := by rw [Nat.add_mul, Nat.one_mul]
    refine ⟨S, V₁, V₂, h1, h2, h3, h4, h5, Or.inr ⟨hnind, hS2, hV₁_c, ?_, by omega⟩⟩
    omega

end ChenEgawaKano

end Papers.arxiv_2401_12984
