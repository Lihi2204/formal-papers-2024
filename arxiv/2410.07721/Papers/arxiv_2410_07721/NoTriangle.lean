module

public import Papers.arxiv_2410_07721.Basic
public import Papers.arxiv_2410_07721.NeighborhoodStructure
public import Papers.arxiv_2410_07721.NoFourCycle
public import Papers.arxiv_2410_07721.SpectralExtremal

import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Absence of Triangles in $G[U]$

Formalizes `Claim \ref{no triangle}` from Section 3 of `arXiv:2410.07721` (Jing Gao and
Xueliang Li, "The maximum spectral radius of $\theta_{1,3,3}$-free graphs with given size"):
for $m \ge 43$, every nontrivial component of $G^\ast[U]$ is a tree, and hence $G^\ast[U]$
contains no triangle.

## Main declarations

- `Papers.arxiv_2410_07721.no_triangle`: for `m ≥ 43`, every nontrivial component `H` of
  `induceU G uStar` satisfies `(compInduce G uStar H).IsTree`.
- `Papers.arxiv_2410_07721.cliqueFree_three_induceU`: corollary that
  `(induceU G uStar).CliqueFree 3`.

## Source correspondence

Formalizes `Claim \ref{no triangle}` from `main.tex`
(Section 3, lines 310--367).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2410_07721

public section

open SimpleGraph
open scoped Matrix

/-! ### 1. Neighborhood, Eigenvector, and Unicyclic Helpers -/

private lemma nodup6 {α : Type*} {a b c d e f : α} (ha : a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ a ≠ e ∧ a ≠ f)
    (hb : b ≠ c ∧ b ≠ d ∧ b ≠ e ∧ b ≠ f) (hc : c ≠ d ∧ c ≠ e ∧ c ≠ f) (hd : d ≠ e ∧ d ≠ f)
    (he : e ≠ f) : [a, b, c, d, e, f].Nodup := by simp [ha, hb, hc, hd, he]

private lemma supp_val_ne {V : Type*} {G : SimpleGraph V} {uStar : V}
    {H : (induceU G uStar).ConnectedComponent} {x y : H.supp} (h : x ≠ y) : x.1.1 ≠ y.1.1 :=
  fun e ↦ h (Subtype.ext (Subtype.ext e))

private lemma eq_of_eig_symm {r a b : ℝ} (hr : (7 : ℝ) ≤ r) (h : (r + 1) * (a - b) = 0) :
    a = b := by rcases mul_eq_zero.mp h with h1 | h1 <;> linarith

private lemma eig_comp_vert {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {x : V → ℝ} (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) (uStar : V)
    (H : (induceU G uStar).ConnectedComponent) [Fintype H.supp] (u : H.supp) :
    G.adjSpectralRadius * x u.1.1 = x uStar +
      (∑ v ∈ (compInduce G uStar H).neighborFinset u, x v.1.1) +
      ∑ w ∈ (compExtNbrs G uStar H).filter (G.Adj u.1.1), x w := by
  classical
  have heig : G.adjSpectralRadius * x u.1.1 = ∑ z ∈ G.neighborFinset u.1.1, x z := by
    rw [← show ∑ z : V, (if G.Adj u.1.1 z then x z else 0) = G.adjSpectralRadius * x u.1.1
      from by simpa [Matrix.mulVec, dotProduct] using congrFun hx_eig u.1.1, ← Finset.sum_filter]
    exact Finset.sum_congr (by ext z; simp [mem_neighborFinset]) fun _ _ ↦ rfl
  let S₁ : Finset V := ((compInduce G uStar H).neighborFinset u).image fun v : H.supp ↦ v.1.1
  let S₂ : Finset V := (compExtNbrs G uStar H).filter (G.Adj u.1.1)
  have hpart : G.neighborFinset u.1.1 = insert uStar (S₁ ∪ S₂) := by
    ext z; simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      mem_neighborFinset, mem_compExtNbrs_iff, S₁, S₂]
    exact ⟨fun huz ↦ if hzu : z = uStar then .inl hzu else if hadj : G.Adj uStar z then
      .inr (.inl ⟨⟨⟨z, hadj⟩, H.mem_supp_of_adj_mem_supp u.2 huz⟩, huz, rfl⟩) else
      .inr (.inr ⟨⟨hzu, hadj, u.1, u.2, huz⟩, huz⟩),
      fun h ↦ by rcases h with rfl | ⟨v, hv, rfl⟩ | ⟨_, huz⟩; exacts [u.1.2.symm, hv, huz]⟩
  have hdisj : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨v, _, rfl⟩
    exact ((mem_compExtNbrs_iff G uStar H v.1.1).mp (Finset.mem_filter.mp h2).1).2.1 v.1.2
  have hu_not : uStar ∉ S₁ ∪ S₂ := fun h ↦ (Finset.mem_union.mp h).elim
    (fun h1 ↦ let ⟨v, _, hv⟩ := Finset.mem_image.mp h1; v.1.2.ne hv.symm)
    fun h2 ↦ ((mem_compExtNbrs_iff G uStar H uStar).mp (Finset.mem_filter.mp h2).1).1 rfl
  rw [heig, hpart, Finset.sum_insert hu_not, Finset.sum_union hdisj,
    Finset.sum_image fun _ _ _ _ h ↦ Subtype.ext (Subtype.ext h)]; ring

private lemma adj_uStar_of_adj_ext {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {uStar w z : V}
    (heW0 : (G.induce (extVerts G uStar : Set V)).edgeFinset.card = 0)
    (hw : w ∈ extVerts G uStar) (hwz : G.Adj w z) : G.Adj uStar z := by
  classical
  by_contra hna
  have hz_ext : z ∈ extVerts G uStar := (mem_extVerts_iff G uStar z).mpr
    ⟨fun h ↦ ((mem_extVerts_iff G uStar w).mp hw).2 (h ▸ hwz).symm, hna⟩
  have hm : s(⟨w, Finset.mem_coe.mpr hw⟩, ⟨z, Finset.mem_coe.mpr hz_ext⟩) ∈
      (G.induce (extVerts G uStar : Set V)).edgeFinset := SimpleGraph.mem_edgeFinset.mpr hwz
  exact Finset.notMem_empty _ (Finset.card_eq_zero.mp heW0 ▸ hm)

private lemma neighborFinset_eq_pair_of_deg_two {α : Type*} [Fintype α] [DecidableEq α]
    {K : SimpleGraph α} [DecidableRel K.Adj] {a b c : α} (hbc : b ≠ c) (hab : K.Adj a b)
    (hac : K.Adj a c) (hd : K.degree a = 2) : K.neighborFinset a = {b, c} :=
  (Finset.eq_of_subset_of_card_le (fun _ hz ↦ (Finset.mem_insert.mp hz).elim
    (· ▸ (K.mem_neighborFinset a _).mpr hab)
    fun hz' ↦ Finset.mem_singleton.mp hz' ▸ (K.mem_neighborFinset a _).mpr hac)
    (by rw [Finset.card_pair hbc, K.card_neighborFinset_eq_degree, hd])).symm

private lemma mem_tri_of_card_eq_three {α : Type*} [Fintype α] {u₁ u₂ u₃ : α}
    (hnd : [u₁, u₂, u₃].Nodup) (hc : Fintype.card α = 3) (u : α) : u = u₁ ∨ u = u₂ ∨ u = u₃ := by
  classical
  have ⟨h12, h13, h23⟩ : u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by simp at hnd; tauto
  have hfin : (Finset.univ : Finset α) = {u₁, u₂, u₃} := (Finset.eq_of_subset_of_card_le
    (Finset.subset_univ _) (by simp [Finset.card_univ, hc, h12, h13, h23])).symm
  simpa using (hfin ▸ Finset.mem_univ u : u ∈ ({u₁, u₂, u₃} : Finset α))

private lemma contra_u_tri_nbr_w {V : Type*} {G : SimpleGraph V} (hfree : theta133.Free G)
    {uStar w y : V} (hw_ne : w ≠ uStar) (hw_na : ¬ G.Adj uStar w)
    {H : (induceU G uStar).ConnectedComponent} {p q r : H.supp} (hpq : p ≠ q) (hpr : p ≠ r)
    (hqr : q ≠ r) (hqr_adj : (compInduce G uStar H).Adj q r)
    (hrp_adj : (compInduce G uStar H).Adj r p) (hpw : G.Adj p.1.1 w)
    (hy_adj : G.Adj uStar y) (hwy : G.Adj w y) (hyp : y ≠ p.1.1) (hyq : y ≠ q.1.1)
    (hyr : y ≠ r.1.1) : False :=
  let hnw : ∀ {z : V}, G.Adj uStar z → z ≠ w := fun hz h ↦ hw_na (h ▸ hz)
  not_theta133_free_of_paths uStar p.1.1 y w q.1.1 r.1.1
    (nodup6 ⟨p.1.2.ne, hy_adj.ne, hw_ne.symm, q.1.2.ne, r.1.2.ne⟩
      ⟨hyp.symm, hnw p.1.2, supp_val_ne hpq, supp_val_ne hpr⟩
      ⟨hnw hy_adj, hyq, hyr⟩ ⟨(hnw q.1.2).symm, (hnw r.1.2).symm⟩ (supp_val_ne hqr))
    p.1.2 hy_adj hwy.symm hpw.symm q.1.2 hqr_adj hrp_adj hfree

private lemma neighborFinset_subset_tri_of_mem_compExtNbrs {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hfree : theta133.Free G) {uStar : V}
    (heW0 : (G.induce (extVerts G uStar : Set V)).edgeFinset.card = 0)
    {H : (induceU G uStar).ConnectedComponent} {u₁ u₂ u₃ : H.supp} (hu123 : [u₁, u₂, u₃].Nodup)
    (h12 : (compInduce G uStar H).Adj u₁ u₂) (h23 : (compInduce G uStar H).Adj u₂ u₃)
    (h31 : (compInduce G uStar H).Adj u₃ u₁) (hsupp_eq : ∀ u : H.supp, u = u₁ ∨ u = u₂ ∨ u = u₃)
    {w : V} (hw : w ∈ compExtNbrs G uStar H) : G.neighborFinset w ⊆ {u₁.1.1, u₂.1.1, u₃.1.1} := by
  obtain ⟨hw_ne, hw_na, a, ha_supp, haw⟩ := (mem_compExtNbrs_iff G uStar H w).mp hw
  intro v hv; have hwv := (G.mem_neighborFinset w v).mp hv
  have hv_adj := adj_uStar_of_adj_ext heW0 ((mem_extVerts_iff G uStar w).mpr ⟨hw_ne, hw_na⟩) hwv
  by_contra hv_not; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hv_not
  have ⟨h12n, h13n, h23n⟩ : u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by simp at hu123; tauto
  rcases hsupp_eq ⟨a, ha_supp⟩ with ha | ha | ha
  · exact contra_u_tri_nbr_w hfree hw_ne hw_na h12n h13n h23n h23 h31
      (congrArg (·.1.1) ha ▸ haw) hv_adj hwv hv_not.1 hv_not.2.1 hv_not.2.2
  · exact contra_u_tri_nbr_w hfree hw_ne hw_na h23n h12n.symm h13n.symm h31 h12
      (congrArg (·.1.1) ha ▸ haw) hv_adj hwv hv_not.2.1 hv_not.2.2 hv_not.1
  · exact contra_u_tri_nbr_w hfree hw_ne hw_na h13n.symm h23n.symm h12n h12 h23
      (congrArg (·.1.1) ha ▸ haw) hv_adj hwv hv_not.2.2 hv_not.1 hv_not.2.1

/-! ### 2. Excluding $W_{H^\ast} = \emptyset$, $r \ge 3$, and $|W_{H^\ast}| = 1$ -/

section TriSetup
variable {V : Type*} [Fintype V] {m : ℕ} (hm : 43 ≤ m) {G : SimpleGraph V} [DecidableRel G.Adj]
  (hmax : IsMaxSpectralRadiusIn m theta133 G)
  (hbound : (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 ≤ G.adjSpectralRadius) {x : V → ℝ}
  (hx_pos : ∀ v, 0 < x v) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) {uStar : V}
  (hx_ext : ∀ v, x v ≤ x uStar)
  (hnoC4 : ∀ K ∈ nontrivialComps G uStar, ¬ HasCycleFour (compInduce G uStar K))
  (heW0 : (G.induce (extVerts G uStar : Set V)).edgeFinset.card = 0)
include hm hmax hbound hx_pos hx_eig hx_ext hnoC4 heW0

private lemma contra_of_eta_lt_card_edges_sub_one {H : (induceU G uStar).ConnectedComponent}
    [Fintype H.supp] (hH : H ∈ nontrivialComps G uStar)
    (h_lt : eta G uStar x H < (((compInduce G uStar H).edgeFinset.card : ℝ) - 1) * x uStar) :
    False := by
  classical
  let ℋ := nontrivialComps G uStar
  have hsum_er : ∑ K ∈ ℋ.erase H, eta G uStar x K ≤
      ∑ K ∈ ℋ.erase H, ((compInduce G uStar K).edgeSet.ncard : ℝ) * x uStar :=
    Finset.sum_le_sum fun K hK ↦ let hKm := (Finset.mem_erase.mp hK).2
      compInduce_edgeSet_ncard K ▸ eta_le_of_not_hasC4 hmax.free (fun v ↦ (hx_pos v).le) hx_ext K
        ((mem_nontrivialComps_iff G uStar K).mp hKm) (hnoC4 K hKm)
  have h2 : ∑ K ∈ ℋ, ((compInduce G uStar K).edgeSet.ncard : ℝ) * x uStar =
      ((induceU G uStar).edgeFinset.card : ℝ) * x uStar := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, ← card_edgeFinset_induceU_eq_sum_nontrivialComps]
  have h_all : ∑ K ∈ ℋ, eta G uStar x K <
      (((induceU G uStar).edgeFinset.card : ℝ) - 1) * x uStar := by
    rw [← Finset.add_sum_erase ℋ _ hH, compInduce_edgeSet_ncard] at h2
    rw [← Finset.add_sum_erase ℋ (eta G uStar x) hH]; linarith [hx_pos uStar]
  have hineq1 := inequality_one hmax.card_edgeFinset (by omega) hx_pos hx_eig hx_ext hbound
  rw [Nat.cast_eq_zero.mpr heW0, add_zero] at hineq1
  linarith [Finset.sum_nonneg (s := isolatedNbrs G uStar) fun u _ ↦ (hx_pos u).le]

private lemma compExtNbrs_nonempty_of_not_isTree {H : (induceU G uStar).ConnectedComponent}
    (hH : H ∈ nontrivialComps G uStar) (hnotTree : ¬ (compInduce G uStar H).IsTree) :
    (compExtNbrs G uStar H).Nonempty := by
  classical
  by_contra hW_ne; rw [Finset.not_nonempty_iff_eq_empty] at hW_ne; let K := compInduce G uStar H
  obtain ⟨huni, hcard3, u₁, u₂, u₃, hu123, h12, h23, h31, hd1, hd2, hd3, hnbr⟩ :=
    unicyclic_star_plus_edge_of_not_isTree hmax.free (hnoC4 H hH) hnotTree
  have ⟨h12n, h13n, h23n⟩ : u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by simp at hu123; tauto
  have heig1 := eig_comp_vert hx_eig uStar H u₁; have heig2 := eig_comp_vert hx_eig uStar H u₂
  rw [neighborFinset_eq_pair_of_deg_two h23n h12 h31.symm hd1, Finset.sum_pair h23n,
    hW_ne, Finset.filter_empty, Finset.sum_empty, add_zero] at heig1
  rw [neighborFinset_eq_pair_of_deg_two h13n h12.symm h23 hd2, Finset.sum_pair h13n,
    hW_ne, Finset.filter_empty, Finset.sum_empty, add_zero] at heig2
  have hlam := (seven_le_extremal_bound hm).trans hbound
  have hx12 : x u₁.1.1 = x u₂.1.1 := eq_of_eig_symm hlam (by linarith)
  have heta : eta G uStar x H =
      x u₁.1.1 + x u₂.1.1 + ((Fintype.card H.supp : ℝ) - 2) * x u₃.1.1 := by
    rw [eta_eq_sum_compInduce,
      ← Finset.sum_subset (Finset.subset_univ ({u₁, u₂, u₃} : Finset H.supp))]
    · rw [Finset.sum_insert (by simp [h12n, h13n]), Finset.sum_insert (by simp [h23n]),
        Finset.sum_singleton, hd1, hd2, hd3, Nat.cast_sub (by omega)]; norm_num; ring
    · intro v _ hvS; rw [← card_neighborFinset_eq_degree, hnbr v (by simpa using hvS),
        Finset.card_singleton]; norm_num
  have heK : (K.edgeFinset.card : ℝ) = Fintype.card H.supp := by
    exact_mod_cast (isUnicyclic_iff.mp huni).2
  have hc2 : 0 ≤ (Fintype.card H.supp : ℝ) - 2 := by
    linarith [show (3 : ℝ) ≤ Fintype.card H.supp by exact_mod_cast hcard3]
  refine contra_of_eta_lt_card_edges_sub_one hm hmax hbound hx_pos hx_eig hx_ext hnoC4 heW0 hH
    (lt_of_mul_lt_mul_left (a := G.adjSpectralRadius - 1) ?_ (by linarith))
  rw [heta, heK, ← hx12]
  nlinarith [hx_ext u₃.1.1, hx_pos uStar, mul_le_mul_of_nonneg_left (hx_ext u₃.1.1) hc2]

private lemma card_supp_eq_three_of_not_isTree {H : (induceU G uStar).ConnectedComponent}
    [Fintype H.supp] (hH : H ∈ nontrivialComps G uStar)
    (hnotTree : ¬ (compInduce G uStar H).IsTree) {u₁ u₂ u₃ : H.supp}
    (hu123 : [u₁, u₂, u₃].Nodup) (h12 : (compInduce G uStar H).Adj u₁ u₂)
    (h23 : (compInduce G uStar H).Adj u₂ u₃) (h31 : (compInduce G uStar H).Adj u₃ u₁)
    (hnbr : ∀ v : H.supp, v ∉ ({u₁, u₂, u₃} : Set H.supp) →
      (compInduce G uStar H).neighborFinset v = {u₃}) : Fintype.card H.supp = 3 := by
  classical
  let K := compInduce G uStar H; by_contra hne3
  have ⟨h12n, h13n, h23n⟩ : u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by simp at hu123; tauto
  obtain ⟨u₄, _, hu4_not⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({u₁, u₂, u₃} : Finset H.supp).card < (Finset.univ : Finset H.supp).card by
      have hc : ({u₁, u₂, u₃} : Finset H.supp).card = 3 := by simp [h12n, h13n, h23n]
      have := hc ▸ Finset.card_le_univ ({u₁, u₂, u₃} : Finset H.supp)
      rw [Finset.card_univ, hc]; omega)
  have hu4_set : u₄ ∉ ({u₁, u₂, u₃} : Set H.supp) := by simpa using hu4_not
  have h14n : u₁ ≠ u₄ := fun h ↦ hu4_set (.inl h.symm)
  have h24n : u₂ ≠ u₄ := fun h ↦ hu4_set (.inr (.inl h.symm))
  have h34n : u₃ ≠ u₄ := fun h ↦ hu4_set (.inr (.inr h.symm))
  have h34 : K.Adj u₃ u₄ :=
    ((K.mem_neighborFinset u₄ u₃).mp (hnbr u₄ hu4_set ▸ Finset.mem_singleton_self _)).symm
  obtain ⟨w, hw⟩ := compExtNbrs_nonempty_of_not_isTree hm hmax hbound hx_pos hx_eig hx_ext hnoC4
    heW0 hH hnotTree
  obtain ⟨hw_ne, hw_na, a, ha_supp, haw⟩ := (mem_compExtNbrs_iff G uStar H w).mp hw
  have hdeg_w : 2 ≤ G.degree w := hmax.two_le_degree_of_not_adj_extremal (by omega)
    theta133_isBiconnected hx_pos hx_eig hx_ext hw_ne hw_na
  obtain ⟨b, hb_mem, hba⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show ({a.1} : Finset V).card < (G.neighborFinset w).card by
      rw [Finset.card_singleton, G.card_neighborFinset_eq_degree]; exact hdeg_w)
  rw [Finset.mem_singleton] at hba; have hwb := (G.mem_neighborFinset w b).mp hb_mem
  have hbu := adj_uStar_of_adj_ext heW0 ((mem_extVerts_iff G uStar w).mpr ⟨hw_ne, hw_na⟩) hwb
  let ctr {y : V} {p q r : H.supp} (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
      (hqra : K.Adj q r) (hrpa : K.Adj r p) (hpw : G.Adj p.1.1 w) (hy : G.Adj uStar y)
      (hwy : G.Adj w y) (hyp : y ≠ p.1.1) (hyq : y ≠ q.1.1) (hyr : y ≠ r.1.1) :=
    contra_u_tri_nbr_w hmax.free hw_ne hw_na hpq hpr hqr hqra hrpa hpw hy hwy hyp hyq hyr
  let sv {x y : H.supp} (h : x ≠ y) := supp_val_ne h
  let nu (p : H.supp) : p.1.1 ≠ uStar ∧ p.1.1 ≠ w :=
    ⟨p.1.2.ne.symm, fun h ↦ hw_na (h ▸ p.1.2)⟩
  have case_a12 {q₁ q₂ : H.supp} (hq12 : q₁ ≠ q₂) (hq13 : q₁ ≠ u₃) (hq23 : q₂ ≠ u₃)
      (hq14 : q₁ ≠ u₄) (hq24 : q₂ ≠ u₄) (hq12_adj : K.Adj q₁ q₂) (hq13_adj : K.Adj q₁ u₃)
      (hq23_adj : K.Adj q₂ u₃)
      (hset : ∀ x : H.supp, x ∈ ({u₁, u₂, u₃} : Set H.supp) → x = q₁ ∨ x = q₂ ∨ x = u₃)
      (hq1w : G.Adj q₁.1.1 w) {z : G.neighborSet uStar} (hz_ne : z.1 ≠ q₁.1.1)
      (hwz : G.Adj w z.1) : False := by
    by_cases hz2 : z.1 = q₂.1.1
    · rw [hz2] at hwz; exact not_theta133_free_of_paths q₁.1.1 u₃.1.1 uStar u₄.1.1 w q₂.1.1
        (nodup6 ⟨sv hq13, (nu q₁).1, sv hq14, (nu q₁).2, sv hq12⟩ ⟨(nu u₃).1, sv h34n, (nu u₃).2,
          (sv hq23).symm⟩ ⟨u₄.1.2.ne, hw_ne.symm, (nu q₂).1.symm⟩ ⟨(nu u₄).2, (sv hq24).symm⟩
          (nu q₂).2.symm) hq13_adj q₁.1.2.symm u₄.1.2 h34.symm hq1w hwz hq23_adj hmax.free
    · by_cases hz3 : z.1 = u₃.1.1
      · rw [hz3] at hwz; exact not_theta133_free_of_paths q₂.1.1 u₃.1.1 uStar u₄.1.1 q₁.1.1 w
          (nodup6 ⟨sv hq23, (nu q₂).1, sv hq24, (sv hq12).symm, (nu q₂).2⟩ ⟨(nu u₃).1, sv h34n,
            (sv hq13).symm, (nu u₃).2⟩ ⟨u₄.1.2.ne, (nu q₁).1.symm, hw_ne.symm⟩
            ⟨(sv hq14).symm, (nu u₄).2⟩ (nu q₁).2)
          hq23_adj q₂.1.2.symm u₄.1.2 h34.symm hq12_adj.symm hq1w hwz hmax.free
      · by_cases hz_mem : z ∈ H.supp
        · let z' : H.supp := ⟨z, hz_mem⟩
          have hz_not : z' ∉ ({u₁, u₂, u₃} : Set H.supp) := fun h ↦ (hset z' h).elim
            (fun h' ↦ hz_ne (congrArg (·.1.1) h')) fun h' ↦ h'.elim
              (fun h' ↦ hz2 (congrArg (·.1.1) h')) fun h' ↦ hz3 (congrArg (·.1.1) h')
          exact not_theta133_free_of_paths q₁.1.1 u₃.1.1 uStar q₂.1.1 w z.1
            (nodup6 ⟨sv hq13, (nu q₁).1, sv hq12, (nu q₁).2, hz_ne.symm⟩ ⟨(nu u₃).1,
              (sv hq23).symm, (nu u₃).2, Ne.symm hz3⟩ ⟨(nu q₂).1.symm, hw_ne.symm, z.2.ne⟩
              ⟨(nu q₂).2, Ne.symm hz2⟩ (Ne.symm fun (h : z.1 = w) ↦ hw_na (h ▸ z.2)))
            hq13_adj q₁.1.2.symm q₂.1.2 hq23_adj hq1w hwz
            ((K.mem_neighborFinset z' u₃).mp (hnbr z' hz_not ▸ Finset.mem_singleton_self _))
            hmax.free
        · exact ctr hq14 hq13 h34n.symm h34.symm hq13_adj.symm hq1w z.2 hwz hz_ne
            (fun h ↦ hz_mem (Subtype.ext h ▸ u₄.2)) fun h ↦ hz_mem (Subtype.ext h ▸ u₃.2)
  have contra_u12 {q : H.supp} (hq : q = u₁ ∨ q = u₂) (hqw : G.Adj q.1.1 w)
      {z : G.neighborSet uStar} (hzq : z.1 ≠ q.1.1) (hwz : G.Adj w z.1) : False := by
    rcases hq with rfl | rfl
    · exact case_a12 h12n h13n h23n h14n h24n h12 h31.symm h23 (fun _ h ↦ h) hqw hzq hwz
    · exact case_a12 h12n.symm h23n h13n h24n h14n h12.symm h23 h31.symm
        (by rintro t (rfl | rfl | rfl) <;> tauto) hqw hzq hwz
  let a' : H.supp := ⟨a, ha_supp⟩
  by_cases ha12 : a' = u₁ ∨ a' = u₂
  · exact contra_u12 ha12 haw (z := ⟨b, hbu⟩) hba hwb
  · have ha1 : a' ≠ u₁ := fun h ↦ ha12 (.inl h); have ha2 : a' ≠ u₂ := fun h ↦ ha12 (.inr h)
    have hbq {q : H.supp} (hq : q = u₁ ∨ q = u₂) (h : b = q.1.1) : False :=
      contra_u12 hq (h ▸ hwb.symm) (h ▸ Ne.symm hba) haw.symm
    by_cases ha3 : a' = u₃
    · exact ctr h13n.symm h23n.symm h12n h12 h23 (congrArg (·.1.1) ha3 ▸ haw) hbu hwb
        (congrArg (·.1.1) ha3 ▸ hba) (hbq (.inl rfl)) (hbq (.inr rfl))
    · have hap3 : K.Adj a' u₃ := (K.mem_neighborFinset a' u₃).mp
        (hnbr a' (by rintro (h | h | h) <;> contradiction) ▸ Finset.mem_singleton_self _)
      by_cases hb3 : b = u₃.1.1
      · exact ctr h13n.symm h23n.symm h12n h12 h23 (hb3 ▸ hwb.symm) a.2 haw.symm
          (sv ha3) (sv ha1) (sv ha2)
      · exact ctr ha1 ha3 h13n h31.symm hap3.symm haw hbu hwb hba (hbq (.inl rfl)) hb3

private lemma two_le_card_compExtNbrs_of_tri {H : (induceU G uStar).ConnectedComponent}
    [Fintype H.supp] (hH : H ∈ nontrivialComps G uStar)
    (hnotTree : ¬ (compInduce G uStar H).IsTree) (huni : (compInduce G uStar H).IsUnicyclic)
    (hcard3 : Fintype.card H.supp = 3) {u₁ u₂ u₃ : H.supp} (hu123 : [u₁, u₂, u₃].Nodup)
    (h12 : (compInduce G uStar H).Adj u₁ u₂) (h23 : (compInduce G uStar H).Adj u₂ u₃)
    (h31 : (compInduce G uStar H).Adj u₃ u₁) (hd1 : (compInduce G uStar H).degree u₁ = 2)
    (hd2 : (compInduce G uStar H).degree u₂ = 2)
    (hd3 : (compInduce G uStar H).degree u₃ = Fintype.card H.supp - 1) :
    2 ≤ (compExtNbrs G uStar H).card := by
  classical
  let K := compInduce G uStar H
  have hne_ne := compExtNbrs_nonempty_of_not_isTree hm hmax hbound hx_pos hx_eig hx_ext hnoC4
    heW0 hH hnotTree
  have ⟨h12n, h13n, h23n⟩ : u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by simp at hu123; tauto
  have hsupp_eq := mem_tri_of_card_eq_three hu123 hcard3
  have hlam := (seven_le_extremal_bound hm).trans hbound
  have heK : (K.edgeFinset.card : ℝ) = 3 := by
    exact_mod_cast (isUnicyclic_iff.mp huni).2.trans hcard3
  have hdeg_tri (u : H.supp) : (compInduce G uStar H).degree u = 2 := by
    have hd3' : (compInduce G uStar H).degree u₃ = 2 := by rw [hd3, hcard3]
    rcases hsupp_eq u with rfl | rfl | rfl <;> assumption
  have heta_abc {a b c : H.supp} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
      eta G uStar x H = x a.1.1 + x b.1.1 + x c.1.1 := by
    have hu : ({a, b, c} : Finset H.supp) = Finset.univ := Finset.eq_univ_of_card _
      (by simp [Finset.card_insert_of_notMem, Finset.card_pair hbc, hab, hac, hcard3])
    rw [eta_eq_sum_compInduce, ← hu, Finset.sum_insert (by simp [hab, hac]),
      Finset.sum_insert (by simp [hbc]), Finset.sum_singleton]; simp_rw [hdeg_tri]; norm_num; ring
  by_contra hlt2
  obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp
    (by have := Finset.card_pos.mpr hne_ne; omega : (compExtNbrs G uStar H).card = 1)
  have hw_mem : w ∈ compExtNbrs G uStar H := hw_eq ▸ Finset.mem_singleton_self w
  obtain ⟨hw_ne, hw_na, _⟩ := (mem_compExtNbrs_iff G uStar H w).mp hw_mem
  have hdeg_lo : 2 ≤ G.degree w := hmax.two_le_degree_of_not_adj_extremal (by omega)
    theta133_isBiconnected hx_pos hx_eig hx_ext hw_ne hw_na
  have hsub_w := neighborFinset_subset_tri_of_mem_compExtNbrs hmax.free heW0 hu123 h12 h23 h31
    hsupp_eq hw_mem
  have hdeg_hi : G.degree w ≤ 3 :=
    (G.card_neighborFinset_eq_degree w ▸ Finset.card_le_card hsub_w).trans Finset.card_le_three
  have hfilt_eq {u : V} (hwu : G.Adj w u) : (compExtNbrs G uStar H).filter (G.Adj u) = {w} := by
    rw [hw_eq, Finset.filter_true_of_mem fun _ hz ↦ Finset.mem_singleton.mp hz ▸ hwu.symm]
  have heig_in {p q r : H.supp} (hqr : q ≠ r) (hpq : K.Adj p q) (hpr : K.Adj p r)
      (hpw : G.Adj w p.1.1) :
      G.adjSpectralRadius * x p.1.1 = x uStar + (x q.1.1 + x r.1.1) + x w := by
    have h := eig_comp_vert hx_eig uStar H p
    rwa [neighborFinset_eq_pair_of_deg_two hqr hpq hpr (hdeg_tri p), Finset.sum_pair hqr,
      hfilt_eq hpw, Finset.sum_singleton] at h
  rcases show G.degree w = 2 ∨ G.degree w = 3 by omega with hdeg2 | hdeg3
  · have deg_two_contra {a b c : H.supp} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
        (hKa : K.Adj a b) (hKb : K.Adj b c) (hKc : K.Adj c a)
        (hwa : G.Adj w a.1.1) (hwb : G.Adj w b.1.1) (hwc : ¬ G.Adj w c.1.1) : False := by
      have heig_a := heig_in hbc hKa hKc.symm hwa; have heig_b := heig_in hac hKa.symm hKb hwb
      have heig_c := eig_comp_vert hx_eig uStar H c
      have hfc : (compExtNbrs G uStar H).filter (G.Adj c.1.1) = ∅ := by
        rw [hw_eq, Finset.filter_eq_empty_iff]
        exact fun _ hz h ↦ hwc (Finset.mem_singleton.mp hz ▸ h.symm)
      rw [neighborFinset_eq_pair_of_deg_two hab hKc hKb.symm (hdeg_tri c), Finset.sum_pair hab,
        hfc, Finset.sum_empty, add_zero] at heig_c
      have hxab : x a.1.1 = x b.1.1 := eq_of_eig_symm hlam (by linarith)
      have hxc : G.adjSpectralRadius * x c.1.1 ≤ 3 * x uStar := by
        linarith [hx_ext a.1.1, hx_ext b.1.1]
      have hxa : (G.adjSpectralRadius - 1) * x a.1.1 ≤ x c.1.1 + 2 * x uStar := by
        linarith [hx_ext w]
      have hxa_bd : G.adjSpectralRadius * (G.adjSpectralRadius - 1) * x a.1.1 ≤
          (3 + 2 * G.adjSpectralRadius) * x uStar := by nlinarith
      have hq : 7 * G.adjSpectralRadius + 3 <
          2 * G.adjSpectralRadius * (G.adjSpectralRadius - 1) := by nlinarith [hlam]
      refine contra_of_eta_lt_card_edges_sub_one hm hmax hbound hx_pos hx_eig hx_ext hnoC4 heW0
        hH (lt_of_mul_lt_mul_left (a := G.adjSpectralRadius * (G.adjSpectralRadius - 1)) ?_
          (mul_pos (by linarith) (by linarith)).le)
      rw [heta_abc hab hac hbc, heK, ← hxab]
      nlinarith [mul_lt_mul_of_pos_right hq (hx_pos uStar)]
    have pair_sub (p q r : H.supp) (hn : ¬ G.Adj w r.1.1)
        (hs : G.neighborFinset w ⊆ {p.1.1, q.1.1, r.1.1}) : G.Adj w p.1.1 ∧ G.Adj w q.1.1 := by
      have hs' : G.neighborFinset w ⊆ {p.1.1, q.1.1} := fun z hz ↦ by
        rcases (by simpa using hs hz : z = p.1.1 ∨ z = q.1.1 ∨ z = r.1.1) with rfl | rfl | rfl
        exacts [by simp, by simp, absurd ((G.mem_neighborFinset w _).mp hz) hn]
      have he := Finset.eq_of_subset_of_card_le hs'
        (by rw [G.card_neighborFinset_eq_degree, hdeg2]; exact Finset.card_le_two)
      exact ⟨(G.mem_neighborFinset w _).mp (he ▸ by simp),
        (G.mem_neighborFinset w _).mp (he ▸ by simp)⟩
    by_cases h1 : G.Adj w u₁.1.1
    · by_cases h2 : G.Adj w u₂.1.1
      · have h3 : ¬ G.Adj w u₃.1.1 := fun h3 ↦ by
          have hc := Finset.card_le_card (show ({u₁.1.1, u₂.1.1, u₃.1.1} : Finset V) ⊆
            G.neighborFinset w by simp [Finset.insert_subset_iff, mem_neighborFinset, h1, h2, h3])
          simp [Finset.card_insert_of_notMem, Finset.card_pair (supp_val_ne h23n),
            supp_val_ne h12n, supp_val_ne h13n, G.card_neighborFinset_eq_degree, hdeg2] at hc
        exact deg_two_contra h12n h13n h23n h12 h23 h31 h1 h2 h3
      · have ⟨_, h3⟩ := pair_sub u₁ u₃ u₂ h2 (Finset.pair_comm u₂.1.1 u₃.1.1 ▸ hsub_w)
        exact deg_two_contra h13n h12n h23n.symm h31.symm h23.symm h12.symm h1 h3 h2
    · have ⟨h2, h3⟩ := pair_sub u₂ u₃ u₁ h1 (by rw [Finset.insert_comm u₁.1.1 u₂.1.1,
        Finset.pair_comm u₁.1.1 u₃.1.1] at hsub_w; exact hsub_w)
      exact deg_two_contra h23n h12n.symm h13n.symm h23 h31 h12 h2 h3 h1
  · have hfull : G.neighborFinset w = {u₁.1.1, u₂.1.1, u₃.1.1} := Finset.eq_of_subset_of_card_le
      hsub_w (by rw [G.card_neighborFinset_eq_degree, hdeg3]; exact Finset.card_le_three)
    have mem_w {v : V} (hv : v ∈ ({u₁.1.1, u₂.1.1, u₃.1.1} : Finset V)) : G.Adj w v :=
      (G.mem_neighborFinset w v).mp (hfull ▸ hv)
    have heig1 := heig_in h23n h12 h31.symm (mem_w (by simp))
    have heig2 := heig_in h13n h12.symm h23 (mem_w (by simp))
    have heig3 := heig_in h12n h31 h23.symm (mem_w (by simp))
    have hx12 : x u₁.1.1 = x u₂.1.1 := eq_of_eig_symm hlam (by linarith)
    have hx23 : x u₂.1.1 = x u₃.1.1 := eq_of_eig_symm hlam (by linarith)
    refine contra_of_eta_lt_card_edges_sub_one hm hmax hbound hx_pos hx_eig hx_ext hnoC4 heW0 hH
      (lt_of_mul_lt_mul_left (a := G.adjSpectralRadius - 2) ?_ (by linarith))
    rw [heta_abc h12n h13n h23n, heK, ← hx23, ← hx12]; nlinarith [hx_ext w, hx_pos uStar]

end TriSetup

/-! ### 3. Excluding $|W_{H^\ast}| \ge 2$ via Edge Rotation and `no_triangle` -/

private lemma theta133_degree_inl (b : Fin 2) [inst : DecidableRel theta133.Adj] :
    theta133.degree (.inl b) = 3 := by
  have heq : inst = SimpleGraph.instDecidableRelThetaGraphAdj ![1, 3, 3] := Subsingleton.elim _ _
  subst heq; change (SimpleGraph.thetaGraph ![1, 3, 3]).degree (.inl b) = 3
  simpa using theta133_isThetaParams.degree_branch b

private lemma theta133_deg2_chain (x₀ : Theta133Vert) (hx₀ : x₀ ≠ .inl 0) (hx₁ : x₀ ≠ .inl 1) :
    ∃ y b bo z₂ z₁ : Theta133Vert, y ≠ b ∧ bo ≠ y ∧ bo ≠ b ∧ z₂ ≠ y ∧ z₂ ≠ b ∧
      z₁ ≠ y ∧ z₁ ≠ b ∧ z₂ ≠ bo ∧ z₁ ≠ bo ∧ z₁ ≠ z₂ ∧ theta133.Adj x₀ y ∧ theta133.Adj x₀ b ∧
      theta133.Adj y bo ∧ theta133.Adj b bo ∧ (bo = .inl 0 ∨ bo = .inl 1) ∧
      theta133.Adj bo z₂ ∧ theta133.Adj z₂ z₁ := by
  rcases x₀ with b | ⟨e, i⟩
  · fin_cases b <;> contradiction
  · fin_cases e; · exact Fin.elim0 i
    all_goals fin_cases i
    · exact ⟨.inr ⟨1, ⟨1, by decide⟩⟩, .inl 0, .inl 1,
        .inr ⟨2, ⟨1, by decide⟩⟩, .inr ⟨2, ⟨0, by decide⟩⟩, by decide⟩
    · exact ⟨.inr ⟨1, ⟨0, by decide⟩⟩, .inl 1, .inl 0,
        .inr ⟨2, ⟨0, by decide⟩⟩, .inr ⟨2, ⟨1, by decide⟩⟩, by decide⟩
    · exact ⟨.inr ⟨2, ⟨1, by decide⟩⟩, .inl 0, .inl 1,
        .inr ⟨1, ⟨1, by decide⟩⟩, .inr ⟨1, ⟨0, by decide⟩⟩, by decide⟩
    · exact ⟨.inr ⟨2, ⟨0, by decide⟩⟩, .inl 1, .inl 0,
        .inr ⟨1, ⟨0, by decide⟩⟩, .inr ⟨1, ⟨1, by decide⟩⟩, by decide⟩

private lemma theta133_free_of_rotate_tri {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} (hfree : theta133.Free G) {uStar q₁ q₂ q₃ : V} (hq2u : q₂ ≠ uStar)
    (W_H : Finset V) [DecidableRel (G.rotateEdges uStar q₁ (W_H : Set V)).Adj]
    (hG'_W_nb : ∀ w ∈ W_H, (G.rotateEdges uStar q₁ (W_H : Set V)).neighborFinset w = {uStar, q₂})
    (hG'_q13 : ∀ {v z : V}, v ∈ ({q₁, q₃} : Set V) →
      (G.rotateEdges uStar q₁ (W_H : Set V)).Adj v z → z ∈ ({uStar, q₁, q₂, q₃} : Set V))
    (hG'_q2 : ∀ {z : V}, (G.rotateEdges uStar q₁ (W_H : Set V)).Adj q₂ z →
      z ∈ ({uStar, q₁, q₃} : Set V) ∨ z ∈ W_H) :
    theta133.Free (G.rotateEdges uStar q₁ (W_H : Set V)) := by
  classical
  let G' := G.rotateEdges uStar q₁ (W_H : Set V); rintro ⟨f⟩
  have hG'_W_deg w (hw : w ∈ W_H) : G'.degree w = 2 := by
    rw [← G'.card_neighborFinset_eq_degree, hG'_W_nb w hw, Finset.card_pair hq2u.symm]
  by_cases hhit : ∃ x₀ : Theta133Vert, f x₀ ∈ W_H
  · obtain ⟨x₀, hx₀⟩ := hhit
    have hne_inl (b : Fin 2) : x₀ ≠ .inl b := fun h ↦ by
      rw [h] at hx₀; have h1 := (f.degree_le (.inl b)).trans_eq (hG'_W_deg (f (.inl b)) hx₀)
      rw [theta133_degree_inl b] at h1; omega
    obtain ⟨y, b, bo, z₂, z₁, hyb, hoy, hob, h2y, h2b, h1y, h1b, h2o, h1o, h12,
      hxy, hxb, hyo, hbo, hb_opp, hoz2, hz21⟩ := theta133_deg2_chain x₀ (hne_inl 0) (hne_inl 1)
    have hmem_u2 {v} (hv : theta133.Adj x₀ v) : f v ∈ ({uStar, q₂} : Finset V) :=
      hG'_W_nb (f x₀) hx₀ ▸ (G'.mem_neighborFinset _ _).mpr (f.toHom.map_adj hv)
    have hpair : (f y = uStar ∧ f b = q₂) ∨ (f y = q₂ ∧ f b = uStar) := by
      have hfy := hmem_u2 hxy; have hfb := hmem_u2 hxb; have hne := f.injective.ne hyb
      simp only [Finset.mem_insert, Finset.mem_singleton] at hfy hfb
      rcases hfy with hy | hy <;> rcases hfb with hb | hb
      exacts [absurd (hy.trans hb.symm) hne, .inl ⟨hy, hb⟩, .inr ⟨hy, hb⟩,
        absurd (hy.trans hb.symm) hne]
    have not_u2 (v : Theta133Vert) (hv1 : v ≠ y) (hv2 : v ≠ b) : f v ≠ uStar ∧ f v ≠ q₂ := by
      let g (u : Theta133Vert) (a : V) (h : v ≠ u) (ha : f u = a) (e : f v = a) :=
        f.injective.ne h (e.trans ha.symm)
      rcases hpair with ⟨h1, h2⟩ | ⟨h2, h1⟩
      exacts [⟨g y uStar hv1 h1, g b q₂ hv2 h2⟩, ⟨g b uStar hv2 h1, g y q₂ hv1 h2⟩]
    have hopp_notW : f bo ∉ W_H := fun hmem ↦ by
      have hd3 : theta133.degree bo = 3 := by
        rcases hb_opp with rfl | rfl <;> exact theta133_degree_inl _
      have := (f.degree_le bo).trans_eq (hG'_W_deg (f bo) hmem); omega
    have hfb_opp_q13 : f bo ∈ ({q₁, q₃} : Set V) := by
      have hopp_q2 : G'.Adj q₂ (f bo) :=
        hpair.elim (fun p ↦ p.2 ▸ f.toHom.map_adj hbo) fun p ↦ p.1 ▸ f.toHom.map_adj hyo
      have hne := not_u2 bo hoy hob; rcases hG'_q2 hopp_q2 with (hu | h1 | h3) | h
      exacts [absurd hu hne.1, .inl h1, .inr h3, absurd h hopp_notW]
    have in_q13 (v) (hv1 : v ≠ y) (hv2 : v ≠ b)
        (hmem : f v ∈ ({uStar, q₁, q₂, q₃} : Set V)) : f v ∈ ({q₁, q₃} : Set V) := by
      have hne := not_u2 v hv1 hv2; rcases hmem with hu | h1 | h2 | h3
      exacts [absurd hu hne.1, .inl h1, absurd h2 hne.2, .inr h3]
    have hfz2_q13 := in_q13 z₂ h2y h2b (hG'_q13 hfb_opp_q13 (f.toHom.map_adj hoz2))
    have hfz1_q13 := in_q13 z₁ h1y h1b (hG'_q13 hfz2_q13 (f.toHom.map_adj hz21))
    rcases hfb_opp_q13 with h0 | h0 <;> rcases hfz2_q13 with h2 | h2 <;>
      rcases hfz1_q13 with h1 | h1 <;>
      first | exact f.injective.ne h2o (h2.trans h0.symm) |
        exact f.injective.ne h1o (h1.trans h0.symm) | exact f.injective.ne h12 (h1.trans h2.symm)
  · refine hfree ⟨⟨⟨f, fun {a b} hab ↦ ?_⟩, f.injective⟩⟩
    rcases (rotateEdges_adj G uStar q₁ (W_H : Set V) (f a) (f b)).mp (f.toHom.map_adj hab) with
      ⟨h, _⟩ | ⟨_, hmem, _⟩ | ⟨_, hmem, _⟩
    exacts [h, absurd hmem fun h ↦ hhit ⟨b, h⟩, absurd hmem fun h ↦ hhit ⟨a, h⟩]

private lemma contra_two_le_compExtNbrs_of_tri {V : Type*} [Fintype V] {m : ℕ} (hm : 43 ≤ m)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmax : IsMaxSpectralRadiusIn m theta133 G)
    {x : V → ℝ} (hx_pos : ∀ v, 0 < x v) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x)
    {uStar : V} (hx_ext : ∀ v, x v ≤ x uStar)
    (heW0 : (G.induce (extVerts G uStar : Set V)).edgeFinset.card = 0)
    {H : (induceU G uStar).ConnectedComponent} [Fintype H.supp] (hcard3 : Fintype.card H.supp = 3)
    {u₁ u₂ u₃ : H.supp} (hu123 : [u₁, u₂, u₃].Nodup) (h12 : (compInduce G uStar H).Adj u₁ u₂)
    (h23 : (compInduce G uStar H).Adj u₂ u₃) (h31 : (compInduce G uStar H).Adj u₃ u₁)
    (h2W : 2 ≤ (compExtNbrs G uStar H).card) : False := by
  classical
  have ⟨h12n, h13n, h23n⟩ : u₁ ≠ u₂ ∧ u₁ ≠ u₃ ∧ u₂ ≠ u₃ := by simp at hu123; tauto
  let T : Finset V := {u₁.1.1, u₂.1.1, u₃.1.1}; let W_H := compExtNbrs G uStar H
  have h2W' : 2 ≤ W_H.card := h2W; have hsupp_eq := mem_tri_of_card_eq_three hu123 hcard3
  have hT_card : T.card = 3 := by simp [T, Finset.card_insert_of_notMem,
    Finset.card_pair (supp_val_ne h23n), supp_val_ne h12n, supp_val_ne h13n]
  have hT_u {a : V} (ha : a ∈ T) : G.Adj uStar a := by
    rcases (by simpa [T] using ha : a = u₁.1.1 ∨ a = u₂.1.1 ∨ a = u₃.1.1) with rfl | rfl | rfl
    exacts [u₁.1.2, u₂.1.2, u₃.1.2]
  have hW_nu w (hw : w ∈ W_H) : w ≠ uStar ∧ ¬ G.Adj uStar w :=
    let h := (mem_compExtNbrs_iff G uStar H w).mp hw; ⟨h.1, h.2.1⟩
  have hW_nT {a : V} (ha : a ∈ T) (hw : a ∈ W_H) : False := (hW_nu _ hw).2 (hT_u ha)
  have hsub_W w (hw : w ∈ W_H) : G.neighborFinset w ⊆ T :=
    neighborFinset_subset_tri_of_mem_compExtNbrs hmax.free heW0 hu123 h12 h23 h31 hsupp_eq hw
  have hdeg_W_ge w (hw : w ∈ W_H) : 2 ≤ G.degree w :=
    hmax.two_le_degree_of_not_adj_extremal (by omega) theta133_isBiconnected hx_pos hx_eig
      hx_ext (hW_nu w hw).1 (hW_nu w hw).2
  have theta_of_two_W {w w' a b c : V} (hw : w ∈ W_H) (hw' : w' ∈ W_H) (hww' : w ≠ w')
      (hwa : a ∈ G.neighborFinset w) (hwb : b ∈ G.neighborFinset w)
      (hw'a : a ∈ G.neighborFinset w') (hw'c : c ∈ G.neighborFinset w')
      (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : False :=
    let hnw {v z : V} (hn : ¬ G.Adj uStar v) (hz : z ∈ T) : z ≠ v := fun h ↦ hn (h ▸ hT_u hz)
    let haT := hsub_W w hw hwa; let hbT := hsub_W w hw hwb; let hcT := hsub_W w' hw' hw'c
    not_theta133_free_of_paths uStar a c w' b w (nodup6 ⟨(hT_u haT).ne, (hT_u hcT).ne,
      (hW_nu w' hw').1.symm, (hT_u hbT).ne, (hW_nu w hw).1.symm⟩ ⟨hac, hnw (hW_nu w' hw').2 haT,
      hab, hnw (hW_nu w hw).2 haT⟩ ⟨hnw (hW_nu w' hw').2 hcT, hbc.symm, hnw (hW_nu w hw).2 hcT⟩
      ⟨(hnw (hW_nu w' hw').2 hbT).symm, hww'.symm⟩ (hnw (hW_nu w hw).2 hbT))
      (hT_u haT) (hT_u hcT) ((G.mem_neighborFinset w' c).mp hw'c).symm
      ((G.mem_neighborFinset w' a).mp hw'a) (hT_u hbT)
      ((G.mem_neighborFinset w b).mp hwb).symm ((G.mem_neighborFinset w a).mp hwa) hmax.free
  have hdeg_W_eq2 w' (hw' : w' ∈ W_H) : G.degree w' = 2 := by
    have hle3 : G.degree w' ≤ 3 :=
      (G.card_neighborFinset_eq_degree w' ▸ Finset.card_le_card (hsub_W w' hw')).trans hT_card.le
    have hge2 := hdeg_W_ge w' hw'; by_contra hne2
    have hfull : G.neighborFinset w' = T := Finset.eq_of_subset_of_card_le (hsub_W w' hw')
      (by rw [G.card_neighborFinset_eq_degree, show G.degree w' = 3 by omega, hT_card])
    obtain ⟨w'', hw''⟩ := Finset.card_pos.mp
      (by rw [Finset.card_erase_of_mem hw']; omega : 0 < (W_H.erase w').card)
    obtain ⟨hw''_ne, hw''_mem⟩ := Finset.mem_erase.mp hw''
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (show 1 < (G.neighborFinset w'').card by
      rw [G.card_neighborFinset_eq_degree]; have := hdeg_W_ge w'' hw''_mem; omega)
    obtain ⟨c, hcT, hc_n⟩ := Finset.exists_mem_notMem_of_card_lt_card
      (show ({a, b} : Finset V).card < T.card by rw [Finset.card_pair hab, hT_card]; omega)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc_n
    exact theta_of_two_W hw''_mem hw' hw''_ne ha hb (hfull ▸ hsub_W w'' hw''_mem ha) (hfull ▸ hcT)
      hab (Ne.symm hc_n.1) (Ne.symm hc_n.2)
  have hnb_eq w (hw : w ∈ W_H) w' (hw' : w' ∈ W_H) :
      G.neighborFinset w = G.neighborFinset w' := by
    by_contra hne
    have hcw := (G.card_neighborFinset_eq_degree w).trans (hdeg_W_eq2 w hw)
    have hcw' := (G.card_neighborFinset_eq_degree w').trans (hdeg_W_eq2 w' hw')
    obtain ⟨b, hbw, hbw'⟩ := Finset.not_subset.mp fun hs ↦
      hne (Finset.eq_of_subset_of_card_le hs (by rw [hcw, hcw']))
    obtain ⟨c, hcw'_m, hcw_n⟩ := Finset.not_subset.mp fun hs ↦
      hne (Finset.eq_of_subset_of_card_le hs (by rw [hcw, hcw'])).symm
    have hu : (G.neighborFinset w ∪ G.neighborFinset w').card ≤ 3 :=
      (Finset.card_le_card (Finset.union_subset (hsub_W w hw) (hsub_W w' hw'))).trans hT_card.le
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by
      have := Finset.card_union_add_card_inter (G.neighborFinset w) (G.neighborFinset w')
      omega : 0 < (G.neighborFinset w ∩ G.neighborFinset w').card)
    rw [Finset.mem_inter] at ha
    exact theta_of_two_W hw hw' (fun h ↦ hbw' (h ▸ hbw)) ha.1 hbw ha.2 hcw'_m
      (fun h ↦ hbw' (h ▸ ha.2)) (fun h ↦ hcw_n (h ▸ ha.1)) (fun h ↦ hcw_n (h ▸ hbw))
  obtain ⟨w₀, hw₀⟩ := Finset.card_pos.mp (by omega : 0 < W_H.card)
  have hcw₀ := (G.card_neighborFinset_eq_degree w₀).trans (hdeg_W_eq2 w₀ hw₀)
  obtain ⟨q₁, h1m, q₂, h2m, hq12⟩ := Finset.one_lt_card.mp (by rw [hcw₀]; decide)
  obtain ⟨q₃, hq3T, h3n⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show (G.neighborFinset w₀).card < T.card by rw [hcw₀, hT_card]; omega)
  have hq1T := hsub_W w₀ hw₀ h1m; have hq2T := hsub_W w₀ hw₀ h2m
  have hq13 : q₁ ≠ q₃ := fun h ↦ h3n (h ▸ h1m); have hq23 : q₂ ≠ q₃ := fun h ↦ h3n (h ▸ h2m)
  have hT_eq : T = {q₁, q₂, q₃} := (Finset.eq_of_subset_of_card_le
    (by simp [Finset.insert_subset_iff, hq1T, hq2T, hq3T])
    (by simp [Finset.card_insert_of_notMem, Finset.card_pair hq23, hq12, hq13, hT_card])).symm
  have hW_nb w (hw : w ∈ W_H) : G.neighborFinset w = {q₁, q₂} :=
    (hnb_eq w hw w₀ hw₀).trans (Finset.eq_of_subset_of_card_le
      (by simp [Finset.insert_subset_iff, h1m, h2m]) (by rw [Finset.card_pair hq12, hcw₀])).symm
  have adj_mem {q z : V} (hqT : q ∈ T) (hqz : G.Adj q z) : z = uStar ∨ z ∈ T ∨ z ∈ W_H := by
    by_cases hzu : z = uStar; · exact .inl hzu
    · have hqH : (⟨q, hT_u hqT⟩ : G.neighborSet uStar) ∈ H.supp := by
        rcases (by simpa [T] using hqT : q = u₁.1.1 ∨ q = u₂.1.1 ∨ q = u₃.1.1) with
          rfl | rfl | rfl; exacts [u₁.2, u₂.2, u₃.2]
      by_cases hzU : G.Adj uStar z
      · right; left; rcases hsupp_eq ⟨⟨z, hzU⟩, H.mem_supp_of_adj_mem_supp hqH hqz⟩ with h | h | h
        all_goals rw [show z = _ from congrArg (·.1.1) h]; simp [T]
      · exact .inr (.inr ((mem_compExtNbrs_iff G uStar H z).mpr
          ⟨hzu, hzU, ⟨q, hT_u hqT⟩, hqH, hqz⟩))
  let G' := G.rotateEdges uStar q₁ (W_H : Set V)
  have hlt_rot : G.adjSpectralRadius < G'.adjSpectralRadius ∧ G'.edgeFinset.card = m :=
    let h := lem_wu_xiao_2005 (hmax.connected (by omega) theta133_isBiconnected) hx_pos hx_eig
      (hx_ext q₁) (fun w hw ↦ ⟨((G.mem_neighborFinset w q₁).mp (hW_nb w hw ▸ by simp)).symm, by
        simp only [Set.mem_insert_iff, mem_neighborSet, not_or]; exact hW_nu w hw⟩) ⟨w₀, hw₀⟩
    ⟨h.1, h.2.trans hmax.card_edgeFinset⟩
  have hG'_iso := rotateEdges_hasNoIsolatedVertices G hmax.hasNoIsolatedVertices uStar q₁
    (W_H : Set V) ⟨uStar, (hT_u hq1T).symm, .inr (Set.mem_insert uStar _)⟩
  have hG'_W_nb w (hw : w ∈ W_H) : G'.neighborFinset w = {uStar, q₂} := by
    have hwn := hW_nb w hw; have ⟨hne, hna⟩ := hW_nu w hw
    have hq1w : G.Adj q₁ w := ((G.mem_neighborFinset w q₁).mp (hwn ▸ by simp)).symm
    ext z; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, G',
      rotateEdges_adj]
    refine ⟨?_, ?_⟩
    · rintro (⟨hwz, hnot⟩ | ⟨hwu, _⟩ | ⟨hzu, _⟩)
      · rcases Finset.mem_insert.mp (hwn ▸ (G.mem_neighborFinset w z).mpr hwz) with h1 | h2
        exacts [absurd (.inr ⟨h1, hw, hq1w, hne, hna⟩) hnot, .inr (Finset.mem_singleton.mp h2)]
      exacts [absurd hwu hne, .inl hzu]
    · rintro (hzu | hzq2)
      · exact .inr (.inr ⟨hzu, hw, hq1w, hne, hna⟩)
      · rw [hzq2]; refine .inl ⟨(G.mem_neighborFinset w q₂).mp (hwn ▸ by simp), ?_⟩
        rintro (⟨hwq, _⟩ | ⟨hq2q1, _⟩); exacts [hW_nT hq1T (hwq ▸ hw), hq12 hq2q1.symm]
  have hG'_q13 {v z : V} (hv : v ∈ ({q₁, q₃} : Set V)) (hvz : G'.Adj v z) :
      z ∈ ({uStar, q₁, q₂, q₃} : Set V) := by
    rw [rotateEdges_adj] at hvz; have hvT : v ∈ T := by rcases hv with rfl | rfl <;> assumption
    rcases hvz with ⟨hvz', hnot⟩ | ⟨hvu, _⟩ | ⟨hzu, _⟩
    · rcases adj_mem hvT hvz' with hzu | hzT | hzW
      · exact .inl hzu
      · rw [hT_eq] at hzT; exact .inr (by simpa using hzT)
      · have hnb := (G.mem_neighborFinset z v).mpr hvz'.symm; rw [hW_nb z hzW] at hnb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hnb
        rcases hv with rfl | rfl
        · exact absurd (.inl ⟨rfl, hzW, hvz', (hW_nu z hzW).1, (hW_nu z hzW).2⟩) hnot
        · rcases hnb with h | h; exacts [absurd h.symm hq13, absurd h.symm hq23]
    exacts [absurd hvu (hT_u hvT).ne.symm, .inl hzu]
  have hG'_q2 {z : V} (hqz : G'.Adj q₂ z) : z ∈ ({uStar, q₁, q₃} : Set V) ∨ z ∈ W_H := by
    rw [rotateEdges_adj] at hqz; rcases hqz with ⟨hqz', _⟩ | ⟨hq2u, _⟩ | ⟨_, hq2W, _⟩
    · rcases adj_mem hq2T hqz' with hzu | hzT | hzW
      · exact .inl (.inl hzu)
      · left; rw [hT_eq] at hzT; simp only [Finset.mem_insert, Finset.mem_singleton] at hzT
        rcases hzT with h | h | h; exacts [.inr (.inl h), absurd h.symm hqz'.ne, .inr (.inr h)]
      · exact .inr hzW
    exacts [absurd hq2u (hT_u hq2T).ne.symm, absurd hq2W (hW_nT hq2T)]
  exact absurd (hlt_rot.1.trans_le (hmax.adjSpectralRadius_le G' hG'_iso
    (theta133_free_of_rotate_tri (uStar := uStar) (q₁ := q₁) (q₂ := q₂) (q₃ := q₃) hmax.free
      (hT_u hq2T).ne.symm W_H hG'_W_nb hG'_q13 hG'_q2) hlt_rot.2)) (lt_irrefl _)

/-- Absence of triangles in `G[U]`: for `m ≥ 43`, every nontrivial connected component `H` of
`G[U]` is a tree. -/
theorem no_triangle {V : Type*} [Fintype V] {m : ℕ} (hm : 43 ≤ m)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmax : IsMaxSpectralRadiusIn m theta133 G)
    (hbound : (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 ≤ G.adjSpectralRadius) {x : V → ℝ}
    (hx_pos : ∀ v, 0 < x v) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) {uStar : V}
    (hx_ext : ∀ v, x v ≤ x uStar) :
    ∀ H ∈ nontrivialComps G uStar, (compInduce G uStar H).IsTree := by
  classical
  have hnoC4 := no_four_cycle hm hmax hbound hx_pos hx_eig hx_ext
  have heW0 := card_edgeFinset_induce_extVerts_eq_zero hm hmax hbound hx_pos hx_eig hx_ext
  intro H hH; by_contra hnotTree
  obtain ⟨huni, _, u₁, u₂, u₃, hu123, h12, h23, h31, hd1, hd2, hd3, hnbr⟩ :=
    unicyclic_star_plus_edge_of_not_isTree hmax.free (hnoC4 H hH) hnotTree
  have hc3 := card_supp_eq_three_of_not_isTree hm hmax hbound hx_pos hx_eig hx_ext hnoC4 heW0
    hH hnotTree hu123 h12 h23 h31 hnbr
  exact contra_two_le_compExtNbrs_of_tri hm hmax hx_pos hx_eig hx_ext heW0 hc3 hu123 h12 h23 h31
    (two_le_card_compExtNbrs_of_tri hm hmax hbound hx_pos hx_eig hx_ext hnoC4 heW0 hH hnotTree
      huni hc3 hu123 h12 h23 h31 hd1 hd2 hd3)

/-- Corollary of `no_triangle`: for `m ≥ 43`, `G[U]` is triangle-free (`CliqueFree 3`). -/
theorem cliqueFree_three_induceU {V : Type*} [Fintype V] {m : ℕ} (hm : 43 ≤ m)
    {G : SimpleGraph V} [DecidableRel G.Adj] (hmax : IsMaxSpectralRadiusIn m theta133 G)
    (hbound : (1 + Real.sqrt (4 * (m : ℝ) - 3)) / 2 ≤ G.adjSpectralRadius) {x : V → ℝ}
    (hx_pos : ∀ v, 0 < x v) (hx_eig : G.adjMatrix ℝ *ᵥ x = G.adjSpectralRadius • x) {uStar : V}
    (hx_ext : ∀ v, x v ≤ x uStar) : (induceU G uStar).CliqueFree 3 := by
  classical
  have htree := no_triangle hm hmax hbound hx_pos hx_eig hx_ext; intro t ht
  obtain ⟨a, b, c, hab_n, hac_n, hbc_n, rfl⟩ := Finset.card_eq_three.mp ht.card_eq
  have hab : (induceU G uStar).Adj a b := ht.isClique (by simp) (by simp) hab_n
  have hbc : (induceU G uStar).Adj b c := ht.isClique (by simp) (by simp) hbc_n
  have hca : (induceU G uStar).Adj c a := ht.isClique (by simp) (by simp) hac_n.symm
  let H := (induceU G uStar).connectedComponentMk a
  let a' : H.supp := ⟨a, rfl⟩
  let b' : H.supp := ⟨b, H.mem_supp_of_adj_mem_supp rfl hab⟩
  let c' : H.supp := ⟨c, H.mem_supp_of_adj_mem_supp b'.2 hbc⟩
  have hH_mem : H ∈ nontrivialComps G uStar := (mem_nontrivialComps_iff G uStar H).mpr
    ⟨⟨a', b', fun h ↦ hab_n (congrArg Subtype.val h)⟩⟩
  have hab' : (compInduce G uStar H).Adj a' b' := hab
  have hbc' : (compInduce G uStar H).Adj b' c' := hbc
  have hca' : (compInduce G uStar H).Adj c' a' := hca
  refine (htree H hH_mem).isAcyclic (.cons hab' (.cons hbc' (.cons hca' .nil))) ?_
  rw [Walk.isCycle_def]
  have h1 : a' ≠ b' := hab'.ne; have h2 : b' ≠ c' := hbc'.ne; have h3 : c' ≠ a' := hca'.ne
  refine ⟨?_, by rintro ⟨⟩, ?_⟩
  · simp only [Walk.isTrail_def, Walk.edges_cons, Walk.edges_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, Sym2.eq_iff]
    tauto
  · simp only [Walk.support_cons, Walk.support_nil, List.tail_cons, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true]
    tauto

end
end Papers.arxiv_2410_07721
