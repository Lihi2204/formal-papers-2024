module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xizhi Liu, Jie Ma, Tianhen Wang, Tianming
   Zhu, "Uniquely colorable hypergraphs", arXiv:2409.01654, https://arxiv.org/abs/2409.01654v1.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_01654.CyclicStructure

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Two-Value Fiber Equivalence Certificate for `arXiv:2409.01654`

Formalization of the two-value fiber equivalence certificate of Xizhi Liu, Jie Ma, Tianhen Wang,
and Tianming Zhu, *Uniquely colorable hypergraphs* (`arXiv:2409.01654`), proved in Lean with
standard Lean axioms: when every color fiber of a $k$-coloring $\varphi$ meets at most two color
classes of another $k$-coloring $\vartheta$, codegree strictly above
`mainCodegreeThresholdVal k r * n` forces $\vartheta$ and $\varphi$ to be equivalent up to color
permutation.

## Main declarations

- `homEquiv_of_card_image_fiber_le_two_of_k_large`
- `homEquiv_of_card_image_fiber_le_two_of_k_small`
- `homEquiv_of_card_image_fiber_le_two`

## Source correspondence

- `main.tex`:
  - Lines `628–633`: `homEquiv_of_card_image_fiber_le_two`.
  - Lines `2448–2936` (large-$k$ regime $\frac{4r - 2}{3} \le k$):
    `homEquiv_of_card_image_fiber_le_two_of_k_large`.
  - Lines `2940–3155` (small-$k$ regime $k < \frac{4r - 2}{3}$):
    `homEquiv_of_card_image_fiber_le_two_of_k_small`.

## Formalization Notes

None.
-/

public section

open Finset TauCeti TauCeti.UniformHypergraph

namespace Papers.arxiv_2409_01654

/-! ### 1. Large-$k$ regime ($\frac{4r - 2}{3} \le k$) -/

section EquivalenceCertificate

private lemma notMem_image_erase_of_codegree {r k : ℕ} {V : Type*} [DecidableEq V]
    {H : UniformHypergraph r V} {φ : V → Fin k} (hr : 2 ≤ r)
    (hφ : H.IsHom (complete r (Fin k)) φ) {e : Finset V} (he : e ∈ H.edges) {w z : V}
    (hw : w ∈ e) (hz : z ∈ H.neighborhood (e.erase w)) :
    φ z = φ w ∨ φ z ∈ (e.image φ)ᶜ := by
  by_cases hEq : φ z = φ w
  · exact Or.inl hEq
  · refine Or.inr (mem_compl.mpr fun himg ↦ ?_)
    obtain ⟨y, hy_e, hy_eq⟩ := mem_image.mp himg
    have hyw : y ≠ w := fun hy ↦ hEq (hy_eq.symm.trans (hy ▸ rfl))
    have hz_not : z ∉ e.erase w := fun hm ↦ H.notMem_neighborhood_self hm hz
    have hz_ins : insert z (e.erase w) ∈ H.edges := (mem_neighborhood_iff_insert_edges
      (by omega) (by rw [card_erase_of_mem hw, H.edge_card e he])).mp hz
    exact hz_not ((hφ.injOn hz_ins (mem_insert_self z _)
      (mem_insert_of_mem (mem_erase.mpr ⟨hyw, hy_e⟩)) hy_eq.symm) ▸ mem_erase.mpr ⟨hyw, hy_e⟩)

private lemma mem_cycB_next_of_edge {r k t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} {ht : 2 ≤ t} {c d : Fin t ↪ Fin k}
    (hcyc : IsCyclicFiberPair φ ϑ ht c d) (hϑ : H.IsHom (complete r (Fin k)) ϑ)
    {e : Finset V} (he : e ∈ H.edges) {i : Fin t} {v u : V}
    (hv_e : v ∈ e) (hvB : v ∈ cycB φ ϑ ht c d i) (hu_e : u ∈ e)
    (hu_φ : φ u = c (cycNext ht i)) : u ∈ cycB φ ϑ ht c d (cycNext ht i) := by
  have huv_ne : u ≠ v := fun hEq ↦
    c.injective.ne (cycNext_ne ht i) (hu_φ.symm.trans (hEq ▸ (mem_cycB_iff.mp hvB).1))
  have hu_mem := (cycC_union_cycB_eq_fiberFinset hcyc (cycNext ht i)).symm ▸
    (mem_fiberFinset_iff.mpr hu_φ)
  rcases mem_union.mp hu_mem with huC | huB
  · exact absurd (hϑ.injOn he hu_e hv_e
      ((mem_cycC_iff.mp huC).2.trans (mem_cycB_iff.mp hvB).2.symm)) huv_ne
  · exact huB

private lemma fin_mk_ne {t a b : ℕ} {ha : a < t} {hb : b < t} (hab : a ≠ b) :
    (⟨a, ha⟩ : Fin t) ≠ ⟨b, hb⟩ := fun h ↦ hab (congrArg Fin.val h)

private lemma c0_notMem_image_of_C1_Bt {r k t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} {ht : 2 ≤ t} (ht3 : 3 ≤ t)
    {c d : Fin t ↪ Fin k} (hcyc : IsCyclicFiberPair φ ϑ ht c d)
    (hϑ : H.IsHom (complete r (Fin k)) ϑ) {e : Finset V} (he : e ∈ H.edges) {v u : V}
    (hv_e : v ∈ e) (hvC : v ∈ cycC φ ϑ c d ⟨1, by omega⟩)
    (hu_e : u ∈ e) (huB : u ∈ cycB φ ϑ ht c d ⟨t - 1, by omega⟩) :
    c ⟨0, by omega⟩ ∉ e.image φ := by
  intro himg
  obtain ⟨z, hz_e, hz_φ⟩ := mem_image.mp himg
  have hnext_last := cycNext_last ht
  have hzB : z ∈ cycB φ ϑ ht c d ⟨0, by omega⟩ := by
    rw [← hnext_last] at hz_φ ⊢
    exact mem_cycB_next_of_edge hcyc hϑ he hu_e huB hz_e hz_φ
  have hz_ϑ : ϑ z = d ⟨1, by omega⟩ := cycNext_zero ht ▸ (mem_cycB_iff.mp hzB).2
  have hzv_ne : z ≠ v := fun hEq ↦ c.injective.ne (fin_mk_ne (by omega))
    (hz_φ.symm.trans (hEq ▸ (mem_cycC_iff.mp hvC).1))
  exact hzv_ne (hϑ.injOn he hz_e hv_e (hz_ϑ.trans (mem_cycC_iff.mp hvC).2.symm))

/-- Elimination of cyclic fiber-image pairs of length $t \ge 3$ in the graph case $r = 2$. -/
private lemma false_of_cyclic_r_eq_two {k t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph 2 V} {φ ϑ : V → Fin k} (hrk : 2 ≤ k) (hkV : k ≤ Fintype.card V)
    (hno : HasNoIsolatedVertices H)
    (hdeg : (3 * (k : ℝ) - 5) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete 2 (Fin k)) φ) (hϑ : H.IsHom (complete 2 (Fin k)) ϑ)
    {ht : 2 ≤ t} (ht3 : 3 ≤ t) {c d : Fin t ↪ Fin k} (hcyc : IsCyclicFiberPair φ ϑ ht c d) :
    False := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hdeg' : (3 * (k : ℝ) - 3 * 2 + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ) := by convert hdeg using 2; ring
  have hJ_empty : largeColors k φ = ∅ := card_eq_zero.mp (Nat.le_zero.mp
    (prelim_A_card_largeColors_le_of_lt le_rfl hrk hno.edges_nonempty hdeg' hφ))
  have hsmall_all : ∀ j : Fin k, (#(fiberFinset φ j) : ℝ) <
      3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) := fun j ↦ by
    have hj : j ∉ largeColors k φ := by rw [hJ_empty]; exact notMem_empty j
    rw [mem_largeColors_iff, isLargeSet_iff] at hj; exact not_le.mp hj
  have hsum_step : ∀ {c' d' : Fin t ↪ Fin k}, IsCyclicFiberPair φ ϑ ht c' d' →
      ∑ i : Fin t, (#(fiberFinset φ (c' i)) + #(cycB φ ϑ ht c' d' i)) ≤
        t * (Fintype.card V - H.minPosCodegree) := fun {c' d'} hcyc' ↦ by
    let prev : Fin t ≃ Fin t := cycRot ht ⟨t - 1, by omega⟩
    have hpt : ∀ i : Fin t, #(fiberFinset φ (c' i)) + #(cycB φ ϑ ht c' d' (prev i)) ≤
        Fintype.card V - H.minPosCodegree := fun i ↦ by
      obtain ⟨x, hxC⟩ := cycC_nonempty hcyc' i
      obtain ⟨e₀, he₀, hx_e₀⟩ := (hasNoIsolatedVertices_iff_exists_mem_edges.mp hno) x
      have hx_sh : ({x} : Finset V) ∈ H.shadow := (H.mem_shadow_iff (by omega)).mpr
        ⟨card_singleton x, e₀, he₀, singleton_subset_iff.mpr hx_e₀⟩
      have hdisj : Disjoint (H.neighborhood {x})
          (fiberFinset φ (c' i) ∪ cycB φ ϑ ht c' d' (prev i)) := by
        rw [Finset.disjoint_left]; intro w hw hmem
        have hw_edge : insert w ({x} : Finset V) ∈ H.edges :=
          (mem_neighborhood_iff_insert_edges (r := 2) (by omega) (card_singleton x)).mp hw
        have hwx : w ≠ x := fun h ↦ H.notMem_neighborhood_self (mem_singleton.mpr h) hw
        rcases mem_union.mp hmem with hw_φ | hw_B
        · exact hwx (hφ.injOn hw_edge (mem_insert_self w _)
            (mem_insert_of_mem (mem_singleton_self x))
            ((mem_fiberFinset_iff.mp hw_φ).trans (mem_cycC_iff.mp hxC).1.symm))
        · exact hwx (hϑ.injOn hw_edge (mem_insert_self w _)
            (mem_insert_of_mem (mem_singleton_self x))
            ((cycNext_cycRot_pred ht i ▸ (mem_cycB_iff.mp hw_B).2).trans
              (mem_cycC_iff.mp hxC).2.symm))
      have hdisj_in : Disjoint (fiberFinset φ (c' i)) (cycB φ ϑ ht c' d' (prev i)) := by
        rw [Finset.disjoint_left]; intro w hw₁ hw₂
        exact cycNext_ne ht (prev i) ((cycNext_cycRot_pred ht i).trans
          (c'.injective ((mem_fiberFinset_iff.mp hw₁).symm.trans (mem_cycB_iff.mp hw₂).1)))
      have hunion := (card_le_univ (H.neighborhood {x} ∪
        (fiberFinset φ (c' i) ∪ cycB φ ϑ ht c' d' (prev i)))).trans_eq card_univ
      rw [card_union_of_disjoint hdisj, card_union_of_disjoint hdisj_in] at hunion
      have hmin := minPosCodegree_le_card_neighborhood (by omega) hx_sh
      omega
    have hsum := sum_le_sum fun i (_ : i ∈ (univ : Finset (Fin t))) ↦ hpt i
    rw [sum_add_distrib, Equiv.sum_comp prev (fun i ↦ #(cycB φ ϑ ht c' d' i)),
      sum_const, card_univ, Fintype.card_fin, smul_eq_mul, ← sum_add_distrib] at hsum
    exact hsum
  have h1 := hsum_step hcyc
  have h2 := hsum_step (isCyclicFiberPair_flip hcyc)
  simp only [cycB_flip, Function.Embedding.trans_apply, Equiv.coe_toEmbedding] at h2
  rw [sum_add_distrib, Equiv.sum_comp (cycFlipC ht) (fun i ↦ #(fiberFinset φ (c i))),
    Equiv.sum_comp (cycFlipC ht) (fun i ↦ #(cycC φ ϑ c d i))] at h2
  rw [sum_add_distrib] at h1
  have hsum_BC : ∑ i : Fin t, #(cycC φ ϑ c d i) + ∑ i : Fin t, #(cycB φ ϑ ht c d i) =
      ∑ i : Fin t, #(fiberFinset φ (c i)) := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ ↦ card_cycC_add_card_cycB hcyc i
  have h3sum : 3 * ∑ i : Fin t, #(fiberFinset φ (c i)) ≤
      2 * t * (Fintype.card V - H.minPosCodegree) := by rw [Nat.mul_assoc]; omega
  have hk2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
  have hden_pos : (0 : ℝ) < 3 * (k : ℝ) - 2 := by linarith
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hdiff_lt : ((Fintype.card V - H.minPosCodegree : ℕ) : ℝ) <
      3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) := by
    rw [Nat.cast_sub ((H.minPosCodegree_le_card (by omega)).trans (Nat.sub_le _ _))]
    have : (Fintype.card V : ℝ) - (3 * (k : ℝ) - 5) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) =
        3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) := by field_simp [hden_pos.ne']; ring
    linarith
  have hcyc_sum_lt : (∑ j ∈ univ.map c, (#(fiberFinset φ j) : ℝ)) <
      2 * (t : ℝ) * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) := by
    simp only [sum_map]
    have h3_real : 3 * ∑ i : Fin t, (#(fiberFinset φ (c i)) : ℝ) ≤
        2 * (t : ℝ) * ((Fintype.card V - H.minPosCodegree : ℕ) : ℝ) := by exact_mod_cast h3sum
    have hmul := mul_lt_mul_of_pos_left hdiff_lt (by positivity : (0 : ℝ) < 2 * (t : ℝ))
    have hring : 2 * (t : ℝ) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) =
        3 * (2 * (t : ℝ) * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by ring
    linarith
  have htk : t ≤ k := by
    have := (card_le_univ (univ.map c)).trans_eq (Fintype.card_fin k)
    rwa [card_map, card_univ, Fintype.card_fin] at this
  have hrest_le : (∑ j ∈ (univ.map c)ᶜ, (#(fiberFinset φ j) : ℝ)) ≤
      ((k : ℝ) - t) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by
    refine (sum_le_sum fun j _ ↦ (hsmall_all j).le).trans_eq ?_
    rw [sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin, card_map, card_univ,
      Fintype.card_fin, Nat.cast_sub htk]
  have htot_real : (∑ j ∈ univ.map c, (#(fiberFinset φ j) : ℝ)) +
      ∑ j ∈ (univ.map c)ᶜ, (#(fiberFinset φ j) : ℝ) = (Fintype.card V : ℝ) := by
    rw [sum_add_sum_compl, ← Nat.cast_sum, ← card_filter_mem_eq_sum_card_fiberFinset,
      filter_true_of_mem fun _ _ ↦ mem_univ _, card_univ]
  have ht3' : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
  have hlt_n : 2 * (t : ℝ) * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) +
      ((k : ℝ) - t) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) < (Fintype.card V : ℝ) := by
    have : 2 * (t : ℝ) * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) +
        ((k : ℝ) - t) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) =
        (3 * (k : ℝ) - t) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) := by
      field_simp [hden_pos.ne']; ring
    rw [this]
    exact mul_lt_of_lt_one_left hn_pos ((div_lt_one hden_pos).mpr (by linarith))
  linarith

/-- In the large-$k$ regime with $r \ge 3$, no $(r - 2)$-shadow pair links $C_1$ and $B_{t-1}$. -/
private lemma claim_C2_Bt {r k t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr3 : 3 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H)
    (hregime : (4 * (r : ℝ) - 2) / 3 ≤ (k : ℝ))
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hϑ : H.IsHom (complete r (Fin k)) ϑ)
    {ht : 2 ≤ t} (ht3 : 3 ≤ t) {c d : Fin t ↪ Fin k} (hcyc : IsCyclicFiberPair φ ϑ ht c d)
    {v u : V} (hv : v ∈ cycC φ ϑ c d ⟨1, by omega⟩)
    (hu : u ∈ cycB φ ϑ ht c d ⟨t - 1, by omega⟩) :
    ({v, u} : Finset V) ∉ (H.iterShadowHypergraph (r - 2)).edges := by
  intro huv
  obtain ⟨e, he, huv_e, _, hcompl_small, _, _⟩ :=
    prelim_C_pair_in_shadow_of_lt (by omega) hrk hdeg hφ huv
  have hv_e : v ∈ e := huv_e (mem_insert_self v {u})
  have hu_e : u ∈ e := huv_e (mem_insert_of_mem (mem_singleton_self u))
  have hc0_not : c ⟨0, by omega⟩ ∉ e.image φ :=
    c0_notMem_image_of_C1_Bt ht3 hcyc hϑ he hv_e hv hu_e hu
  have himg_card : #(e.image φ) = r := mem_edges_complete.mp (hφ.image_mem he)
  have hr1k : r + 1 ≤ k := by
    have := (card_le_univ (insert (c ⟨0, by omega⟩) (e.image φ))).trans_eq (Fintype.card_fin k)
    rwa [card_insert_of_notMem hc0_not, himg_card] at this
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hden_pos : (0 : ℝ) < 3 * (k : ℝ) - 2 := by linarith
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  let R : Finset (Fin k) := (e.image φ ∪ {c ⟨0, by omega⟩})ᶜ
  have hR_card : #R = k - r - 1 := by
    rw [card_compl, Fintype.card_fin, union_singleton, card_insert_of_notMem hc0_not, himg_card]
    omega
  have hw_lower : ∀ w ∈ e \ {v, u},
      4 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) < (#(fiberFinset φ (φ w)) : ℝ) := by
    intro w hw
    obtain ⟨hw_e, hw_not_vu⟩ := mem_sdiff.mp hw
    have hvw : v ≠ w := fun hEq ↦ hw_not_vu (hEq ▸ mem_insert_self v {u})
    have huw : u ≠ w := fun hEq ↦ hw_not_vu (hEq ▸ mem_insert_of_mem (mem_singleton_self u))
    have hnbhd_sub : H.neighborhood (e.erase w) ⊆
        fiberFinset φ (φ w) ∪ univ.filter (fun z ↦ φ z ∈ R) := by
      intro z hz
      rcases notMem_image_erase_of_codegree (by omega) hφ he hw_e hz with hEq | hcompl
      · exact mem_union_left _ (mem_fiberFinset_iff.mpr hEq)
      · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ z, mem_compl.mpr fun hmem ↦ ?_⟩)
        rcases mem_union.mp hmem with h_e | h_c0
        · exact (mem_compl.mp hcompl) h_e
        · exact c0_notMem_image_of_C1_Bt ht3 hcyc hϑ
            ((mem_neighborhood_iff_insert_edges (by omega)
              (by rw [card_erase_of_mem hw_e, H.edge_card e he])).mp hz)
            (mem_insert_of_mem (mem_erase.mpr ⟨hvw, hv_e⟩)) hv
            (mem_insert_of_mem (mem_erase.mpr ⟨huw, hu_e⟩)) hu
            (mem_singleton.mp h_c0 ▸ mem_image_of_mem φ (mem_insert_self z _))
    have hnat : H.minPosCodegree ≤ #(fiberFinset φ (φ w)) + ∑ j ∈ R, #(fiberFinset φ j) :=
      (minPosCodegree_le_card_neighborhood (by omega)
        (UniformHypergraph.erase_mem_shadow he hw_e)).trans
        ((card_le_card hnbhd_sub).trans ((card_union_le _ _).trans
          (Nat.add_le_add_left (card_filter_mem_eq_sum_card_fiberFinset φ R).le _)))
    have hsum_R : ∑ j ∈ R, (#(fiberFinset φ j) : ℝ) ≤
        ((k - r - 1 : ℕ) : ℝ) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by
      refine (sum_le_sum fun j hj ↦ ?_).trans_eq (by rw [sum_const, nsmul_eq_mul, hR_card])
      have hj_c : j ∈ (e.image φ)ᶜ :=
        mem_compl.mpr fun hj_e ↦ (mem_compl.mp hj) (mem_union_left _ hj_e)
      have hj_not := hcompl_small j hj_c
      rw [isLargeSet_iff] at hj_not; exact (not_le.mp hj_not).le
    have hcodeg_le : (H.minPosCodegree : ℝ) ≤ (#(fiberFinset φ (φ w)) : ℝ) +
        ((k : ℝ) - r - 1) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by
      have h1 : (H.minPosCodegree : ℝ) ≤
          (#(fiberFinset φ (φ w)) : ℝ) + ∑ j ∈ R, (#(fiberFinset φ j) : ℝ) := by
        exact_mod_cast hnat
      have h2 : ((k - r - 1 : ℕ) : ℝ) = (k : ℝ) - r - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ k - r), Nat.cast_sub hrk]; norm_num
      rw [h2] at hsum_R; linarith
    have hid : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) -
        ((k : ℝ) - r - 1) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) =
        4 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) := by field_simp [hden_pos.ne']; ring
    linarith
  have hvu_ne : v ≠ u := fun hEq ↦ c.injective.ne (fin_mk_ne (by omega))
    ((mem_cycC_iff.mp hv).1.symm.trans (hEq ▸ (mem_cycB_iff.mp hu).1))
  have hsdiff_img_card : #((e \ {v, u}).image φ) = r - 2 := by
    rw [card_image_of_injOn ((hφ.injOn he).mono sdiff_subset), card_sdiff_of_subset huv_e,
      H.edge_card e he, card_pair hvu_ne]
  have hsdiff_sub_J : (e \ {v, u}).image φ ⊆ largeColors k φ := by
    intro j hj; obtain ⟨w, hw, rfl⟩ := mem_image.mp hj
    refine mem_largeColors_iff.mpr (isLargeSet_iff.mpr ?_)
    have hlt := hw_lower w hw
    have : 3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) ≤
        4 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) :=
      div_le_div_of_nonneg_right (by linarith) hden_pos.le
    linarith
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hJ_le := prelim_A_card_largeColors_le_of_lt (by omega) hrk hno.edges_nonempty hdeg hφ
  have hJ_eq : (e \ {v, u}).image φ = largeColors k φ :=
    eq_of_subset_of_card_le hsdiff_sub_J (by rw [hsdiff_img_card]; exact hJ_le)
  have hJ_card : #(largeColors k φ) = r - 2 := by rw [← hJ_eq, hsdiff_img_card]
  have hsum_J : ((r - 2 : ℕ) : ℝ) * (4 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) <
      ∑ j ∈ largeColors k φ, (#(fiberFinset φ j) : ℝ) := by
    refine (by rw [sum_const, nsmul_eq_mul, hJ_card] : _ = ∑ _j ∈ largeColors k φ, _).trans_lt
      (sum_lt_sum_of_nonempty (card_pos.mp (by rw [hJ_card]; omega)) fun i hi ↦ ?_)
    obtain ⟨w, hw, rfl⟩ := mem_image.mp (hJ_eq.symm ▸ hi); exact hw_lower w hw
  have hJc_card : #((largeColors k φ)ᶜ) = k - r + 2 := by
    rw [card_compl, Fintype.card_fin, hJ_card]; omega
  have hpre := prelim_A_preimage_card_ge (by omega) hrk hno.edges_nonempty hφ
    (J := (largeColors k φ)ᶜ) (by rw [hJc_card]; omega)
  rw [hJc_card] at hpre
  have hpos_coef : (0 : ℝ) < ((k - r + 2 : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ) :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hsum_Jc := (mul_lt_mul_of_pos_left hdeg hpos_coef).trans_le hpre
  have htot : (∑ j ∈ largeColors k φ, (#(fiberFinset φ j) : ℝ)) +
      ∑ j ∈ (largeColors k φ)ᶜ, (#(fiberFinset φ j) : ℝ) = (Fintype.card V : ℝ) := by
    rw [sum_add_sum_compl, ← Nat.cast_sum, ← card_filter_mem_eq_sum_card_fiberFinset,
      filter_true_of_mem fun _ _ ↦ mem_univ _, card_univ]
  have hpoly_nonneg : 0 ≤ ((r : ℝ) - 2) * (k : ℝ) - ((r : ℝ) ^ 2 - 3 * r + 4) := by
    by_cases hr_eq3 : r = 3
    · subst hr_eq3
      have hk4 : (4 : ℝ) ≤ (k : ℝ) := by
        have h3k : 10 ≤ 3 * k := by
          have : (10 : ℝ) ≤ 3 * (k : ℝ) := by norm_num at hregime; linarith
          exact_mod_cast this
        exact_mod_cast (by omega : 4 ≤ k)
      norm_num; linarith
    · have hr4 : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast (by omega : 4 ≤ r)
      nlinarith
  have hkr1_pos : (0 : ℝ) < (k : ℝ) - r + 1 := by
    have : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
    linarith
  rw [show ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 by rw [Nat.cast_sub (by omega)]; norm_num] at hsum_J
  rw [show ((k - r + 2 : ℕ) : ℝ) = (k : ℝ) - r + 2 by rw [Nat.cast_add, Nat.cast_sub hrk]; norm_num,
    show ((k - r + 1 : ℕ) : ℝ) = (k : ℝ) - r + 1 by rw [Nat.cast_add, Nat.cast_sub hrk]; norm_num]
    at hsum_Jc
  have halg : ((r : ℝ) - 2) * (4 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) +
      (((k : ℝ) - r + 2) / ((k : ℝ) - r + 1)) *
        ((3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ)) =
      (1 + (((r : ℝ) - 2) * (k : ℝ) - ((r : ℝ) ^ 2 - 3 * r + 4)) /
        ((3 * (k : ℝ) - 2) * ((k : ℝ) - r + 1))) * (Fintype.card V : ℝ) := by
    field_simp [hden_pos.ne', hkr1_pos.ne']; ring
  have hdiv_nn : 0 ≤ (((r : ℝ) - 2) * (k : ℝ) - ((r : ℝ) ^ 2 - 3 * r + 4)) /
      ((3 * (k : ℝ) - 2) * ((k : ℝ) - r + 1)) :=
    div_nonneg hpoly_nonneg (mul_nonneg hden_pos.le hkr1_pos.le)
  nlinarith

/-- Lower bound $|C_0| + |C_{t-1}| > \frac{4n}{3k - 2}$ in the large-$k$ regime with $r \ge 3$. -/
private lemma claim_size_of_C0_Ct {r k t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr3 : 3 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H)
    (hregime : (4 * (r : ℝ) - 2) / 3 ≤ (k : ℝ))
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hϑ : H.IsHom (complete r (Fin k)) ϑ)
    {ht : 2 ≤ t} (ht3 : 3 ≤ t) {c d : Fin t ↪ Fin k} (hcyc : IsCyclicFiberPair φ ϑ ht c d) :
    4 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) <
      (#(cycC φ ϑ c d ⟨0, by omega⟩) : ℝ) + (#(cycC φ ϑ c d ⟨t - 1, by omega⟩) : ℝ) := by
  by_contra hnot_gt
  push Not at hnot_gt
  have hdeg_main : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ) := by
    rwa [mainCodegreeThresholdVal_eq_right (by omega) hregime]
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hden_pos : (0 : ℝ) < 3 * (k : ℝ) - 2 := by linarith
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have h3kr4 : 4 ≤ 3 * k - 3 * r + 1 := by
    by_cases hr_eq3 : r = 3
    · subst hr_eq3
      have h3k : 10 ≤ 3 * k := by
        have : (10 : ℝ) ≤ 3 * (k : ℝ) := by norm_num at hregime; linarith
        exact_mod_cast this
      omega
    · have hnat : 4 * r ≤ 3 * k + 2 := by exact_mod_cast (by linarith :
        4 * (r : ℝ) ≤ 3 * (k : ℝ) + 2)
      omega
  obtain ⟨v, hvC₁⟩ := cycC_nonempty hcyc ⟨1, by omega⟩
  have hc_ne_1t : c ⟨t - 1, by omega⟩ ≠ c ⟨1, by omega⟩ := c.injective.ne (fin_mk_ne (by omega))
  obtain ⟨e₀, he₀, hv_e₀, hct_e₀, hJ_e₀, _, _⟩ := prelim_B_pair_ordered (by omega) hrk hkV hno
    hdeg_main hφ (mem_fiberFinset_iff.mpr (mem_cycC_iff.mp hvC₁).1)
    (mem_erase.mpr ⟨hc_ne_1t, mem_univ _⟩)
  have hC0_of_adj : ∀ {f : Finset V}, f ∈ H.edges → v ∈ f →
      ∀ z ∈ f, φ z = c ⟨0, by omega⟩ → z ∈ cycC φ ϑ c d ⟨0, by omega⟩ := by
    intro f hf hv_f z hz_f hz_φ
    have hzv : z ≠ v := fun hEq ↦ c.injective.ne (fin_mk_ne (by omega))
      (hz_φ.symm.trans (hEq ▸ (mem_cycC_iff.mp hvC₁).1))
    have hz_mem := (cycC_union_cycB_eq_fiberFinset hcyc ⟨0, by omega⟩).symm ▸
      mem_fiberFinset_iff.mpr hz_φ
    rcases mem_union.mp hz_mem with hzC | hzB
    · exact hzC
    · exact absurd (hϑ.injOn hf hz_f hv_f
        ((cycNext_zero ht ▸ (mem_cycB_iff.mp hzB).2).trans (mem_cycC_iff.mp hvC₁).2.symm)) hzv
  have hex_e : ∃ e ∈ H.edges, v ∈ e ∧ c ⟨t - 1, by omega⟩ ∈ e.image φ ∧
      c ⟨0, by omega⟩ ∉ e.image φ ∧ largeColors k φ \ {c ⟨0, by omega⟩} ⊆ e.image φ := by
    by_cases hc0 : c ⟨0, by omega⟩ ∈ e₀.image φ
    · obtain ⟨w, hw_e₀, hw_φ⟩ := mem_image.mp hc0
      have hvw : v ≠ w := fun hEq ↦ c.injective.ne (fin_mk_ne (by omega))
        ((mem_cycC_iff.mp hvC₁).1.symm.trans (hEq ▸ hw_φ))
      have hgt_C0 : #(cycC φ ϑ c d ⟨0, by omega⟩) < #(H.neighborhood (e₀.erase w)) := by
        have h4_le : 4 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) ≤
            (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right hden_pos]
          have h4' : (4 : ℝ) ≤ 3 * (k : ℝ) - 3 * r + 1 := by
            have : ((4 : ℕ) : ℝ) ≤ ((3 * k - 3 * r + 1 : ℕ) : ℝ) := by exact_mod_cast h3kr4
            rw [Nat.cast_add, Nat.cast_sub (by omega : 3 * r ≤ 3 * k)] at this
            push_cast at this; linarith
          exact mul_le_mul_of_nonneg_right h4' hn_pos.le
        have hmin_nbhd : (H.minPosCodegree : ℝ) ≤ (#(H.neighborhood (e₀.erase w)) : ℝ) := by
          exact_mod_cast minPosCodegree_le_card_neighborhood (by omega)
            (UniformHypergraph.erase_mem_shadow he₀ hw_e₀)
        have hC_nn : (0 : ℝ) ≤ (#(cycC φ ϑ c d ⟨t - 1, by omega⟩) : ℝ) := Nat.cast_nonneg _
        exact_mod_cast (by linarith : (#(cycC φ ϑ c d ⟨0, by omega⟩) : ℝ) <
          (#(H.neighborhood (e₀.erase w)) : ℝ))
      obtain ⟨w', hw'_nbhd, hw'_not_C0⟩ := not_subset.mp
        (fun hsub ↦ (not_le.mpr hgt_C0) (card_le_card hsub))
      have hw'_edge : insert w' (e₀.erase w) ∈ H.edges := (mem_neighborhood_iff_insert_edges
        (by omega) (by rw [card_erase_of_mem hw_e₀, H.edge_card e₀ he₀])).mp hw'_nbhd
      have hw'_φ_ne : φ w' ≠ c ⟨0, by omega⟩ := fun hEq ↦ hw'_not_C0
        (hC0_of_adj hw'_edge
          (mem_insert_of_mem (mem_erase.mpr ⟨hvw, hv_e₀⟩)) w' (mem_insert_self w' _) hEq)
      obtain ⟨u₀, hu₀_e₀, hu₀_φ⟩ := mem_image.mp hct_e₀
      have hu₀w : u₀ ≠ w := fun hEq ↦ c.injective.ne (fin_mk_ne (by omega))
        (hu₀_φ.symm.trans (hEq ▸ hw_φ))
      have hc0_not_er : c ⟨0, by omega⟩ ∉ (e₀.erase w).image φ := fun h ↦ by
        obtain ⟨y, hy_er, hy_eq⟩ := mem_image.mp h
        exact (mem_erase.mp hy_er).1 (hφ.injOn he₀ (mem_erase.mp hy_er).2 hw_e₀
          (hy_eq.trans hw_φ.symm))
      refine ⟨insert w' (e₀.erase w), hw'_edge,
        mem_insert_of_mem (mem_erase.mpr ⟨hvw, hv_e₀⟩),
        mem_image.mpr ⟨u₀, mem_insert_of_mem (mem_erase.mpr ⟨hu₀w, hu₀_e₀⟩), hu₀_φ⟩, ?_, ?_⟩
      · rw [image_insert]; exact fun h ↦ (mem_insert.mp h).elim hw'_φ_ne.symm hc0_not_er
      · intro j hj
        obtain ⟨y, hy_e₀, rfl⟩ := mem_image.mp (hJ_e₀ (mem_sdiff.mp hj).1)
        have hyw : y ≠ w := fun hEq ↦ (mem_sdiff.mp hj).2 (mem_singleton.mpr (hEq ▸ hw_φ))
        exact mem_image_of_mem φ (mem_insert_of_mem (mem_erase.mpr ⟨hyw, hy_e₀⟩))
    · exact ⟨e₀, he₀, hv_e₀, hct_e₀, hc0, sdiff_subset.trans hJ_e₀⟩
  obtain ⟨e, he, hv_e, hct_e, hc0_not, hJ_sub⟩ := hex_e
  obtain ⟨u, hu_e, hu_φ⟩ := mem_image.mp hct_e
  have hvu : v ≠ u := fun hEq ↦ hc_ne_1t (hu_φ.symm.trans (hEq ▸ (mem_cycC_iff.mp hvC₁).1))
  have himg_card : #(e.image φ) = r := mem_edges_complete.mp (hφ.image_mem he)
  have hr1k : r + 1 ≤ k := by
    have := (card_le_univ (insert (c ⟨0, by omega⟩) (e.image φ))).trans_eq (Fintype.card_fin k)
    rwa [card_insert_of_notMem hc0_not, himg_card] at this
  let R : Finset (Fin k) := (e.image φ ∪ {c ⟨0, by omega⟩})ᶜ
  have hR_card : #R = k - r - 1 := by
    rw [card_compl, Fintype.card_fin, union_singleton, card_insert_of_notMem hc0_not, himg_card]
    omega
  have hnbhd_sub : H.neighborhood (e.erase u) ⊆
      (cycC φ ϑ c d ⟨0, by omega⟩ ∪ cycC φ ϑ c d ⟨t - 1, by omega⟩) ∪
        univ.filter (fun z ↦ φ z ∈ R) := by
    intro z hz
    have hz_ins : insert z (e.erase u) ∈ H.edges := (mem_neighborhood_iff_insert_edges
      (by omega) (by rw [card_erase_of_mem hu_e, H.edge_card e he])).mp hz
    have hv_ins : v ∈ insert z (e.erase u) := mem_insert_of_mem (mem_erase.mpr ⟨hvu, hv_e⟩)
    rcases notMem_image_erase_of_codegree (by omega) hφ he hu_e hz with hEq | hcompl
    · refine mem_union_left _ (mem_union_right _ ?_)
      have hz_mem := (cycC_union_cycB_eq_fiberFinset hcyc ⟨t - 1, by omega⟩).symm ▸
        mem_fiberFinset_iff.mpr (hEq.trans hu_φ)
      rcases mem_union.mp hz_mem with hzC | hzB
      · exact hzC
      · have hvz : v ≠ z := fun h ↦ hc_ne_1t ((hEq.trans hu_φ).symm.trans
          (h ▸ (mem_cycC_iff.mp hvC₁).1))
        have hvz_sh : ({v, z} : Finset V) ∈ (H.iterShadowHypergraph (r - 2)).edges :=
          (mem_iterShadow_sub_two_iff (by omega)).mpr ⟨hvz, insert z (e.erase u), hz_ins,
            fun x hx ↦ (mem_insert.mp hx).elim (· ▸ hv_ins)
              (fun hxz ↦ (mem_singleton.mp hxz).symm ▸ mem_insert_self z _)⟩
        exact absurd hvz_sh (claim_C2_Bt hr3 hrk hkV hno hregime hdeg hφ hϑ ht3 hcyc hvC₁ hzB)
    · by_cases hzc0 : φ z = c ⟨0, by omega⟩
      · exact mem_union_left _ (mem_union_left _
          (hC0_of_adj hz_ins hv_ins z (mem_insert_self z _) hzc0))
      · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ z, mem_compl.mpr fun hmem ↦ ?_⟩)
        exact (mem_union.mp hmem).elim (mem_compl.mp hcompl) (fun h ↦ hzc0 (mem_singleton.mp h))
  have hnat : H.minPosCodegree ≤ #(cycC φ ϑ c d ⟨0, by omega⟩) +
      #(cycC φ ϑ c d ⟨t - 1, by omega⟩) + ∑ j ∈ R, #(fiberFinset φ j) := by
    have h1 := (minPosCodegree_le_card_neighborhood (by omega)
      (UniformHypergraph.erase_mem_shadow he hu_e)).trans
      ((card_le_card hnbhd_sub).trans (card_union_le _ _))
    have h2 := card_union_le (cycC φ ϑ c d ⟨0, by omega⟩) (cycC φ ϑ c d ⟨t - 1, by omega⟩)
    have h3 := (card_filter_mem_eq_sum_card_fiberFinset φ R).le
    omega
  have hsum_R : ∑ j ∈ R, (#(fiberFinset φ j) : ℝ) ≤
      ((k : ℝ) - r - 1) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by
    have h1 : ∑ j ∈ R, (#(fiberFinset φ j) : ℝ) ≤
        ((k - r - 1 : ℕ) : ℝ) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by
      refine (sum_le_sum fun j hj ↦ ?_).trans_eq (by rw [sum_const, nsmul_eq_mul, hR_card])
      have hj_not_J : j ∉ largeColors k φ := fun hjJ ↦ (mem_compl.mp hj) (mem_union_left _
        (hJ_sub (mem_sdiff.mpr ⟨hjJ, fun hc0 ↦ (mem_compl.mp hj) (mem_union_right _ hc0)⟩)))
      rw [mem_largeColors_iff, isLargeSet_iff] at hj_not_J; exact (not_le.mp hj_not_J).le
    rwa [show ((k - r - 1 : ℕ) : ℝ) = (k : ℝ) - r - 1 by
      rw [Nat.cast_sub (by omega : 1 ≤ k - r), Nat.cast_sub hrk]; norm_num] at h1
  have hreal_nat : (H.minPosCodegree : ℝ) ≤
      ((#(cycC φ ϑ c d ⟨0, by omega⟩) : ℝ) + (#(cycC φ ϑ c d ⟨t - 1, by omega⟩) : ℝ)) +
        ∑ j ∈ R, (#(fiberFinset φ j) : ℝ) := by exact_mod_cast hnat
  have hid : 4 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) +
      ((k : ℝ) - r - 1) * (3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) =
      (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) := by
    field_simp [hden_pos.ne']; ring
  linarith

/-- Consecutive half-fiber and full-fiber size bounds around the cycle in the large-$k$ regime:
$|C_i| + |C_{i+1}| > \frac{4n}{3k - 2}$, $|B_i| + |B_{i+1}| > \frac{4n}{3k - 2}$, and
$|V_{c_i}| + |V_{c_{i+1}}| > \frac{8n}{3k - 2}$. -/
private lemma claim_size_of_Bi {r k t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr3 : 3 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H)
    (hregime : (4 * (r : ℝ) - 2) / 3 ≤ (k : ℝ))
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hϑ : H.IsHom (complete r (Fin k)) ϑ)
    {ht : 2 ≤ t} (ht3 : 3 ≤ t) {c d : Fin t ↪ Fin k} (hcyc : IsCyclicFiberPair φ ϑ ht c d)
    (i : Fin t) :
    4 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) <
        (#(cycC φ ϑ c d i) : ℝ) + (#(cycC φ ϑ c d (cycNext ht i)) : ℝ) ∧
      4 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) <
        (#(cycB φ ϑ ht c d i) : ℝ) + (#(cycB φ ϑ ht c d (cycNext ht i)) : ℝ) ∧
      8 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) <
        (#(fiberFinset φ (c i)) : ℝ) + (#(fiberFinset φ (c (cycNext ht i))) : ℝ) := by
  have hC_all : ∀ {c' d' : Fin t ↪ Fin k}, IsCyclicFiberPair φ ϑ ht c' d' → ∀ j : Fin t,
      4 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) <
        (#(cycC φ ϑ c' d' j) : ℝ) + (#(cycC φ ϑ c' d' (cycNext ht j)) : ℝ) := by
    intro c' d' hcyc' j
    have hrot := claim_size_of_C0_Ct hr3 hrk hkV hno hregime hdeg hφ hϑ ht3
      (isCyclicFiberPair_rot hcyc' (cycNext ht j))
    rw [cycC_rot, cycC_rot, cycRot_zero_apply, cycRot_next_apply_last, add_comm] at hrot
    exact hrot
  have hC := hC_all hcyc i
  have hB : 4 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) <
      (#(cycB φ ϑ ht c d i) : ℝ) + (#(cycB φ ϑ ht c d (cycNext ht i)) : ℝ) := by
    let j : Fin t := cycFlipC ht (cycNext ht i)
    have hflip := hC_all (isCyclicFiberPair_flip hcyc) j
    rw [cycC_flip, cycC_flip] at hflip
    have hj1 : cycFlipC ht j = cycNext ht i := cycFlipC_apply_self ht (cycNext ht i)
    have hj2 : cycFlipC ht (cycNext ht j) = i := by
      have hEq : cycNext ht (cycFlipC ht (cycNext ht j)) = cycNext ht i := by
        rw [← cycFlipD_apply, cycFlipD_next_eq_cycFlipC, hj1]
      have hEq' : cycRot ht ⟨1, by omega⟩ (cycFlipC ht (cycNext ht j)) =
          cycRot ht ⟨1, by omega⟩ i := by simpa only [cycRot_one_apply] using hEq
      exact (cycRot ht ⟨1, by omega⟩).injective hEq'
    rw [hj1, hj2, add_comm] at hflip; exact hflip
  have hsum_i : (#(cycC φ ϑ c d i) : ℝ) + (#(cycB φ ϑ ht c d i) : ℝ) =
      (#(fiberFinset φ (c i)) : ℝ) := by exact_mod_cast card_cycC_add_card_cycB hcyc i
  have hsum_n : (#(cycC φ ϑ c d (cycNext ht i)) : ℝ) +
      (#(cycB φ ϑ ht c d (cycNext ht i)) : ℝ) =
      (#(fiberFinset φ (c (cycNext ht i))) : ℝ) := by
    exact_mod_cast card_cycC_add_card_cycB hcyc (cycNext ht i)
  refine ⟨hC, hB, ?_⟩
  have : 4 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) +
      4 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) =
      8 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) := by ring
  linarith

/-- In the large-$k$ regime with $r \ge 3$, at most two cycle colors lie outside `largeColors k φ`,
and hence $t \le r$. -/
private lemma claim_many_large_parts {r k t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr3 : 3 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H)
    (hregime : (4 * (r : ℝ) - 2) / 3 ≤ (k : ℝ))
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hϑ : H.IsHom (complete r (Fin k)) ϑ)
    {ht : 2 ≤ t} (ht3 : 3 ≤ t) {c d : Fin t ↪ Fin k} (hcyc : IsCyclicFiberPair φ ϑ ht c d) :
    #(univ.map c \ largeColors k φ) ≤ 2 ∧ t ≤ r := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hJ_le := prelim_A_card_largeColors_le_of_lt (by omega) hrk hno.edges_nonempty hdeg hφ
  have hle2 : #(univ.map c \ largeColors k φ) ≤ 2 := by
    by_contra hgt2
    have hge3 : 3 ≤ #(univ.filter (fun i : Fin t ↦ c i ∉ largeColors k φ)) := by
      have hmap_eq : (univ.filter (fun i : Fin t ↦ c i ∉ largeColors k φ)).map c =
          univ.map c \ largeColors k φ := by
        ext x; simp only [mem_map, mem_filter, mem_univ, true_and, mem_sdiff]
        exact ⟨fun ⟨i, hi, hEq⟩ ↦ ⟨⟨i, hEq⟩, hEq ▸ hi⟩, fun ⟨⟨i, hEq⟩, hx⟩ ↦ ⟨i, hEq ▸ hx, hEq⟩⟩
      have hc := congrArg Finset.card hmap_eq
      rw [card_map] at hc; omega
    obtain ⟨S_idx, hS_sub, hS_card⟩ := exists_subset_card_eq hge3
    let L₃ : Finset (Fin k) := (S_idx.map (cycRot ht ⟨1, by omega⟩).toEmbedding).map c
    have hL₃_card : #L₃ = 3 := by rw [card_map, card_map, hS_card]
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hden_pos : (0 : ℝ) < 3 * (k : ℝ) - 2 := by linarith
    have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
    have hL₃_gt5 : ∀ j ∈ L₃, 5 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) <
        (#(fiberFinset φ j) : ℝ) := by
      intro j hj
      obtain ⟨i', hi', rfl⟩ := mem_map.mp hj
      obtain ⟨i, hiS, rfl⟩ := mem_map.mp hi'
      have hi_small : c i ∉ largeColors k φ := (mem_filter.mp (hS_sub hiS)).2
      rw [mem_largeColors_iff, isLargeSet_iff] at hi_small
      have hsmall_i : (#(fiberFinset φ (c i)) : ℝ) <
          3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) := not_le.mp hi_small
      have hpair := (claim_size_of_Bi hr3 hrk hkV hno hregime hdeg hφ hϑ ht3 hcyc i).2.2
      simp only [Equiv.coe_toEmbedding, cycRot_one_apply]
      have : 8 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) -
          3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) =
          5 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) := by ring
      linarith
    have hL₃_sub_J : L₃ ⊆ largeColors k φ := fun j hj ↦ by
      rw [mem_largeColors_iff, isLargeSet_iff]
      have h5 := hL₃_gt5 j hj
      have : 3 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) ≤
          5 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) :=
        div_le_div_of_nonneg_right (by linarith) hden_pos.le
      linarith
    have hr5 : 5 ≤ r := by have := card_le_card hL₃_sub_J; omega
    have hsum_L₃ : 15 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) <
        ∑ j ∈ L₃, (#(fiberFinset φ j) : ℝ) := by
      have hne : L₃.Nonempty := card_pos.mp (by rw [hL₃_card]; omega)
      calc 15 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)
          = ∑ _j ∈ L₃, (5 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by
            rw [sum_const, nsmul_eq_mul, hL₃_card]; push_cast; ring
        _ < ∑ j ∈ L₃, (#(fiberFinset φ j) : ℝ) := sum_lt_sum_of_nonempty hne hL₃_gt5
    have hL₃c_card : #(L₃ᶜ) = k - 3 := by rw [card_compl, Fintype.card_fin, hL₃_card]
    have hpre := prelim_A_preimage_card_ge (by omega) hrk hno.edges_nonempty hφ
      (J := L₃ᶜ) (by rw [hL₃c_card]; omega)
    rw [hL₃c_card] at hpre
    have hpos_coef : (0 : ℝ) < ((k - 3 : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
    have hsum_L₃c := (mul_lt_mul_of_pos_left hdeg hpos_coef).trans_le hpre
    have htot : (∑ j ∈ L₃, (#(fiberFinset φ j) : ℝ)) +
        ∑ j ∈ L₃ᶜ, (#(fiberFinset φ j) : ℝ) = (Fintype.card V : ℝ) := by
      rw [sum_add_sum_compl, ← Nat.cast_sum, ← card_filter_mem_eq_sum_card_fiberFinset,
        filter_true_of_mem fun _ _ ↦ mem_univ _, card_univ]
    have hkr1_pos : (0 : ℝ) < (k : ℝ) - r + 1 := by
      have : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
      linarith
    rw [Nat.cast_sub (by omega : 3 ≤ k), show ((k - r + 1 : ℕ) : ℝ) = (k : ℝ) - r + 1 by
      rw [Nat.cast_add, Nat.cast_sub hrk]; norm_num] at hsum_L₃c
    have halg : 15 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) +
        (((k : ℝ) - 3) / ((k : ℝ) - r + 1)) *
          ((3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ)) =
        (1 + 2 * (3 * (k : ℝ) - 4 * r + 7) /
          ((3 * (k : ℝ) - 2) * ((k : ℝ) - r + 1))) * (Fintype.card V : ℝ) := by
      field_simp [hden_pos.ne', hkr1_pos.ne']; ring
    have hdiv_pos : 0 < 2 * (3 * (k : ℝ) - 4 * r + 7) /
        ((3 * (k : ℝ) - 2) * ((k : ℝ) - r + 1)) :=
      div_pos (by linarith) (mul_pos hden_pos hkr1_pos)
    nlinarith
  refine ⟨hle2, ?_⟩
  have hcard_c : #(univ.map c) = t := by rw [card_map, card_univ, Fintype.card_fin]
  have := card_sdiff_add_card_inter (univ.map c) (largeColors k φ)
  have : #(univ.map c ∩ largeColors k φ) ≤ #(largeColors k φ) := card_le_card inter_subset_right
  omega

/-- Elimination of cyclic fiber-image pairs of length $t \ge 3$ in the large-$k$ regime with
$r \ge 3$. -/
private lemma false_of_cyclic_large_k {r k t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr3 : 3 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H)
    (hregime : (4 * (r : ℝ) - 2) / 3 ≤ (k : ℝ))
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hϑ : H.IsHom (complete r (Fin k)) ϑ)
    {ht : 2 ≤ t} (ht3 : 3 ≤ t) {c₀ d₀ : Fin t ↪ Fin k} (hcyc₀ : IsCyclicFiberPair φ ϑ ht c₀ d₀) :
    False := by
  have hex_min : ∃ c d : Fin t ↪ Fin k, IsCyclicFiberPair φ ϑ ht c d ∧
      2 * t * #(cycB φ ϑ ht c d ⟨0, by omega⟩) ≤ ∑ i : Fin t, #(fiberFinset φ (c i)) := by
    obtain ⟨i₀, _, hi₀_min⟩ := exists_min_image (univ : Finset (Fin t))
      (fun i ↦ min (#(cycB φ ϑ ht c₀ d₀ i)) (#(cycC φ ϑ c₀ d₀ i))) ⟨⟨0, by omega⟩, mem_univ _⟩
    have hsum_fib : ∀ (e_eq : Fin t ≃ Fin t),
        ∑ i : Fin t, #(fiberFinset φ (c₀ (e_eq i))) = ∑ i : Fin t, #(fiberFinset φ (c₀ i)) :=
      fun e_eq ↦ Equiv.sum_comp e_eq (fun i ↦ #(fiberFinset φ (c₀ i)))
    have h2m : 2 * t * min (#(cycB φ ϑ ht c₀ d₀ i₀)) (#(cycC φ ϑ c₀ d₀ i₀)) ≤
        ∑ i : Fin t, #(fiberFinset φ (c₀ i)) := by
      have hpt : ∀ i ∈ (univ : Finset (Fin t)),
          2 * min (#(cycB φ ϑ ht c₀ d₀ i₀)) (#(cycC φ ϑ c₀ d₀ i₀)) ≤
            #(fiberFinset φ (c₀ i)) := fun i _ ↦ by
        have hm := hi₀_min i (mem_univ i)
        have hBC := card_cycC_add_card_cycB hcyc₀ i
        have := min_le_left (#(cycB φ ϑ ht c₀ d₀ i)) (#(cycC φ ϑ c₀ d₀ i))
        have := min_le_right (#(cycB φ ϑ ht c₀ d₀ i)) (#(cycC φ ϑ c₀ d₀ i))
        omega
      have hs := sum_le_sum hpt
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul,
        show t * (2 * min (#(cycB φ ϑ ht c₀ d₀ i₀)) (#(cycC φ ϑ c₀ d₀ i₀))) =
          2 * t * min (#(cycB φ ϑ ht c₀ d₀ i₀)) (#(cycC φ ϑ c₀ d₀ i₀)) by ring] at hs
      exact hs
    by_cases hBC_le : #(cycB φ ϑ ht c₀ d₀ i₀) ≤ #(cycC φ ϑ c₀ d₀ i₀)
    · refine ⟨(cycRot ht i₀).toEmbedding.trans c₀, (cycRot ht i₀).toEmbedding.trans d₀,
        isCyclicFiberPair_rot hcyc₀ i₀, ?_⟩
      rw [cycB_rot, cycRot_zero_apply]
      simp only [Function.Embedding.trans_apply, Equiv.coe_toEmbedding, hsum_fib]
      rwa [min_eq_left hBC_le] at h2m
    · let c₁ := (cycFlipC ht).toEmbedding.trans c₀
      let d₁ := (cycFlipD ht).toEmbedding.trans d₀
      let s := cycFlipC ht i₀
      refine ⟨(cycRot ht s).toEmbedding.trans c₁, (cycRot ht s).toEmbedding.trans d₁,
        isCyclicFiberPair_rot (isCyclicFiberPair_flip hcyc₀) s, ?_⟩
      have hs_inv : cycFlipC ht s = i₀ := cycFlipC_apply_self ht i₀
      rw [cycB_rot, cycB_flip, cycRot_zero_apply, hs_inv]
      simp only [c₁, Function.Embedding.trans_apply, Equiv.coe_toEmbedding]
      change 2 * t * #(cycC φ ϑ c₀ d₀ i₀) ≤
        ∑ i : Fin t, #(fiberFinset φ (c₀ (((cycRot ht s).trans (cycFlipC ht)) i)))
      rw [hsum_fib]; rwa [min_eq_right (le_of_not_ge hBC_le)] at h2m
  obtain ⟨c, d, hcyc, hB0_le⟩ := hex_min
  obtain ⟨hsmall_le2, htr⟩ := claim_many_large_parts hr3 hrk hkV hno hregime hdeg hφ hϑ ht3 hcyc
  have hr1k : r + 1 ≤ k := by
    by_cases hr_eq3 : r = 3
    · subst hr_eq3
      have h3k : 10 ≤ 3 * k := by
        have : (10 : ℝ) ≤ 3 * (k : ℝ) := by norm_num at hregime; linarith
        exact_mod_cast this
      omega
    · have hnat : 4 * r ≤ 3 * k + 2 := by exact_mod_cast (by linarith :
        4 * (r : ℝ) ≤ 3 * (k : ℝ) + 2)
      omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  have hJ_le := prelim_A_card_largeColors_le_of_lt (by omega) hrk hno.edges_nonempty hdeg hφ
  let B₀ : Finset (Fin k) := (univ.map c \ largeColors k φ) ∪ largeColors k φ
  have hB₀_eq : B₀ = univ.map c ∪ largeColors k φ := sdiff_union_self_eq_union
  have hB₀_le_r : #B₀ ≤ r := (card_union_le _ _).trans (by omega)
  obtain ⟨T, hTB₀, hT_card, hT_dom⟩ := exists_subset_card_ge_compl B₀ᶜ
    (fun j ↦ #(fiberFinset φ j)) (m := r - #B₀) (by rw [card_compl, Fintype.card_fin]; omega)
  have hBT_card : #(B₀ ∪ T) = r := by
    rw [card_union_of_disjoint (disjoint_compl_right.mono_right hTB₀), hT_card]
    exact Nat.add_sub_of_le hB₀_le_r
  obtain ⟨v, hvB₀⟩ := cycB_nonempty hcyc ⟨0, by omega⟩
  obtain ⟨e, he, hv_e, he_img⟩ := prelim_B_eq_target_of_lt (by omega) hrk hno hdeg hφ hBT_card
    (subset_union_right.trans subset_union_left)
    ((mem_cycB_iff.mp hvB₀).1.symm ▸ mem_union_left T (hB₀_eq ▸
      mem_union_left _ (mem_map_of_mem c (mem_univ (⟨0, by omega⟩ : Fin t)))))
  have hc_sub_e : univ.map c ⊆ e.image φ :=
    he_img.symm ▸ hB₀_eq ▸ subset_union_left.trans subset_union_left
  have hJ_sub_e : largeColors k φ ⊆ e.image φ :=
    he_img.symm ▸ subset_union_right.trans subset_union_left
  have hwalk : ∀ m : ℕ, (hm : m < t) → ∃ u ∈ e, u ∈ cycB φ ϑ ht c d ⟨m, hm⟩ := by
    intro m; induction m with
    | zero => intro _; exact ⟨v, hv_e, hvB₀⟩
    | succ m ih =>
      intro hm1
      obtain ⟨u_m, hu_m_e, hu_m_B⟩ := ih (by omega)
      obtain ⟨u', hu'_e, hu'_φ⟩ := mem_image.mp (hc_sub_e (mem_map_of_mem c (mem_univ _)))
      have hnext_m := cycNext_mk_of_lt ht hm1
      exact ⟨u', hu'_e, hnext_m ▸ mem_cycB_next_of_edge hcyc hϑ he hu_m_e hu_m_B hu'_e
        (hu'_φ.trans (congrArg c hnext_m.symm))⟩
  obtain ⟨u_last, hu_last_e, hu_last_B⟩ := hwalk (t - 1) (by omega)
  have hu_last_ne_v : u_last ≠ v := fun hEq ↦ c.injective.ne (fin_mk_ne (by omega))
    ((mem_cycB_iff.mp hu_last_B).1.symm.trans (hEq ▸ (mem_cycB_iff.mp hvB₀).1))
  have hnbhd_sub : H.neighborhood (e.erase v) ⊆
      cycB φ ϑ ht c d ⟨0, by omega⟩ ∪ univ.filter (fun z ↦ φ z ∈ (e.image φ)ᶜ) := by
    intro z hz
    rcases notMem_image_erase_of_codegree (by omega) hφ he hv_e hz with hEq | hcompl
    · refine mem_union_left _ ?_
      have hnext_last := cycNext_last ht
      rw [← hnext_last]
      exact mem_cycB_next_of_edge hcyc hϑ
        ((mem_neighborhood_iff_insert_edges (by omega)
          (by rw [card_erase_of_mem hv_e, H.edge_card e he])).mp hz)
        (mem_insert_of_mem (mem_erase.mpr ⟨hu_last_ne_v, hu_last_e⟩)) hu_last_B
        (mem_insert_self z _) ((hEq.trans (mem_cycB_iff.mp hvB₀).1).trans
          (congrArg c hnext_last.symm))
    · exact mem_union_right _ (mem_filter.mpr ⟨mem_univ z, hcompl⟩)
  have hcodeg_nat : H.minPosCodegree ≤ #(cycB φ ϑ ht c d ⟨0, by omega⟩) +
      ∑ j ∈ (e.image φ)ᶜ, #(fiberFinset φ j) :=
    (minPosCodegree_le_card_neighborhood (by omega)
      (UniformHypergraph.erase_mem_shadow he hv_e)).trans
      ((card_le_card hnbhd_sub).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left (card_filter_mem_eq_sum_card_fiberFinset φ _).le _)))
  have himg_card : #(e.image φ) = r := mem_edges_complete.mp (hφ.image_mem he)
  have hcompl_card : #((e.image φ)ᶜ) = k - r := by rw [card_compl, Fintype.card_fin, himg_card]
  have hc_compl_card : #((univ.map c)ᶜ) = k - t := by
    rw [card_compl, Fintype.card_fin, card_map, card_univ, Fintype.card_fin]
  have havg_nat : (k - t) * ∑ b ∈ (e.image φ)ᶜ, #(fiberFinset φ b) ≤
      (k - r) * ∑ u ∈ (univ.map c)ᶜ, #(fiberFinset φ u) := by
    rw [← hc_compl_card, ← hcompl_card]
    refine card_mul_sum_le_of_le_sdiff Subset.rfl
      (card_le_card (compl_subset_compl.mpr hc_sub_e)) fun b hb a ha ↦ ?_
    obtain ⟨ha_not_c, ha_not_ec⟩ := mem_sdiff.mp ha
    have ha_e : a ∈ B₀ ∪ T := he_img ▸ Finset.notMem_compl.mp ha_not_ec
    have hb_not_BT : b ∉ B₀ ∪ T := he_img ▸ mem_compl.mp hb
    have hb_sdiff : b ∈ B₀ᶜ \ T := mem_sdiff.mpr
      ⟨mem_compl.mpr fun hB ↦ hb_not_BT (mem_union_left T hB),
       fun hT ↦ hb_not_BT (mem_union_right B₀ hT)⟩
    rcases mem_union.mp ha_e with haB₀ | haT
    · have haJ : a ∈ largeColors k φ := by
        rw [hB₀_eq] at haB₀
        exact (mem_union.mp haB₀).elim (fun hc_mem ↦ absurd hc_mem (mem_compl.mp ha_not_c)) id
      have hb_not_J : b ∉ largeColors k φ := fun hbJ ↦ hb_not_BT (he_img ▸ hJ_sub_e hbJ)
      have h1 := mem_largeColors_iff_nat.mp haJ
      have h2 := Nat.lt_of_not_le (fun hle ↦ hb_not_J (mem_largeColors_iff_nat.mpr hle))
      exact (Nat.lt_of_mul_lt_mul_left (lt_of_lt_of_le h2 h1)).le
    · exact hT_dom a haT b hb_sdiff
  let Scyc : ℝ := ∑ j ∈ univ.map c, (#(fiberFinset φ j) : ℝ)
  have hScyc_eq : Scyc = ∑ i : Fin t, (#(fiberFinset φ (c i)) : ℝ) := by simp [Scyc, sum_map]
  have hScyc_gt : 4 * (t : ℝ) * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) < Scyc := by
    have h2 : 8 * (t : ℝ) * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) < 2 * Scyc := by
      have hs := sum_lt_sum_of_nonempty (univ_nonempty (α := Fin t)) fun i _ ↦
        (claim_size_of_Bi hr3 hrk hkV hno hregime hdeg hφ hϑ ht3 hcyc i).2.2
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, sum_add_distrib] at hs
      have hrot_sum : ∑ x : Fin t, (#(fiberFinset φ (c (cycNext ht x))) : ℝ) = Scyc := by
        rw [hScyc_eq]
        simpa only [cycRot_one_apply] using
          Equiv.sum_comp (cycRot ht ⟨1, by omega⟩) (fun i ↦ (#(fiberFinset φ (c i)) : ℝ))
      rw [hrot_sum, ← hScyc_eq] at hs
      have : (t : ℝ) * (8 * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) =
          8 * (t : ℝ) * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) := by ring
      linarith
    have : 8 * (t : ℝ) * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2) =
        2 * (4 * (t : ℝ) * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) := by ring
    linarith
  have hB0_real : (#(cycB φ ϑ ht c d ⟨0, by omega⟩) : ℝ) ≤ Scyc / (2 * (t : ℝ)) := by
    rw [le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (t : ℝ)), hScyc_eq]
    have h1 : 2 * (t : ℝ) * (#(cycB φ ϑ ht c d ⟨0, by omega⟩) : ℝ) ≤
        ∑ i : Fin t, (#(fiberFinset φ (c i)) : ℝ) := by exact_mod_cast hB0_le
    linarith
  have hrest_eq : ∑ u ∈ (univ.map c)ᶜ, (#(fiberFinset φ u) : ℝ) = (Fintype.card V : ℝ) - Scyc := by
    have htot : Scyc + ∑ u ∈ (univ.map c)ᶜ, (#(fiberFinset φ u) : ℝ) = (Fintype.card V : ℝ) := by
      rw [sum_add_sum_compl, ← Nat.cast_sum, ← card_filter_mem_eq_sum_card_fiberFinset,
        filter_true_of_mem fun _ _ ↦ mem_univ _, card_univ]
    linarith
  have hkt_pos : (0 : ℝ) < (k : ℝ) - t := by
    have : (t : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : t < k)
    linarith
  have havg_real : ∑ b ∈ (e.image φ)ᶜ, (#(fiberFinset φ b) : ℝ) ≤
      (((k : ℝ) - r) / ((k : ℝ) - t)) * ((Fintype.card V : ℝ) - Scyc) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hkt_pos, ← hrest_eq]
    have h1 : ((k - t : ℕ) : ℝ) * ∑ b ∈ (e.image φ)ᶜ, (#(fiberFinset φ b) : ℝ) ≤
        ((k - r : ℕ) : ℝ) * ∑ u ∈ (univ.map c)ᶜ, (#(fiberFinset φ u) : ℝ) := by
      exact_mod_cast havg_nat
    rw [Nat.cast_sub (by omega : t ≤ k), Nat.cast_sub hrk] at h1; linarith
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
  have hden_pos : (0 : ℝ) < 3 * (k : ℝ) - 2 := by linarith
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht3' : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
  have hr3' : (3 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr3
  have ht_pos : (0 : ℝ) < 2 * (t : ℝ) := by positivity
  have hcoef_pos : 0 < ((k : ℝ) - r) / ((k : ℝ) - t) - 1 / (2 * (t : ℝ)) := by
    have hid : ((k : ℝ) - r) / ((k : ℝ) - t) - 1 / (2 * (t : ℝ)) =
        ((2 * (k : ℝ) - 2 * r + 1) * t - k) / (2 * (t : ℝ) * ((k : ℝ) - t)) := by
      field_simp; ring
    rw [hid]
    have hkr_nn : 0 ≤ 2 * (k : ℝ) - 2 * r + 1 := by
      have : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
      linarith
    exact div_pos (by nlinarith) (mul_pos ht_pos hkt_pos)
  have hcodeg_real : (H.minPosCodegree : ℝ) ≤
      (#(cycB φ ϑ ht c d ⟨0, by omega⟩) : ℝ) + ∑ b ∈ (e.image φ)ᶜ, (#(fiberFinset φ b) : ℝ) := by
    exact_mod_cast hcodeg_nat
  have hexp : Scyc / (2 * (t : ℝ)) +
      (((k : ℝ) - r) / ((k : ℝ) - t)) * ((Fintype.card V : ℝ) - Scyc) =
      (((k : ℝ) - r) / ((k : ℝ) - t)) * (Fintype.card V : ℝ) -
        (((k : ℝ) - r) / ((k : ℝ) - t) - 1 / (2 * (t : ℝ))) * Scyc := by ring
  have hstep1 : (H.minPosCodegree : ℝ) ≤
      (((k : ℝ) - r) / ((k : ℝ) - t)) * (Fintype.card V : ℝ) -
        (((k : ℝ) - r) / ((k : ℝ) - t) - 1 / (2 * (t : ℝ))) * Scyc := by linarith
  have hmul_Scyc := mul_lt_mul_of_pos_left hScyc_gt hcoef_pos
  have hid2 : (((k : ℝ) - r) / ((k : ℝ) - t)) * (Fintype.card V : ℝ) -
      (((k : ℝ) - r) / ((k : ℝ) - t) - 1 / (2 * (t : ℝ))) *
        (4 * (t : ℝ) * (Fintype.card V : ℝ) / (3 * (k : ℝ) - 2)) =
      (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) -
        (((k : ℝ) - r + 1) * t + k - 2 * r) / ((3 * (k : ℝ) - 2) * ((k : ℝ) - t)) *
          (Fintype.card V : ℝ) := by
    have hden_pos' : (0 : ℝ) < (k : ℝ) * 3 - 2 := by linarith
    field_simp; ring
  have hrem_pos : 0 < (((k : ℝ) - r + 1) * t + k - 2 * r) /
      ((3 * (k : ℝ) - 2) * ((k : ℝ) - t)) * (Fintype.card V : ℝ) := by
    have hkr1_nn : 0 ≤ (k : ℝ) - r + 1 := by
      have : (r : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
      linarith
    exact mul_pos (div_pos (by nlinarith) (mul_pos hden_pos hkt_pos)) hn_pos
  linarith

/-- Equivalence certificate in the large-$k$ regime ($\frac{4r - 2}{3} \le k$): if
$\delta_{r-1}^+(\mathcal{H}) > \frac{3k - 3r + 1}{3k - 2} n$ and every color fiber of $\varphi$ has
at most two $\vartheta$-colors, then $\vartheta \cong \varphi$. -/
theorem homEquiv_of_card_image_fiber_le_two_of_k_large {r k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hregime : (4 * (r : ℝ) - 2) / 3 ≤ (k : ℝ))
    (hno : HasNoIsolatedVertices H)
    (hdeg : (3 * (k : ℝ) - 3 * r + 1) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hϑ : H.IsHom (complete r (Fin k)) ϑ)
    (hle2 : ∀ i : Fin k, #((fiberFinset φ i).image ϑ) ≤ 2) :
    HomEquiv H (complete r (Fin k)) ϑ φ := by
  by_contra hneq
  have hdeg_main : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ) := by
    rwa [mainCodegreeThresholdVal_eq_right (by omega) hregime]
  obtain ⟨t, ht, c, d, hcyc⟩ :=
    cyclic_structure_exists_pair hr hrk hkV hno hdeg_main hφ hϑ hle2 hneq
  have ht3 : 3 ≤ t := hcyc.three_le hr hrk hkV hno hdeg_main hφ hϑ
  by_cases hr2 : r = 2
  · subst hr2
    have hdeg2 : (3 * (k : ℝ) - 5) / (3 * (k : ℝ) - 2) * (Fintype.card V : ℝ) <
        (H.minPosCodegree : ℝ) := by convert hdeg using 2; ring
    exact false_of_cyclic_r_eq_two hrk hkV hno hdeg2 hφ hϑ ht3 hcyc
  · exact false_of_cyclic_large_k (by omega) hrk hkV hno hregime hdeg hφ hϑ ht3 hcyc

/-! ### 2. Small-$k$ regime ($k < \frac{4r - 2}{3}$) and combined equivalence certificate -/

/-- Elimination of cyclic fiber-image pairs of length $t \ge 3$ when $r \ge 3$ and $k = r$. -/
private lemma false_of_cyclic_k_eq_r {r k t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr3 : 3 ≤ r) (hkr : k = r)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H)
    (hdeg_main : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hdeg : ((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hϑ : H.IsHom (complete r (Fin k)) ϑ)
    {ht : 2 ≤ t} (ht3 : 3 ≤ t) {c d : Fin t ↪ Fin k} (hcyc : IsCyclicFiberPair φ ϑ ht c d) :
    False := by
  have : Nonempty (Fin t) := ⟨⟨0, by omega⟩⟩
  have hB_ge : ∀ {c' d' : Fin t ↪ Fin k}, IsCyclicFiberPair φ ϑ ht c' d' →
      ∀ i : Fin t, H.minPosCodegree ≤ #(cycB φ ϑ ht c' d' i) := by
    intro c' d' hcyc' i
    obtain ⟨v₀, hv₀B⟩ := cycB_nonempty hcyc' ⟨0, by omega⟩
    obtain ⟨e, he, hv₀_e⟩ := (hasNoIsolatedVertices_iff_exists_mem_edges.mp hno) v₀
    have he_univ : e.image φ = univ := eq_univ_of_card _
      (by rw [mem_edges_complete.mp (hφ.image_mem he), Fintype.card_fin, hkr])
    have hwalk : ∀ m : ℕ, (hm : m < t) → ∃ u ∈ e, u ∈ cycB φ ϑ ht c' d' ⟨m, hm⟩ := by
      intro m; induction m with
      | zero => intro _; exact ⟨v₀, hv₀_e, hv₀B⟩
      | succ m ih =>
        intro hm1
        obtain ⟨u_m, hu_m_e, hu_m_B⟩ := ih (by omega)
        obtain ⟨u', hu'_e, hu'_φ⟩ := mem_image.mp (he_univ.symm ▸ mem_univ (c' ⟨m + 1, hm1⟩))
        have hnext_m := cycNext_mk_of_lt ht hm1
        exact ⟨u', hu'_e, hnext_m ▸ mem_cycB_next_of_edge hcyc' hϑ he hu_m_e hu_m_B hu'_e
          (hu'_φ.trans (congrArg c' hnext_m.symm))⟩
    let p : Fin t := cycRot ht ⟨t - 1, by omega⟩ i
    have hnext_p : cycNext ht p = i := cycNext_cycRot_pred ht i
    obtain ⟨u_i, hu_i_e, hu_i_B⟩ := hwalk i.1 i.2
    obtain ⟨u_p, hu_p_e, hu_p_B⟩ := hwalk p.1 p.2
    have hup_ne : u_p ≠ u_i := fun hEq ↦ c'.injective.ne
      (fun hp ↦ cycNext_ne ht p (hnext_p.trans hp.symm))
      ((mem_cycB_iff.mp hu_p_B).1.symm.trans (hEq ▸ (mem_cycB_iff.mp hu_i_B).1))
    have hsub : H.neighborhood (e.erase u_i) ⊆ cycB φ ϑ ht c' d' i := by
      intro z hz
      rcases notMem_image_erase_of_codegree (by omega) hφ he hu_i_e hz with hEq | hcompl
      · rw [← hnext_p]
        exact mem_cycB_next_of_edge hcyc' hϑ
          ((mem_neighborhood_iff_insert_edges (by omega)
            (by rw [card_erase_of_mem hu_i_e, H.edge_card e he])).mp hz)
          (mem_insert_of_mem (mem_erase.mpr ⟨hup_ne, hu_p_e⟩)) hu_p_B
          (mem_insert_self z _)
          ((hEq.trans (mem_cycB_iff.mp hu_i_B).1).trans (congrArg c' hnext_p.symm))
      · rw [he_univ, compl_univ] at hcompl; exact absurd hcompl (notMem_empty _)
    exact (minPosCodegree_le_card_neighborhood (by omega)
      (UniformHypergraph.erase_mem_shadow he hu_i_e)).trans (card_le_card hsub)
  have hfib_ge : ∀ i : Fin t, 2 * H.minPosCodegree ≤ #(fiberFinset φ (c i)) := fun i ↦ by
    have h1 := hB_ge hcyc i
    have h2 := hB_ge (isCyclicFiberPair_flip hcyc) (cycFlipC ht i)
    have hinv : cycFlipC ht (cycFlipC ht i) = i := cycFlipC_apply_self ht i
    rw [cycB_flip, hinv] at h2
    have hBC := card_cycC_add_card_cycB hcyc i
    omega
  have hgood_univ : goodColors k φ = univ := eq_univ_of_card _ (le_antisymm (card_le_univ _)
    (by rw [Fintype.card_fin]; have := prelim_D_card_goodColors_ge (by omega) (by omega) hkV hno
          hdeg_main hφ; omega))
  have htk : t ≤ k := by
    have := (card_le_univ (univ.map c)).trans_eq (Fintype.card_fin k)
    rwa [card_map, card_univ, Fintype.card_fin] at this
  have hdeg1 : (Fintype.card V : ℝ) / ((k : ℝ) + 2) < (H.minPosCodegree : ℝ) := by
    have hkr' : (k : ℝ) = (r : ℝ) := by exact_mod_cast hkr
    have : ((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ) =
        (Fintype.card V : ℝ) / ((k : ℝ) + 2) := by rw [hkr']; ring
    linarith
  have hsum_cyc : 2 * (t : ℝ) * ((Fintype.card V : ℝ) / ((k : ℝ) + 2)) <
      ∑ j ∈ univ.map c, (#(fiberFinset φ j) : ℝ) := by
    simp only [sum_map]
    calc 2 * (t : ℝ) * ((Fintype.card V : ℝ) / ((k : ℝ) + 2))
        = ∑ _i : Fin t, 2 * ((Fintype.card V : ℝ) / ((k : ℝ) + 2)) := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
      _ < ∑ i : Fin t, (#(fiberFinset φ (c i)) : ℝ) :=
          sum_lt_sum_of_nonempty (univ_nonempty (α := Fin t)) fun i _ ↦ by
            have hnat : 2 * (H.minPosCodegree : ℝ) ≤ (#(fiberFinset φ (c i)) : ℝ) := by
              exact_mod_cast hfib_ge i
            linarith
  have hsum_rest : ((k : ℝ) - t) * ((Fintype.card V : ℝ) / ((k : ℝ) + 2)) ≤
      ∑ j ∈ (univ.map c)ᶜ, (#(fiberFinset φ j) : ℝ) := by
    refine (by rw [sum_const, nsmul_eq_mul, card_compl, Fintype.card_fin, card_map, card_univ,
      Fintype.card_fin, Nat.cast_sub htk] : _ = ∑ _j ∈ (univ.map c)ᶜ, _).trans_le
      (sum_le_sum fun j _ ↦
        isGoodSet_iff.mp (mem_goodColors_iff.mp (hgood_univ.symm ▸ mem_univ j)))
  have htot : (∑ j ∈ univ.map c, (#(fiberFinset φ j) : ℝ)) +
      ∑ j ∈ (univ.map c)ᶜ, (#(fiberFinset φ j) : ℝ) = (Fintype.card V : ℝ) := by
    rw [sum_add_sum_compl, ← Nat.cast_sum, ← card_filter_mem_eq_sum_card_fiberFinset,
      filter_true_of_mem fun _ _ ↦ mem_univ _, card_univ]
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hden_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have ht3' : (3 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht3
  have hge_n : (Fintype.card V : ℝ) <
      (2 * (t : ℝ) + ((k : ℝ) - t)) * ((Fintype.card V : ℝ) / ((k : ℝ) + 2)) := by
    have : (2 * (t : ℝ) + ((k : ℝ) - t)) * ((Fintype.card V : ℝ) / ((k : ℝ) + 2)) =
        (((k : ℝ) + t) / ((k : ℝ) + 2)) * (Fintype.card V : ℝ) := by field_simp; ring
    rw [this]
    exact lt_mul_of_one_lt_left hn_pos ((one_lt_div hden_pos).mpr (by linarith))
  nlinarith

/-- In the small-$k$ regime with $k \ge r + 1$, no $(r - 2)$-shadow pair links $C_1$ and $B_{t-1}$.
-/
private lemma claim_C2_Bt_small {r k t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr3 : 3 ≤ r) (hr1k : r + 1 ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H) (h3k : 3 * k ≤ 4 * r - 3)
    (hdeg_main : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hdeg : ((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hϑ : H.IsHom (complete r (Fin k)) ϑ)
    {ht : 2 ≤ t} (ht3 : 3 ≤ t) {c d : Fin t ↪ Fin k} (hcyc : IsCyclicFiberPair φ ϑ ht c d)
    {v u : V} (hv : v ∈ cycC φ ϑ c d ⟨1, by omega⟩)
    (hu : u ∈ cycB φ ϑ ht c d ⟨t - 1, by omega⟩) :
    ({v, u} : Finset V) ∉ (H.iterShadowHypergraph (r - 2)).edges := by
  intro huv
  obtain ⟨e, he, huv_e, _, _, _, hord⟩ :=
    prelim_C_pair_in_shadow (by omega) (by omega) hdeg_main hφ huv
  have hv_e : v ∈ e := huv_e (mem_insert_self v {u})
  have hu_e : u ∈ e := huv_e (mem_insert_of_mem (mem_singleton_self u))
  have hc0_not : c ⟨0, by omega⟩ ∉ e.image φ :=
    c0_notMem_image_of_C1_Bt ht3 hcyc hϑ he hv_e hv hu_e hu
  have himg_card : #(e.image φ) = r := mem_edges_complete.mp (hφ.image_mem he)
  have hc_pair_sub : ({c ⟨1, by omega⟩, c ⟨t - 1, by omega⟩} : Finset (Fin k)) ⊆ e.image φ := by
    intro x hx; rcases mem_insert.mp hx with rfl | hx'
    · exact (mem_cycC_iff.mp hv).1 ▸ mem_image_of_mem φ hv_e
    · exact mem_singleton.mp hx' ▸ (mem_cycB_iff.mp hu).1 ▸ mem_image_of_mem φ hu_e
  have hc1t_ne : c ⟨1, by omega⟩ ≠ c ⟨t - 1, by omega⟩ := c.injective.ne (fin_mk_ne (by omega))
  let E_mid : Finset (Fin k) := e.image φ \ {c ⟨1, by omega⟩, c ⟨t - 1, by omega⟩}
  have hEmid_ne : E_mid.Nonempty := card_pos.mp (by
    rw [card_sdiff_of_subset hc_pair_sub, himg_card, card_pair hc1t_ne]; omega)
  obtain ⟨i₀, hi₀_mid, hi₀_min⟩ := exists_min_image E_mid (fun j ↦ #(fiberFinset φ j)) hEmid_ne
  obtain ⟨w, hw_e, hw_φ⟩ := mem_image.mp (mem_sdiff.mp hi₀_mid).1
  have hvw : v ≠ w := fun hEq ↦ (mem_sdiff.mp hi₀_mid).2
    (mem_insert.mpr (Or.inl (hw_φ.symm.trans (hEq ▸ (mem_cycC_iff.mp hv).1))))
  have huw : u ≠ w := fun hEq ↦ (mem_sdiff.mp hi₀_mid).2
    (mem_insert.mpr (Or.inr (mem_singleton.mpr (hw_φ.symm.trans (hEq ▸ (mem_cycB_iff.mp hu).1)))))
  let P₃ : Finset (Fin k) := {c ⟨0, by omega⟩, c ⟨1, by omega⟩, c ⟨t - 1, by omega⟩}
  have hP₃_card : #P₃ = 3 := by
    have h01 : c ⟨0, by omega⟩ ∉ ({c ⟨1, by omega⟩, c ⟨t - 1, by omega⟩} : Finset (Fin k)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨c.injective.ne (fin_mk_ne (by omega)), c.injective.ne (fin_mk_ne (by omega))⟩
    rw [card_insert_of_notMem h01, card_pair hc1t_ne]
  let T : Finset (Fin k) := (e.image φ)ᶜ \ {c ⟨0, by omega⟩} ∪ {i₀}
  have hi₀_not_compl : i₀ ∉ (e.image φ)ᶜ \ {c ⟨0, by omega⟩} :=
    fun h ↦ (mem_compl.mp (mem_sdiff.mp h).1) (mem_sdiff.mp hi₀_mid).1
  have hT_card : #T = k - r := by
    have hc0_in_c : c ⟨0, by omega⟩ ∈ (e.image φ)ᶜ := mem_compl.mpr hc0_not
    change #((e.image φ)ᶜ \ {c ⟨0, by omega⟩} ∪ {i₀}) = k - r
    rw [union_singleton, card_insert_of_notMem hi₀_not_compl,
      card_sdiff_of_subset (singleton_subset_iff.mpr hc0_in_c), card_compl, Fintype.card_fin,
      himg_card, card_singleton]
    omega
  have hnbhd_sub : H.neighborhood (e.erase w) ⊆ univ.filter (fun z ↦ φ z ∈ T) := by
    intro z hz; refine mem_filter.mpr ⟨mem_univ z, ?_⟩
    rcases notMem_image_erase_of_codegree (by omega) hφ he hw_e hz with hEq | hcompl
    · exact mem_union_right _ (mem_singleton.mpr (hEq.trans hw_φ))
    · refine mem_union_left _ (mem_sdiff.mpr ⟨hcompl, fun hzc0 ↦ ?_⟩)
      exact c0_notMem_image_of_C1_Bt ht3 hcyc hϑ
        ((mem_neighborhood_iff_insert_edges (by omega)
          (by rw [card_erase_of_mem hw_e, H.edge_card e he])).mp hz)
        (mem_insert_of_mem (mem_erase.mpr ⟨hvw, hv_e⟩)) hv
        (mem_insert_of_mem (mem_erase.mpr ⟨huw, hu_e⟩)) hu
        (mem_singleton.mp hzc0 ▸ mem_image_of_mem φ (mem_insert_self z _))
  have hsum_T_ge : H.minPosCodegree ≤ ∑ j ∈ T, #(fiberFinset φ j) :=
    (minPosCodegree_le_card_neighborhood (by omega)
      (UniformHypergraph.erase_mem_shadow he hw_e)).trans
      ((card_le_card hnbhd_sub).trans_eq (card_filter_mem_eq_sum_card_fiberFinset φ T))
  obtain ⟨S, _, hP₃_S, hS_card⟩ := exists_superset_subset_card_eq (subset_univ P₃)
    (m := 2 * (k - r + 1)) (by rw [hP₃_card]; omega)
    (by rw [card_univ, Fintype.card_fin]; omega)
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hpre := prelim_A_preimage_card_ge (by omega) (by omega) hno.edges_nonempty hφ (J := S)
    (by rw [hS_card]; omega)
  rw [hS_card] at hpre
  have hSc_card : #(Sᶜ) = 2 * r - k - 2 := by rw [card_compl, Fintype.card_fin, hS_card]; omega
  have havg_Sc : (k - r) * ∑ u' ∈ Sᶜ, #(fiberFinset φ u') ≥
      (2 * r - k - 2) * ∑ b ∈ T, #(fiberFinset φ b) := by
    rw [← hT_card, ← hSc_card]
    refine card_mul_sum_le_of_le_sdiff (compl_subset_compl.mpr hP₃_S)
      (by rw [hT_card, hSc_card]; omega) fun b hb a ha ↦ ?_
    have ha_mid : a ∈ E_mid := by
      obtain ⟨haK, ha_not_T⟩ := mem_sdiff.mp ha
      by_cases ha_e : a ∈ e.image φ
      · exact mem_sdiff.mpr ⟨ha_e, fun h1t ↦ (mem_compl.mp haK) (mem_insert_of_mem h1t)⟩
      · exfalso; refine ha_not_T (mem_union_left _ (mem_sdiff.mpr ⟨mem_compl.mpr ha_e, ?_⟩))
        exact fun hc0 ↦ (mem_compl.mp haK) ((mem_singleton.mp hc0) ▸ mem_insert_self _ _)
    rcases mem_union.mp hb with hb_c | hb_i0
    · have hpair_eq : ({φ v, φ u} : Finset (Fin k)) = {c ⟨1, by omega⟩, c ⟨t - 1, by omega⟩} := by
        rw [(mem_cycC_iff.mp hv).1, (mem_cycB_iff.mp hu).1]
      exact (hord i₀ (hpair_eq.symm ▸ hi₀_mid) b (mem_sdiff.mp hb_c).1).trans (hi₀_min a ha_mid)
    · exact mem_singleton.mp hb_i0 ▸ hi₀_min a ha_mid
  have hkr_pos : (0 : ℝ) < ((k - r : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_S : 2 * (((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ)) <
      ∑ j ∈ S, (#(fiberFinset φ j) : ℝ) := by
    have h2 : (((2 * (k - r + 1) : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ)) = 2 := by
      have hne : ((k - r + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast; field_simp [hne]
    rw [h2] at hpre
    exact (mul_lt_mul_of_pos_left hdeg (by norm_num)).trans_le hpre
  have hsum_Sc : (((2 * r - k - 2 : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) *
      (((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ)) <
      ∑ j ∈ Sᶜ, (#(fiberFinset φ j) : ℝ) := by
    have hpos_c : (0 : ℝ) < ((2 * r - k - 2 : ℕ) : ℝ) / ((k - r : ℕ) : ℝ) :=
      div_pos (Nat.cast_pos.mpr (by omega)) hkr_pos
    have hT_real : (H.minPosCodegree : ℝ) ≤ ∑ b ∈ T, (#(fiberFinset φ b) : ℝ) := by
      exact_mod_cast hsum_T_ge
    have havg_real : (((2 * r - k - 2 : ℕ) : ℝ) / ((k - r : ℕ) : ℝ)) *
        ∑ b ∈ T, (#(fiberFinset φ b) : ℝ) ≤ ∑ u' ∈ Sᶜ, (#(fiberFinset φ u') : ℝ) := by
      rw [div_mul_eq_mul_div, div_le_iff₀ hkr_pos]
      have h1 : ((2 * r - k - 2 : ℕ) : ℝ) * ∑ b ∈ T, (#(fiberFinset φ b) : ℝ) ≤
          ((k - r : ℕ) : ℝ) * ∑ u' ∈ Sᶜ, (#(fiberFinset φ u') : ℝ) := by exact_mod_cast havg_Sc
      linarith
    exact (mul_lt_mul_of_pos_left (hdeg.trans_le hT_real) hpos_c).trans_le havg_real
  have htot : (∑ j ∈ S, (#(fiberFinset φ j) : ℝ)) +
      ∑ j ∈ Sᶜ, (#(fiberFinset φ j) : ℝ) = (Fintype.card V : ℝ) := by
    rw [sum_add_sum_compl, ← Nat.cast_sum, ← card_filter_mem_eq_sum_card_fiberFinset,
      filter_true_of_mem fun _ _ ↦ mem_univ _, card_univ]
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hkr_pos' : (0 : ℝ) < (k : ℝ) - r := by
    have : (r : ℝ) < (k : ℝ) := by exact_mod_cast hr1k
    linarith
  have hc2r : ((2 * r - k - 2 : ℕ) : ℝ) = 2 * (r : ℝ) - k - 2 := by
    rw [Nat.cast_sub (by omega : 2 ≤ 2 * r - k), Nat.cast_sub (by omega : k ≤ 2 * r)]
    push_cast; ring
  rw [hc2r, Nat.cast_sub (by omega : r ≤ k)] at hsum_Sc
  have halg : 2 * (((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ)) +
      ((2 * (r : ℝ) - k - 2) / ((k : ℝ) - r)) *
        (((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ)) =
      (1 + (4 * (r : ℝ) - 2 - 3 * k) / (((k : ℝ) + 2) * ((k : ℝ) - r))) *
        (Fintype.card V : ℝ) := by field_simp; ring
  have h3k' : 3 * (k : ℝ) ≤ 4 * (r : ℝ) - 3 := by
    have hnat : ((3 * k + 3 : ℕ) : ℝ) ≤ ((4 * r : ℕ) : ℝ) := by
      exact_mod_cast (by omega : 3 * k + 3 ≤ 4 * r)
    push_cast at hnat; linarith
  have hdiv_pos : 0 < (4 * (r : ℝ) - 2 - 3 * k) / (((k : ℝ) + 2) * ((k : ℝ) - r)) :=
    div_pos (by linarith) (mul_pos hk2_pos hkr_pos')
  nlinarith

/-- Given an edge $e$ containing $v \in B_{t-1}$ and meeting $V_{c_1}$ in the small-$k$ regime with
$k \ge r + 1$, there exists a $(k - r - 1)$-subset $I \subseteq \overline{\varphi(e) \cup \{c_0\}}$
satisfying $|B_0| + |B_1| + \sum_{j \in I} |V_j| > \frac{k - r + 1}{k + 2} n$. -/
private lemma claim_B1_B2_I {r k t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr3 : 3 ≤ r) (hr1k : r + 1 ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H) (h3k : 3 * k ≤ 4 * r - 3)
    (hdeg_main : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hdeg : ((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hϑ : H.IsHom (complete r (Fin k)) ϑ)
    {ht : 2 ≤ t} (ht3 : 3 ≤ t) {c d : Fin t ↪ Fin k} (hcyc : IsCyclicFiberPair φ ϑ ht c d)
    {v : V} {e : Finset V} (hvB : v ∈ cycB φ ϑ ht c d ⟨t - 1, by omega⟩) (he : e ∈ H.edges)
    (hv_e : v ∈ e) (hc1_e : c ⟨1, by omega⟩ ∈ e.image φ) :
    ∃ I ⊆ (e.image φ ∪ {c ⟨0, by omega⟩})ᶜ, #I = k - r - 1 ∧
      ((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ) <
        (#(cycB φ ϑ ht c d ⟨0, by omega⟩) : ℝ) + (#(cycB φ ϑ ht c d ⟨1, by omega⟩) : ℝ) +
          ∑ j ∈ I, (#(fiberFinset φ j) : ℝ) := by
  have himg_card : #(e.image φ) = r := mem_edges_complete.mp (hφ.image_mem he)
  have hnext_last := cycNext_last ht
  have hB1_of_edge : ∀ {f : Finset V}, f ∈ H.edges → v ∈ f →
      ∀ z ∈ f, φ z = c ⟨1, by omega⟩ → z ∈ cycB φ ϑ ht c d ⟨1, by omega⟩ := by
    intro f hf hv_f z hz_f hz_φ
    have hz_mem := (cycC_union_cycB_eq_fiberFinset hcyc ⟨1, by omega⟩).symm ▸
      mem_fiberFinset_iff.mpr hz_φ
    rcases mem_union.mp hz_mem with hzC | hzB
    · have hzv : z ≠ v := fun hEq ↦ c.injective.ne (fin_mk_ne (by omega))
        (hz_φ.symm.trans (hEq ▸ (mem_cycB_iff.mp hvB).1))
      have hzv_sh : ({z, v} : Finset V) ∈ (H.iterShadowHypergraph (r - 2)).edges :=
        (mem_iterShadow_sub_two_iff (by omega)).mpr ⟨hzv, f, hf, fun x hx ↦
          (mem_insert.mp hx).elim (· ▸ hz_f) (fun hxv ↦ (mem_singleton.mp hxv).symm ▸ hv_f)⟩
      exact absurd hzv_sh
        (claim_C2_Bt_small hr3 hr1k hkV hno h3k hdeg_main hdeg hφ hϑ ht3 hcyc hzC hvB)
    · exact hzB
  have hstep_edge : ∀ {f : Finset V}, f ∈ H.edges → v ∈ f → c ⟨1, by omega⟩ ∈ f.image φ →
      c ⟨0, by omega⟩ ∉ f.image φ →
      H.minPosCodegree ≤ #(cycB φ ϑ ht c d ⟨0, by omega⟩) + #(cycB φ ϑ ht c d ⟨1, by omega⟩) +
        ∑ j ∈ (f.image φ ∪ {c ⟨0, by omega⟩})ᶜ, #(fiberFinset φ j) := by
    intro f hf hv_f hc1_f hc0_not_f
    obtain ⟨u, hu_f, hu_φ⟩ := mem_image.mp hc1_f
    have hvu : v ≠ u := fun hEq ↦ c.injective.ne (fin_mk_ne (by omega))
      ((mem_cycB_iff.mp hvB).1.symm.trans (hEq ▸ hu_φ))
    have hsub : H.neighborhood (f.erase u) ⊆
        (cycB φ ϑ ht c d ⟨0, by omega⟩ ∪ cycB φ ϑ ht c d ⟨1, by omega⟩) ∪
          univ.filter (fun z ↦ φ z ∈ (f.image φ ∪ {c ⟨0, by omega⟩})ᶜ) := by
      intro z hz
      have hz_ins := (mem_neighborhood_iff_insert_edges (by omega)
        (by rw [card_erase_of_mem hu_f, H.edge_card f hf])).mp hz
      have hv_ins : v ∈ insert z (f.erase u) := mem_insert_of_mem (mem_erase.mpr ⟨hvu, hv_f⟩)
      rcases notMem_image_erase_of_codegree (by omega) hφ hf hu_f hz with hEq | hcompl
      · exact mem_union_left _ (mem_union_right _
          (hB1_of_edge hz_ins hv_ins z (mem_insert_self z _) (hEq.trans hu_φ)))
      · by_cases hzc0 : φ z = c ⟨0, by omega⟩
        · refine mem_union_left _ (mem_union_left _ ?_)
          rw [← hnext_last]
          exact mem_cycB_next_of_edge hcyc hϑ hz_ins hv_ins hvB (mem_insert_self z _)
            (hzc0.trans (congrArg c hnext_last.symm))
        · refine mem_union_right _ (mem_filter.mpr ⟨mem_univ z, mem_compl.mpr fun hm ↦ ?_⟩)
          exact (mem_union.mp hm).elim (mem_compl.mp hcompl) (fun h ↦ hzc0 (mem_singleton.mp h))
    have h1 := (minPosCodegree_le_card_neighborhood (by omega)
      (UniformHypergraph.erase_mem_shadow hf hu_f)).trans
      ((card_le_card hsub).trans (card_union_le _ _))
    have h2 := card_union_le (cycB φ ϑ ht c d ⟨0, by omega⟩) (cycB φ ϑ ht c d ⟨1, by omega⟩)
    have h3 := (card_filter_mem_eq_sum_card_fiberFinset φ (f.image φ ∪ {c ⟨0, by omega⟩})ᶜ).le
    omega
  by_cases hc0 : c ⟨0, by omega⟩ ∈ e.image φ
  · have hcompl_eq : (e.image φ ∪ {c ⟨0, by omega⟩})ᶜ = (e.image φ)ᶜ := by
      rw [union_eq_left.mpr (singleton_subset_iff.mpr hc0)]
    by_cases hB0_big : ((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ) <
        (#(cycB φ ϑ ht c d ⟨0, by omega⟩) : ℝ)
    · obtain ⟨I, hI_sub, hI_card⟩ := exists_subset_card_eq (s := (e.image φ)ᶜ) (n := k - r - 1)
        (by rw [card_compl, Fintype.card_fin, himg_card]; omega)
      refine ⟨I, hcompl_eq ▸ hI_sub, hI_card, ?_⟩
      have hnn1 : (0 : ℝ) ≤ (#(cycB φ ϑ ht c d ⟨1, by omega⟩) : ℝ) := Nat.cast_nonneg _
      have hnn2 : (0 : ℝ) ≤ ∑ j ∈ I, (#(fiberFinset φ j) : ℝ) :=
        sum_nonneg fun _ _ ↦ Nat.cast_nonneg _
      linarith
    · push Not at hB0_big
      obtain ⟨w, hw_e, hw_φ⟩ := mem_image.mp hc0
      have hvw : v ≠ w := fun hEq ↦ c.injective.ne (fin_mk_ne (by omega))
        ((mem_cycB_iff.mp hvB).1.symm.trans (hEq ▸ hw_φ))
      have hgt_B0 : #(cycB φ ϑ ht c d ⟨0, by omega⟩) < #(H.neighborhood (e.erase w)) := by
        have hmin_nbhd : (H.minPosCodegree : ℝ) ≤ (#(H.neighborhood (e.erase w)) : ℝ) := by
          exact_mod_cast minPosCodegree_le_card_neighborhood (by omega)
            (UniformHypergraph.erase_mem_shadow he hw_e)
        exact_mod_cast (by linarith :
          (#(cycB φ ϑ ht c d ⟨0, by omega⟩) : ℝ) < (#(H.neighborhood (e.erase w)) : ℝ))
      obtain ⟨w', hw'_nbhd, hw'_not_B0⟩ := not_subset.mp
        (fun hsub ↦ (not_le.mpr hgt_B0) (card_le_card hsub))
      have hw'_edge := (mem_neighborhood_iff_insert_edges (by omega)
        (by rw [card_erase_of_mem hw_e, H.edge_card e he])).mp hw'_nbhd
      have hw'_φ_ne : φ w' ≠ c ⟨0, by omega⟩ := fun hEq ↦ hw'_not_B0 (by
        rw [← hnext_last]
        exact mem_cycB_next_of_edge hcyc hϑ hw'_edge
          (mem_insert_of_mem (mem_erase.mpr ⟨hvw, hv_e⟩)) hvB
          (mem_insert_self w' _) (hEq.trans (congrArg c hnext_last.symm)))
      let f := insert w' (e.erase w)
      obtain ⟨u₀, hu₀_e, hu₀_φ⟩ := mem_image.mp hc1_e
      have hu₀w : u₀ ≠ w := fun hEq ↦ c.injective.ne (fin_mk_ne (by omega))
        (hu₀_φ.symm.trans (hEq ▸ hw_φ))
      have hc0_not_er : c ⟨0, by omega⟩ ∉ (e.erase w).image φ := fun h ↦ by
        obtain ⟨y, hy_er, hy_eq⟩ := mem_image.mp h
        exact (mem_erase.mp hy_er).1 (hφ.injOn he (mem_erase.mp hy_er).2 hw_e
          (hy_eq.trans hw_φ.symm))
      have hc0_not_f : c ⟨0, by omega⟩ ∉ f.image φ := by
        rw [image_insert]; exact fun h ↦ (mem_insert.mp h).elim hw'_φ_ne.symm hc0_not_er
      have hf_card : #(f.image φ) = r := mem_edges_complete.mp (hφ.image_mem hw'_edge)
      let I := (f.image φ ∪ {c ⟨0, by omega⟩})ᶜ
      have hI_sub : I ⊆ (e.image φ ∪ {c ⟨0, by omega⟩})ᶜ := by
        rw [hcompl_eq]; intro j hj; refine mem_compl.mpr fun hje ↦ ?_
        obtain ⟨y, hy_e, rfl⟩ := mem_image.mp hje
        by_cases hyw : y = w
        · exact (mem_compl.mp hj) (mem_union_right _ (mem_singleton.mpr (hyw ▸ hw_φ)))
        · exact (mem_compl.mp hj) (mem_union_left _
            (mem_image_of_mem φ (mem_insert_of_mem (mem_erase.mpr ⟨hyw, hy_e⟩))))
      have hI_card : #I = k - r - 1 := by
        rw [card_compl, Fintype.card_fin, union_singleton, card_insert_of_notMem hc0_not_f, hf_card]
        omega
      have hle := hstep_edge hw'_edge (mem_insert_of_mem (mem_erase.mpr ⟨hvw, hv_e⟩))
        (mem_image.mpr ⟨u₀, mem_insert_of_mem (mem_erase.mpr ⟨hu₀w, hu₀_e⟩), hu₀_φ⟩) hc0_not_f
      have hle_real : (H.minPosCodegree : ℝ) ≤
          (#(cycB φ ϑ ht c d ⟨0, by omega⟩) : ℝ) + (#(cycB φ ϑ ht c d ⟨1, by omega⟩) : ℝ) +
            ∑ j ∈ I, (#(fiberFinset φ j) : ℝ) := by exact_mod_cast hle
      exact ⟨I, hI_sub, hI_card, hdeg.trans_le hle_real⟩
  · let I := (e.image φ ∪ {c ⟨0, by omega⟩})ᶜ
    have hI_card : #I = k - r - 1 := by
      rw [card_compl, Fintype.card_fin, union_singleton, card_insert_of_notMem hc0, himg_card]
      omega
    have hle := hstep_edge he hv_e hc1_e hc0
    have hle_real : (H.minPosCodegree : ℝ) ≤
        (#(cycB φ ϑ ht c d ⟨0, by omega⟩) : ℝ) + (#(cycB φ ϑ ht c d ⟨1, by omega⟩) : ℝ) +
          ∑ j ∈ I, (#(fiberFinset φ j) : ℝ) := by exact_mod_cast hle
    exact ⟨I, Subset.rfl, hI_card, hdeg.trans_le hle_real⟩

/-- Elimination of cyclic fiber-image pairs of length $t \ge 3$ in the small-$k$ regime with
$r + 1 \le k$. -/
private lemma false_of_cyclic_small_k {r k t : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr3 : 3 ≤ r) (hr1k : r + 1 ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H) (h3k : 3 * k ≤ 4 * r - 3)
    (hdeg_main : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hdeg : ((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hϑ : H.IsHom (complete r (Fin k)) ϑ)
    {ht : 2 ≤ t} (ht3 : 3 ≤ t) {c d : Fin t ↪ Fin k} (hcyc : IsCyclicFiberPair φ ϑ ht c d) :
    False := by
  obtain ⟨v, hvB⟩ := cycB_nonempty hcyc ⟨t - 1, by omega⟩
  have hc1_ne_ct : c ⟨1, by omega⟩ ≠ c ⟨t - 1, by omega⟩ := c.injective.ne (fin_mk_ne (by omega))
  obtain ⟨e, he, hv_e, hc1_e, _, _, hord⟩ := prelim_B_pair_ordered (by omega) (by omega) hkV hno
    hdeg_main hφ (mem_fiberFinset_iff.mpr (mem_cycB_iff.mp hvB).1)
    (mem_erase.mpr ⟨hc1_ne_ct, mem_univ _⟩)
  obtain ⟨I, hI_sub, hI_card, hI_sum⟩ :=
    claim_B1_B2_I hr3 hr1k hkV hno h3k hdeg_main hdeg hφ hϑ ht3 hcyc hvB he hv_e hc1_e
  let c' := (cycFlipC ht).toEmbedding.trans c
  let d' := (cycFlipD ht).toEmbedding.trans d
  have hcyc' := isCyclicFiberPair_flip hcyc
  obtain ⟨v', hv'B⟩ := cycB_nonempty hcyc' ⟨t - 1, by omega⟩
  have hc'1_ne : c' ⟨1, by omega⟩ ≠ c' ⟨t - 1, by omega⟩ := c'.injective.ne (fin_mk_ne (by omega))
  obtain ⟨e', he', hv'_e', hc'1_e', _, _, _⟩ := prelim_B_pair_ordered (by omega) (by omega) hkV hno
    hdeg_main hφ (mem_fiberFinset_iff.mpr (mem_cycB_iff.mp hv'B).1)
    (mem_erase.mpr ⟨hc'1_ne, mem_univ _⟩)
  obtain ⟨J, hJ_sub', hJ_card, hJ_sum'⟩ :=
    claim_B1_B2_I hr3 hr1k hkV hno h3k hdeg_main hdeg hφ hϑ ht3 hcyc' hv'B he' hv'_e' hc'1_e'
  rw [cycB_flip, cycB_flip, cycFlipC_zero, cycFlipC_one] at hJ_sum'
  have hJ_disj_01 : Disjoint J {c ⟨0, by omega⟩, c ⟨1, by omega⟩} := by
    rw [Finset.disjoint_right]; intro x hx hxJ
    rcases mem_insert.mp hx with rfl | hx1
    · have hc'1 : c ⟨0, by omega⟩ = c' ⟨1, by omega⟩ := by
        simp [c', Function.Embedding.trans_apply]
      exact (mem_compl.mp (hJ_sub' hxJ)) (mem_union_left _ (hc'1 ▸ hc'1_e'))
    · have hc'0 : c ⟨1, by omega⟩ = c' ⟨0, by omega⟩ := by
        simp [c', Function.Embedding.trans_apply]
      exact (mem_compl.mp (hJ_sub' hxJ))
        (mem_union_right _ (mem_singleton.mpr ((mem_singleton.mp hx1).trans hc'0)))
  let P₃ : Finset (Fin k) := {c ⟨0, by omega⟩, c ⟨1, by omega⟩, c ⟨t - 1, by omega⟩}
  have hP₃_card : #P₃ = 3 := by
    have h01 : c ⟨0, by omega⟩ ∉ ({c ⟨1, by omega⟩, c ⟨t - 1, by omega⟩} : Finset (Fin k)) := by
      simp only [mem_insert, mem_singleton, not_or]
      exact ⟨c.injective.ne (fin_mk_ne (by omega)), c.injective.ne (fin_mk_ne (by omega))⟩
    rw [card_insert_of_notMem h01, card_pair hc1_ne_ct]
  let K : Finset (Fin k) := P₃ᶜ
  have hK_card : #K = k - 3 := by rw [card_compl, Fintype.card_fin, hP₃_card]
  let E_K : Finset (Fin k) := (e.image φ ∪ {c ⟨0, by omega⟩})ᶜ
  have himg_card : #(e.image φ) = r := mem_edges_complete.mp (hφ.image_mem he)
  have hEK_card : #E_K ≤ k - r :=
    (card_le_card (compl_subset_compl.mpr subset_union_left)).trans_eq
      (by rw [card_compl, Fintype.card_fin, himg_card])
  have hm_KJ : k - r ≤ #(K \ J) := by
    have := card_sdiff_add_card_inter K J
    have : #(K ∩ J) ≤ k - r - 1 := (card_le_card inter_subset_right).trans_eq hJ_card
    omega
  obtain ⟨Q, hQ_sub, hQ_card, hQ_ge_I⟩ := exists_subset_sum_ge_of_dom (m := k - r) (by omega)
    hI_sub hI_card hEK_card hm_KJ (f := fun j ↦ #(fiberFinset φ j)) fun q hq b hb ↦ by
      obtain ⟨hqK, hq_not_EK⟩ := mem_sdiff.mp hq
      have hq_union := Finset.notMem_compl.mp hq_not_EK
      have hq_ne0 : q ≠ c ⟨0, by omega⟩ :=
        fun h0 ↦ (mem_compl.mp hqK) (h0 ▸ mem_insert_self _ _)
      have hq_e : q ∈ e.image φ := (mem_union.mp hq_union).elim id
        (fun h0 ↦ absurd (mem_singleton.mp h0) hq_ne0)
      have hq_sdiff : q ∈ e.image φ \ {c ⟨t - 1, by omega⟩, c ⟨1, by omega⟩} := by
        refine mem_sdiff.mpr ⟨hq_e, fun h ↦ (mem_compl.mp hqK) ?_⟩
        rcases mem_insert.mp h with rfl | h1
        · exact mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self _))
        · exact mem_insert_of_mem (mem_singleton.mp h1 ▸ mem_insert_self _ _)
      have hb_compl : b ∈ (e.image φ)ᶜ :=
        mem_compl.mpr fun hbe ↦ (mem_compl.mp hb) (mem_union_left _ hbe)
      exact hord q hq_sdiff b hb_compl
  have hQ_sum : ((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ) <
      (#(cycB φ ϑ ht c d ⟨0, by omega⟩) : ℝ) + (#(cycB φ ϑ ht c d ⟨1, by omega⟩) : ℝ) +
        ∑ j ∈ Q, (#(fiberFinset φ j) : ℝ) := by
    have hge_real : ∑ j ∈ I, (#(fiberFinset φ j) : ℝ) ≤ ∑ j ∈ Q, (#(fiberFinset φ j) : ℝ) := by
      exact_mod_cast hQ_ge_I
    linarith
  let P₂ : Finset (Fin k) := {c ⟨0, by omega⟩, c ⟨1, by omega⟩}
  have hc01_ne : c ⟨0, by omega⟩ ≠ c ⟨1, by omega⟩ := c.injective.ne (fin_mk_ne (by omega))
  have hP₂_card : #P₂ = 2 := card_pair hc01_ne
  have hdisj_QJ : Disjoint Q J := Finset.disjoint_left.mpr fun x hxQ hxJ ↦
    (mem_sdiff.mp (hQ_sub hxQ)).2 hxJ
  have hdisj_QP₂ : Disjoint Q P₂ := Finset.disjoint_left.mpr fun x hxQ hxP₂ ↦
    (mem_compl.mp (mem_sdiff.mp (hQ_sub hxQ)).1)
      ((mem_insert.mp hxP₂).elim (· ▸ mem_insert_self _ _)
        (fun h1 ↦ mem_singleton.mp h1 ▸ mem_insert_of_mem (mem_insert_self _ _)))
  let U := (Q ∪ J) ∪ P₂
  have hU_card : #U = 2 * k - 2 * r := by
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hdisj_QP₂, hJ_disj_01⟩),
      card_union_of_disjoint hdisj_QJ, hQ_card, hJ_card, hP₂_card]
    omega
  let R := Uᶜ
  have hR_card : #R = 2 * r - k := by rw [card_compl, Fintype.card_fin, hU_card]; omega
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hpre := prelim_A_preimage_card_ge (by omega) (by omega) hno.edges_nonempty hφ (J := R)
    (by rw [hR_card]; omega)
  rw [hR_card] at hpre
  have hpos_R : (0 : ℝ) < ((2 * r - k : ℕ) : ℝ) / ((k - r + 1 : ℕ) : ℝ) :=
    div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have hR_sum := (mul_lt_mul_of_pos_left hdeg hpos_R).trans_le hpre
  have htot_nat : ∑ j ∈ Q, #(fiberFinset φ j) + ∑ j ∈ J, #(fiberFinset φ j) +
      (#(fiberFinset φ (c ⟨0, by omega⟩)) + #(fiberFinset φ (c ⟨1, by omega⟩))) +
        ∑ j ∈ R, #(fiberFinset φ j) = Fintype.card V := by
    have hP₂_sum : #(fiberFinset φ (c ⟨0, by omega⟩)) + #(fiberFinset φ (c ⟨1, by omega⟩)) =
        ∑ j ∈ P₂, #(fiberFinset φ j) := (sum_pair (f := fun j ↦ #(fiberFinset φ j)) hc01_ne).symm
    rw [hP₂_sum, ← sum_union hdisj_QJ,
      ← sum_union (disjoint_union_left.mpr ⟨hdisj_QP₂, hJ_disj_01⟩), sum_add_sum_compl,
      ← card_filter_mem_eq_sum_card_fiberFinset, filter_true_of_mem fun _ _ ↦ mem_univ _, card_univ]
  have hBC0 := card_cycC_add_card_cycB hcyc ⟨0, by omega⟩
  have hBC1 := card_cycC_add_card_cycB hcyc ⟨1, by omega⟩
  have htot_real : ((#(cycB φ ϑ ht c d ⟨0, by omega⟩) : ℝ) +
      (#(cycB φ ϑ ht c d ⟨1, by omega⟩) : ℝ) + ∑ j ∈ Q, (#(fiberFinset φ j) : ℝ)) +
      ((#(cycC φ ϑ c d ⟨1, by omega⟩) : ℝ) + (#(cycC φ ϑ c d ⟨0, by omega⟩) : ℝ) +
        ∑ j ∈ J, (#(fiberFinset φ j) : ℝ)) + ∑ j ∈ R, (#(fiberFinset φ j) : ℝ) =
      (Fintype.card V : ℝ) := by
    have hnat : ((#(cycB φ ϑ ht c d ⟨0, by omega⟩) + #(cycB φ ϑ ht c d ⟨1, by omega⟩) +
        ∑ j ∈ Q, #(fiberFinset φ j)) +
        (#(cycC φ ϑ c d ⟨1, by omega⟩) + #(cycC φ ϑ c d ⟨0, by omega⟩) +
          ∑ j ∈ J, #(fiberFinset φ j)) + ∑ j ∈ R, #(fiberFinset φ j)) = Fintype.card V := by omega
    have hcast : ((((#(cycB φ ϑ ht c d ⟨0, by omega⟩) + #(cycB φ ϑ ht c d ⟨1, by omega⟩) +
        ∑ j ∈ Q, #(fiberFinset φ j)) +
        (#(cycC φ ϑ c d ⟨1, by omega⟩) + #(cycC φ ϑ c d ⟨0, by omega⟩) +
          ∑ j ∈ J, #(fiberFinset φ j)) + ∑ j ∈ R, #(fiberFinset φ j)) : ℕ) : ℝ) =
        (Fintype.card V : ℝ) := by exact_mod_cast hnat
    push_cast at hcast; linarith
  have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk2_pos : (0 : ℝ) < (k : ℝ) + 2 := by positivity
  have hkr1_pos : (0 : ℝ) < (k : ℝ) - r + 1 := by
    have : (r : ℝ) < (k : ℝ) := by exact_mod_cast hr1k
    linarith
  rw [show ((2 * r - k : ℕ) : ℝ) = 2 * (r : ℝ) - k by
    rw [Nat.cast_sub (by omega : k ≤ 2 * r)]; push_cast; ring,
    show ((k - r + 1 : ℕ) : ℝ) = (k : ℝ) - r + 1 by
    rw [Nat.cast_add, Nat.cast_sub (by omega : r ≤ k)]; norm_num] at hR_sum
  have halg : 2 * (((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ)) +
      ((2 * (r : ℝ) - k) / ((k : ℝ) - r + 1)) *
        (((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ)) =
      (Fintype.card V : ℝ) := by field_simp; ring
  linarith

/-- Equivalence certificate in the small-$k$ regime ($k < \frac{4r - 2}{3}$): if
$\delta_{r-1}^+(\mathcal{H}) > \frac{k - r + 1}{k + 2} n$ and every color fiber of $\varphi$ has at
most two $\vartheta$-colors, then $\vartheta \cong \varphi$. -/
theorem homEquiv_of_card_image_fiber_le_two_of_k_small {r k : ℕ} {V : Type*} [Fintype V]
    [DecidableEq V] {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hregime : (k : ℝ) < (4 * (r : ℝ) - 2) / 3)
    (hno : HasNoIsolatedVertices H)
    (hdeg : ((k : ℝ) - r + 1) / ((k : ℝ) + 2) * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hϑ : H.IsHom (complete r (Fin k)) ϑ)
    (hle2 : ∀ i : Fin k, #((fiberFinset φ i).image ϑ) ≤ 2) :
    HomEquiv H (complete r (Fin k)) ϑ φ := by
  by_contra hneq
  have hr3 : 3 ≤ r := by
    by_contra hlt3
    have hr2 : r = 2 := by omega
    subst hr2
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hrk
    norm_num at hregime; linarith
  have hdeg_main : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) <
      (H.minPosCodegree : ℝ) := by
    rwa [mainCodegreeThresholdVal_eq_left (by omega) hregime]
  obtain ⟨t, ht, c, d, hcyc⟩ :=
    cyclic_structure_exists_pair hr hrk hkV hno hdeg_main hφ hϑ hle2 hneq
  have ht3 : 3 ≤ t := hcyc.three_le hr hrk hkV hno hdeg_main hφ hϑ
  by_cases hkr : k = r
  · exact false_of_cyclic_k_eq_r hr3 hkr hkV hno hdeg_main hdeg hφ hϑ ht3 hcyc
  · have h3k : 3 * k ≤ 4 * r - 3 := by
      have hnat : 3 * k + 2 < 4 * r := by exact_mod_cast (by linarith :
        (3 * k + 2 : ℝ) < 4 * (r : ℝ))
      omega
    exact false_of_cyclic_small_k hr3 (by omega) hkV hno h3k hdeg_main hdeg hφ hϑ ht3 hcyc

/-- Two-value fiber equivalence certificate: if $\mathcal{H}$ is an $n$-vertex $r$-uniform
hypergraph ($2 \le r \le k \le n$) with no isolated vertices satisfying
$\delta_{r-1}^+(\mathcal{H}) > \text{`mainCodegreeThresholdVal`}\,k\,r \cdot n$, and $\varphi,
\vartheta : V \to \mathrm{Fin}\,k$ are homomorphisms into $K_k^r$ such that
$|\vartheta(\varphi^{-1}(i))| \le 2$ for every $i \in \mathrm{Fin}\,k$, then $\vartheta \cong
\varphi$. -/
theorem homEquiv_of_card_image_fiber_le_two {r k : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {H : UniformHypergraph r V} {φ ϑ : V → Fin k} (hr : 2 ≤ r) (hrk : r ≤ k)
    (hkV : k ≤ Fintype.card V) (hno : HasNoIsolatedVertices H)
    (hdeg : mainCodegreeThresholdVal k r * (Fintype.card V : ℝ) < (H.minPosCodegree : ℝ))
    (hφ : H.IsHom (complete r (Fin k)) φ) (hϑ : H.IsHom (complete r (Fin k)) ϑ)
    (hle2 : ∀ i : Fin k, #((fiberFinset φ i).image ϑ) ≤ 2) :
    HomEquiv H (complete r (Fin k)) ϑ φ := by
  by_cases hregime : (k : ℝ) < (4 * (r : ℝ) - 2) / 3
  · exact homEquiv_of_card_image_fiber_le_two_of_k_small hr hrk hkV hregime hno
      (left_mul_lt_of_mainCodegreeThresholdVal_mul_lt hdeg) hφ hϑ hle2
  · exact homEquiv_of_card_image_fiber_le_two_of_k_large hr hrk hkV (le_of_not_gt hregime) hno
      (right_mul_lt_of_mainCodegreeThresholdVal_mul_lt hdeg) hφ hϑ hle2

end EquivalenceCertificate

end Papers.arxiv_2409_01654
