module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleon Bach, Matthias Beck, Sophie Rehberg,
   "Acyclotopes and Tocyclotopes", arXiv:2409.15227, https://arxiv.org/abs/2409.15227. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2409_15227.PolytopeEuler

import PaperLib.Analysis.PolyhedralBanach.FacePoly
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import TauCeti.Analysis.Convex.Exposed
import TauCeti.Analysis.Convex.Extreme
import TauCeti.Analysis.Convex.Intrinsic

/-!
# Euler's Polyhedral Formula for Origin-Interior 3-Polytopes

Proof of Euler's formula $|F(P)| + |V(P)| = |E(P)| + 2$ (`Papers.arxiv_2409_15227.card_face₂_eq`)
for every origin-interior convex $3$-polytope $P \subset \mathbb{R}^3$ via generic linear
functional sweeping and $2$-dimensional vertex-figure hyperplane sections, supporting Section 3
(*Steinitz Graphs and Triple Duality*) of Eleon Bach, Matthias Beck, and Sophie Rehberg,
*Acyclotopes and Tocyclotopes* (`arXiv:2409.15227v1`, lines 561–633) in Lean 4 with standard
axioms.

## Main declarations

- `Papers.arxiv_2409_15227.card_face₂_eq`: Euler's polyhedral formula
  `Fintype.card (Face₂ P) + Fintype.card (Face₀ P) = Fintype.card (Face₁ P) + 2`.

## Formalization Notes

None.
-/

@[expose] public section

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

namespace Papers.arxiv_2409_15227

/-! ### 1. Vertex-figure hyperplane sections and Euler's formula -/

section EulerProof

private lemma vertex_sweep_count_of_slice
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (ℓ : EuclideanSpace ℝ (Fin 3)) (hℓ : Function.Injective (fun v : Face₀ P ↦ ⟪v.pt, ℓ⟫))
    (v_min v_max : Face₀ P)
    (hv_min : ∀ w : Face₀ P, ⟪v_min.pt, ℓ⟫ ≤ ⟪w.pt, ℓ⟫)
    (hv_max : ∀ w : Face₀ P, ⟪w.pt, ℓ⟫ ≤ ⟪v_max.pt, ℓ⟫)
    (v : Face₀ P) [Fintype (Face₁ P)] [Fintype (Face₂ P)] [DecidableEq (Face₀ P)]
    [DecidablePred (fun e : Face₁ P ↦
      v.1 ⊆ e.1 ∧ ∀ w : Face₀ P, w.1 ⊆ e.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫)]
    [DecidablePred (fun F : Face₂ P ↦
      v.1 ⊆ F.1 ∧ ∀ w : Face₀ P, w.1 ⊆ F.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫)]
    (u_v : EuclideanSpace ℝ (Fin 3)) (r : ℝ) (hr_pos : 0 < r)
    (hr_ext : ∀ x ∈ P.extremePoints ℝ, x ≠ v.pt → 2 * r ≤ ⟪v.pt - x, u_v⟫)
    (H_v Q_v : Set (EuclideanSpace ℝ (Fin 3))) (hQ_v_eq : Q_v = P ∩ H_v)
    (hπ_mem : ∀ x ∈ P, 2 * r ≤ ⟪v.pt - x, u_v⟫ →
      v.pt + (r / ⟪v.pt - x, u_v⟫) • (x - v.pt) ∈ Q_v)
    (hQ_v_poly : Convex.IsPolytope Q_v)
    (hQ_v_dim : Module.finrank ℝ (vectorSpan ℝ Q_v) = 2)
    (p₀ : EuclideanSpace ℝ (Fin 3)) (hp₀_int_Q : p₀ ∈ intrinsicInterior ℝ Q_v)
    (h_edge_slice : ∀ e : Face₁ P, v.1 ⊆ e.1 →
      ∃ u : Face₀ P, u ≠ v ∧ e.1 = convexHull ℝ {v.pt, u.pt} ∧
        e.1 ∩ H_v = {v.pt + (r / ⟪v.pt - u.pt, u_v⟫) • (u.pt - v.pt)})
    (edgeEquiv : {e : Face₁ P // v.1 ⊆ e.1} ≃ Face₀ Q_v)
    (hedgeEquiv_val : ∀ e : {e : Face₁ P // v.1 ⊆ e.1}, (edgeEquiv e).1 = e.1.1 ∩ H_v)
    (h_edge_min : ∀ e : {e : Face₁ P // v.1 ⊆ e.1},
      e.1.1 = Convex.minimalFace P (edgeEquiv e).pt)
    (facetEquiv : {F : Face₂ P // v.1 ⊆ F.1} ≃ Face₁ Q_v)
    (hfacetEquiv_val : ∀ F : {F : Face₂ P // v.1 ⊆ F.1}, (facetEquiv F).1 = F.1.1 ∩ H_v) :
    ((Finset.univ.filter (fun e : Face₁ P ↦
        v.1 ⊆ e.1 ∧ ∀ w : Face₀ P, w.1 ⊆ e.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫)).card : ℤ) -
      ((Finset.univ.filter (fun F : Face₂ P ↦
        v.1 ⊆ F.1 ∧ ∀ w : Face₀ P, w.1 ⊆ F.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫)).card : ℤ) =
      if v = v_min ∨ v = v_max then 0 else 1 := by
  classical
  let _ := fintypeFace₀ hQ_v_poly
  let _ := fintypeFace₁ hQ_v_poly
  let π_v (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
    v.pt + (r / ⟪v.pt - x, u_v⟫) • (x - v.pt)
  let g_v (q : Face₀ Q_v) : ℝ := ⟪q.pt - v.pt, ℓ⟫
  have hg_v_ne : ∀ q : Face₀ Q_v, g_v q ≠ 0 := by
    intro q
    obtain ⟨⟨e, hve⟩, rfl⟩ := edgeEquiv.surjective q
    obtain ⟨u, huv, -, he_slice⟩ := h_edge_slice e hve
    have hq_pt : (edgeEquiv ⟨e, hve⟩).pt = π_v u.pt := by
      have h1 : (edgeEquiv ⟨e, hve⟩).1 = ({π_v u.pt} : Set (EuclideanSpace ℝ (Fin 3))) :=
        (hedgeEquiv_val ⟨e, hve⟩).trans he_slice
      have h2 : (edgeEquiv ⟨e, hve⟩).pt ∈ (edgeEquiv ⟨e, hve⟩).1 :=
        (edgeEquiv ⟨e, hve⟩).pt_mem
      rw [h1, mem_singleton_iff] at h2
      exact h2
    have hg_eq : g_v (edgeEquiv ⟨e, hve⟩) =
        (r / ⟪v.pt - u.pt, u_v⟫) * ⟪u.pt - v.pt, ℓ⟫ := by
      simp only [g_v, hq_pt, π_v]
      rw [add_sub_cancel_left, real_inner_smul_left]
    rw [hg_eq]
    have hu_le := hr_ext u.pt (u.pt_mem_extremePoints hP) (Face₀.pt_injective.ne huv)
    have ht_pos : 0 < r / ⟪v.pt - u.pt, u_v⟫ :=
      div_pos hr_pos (lt_of_lt_of_le (by linarith only [hr_pos]) hu_le)
    have hℓ_ne : ⟪u.pt - v.pt, ℓ⟫ ≠ 0 := by
      rw [inner_sub_left, sub_ne_zero]
      exact hℓ.ne huv
    exact mul_ne_zero ht_pos.ne' hℓ_ne
  have h_edge_iff : ∀ e : {e : Face₁ P // v.1 ⊆ e.1},
      (∀ w : Face₀ P, w.1 ⊆ e.1.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫) ↔
        g_v (edgeEquiv e) < 0 := by
    rintro ⟨e, hve⟩
    obtain ⟨u, huv, heu, he_slice⟩ := h_edge_slice e hve
    have hq_pt : (edgeEquiv ⟨e, hve⟩).pt = π_v u.pt := by
      have h1 : (edgeEquiv ⟨e, hve⟩).1 = ({π_v u.pt} : Set (EuclideanSpace ℝ (Fin 3))) :=
        (hedgeEquiv_val ⟨e, hve⟩).trans he_slice
      have h2 : (edgeEquiv ⟨e, hve⟩).pt ∈ (edgeEquiv ⟨e, hve⟩).1 :=
        (edgeEquiv ⟨e, hve⟩).pt_mem
      rw [h1, mem_singleton_iff] at h2
      exact h2
    have hu_le := hr_ext u.pt (u.pt_mem_extremePoints hP) (Face₀.pt_injective.ne huv)
    have ht_pos : 0 < r / ⟪v.pt - u.pt, u_v⟫ :=
      div_pos hr_pos (lt_of_lt_of_le (by linarith only [hr_pos]) hu_le)
    have hg_eq : g_v (edgeEquiv ⟨e, hve⟩) =
        (r / ⟪v.pt - u.pt, u_v⟫) * (⟪u.pt, ℓ⟫ - ⟪v.pt, ℓ⟫) := by
      simp only [g_v, hq_pt, π_v]
      rw [add_sub_cancel_left, real_inner_smul_left, inner_sub_left, inner_sub_left]
    rw [hg_eq, mul_neg_iff]
    constructor
    · intro hforall
      have hu_mem : u.1 ⊆ e.1 :=
        (Face₀.singleton_sub_iff u).mpr
          (heu ▸ subset_convexHull ℝ _ (mem_insert_of_mem v.pt (mem_singleton u.pt)))
      exact Or.inl ⟨ht_pos, sub_neg.mpr (hforall u hu_mem huv)⟩
    · rintro (⟨_, hneg⟩ | ⟨ht_neg, _⟩)
      · intro w hwe hwv
        have hw_mem : w.pt ∈ convexHull ℝ {v.pt, u.pt} := heu ▸ (Face₀.singleton_sub_iff w).mp hwe
        have hpair : ({v.pt, u.pt} : Set (EuclideanSpace ℝ (Fin 3))) =
            ↑({v.pt, u.pt} : Finset (EuclideanSpace ℝ (Fin 3))) := by simp
        obtain ⟨c, hc_nn, hc_sum, hc_eq⟩ := Finset.mem_convexHull'.mp (hpair ▸ hw_mem)
        have hvu_pt : v.pt ≠ u.pt := (Face₀.pt_injective.ne huv).symm
        rw [Finset.sum_pair hvu_pt] at hc_sum hc_eq
        rcases eq_or_lt_of_le
            (hc_nn u.pt (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))) with
          hu0 | hu_pos
        · have hv1 : c v.pt = 1 := by linarith
          rw [← hu0, zero_smul, add_zero, hv1, one_smul] at hc_eq
          exact False.elim (hwv (Face₀.pt_injective hc_eq.symm))
        · have hlt : ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫ := by
            rw [← hc_eq, inner_add_left, real_inner_smul_left, real_inner_smul_left]
            have huv_lt : ⟪u.pt, ℓ⟫ < ⟪v.pt, ℓ⟫ := sub_neg.mp hneg
            have hcv : c v.pt = 1 - c u.pt := by linarith
            rw [hcv]
            nlinarith
          exact hlt
      · exact absurd ht_neg ht_pos.not_gt
  have h_facet_iff : ∀ F : {F : Face₂ P // v.1 ⊆ F.1},
      (∀ w : Face₀ P, w.1 ⊆ F.1.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫) ↔
        (∀ q : Face₀ Q_v, q.1 ⊆ (facetEquiv F).1 → g_v q < 0) := by
    rintro ⟨F, hvF⟩
    obtain ⟨cF, hcF⟩ := F.2.nonempty.intrinsicInterior (F.2.isFace.convex hP.convex)
    obtain ⟨e₁, e₂, he12, hve₁, he₁F, hve₂, he₂F, huniq, u₁, u₂, hu₁v, hu₂v, he₁_hull, he₂_hull,
      -⟩ := F.exists_unique_two_edges_and_cone hP h0 v hvF hcF
    let q₁ : Face₀ Q_v := edgeEquiv ⟨e₁, hve₁⟩
    let q₂ : Face₀ Q_v := edgeEquiv ⟨e₂, hve₂⟩
    have hq12 : q₁ ≠ q₂ := edgeEquiv.injective.ne (fun h ↦ he12 (congrArg Subtype.val h))
    have hq₁_s : q₁.1 ⊆ (facetEquiv ⟨F, hvF⟩).1 := by
      rw [hedgeEquiv_val ⟨e₁, hve₁⟩, hfacetEquiv_val ⟨F, hvF⟩]
      exact inter_subset_inter_left H_v he₁F
    have hq₂_s : q₂.1 ⊆ (facetEquiv ⟨F, hvF⟩).1 := by
      rw [hedgeEquiv_val ⟨e₂, hve₂⟩, hfacetEquiv_val ⟨F, hvF⟩]
      exact inter_subset_inter_left H_v he₂F
    constructor
    · intro hforall q hqs
      obtain ⟨⟨e, hve⟩, rfl⟩ := edgeEquiv.surjective q
      have he_sub : e.1 ∩ H_v ⊆ F.1 ∩ H_v := by
        simpa only [hedgeEquiv_val ⟨e, hve⟩, hfacetEquiv_val ⟨F, hvF⟩] using hqs
      have hq_pt_F : (edgeEquiv ⟨e, hve⟩).pt ∈ F.1 :=
        (he_sub (hedgeEquiv_val ⟨e, hve⟩ ▸ (edgeEquiv ⟨e, hve⟩).pt_mem)).1
      have he_eq_min : e.1 = Convex.minimalFace P (edgeEquiv ⟨e, hve⟩).pt :=
        h_edge_min ⟨e, hve⟩
      have heF : e.1 ⊆ F.1 := he_eq_min ▸ Convex.minimalFace_subset F.2.isFace hq_pt_F
      rw [← h_edge_iff ⟨e, hve⟩]
      exact fun w hwe hwv ↦ hforall w (hwe.trans heF) hwv
    · intro hq_neg w hwF hwv
      have hwP : w.pt ∈ P := w.pt_mem_polytope
      have hle_w : 2 * r ≤ ⟪v.pt - w.pt, u_v⟫ :=
        hr_ext w.pt (w.pt_mem_extremePoints hP) (Face₀.pt_injective.ne hwv)
      have hπw_Q : π_v w.pt ∈ Q_v := hπ_mem w.pt hwP hle_w
      let t_w : ℝ := r / ⟪v.pt - w.pt, u_v⟫
      have hdenom_pos : 0 < ⟪v.pt - w.pt, u_v⟫ := by linarith
      have ht_w_pos : 0 < t_w := div_pos hr_pos hdenom_pos
      have ht_w_le : t_w ≤ 1 / 2 := (div_le_iff₀ hdenom_pos).mpr (by linarith)
      have hπw_F : π_v w.pt ∈ F.1 := by
        have hcomb : (1 - t_w) • v.pt + t_w • w.pt = π_v w.pt := by
          dsimp [π_v, t_w]
          module
        rw [← hcomb]
        exact (F.2.isFace.convex hP.convex) ((Face₀.singleton_sub_iff v).mp hvF)
          ((Face₀.singleton_sub_iff w).mp hwF) (by linarith) ht_w_pos.le (sub_add_cancel 1 t_w)
      have hπw_s : π_v w.pt ∈ (facetEquiv ⟨F, hvF⟩).1 := by
        rw [hfacetEquiv_val ⟨F, hvF⟩]
        exact ⟨hπw_F, (hQ_v_eq ▸ hπw_Q).2⟩
      have hs_hull_q : (facetEquiv ⟨F, hvF⟩).1 = convexHull ℝ {q₁.pt, q₂.pt} :=
        face₁_eq_convexHull_of_two hQ_v_poly (facetEquiv ⟨F, hvF⟩) hq12 hq₁_s hq₂_s
      have hpair : ({q₁.pt, q₂.pt} : Set (EuclideanSpace ℝ (Fin 3))) =
          ↑({q₁.pt, q₂.pt} : Finset (EuclideanSpace ℝ (Fin 3))) := by simp
      obtain ⟨c, hc_nn, hc_sum, hc_eq⟩ :=
        Finset.mem_convexHull'.mp (hpair ▸ hs_hull_q ▸ hπw_s)
      have hq12_pt : q₁.pt ≠ q₂.pt := Face₀.pt_injective.ne hq12
      rw [Finset.sum_pair hq12_pt] at hc_sum hc_eq
      have hg1 : g_v q₁ < 0 := hq_neg q₁ hq₁_s
      have hg2 : g_v q₂ < 0 := hq_neg q₂ hq₂_s
      have hc1_nn : 0 ≤ c q₁.pt := hc_nn q₁.pt (Finset.mem_insert_self _ _)
      have hc2_nn : 0 ≤ c q₂.pt :=
        hc_nn q₂.pt (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      have hg_π : ⟪π_v w.pt - v.pt, ℓ⟫ < 0 := by
        have hvec : π_v w.pt - v.pt =
            c q₁.pt • (q₁.pt - v.pt) + c q₂.pt • (q₂.pt - v.pt) := by
          calc π_v w.pt - v.pt
              = (c q₁.pt • q₁.pt + c q₂.pt • q₂.pt) - (c q₁.pt + c q₂.pt) • v.pt := by
                rw [hc_eq, hc_sum, one_smul]
            _ = c q₁.pt • (q₁.pt - v.pt) + c q₂.pt • (q₂.pt - v.pt) := by module
        rw [hvec, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        change c q₁.pt * g_v q₁ + c q₂.pt * g_v q₂ < 0
        rcases eq_or_lt_of_le hc1_nn with hc1_0 | hc1_pos
        · have hc2_1 : c q₂.pt = 1 := by linarith
          rw [← hc1_0, zero_mul, zero_add, hc2_1, one_mul]
          exact hg2
        · nlinarith
      have hg_eq_w : ⟪π_v w.pt - v.pt, ℓ⟫ = t_w * (⟪w.pt, ℓ⟫ - ⟪v.pt, ℓ⟫) := by
        simp only [π_v, t_w, add_sub_cancel_left, real_inner_smul_left, inner_sub_left]
      have hneg_prod : t_w * (⟪w.pt, ℓ⟫ - ⟪v.pt, ℓ⟫) < 0 := hg_eq_w ▸ hg_π
      rcases mul_neg_iff.mp hneg_prod with ⟨_, hlt⟩ | ⟨ht_neg, _⟩
      · exact sub_neg.mp hlt
      · exact absurd ht_neg ht_w_pos.not_gt
  let V_neg : Finset (Face₀ Q_v) := Finset.univ.filter (fun q ↦ g_v q < 0)
  let E_in : Finset (Face₁ Q_v) :=
    Finset.univ.filter (fun s ↦ ∀ q : Face₀ Q_v, q.1 ⊆ s.1 → g_v q < 0)
  let E_cut : Finset (Face₁ Q_v) := Finset.univ.filter (fun s ↦
    (∃ q₁ : Face₀ Q_v, q₁.1 ⊆ s.1 ∧ g_v q₁ < 0) ∧
      (∃ q₂ : Face₀ Q_v, q₂.1 ⊆ s.1 ∧ 0 < g_v q₂))
  let inc (q : Face₀ Q_v) (s : Face₁ Q_v) : ℕ := if q.1 ⊆ s.1 then 1 else 0
  have h_row_sum : ∀ q : Face₀ Q_v, ∑ s : Face₁ Q_v, inc q s = 2 := by
    intro q
    obtain ⟨s₁, s₂, hs12, hqs₁, hqs₂, huniq, -⟩ :=
      exists_unique_two_edges_and_cone_of_dim_two hQ_v_poly hQ_v_dim q hp₀_int_Q
    have h_split : ∀ s : Face₁ Q_v,
        inc q s = (if s = s₁ then 1 else 0) + (if s = s₂ then 1 else 0) := by
      intro s
      dsimp [inc]
      by_cases h2 : s = s₁ <;> by_cases h3 : s = s₂
      · exact False.elim (hs12 (h2.symm.trans h3))
      · subst h2; simp [hqs₁, hs12]
      · subst h3; simp [hqs₂, hs12.symm]
      · have h1 : ¬ (q.1 ⊆ s.1) := fun h ↦ (huniq s h).elim h2 h3
        simp [h1, h2, h3]
    simp_rw [h_split, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have h_col_sum : ∀ s : Face₁ Q_v,
      ∑ q ∈ V_neg, inc q s =
        if s ∈ E_in then 2 else if s ∈ E_cut then 1 else 0 := by
    intro s
    obtain ⟨a, b, hab, _, h_only⟩ := s.exists_endpoints hQ_v_poly
    have has : a.1 ⊆ s.1 := (h_only a).mpr (Or.inl rfl)
    have hbs : b.1 ⊆ s.1 := (h_only b).mpr (Or.inr rfl)
    have h_only_ab : ∀ q : Face₀ Q_v, q.1 ⊆ s.1 → q = a ∨ q = b := fun q hqs ↦ (h_only q).mp hqs
    have h_term : ∀ q : Face₀ Q_v,
        (if q ∈ V_neg then inc q s else 0) =
          (if q = a ∧ g_v a < 0 then 1 else 0) + (if q = b ∧ g_v b < 0 then 1 else 0) := by
      intro q
      dsimp [V_neg, inc]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hqa : q = a
      · subst hqa
        simp [has, hab]
      · by_cases hqb : q = b
        · subst hqb
          simp [hbs, hqa]
        · have hnot : ¬ (q.1 ⊆ s.1) := fun h ↦ (h_only_ab q h).elim hqa hqb
          simp [hnot, hqa, hqb]
    have h_filter_eq : (∑ q ∈ Finset.univ, if q ∈ V_neg then inc q s else 0) =
        (if g_v a < 0 then 1 else 0) + (if g_v b < 0 then 1 else 0) := by
      simp_rw [h_term, Finset.sum_add_distrib]
      have ha_sum : (∑ q : Face₀ Q_v, if q = a ∧ g_v a < 0 then 1 else 0) =
          if g_v a < 0 then 1 else 0 := by
        by_cases ha_neg : g_v a < 0 <;> simp [ha_neg]
      have hb_sum : (∑ q : Face₀ Q_v, if q = b ∧ g_v b < 0 then 1 else 0) =
          if g_v b < 0 then 1 else 0 := by
        by_cases hb_neg : g_v b < 0 <;> simp [hb_neg]
      rw [ha_sum, hb_sum]
    have h_sum_ite : ∑ q ∈ V_neg, inc q s =
        (if g_v a < 0 then 1 else 0) + (if g_v b < 0 then 1 else 0) := by
      simpa [Finset.sum_ite_mem, Finset.univ_inter] using h_filter_eq
    rw [h_sum_ite]
    have hs_in_iff : s ∈ E_in ↔ g_v a < 0 ∧ g_v b < 0 := by
      simp only [E_in, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h ↦ ⟨h a has, h b hbs⟩, fun ⟨ha_n, hb_n⟩ q hqs ↦
        (h_only_ab q hqs).elim (fun h ↦ h ▸ ha_n) (fun h ↦ h ▸ hb_n)⟩
    have hs_cut_iff : s ∈ E_cut ↔ (g_v a < 0 ∧ 0 < g_v b) ∨ (g_v b < 0 ∧ 0 < g_v a) := by
      simp only [E_cut, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨q₁, hq₁s, hq₁n⟩, ⟨q₂, hq₂s, hq₂p⟩⟩
        rcases h_only_ab q₁ hq₁s with rfl | rfl <;> rcases h_only_ab q₂ hq₂s with rfl | rfl
        · linarith
        · exact Or.inl ⟨hq₁n, hq₂p⟩
        · exact Or.inr ⟨hq₁n, hq₂p⟩
        · linarith
      · rintro (⟨ha_n, hb_p⟩ | ⟨hb_n, ha_p⟩)
        · exact ⟨⟨a, has, ha_n⟩, ⟨b, hbs, hb_p⟩⟩
        · exact ⟨⟨b, hbs, hb_n⟩, ⟨a, has, ha_p⟩⟩
    rcases lt_trichotomy (g_v a) 0 with ha_n | ha_0 | ha_p
    · rcases lt_trichotomy (g_v b) 0 with hb_n | hb_0 | hb_p
      · have h1 : s ∈ E_in := hs_in_iff.mpr ⟨ha_n, hb_n⟩
        simp [h1, ha_n, hb_n]
      · exact False.elim (hg_v_ne b hb_0)
      · have h1 : ¬ (s ∈ E_in) := fun h ↦ by linarith [(hs_in_iff.mp h).2]
        have h2 : s ∈ E_cut := hs_cut_iff.mpr (Or.inl ⟨ha_n, hb_p⟩)
        simp [h1, h2, ha_n, hb_p.not_gt]
    · exact False.elim (hg_v_ne a ha_0)
    · rcases lt_trichotomy (g_v b) 0 with hb_n | hb_0 | hb_p
      · have h1 : ¬ (s ∈ E_in) := fun h ↦ by linarith [(hs_in_iff.mp h).1]
        have h2 : s ∈ E_cut := hs_cut_iff.mpr (Or.inr ⟨hb_n, ha_p⟩)
        simp [h1, h2, hb_n, ha_p.not_gt]
      · exact False.elim (hg_v_ne b hb_0)
      · have h1 : ¬ (s ∈ E_in) := fun h ↦ by linarith [(hs_in_iff.mp h).1]
        have h2 : ¬ (s ∈ E_cut) := fun h ↦ by
          rcases hs_cut_iff.mp h with ⟨ha_n, _⟩ | ⟨hb_n, _⟩ <;> linarith
        simp [h1, h2, ha_p.not_gt, hb_p.not_gt]
  have h_double_count : 2 * V_neg.card = 2 * E_in.card + E_cut.card := by
    have h1 : ∑ q ∈ V_neg, ∑ s : Face₁ Q_v, inc q s = 2 * V_neg.card := by
      simp_rw [h_row_sum, Finset.sum_const, smul_eq_mul, mul_comm]
    have h2 : ∑ s : Face₁ Q_v, ∑ q ∈ V_neg, inc q s = 2 * E_in.card + E_cut.card := by
      simp_rw [h_col_sum]
      have hdisj : Disjoint E_in E_cut := by
        rw [Finset.disjoint_left]
        rintro s hs_in hs_cut
        obtain ⟨-, ⟨q₂, hq₂s, hq₂p⟩⟩ := (Finset.mem_filter.mp hs_cut).2
        have hq₂n := (Finset.mem_filter.mp hs_in).2 q₂ hq₂s
        linarith
      have hsplit : ∀ s : Face₁ Q_v,
          (if s ∈ E_in then 2 else if s ∈ E_cut then 1 else 0) =
            (if s ∈ E_in then 2 else 0) + (if s ∈ E_cut then 1 else 0) := by
        intro s
        split_ifs with h1' h2'
        · exact False.elim (Finset.disjoint_left.mp hdisj h1' h2')
        · rfl
        · rfl
        · rfl
      simp_rw [hsplit, Finset.sum_add_distrib, Finset.sum_ite_mem, Finset.univ_inter,
        Finset.sum_const, smul_eq_mul, mul_comm, one_mul]
    rw [← h1, Finset.sum_comm, h2]
  have h_vmin_iff : V_neg = ∅ ↔ v = v_min := by
    constructor
    · intro hV_empty
      by_contra hne
      have h_all_pos : ∀ z ∈ Q_v.extremePoints ℝ, 0 < ⟪z - v.pt, ℓ⟫ := by
        intro z hz_ext
        let q : Face₀ Q_v := (face₀EquivExtremePoints hQ_v_poly).symm ⟨z, hz_ext⟩
        have hq_pt : q.pt = z :=
          congrArg Subtype.val ((face₀EquivExtremePoints hQ_v_poly).apply_symm_apply ⟨z, hz_ext⟩)
        have h_not_neg : ¬ (g_v q < 0) := by
          simpa [V_neg] using (hV_empty ▸ Finset.notMem_empty q : q ∉ V_neg)
        simpa [g_v, hq_pt] using lt_of_le_of_ne (not_lt.mp h_not_neg) (hg_v_ne q).symm
      have hle_min :=
        hr_ext v_min.pt (v_min.pt_mem_extremePoints hP) (Face₀.pt_injective.ne hne).symm
      have hπ_pos := inner_pos_of_mem_convexHull hQ_v_poly
        (hπ_mem v_min.pt v_min.pt_mem_polytope hle_min) ℓ h_all_pos
      have hπ_formula : ⟪π_v v_min.pt - v.pt, ℓ⟫ =
          (r / ⟪v.pt - v_min.pt, u_v⟫) * (⟪v_min.pt, ℓ⟫ - ⟪v.pt, ℓ⟫) := by
        simp only [π_v, add_sub_cancel_left, real_inner_smul_left, inner_sub_left]
      have ht_pos : 0 < r / ⟪v.pt - v_min.pt, u_v⟫ :=
        div_pos hr_pos (lt_of_lt_of_le (by linarith only [hr_pos]) hle_min)
      have hprod : 0 < (r / ⟪v.pt - v_min.pt, u_v⟫) * (⟪v_min.pt, ℓ⟫ - ⟪v.pt, ℓ⟫) :=
        hπ_formula ▸ hπ_pos
      rcases mul_pos_iff.mp hprod with ⟨_, hpos⟩ | ⟨ht_neg, _⟩
      · linarith only [hv_min v, hpos]
      · exact absurd ht_neg ht_pos.not_gt
    · intro hv_eq
      ext q
      simp only [V_neg, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_lt]
      obtain ⟨⟨e, hve⟩, hq_eq⟩ := edgeEquiv.surjective q
      obtain ⟨u, huv, -, he_slice⟩ := h_edge_slice e hve
      have hq_pt : q.pt = π_v u.pt := by
        have h1 : q.1 = ({π_v u.pt} : Set (EuclideanSpace ℝ (Fin 3))) :=
          (congrArg (fun x : Face₀ Q_v ↦ x.1) hq_eq.symm).trans
            ((hedgeEquiv_val ⟨e, hve⟩).trans he_slice)
        exact mem_singleton_iff.mp (h1 ▸ q.pt_mem)
      have hg_eq : g_v q =
          (r / ⟪v.pt - u.pt, u_v⟫) * (⟪u.pt, ℓ⟫ - ⟪v.pt, ℓ⟫) := by
        simp only [g_v, hq_pt, π_v]
        rw [add_sub_cancel_left, real_inner_smul_left, inner_sub_left, inner_sub_left]
      rw [hg_eq]
      have hu_le := hr_ext u.pt (u.pt_mem_extremePoints hP) (Face₀.pt_injective.ne huv)
      have ht_pos : 0 < r / ⟪v.pt - u.pt, u_v⟫ :=
        div_pos hr_pos (lt_of_lt_of_le (by linarith only [hr_pos]) hu_le)
      have hle_min : ⟪v.pt, ℓ⟫ ≤ ⟪u.pt, ℓ⟫ := hv_eq ▸ hv_min u
      exact mul_nonneg ht_pos.le (sub_nonneg.mpr hle_min)
  have h_vmax_iff : V_neg = Finset.univ ↔ v = v_max := by
    constructor
    · intro hV_univ
      by_contra hne
      have h_all_pos : ∀ z ∈ Q_v.extremePoints ℝ, 0 < ⟪z - v.pt, -ℓ⟫ := by
        intro z hz_ext
        let q : Face₀ Q_v := (face₀EquivExtremePoints hQ_v_poly).symm ⟨z, hz_ext⟩
        have hq_pt : q.pt = z :=
          congrArg Subtype.val ((face₀EquivExtremePoints hQ_v_poly).apply_symm_apply ⟨z, hz_ext⟩)
        have hmem : q ∈ V_neg := by
          rw [hV_univ]
          exact Finset.mem_univ q
        have h_neg : g_v q < 0 := (Finset.mem_filter.mp hmem).2
        rw [inner_neg_right, neg_pos]
        simpa [g_v, hq_pt] using h_neg
      have hle_max :=
        hr_ext v_max.pt (v_max.pt_mem_extremePoints hP) (Face₀.pt_injective.ne hne).symm
      have hπ_pos := inner_pos_of_mem_convexHull hQ_v_poly
        (hπ_mem v_max.pt v_max.pt_mem_polytope hle_max) (-ℓ) h_all_pos
      have hπ_neg : ⟪π_v v_max.pt - v.pt, ℓ⟫ < 0 := by
        simpa only [inner_neg_right, neg_pos] using hπ_pos
      have hπ_formula : ⟪π_v v_max.pt - v.pt, ℓ⟫ =
          (r / ⟪v.pt - v_max.pt, u_v⟫) * (⟪v_max.pt, ℓ⟫ - ⟪v.pt, ℓ⟫) := by
        simp only [π_v, add_sub_cancel_left, real_inner_smul_left, inner_sub_left]
      have ht_pos : 0 < r / ⟪v.pt - v_max.pt, u_v⟫ :=
        div_pos hr_pos (lt_of_lt_of_le (by linarith only [hr_pos]) hle_max)
      have hprod : (r / ⟪v.pt - v_max.pt, u_v⟫) * (⟪v_max.pt, ℓ⟫ - ⟪v.pt, ℓ⟫) < 0 :=
        hπ_formula ▸ hπ_neg
      rcases mul_neg_iff.mp hprod with ⟨_, hneg⟩ | ⟨ht_neg, _⟩
      · linarith only [hv_max v, hneg]
      · exact absurd ht_neg ht_pos.not_gt
    · intro hv_eq
      ext q
      simp only [V_neg, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      obtain ⟨⟨e, hve⟩, hq_eq⟩ := edgeEquiv.surjective q
      obtain ⟨u, huv, -, he_slice⟩ := h_edge_slice e hve
      have hq_pt : q.pt = π_v u.pt := by
        have h1 : q.1 = ({π_v u.pt} : Set (EuclideanSpace ℝ (Fin 3))) :=
          (congrArg (fun x : Face₀ Q_v ↦ x.1) hq_eq.symm).trans
            ((hedgeEquiv_val ⟨e, hve⟩).trans he_slice)
        exact mem_singleton_iff.mp (h1 ▸ q.pt_mem)
      have hg_eq : g_v q =
          (r / ⟪v.pt - u.pt, u_v⟫) * (⟪u.pt, ℓ⟫ - ⟪v.pt, ℓ⟫) := by
        simp only [g_v, hq_pt, π_v]
        rw [add_sub_cancel_left, real_inner_smul_left, inner_sub_left, inner_sub_left]
      rw [hg_eq]
      have hu_le := hr_ext u.pt (u.pt_mem_extremePoints hP) (Face₀.pt_injective.ne huv)
      have ht_pos : 0 < r / ⟪v.pt - u.pt, u_v⟫ :=
        div_pos hr_pos (lt_of_lt_of_le (by linarith only [hr_pos]) hu_le)
      have hv_max' : ⟪u.pt, ℓ⟫ ≤ ⟪v.pt, ℓ⟫ := hv_eq ▸ hv_max u
      have hlt_max : ⟪u.pt, ℓ⟫ < ⟪v.pt, ℓ⟫ := lt_of_le_of_ne hv_max' (hℓ.ne huv)
      exact mul_neg_of_pos_of_neg ht_pos (sub_neg.mpr hlt_max)
  have h_edge_card_eq : (Finset.univ.filter (fun e : Face₁ P ↦
      v.1 ⊆ e.1 ∧ ∀ w : Face₀ P, w.1 ⊆ e.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫)).card =
      V_neg.card := by
    have h1 := card_filter_subtype_eq (fun e : Face₁ P ↦ v.1 ⊆ e.1)
      (fun e ↦ ∀ w : Face₀ P, w.1 ⊆ e.1.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫)
      edgeEquiv (fun q ↦ g_v q < 0) h_edge_iff
    refine Eq.trans ?_ h1
    congr 1
    ext e
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  have h_facet_card_eq : (Finset.univ.filter (fun F : Face₂ P ↦
      v.1 ⊆ F.1 ∧ ∀ w : Face₀ P, w.1 ⊆ F.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫)).card =
      E_in.card := by
    have h1 := card_filter_subtype_eq (fun F : Face₂ P ↦ v.1 ⊆ F.1)
      (fun F ↦ ∀ w : Face₀ P, w.1 ⊆ F.1.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫)
      facetEquiv (fun s ↦ ∀ q : Face₀ Q_v, q.1 ⊆ s.1 → g_v q < 0) h_facet_iff
    refine Eq.trans ?_ h1
    congr 1
    ext F
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, exists_prop]
  rw [h_edge_card_eq, h_facet_card_eq]
  split_ifs with h_ext
  · rcases h_ext with hv_eq | hv_eq
    · have hV0 : V_neg = ∅ := h_vmin_iff.mpr hv_eq
      have hV0_card : V_neg.card = 0 := by rw [hV0, Finset.card_empty]
      omega
    · have hV_univ : V_neg = Finset.univ := h_vmax_iff.mpr hv_eq
      have h_cut0 : E_cut = ∅ := by
        ext s
        simp only [E_cut, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
          iff_false]
        rintro ⟨-, ⟨q₂, -, hq₂p⟩⟩
        have hmem : q₂ ∈ V_neg := hV_univ ▸ Finset.mem_univ q₂
        have hq₂n : g_v q₂ < 0 := (Finset.mem_filter.mp hmem).2
        linarith
      have h_cut0_card : E_cut.card = 0 := by rw [h_cut0, Finset.card_empty]
      omega
  · push Not at h_ext
    have hV_ne : V_neg.Nonempty := Finset.nonempty_iff_ne_empty.mpr (mt h_vmin_iff.mp h_ext.1)
    have hV_not_univ : V_neg ≠ Finset.univ := mt h_vmax_iff.mp h_ext.2
    have hV_pos : ∃ q_p : Face₀ Q_v, q_p ∉ V_neg := by
      by_contra hnone
      push Not at hnone
      exact hV_not_univ (Finset.eq_univ_iff_forall.mpr hnone)
    obtain ⟨h_cut_ge, h_cut_le⟩ := cut_card_bounds hQ_v_poly hQ_v_dim v.pt ℓ hg_v_ne
      V_neg E_cut
      (fun q ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ q)))
      (fun s ↦ Finset.mem_filter.trans (and_iff_right (Finset.mem_univ s)))
      hV_ne hV_pos
    have h_cut2 : E_cut.card = 2 := by
      rcases Nat.le_and_le_add_one_iff.mp ⟨h_cut_ge, h_cut_le⟩ with h1 | h2
      · have hmod := congrArg (· % 2) h_double_count
        simp [h1] at hmod
      · exact h2
    have h2 : 2 * V_neg.card = 2 * (E_in.card + 1) := by
      rw [h_double_count, h_cut2, Nat.mul_add, Nat.mul_one]
    have hVE : V_neg.card = E_in.card + 1 := Nat.mul_left_cancel (by norm_num) h2
    rw [hVE, Nat.cast_add, Nat.cast_one, add_sub_cancel_left]

private lemma vertex_sweep_contribution
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P)
    (ℓ : EuclideanSpace ℝ (Fin 3)) (hℓ : Function.Injective (fun v : Face₀ P ↦ ⟪v.pt, ℓ⟫))
    (v_min v_max : Face₀ P)
    (hv_min : ∀ w : Face₀ P, ⟪v_min.pt, ℓ⟫ ≤ ⟪w.pt, ℓ⟫)
    (hv_max : ∀ w : Face₀ P, ⟪w.pt, ℓ⟫ ≤ ⟪v_max.pt, ℓ⟫)
    (v : Face₀ P) [Fintype (Face₁ P)] [Fintype (Face₂ P)] [DecidableEq (Face₀ P)]
    [DecidablePred (fun e : Face₁ P ↦
      v.1 ⊆ e.1 ∧ ∀ w : Face₀ P, w.1 ⊆ e.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫)]
    [DecidablePred (fun F : Face₂ P ↦
      v.1 ⊆ F.1 ∧ ∀ w : Face₀ P, w.1 ⊆ F.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫)] :
    ((Finset.univ.filter (fun e : Face₁ P ↦
        v.1 ⊆ e.1 ∧ ∀ w : Face₀ P, w.1 ⊆ e.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫)).card : ℤ) -
      ((Finset.univ.filter (fun F : Face₂ P ↦
        v.1 ⊆ F.1 ∧ ∀ w : Face₀ P, w.1 ⊆ F.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫)).card : ℤ) =
      if v = v_min ∨ v = v_max then 0 else 1 := by
  classical
  let _ := fintypeFace₀ hP
  have hP_dim : Module.finrank ℝ (vectorSpan ℝ P) = 3 := finrank_vectorSpan_eq_three h0
  obtain ⟨u_v, hu_v_norm, hu_v_supp⟩ :=
    exists_supporting_unit_of_extremePoint hP (by omega) (v.pt_mem_extremePoints hP)
  have hu_v_ne : u_v ≠ 0 := fun h ↦ by simp [h] at hu_v_norm
  have hv_le : ∀ x ∈ P, ⟪x, u_v⟫ ≤ ⟪v.pt, u_v⟫ := by
    have hv_mem : v.pt ∈ Convex.supportFaceSet P u_v := hu_v_supp ▸ mem_singleton v.pt
    exact (Convex.mem_supportFaceSet_iff.mp hv_mem).2
  have hv_eq : ∀ x ∈ P, ⟪x, u_v⟫ = ⟪v.pt, u_v⟫ → x = v.pt := by
    intro x hx heq
    have hx_supp : x ∈ Convex.supportFaceSet P u_v :=
      Convex.mem_supportFaceSet_iff.mpr ⟨hx, fun y hy ↦ heq ▸ hv_le y hy⟩
    rw [hu_v_supp, mem_singleton_iff] at hx_supp
    exact hx_supp
  have hv_lt : ∀ x ∈ P, x ≠ v.pt → ⟪x, u_v⟫ < ⟪v.pt, u_v⟫ := fun x hx hne ↦
    lt_of_le_of_ne (hv_le x hx) fun heq ↦ hne (hv_eq x hx heq)
  have h0_ne_v : (0 : EuclideanSpace ℝ (Fin 3)) ≠ v.pt := by
    intro h0v
    have hv_int : v.pt ∈ interior P := h0v ▸ h0
    obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hv_int)
    have hmem : v.pt + (δ / 2) • u_v ∈ P := by
      refine hδ_ball ?_
      rw [Metric.mem_ball, dist_self_add_left, norm_smul, hu_v_norm, mul_one,
        Real.norm_of_nonneg (half_pos hδ_pos).le]
      exact half_lt_self hδ_pos
    have hle := hv_le _ hmem
    rw [inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hu_v_norm, one_pow,
      mul_one] at hle
    linarith
  have h0_lt_v : 0 < ⟪v.pt, u_v⟫ := by
    have h := hv_lt 0 (interior_subset h0) h0_ne_v
    simpa using h
  let S_ext : Finset (EuclideanSpace ℝ (Fin 3)) :=
    hP.extremePoints_finite.toFinset.erase v.pt
  have hS_ne : S_ext.Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub : P.extremePoints ℝ ⊆ {v.pt} := fun x hx ↦ by
      by_contra hxv
      have hmem : x ∈ S_ext :=
        Finset.mem_erase.mpr ⟨hxv, hP.extremePoints_finite.mem_toFinset.mpr hx⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty x hmem
    have hP_sub : P ⊆ {v.pt} := by
      calc P = convexHull ℝ (P.extremePoints ℝ) := hP.convexHull_extremePoints
        _ ⊆ convexHull ℝ ({v.pt} : Set (EuclideanSpace ℝ (Fin 3))) := convexHull_mono hsub
        _ = {v.pt} := convexHull_singleton v.pt
    have hP_eq : P = {v.pt} := Subset.antisymm hP_sub (singleton_subset_iff.mpr v.pt_mem_polytope)
    rw [hP_eq, vectorSpan_singleton, finrank_bot] at hP_dim
    omega
  let m_ext : ℝ := S_ext.inf' hS_ne (fun w ↦ ⟪v.pt - w, u_v⟫)
  have hm_pos : 0 < m_ext := by
    rw [Finset.lt_inf'_iff]
    intro w hw
    obtain ⟨hwv, hw_fin⟩ := Finset.mem_erase.mp hw
    have hw_ext : w ∈ P.extremePoints ℝ := hP.extremePoints_finite.mem_toFinset.mp hw_fin
    rw [inner_sub_left]
    linarith [hv_lt w (extremePoints_subset hw_ext) hwv]
  let r : ℝ := (1 / 2) * min ⟪v.pt, u_v⟫ m_ext
  have hr_pos : 0 < r := mul_pos (by norm_num) (lt_min h0_lt_v hm_pos)
  have hr_zero : 2 * r ≤ ⟪v.pt, u_v⟫ := by
    dsimp [r]
    linarith [min_le_left ⟪v.pt, u_v⟫ m_ext]
  have hr_ext : ∀ w ∈ P.extremePoints ℝ, w ≠ v.pt → 2 * r ≤ ⟪v.pt - w, u_v⟫ := by
    intro w hw hwv
    have hwS : w ∈ S_ext :=
      Finset.mem_erase.mpr ⟨hwv, hP.extremePoints_finite.mem_toFinset.mpr hw⟩
    have hle : m_ext ≤ ⟪v.pt - w, u_v⟫ := Finset.inf'_le _ hwS
    dsimp [r]
    linarith [min_le_right ⟪v.pt, u_v⟫ m_ext]
  let H_v : Set (EuclideanSpace ℝ (Fin 3)) := {x | ⟪x - v.pt, u_v⟫ = -r}
  let Q_v : Set (EuclideanSpace ℝ (Fin 3)) := P ∩ H_v
  let π_v (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
    v.pt + (r / ⟪v.pt - x, u_v⟫) • (x - v.pt)
  have hπ_mem : ∀ x ∈ P, 2 * r ≤ ⟪v.pt - x, u_v⟫ → π_v x ∈ Q_v := by
    intro x hx hle
    let t : ℝ := r / ⟪v.pt - x, u_v⟫
    have hdenom_pos : 0 < ⟪v.pt - x, u_v⟫ := by linarith
    have ht_pos : 0 < t := div_pos hr_pos hdenom_pos
    have ht_le : t ≤ 1 / 2 := (div_le_iff₀ hdenom_pos).mpr (by linarith)
    have hcomb : (1 - t) • v.pt + t • x = π_v x := by
      dsimp [π_v, t]
      module
    refine ⟨hcomb ▸ hP.convex v.pt_mem_polytope hx (by linarith) ht_pos.le (sub_add_cancel 1 t), ?_⟩
    change ⟪π_v x - v.pt, u_v⟫ = -r
    dsimp [π_v]
    rw [add_sub_cancel_left, real_inner_smul_left]
    have hsub : ⟪x - v.pt, u_v⟫ = -⟪v.pt - x, u_v⟫ := by
      rw [inner_sub_left, inner_sub_left]
      ring
    rw [hsub]
    have hne : ⟪v.pt - x, u_v⟫ ≠ 0 := hdenom_pos.ne'
    field_simp
  have hQ_v_hull : Q_v = convexHull ℝ ((S_ext.image π_v : Finset _) : Set _) := by
    have hconv_Q : Convex ℝ Q_v := by
      refine hP.convex.inter fun x hx y hy a b ha hb hab ↦ ?_
      change ⟪(a • x + b • y) - v.pt, u_v⟫ = -r
      have hx' : ⟪x - v.pt, u_v⟫ = -r := hx
      have hy' : ⟪y - v.pt, u_v⟫ = -r := hy
      have hvec : (a • x + b • y) - v.pt = a • (x - v.pt) + b • (y - v.pt) := by
        calc (a • x + b • y) - v.pt
            = (a • x + b • y) - (a + b) • v.pt := by rw [hab, one_smul]
          _ = a • (x - v.pt) + b • (y - v.pt) := by module
      rw [hvec, inner_add_left, real_inner_smul_left, real_inner_smul_left, hx', hy']
      nlinarith
    apply Subset.antisymm
    · intro x ⟨hxP, hxH⟩
      have hxH' : ⟪x - v.pt, u_v⟫ = -r := hxH
      let V : Finset (EuclideanSpace ℝ (Fin 3)) := hP.extremePoints_finite.toFinset
      have hx_hull : x ∈ convexHull ℝ (V : Set (EuclideanSpace ℝ (Fin 3))) := by
        simpa [V] using hP.convexHull_extremePoints ▸ hxP
      obtain ⟨c, hc_nn, hc_sum, hc_eq⟩ := Finset.mem_convexHull'.mp hx_hull
      have hvV : v.pt ∈ V := hP.extremePoints_finite.mem_toFinset.mpr (v.pt_mem_extremePoints hP)
      have hV_eq : insert v.pt S_ext = V := Finset.insert_erase hvV
      have hv_not_S : v.pt ∉ S_ext := Finset.notMem_erase v.pt _
      let β : EuclideanSpace ℝ (Fin 3) → ℝ := fun w ↦ c w * (⟪v.pt - w, u_v⟫ / r)
      have hβ_nn : ∀ w ∈ S_ext, 0 ≤ β w := by
        intro w hw
        obtain ⟨hwv, hwV⟩ := Finset.mem_erase.mp hw
        have hw_ext : w ∈ P.extremePoints ℝ := hP.extremePoints_finite.mem_toFinset.mp hwV
        have hle := hr_ext w hw_ext hwv
        exact mul_nonneg (hc_nn w hwV) (div_nonneg (by linarith) hr_pos.le)
      have h_num : ∑ w ∈ S_ext, c w * ⟪v.pt - w, u_v⟫ = r := by
        have hsum_V : ∑ y ∈ V, c y * ⟪v.pt - y, u_v⟫ = r := by
          have h1 : ∑ y ∈ V, c y * ⟪v.pt - y, u_v⟫ =
              ⟪(∑ y ∈ V, c y) • v.pt - ∑ y ∈ V, c y • y, u_v⟫ := by
            rw [inner_sub_left, Finset.sum_smul, sum_inner, sum_inner]
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun y _ ↦ ?_
            rw [real_inner_smul_left, real_inner_smul_left, inner_sub_left]
            ring
          rw [h1, hc_sum, one_smul, hc_eq]
          have hsub : ⟪v.pt - x, u_v⟫ = -⟪x - v.pt, u_v⟫ := by
            rw [inner_sub_left, inner_sub_left]
            ring
          linarith
        rw [← hV_eq, Finset.sum_insert hv_not_S] at hsum_V
        simpa using hsum_V
      have hβ_sum : ∑ w ∈ S_ext, β w = 1 := by
        dsimp [β]
        have hfact : ∑ w ∈ S_ext, c w * (⟪v.pt - w, u_v⟫ / r) =
            (∑ w ∈ S_ext, c w * ⟪v.pt - w, u_v⟫) / r := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl fun w _ ↦ ?_
          ring
        rw [hfact, h_num, div_self hr_pos.ne']
      have hc_sum_split : c v.pt + ∑ w ∈ S_ext, c w = 1 := by
        have h := hc_sum
        rw [← hV_eq, Finset.sum_insert hv_not_S] at h
        exact h
      have h_center : S_ext.centerMass β π_v = x := by
        rw [Finset.centerMass_eq_of_sum_1 _ _ hβ_sum]
        have hterm : ∀ w ∈ S_ext, β w • π_v w = (β w - c w) • v.pt + c w • w := by
          intro w hw
          obtain ⟨hwv, hwV⟩ := Finset.mem_erase.mp hw
          have hw_ext : w ∈ P.extremePoints ℝ := hP.extremePoints_finite.mem_toFinset.mp hwV
          have hle := hr_ext w hw_ext hwv
          have hdenom_ne : ⟪v.pt - w, u_v⟫ ≠ 0 := by linarith
          dsimp [β, π_v]
          rw [smul_add, smul_smul]
          have hmul : c w * (⟪v.pt - w, u_v⟫ / r) * (r / ⟪v.pt - w, u_v⟫) = c w := by
            field_simp
          rw [hmul]
          module
        rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, ← Finset.sum_smul,
          Finset.sum_sub_distrib, hβ_sum]
        have hcv : 1 - ∑ w ∈ S_ext, c w = c v.pt := by linarith
        rw [hcv]
        have hx_split := hc_eq
        rw [← hV_eq, Finset.sum_insert hv_not_S] at hx_split
        exact hx_split
      rw [← h_center]
      simpa [Finset.coe_image] using
        Finset.centerMass_mem_convexHull S_ext hβ_nn (by linarith) (fun w hw ↦
          Set.mem_image_of_mem π_v hw)
    · refine convexHull_min ?_ hconv_Q
      rw [Finset.coe_image]
      rintro z ⟨w, hwS, rfl⟩
      obtain ⟨hwv, hwV⟩ := Finset.mem_erase.mp hwS
      have hw_ext : w ∈ P.extremePoints ℝ := hP.extremePoints_finite.mem_toFinset.mp hwV
      exact hπ_mem w (extremePoints_subset hw_ext) (hr_ext w hw_ext hwv)
  have hQ_v_poly : Convex.IsPolytope Q_v := ⟨S_ext.image π_v, hQ_v_hull.symm⟩
  let _ := fintypeFace₀ hQ_v_poly
  let _ := fintypeFace₁ hQ_v_poly
  let t_P : ℝ := r / ⟪v.pt, u_v⟫
  have ht_P_pos : 0 < t_P := div_pos hr_pos h0_lt_v
  have ht_P_le : t_P ≤ 1 / 2 := (div_le_iff₀ h0_lt_v).mpr (by linarith)
  let p₀ : EuclideanSpace ℝ (Fin 3) := π_v 0
  have hp₀_eq : p₀ = (1 - t_P) • v.pt := by
    dsimp [p₀, π_v, t_P]
    simp only [sub_zero, zero_sub, smul_neg]
    module
  obtain ⟨δ₀, hδ₀_pos, hδ₀_ball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h0)
  have hp₀_ball_P : Metric.ball p₀ (t_P * δ₀) ⊆ P := by
    intro z hz
    let y : EuclideanSpace ℝ (Fin 3) := t_P⁻¹ • (z - (1 - t_P) • v.pt)
    have hy_ball : y ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) δ₀ := by
      rw [Metric.mem_ball, dist_zero_right]
      rw [Metric.mem_ball, dist_eq_norm, hp₀_eq] at hz
      dsimp [y]
      rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht_P_pos).le]
      calc t_P⁻¹ * ‖z - (1 - t_P) • v.pt‖
          < t_P⁻¹ * (t_P * δ₀) := mul_lt_mul_of_pos_left hz (inv_pos.mpr ht_P_pos)
        _ = δ₀ := inv_mul_cancel_left₀ ht_P_pos.ne' δ₀
    have hz_eq : z = (1 - t_P) • v.pt + t_P • y := by
      dsimp [y]
      rw [smul_inv_smul₀ ht_P_pos.ne']
      abel
    rw [hz_eq]
    exact hP.convex v.pt_mem_polytope (hδ₀_ball hy_ball) (by linarith) ht_P_pos.le
      (sub_add_cancel 1 t_P)
  have hp₀_Q : p₀ ∈ Q_v := hπ_mem 0 (interior_subset h0) (by simpa using hr_zero)
  let L_orth : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := (Submodule.span ℝ {u_v})ᗮ
  have hL_orth_dim : Module.finrank ℝ L_orth = 2 := by
    have h := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ {u_v})
    rw [finrank_span_singleton hu_v_ne, finrank_euclideanSpace_fin] at h
    change 1 + Module.finrank ℝ L_orth = 3 at h
    omega
  have hvs_Q_v : vectorSpan ℝ Q_v = L_orth := by
    apply le_antisymm
    · rw [vectorSpan_def, Submodule.span_le]
      rintro z ⟨x, hx, y, hy, rfl⟩
      rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_left]
      have hx' : ⟪x - v.pt, u_v⟫ = -r := hx.2
      have hy' : ⟪y - v.pt, u_v⟫ = -r := hy.2
      calc ⟪x -ᵥ y, u_v⟫
          = ⟪(x - v.pt) - (y - v.pt), u_v⟫ := by congr 1; simp [vsub_eq_sub]
        _ = ⟪x - v.pt, u_v⟫ - ⟪y - v.pt, u_v⟫ := inner_sub_left _ _ _
        _ = 0 := by linarith
    · intro η hη
      have hη_inner : ⟪η, u_v⟫ = 0 :=
        (Submodule.mem_orthogonal_singleton_iff_inner_left (u := u_v)).mp hη
      let scale : ℝ := (t_P * δ₀ / 2) / (‖η‖ + 1)
      have hscale_pos : 0 < scale := div_pos (half_pos (mul_pos ht_P_pos hδ₀_pos)) (by positivity)
      have hpη_Q : p₀ + scale • η ∈ Q_v := by
        refine ⟨hp₀_ball_P ?_, ?_⟩
        · rw [Metric.mem_ball, dist_self_add_left, norm_smul, Real.norm_of_nonneg hscale_pos.le]
          dsimp [scale]
          have hlt : ‖η‖ < ‖η‖ + 1 := lt_add_one _
          calc (t_P * δ₀ / 2) / (‖η‖ + 1) * ‖η‖
              = (t_P * δ₀ / 2) * (‖η‖ / (‖η‖ + 1)) := by ring
            _ < (t_P * δ₀ / 2) * 1 :=
              mul_lt_mul_of_pos_left ((div_lt_one (by positivity)).mpr hlt)
                (half_pos (mul_pos ht_P_pos hδ₀_pos))
            _ < t_P * δ₀ := by linarith [mul_pos ht_P_pos hδ₀_pos]
        · change ⟪(p₀ + scale • η) - v.pt, u_v⟫ = -r
          have hp₀H : ⟪p₀ - v.pt, u_v⟫ = -r := hp₀_Q.2
          have hadd : (p₀ + scale • η) - v.pt = (p₀ - v.pt) + scale • η := by abel
          rw [hadd, inner_add_left, hp₀H, real_inner_smul_left, hη_inner, mul_zero, add_zero]
      have hsub_mem : scale • η ∈ vectorSpan ℝ Q_v := by
        simpa using vsub_mem_vectorSpan ℝ hpη_Q hp₀_Q
      simpa [inv_smul_smul₀ hscale_pos.ne'] using (vectorSpan ℝ Q_v).smul_mem scale⁻¹ hsub_mem
  have hQ_v_dim : Module.finrank ℝ (vectorSpan ℝ Q_v) = 2 := by rw [hvs_Q_v, hL_orth_dim]
  have hp₀_int_Q : p₀ ∈ intrinsicInterior ℝ Q_v := by
    rw [TauCeti.mem_intrinsicInterior_iff_eventually (𝕜 := ℝ)]
    refine ⟨subset_affineSpan ℝ Q_v hp₀_Q, Metric.mem_nhds_iff.mpr ⟨t_P * δ₀,
      mul_pos ht_P_pos hδ₀_pos, fun z hz_ball hz_aff ↦ ⟨hp₀_ball_P hz_ball, ?_⟩⟩⟩
    change ⟪z - v.pt, u_v⟫ = -r
    have hsub : z - p₀ ∈ vectorSpan ℝ Q_v :=
      vsub_mem_vectorSpan_of_mem_affineSpan_of_mem_affineSpan hz_aff (subset_affineSpan ℝ Q_v hp₀_Q)
    rw [hvs_Q_v, Submodule.mem_orthogonal_singleton_iff_inner_left] at hsub
    have hp₀H : ⟪p₀ - v.pt, u_v⟫ = -r := hp₀_Q.2
    have hadd : z - v.pt = (z - p₀) + (p₀ - v.pt) := by abel
    rw [hadd, inner_add_left, hsub, hp₀H, zero_add]
  -- Bijection between edges of `P` at `v` and vertices of `Q_v`
  have h_edge_slice : ∀ e : Face₁ P, v.1 ⊆ e.1 →
      ∃ u : Face₀ P, u ≠ v ∧ e.1 = convexHull ℝ {v.pt, u.pt} ∧ e.1 ∩ H_v = {π_v u.pt} := by
    intro e hve
    obtain ⟨a, b, hab, he_hull, h_only_ab⟩ := e.exists_endpoints hP
    have hv_ab : v = a ∨ v = b := (h_only_ab v).mp hve
    have h_for_u : ∀ u : Face₀ P, u ≠ v → e.1 = convexHull ℝ {v.pt, u.pt} →
        e.1 ∩ H_v = {π_v u.pt} := by
      intro u huv heu
      have hu_le := hr_ext u.pt (u.pt_mem_extremePoints hP) (Face₀.pt_injective.ne huv)
      have hπu_Q : π_v u.pt ∈ Q_v := hπ_mem u.pt u.pt_mem_polytope hu_le
      have hπu_e : π_v u.pt ∈ e.1 := by
        let t : ℝ := r / ⟪v.pt - u.pt, u_v⟫
        have hdenom_pos : 0 < ⟪v.pt - u.pt, u_v⟫ := by linarith
        have ht_pos : 0 < t := div_pos hr_pos hdenom_pos
        have ht_le : t ≤ 1 / 2 := (div_le_iff₀ hdenom_pos).mpr (by linarith)
        have hcomb : (1 - t) • v.pt + t • u.pt = π_v u.pt := by
          dsimp [π_v, t]
          module
        rw [← hcomb]
        exact (e.2.1.convex hP.convex) ((Face₀.singleton_sub_iff v).mp hve)
          (heu ▸ subset_convexHull ℝ _ (mem_insert_of_mem v.pt (mem_singleton u.pt)))
          (by linarith) ht_pos.le (sub_add_cancel 1 t)
      apply Subset.antisymm
      · intro x ⟨hx_e, hxH⟩
        have hxH' : ⟪x - v.pt, u_v⟫ = -r := hxH
        have hpair : ({v.pt, u.pt} : Set (EuclideanSpace ℝ (Fin 3))) =
            ↑({v.pt, u.pt} : Finset (EuclideanSpace ℝ (Fin 3))) := by simp
        have hx_mem : x ∈ convexHull ℝ (({v.pt, u.pt} : Finset _) : Set _) :=
          hpair ▸ heu ▸ hx_e
        obtain ⟨w, hw_nn, hw_sum, hw_eq⟩ := Finset.mem_convexHull'.mp hx_mem
        have hvu_pt : v.pt ≠ u.pt := (Face₀.pt_injective.ne huv).symm
        rw [Finset.sum_pair hvu_pt] at hw_sum hw_eq
        have hsub : x - v.pt = w u.pt • (u.pt - v.pt) := by
          calc x - v.pt
              = (w v.pt • v.pt + w u.pt • u.pt) - (w v.pt + w u.pt) • v.pt := by
                rw [hw_eq, hw_sum, one_smul]
            _ = w u.pt • (u.pt - v.pt) := by module
        have hinner : ⟪x - v.pt, u_v⟫ = w u.pt * (-⟪v.pt - u.pt, u_v⟫) := by
          rw [hsub, real_inner_smul_left, inner_sub_left, inner_sub_left]
          ring
        have hdenom_pos : 0 < ⟪v.pt - u.pt, u_v⟫ := by linarith
        have hwu : w u.pt = r / ⟪v.pt - u.pt, u_v⟫ := by
          have h1 : w u.pt * ⟪v.pt - u.pt, u_v⟫ = r := by linarith
          exact eq_div_of_mul_eq hdenom_pos.ne' h1
        rw [mem_singleton_iff]
        dsimp [π_v]
        rw [← hwu, ← hsub]
        abel
      · exact singleton_subset_iff.mpr ⟨hπu_e, hπu_Q.2⟩
    rcases hv_ab with rfl | rfl
    · exact ⟨b, hab.symm, he_hull, h_for_u b hab.symm he_hull⟩
    · have he_hull' : e.1 = convexHull ℝ {v.pt, a.pt} := by rw [he_hull, Set.pair_comm]
      exact ⟨a, hab, he_hull', h_for_u a hab he_hull'⟩
  have h_pt_to_edge : ∀ q : Face₀ Q_v,
      ∃ e : Face₁ P, v.1 ⊆ e.1 ∧ e.1 = Convex.minimalFace P q.pt ∧ e.1 ∩ H_v = q.1 := by
    intro q
    have hq_ext : q.pt ∈ Q_v.extremePoints ℝ := q.pt_mem_extremePoints hQ_v_poly
    have hq_hull_ext :
        q.pt ∈ (convexHull ℝ ((S_ext.image π_v : Finset _) : Set _)).extremePoints ℝ :=
      hQ_v_hull ▸ hq_ext
    have hq_img := extremePoints_convexHull_subset hq_hull_ext
    rw [Finset.coe_image, Set.mem_image] at hq_img
    obtain ⟨w, hwS, hqw⟩ := hq_img
    obtain ⟨hwv, hwV⟩ := Finset.mem_erase.mp hwS
    have hw_ext : w ∈ P.extremePoints ℝ := hP.extremePoints_finite.mem_toFinset.mp hwV
    have hqQ : q.pt ∈ Q_v := q.pt_mem_polytope
    have hqP : q.pt ∈ P := hqQ.1
    let M : Set (EuclideanSpace ℝ (Fin 3)) := Convex.minimalFace P q.pt
    have hM_face : Convex.IsFace P M := Convex.isFace_minimalFace hP hqP
    have hqM : q.pt ∈ M := Convex.mem_minimalFace P q.pt
    let t : ℝ := r / ⟪v.pt - w, u_v⟫
    have hle_w := hr_ext w hw_ext hwv
    have hdenom_pos : 0 < ⟪v.pt - w, u_v⟫ := by linarith
    have ht_pos : 0 < t := div_pos hr_pos hdenom_pos
    have ht_le : t ≤ 1 / 2 := (div_le_iff₀ hdenom_pos).mpr (by linarith)
    have hq_comb : (1 - t) • v.pt + t • w = q.pt := by
      rw [← hqw]
      dsimp [π_v, t]
      module
    have hvM : v.pt ∈ M :=
      hM_face.mem_left_of_open_combo v.pt_mem_polytope (extremePoints_subset hw_ext)
        ⟨ht_pos, by linarith⟩ (hq_comb ▸ hqM)
    have hwM : w ∈ M :=
      hM_face.mem_right_of_open_combo v.pt_mem_polytope (extremePoints_subset hw_ext)
        ⟨ht_pos, by linarith⟩ (hq_comb ▸ hqM)
    have hM_ge : 1 ≤ Module.finrank ℝ (vectorSpan ℝ M) := by
      have hsub : w - v.pt ∈ vectorSpan ℝ M := vsub_mem_vectorSpan ℝ hwM hvM
      exact Module.finrank_pos_iff.mpr
        ⟨⟨⟨w - v.pt, hsub⟩, 0, Subtype.coe_ne_coe.mp (sub_ne_zero.mpr hwv)⟩⟩
    have hM_lt : Module.finrank ℝ (vectorSpan ℝ M) < 3 := by
      have hlt : Module.finrank ℝ (vectorSpan ℝ M) < Module.finrank ℝ (vectorSpan ℝ P) := by
        refine Convex.affineDim_lt_of_isFace_ne hP.convex hM_face ⟨q.pt, hqM⟩ fun hMP ↦ ?_
        have hq_int_P : q.pt ∈ interior P := by
          have h :=
            (Convex.eq_minimalFace_iff_mem_intrinsicInterior hP (Convex.isFace_self P) hqP).mp
              hMP.symm
          obtain ⟨-, hev⟩ := (TauCeti.mem_intrinsicInterior_iff_eventually (𝕜 := ℝ)).mp h
          have hvs_top : vectorSpan ℝ P = ⊤ :=
            Submodule.eq_top_of_finrank_eq (by rw [hP_dim, finrank_euclideanSpace_fin])
          have hmem_aff : ∀ z : EuclideanSpace ℝ (Fin 3), z ∈ affineSpan ℝ P := fun z ↦ by
            have hz_dir : z ∈ (affineSpan ℝ P).direction := by
              rw [direction_affineSpan, hvs_top]
              exact Submodule.mem_top
            simpa [vadd_eq_add] using
              AffineSubspace.vadd_mem_of_mem_direction hz_dir
                (subset_affineSpan ℝ P (interior_subset h0))
          exact mem_interior_iff_mem_nhds.mpr (hev.mono fun z hz ↦ hz (hmem_aff z))
        obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
          Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hq_int_P)
        have hL_pos : 0 < Module.finrank ℝ L_orth := by omega
        have hnt : Nontrivial L_orth := Module.finrank_pos_iff.mp hL_pos
        obtain ⟨η₀, hη₀⟩ := exists_ne (0 : L_orth)
        let η : EuclideanSpace ℝ (Fin 3) := ((δ / 2) / ‖(η₀ : EuclideanSpace ℝ (Fin 3))‖) • (η₀ : _)
        have hη_norm : ‖η‖ = δ / 2 := by
          dsimp [η]
          rw [norm_smul, Real.norm_of_nonneg (div_nonneg (half_pos hδ_pos).le (norm_nonneg _)),
            div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (Subtype.coe_ne_coe.mpr hη₀))]
        have hη_ne : η ≠ 0 := norm_ne_zero_iff.mp (by linarith)
        have hη_orth : ⟪η, u_v⟫ = 0 :=
          (Submodule.mem_orthogonal_singleton_iff_inner_left (u := u_v)).mp
            (L_orth.smul_mem _ η₀.2)
        have hqH : ⟪q.pt - v.pt, u_v⟫ = -r := hqQ.2
        have hp_Q : q.pt + η ∈ Q_v := by
          refine ⟨hδ_ball (by
            rw [Metric.mem_ball, dist_self_add_left, hη_norm]
            exact half_lt_self hδ_pos), ?_⟩
          change ⟪(q.pt + η) - v.pt, u_v⟫ = -r
          rw [show (q.pt + η) - v.pt = (q.pt - v.pt) + η by abel, inner_add_left, hqH, hη_orth,
            add_zero]
        have hm_Q : q.pt - η ∈ Q_v := by
          refine ⟨hδ_ball (by
            rw [Metric.mem_ball, dist_eq_norm, show (q.pt - η) - q.pt = -η by abel, norm_neg,
              hη_norm]
            exact half_lt_self hδ_pos), ?_⟩
          change ⟪(q.pt - η) - v.pt, u_v⟫ = -r
          rw [show (q.pt - η) - v.pt = (q.pt - v.pt) - η by abel, inner_sub_left, hqH, hη_orth,
            sub_zero]
        exact false_of_mem_extremePoints_midpoint hq_ext hp_Q hm_Q hη_ne
      rwa [hP_dim] at hlt
    have hM_ne_2 : Module.finrank ℝ (vectorSpan ℝ M) ≠ 2 := by
      intro hM_dim2
      have hq_int_M : q.pt ∈ intrinsicInterior ℝ M :=
        Convex.mem_intrinsicInterior_minimalFace hP hqP
      obtain ⟨-, hev⟩ := (TauCeti.mem_intrinsicInterior_iff_eventually (𝕜 := ℝ)).mp hq_int_M
      obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.mp hev
      let WM : Submodule ℝ (EuclideanSpace ℝ (Fin 3)) := vectorSpan ℝ M
      have hWM_not_sub : ¬ (WM ≤ L_orth) := by
        intro hsub
        have hmem : q.pt - v.pt ∈ WM := vsub_mem_vectorSpan ℝ hqM hvM
        have h0' := (Submodule.mem_orthogonal_singleton_iff_inner_left (u := u_v)).mp (hsub hmem)
        have hqH : ⟪q.pt - v.pt, u_v⟫ = -r := hqQ.2
        linarith
      have hsup_dim :
          Module.finrank ℝ (WM ⊔ L_orth : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) = 3 := by
        have hlt : Module.finrank ℝ L_orth <
            Module.finrank ℝ (WM ⊔ L_orth : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) :=
          Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne le_sup_right fun h ↦
            hWM_not_sub (le_sup_left.trans h.symm.le))
        have hle3 : Module.finrank ℝ (WM ⊔ L_orth : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) ≤ 3 :=
          (Submodule.finrank_le _).trans (by rw [finrank_euclideanSpace_fin])
        omega
      have hinf_eq := Submodule.finrank_sup_add_finrank_inf_eq WM L_orth
      have hWM_dim2 : Module.finrank ℝ WM = 2 := hM_dim2
      rw [hsup_dim, hWM_dim2, hL_orth_dim] at hinf_eq
      have hinf_pos :
          0 < Module.finrank ℝ (WM ⊓ L_orth : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) := by
        omega
      have hnt : Nontrivial (WM ⊓ L_orth : Submodule ℝ (EuclideanSpace ℝ (Fin 3))) :=
        Module.finrank_pos_iff.mp hinf_pos
      obtain ⟨η₀, hη₀⟩ := exists_ne (0 : (WM ⊓ L_orth : Submodule ℝ (EuclideanSpace ℝ (Fin 3))))
      let η : EuclideanSpace ℝ (Fin 3) :=
        ((δ / 2) / ‖(η₀ : EuclideanSpace ℝ (Fin 3))‖) • (η₀ : _)
      have hη_norm : ‖η‖ = δ / 2 := by
        dsimp [η]
        rw [norm_smul, Real.norm_of_nonneg (div_nonneg (half_pos hδ_pos).le (norm_nonneg _)),
          div_mul_cancel₀ _ (norm_ne_zero_iff.mpr (Subtype.coe_ne_coe.mpr hη₀))]
      have hη_ne : η ≠ 0 := norm_ne_zero_iff.mp (by linarith)
      have hη_WM : η ∈ WM := WM.smul_mem _ η₀.2.1
      have hη_orth : ⟪η, u_v⟫ = 0 :=
        (Submodule.mem_orthogonal_singleton_iff_inner_left (u := u_v)).mp
          (L_orth.smul_mem _ η₀.2.2)
      have haff_M : ∀ x ∈ WM, q.pt + x ∈ affineSpan ℝ M := fun x hx ↦ by
        simpa [vadd_eq_add, add_comm] using
          AffineSubspace.vadd_mem_of_mem_direction (direction_affineSpan ℝ M ▸ hx)
            (subset_affineSpan ℝ M hqM)
      have hqH : ⟪q.pt - v.pt, u_v⟫ = -r := hqQ.2
      have hp_Q : q.pt + η ∈ Q_v := by
        refine ⟨hM_face.subset (hδ_ball
          (by rw [Metric.mem_ball, dist_self_add_left, hη_norm]; exact half_lt_self hδ_pos)
          (haff_M η hη_WM)), ?_⟩
        change ⟪(q.pt + η) - v.pt, u_v⟫ = -r
        rw [show (q.pt + η) - v.pt = (q.pt - v.pt) + η by abel, inner_add_left, hqH, hη_orth,
          add_zero]
      have hm_Q : q.pt - η ∈ Q_v := by
        refine ⟨hM_face.subset (hδ_ball
          (by rw [Metric.mem_ball, dist_eq_norm, show (q.pt - η) - q.pt = -η by abel, norm_neg,
            hη_norm]; exact half_lt_self hδ_pos)
          (by simpa [sub_eq_add_neg] using haff_M (-η) (WM.neg_mem hη_WM))), ?_⟩
        change ⟪(q.pt - η) - v.pt, u_v⟫ = -r
        rw [show (q.pt - η) - v.pt = (q.pt - v.pt) - η by abel, inner_sub_left, hqH, hη_orth,
          sub_zero]
      exact false_of_mem_extremePoints_midpoint hq_ext hp_Q hm_Q hη_ne
    have hM_dim1 : Module.finrank ℝ (vectorSpan ℝ M) = 1 := by omega
    let e : Face₁ P := ⟨M, hM_face, ⟨q.pt, hqM⟩, hM_dim1⟩
    have hve : v.1 ⊆ e.1 := (Face₀.singleton_sub_iff v).mpr hvM
    obtain ⟨u, huv, heu, he_slice⟩ := h_edge_slice e hve
    have hq_slice : q.pt ∈ e.1 ∩ H_v := ⟨hqM, hqQ.2⟩
    rw [he_slice, mem_singleton_iff] at hq_slice
    have h_eq : e.1 ∩ H_v = q.1 := by
      rw [he_slice, ← hq_slice]
      exact (face₀_eq_singleton q).symm
    exact ⟨e, hve, rfl, h_eq⟩
  -- Construct `edgeAtVertexEquiv`
  have h_edge_fwd : ∀ e : {e : Face₁ P // v.1 ⊆ e.1},
      Convex.IsFace Q_v (e.1.1 ∩ H_v) ∧ (e.1.1 ∩ H_v).Nonempty ∧
        Module.finrank ℝ (vectorSpan ℝ (e.1.1 ∩ H_v)) = 0 := by
    rintro ⟨e, hve⟩
    obtain ⟨u, huv, heu, he_slice⟩ := h_edge_slice e hve
    have hu_le := hr_ext u.pt (u.pt_mem_extremePoints hP) (Face₀.pt_injective.ne huv)
    have hπu_Q : π_v u.pt ∈ Q_v := hπ_mem u.pt u.pt_mem_polytope hu_le
    refine ⟨isFace_inter_set e.2.1, ⟨π_v u.pt, by rw [he_slice]; exact mem_singleton _⟩, ?_⟩
    rw [he_slice]
    simp
  let edgeFwd : {e : Face₁ P // v.1 ⊆ e.1} → Face₀ Q_v := fun e ↦
    ⟨e.1.1 ∩ H_v, h_edge_fwd e⟩
  let edgeBwd : Face₀ Q_v → {e : Face₁ P // v.1 ⊆ e.1} := fun q ↦
    ⟨(h_pt_to_edge q).choose, (h_pt_to_edge q).choose_spec.1⟩
  have h_edge_left : Function.LeftInverse edgeBwd edgeFwd := by
    rintro ⟨e, hve⟩
    apply Subtype.ext
    apply Subtype.ext
    let q : Face₀ Q_v := edgeFwd ⟨e, hve⟩
    have hspec := (h_pt_to_edge q).choose_spec
    have hq_in_e : q.pt ∈ e.1 := by
      have hq1 : q.pt ∈ q.1 := q.pt_mem
      have hq2 : q.1 = e.1 ∩ H_v := rfl
      rw [hq2] at hq1
      exact hq1.1
    have hmin_sub : (h_pt_to_edge q).choose.1 ⊆ e.1 :=
      hspec.2.1.symm ▸ Convex.minimalFace_subset e.2.1 hq_in_e
    have h_not_ne : (h_pt_to_edge q).choose.1 = e.1 := by
      by_contra hne
      have hlt : Module.finrank ℝ (vectorSpan ℝ (h_pt_to_edge q).choose.1) <
          Module.finrank ℝ (vectorSpan ℝ e.1) :=
        Convex.affineDim_lt_of_isFace_ne (hP.of_isFace e.2.1).convex
          ((h_pt_to_edge q).choose.2.1.mono e.2.1.subset hmin_sub)
          (h_pt_to_edge q).choose.2.2.1 hne
      rw [(h_pt_to_edge q).choose.2.2.2, e.2.2.2] at hlt
      omega
    exact h_not_ne
  have h_edge_right : Function.RightInverse edgeBwd edgeFwd := by
    intro q
    apply Subtype.ext
    exact (h_pt_to_edge q).choose_spec.2.2
  let edgeEquiv : {e : Face₁ P // v.1 ⊆ e.1} ≃ Face₀ Q_v :=
    ⟨edgeFwd, edgeBwd, h_edge_left, h_edge_right⟩
  -- Construct `facetAtVertexEquiv`
  have h_facet_fwd : ∀ F : {F : Face₂ P // v.1 ⊆ F.1},
      Convex.IsFace Q_v (F.1.1 ∩ H_v) ∧ (F.1.1 ∩ H_v).Nonempty ∧
        Module.finrank ℝ (vectorSpan ℝ (F.1.1 ∩ H_v)) = 1 := by
    rintro ⟨F, hvF⟩
    obtain ⟨cF, hcF⟩ := F.2.nonempty.intrinsicInterior (F.2.isFace.convex hP.convex)
    obtain ⟨e₁, e₂, he12, hve₁, he₁F, hve₂, he₂F, -, u₁, u₂, hu₁v, hu₂v, he₁_hull, he₂_hull, -⟩ :=
      F.exists_unique_two_edges_and_cone hP h0 v hvF hcF
    let q₁ : Face₀ Q_v := edgeEquiv ⟨e₁, hve₁⟩
    let q₂ : Face₀ Q_v := edgeEquiv ⟨e₂, hve₂⟩
    have hq12 : q₁ ≠ q₂ := edgeEquiv.injective.ne (fun h ↦ he12 (congrArg Subtype.val h))
    have hq₁_mem : q₁.pt ∈ F.1 ∩ H_v :=
      ⟨he₁F (q₁.pt_mem : q₁.pt ∈ e₁.1 ∩ H_v).1, (q₁.pt_mem : q₁.pt ∈ e₁.1 ∩ H_v).2⟩
    have hq₂_mem : q₂.pt ∈ F.1 ∩ H_v :=
      ⟨he₂F (q₂.pt_mem : q₂.pt ∈ e₂.1 ∩ H_v).1, (q₂.pt_mem : q₂.pt ∈ e₂.1 ∩ H_v).2⟩
    have h_ge1 : 1 ≤ Module.finrank ℝ (vectorSpan ℝ (F.1 ∩ H_v)) := by
      have hsub : q₁.pt - q₂.pt ∈ vectorSpan ℝ (F.1 ∩ H_v) :=
        vsub_mem_vectorSpan ℝ hq₁_mem hq₂_mem
      exact Module.finrank_pos_iff.mpr
        ⟨⟨⟨q₁.pt - q₂.pt, hsub⟩, 0,
          Subtype.coe_ne_coe.mp (sub_ne_zero.mpr (Face₀.pt_injective.ne hq12))⟩⟩
    have h_ne_Q : F.1 ∩ H_v ≠ Q_v := by
      intro hFQ
      have hp₀_F : p₀ ∈ F.1 := (hFQ ▸ hp₀_Q).1
      have hp₀_int_P : p₀ ∈ intrinsicInterior ℝ P :=
        interior_subset_intrinsicInterior (mem_interior_iff_mem_nhds.mpr
          (Metric.mem_nhds_iff.mpr ⟨t_P * δ₀, mul_pos ht_P_pos hδ₀_pos, hp₀_ball_P⟩))
      have hFP : F.1 = P := F.2.isFace.eq_of_mem_intrinsicInterior hp₀_F hp₀_int_P
      exact F.2.ne hFP
    have h_lt2 : Module.finrank ℝ (vectorSpan ℝ (F.1 ∩ H_v)) < 2 := by
      have hlt := Convex.affineDim_lt_of_isFace_ne hQ_v_poly.convex (isFace_inter_set F.2.isFace)
        ⟨q₁.pt, hq₁_mem⟩ h_ne_Q
      have hlt' : Module.finrank ℝ (vectorSpan ℝ (F.1 ∩ H_v)) <
          Module.finrank ℝ (vectorSpan ℝ Q_v) := by
        simpa only [Convex.affineDim_def] using hlt
      omega
    exact ⟨isFace_inter_set F.2.isFace, ⟨q₁.pt, hq₁_mem⟩,
      Nat.le_antisymm (Nat.lt_succ_iff.mp h_lt2) h_ge1⟩
  let facetFwd : {F : Face₂ P // v.1 ⊆ F.1} → Face₁ Q_v := fun F ↦
    ⟨F.1.1 ∩ H_v, h_facet_fwd F⟩
  have h_facet_inj : Function.Injective facetFwd := by
    rintro ⟨F₁, hvF₁⟩ ⟨F₂, hvF₂⟩ hF_eq
    have hset_eq : F₁.1 ∩ H_v = F₂.1 ∩ H_v := congrArg Subtype.val hF_eq
    obtain ⟨cF₁, hcF₁⟩ := F₁.2.nonempty.intrinsicInterior (F₁.2.isFace.convex hP.convex)
    obtain ⟨e₁, e₂, he12, hve₁, he₁F₁, hve₂, he₂F₁, -⟩ :=
      F₁.exists_unique_two_edges_and_cone hP h0 v hvF₁ hcF₁
    let q₁ : Face₀ Q_v := edgeEquiv ⟨e₁, hve₁⟩
    let q₂ : Face₀ Q_v := edgeEquiv ⟨e₂, hve₂⟩
    have hq12 : q₁ ≠ q₂ := edgeEquiv.injective.ne (fun h ↦ he12 (congrArg Subtype.val h))
    have hq₁_e : q₁.pt ∈ e₁.1 ∩ H_v := q₁.pt_mem
    have hq₂_e : q₂.pt ∈ e₂.1 ∩ H_v := q₂.pt_mem
    have hq₁_mem_F₁ : q₁.pt ∈ F₁.1 ∩ H_v := ⟨he₁F₁ hq₁_e.1, hq₁_e.2⟩
    have hq₂_mem_F₁ : q₂.pt ∈ F₁.1 ∩ H_v := ⟨he₂F₁ hq₂_e.1, hq₂_e.2⟩
    have hq₁_F₂ : q₁.pt ∈ F₂.1 :=
      (by rw [← hset_eq]; exact hq₁_mem_F₁ : q₁.pt ∈ F₂.1 ∩ H_v).1
    have hq₂_F₂ : q₂.pt ∈ F₂.1 :=
      (by rw [← hset_eq]; exact hq₂_mem_F₁ : q₂.pt ∈ F₂.1 ∩ H_v).1
    have hq₁_F₁ : q₁.pt ∈ F₁.1 := he₁F₁ hq₁_e.1
    have hq₂_F₁ : q₂.pt ∈ F₁.1 := he₂F₁ hq₂_e.1
    have hvF₁_pt : v.pt ∈ F₁.1 := (Face₀.singleton_sub_iff v).mp hvF₁
    have hvF₂_pt : v.pt ∈ F₂.1 := (Face₀.singleton_sub_iff v).mp hvF₂
    have hlin_ind : LinearIndependent ℝ ![q₁.pt - v.pt, q₂.pt - v.pt] := by
      rw [Fintype.linearIndependent_iff]
      intro g hg
      have h0' : ⟪g 0 • (q₁.pt - v.pt) + g 1 • (q₂.pt - v.pt), u_v⟫ = 0 := by
        have hg' : g 0 • (q₁.pt - v.pt) + g 1 • (q₂.pt - v.pt) = 0 := by
          simpa [Fin.sum_univ_two] using hg
        rw [hg', inner_zero_left]
      have hq₁H : ⟪q₁.pt - v.pt, u_v⟫ = -r := q₁.pt_mem_polytope.2
      have hq₂H : ⟪q₂.pt - v.pt, u_v⟫ = -r := q₂.pt_mem_polytope.2
      rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, hq₁H, hq₂H] at h0'
      have hg_sum : g 0 + g 1 = 0 := by nlinarith
      have hg1 : g 1 = -g 0 := by linarith
      have hg' : g 0 • (q₁.pt - q₂.pt) = 0 := by
        have h1 : g 0 • (q₁.pt - v.pt) + g 1 • (q₂.pt - v.pt) = 0 := by
          simpa [Fin.sum_univ_two] using hg
        rw [hg1] at h1
        have h2 : g 0 • (q₁.pt - v.pt) + (-g 0) • (q₂.pt - v.pt) = g 0 • (q₁.pt - q₂.pt) := by
          module
        rwa [h2] at h1
      rcases smul_eq_zero.mp hg' with hg0 | hqdiff
      · intro i
        fin_cases i
        · exact hg0
        · simp [hg1, hg0]
      · exfalso
        exact hq12 (Face₀.pt_injective (sub_eq_zero.mp hqdiff))
    have h_inter_ge2 : 2 ≤ Module.finrank ℝ (vectorSpan ℝ (F₁.1 ∩ F₂.1)) := by
      have hsub : Submodule.span ℝ (Set.range ![q₁.pt - v.pt, q₂.pt - v.pt]) ≤
          vectorSpan ℝ (F₁.1 ∩ F₂.1) := by
        rw [Submodule.span_le]
        rintro z ⟨i, rfl⟩
        fin_cases i
        · exact vsub_mem_vectorSpan ℝ ⟨hq₁_F₁, hq₁_F₂⟩ ⟨hvF₁_pt, hvF₂_pt⟩
        · exact vsub_mem_vectorSpan ℝ ⟨hq₂_F₁, hq₂_F₂⟩ ⟨hvF₁_pt, hvF₂_pt⟩
      have hfr :
          Module.finrank ℝ (Submodule.span ℝ (Set.range ![q₁.pt - v.pt, q₂.pt - v.pt])) = 2 := by
        rw [finrank_span_eq_card hlin_ind, Fintype.card_fin]
      exact hfr ▸ Submodule.finrank_mono hsub
    have h_inter_face₁ : Convex.IsFace F₁.1 (F₁.1 ∩ F₂.1) :=
      (F₁.2.isFace.inter F₂.2.isFace).mono F₁.2.isFace.subset inter_subset_left
    have h_inter_eq₁ : F₁.1 ∩ F₂.1 = F₁.1 := by
      by_contra hne
      have hlt := Convex.affineDim_lt_of_isFace_ne (hP.of_isFace F₁.2.isFace).convex
        h_inter_face₁ ⟨v.pt, hvF₁_pt, hvF₂_pt⟩ hne
      rw [Convex.affineDim_def, Convex.affineDim_def] at hlt
      have hdim1 : Module.finrank ℝ (vectorSpan ℝ F₁.1) = 2 :=
        ((isFacet_iff_finrank_two h0).mp F₁.2).2.2
      omega
    have hF₁_sub_F₂ : F₁.1 ⊆ F₂.1 := h_inter_eq₁ ▸ inter_subset_right
    have hF_eq12 : F₁.1 = F₂.1 := by
      by_contra hne
      have hlt := Convex.affineDim_lt_of_isFace_ne (hP.of_isFace F₂.2.isFace).convex
        (F₁.2.isFace.mono F₂.2.isFace.subset hF₁_sub_F₂) F₁.2.nonempty hne
      rw [Convex.affineDim_def, Convex.affineDim_def] at hlt
      have hdim1 : Module.finrank ℝ (vectorSpan ℝ F₁.1) = 2 :=
        ((isFacet_iff_finrank_two h0).mp F₁.2).2.2
      have hdim2 : Module.finrank ℝ (vectorSpan ℝ F₂.1) = 2 :=
        ((isFacet_iff_finrank_two h0).mp F₂.2).2.2
      omega
    exact Subtype.ext (Subtype.ext hF_eq12)
  have h_facet_surj : Function.Surjective facetFwd := by
    intro s
    obtain ⟨q, _, -, -, hqs_only⟩ := s.exists_endpoints hQ_v_poly
    have hqs : q.1 ⊆ s.1 := (hqs_only q).mpr (Or.inl rfl)
    obtain ⟨⟨e, hve⟩, hq_eq⟩ := edgeEquiv.surjective q
    have hqe : q.1 = e.1 ∩ H_v := congrArg (fun x : Face₀ Q_v ↦ x.1) hq_eq.symm
    obtain ⟨F₁, F₂, hF12, heF_only⟩ := e.exists_facets hP h0
    have heF₁ : e.1 ⊆ F₁.1 := (heF_only F₁).mpr (Or.inl rfl)
    have heF₂ : e.1 ⊆ F₂.1 := (heF_only F₂).mpr (Or.inr rfl)
    have hvF₁ : v.1 ⊆ F₁.1 := hve.trans heF₁
    have hvF₂ : v.1 ⊆ F₂.1 := hve.trans heF₂
    let s₁ : Face₁ Q_v := facetFwd ⟨F₁, hvF₁⟩
    let s₂ : Face₁ Q_v := facetFwd ⟨F₂, hvF₂⟩
    have hs12 : s₁ ≠ s₂ := h_facet_inj.ne (fun h ↦ hF12 (congrArg Subtype.val h))
    have hqs₁ : q.1 ⊆ s₁.1 := by
      rw [hqe]
      exact inter_subset_inter_left H_v heF₁
    have hqs₂ : q.1 ⊆ s₂.1 := by
      rw [hqe]
      exact inter_subset_inter_left H_v heF₂
    obtain ⟨t₁, t₂, ht12, hqt₁, hqt₂, huniq, -⟩ :=
      exists_unique_two_edges_and_cone_of_dim_two hQ_v_poly hQ_v_dim q hp₀_int_Q
    have hs₁_cases := huniq s₁ hqs₁
    have hs₂_cases := huniq s₂ hqs₂
    have hs_cases := huniq s hqs
    rcases hs_cases with rfl | rfl
    · rcases hs₁_cases with rfl | rfl
      · exact ⟨⟨F₁, hvF₁⟩, rfl⟩
      · rcases hs₂_cases with rfl | h2
        · exact ⟨⟨F₂, hvF₂⟩, rfl⟩
        · exact False.elim (hs12 h2.symm)
    · rcases hs₁_cases with rfl | rfl
      · rcases hs₂_cases with h2 | rfl
        · exact False.elim (hs12 h2.symm)
        · exact ⟨⟨F₂, hvF₂⟩, rfl⟩
      · exact ⟨⟨F₁, hvF₁⟩, rfl⟩
  let facetEquiv : {F : Face₂ P // v.1 ⊆ F.1} ≃ Face₁ Q_v :=
    Equiv.ofBijective facetFwd ⟨h_facet_inj, h_facet_surj⟩
  have h_edge_min : ∀ e : {e : Face₁ P // v.1 ⊆ e.1},
      e.1.1 = Convex.minimalFace P (edgeEquiv e).pt := by
    rintro ⟨e, hve⟩
    have h1 : (h_pt_to_edge (edgeEquiv ⟨e, hve⟩)).choose.1 =
        Convex.minimalFace P (edgeEquiv ⟨e, hve⟩).pt :=
      (h_pt_to_edge (edgeEquiv ⟨e, hve⟩)).choose_spec.2.1
    have h2 : (edgeBwd (edgeFwd ⟨e, hve⟩)).1.1 = e.1 :=
      congrArg (fun x : {e : Face₁ P // v.1 ⊆ e.1} ↦ x.1.1) (edgeEquiv.left_inv ⟨e, hve⟩)
    exact h2.symm.trans h1
  exact vertex_sweep_count_of_slice hP h0 ℓ hℓ v_min v_max hv_min hv_max v u_v r hr_pos
    hr_ext H_v Q_v rfl hπ_mem hQ_v_poly hQ_v_dim p₀ hp₀_int_Q h_edge_slice edgeEquiv
    (fun _ ↦ rfl) h_edge_min facetEquiv (fun _ ↦ rfl)

/-- Euler's polyhedral formula $|F(P)| + |V(P)| = |E(P)| + 2$ for any convex polytope
`P ⊆ EuclideanSpace ℝ (Fin 3)` with `0 ∈ interior P`. -/
theorem card_face₂_eq
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : Convex.IsPolytope P)
    (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ interior P) :
    let _ := fintypeFace₀ hP
    let _ := fintypeFace₁ hP
    let _ := fintypeFace₂ hP
    Fintype.card (Face₂ P) + Fintype.card (Face₀ P) = Fintype.card (Face₁ P) + 2 := by
  classical
  let _ := fintypeFace₀ hP
  let _ := fintypeFace₁ hP
  let _ := fintypeFace₂ hP
  obtain ⟨ℓ, hℓ⟩ := exists_linear_injective_on_face₀ hP
  have hP_dim : Module.finrank ℝ (vectorSpan ℝ P) = 3 := finrank_vectorSpan_eq_three h0
  have hV_ne : (Finset.univ : Finset (Face₀ P)).Nonempty := by
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty, Finset.univ_eq_empty_iff] at hemp
    have h_ext_empty : P.extremePoints ℝ = ∅ := by
      ext z
      simp only [Set.mem_empty_iff_false, iff_false]
      intro hz
      exact hemp.false ((face₀EquivExtremePoints hP).symm ⟨z, hz⟩)
    have hP_empty : P = ∅ := by
      rw [hP.convexHull_extremePoints, h_ext_empty, convexHull_empty]
    have h0P : (0 : EuclideanSpace ℝ (Fin 3)) ∈ P := interior_subset h0
    rw [hP_empty] at h0P
    exact h0P
  obtain ⟨v_min, -, hv_min⟩ :=
    Finset.univ.exists_min_image (fun v : Face₀ P ↦ ⟪v.pt, ℓ⟫) hV_ne
  obtain ⟨v_max, -, hv_max⟩ :=
    Finset.univ.exists_max_image (fun v : Face₀ P ↦ ⟪v.pt, ℓ⟫) hV_ne
  have hv_min_ne_max : v_min ≠ v_max := by
    intro heq
    have h_all_eq : ∀ w : Face₀ P, w = v_min := fun w ↦ by
      apply hℓ
      have h1 : ⟪v_min.pt, ℓ⟫ ≤ ⟪w.pt, ℓ⟫ := hv_min w (Finset.mem_univ w)
      have h2 : ⟪w.pt, ℓ⟫ ≤ ⟪v_max.pt, ℓ⟫ := hv_max w (Finset.mem_univ w)
      rw [← heq] at h2
      exact le_antisymm h2 h1
    have h_ext_sub : P.extremePoints ℝ ⊆ {v_min.pt} := fun z hz ↦ by
      let w : Face₀ P := (face₀EquivExtremePoints hP).symm ⟨z, hz⟩
      have hw_pt : w.pt = z :=
        congrArg Subtype.val ((face₀EquivExtremePoints hP).apply_symm_apply ⟨z, hz⟩)
      rw [← hw_pt, h_all_eq w]
      exact mem_singleton _
    have hP_sub : P ⊆ {v_min.pt} := by
      calc P = convexHull ℝ (P.extremePoints ℝ) := hP.convexHull_extremePoints
        _ ⊆ convexHull ℝ ({v_min.pt} : Set (EuclideanSpace ℝ (Fin 3))) :=
          convexHull_mono h_ext_sub
        _ = {v_min.pt} := convexHull_singleton v_min.pt
    have hP_eq : P = {v_min.pt} :=
      Subset.antisymm hP_sub (singleton_subset_iff.mpr v_min.pt_mem_polytope)
    rw [hP_eq, vectorSpan_singleton, finrank_bot] at hP_dim
    omega
  have h_sum_eq :
      ∑ v : Face₀ P,
        (((Finset.univ.filter (fun e : Face₁ P ↦
            v.1 ⊆ e.1 ∧ ∀ w : Face₀ P, w.1 ⊆ e.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫)).card : ℤ) -
          ((Finset.univ.filter (fun F : Face₂ P ↦
            v.1 ⊆ F.1 ∧ ∀ w : Face₀ P, w.1 ⊆ F.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫)).card : ℤ)) =
      ∑ v : Face₀ P, (if v = v_min ∨ v = v_max then (0 : ℤ) else 1) :=
    Finset.sum_congr rfl fun v _ ↦ vertex_sweep_contribution hP h0 ℓ hℓ v_min v_max
      (fun w ↦ hv_min w (Finset.mem_univ w)) (fun w ↦ hv_max w (Finset.mem_univ w)) v
  rw [Finset.sum_sub_distrib] at h_sum_eq
  have h_rhs :
      (∑ v : Face₀ P, (if v = v_min ∨ v = v_max then (0 : ℤ) else 1)) =
        (Fintype.card (Face₀ P) : ℤ) - 2 := by
    have h_term : ∀ v : Face₀ P,
        (if v = v_min ∨ v = v_max then (0 : ℤ) else 1) =
          1 - (if v = v_min then 1 else 0) - (if v = v_max then 1 else 0) := by
      intro v
      by_cases h1 : v = v_min <;> by_cases h2 : v = v_max
      · exact False.elim (hv_min_ne_max (h1.symm.trans h2))
      · subst h1; simp [hv_min_ne_max]
      · subst h2; simp [hv_min_ne_max.symm]
      · simp [h1, h2]
    simp_rw [h_term, Finset.sum_sub_distrib]
    simp [Finset.sum_ite_eq']
    ring
  have h_edge_sum :
      (∑ v : Face₀ P, ((Finset.univ.filter (fun e : Face₁ P ↦
          v.1 ⊆ e.1 ∧ ∀ w : Face₀ P, w.1 ⊆ e.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫)).card : ℤ)) =
        (Fintype.card (Face₁ P) : ℤ) := by
    have h_card_sum : ∀ v : Face₀ P,
        ((Finset.univ.filter (fun e : Face₁ P ↦
          v.1 ⊆ e.1 ∧ ∀ w : Face₀ P, w.1 ⊆ e.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫)).card : ℤ) =
          ∑ e : Face₁ P,
            if v.1 ⊆ e.1 ∧ ∀ w : Face₀ P, w.1 ⊆ e.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫
            then (1 : ℤ) else 0 := fun v ↦ by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      split_ifs <;> simp
    simp_rw [h_card_sum]
    rw [Finset.sum_comm]
    have h_each_edge : ∀ e : Face₁ P,
        (∑ v : Face₀ P,
          if v.1 ⊆ e.1 ∧ ∀ w : Face₀ P, w.1 ⊆ e.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫
          then (1 : ℤ) else 0) = 1 := by
      intro e
      obtain ⟨a, b, hab, _, h_only_ab⟩ := e.exists_endpoints hP
      have ha : a.1 ⊆ e.1 := (h_only_ab a).mpr (Or.inl rfl)
      have hb : b.1 ⊆ e.1 := (h_only_ab b).mpr (Or.inr rfl)
      have h_pair : ∀ x y : Face₀ P, x ≠ y → (∀ w : Face₀ P, w.1 ⊆ e.1 ↔ w = x ∨ w = y) →
          x.1 ⊆ e.1 → y.1 ⊆ e.1 → ⟪x.pt, ℓ⟫ < ⟪y.pt, ℓ⟫ →
          (∑ v : Face₀ P,
            if v.1 ⊆ e.1 ∧ ∀ w : Face₀ P, w.1 ⊆ e.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫
            then (1 : ℤ) else 0) = 1 := by
        intro x y hxy h_only hx hy hlt
        have h_uniq : ∀ v : Face₀ P,
            (v.1 ⊆ e.1 ∧ ∀ w : Face₀ P, w.1 ⊆ e.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫) ↔
              v = y := by
          intro v
          refine ⟨fun ⟨hve, hmax⟩ ↦ ?_, ?_⟩
          · rcases (h_only v).mp hve with rfl | rfl
            · exact False.elim (lt_asymm hlt (hmax y hy hxy.symm))
            · rfl
          · rintro rfl
            refine ⟨hy, fun w hwe hwy ↦ ?_⟩
            rcases (h_only w).mp hwe with rfl | rfl
            · exact hlt
            · exact False.elim (hwy rfl)
        simp only [h_uniq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rcases lt_trichotomy ⟪a.pt, ℓ⟫ ⟪b.pt, ℓ⟫ with hlt | heq | hgt
      · exact h_pair a b hab h_only_ab ha hb hlt
      · exact False.elim (hab (hℓ heq))
      · exact h_pair b a hab.symm (fun w ↦ (h_only_ab w).trans or_comm) hb ha hgt
    simp only [h_each_edge, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have h_facet_sum :
      (∑ v : Face₀ P, ((Finset.univ.filter (fun F : Face₂ P ↦
          v.1 ⊆ F.1 ∧ ∀ w : Face₀ P, w.1 ⊆ F.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫)).card : ℤ)) =
        (Fintype.card (Face₂ P) : ℤ) := by
    have h_card_sum : ∀ v : Face₀ P,
        ((Finset.univ.filter (fun F : Face₂ P ↦
          v.1 ⊆ F.1 ∧ ∀ w : Face₀ P, w.1 ⊆ F.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫)).card : ℤ) =
          ∑ F : Face₂ P,
            if v.1 ⊆ F.1 ∧ ∀ w : Face₀ P, w.1 ⊆ F.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫
            then (1 : ℤ) else 0 := fun v ↦ by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun F _ ↦ ?_
      split_ifs <;> simp
    simp_rw [h_card_sum]
    rw [Finset.sum_comm]
    have h_each_facet : ∀ F : Face₂ P,
        (∑ v : Face₀ P,
          if v.1 ⊆ F.1 ∧ ∀ w : Face₀ P, w.1 ⊆ F.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫
          then (1 : ℤ) else 0) = 1 := by
      intro F
      let V_F : Finset (Face₀ P) := Finset.univ.filter (fun v : Face₀ P ↦ v.1 ⊆ F.1)
      have hVF_ne : V_F.Nonempty := by
        have hF_poly : Convex.IsPolytope F.1 := hP.of_isFace F.2.isFace
        have hF_ext_ne : (F.1.extremePoints ℝ).Nonempty := by
          by_contra hemp
          rw [Set.not_nonempty_iff_eq_empty] at hemp
          have hF_empty : F.1 = ∅ := by
            rw [hF_poly.convexHull_extremePoints, hemp, convexHull_empty]
          obtain ⟨x, hxF⟩ := F.2.nonempty
          rw [hF_empty] at hxF
          exact hxF
        obtain ⟨z, hzF⟩ := hF_ext_ne
        have hzP : z ∈ P.extremePoints ℝ := (F.2.isFace.extremePoints_eq ▸ hzF).1
        let v₀ : Face₀ P := (face₀EquivExtremePoints hP).symm ⟨z, hzP⟩
        have hv₀_pt : v₀.pt = z :=
          congrArg Subtype.val ((face₀EquivExtremePoints hP).apply_symm_apply ⟨z, hzP⟩)
        refine ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
        rw [Face₀.singleton_sub_iff, hv₀_pt]
        exact extremePoints_subset hzF
      obtain ⟨v_top, hv_top_mem, hv_top_max⟩ :=
        V_F.exists_max_image (fun v : Face₀ P ↦ ⟪v.pt, ℓ⟫) hVF_ne
      have hv_top_sub : v_top.1 ⊆ F.1 := (Finset.mem_filter.mp hv_top_mem).2
      have h_uniq : ∀ v : Face₀ P,
          (v.1 ⊆ F.1 ∧ ∀ w : Face₀ P, w.1 ⊆ F.1 → w ≠ v → ⟪w.pt, ℓ⟫ < ⟪v.pt, ℓ⟫) ↔
            v = v_top := by
        intro v
        refine ⟨fun ⟨hvF, hmax⟩ ↦ ?_, ?_⟩
        · by_contra hne
          have hlt1 : ⟪v.pt, ℓ⟫ < ⟪v_top.pt, ℓ⟫ :=
            lt_of_le_of_ne (hv_top_max v (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvF⟩))
              (hℓ.ne hne)
          have hlt2 : ⟪v_top.pt, ℓ⟫ < ⟪v.pt, ℓ⟫ := hmax v_top hv_top_sub (Ne.symm hne)
          exact lt_asymm hlt1 hlt2
        · rintro rfl
          refine ⟨hv_top_sub, fun w hwF hne ↦ ?_⟩
          exact lt_of_le_of_ne (hv_top_max w (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwF⟩))
            (hℓ.ne hne)
      simp only [h_uniq, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    simp only [h_each_facet, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  rw [h_edge_sum, h_facet_sum, h_rhs] at h_sum_eq
  omega

end EulerProof

end Papers.arxiv_2409_15227

