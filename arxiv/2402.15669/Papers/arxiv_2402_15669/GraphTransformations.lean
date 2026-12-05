module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Wu, "Solution to an open problem on
   Laplacian ratio", arXiv:2402.15669, https://arxiv.org/abs/2402.15669. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_15669.TreeMatchings

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tree Compression and Leaf-Merging Inequalities (Lemmas 2.8 and 2.9)

Formalizes the graph transformation inequalities on Laplacian ratios from Section 2 of
T. Wu, X. Dong, H.-J. Lai, and X. Zeng, *Solution to an open problem on Laplacian ratio*
(`arXiv:2402.15669v1`, CC BY 4.0):

* `laplacianRatio_graftTree_ge_attachLeaves_of_psi_ge_theta`: Lemma 2.8 (i)
  (`ψ ≥ θ → π(G₁) ≥ π(G₂)`).
* `laplacianRatio_graftTree_star_ge_attachLeaves`: Lemma 2.8 (ii)
  (when `T_r` is a star centered at `v`, `π(G₁) ≥ π(G₂)`).
* `laplacianRatio_graftTree_ge_attachLeaves`: Lemma 2.8 (iii)
  (for any two disjoint trees `H` and `T_r`, `π(G₁) ≥ π(G₂)`).
* `laplacianRatio_attachLeaves_two_gt_min`: Lemma 2.9
  (merging `s` and `t` pendant leaves attached at two degree-2 vertices `u ≠ v` of a tree `T''`
  of order `≥ 4` strictly decreases `π`: `π(T) > min {π(T₁), π(T₂)}`).

## Source correspondence

* Section 2 (`lines 303-311`): `laplacianRatio_graftTree_ge_attachLeaves_of_psi_ge_theta`,
  `laplacianRatio_graftTree_star_ge_attachLeaves`, `laplacianRatio_graftTree_ge_attachLeaves`.
* Section 2 (`lines 440-442`): `laplacianRatio_attachLeaves_two_gt_min`.

## Formalization Notes

* Lemma 2.8 (iii), Case 2 (`line 362`): when `diam(T_{r-i}) = 2`, `G₁` and `G₁'` are not
  isomorphic and `π(G₁) > π(G₁')` strictly by Lemma 2.8 (ii). Formalized directly via strong
  induction on `|V(T_r)|` without the false isomorphism claim.
* Lemma 2.9 (`lines 611, 622-623, 649-656`): uses the exact Lemma 2.3 identity
  `per L_u(T') = per L_u(T'') + 2t per L_{u,v}(T'') ≥ (1 + t/2) per L_u(T'')` and the
  corrected comparison branches (`Δ₁ > 0` when `per L_u(T'') < per L_v(T'')` and `Δ₂ > 0` when
  `per L_u(T'') ≥ per L_v(T'')`).
-/

@[expose] public section

namespace Papers.arxiv_2402_15669

open SimpleGraph Matrix Finset Equiv

/-! ### 1. Degree Formulas for `graftTree` and `attachLeaves` -/

section DegreeFormulas

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

lemma degree_graftTree_inl_of_ne (H : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    {u a : V₁} (ha : a ≠ u) (v : V₂)
    [DecidableRel (graftTree H T₂ u v).Adj] [DecidableRel H.Adj] :
    (graftTree H T₂ u v).degree (.inl a) = H.degree a := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ ↦ match x with | .inl y => y | .inr _ => u) ?_ ?_ ?_
  · rintro (y | b) hx
    · simp only [mem_neighborFinset, graftTree_adj_inl_inl] at hx
      exact (mem_neighborFinset H a y).mpr hx
    · simp only [mem_neighborFinset, graftTree_adj_inl_inr] at hx
      exact absurd hx.1 ha
  · rintro (y₁ | b₁) hx₁ (y₂ | b₂) hx₂ heq
    · exact congrArg Sum.inl heq
    · simp [mem_neighborFinset, ha] at hx₂
    · simp [mem_neighborFinset, ha] at hx₁
    · simp [mem_neighborFinset, ha] at hx₁
  · intro y hy
    exact ⟨.inl y, (mem_neighborFinset (graftTree H T₂ u v) (.inl a) (.inl y)).mpr
      ((mem_neighborFinset H a y).mp hy), rfl⟩

lemma degree_graftTree_inl_self (H : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) [DecidableRel (graftTree H T₂ u v).Adj] [DecidableRel H.Adj] :
    (graftTree H T₂ u v).degree (.inl u) = H.degree u + 1 := by
  classical
  have hset : (graftTree H T₂ u v).neighborFinset (.inl u) =
      insert (.inr v) ((H.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩) := by
    ext (y | b)
    · simp [mem_neighborFinset]
    · simp [mem_neighborFinset]
  have hnot : (.inr v : V₁ ⊕ V₂) ∉
      (H.neighborFinset u).map ⟨Sum.inl, Sum.inl_injective⟩ := by simp
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem hnot,
    Finset.card_map, card_neighborFinset_eq_degree]

lemma degree_graftTree_inr_of_ne (H : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    (u : V₁) {v b : V₂} (hb : b ≠ v)
    [DecidableRel (graftTree H T₂ u v).Adj] [DecidableRel T₂.Adj] :
    (graftTree H T₂ u v).degree (.inr b) = T₂.degree b := by
  classical
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun x _ ↦ match x with | .inr y => y | .inl _ => v) ?_ ?_ ?_
  · rintro (a | y) hx
    · simp only [mem_neighborFinset, graftTree_adj_inr_inl] at hx
      exact absurd hx.1 hb
    · simp only [mem_neighborFinset, graftTree_adj_inr_inr] at hx
      exact (mem_neighborFinset T₂ b y).mpr hx
  · rintro (a₁ | y₁) hx₁ (a₂ | y₂) hx₂ heq
    · simp [mem_neighborFinset, hb] at hx₁
    · simp [mem_neighborFinset, hb] at hx₁
    · simp [mem_neighborFinset, hb] at hx₂
    · exact congrArg Sum.inr heq
  · intro y hy
    exact ⟨.inr y, (mem_neighborFinset (graftTree H T₂ u v) (.inr b) (.inr y)).mpr
      ((mem_neighborFinset T₂ b y).mp hy), rfl⟩

lemma degree_graftTree_inr_self (H : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    (u : V₁) (v : V₂) [DecidableRel (graftTree H T₂ u v).Adj] [DecidableRel T₂.Adj] :
    (graftTree H T₂ u v).degree (.inr v) = T₂.degree v + 1 := by
  classical
  have hset : (graftTree H T₂ u v).neighborFinset (.inr v) =
      insert (.inl u) ((T₂.neighborFinset v).map ⟨Sum.inr, Sum.inr_injective⟩) := by
    ext (a | y)
    · simp [mem_neighborFinset]
    · simp [mem_neighborFinset]
  have hnot : (.inl u : V₁ ⊕ V₂) ∉
      (T₂.neighborFinset v).map ⟨Sum.inr, Sum.inr_injective⟩ := by simp
  rw [← card_neighborFinset_eq_degree, hset, Finset.card_insert_of_notMem hnot,
    Finset.card_map, card_neighborFinset_eq_degree]

/-- When `|V₂| = 1`, `graftTree H T₂ u v` is isomorphic to `attachLeaves H u 1`. -/
def graftTreeIsoAttachLeavesOne [Subsingleton V₂] (H : SimpleGraph V₁)
    (T₂ : SimpleGraph V₂) (u : V₁) (v : V₂) :
    graftTree H T₂ u v ≃g attachLeaves H u 1 where
  toFun
    | .inl a => .inl a
    | .inr _ => .inr 0
  invFun
    | .inl a => .inl a
    | .inr _ => .inr v
  left_inv x := by
    rcases x with a | b
    · rfl
    · exact congrArg Sum.inr (Subsingleton.elim v b)
  right_inv y := by
    rcases y with a | l
    · rfl
    · fin_cases l; rfl
  map_rel_iff' := by
    rintro (a | b₁) (c | b₂)
    · simp
    · simp [Subsingleton.elim b₂ v]
    · simp [Subsingleton.elim b₁ v]
    · simp [Subsingleton.elim b₁ b₂]

end DegreeFormulas

/-! ### 2. Lemma 2.8 (i): Matching-Weight Comparison when `ψ ≥ θ` -/

section Lemma2_8_i

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

private lemma laplacianRatio_graftTree_eq_sum [Nonempty V₂]
    {H : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hH : H.IsTree) (hT₂ : T₂.IsTree)
    (u : V₁) (v : V₂) :
    laplacianRatio (graftTree H T₂ u v) =
      ∑ k ∈ Finset.Icc 0 (Fintype.card (V₁ ⊕ V₂) / 2),
        laplacianRatioK (graftTree H T₂ u v) k := by
  have : Nonempty V₁ := ⟨u⟩
  have hntG1 : Nontrivial (V₁ ⊕ V₂) := inferInstance
  exact IsTree.laplacianRatio_eq_sum_laplacianRatioK (isTree_graftTree hH hT₂ u v)

private lemma laplacianRatio_attachLeaves_eq_sum
    {H : SimpleGraph V₁} (hH : H.IsTree) (u : V₁) {r : ℕ} (hr : 1 ≤ r) :
    laplacianRatio (attachLeaves H u r) =
      ∑ k ∈ Finset.Icc 0 (Fintype.card (V₁ ⊕ Fin r) / 2),
        laplacianRatioK (attachLeaves H u r) k := by
  have : Nonempty V₁ := ⟨u⟩
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have hntG2 : Nontrivial (V₁ ⊕ Fin r) := inferInstance
  exact IsTree.laplacianRatio_eq_sum_laplacianRatioK (isTree_attachLeaves hH u r)

/-- Termwise `k`-matching weight inequality for Lemma 2.8 (i): if `θ ≤ ψ`, then
`π_k(attachLeaves H u |V₂|) ≤ π_k(graftTree H T₂ u v)` for every `k : ℕ`. -/
theorem laplacianRatioK_graftTree_ge_attachLeaves_of_psi_ge_theta [Nonempty V₂]
    {H : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hH : H.IsTree) (hT₂ : T₂.IsTree)
    (u : V₁) (v : V₂) (hpsi : thetaCoeff H T₂ u v ≤ psiCoeff H T₂ u v) (k : ℕ) :
    laplacianRatioK (attachLeaves H u (Fintype.card V₂)) k ≤
      laplacianRatioK (graftTree H T₂ u v) k := by
  classical
  let r := Fintype.card V₂
  have hr_pos : 1 ≤ r := Fintype.card_pos
  by_cases hr1 : r = 1
  · have hsub : Subsingleton V₂ := Fintype.card_le_one_iff_subsingleton.mp (by omega)
    have hr1' : Fintype.card V₂ = 1 := hr1
    rw [hr1', Iso.laplacianRatioK_eq (graftTreeIsoAttachLeavesOne H T₂ u v)]
  · have hr2 : 2 ≤ r := by omega
    have hnt2 : Nontrivial V₂ := Fintype.one_lt_card_iff_nontrivial.mp hr2
    have hntFin : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr2
    have hntG1 : Nontrivial (V₁ ⊕ V₂) := inferInstance
    have hntG2 : Nontrivial (V₁ ⊕ Fin r) := inferInstance
    let G₁ := graftTree H T₂ u v
    let G₂ := attachLeaves H u r
    have hG₁_tree : G₁.IsTree := isTree_graftTree hH hT₂ u v
    have hG₂_tree : G₂.IsTree := isTree_attachLeaves hH u r
    cases k with
    | zero => simp
    | succ m =>
      let M_H (j : ℕ) : Finset (Finset (Sym2 V₁)) :=
        H.matchingFinsets.filter fun μ ↦ μ.card = j ∧ u ∉ ⋃ e ∈ μ, (e : Set V₁)
      let W_H (j : ℕ) : ℝ := ∑ μ ∈ M_H j, (1 : ℝ) / (matchingDegreeProd H μ : ℝ)
      have hWH_nonneg : ∀ j : ℕ, 0 ≤ W_H j := fun j ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
      let embL : Sym2 V₁ ↪ Sym2 (V₁ ⊕ Fin r) :=
        ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
      let embL1 : Sym2 V₁ ↪ Sym2 (V₁ ⊕ V₂) :=
        ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
      have hdeg_map2 : ∀ μ ∈ M_H m,
          matchingDegreeProd G₂ (μ.map embL) = matchingDegreeProd H μ := by
        intro μ hμ
        rw [matchingDegreeProd_def, matchingDegreeProd_def, Finset.prod_map]
        refine Finset.prod_congr rfl fun e he ↦ ?_
        have hnot : u ∉ ⋃ e' ∈ μ, (e' : Set V₁) := (Finset.mem_filter.mp hμ).2.2
        induction e using Sym2.ind with | _ a b =>
        have ha : a ≠ u := fun h ↦
          hnot (Set.mem_iUnion₂.mpr ⟨s(a, b), he, h ▸ Sym2.mem_mk_left a b⟩)
        have hb : b ≠ u := fun h ↦
          hnot (Set.mem_iUnion₂.mpr ⟨s(a, b), he, h ▸ Sym2.mem_mk_right a b⟩)
        dsimp only [G₂, embL, Function.Embedding.coeFn_mk]
        change (attachLeaves H u r).degree (.inl a) * (attachLeaves H u r).degree (.inl b) =
          H.degree a * H.degree b
        rw [degree_attachLeaves_inl_of_ne H ha r, degree_attachLeaves_inl_of_ne H hb r]
      have hdeg_map1 : ∀ μ ∈ M_H m,
          matchingDegreeProd G₁ (μ.map embL1) = matchingDegreeProd H μ := by
        intro μ hμ
        rw [matchingDegreeProd_def, matchingDegreeProd_def, Finset.prod_map]
        refine Finset.prod_congr rfl fun e he ↦ ?_
        have hnot : u ∉ ⋃ e' ∈ μ, (e' : Set V₁) := (Finset.mem_filter.mp hμ).2.2
        induction e using Sym2.ind with | _ a b =>
        have ha : a ≠ u := fun h ↦
          hnot (Set.mem_iUnion₂.mpr ⟨s(a, b), he, h ▸ Sym2.mem_mk_left a b⟩)
        have hb : b ≠ u := fun h ↦
          hnot (Set.mem_iUnion₂.mpr ⟨s(a, b), he, h ▸ Sym2.mem_mk_right a b⟩)
        dsimp only [G₁, embL1, Function.Embedding.coeFn_mk]
        change (graftTree H T₂ u v).degree (.inl a) * (graftTree H T₂ u v).degree (.inl b) =
          H.degree a * H.degree b
        rw [degree_graftTree_inl_of_ne H T₂ ha v, degree_graftTree_inl_of_ne H T₂ hb v]
      let M₂ := G₂.matchingFinsets.filter (fun μ ↦ μ.card = m + 1)
      let M₂_uncov := M₂.filter (fun μ ↦
        (.inl u : V₁ ⊕ Fin r) ∉ ⋃ (e : Sym2 (V₁ ⊕ Fin r)) (_ : e ∈ μ), (e : Set (V₁ ⊕ Fin r)))
      let M₂_cov := M₂.filter (fun μ ↦
        (.inl u : V₁ ⊕ Fin r) ∈ ⋃ (e : Sym2 (V₁ ⊕ Fin r)) (_ : e ∈ μ), (e : Set (V₁ ⊕ Fin r)))
      let M₂_pp := M₂_cov.filter (fun μ ↦ ∃ l : Fin r, s(.inl u, .inr l) ∈ μ)
      let M₂_pm := M₂_cov.filter (fun μ ↦ ¬ ∃ l : Fin r, s((.inl u : V₁ ⊕ Fin r), .inr l) ∈ μ)
      have hM₂_split : (∑ μ ∈ M₂, (1 : ℝ) / (matchingDegreeProd G₂ μ : ℝ)) =
          (∑ μ ∈ M₂_uncov, (1 : ℝ) / (matchingDegreeProd G₂ μ : ℝ)) +
          (∑ μ ∈ M₂_pp, (1 : ℝ) / (matchingDegreeProd G₂ μ : ℝ)) +
          (∑ μ ∈ M₂_pm, (1 : ℝ) / (matchingDegreeProd G₂ μ : ℝ)) := by
        rw [← Finset.sum_filter_add_sum_filter_not M₂
              (fun μ ↦ (.inl u : V₁ ⊕ Fin r) ∉
                ⋃ (e : Sym2 (V₁ ⊕ Fin r)) (_ : e ∈ μ), (e : Set (V₁ ⊕ Fin r)))]
        have hcov_filt : M₂.filter (fun μ ↦ ¬ (.inl u : V₁ ⊕ Fin r) ∉
            ⋃ (e : Sym2 (V₁ ⊕ Fin r)) (_ : e ∈ μ), (e : Set (V₁ ⊕ Fin r))) = M₂_cov := by
          ext μ; simp [M₂_cov]
        rw [hcov_filt, ← Finset.sum_filter_add_sum_filter_not M₂_cov
              (fun μ ↦ ∃ l : Fin r, s((.inl u : V₁ ⊕ Fin r), .inr l) ∈ μ)]
        ring
      have huncov_eq : (∑ μ ∈ M₂_uncov, (1 : ℝ) / (matchingDegreeProd G₂ μ : ℝ)) = W_H (m + 1) := by
        refine (Finset.sum_bij (fun μ _ ↦ μ.map embL) ?_ ?_ ?_ ?_).symm
        · intro μ hμ
          obtain ⟨hmatch, hcard, hnotu⟩ := Finset.mem_filter.mp hμ
          have hmatch' : H.IsMatchingSet (μ : Set (Sym2 V₁)) := by
            rwa [mem_matchingFinsets] at hmatch
          simp only [M₂_uncov, M₂, Finset.mem_filter, mem_matchingFinsets, Finset.card_map,
            Set.mem_iUnion, embL, exists_prop, not_exists, not_and]
          refine ⟨⟨⟨?_, ?_⟩, hcard⟩, ?_⟩
          · intro e he
            rcases Finset.mem_map.mp (Finset.mem_coe.mp he) with ⟨a, ha, rfl⟩
            induction a using Sym2.ind with | _ x y =>
            exact hmatch'.1 ha
          · intro e₁ he₁ e₂ he₂ hne
            rcases Finset.mem_map.mp he₁ with ⟨a₁, ha₁, rfl⟩
            rcases Finset.mem_map.mp he₂ with ⟨a₂, ha₂, rfl⟩
            rw [Set.disjoint_left]
            intro x hx₁ hx₂
            rcases Sym2.mem_map.mp hx₁ with ⟨y₁, hy₁, rfl⟩
            rcases Sym2.mem_map.mp hx₂ with ⟨y₂, hy₂, heqy⟩
            cases Sum.inl.inj heqy
            have ha_ne : a₁ ≠ a₂ := fun h ↦ hne (congrArg (Sym2.map Sum.inl) h)
            exact Set.disjoint_left.mp (hmatch'.2 ha₁ ha₂ ha_ne) hy₁ hy₂
          · rintro e he hx
            rcases Finset.mem_map.mp he with ⟨a, ha, rfl⟩
            rcases Sym2.mem_map.mp hx with ⟨y, hy, hyu⟩
            cases Sum.inl.inj hyu
            exact hnotu (Set.mem_iUnion₂.mpr ⟨a, ha, hy⟩)
        · intro μ₁ _ μ₂ _ h; exact Finset.map_injective embL h
        · intro ν hν
          simp only [M₂_uncov, M₂, Finset.mem_filter, mem_matchingFinsets] at hν
          have hsub_L : ∀ e ∈ ν, ∃ a : Sym2 V₁, embL a = e := by
            intro e he
            have heG : e ∈ G₂.edgeSet := hν.1.1.1 (Finset.mem_coe.mpr he)
            induction e using Sym2.ind with | _ x y =>
            rcases x with a | l₁ <;> rcases y with b | l₂
            · exact ⟨s(a, b), rfl⟩
            · simp only [SimpleGraph.mem_edgeSet, G₂, attachLeaves_adj_inl_inr] at heG
              subst heG
              exfalso
              exact hν.2 (Set.mem_iUnion₂.mpr
                ⟨s((.inl a : V₁ ⊕ Fin r), .inr l₂), he, Sym2.mem_mk_left _ _⟩)
            · simp only [SimpleGraph.mem_edgeSet, G₂, attachLeaves_adj_inr_inl] at heG
              subst heG
              exfalso
              exact hν.2 (Set.mem_iUnion₂.mpr
                ⟨s((.inr l₁ : V₁ ⊕ Fin r), .inl b), he, Sym2.mem_mk_right _ _⟩)
            · simp [G₂] at heG
          let μ : Finset (Sym2 V₁) := ν.preimage embL (fun _ _ _ _ h ↦ embL.injective h)
          have hmap_eq : μ.map embL = ν := by
            ext e
            simp only [μ, Finset.mem_map]
            refine ⟨by rintro ⟨a, ha, rfl⟩; exact Finset.mem_preimage.mp ha, fun he ↦ ?_⟩
            obtain ⟨a, rfl⟩ := hsub_L e he
            exact ⟨a, Finset.mem_preimage.mpr he, rfl⟩
          refine ⟨μ, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, hmap_eq⟩
          · rw [mem_matchingFinsets]
            refine ⟨?_, ?_⟩
            · intro a ha
              have h1 : embL a ∈ ν := Finset.mem_preimage.mp (Finset.mem_coe.mp ha)
              have h2 := hν.1.1.1 (Finset.mem_coe.mpr h1)
              induction a using Sym2.ind with | _ x y => exact h2
            · intro a₁ ha₁ a₂ ha₂ hne
              have h1 : embL a₁ ∈ ν := Finset.mem_preimage.mp ha₁
              have h2 : embL a₂ ∈ ν := Finset.mem_preimage.mp ha₂
              rw [Set.disjoint_left]
              intro x hx₁ hx₂
              have hemb_ne : embL a₁ ≠ embL a₂ := fun h ↦ hne (embL.injective h)
              exact Set.disjoint_left.mp (hν.1.1.2 h1 h2 hemb_ne)
                (Sym2.mem_map.mpr ⟨x, hx₁, rfl⟩) (Sym2.mem_map.mpr ⟨x, hx₂, rfl⟩)
          · rw [← Finset.card_map embL, hmap_eq]; exact hν.1.2
          · intro hu
            obtain ⟨a, ha, hua⟩ := Set.mem_iUnion₂.mp hu
            exact hν.2 (Set.mem_iUnion₂.mpr ⟨embL a, Finset.mem_preimage.mp ha,
              Sym2.mem_map.mpr ⟨u, hua, rfl⟩⟩)
        · intro μ hμ
          have h1 : μ ∈ M_H (m + 1) := hμ
          have hd : matchingDegreeProd G₂ (μ.map embL) = matchingDegreeProd H μ := by
            rw [matchingDegreeProd_def, matchingDegreeProd_def, Finset.prod_map]
            refine Finset.prod_congr rfl fun e he ↦ ?_
            have hnot : u ∉ ⋃ e' ∈ μ, (e' : Set V₁) := (Finset.mem_filter.mp h1).2.2
            induction e using Sym2.ind with | _ a b =>
            have ha : a ≠ u := fun h ↦
              hnot (Set.mem_iUnion₂.mpr ⟨s(a, b), he, h ▸ Sym2.mem_mk_left a b⟩)
            have hb : b ≠ u := fun h ↦
              hnot (Set.mem_iUnion₂.mpr ⟨s(a, b), he, h ▸ Sym2.mem_mk_right a b⟩)
            dsimp only [G₂, embL, Function.Embedding.coeFn_mk]
            change (attachLeaves H u r).degree (.inl a) * (attachLeaves H u r).degree (.inl b) =
              H.degree a * H.degree b
            rw [degree_attachLeaves_inl_of_ne H ha r, degree_attachLeaves_inl_of_ne H hb r]
          exact congrArg (fun d : ℕ ↦ (1 : ℝ) / (d : ℝ)) hd.symm
      have hpp2_eq : (∑ μ ∈ M₂_pp, (1 : ℝ) / (matchingDegreeProd G₂ μ : ℝ)) =
          W_H m * thetaCoeff H T₂ u v := by
        let toPP2 : M_H m × Fin r → Finset (Sym2 (V₁ ⊕ Fin r)) :=
          fun p ↦ insert s((.inl u : V₁ ⊕ Fin r), .inr p.2) (p.1.1.map embL)
        have hbij2 : (∑ p : M_H m × Fin r, (1 : ℝ) / (matchingDegreeProd G₂ (toPP2 p) : ℝ)) =
            ∑ μ ∈ M₂_pp, (1 : ℝ) / (matchingDegreeProd G₂ μ : ℝ) := by
          refine Finset.sum_bij (fun p _ ↦ toPP2 p) ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · rintro ⟨μ, l⟩ _
            obtain ⟨hmatch, hcard, hnotu⟩ := Finset.mem_filter.mp μ.2
            have hmatch' : H.IsMatchingSet (μ.1 : Set (Sym2 V₁)) := by
              rwa [mem_matchingFinsets] at hmatch
            have hnot_edge : s((.inl u : V₁ ⊕ Fin r), .inr l) ∉ μ.1.map embL := by
              rw [Finset.mem_map]
              rintro ⟨a, _, ha⟩
              induction a using Sym2.ind with | _ x y => simp [embL] at ha
            simp only [M₂_pp, M₂_cov, M₂, Finset.mem_filter, mem_matchingFinsets, toPP2]
            refine ⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, l, Finset.mem_insert_self _ _⟩
            · rw [Finset.coe_insert, Set.insert_subset_iff]
              refine ⟨by simp [G₂], fun e he ↦ ?_⟩
              rcases Finset.mem_map.mp he with ⟨a, ha, rfl⟩
              induction a using Sym2.ind with | _ x y =>
              exact hmatch'.1 (Finset.mem_coe.mpr ha)
            · rw [Finset.coe_insert]
              intro e₁ he₁ e₂ he₂ hne
              rw [Set.mem_insert_iff] at he₁ he₂
              rw [Set.disjoint_left]
              rcases he₁ with rfl | he₁ <;> rcases he₂ with rfl | he₂
              · exact absurd rfl hne
              · intro x hx1 hx2
                rcases Finset.mem_map.mp he₂ with ⟨a, ha, rfl⟩
                rcases Sym2.mem_map.mp hx2 with ⟨y, hy, rfl⟩
                change Sum.inl y ∈ s((.inl u : V₁ ⊕ Fin r), .inr l) at hx1
                simp only [Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at hx1
                subst hx1
                exact hnotu (Set.mem_iUnion₂.mpr ⟨a, ha, hy⟩)
              · intro x hx1 hx2
                rcases Finset.mem_map.mp he₁ with ⟨a, ha, rfl⟩
                rcases Sym2.mem_map.mp hx1 with ⟨y, hy, rfl⟩
                change Sum.inl y ∈ s((.inl u : V₁ ⊕ Fin r), .inr l) at hx2
                simp only [Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at hx2
                subst hx2
                exact hnotu (Set.mem_iUnion₂.mpr ⟨a, ha, hy⟩)
              · rcases Finset.mem_map.mp he₁ with ⟨a₁, ha₁, rfl⟩
                rcases Finset.mem_map.mp he₂ with ⟨a₂, ha₂, rfl⟩
                intro x hx1 hx2
                rcases Sym2.mem_map.mp hx1 with ⟨y₁, hy₁, rfl⟩
                rcases Sym2.mem_map.mp hx2 with ⟨y₂, hy₂, heqy⟩
                cases Sum.inl.inj heqy
                have ha_ne : a₁ ≠ a₂ := fun h ↦ hne (congrArg embL h)
                exact Set.disjoint_left.mp (hmatch'.2 ha₁ ha₂ ha_ne) hy₁ hy₂
            · rw [Finset.card_insert_of_notMem hnot_edge, Finset.card_map, hcard]
            · exact Set.mem_iUnion₂.mpr ⟨s((.inl u : V₁ ⊕ Fin r), .inr l),
                Finset.mem_insert_self _ _, Sym2.mem_mk_left _ _⟩
          · rintro ⟨μ₁, l₁⟩ _ ⟨μ₂, l₂⟩ _ heq
            dsimp only [toPP2] at heq
            have hmem1 : s((.inl u : V₁ ⊕ Fin r), .inr l₁) ∈
                insert s((.inl u : V₁ ⊕ Fin r), .inr l₂) (μ₂.1.map embL) :=
              heq ▸ Finset.mem_insert_self _ _
            rw [Finset.mem_insert, Finset.mem_map] at hmem1
            have hl_eq : l₁ = l₂ := by
              rcases hmem1 with h1 | ⟨a, _, h2⟩
              · rw [Sym2.eq_iff] at h1
                rcases h1 with ⟨_, h⟩ | ⟨h, _⟩
                · exact Sum.inr.inj h
                · exact absurd h Sum.inl_ne_inr
              · induction a using Sym2.ind with | _ x y =>
                simp [embL] at h2
            subst hl_eq
            have hnot1 : s((.inl u : V₁ ⊕ Fin r), .inr l₁) ∉ μ₁.1.map embL := by
              rw [Finset.mem_map]
              rintro ⟨a, _, ha⟩
              induction a using Sym2.ind with | _ x y => simp [embL] at ha
            have hnot2 : s((.inl u : V₁ ⊕ Fin r), .inr l₁) ∉ μ₂.1.map embL := by
              rw [Finset.mem_map]
              rintro ⟨a, _, ha⟩
              induction a using Sym2.ind with | _ x y => simp [embL] at ha
            have hmap_eq : μ₁.1.map embL = μ₂.1.map embL := by
              have h1 := congrArg
                (fun s : Finset (Sym2 (V₁ ⊕ Fin r)) ↦ s.erase s((.inl u : V₁ ⊕ Fin r), .inr l₁)) heq
              rwa [Finset.erase_insert hnot1, Finset.erase_insert hnot2] at h1
            exact Prod.ext (Subtype.ext (Finset.map_injective embL hmap_eq)) rfl
          · intro ν hν
            simp only [M₂_pp, M₂_cov, M₂, Finset.mem_filter, mem_matchingFinsets] at hν
            obtain ⟨l, hl_mem⟩ := hν.2
            let ν' := ν.erase s((.inl u : V₁ ⊕ Fin r), .inr l)
            have hsub_L : ∀ e ∈ ν', ∃ a : Sym2 V₁, embL a = e := by
              intro e he
              have he_ne : e ≠ s((.inl u : V₁ ⊕ Fin r), .inr l) := (Finset.mem_erase.mp he).1
              have he_ν : e ∈ ν := (Finset.mem_erase.mp he).2
              have heG : e ∈ G₂.edgeSet := hν.1.1.1.1 (Finset.mem_coe.mpr he_ν)
              induction e using Sym2.ind with | _ x y =>
              rcases x with a | l₁ <;> rcases y with b | l₂
              · exact ⟨s(a, b), rfl⟩
              · simp only [SimpleGraph.mem_edgeSet, G₂, attachLeaves_adj_inl_inr] at heG
                subst heG
                exfalso
                exact Set.disjoint_left.mp (hν.1.1.1.2 he_ν hl_mem he_ne)
                  (Sym2.mem_mk_left _ _) (Sym2.mem_mk_left _ _)
              · simp only [SimpleGraph.mem_edgeSet, G₂, attachLeaves_adj_inr_inl] at heG
                subst heG
                exfalso
                exact Set.disjoint_left.mp (hν.1.1.1.2 he_ν hl_mem he_ne)
                  (Sym2.mem_mk_right _ _) (Sym2.mem_mk_left _ _)
              · simp [G₂] at heG
            let μ : Finset (Sym2 V₁) := ν'.preimage embL (fun _ _ _ _ h ↦ embL.injective h)
            have hmap_eq : μ.map embL = ν' := by
              ext e
              simp only [μ, Finset.mem_map]
              refine ⟨by rintro ⟨a, ha, rfl⟩; exact Finset.mem_preimage.mp ha, fun he ↦ ?_⟩
              obtain ⟨a, rfl⟩ := hsub_L e he
              exact ⟨a, Finset.mem_preimage.mpr he, rfl⟩
            have hμ_mem : μ ∈ M_H m := by
              simp only [M_H, Finset.mem_filter, mem_matchingFinsets]
              refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
              · intro a ha
                have h1 := (Finset.mem_erase.mp (Finset.mem_preimage.mp (Finset.mem_coe.mp ha))).2
                have h2 := hν.1.1.1.1 (Finset.mem_coe.mpr h1)
                induction a using Sym2.ind with | _ x y => exact h2
              · intro a₁ ha₁ a₂ ha₂ hne
                have h1 := (Finset.mem_erase.mp (Finset.mem_preimage.mp ha₁)).2
                have h2 := (Finset.mem_erase.mp (Finset.mem_preimage.mp ha₂)).2
                rw [Set.disjoint_left]
                intro x hx₁ hx₂
                have hemb_ne : embL a₁ ≠ embL a₂ := fun h ↦ hne (embL.injective h)
                exact Set.disjoint_left.mp (hν.1.1.1.2 h1 h2 hemb_ne)
                  (Sym2.mem_map.mpr ⟨x, hx₁, rfl⟩) (Sym2.mem_map.mpr ⟨x, hx₂, rfl⟩)
              · have hcard_er : ν'.card = m := by
                  dsimp only [ν']
                  rw [Finset.card_erase_of_mem hl_mem, hν.1.1.2]
                  rfl
                rw [← Finset.card_map embL, hmap_eq, hcard_er]
              · intro hu
                obtain ⟨a, ha, hua⟩ := Set.mem_iUnion₂.mp hu
                have h1 := Finset.mem_preimage.mp ha
                have hne_e : embL a ≠ s((.inl u : V₁ ⊕ Fin r), .inr l) := (Finset.mem_erase.mp h1).1
                have h2 := (Finset.mem_erase.mp h1).2
                exact Set.disjoint_left.mp (hν.1.1.1.2 h2 hl_mem hne_e)
                  (Sym2.mem_map.mpr ⟨u, hua, rfl⟩) (Sym2.mem_mk_left _ _)
            refine ⟨⟨⟨μ, hμ_mem⟩, l⟩, Finset.mem_univ _, ?_⟩
            dsimp only [toPP2]
            rw [hmap_eq]
            exact Finset.insert_erase hl_mem
        have hterm2 : ∀ μ : M_H m,
            (∑ l : Fin r, (1 : ℝ) / (matchingDegreeProd G₂ (toPP2 ⟨μ, l⟩) : ℝ)) =
              ((1 : ℝ) / (matchingDegreeProd H μ.1 : ℝ)) * thetaCoeff H T₂ u v := by
          intro μ
          have hconst : ∀ l : Fin r,
              matchingDegreeProd G₂ (toPP2 ⟨μ, l⟩) =
                (H.degree u + r) * matchingDegreeProd H μ.1 := by
            intro l
            have hnot_l : s((.inl u : V₁ ⊕ Fin r), .inr l) ∉ μ.1.map embL := by
              rw [Finset.mem_map]
              rintro ⟨a, _, ha⟩
              induction a using Sym2.ind with | _ x y => simp [embL] at ha
            dsimp only [toPP2]
            rw [matchingDegreeProd_insert G₂ hnot_l, matchingDegreeProd_singleton,
              degree_attachLeaves_inl_self, degree_attachLeaves_inr, mul_one, hdeg_map2 μ.1 μ.2]
          simp only [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
            thetaCoeff_def, degree_graftTree_inl_self, Nat.cast_mul, one_div]
          have hsub : H.degree u + 1 + r - 1 = H.degree u + r := by omega
          rw [hsub, _root_.mul_inv_rev]
          dsimp only [r]
          push_cast
          ring
        calc (∑ μ ∈ M₂_pp, (1 : ℝ) / (matchingDegreeProd G₂ μ : ℝ))
            = ∑ p : M_H m × Fin r, (1 : ℝ) / (matchingDegreeProd G₂ (toPP2 p) : ℝ) := hbij2.symm
          _ = ∑ μ : M_H m, ∑ l : Fin r, (1 : ℝ) / (matchingDegreeProd G₂ (toPP2 ⟨μ, l⟩) : ℝ) :=
              Fintype.sum_prod_type _
          _ = ∑ μ : M_H m, ((1 : ℝ) / (matchingDegreeProd H μ.1 : ℝ)) * thetaCoeff H T₂ u v :=
              Fintype.sum_congr _ _ hterm2
          _ = (∑ μ ∈ M_H m, (1 : ℝ) / (matchingDegreeProd H μ : ℝ)) * thetaCoeff H T₂ u v := by
              rw [← Finset.sum_coe_sort (M_H m), ← Finset.sum_mul]
      -- Bound `M₂_pm` and `M₁_pp` + `M₁_uncov` + `M₁_pm` in `G₁`
      let E_pp1 : Finset (Sym2 (V₁ ⊕ V₂)) :=
        insert s((.inl u : V₁ ⊕ V₂), .inr v) (T₂.edgeFinset.image (Sym2.map Sum.inr))
      have hEpp1_not_in :
          s((.inl u : V₁ ⊕ V₂), .inr v) ∉ T₂.edgeFinset.image (Sym2.map Sum.inr) := by
        rw [Finset.mem_image]
        rintro ⟨b, _, hb⟩
        induction b using Sym2.ind with | _ x y => simp at hb
      have hEpp1_sum : (∑ e' ∈ E_pp1, (1 : ℝ) / (matchingDegreeProd G₁ {e'} : ℝ)) =
          psiCoeff H T₂ u v := by
        dsimp only [E_pp1, G₁]
        rw [Finset.sum_insert hEpp1_not_in, matchingDegreeProd_singleton, psiCoeff_def,
          Nat.cast_mul]
        congr 1
        rw [Finset.sum_image]
        · intro e₁ _ e₂ _ h
          exact Sym2.map.injective Sum.inr_injective h
      let M₁ := G₁.matchingFinsets.filter (fun μ ↦ μ.card = m + 1)
      let M₁_uncov := M₁.filter (fun μ ↦
        (.inl u : V₁ ⊕ V₂) ∉ ⋃ (e : Sym2 (V₁ ⊕ V₂)) (_ : e ∈ μ), (e : Set (V₁ ⊕ V₂)) ∧
        ∀ e ∈ μ, ∃ a : Sym2 V₁, embL1 a = e)
      let M₁_pp := M₁.filter (fun μ ↦ ∃ e' ∈ E_pp1, e' ∈ μ ∧
        (.inl u : V₁ ⊕ V₂) ∉ ⋃ (e : Sym2 (V₁ ⊕ V₂)) (_ : e ∈ μ.erase e'), (e : Set (V₁ ⊕ V₂)) ∧
        ∀ e ∈ μ.erase e', ∃ a : Sym2 V₁, embL1 a = e)
      let M₁_pm := M₁.filter (fun μ ↦ (∃ x : V₁, H.Adj u x ∧ s((.inl u : V₁ ⊕ V₂), .inl x) ∈ μ) ∧
        ∀ e ∈ μ, ∃ a : Sym2 V₁, embL1 a = e)
      have hdisj_12 : Disjoint M₁_uncov M₁_pp := by
        rw [Finset.disjoint_left]
        intro μ h1 h2
        obtain ⟨_, hnotu, _⟩ := Finset.mem_filter.mp h1
        obtain ⟨_, e', he'E, he'μ, _, _⟩ := Finset.mem_filter.mp h2
        rw [Finset.mem_insert, Finset.mem_image] at he'E
        rcases he'E with rfl | ⟨a, _, rfl⟩
        · exact hnotu (Set.mem_iUnion₂.mpr
            ⟨s((.inl u : V₁ ⊕ V₂), .inr v), he'μ, Sym2.mem_mk_left _ _⟩)
        · obtain ⟨a', ha'⟩ := (Finset.mem_filter.mp h1).2.2 (Sym2.map Sum.inr a) he'μ
          induction a using Sym2.ind with | _ x y =>
          induction a' using Sym2.ind with | _ x' y' =>
          simp [embL1] at ha'
      have hdisj_13 : Disjoint M₁_uncov M₁_pm := by
        rw [Finset.disjoint_left]
        intro μ h1 h2
        obtain ⟨_, hnotu, _⟩ := Finset.mem_filter.mp h1
        obtain ⟨_, ⟨x, _, hxμ⟩, _⟩ := Finset.mem_filter.mp h2
        exact hnotu (Set.mem_iUnion₂.mpr
          ⟨s((.inl u : V₁ ⊕ V₂), .inl x), hxμ, Sym2.mem_mk_left _ _⟩)
      have hdisj_23 : Disjoint M₁_pp M₁_pm := by
        rw [Finset.disjoint_left]
        intro μ h2 h3
        obtain ⟨_, e', he'E, he'μ, _, _⟩ := Finset.mem_filter.mp h2
        obtain ⟨_, _, hallL⟩ := Finset.mem_filter.mp h3
        obtain ⟨a, ha⟩ := hallL e' he'μ
        rw [Finset.mem_insert, Finset.mem_image] at he'E
        rcases he'E with rfl | ⟨b, _, rfl⟩
        · induction a using Sym2.ind with | _ x y => simp [embL1] at ha
        · induction a using Sym2.ind with | _ x₁ y₁ =>
          induction b using Sym2.ind with | _ x₂ y₂ =>
          simp [embL1] at ha
      have hsub1 : M₁_uncov ∪ M₁_pp ∪ M₁_pm ⊆ M₁ := by
        intro μ hμ
        simp only [Finset.mem_union] at hμ
        rcases hμ with (h | h) | h <;> exact (Finset.mem_filter.mp h).1
      have hM₁_ge : (∑ μ ∈ M₁_uncov, (1 : ℝ) / (matchingDegreeProd G₁ μ : ℝ)) +
          (∑ μ ∈ M₁_pp, (1 : ℝ) / (matchingDegreeProd G₁ μ : ℝ)) +
          (∑ μ ∈ M₁_pm, (1 : ℝ) / (matchingDegreeProd G₁ μ : ℝ)) ≤
          ∑ μ ∈ M₁, (1 : ℝ) / (matchingDegreeProd G₁ μ : ℝ) := by
        rw [← Finset.sum_union hdisj_12,
          ← Finset.sum_union (Finset.disjoint_union_left.mpr ⟨hdisj_13, hdisj_23⟩)]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub1 (fun _ _ _ ↦ by positivity)
      have huncov1_eq :
          (∑ μ ∈ M₁_uncov, (1 : ℝ) / (matchingDegreeProd G₁ μ : ℝ)) = W_H (m + 1) := by
        refine (Finset.sum_bij (fun μ _ ↦ μ.map embL1) ?_ ?_ ?_ ?_).symm
        · intro μ hμ
          obtain ⟨hmatch, hcard, hnotu⟩ := Finset.mem_filter.mp hμ
          have hmatch' : H.IsMatchingSet (μ : Set (Sym2 V₁)) := by
            rwa [mem_matchingFinsets] at hmatch
          simp only [M₁_uncov, M₁, Finset.mem_filter, mem_matchingFinsets, Finset.card_map,
            Set.mem_iUnion, Finset.mem_map, embL1, Function.Embedding.coeFn_mk,
            exists_prop, not_exists, not_and]
          refine ⟨⟨⟨?_, ?_⟩, hcard⟩, ?_, fun e he ↦ ?_⟩
          · intro e he
            rcases Finset.mem_map.mp (Finset.mem_coe.mp he) with ⟨a, ha, rfl⟩
            induction a using Sym2.ind with | _ x y => exact hmatch'.1 ha
          · intro e₁ he₁ e₂ he₂ hne
            rcases Finset.mem_map.mp he₁ with ⟨a₁, ha₁, rfl⟩
            rcases Finset.mem_map.mp he₂ with ⟨a₂, ha₂, rfl⟩
            rw [Set.disjoint_left]
            intro x hx₁ hx₂
            rcases Sym2.mem_map.mp hx₁ with ⟨y₁, hy₁, rfl⟩
            rcases Sym2.mem_map.mp hx₂ with ⟨y₂, hy₂, heqy⟩
            cases Sum.inl.inj heqy
            have ha_ne : a₁ ≠ a₂ := fun h ↦ hne (congrArg (Sym2.map Sum.inl) h)
            exact Set.disjoint_left.mp (hmatch'.2 ha₁ ha₂ ha_ne) hy₁ hy₂
          · rintro _ ⟨a, ha, rfl⟩ hx
            rcases Sym2.mem_map.mp hx with ⟨y, hy, hyu⟩
            cases Sum.inl.inj hyu
            exact hnotu (Set.mem_iUnion₂.mpr ⟨a, ha, hy⟩)
          · rcases he with ⟨a, _, rfl⟩
            exact ⟨a, rfl⟩
        · intro μ₁ _ μ₂ _ h; exact Finset.map_injective embL1 h
        · intro ν hν
          obtain ⟨hν1, hnotu, hallL⟩ := Finset.mem_filter.mp hν
          have hν1' := Finset.mem_filter.mp hν1
          have hνm : G₁.IsMatchingSet (ν : Set (Sym2 (V₁ ⊕ V₂))) := by
            have := hν1'.1
            rwa [mem_matchingFinsets] at this
          let μ : Finset (Sym2 V₁) := ν.preimage embL1 (fun _ _ _ _ h ↦ embL1.injective h)
          have hmap_eq : μ.map embL1 = ν := by
            ext e
            simp only [μ, Finset.mem_map]
            refine ⟨by rintro ⟨a, ha, rfl⟩; exact Finset.mem_preimage.mp ha, fun he ↦ ?_⟩
            obtain ⟨a, rfl⟩ := hallL e he
            exact ⟨a, Finset.mem_preimage.mpr he, rfl⟩
          refine ⟨μ, Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩, hmap_eq⟩
          · rw [mem_matchingFinsets]
            refine ⟨?_, ?_⟩
            · intro a ha
              have h1 : embL1 a ∈ ν := Finset.mem_preimage.mp (Finset.mem_coe.mp ha)
              have h2 := hνm.1 (Finset.mem_coe.mpr h1)
              induction a using Sym2.ind with | _ x y => exact h2
            · intro a₁ ha₁ a₂ ha₂ hne
              have h1 : embL1 a₁ ∈ ν := Finset.mem_preimage.mp ha₁
              have h2 : embL1 a₂ ∈ ν := Finset.mem_preimage.mp ha₂
              rw [Set.disjoint_left]
              intro x hx₁ hx₂
              have hemb_ne : embL1 a₁ ≠ embL1 a₂ := fun h ↦ hne (embL1.injective h)
              exact Set.disjoint_left.mp (hνm.2 h1 h2 hemb_ne)
                (Sym2.mem_map.mpr ⟨x, hx₁, rfl⟩) (Sym2.mem_map.mpr ⟨x, hx₂, rfl⟩)
          · rw [← Finset.card_map embL1, hmap_eq]; exact hν1'.2
          · intro hu
            obtain ⟨a, ha, hua⟩ := Set.mem_iUnion₂.mp hu
            exact hnotu (Set.mem_iUnion₂.mpr ⟨embL1 a, Finset.mem_preimage.mp ha,
              Sym2.mem_map.mpr ⟨u, hua, rfl⟩⟩)
        · intro μ hμ
          have hd : matchingDegreeProd G₁ (μ.map embL1) = matchingDegreeProd H μ := by
            rw [matchingDegreeProd_def, matchingDegreeProd_def, Finset.prod_map]
            refine Finset.prod_congr rfl fun e he ↦ ?_
            have hnot : u ∉ ⋃ e' ∈ μ, (e' : Set V₁) := (Finset.mem_filter.mp hμ).2.2
            induction e using Sym2.ind with | _ a b =>
            have ha : a ≠ u := fun h ↦
              hnot (Set.mem_iUnion₂.mpr ⟨s(a, b), he, h ▸ Sym2.mem_mk_left a b⟩)
            have hb : b ≠ u := fun h ↦
              hnot (Set.mem_iUnion₂.mpr ⟨s(a, b), he, h ▸ Sym2.mem_mk_right a b⟩)
            dsimp only [G₁, embL1, Function.Embedding.coeFn_mk]
            change (graftTree H T₂ u v).degree (.inl a) * (graftTree H T₂ u v).degree (.inl b) =
              H.degree a * H.degree b
            rw [degree_graftTree_inl_of_ne H T₂ ha v, degree_graftTree_inl_of_ne H T₂ hb v]
          exact congrArg (fun d : ℕ ↦ (1 : ℝ) / (d : ℝ)) hd.symm
      have hpp1_eq : (∑ μ ∈ M₁_pp, (1 : ℝ) / (matchingDegreeProd G₁ μ : ℝ)) =
          W_H m * psiCoeff H T₂ u v := by
        let toPP1 : M_H m × E_pp1 → Finset (Sym2 (V₁ ⊕ V₂)) :=
          fun p ↦ insert p.2.1 (p.1.1.map embL1)
        have hdisj_e : ∀ (μ : M_H m) (e' : E_pp1), e'.1 ∉ μ.1.map embL1 := by
          intro μ e' hmem
          rcases Finset.mem_map.mp hmem with ⟨a, _, ha⟩
          have he' := e'.2
          rw [Finset.mem_insert, Finset.mem_image] at he'
          rcases he' with h1 | ⟨b, _, h2⟩
          · rw [← ha] at h1
            induction a using Sym2.ind with | _ x y => simp [embL1] at h1
          · rw [← ha] at h2
            induction a using Sym2.ind with | _ x₁ y₁ =>
            induction b using Sym2.ind with | _ x₂ y₂ => simp [embL1] at h2
        have hbij1 : (∑ p : M_H m × E_pp1, (1 : ℝ) / (matchingDegreeProd G₁ (toPP1 p) : ℝ)) =
            ∑ μ ∈ M₁_pp, (1 : ℝ) / (matchingDegreeProd G₁ μ : ℝ) := by
          refine Finset.sum_bij (fun p _ ↦ toPP1 p) ?_ ?_ ?_ (fun _ _ ↦ rfl)
          · rintro ⟨μ, e'⟩ _
            obtain ⟨hmatch, hcard, hnotu⟩ := Finset.mem_filter.mp μ.2
            have hmatch' : H.IsMatchingSet (μ.1 : Set (Sym2 V₁)) := by
              rwa [mem_matchingFinsets] at hmatch
            have hnot_e := hdisj_e μ e'
            simp only [M₁_pp, M₁, Finset.mem_filter, mem_matchingFinsets, toPP1]
            refine ⟨⟨⟨?_, ?_⟩, ?_⟩, e'.1, e'.2, Finset.mem_insert_self _ _, ?_, fun e he ↦ ?_⟩
            · rw [Finset.coe_insert, Set.insert_subset_iff]
              refine ⟨?_, fun e he ↦ ?_⟩
              · have he' := e'.2
                rw [Finset.mem_insert, Finset.mem_image] at he'
                rcases he' with h1 | ⟨b, hb, h2⟩
                · rw [h1]; simp [G₁]
                · rw [← h2]
                  have hbG : b ∈ T₂.edgeSet := mem_edgeFinset.mp hb
                  induction b using Sym2.ind with | _ x y => exact hbG
              · rcases Finset.mem_map.mp he with ⟨a, ha, rfl⟩
                induction a using Sym2.ind with | _ x y => exact hmatch'.1 (Finset.mem_coe.mpr ha)
            · rw [Finset.coe_insert]
              intro e₁ he₁ e₂ he₂ hne
              rw [Set.mem_insert_iff] at he₁ he₂
              rw [Set.disjoint_left]
              rcases he₁ with rfl | he₁ <;> rcases he₂ with rfl | he₂
              · exact absurd rfl hne
              · intro x hx1 hx2
                rcases Finset.mem_map.mp he₂ with ⟨a, ha, rfl⟩
                rcases Sym2.mem_map.mp hx2 with ⟨y, hy, rfl⟩
                have he' := e'.2
                rw [Finset.mem_insert, Finset.mem_image] at he'
                rcases he' with h1 | ⟨b, _, h2⟩
                · rw [h1] at hx1
                  change Sum.inl y ∈ s((.inl u : V₁ ⊕ V₂), .inr v) at hx1
                  simp only [Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at hx1
                  subst hx1
                  exact hnotu (Set.mem_iUnion₂.mpr ⟨a, ha, hy⟩)
                · rw [← h2] at hx1
                  rcases Sym2.mem_map.mp hx1 with ⟨z, _, hzy⟩
                  exact Sum.inr_ne_inl hzy
              · intro x hx1 hx2
                rcases Finset.mem_map.mp he₁ with ⟨a, ha, rfl⟩
                rcases Sym2.mem_map.mp hx1 with ⟨y, hy, rfl⟩
                have he' := e'.2
                rw [Finset.mem_insert, Finset.mem_image] at he'
                rcases he' with h1 | ⟨b, _, h2⟩
                · rw [h1] at hx2
                  change Sum.inl y ∈ s((.inl u : V₁ ⊕ V₂), .inr v) at hx2
                  simp only [Sym2.mem_iff, Sum.inl.injEq, reduceCtorEq, or_false] at hx2
                  subst hx2
                  exact hnotu (Set.mem_iUnion₂.mpr ⟨a, ha, hy⟩)
                · rw [← h2] at hx2
                  rcases Sym2.mem_map.mp hx2 with ⟨z, _, hzy⟩
                  exact Sum.inr_ne_inl hzy
              · rcases Finset.mem_map.mp he₁ with ⟨a₁, ha₁, rfl⟩
                rcases Finset.mem_map.mp he₂ with ⟨a₂, ha₂, rfl⟩
                intro x hx1 hx2
                rcases Sym2.mem_map.mp hx1 with ⟨y₁, hy₁, rfl⟩
                rcases Sym2.mem_map.mp hx2 with ⟨y₂, hy₂, heqy⟩
                cases Sum.inl.inj heqy
                have ha_ne : a₁ ≠ a₂ := fun h ↦ hne (congrArg embL1 h)
                exact Set.disjoint_left.mp (hmatch'.2 ha₁ ha₂ ha_ne) hy₁ hy₂
            · rw [Finset.card_insert_of_notMem hnot_e, Finset.card_map, hcard]
            · rw [Finset.erase_insert hnot_e]
              intro hu
              obtain ⟨e, he, hxu⟩ := Set.mem_iUnion₂.mp hu
              rcases Finset.mem_map.mp he with ⟨a, ha, rfl⟩
              rcases Sym2.mem_map.mp hxu with ⟨y, hy, hyu⟩
              cases Sum.inl.inj hyu
              exact hnotu (Set.mem_iUnion₂.mpr ⟨a, ha, hy⟩)
            · rw [Finset.erase_insert hnot_e, Finset.mem_map] at he
              rcases he with ⟨a, _, rfl⟩
              exact ⟨a, rfl⟩
          · rintro ⟨μ₁, e₁⟩ _ ⟨μ₂, e₂⟩ _ heq
            dsimp only [toPP1] at heq
            have hmem1 : e₁.1 ∈ insert e₂.1 (μ₂.1.map embL1) := heq ▸ Finset.mem_insert_self _ _
            rw [Finset.mem_insert] at hmem1
            have he_eq : e₁ = e₂ := Subtype.ext <| by
              rcases hmem1 with h1 | h2
              · exact h1
              · exact absurd h2 (hdisj_e μ₂ e₁)
            subst he_eq
            have hmap_eq : μ₁.1.map embL1 = μ₂.1.map embL1 := by
              have h1 := congrArg (fun s : Finset (Sym2 (V₁ ⊕ V₂)) ↦ s.erase e₁.1) heq
              rwa [Finset.erase_insert (hdisj_e μ₁ e₁), Finset.erase_insert (hdisj_e μ₂ e₁)] at h1
            exact Prod.ext (Subtype.ext (Finset.map_injective embL1 hmap_eq)) rfl
          · intro ν hν
            obtain ⟨hν1, e', he'E, he'ν, hnotu', hallL⟩ := Finset.mem_filter.mp hν
            have hν1' := Finset.mem_filter.mp hν1
            have hνm : G₁.IsMatchingSet (ν : Set (Sym2 (V₁ ⊕ V₂))) := by
              have := hν1'.1
              rwa [mem_matchingFinsets] at this
            let ν' := ν.erase e'
            let μ : Finset (Sym2 V₁) := ν'.preimage embL1 (fun _ _ _ _ h ↦ embL1.injective h)
            have hmap_eq : μ.map embL1 = ν' := by
              ext e
              simp only [μ, Finset.mem_map]
              refine ⟨by rintro ⟨a, ha, rfl⟩; exact Finset.mem_preimage.mp ha, fun he ↦ ?_⟩
              obtain ⟨a, rfl⟩ := hallL e he
              exact ⟨a, Finset.mem_preimage.mpr he, rfl⟩
            have hμ_mem : μ ∈ M_H m := by
              simp only [M_H, Finset.mem_filter, mem_matchingFinsets]
              refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
              · intro a ha
                have h1 := (Finset.mem_erase.mp (Finset.mem_preimage.mp (Finset.mem_coe.mp ha))).2
                have h2 := hνm.1 (Finset.mem_coe.mpr h1)
                induction a using Sym2.ind with | _ x y => exact h2
              · intro a₁ ha₁ a₂ ha₂ hne
                have h1 := (Finset.mem_erase.mp (Finset.mem_preimage.mp ha₁)).2
                have h2 := (Finset.mem_erase.mp (Finset.mem_preimage.mp ha₂)).2
                rw [Set.disjoint_left]
                intro x hx₁ hx₂
                have hemb_ne : embL1 a₁ ≠ embL1 a₂ := fun h ↦ hne (embL1.injective h)
                exact Set.disjoint_left.mp (hνm.2 h1 h2 hemb_ne)
                  (Sym2.mem_map.mpr ⟨x, hx₁, rfl⟩) (Sym2.mem_map.mpr ⟨x, hx₂, rfl⟩)
              · have hcard_er : ν'.card = m := by
                  dsimp only [ν']
                  rw [Finset.card_erase_of_mem he'ν, hν1'.2]
                  rfl
                rw [← Finset.card_map embL1, hmap_eq, hcard_er]
              · intro hu
                obtain ⟨a, ha, hua⟩ := Set.mem_iUnion₂.mp hu
                have h1 := Finset.mem_preimage.mp ha
                exact hnotu' (Set.mem_iUnion₂.mpr ⟨embL1 a, h1,
                  Sym2.mem_map.mpr ⟨u, hua, rfl⟩⟩)
            refine ⟨⟨⟨μ, hμ_mem⟩, ⟨e', he'E⟩⟩, Finset.mem_univ _, ?_⟩
            dsimp only [toPP1]
            rw [hmap_eq]
            exact Finset.insert_erase he'ν
        have hterm1 : ∀ μ : M_H m,
            (∑ e' : E_pp1, (1 : ℝ) / (matchingDegreeProd G₁ (toPP1 ⟨μ, e'⟩) : ℝ)) =
              ((1 : ℝ) / (matchingDegreeProd H μ.1 : ℝ)) * psiCoeff H T₂ u v := by
          intro μ
          have hprod_eq : ∀ e' : E_pp1,
              matchingDegreeProd G₁ (toPP1 ⟨μ, e'⟩) =
                matchingDegreeProd G₁ {e'.1} * matchingDegreeProd H μ.1 := by
            intro e'
            dsimp only [toPP1]
            rw [matchingDegreeProd_insert G₁ (hdisj_e μ e'), hdeg_map1 μ.1 μ.2]
          simp only [hprod_eq, Nat.cast_mul, one_div, _root_.mul_inv_rev]
          rw [← Finset.mul_sum,
            Finset.sum_coe_sort E_pp1 (fun e' ↦ ((matchingDegreeProd G₁ {e'} : ℝ))⁻¹)]
          have hE : (∑ e' ∈ E_pp1, ((matchingDegreeProd G₁ {e'} : ℝ))⁻¹) = psiCoeff H T₂ u v := by
            simpa only [one_div] using hEpp1_sum
          rw [hE]
        calc (∑ μ ∈ M₁_pp, (1 : ℝ) / (matchingDegreeProd G₁ μ : ℝ))
            = ∑ p : M_H m × E_pp1, (1 : ℝ) / (matchingDegreeProd G₁ (toPP1 p) : ℝ) := hbij1.symm
          _ = ∑ μ : M_H m, ∑ e' : E_pp1, (1 : ℝ) / (matchingDegreeProd G₁ (toPP1 ⟨μ, e'⟩) : ℝ) :=
              Fintype.sum_prod_type _
          _ = ∑ μ : M_H m, ((1 : ℝ) / (matchingDegreeProd H μ.1 : ℝ)) * psiCoeff H T₂ u v :=
              Fintype.sum_congr _ _ hterm1
          _ = (∑ μ ∈ M_H m, (1 : ℝ) / (matchingDegreeProd H μ : ℝ)) * psiCoeff H T₂ u v := by
              rw [← Finset.sum_coe_sort (M_H m), ← Finset.sum_mul]
      have hpm_le : (∑ μ ∈ M₂_pm, (1 : ℝ) / (matchingDegreeProd G₂ μ : ℝ)) ≤
          ∑ μ ∈ M₁_pm, (1 : ℝ) / (matchingDegreeProd G₁ μ : ℝ) := by
        let φ_pm : Finset (Sym2 (V₁ ⊕ Fin r)) → Finset (Sym2 (V₁ ⊕ V₂)) :=
          fun ν ↦ (ν.preimage embL (fun _ _ _ _ h ↦ embL.injective h)).map embL1
        have hsub_L_of : ∀ {ν : Finset (Sym2 (V₁ ⊕ Fin r))}, ν ∈ M₂_pm →
            ∀ e₀ ∈ ν, ∃ a : Sym2 V₁, embL a = e₀ := by
          intro ν hν e₀ he₀
          obtain ⟨hν_cov, hno_leaf⟩ := Finset.mem_filter.mp hν
          obtain ⟨hν_M2, _⟩ := Finset.mem_filter.mp hν_cov
          obtain ⟨hν_m, _⟩ := Finset.mem_filter.mp hν_M2
          have hmatch : G₂.IsMatchingSet (ν : Set (Sym2 (V₁ ⊕ Fin r))) := by
            rwa [mem_matchingFinsets] at hν_m
          have heG : e₀ ∈ G₂.edgeSet := hmatch.1 (Finset.mem_coe.mpr he₀)
          induction e₀ using Sym2.ind with | _ x y =>
          rcases x with a | l₁ <;> rcases y with b | l₂
          · exact ⟨s(a, b), rfl⟩
          · simp only [SimpleGraph.mem_edgeSet, G₂, attachLeaves_adj_inl_inr] at heG
            subst heG; exact absurd ⟨l₂, he₀⟩ hno_leaf
          · simp only [SimpleGraph.mem_edgeSet, G₂, attachLeaves_adj_inr_inl] at heG
            subst heG; exact absurd ⟨l₁, Sym2.eq_swap ▸ he₀⟩ hno_leaf
          · simp [G₂] at heG
        have hmap0_of : ∀ {ν : Finset (Sym2 (V₁ ⊕ Fin r))}, ν ∈ M₂_pm →
            (ν.preimage embL (fun _ _ _ _ h ↦ embL.injective h)).map embL = ν := by
          intro ν hν
          ext e₀
          simp only [Finset.mem_map]
          refine ⟨by rintro ⟨a, ha, rfl⟩; exact Finset.mem_preimage.mp ha, fun he₀ ↦ ?_⟩
          obtain ⟨a, ha_eq⟩ := hsub_L_of hν e₀ he₀
          exact ⟨a, Finset.mem_preimage.mpr (ha_eq.symm ▸ he₀), ha_eq⟩
        have hmaps_pm : ∀ ν ∈ M₂_pm, φ_pm ν ∈ M₁_pm := by
          intro ν hν
          obtain ⟨hν_cov, _⟩ := Finset.mem_filter.mp hν
          obtain ⟨hν_M2, hcovu⟩ := Finset.mem_filter.mp hν_cov
          obtain ⟨hν_m, hcard⟩ := Finset.mem_filter.mp hν_M2
          have hmatch : G₂.IsMatchingSet (ν : Set (Sym2 (V₁ ⊕ Fin r))) := by
            rwa [mem_matchingFinsets] at hν_m
          obtain ⟨e, heν, hue⟩ := Set.mem_iUnion₂.mp hcovu
          let μ0 := ν.preimage embL (fun _ _ _ _ h ↦ embL.injective h)
          have hmap0 : μ0.map embL = ν := hmap0_of hν
          obtain ⟨a_u, ha_u⟩ := hsub_L_of hν e heν
          have ha_u_mem : a_u ∈ μ0 := Finset.mem_preimage.mpr (ha_u ▸ heν)
          have hua_u : u ∈ a_u := by
            rw [← ha_u] at hue
            rcases Sym2.mem_map.mp hue with ⟨z, hz, hzu⟩
            cases Sum.inl.inj hzu
            exact hz
          obtain ⟨x, hax⟩ : ∃ x : V₁, a_u = s(u, x) := by
            induction a_u using Sym2.ind with | _ y₁ y₂ =>
            rcases Sym2.mem_iff.mp hua_u with rfl | rfl
            · exact ⟨y₂, rfl⟩
            · exact ⟨y₁, Sym2.eq_swap⟩
          subst hax
          have hux_adj : H.Adj u x := by
            have h1 := hmatch.1 (Finset.mem_coe.mpr heν)
            rw [← ha_u] at h1
            exact h1
          refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, ?_⟩,
            ⟨x, hux_adj, Finset.mem_map.mpr ⟨s(u, x), ha_u_mem, rfl⟩⟩, ?_⟩
          · rw [mem_matchingFinsets]
            refine ⟨?_, ?_⟩
            · intro e₀ he₀
              rcases Finset.mem_map.mp (Finset.mem_coe.mp he₀) with ⟨a, ha, rfl⟩
              have h1 := hmatch.1 (Finset.mem_coe.mpr (Finset.mem_preimage.mp ha))
              induction a using Sym2.ind with | _ y₁ y₂ => exact h1
            · intro e₁ he₁ e₂ he₂ hne
              rcases Finset.mem_map.mp he₁ with ⟨a₁, ha₁, rfl⟩
              rcases Finset.mem_map.mp he₂ with ⟨a₂, ha₂, rfl⟩
              rw [Set.disjoint_left]
              intro z hz1 hz2
              rcases Sym2.mem_map.mp hz1 with ⟨y₁, hy1, rfl⟩
              rcases Sym2.mem_map.mp hz2 with ⟨y₂, hy2, heqy⟩
              cases Sum.inl.inj heqy
              have h1 := Finset.mem_preimage.mp ha₁
              have h2 := Finset.mem_preimage.mp ha₂
              have hemb_ne : embL a₁ ≠ embL a₂ := fun h ↦ hne (congrArg embL1 (embL.injective h))
              exact Set.disjoint_left.mp (hmatch.2 h1 h2 hemb_ne)
                (Sym2.mem_map.mpr ⟨y₁, hy1, rfl⟩) (Sym2.mem_map.mpr ⟨y₁, hy2, rfl⟩)
          · dsimp only [φ_pm]
            rw [Finset.card_map, ← Finset.card_map embL, hmap0, hcard]
          · intro e₀ he₀
            rcases Finset.mem_map.mp he₀ with ⟨a, _, rfl⟩
            exact ⟨a, rfl⟩
        have hinj_pm : Set.InjOn φ_pm M₂_pm := by
          intro ν₁ hν₁ ν₂ hν₂ heq
          have hpre_eq := Finset.map_injective embL1 heq
          ext e₀
          refine ⟨fun he₀ ↦ ?_, fun he₀ ↦ ?_⟩
          · obtain ⟨a, ha_eq⟩ := hsub_L_of hν₁ e₀ he₀
            have ha1 : a ∈ ν₁.preimage embL (fun _ _ _ _ h ↦ embL.injective h) :=
              Finset.mem_preimage.mpr (ha_eq.symm ▸ he₀)
            rw [hpre_eq] at ha1
            exact ha_eq ▸ Finset.mem_preimage.mp ha1
          · obtain ⟨a, ha_eq⟩ := hsub_L_of hν₂ e₀ he₀
            have ha2 : a ∈ ν₂.preimage embL (fun _ _ _ _ h ↦ embL.injective h) :=
              Finset.mem_preimage.mpr (ha_eq.symm ▸ he₀)
            rw [← hpre_eq] at ha2
            exact ha_eq ▸ Finset.mem_preimage.mp ha2
        have hle_pm : ∀ ν ∈ M₂_pm, (1 : ℝ) / (matchingDegreeProd G₂ ν : ℝ) ≤
            (1 : ℝ) / (matchingDegreeProd G₁ (φ_pm ν) : ℝ) := by
          intro ν hν
          obtain ⟨hν_cov, _⟩ := Finset.mem_filter.mp hν
          obtain ⟨hν_M2, _⟩ := Finset.mem_filter.mp hν_cov
          obtain ⟨hν_m, _⟩ := Finset.mem_filter.mp hν_M2
          have hmatch : G₂.IsMatchingSet (ν : Set (Sym2 (V₁ ⊕ Fin r))) := by
            rwa [mem_matchingFinsets] at hν_m
          have hmatch1 : G₁.IsMatchingSet ((φ_pm ν : Finset (Sym2 (V₁ ⊕ V₂))) : Set _) := by
            refine ⟨?_, ?_⟩
            · intro e₀ he₀
              rcases Finset.mem_map.mp (Finset.mem_coe.mp he₀) with ⟨a, ha, rfl⟩
              have h1 := hmatch.1 (Finset.mem_coe.mpr (Finset.mem_preimage.mp ha))
              induction a using Sym2.ind with | _ y₁ y₂ => exact h1
            · intro e₁ he₁ e₂ he₂ hne
              rcases Finset.mem_map.mp he₁ with ⟨a₁, ha₁, rfl⟩
              rcases Finset.mem_map.mp he₂ with ⟨a₂, ha₂, rfl⟩
              rw [Set.disjoint_left]
              intro z hz1 hz2
              rcases Sym2.mem_map.mp hz1 with ⟨y₁, hy1, rfl⟩
              rcases Sym2.mem_map.mp hz2 with ⟨y₂, hy2, heqy⟩
              cases Sum.inl.inj heqy
              have h1 := Finset.mem_preimage.mp ha₁
              have h2 := Finset.mem_preimage.mp ha₂
              have hemb_ne : embL a₁ ≠ embL a₂ := fun h ↦ hne (congrArg embL1 (embL.injective h))
              exact Set.disjoint_left.mp (hmatch.2 h1 h2 hemb_ne)
                (Sym2.mem_map.mpr ⟨y₁, hy1, rfl⟩) (Sym2.mem_map.mpr ⟨y₁, hy2, rfl⟩)
          have hd_pos1 : (0 : ℝ) < (matchingDegreeProd G₁ (φ_pm ν) : ℝ) :=
            Nat.cast_pos.mpr (matchingDegreeProd_pos hmatch1)
          have hd_le : matchingDegreeProd G₁ (φ_pm ν) ≤ matchingDegreeProd G₂ ν := by
            let μ0 := ν.preimage embL (fun _ _ _ _ h ↦ embL.injective h)
            have hmap0 : μ0.map embL = ν := hmap0_of hν
            calc matchingDegreeProd G₁ (φ_pm ν)
                = matchingDegreeProd G₁ (μ0.map embL1) := rfl
              _ ≤ matchingDegreeProd G₂ (μ0.map embL) := by
                  rw [matchingDegreeProd_def, matchingDegreeProd_def,
                    Finset.prod_map, Finset.prod_map]
                  refine Finset.prod_le_prod fun a _ ↦ ?_
                  induction a using Sym2.ind with | _ x y =>
                  simp only [embL1, embL, Function.Embedding.coeFn_mk, Sym2.map]
                  have hx_le : G₁.degree (.inl x) ≤ G₂.degree (.inl x) := by
                    by_cases hxu : x = u
                    · subst hxu
                      rw [degree_graftTree_inl_self, degree_attachLeaves_inl_self]
                      omega
                    · rw [degree_graftTree_inl_of_ne H T₂ hxu v,
                        degree_attachLeaves_inl_of_ne H hxu r]
                  have hy_le : G₁.degree (.inl y) ≤ G₂.degree (.inl y) := by
                    by_cases hyu : y = u
                    · subst hyu
                      rw [degree_graftTree_inl_self, degree_attachLeaves_inl_self]
                      omega
                    · rw [degree_graftTree_inl_of_ne H T₂ hyu v,
                        degree_attachLeaves_inl_of_ne H hyu r]
                  exact Nat.mul_le_mul hx_le hy_le
              _ = matchingDegreeProd G₂ ν := by rw [hmap0]
          exact one_div_le_one_div_of_le hd_pos1 (by exact_mod_cast hd_le)
        have himg_sub : M₂_pm.image φ_pm ⊆ M₁_pm := by
          intro ν₁ hν₁
          rcases Finset.mem_image.mp hν₁ with ⟨ν, hν, rfl⟩
          exact hmaps_pm ν hν
        calc ∑ μ ∈ M₂_pm, (1 : ℝ) / (matchingDegreeProd G₂ μ : ℝ)
            ≤ ∑ μ ∈ M₂_pm, (1 : ℝ) / (matchingDegreeProd G₁ (φ_pm μ) : ℝ) :=
              Finset.sum_le_sum hle_pm
          _ = ∑ ν ∈ M₂_pm.image φ_pm, (1 : ℝ) / (matchingDegreeProd G₁ ν : ℝ) :=
              (Finset.sum_image (g := φ_pm)
                (f := fun ν ↦ (1 : ℝ) / (matchingDegreeProd G₁ ν : ℝ)) hinj_pm).symm
          _ ≤ ∑ ν ∈ M₁_pm, (1 : ℝ) / (matchingDegreeProd G₁ ν : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ ↦ by positivity)
      have hWH_mul_le : W_H m * thetaCoeff H T₂ u v ≤ W_H m * psiCoeff H T₂ u v :=
        mul_le_mul_of_nonneg_left hpsi (hWH_nonneg m)
      rw [laplacianRatioK_def, laplacianRatioK_def]
      change (∑ μ ∈ M₂, (1 : ℝ) / (matchingDegreeProd G₂ μ : ℝ)) ≤
        ∑ μ ∈ M₁, (1 : ℝ) / (matchingDegreeProd G₁ μ : ℝ)
      linarith

/-- Lemma 2.8 (i) (`line 306`): if `ψ ≥ θ` (i.e. `thetaCoeff ≤ psiCoeff`), then
`π(graftTree H T₂ u v) ≥ π(attachLeaves H u |V₂|)`. -/
theorem laplacianRatio_graftTree_ge_attachLeaves_of_psi_ge_theta [Nonempty V₂]
    {H : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hH : H.IsTree) (hT₂ : T₂.IsTree)
    (u : V₁) (v : V₂) (hpsi : thetaCoeff H T₂ u v ≤ psiCoeff H T₂ u v) :
    laplacianRatio (attachLeaves H u (Fintype.card V₂)) ≤
      laplacianRatio (graftTree H T₂ u v) := by
  rw [laplacianRatio_graftTree_eq_sum hH hT₂ u v,
    laplacianRatio_attachLeaves_eq_sum hH u Fintype.card_pos]
  have hcard_eq : Fintype.card (V₁ ⊕ Fin (Fintype.card V₂)) / 2 =
      Fintype.card (V₁ ⊕ V₂) / 2 := by simp
  rw [hcard_eq]
  refine Finset.sum_le_sum fun k _ ↦
    laplacianRatioK_graftTree_ge_attachLeaves_of_psi_ge_theta hH hT₂ u v hpsi k

/-- Strict companion to Lemma 2.8 (i): when `2 ≤ Fintype.card V₂` and `θ < ψ`,
`π(attachLeaves H u |V₂|) < π(graftTree H T₂ u v)` strictly. -/
theorem laplacianRatio_graftTree_gt_attachLeaves_of_psi_gt_theta [Nonempty V₂]
    {H : SimpleGraph V₁} {T₂ : SimpleGraph V₂} (hH : H.IsTree) (hT₂ : T₂.IsTree)
    (hr2 : 2 ≤ Fintype.card V₂) (u : V₁) (v : V₂)
    (hpsi : thetaCoeff H T₂ u v < psiCoeff H T₂ u v) :
    laplacianRatio (attachLeaves H u (Fintype.card V₂)) <
      laplacianRatio (graftTree H T₂ u v) := by
  classical
  let r := Fintype.card V₂
  let G₁ := graftTree H T₂ u v
  let G₂ := attachLeaves H u r
  rw [laplacianRatio_graftTree_eq_sum hH hT₂ u v,
    laplacianRatio_attachLeaves_eq_sum hH u Fintype.card_pos]
  have hcard_eq : Fintype.card (V₁ ⊕ Fin r) / 2 = Fintype.card (V₁ ⊕ V₂) / 2 := by simp [r]
  rw [hcard_eq]
  refine Finset.sum_lt_sum
    (fun k _ ↦ laplacianRatioK_graftTree_ge_attachLeaves_of_psi_ge_theta hH hT₂ u v hpsi.le k) ?_
  have h1_mem : 1 ∈ Finset.Icc 0 (Fintype.card (V₁ ⊕ V₂) / 2) := by
    simp only [Finset.mem_Icc, zero_le, true_and, Fintype.card_sum]
    have hV1 : 1 ≤ Fintype.card V₁ := Fintype.card_pos_iff.mpr ⟨u⟩
    omega
  refine ⟨1, h1_mem, ?_⟩
  -- At `k = 1`, `W_H 0 = 1`, so `π₁(G₂) < π₁(G₁)` directly from `thetaCoeff < psiCoeff`.
  have hnt2 : Nontrivial V₂ := Fintype.one_lt_card_iff_nontrivial.mp hr2
  have hntFin : Nontrivial (Fin r) := Fin.nontrivial_iff_two_le.mpr hr2
  let embL : Sym2 V₁ ↪ Sym2 (V₁ ⊕ Fin r) :=
    ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
  let embL1 : Sym2 V₁ ↪ Sym2 (V₁ ⊕ V₂) :=
    ⟨Sym2.map Sum.inl, Sym2.map.injective Sum.inl_injective⟩
  let embR : Sym2 V₂ ↪ Sym2 (V₁ ⊕ V₂) :=
    ⟨Sym2.map Sum.inr, Sym2.map.injective Sum.inr_injective⟩
  let M₂ := G₂.matchingFinsets.filter (fun μ ↦ μ.card = 1)
  let M₁ := G₁.matchingFinsets.filter (fun μ ↦ μ.card = 1)
  let M₂_in := M₂.filter (fun μ ↦ ∀ l : Fin r, s((.inl u : V₁ ⊕ Fin r), .inr l) ∉ μ)
  let M₂_leaf := M₂.filter (fun μ ↦ ∃ l : Fin r, s((.inl u : V₁ ⊕ Fin r), .inr l) ∈ μ)
  have hM₂_split : (∑ μ ∈ M₂, (1 : ℝ) / (matchingDegreeProd G₂ μ : ℝ)) =
      (∑ μ ∈ M₂_in, (1 : ℝ) / (matchingDegreeProd G₂ μ : ℝ)) +
      (∑ μ ∈ M₂_leaf, (1 : ℝ) / (matchingDegreeProd G₂ μ : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not M₂
          (fun μ ↦ ∀ l : Fin r, s((.inl u : V₁ ⊕ Fin r), .inr l) ∉ μ)]
    congr 2; ext μ; simp [M₂_leaf]
  have hleaf_sum : (∑ μ ∈ M₂_leaf, (1 : ℝ) / (matchingDegreeProd G₂ μ : ℝ)) =
      thetaCoeff H T₂ u v := by
    let toLeaf : Fin r → Finset (Sym2 (V₁ ⊕ Fin r)) := fun l ↦ {s(.inl u, .inr l)}
    have hbij : (∑ μ ∈ M₂_leaf, (1 : ℝ) / (matchingDegreeProd G₂ μ : ℝ)) =
        ∑ l : Fin r, (1 : ℝ) / (matchingDegreeProd G₂ (toLeaf l) : ℝ) := by
      refine (Finset.sum_bij (fun l _ ↦ toLeaf l) ?_ ?_ ?_ fun _ _ ↦ rfl).symm
      · intro l _
        refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨?_, by simp [toLeaf]⟩,
          ⟨l, Finset.mem_singleton_self _⟩⟩
        rw [mem_matchingFinsets]
        refine ⟨?_, ?_⟩
        · intro e he; dsimp only [toLeaf] at he; rw [Finset.mem_coe, Finset.mem_singleton] at he
          subst he; exact rfl
        · intro e₁ he₁ e₂ he₂ hne; dsimp only [toLeaf] at he₁ he₂
          rw [Finset.mem_coe, Finset.mem_singleton] at he₁ he₂
          exact absurd (he₁.trans he₂.symm) hne
      · intro l₁ _ l₂ _ h
        have hm : s((.inl u : V₁ ⊕ Fin r), .inr l₁) ∈ toLeaf l₂ := h ▸ Finset.mem_singleton_self _
        simp only [toLeaf, Finset.mem_singleton, Sym2.eq_iff, Sum.inr.injEq, reduceCtorEq,
          and_false, or_false] at hm
        exact hm.2
      · intro μ hμ
        obtain ⟨hM₂, l, hl⟩ := Finset.mem_filter.mp hμ
        obtain ⟨_, hcard⟩ := Finset.mem_filter.mp hM₂
        obtain ⟨e, heq⟩ := Finset.card_eq_one.mp hcard
        subst heq; rw [Finset.mem_singleton] at hl
        exact ⟨l, Finset.mem_univ l, by simp [toLeaf, hl]⟩
    rw [hbij]
    have hterm : ∀ l : Fin r, (1 : ℝ) / (matchingDegreeProd G₂ (toLeaf l) : ℝ) =
        (1 : ℝ) / (((graftTree H T₂ u v).degree (.inl u) + r - 1 : ℕ) : ℝ) := by
      intro l; dsimp only [toLeaf]; rw [matchingDegreeProd_singleton]
      change (1 : ℝ) / (((attachLeaves H u r).degree (.inl u) *
        (attachLeaves H u r).degree (.inr l) : ℕ) : ℝ) = _
      rw [degree_attachLeaves_inl_self, degree_attachLeaves_inr, mul_one,
        degree_graftTree_inl_self]
      congr 2; omega
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      thetaCoeff_def]
    ring
  let E_right : Finset (Sym2 (V₁ ⊕ V₂)) := insert s(.inl u, .inr v) (T₂.edgeFinset.map embR)
  let φ_in : Finset (Sym2 (V₁ ⊕ Fin r)) → Finset (Sym2 (V₁ ⊕ V₂)) :=
    fun μ ↦ (μ.preimage embL (fun _ _ _ _ h ↦ embL.injective h)).map embL1
  have hsub_L : ∀ {μ : Finset (Sym2 (V₁ ⊕ Fin r))}, μ ∈ M₂_in →
      ∀ e₀ ∈ μ, ∃ a : Sym2 V₁, embL a = e₀ := by
    intro μ hμ e₀ he₀
    obtain ⟨hM₂, hno⟩ := Finset.mem_filter.mp hμ
    obtain ⟨hm, _⟩ := Finset.mem_filter.mp hM₂
    have hmatch : G₂.IsMatchingSet (μ : Set (Sym2 (V₁ ⊕ Fin r))) := by
      rwa [mem_matchingFinsets] at hm
    have heG : e₀ ∈ G₂.edgeSet := hmatch.1 (Finset.mem_coe.mpr he₀)
    induction e₀ using Sym2.ind with | _ x y =>
    rcases x with a | l₁ <;> rcases y with b | l₂
    · exact ⟨s(a, b), rfl⟩
    · simp only [SimpleGraph.mem_edgeSet, G₂, attachLeaves_adj_inl_inr] at heG
      subst heG; exact absurd he₀ (hno l₂)
    · simp only [SimpleGraph.mem_edgeSet, G₂, attachLeaves_adj_inr_inl] at heG
      subst heG; exact absurd (Sym2.eq_swap ▸ he₀) (hno l₁)
    · simp [G₂] at heG
  have hmap0_of : ∀ {μ : Finset (Sym2 (V₁ ⊕ Fin r))}, μ ∈ M₂_in →
      (μ.preimage embL (fun _ _ _ _ h ↦ embL.injective h)).map embL = μ := by
    intro μ hμ; ext e₀; simp only [Finset.mem_map]
    refine ⟨by rintro ⟨a, ha, rfl⟩; exact Finset.mem_preimage.mp ha, fun he₀ ↦ ?_⟩
    obtain ⟨a, ha⟩ := hsub_L hμ e₀ he₀
    exact ⟨a, Finset.mem_preimage.mpr (ha.symm ▸ he₀), ha⟩
  let M₁_right := E_right.image (fun e' ↦ ({e'} : Finset (Sym2 (V₁ ⊕ V₂))))
  have hright_sub : M₁_right ⊆ M₁ := by
    intro ν hν; rcases Finset.mem_image.mp hν with ⟨e', he', rfl⟩
    refine Finset.mem_filter.mpr ⟨?_, by simp⟩; rw [mem_matchingFinsets]
    refine ⟨?_, ?_⟩
    · intro e₀ he₀; rw [Finset.mem_coe, Finset.mem_singleton] at he₀; subst he₀
      rcases Finset.mem_insert.mp he' with rfl | heT
      · simp [G₁]
      · rcases Finset.mem_map.mp heT with ⟨a, ha, rfl⟩
        induction a using Sym2.ind with | _ x y =>
        simpa [G₁, embR] using (mem_edgeFinset.mp ha)
    · intro e₁ he₁ e₂ he₂ hne; rw [Finset.mem_coe, Finset.mem_singleton] at he₁ he₂
      exact absurd (he₁.trans he₂.symm) hne
  have hright_sum : (∑ ν ∈ M₁_right, (1 : ℝ) / (matchingDegreeProd G₁ ν : ℝ)) =
      psiCoeff H T₂ u v := by
    dsimp only [M₁_right]
    rw [Finset.sum_image (g := fun e' ↦ ({e'} : Finset (Sym2 (V₁ ⊕ V₂))))
      (f := fun ν ↦ (1 : ℝ) / (matchingDegreeProd G₁ ν : ℝ))
      (fun _ _ _ _ h ↦ Finset.singleton_inj.mp h)]
    dsimp only [E_right]
    have hnot_mem : s((.inl u : V₁ ⊕ V₂), .inr v) ∉ T₂.edgeFinset.map embR := by
      simp only [Finset.mem_map, mem_edgeFinset, embR, Function.Embedding.coeFn_mk]
      rintro ⟨a, _, ha⟩
      induction a using Sym2.ind with | _ x y => simp at ha
    rw [Finset.sum_insert hnot_mem, Finset.sum_map, psiCoeff_def, matchingDegreeProd_singleton]
    push_cast
    rfl
  have hleft_sub : M₂_in.image φ_in ⊆ M₁ := by
    intro ν hν; rcases Finset.mem_image.mp hν with ⟨μ, hμ, rfl⟩
    obtain ⟨hM₂, _⟩ := Finset.mem_filter.mp hμ
    obtain ⟨hm, hcard⟩ := Finset.mem_filter.mp hM₂
    have hmatch : G₂.IsMatchingSet (μ : Set (Sym2 (V₁ ⊕ Fin r))) := by
      rwa [mem_matchingFinsets] at hm
    refine Finset.mem_filter.mpr ⟨?_, ?_⟩
    · rw [mem_matchingFinsets]; refine ⟨?_, ?_⟩
      · intro e₀ he₀; rcases Finset.mem_map.mp (Finset.mem_coe.mp he₀) with ⟨a, ha, rfl⟩
        have h1 := hmatch.1 (Finset.mem_coe.mpr (Finset.mem_preimage.mp ha))
        induction a using Sym2.ind with | _ x y => exact h1
      · intro e₁ he₁ e₂ he₂ hne
        rcases Finset.mem_map.mp he₁ with ⟨a₁, ha₁, rfl⟩
        rcases Finset.mem_map.mp he₂ with ⟨a₂, ha₂, rfl⟩
        rw [Set.disjoint_left]; intro z hz1 hz2
        rcases Sym2.mem_map.mp hz1 with ⟨y₁, hy1, rfl⟩
        rcases Sym2.mem_map.mp hz2 with ⟨y₂, hy2, heqy⟩
        cases Sum.inl.inj heqy
        exact Set.disjoint_left.mp
          (hmatch.2 (Finset.mem_preimage.mp ha₁) (Finset.mem_preimage.mp ha₂)
            (fun h ↦ hne (congrArg embL1 (embL.injective h))))
          (Sym2.mem_map.mpr ⟨y₁, hy1, rfl⟩) (Sym2.mem_map.mpr ⟨y₁, hy2, rfl⟩)
    · dsimp only [φ_in]; rw [Finset.card_map, ← Finset.card_map embL, hmap0_of hμ, hcard]
  have hdisj_lr : Disjoint (M₂_in.image φ_in) M₁_right := by
    rw [Finset.disjoint_left]; intro ν hν1 hν2
    rcases Finset.mem_image.mp hν1 with ⟨μ, _, rfl⟩
    rcases Finset.mem_image.mp hν2 with ⟨e', he', heq⟩
    have he'_mem : e' ∈ φ_in μ := heq ▸ Finset.mem_singleton_self e'
    rcases Finset.mem_map.mp he'_mem with ⟨a, _, rfl⟩
    rcases Finset.mem_insert.mp he' with h1 | h2
    · induction a using Sym2.ind with | _ x y => simp [embL1] at h1
    · rcases Finset.mem_map.mp h2 with ⟨b, _, h2'⟩
      induction a using Sym2.ind with | _ x₁ y₁ =>
      induction b using Sym2.ind with | _ x₂ y₂ => simp [embL1, embR] at h2'
  have hinj_in : Set.InjOn φ_in M₂_in := by
    intro μ₁ hμ₁ μ₂ hμ₂ heq
    rw [← hmap0_of hμ₁, ← hmap0_of hμ₂, Finset.map_injective embL1 heq]
  have hle_in : ∀ μ ∈ M₂_in, (1 : ℝ) / (matchingDegreeProd G₂ μ : ℝ) ≤
      (1 : ℝ) / (matchingDegreeProd G₁ (φ_in μ) : ℝ) := by
    intro μ hμ
    have hmatch1 : G₁.IsMatchingSet ((φ_in μ : Finset (Sym2 (V₁ ⊕ V₂))) : Set _) :=
      (mem_matchingFinsets G₁ _).mp
        (Finset.mem_filter.mp (hleft_sub (Finset.mem_image_of_mem φ_in hμ))).1
    have hd_pos1 : (0 : ℝ) < (matchingDegreeProd G₁ (φ_in μ) : ℝ) :=
      Nat.cast_pos.mpr (matchingDegreeProd_pos hmatch1)
    have hd_le : matchingDegreeProd G₁ (φ_in μ) ≤ matchingDegreeProd G₂ μ := by
      let μ0 := μ.preimage embL (fun _ _ _ _ h ↦ embL.injective h)
      calc matchingDegreeProd G₁ (φ_in μ)
          = matchingDegreeProd G₁ (μ0.map embL1) := rfl
        _ ≤ matchingDegreeProd G₂ (μ0.map embL) := by
            rw [matchingDegreeProd_def, matchingDegreeProd_def, Finset.prod_map, Finset.prod_map]
            refine Finset.prod_le_prod fun a _ ↦ ?_
            induction a using Sym2.ind with | _ x y =>
            simp only [embL1, embL, Function.Embedding.coeFn_mk, Sym2.map]
            have hx_le : G₁.degree (.inl x) ≤ G₂.degree (.inl x) := by
              by_cases hxu : x = u
              · subst hxu; rw [degree_graftTree_inl_self, degree_attachLeaves_inl_self]; omega
              · rw [degree_graftTree_inl_of_ne H T₂ hxu v, degree_attachLeaves_inl_of_ne H hxu r]
            have hy_le : G₁.degree (.inl y) ≤ G₂.degree (.inl y) := by
              by_cases hyu : y = u
              · subst hyu; rw [degree_graftTree_inl_self, degree_attachLeaves_inl_self]; omega
              · rw [degree_graftTree_inl_of_ne H T₂ hyu v, degree_attachLeaves_inl_of_ne H hyu r]
            exact Nat.mul_le_mul hx_le hy_le
        _ = matchingDegreeProd G₂ μ := by rw [hmap0_of hμ]
    exact one_div_le_one_div_of_le hd_pos1 (by exact_mod_cast hd_le)
  have hunion_sub : M₂_in.image φ_in ∪ M₁_right ⊆ M₁ := Finset.union_subset hleft_sub hright_sub
  rw [laplacianRatioK_def, laplacianRatioK_def]
  change (∑ μ ∈ M₂, (1 : ℝ) / (matchingDegreeProd G₂ μ : ℝ)) <
    ∑ μ ∈ M₁, (1 : ℝ) / (matchingDegreeProd G₁ μ : ℝ)
  calc (∑ μ ∈ M₂, (1 : ℝ) / (matchingDegreeProd G₂ μ : ℝ))
      = (∑ μ ∈ M₂_in, (1 : ℝ) / (matchingDegreeProd G₂ μ : ℝ)) +
        (∑ μ ∈ M₂_leaf, (1 : ℝ) / (matchingDegreeProd G₂ μ : ℝ)) := hM₂_split
    _ ≤ (∑ μ ∈ M₂_in, (1 : ℝ) / (matchingDegreeProd G₁ (φ_in μ) : ℝ)) +
        thetaCoeff H T₂ u v := by
        rw [hleaf_sum]; exact add_le_add_left (Finset.sum_le_sum hle_in) _
    _ < (∑ μ ∈ M₂_in.image φ_in, (1 : ℝ) / (matchingDegreeProd G₁ μ : ℝ)) +
        (∑ ν ∈ M₁_right, (1 : ℝ) / (matchingDegreeProd G₁ ν : ℝ)) := by
        rw [Finset.sum_image (g := φ_in)
          (f := fun ν ↦ (1 : ℝ) / (matchingDegreeProd G₁ ν : ℝ)) hinj_in, hright_sum]
        linarith
    _ = ∑ ν ∈ M₂_in.image φ_in ∪ M₁_right, (1 : ℝ) / (matchingDegreeProd G₁ ν : ℝ) :=
        (Finset.sum_union hdisj_lr).symm
    _ ≤ ∑ ν ∈ M₁, (1 : ℝ) / (matchingDegreeProd G₁ ν : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hunion_sub (fun _ _ _ ↦ by positivity)

end Lemma2_8_i

end Papers.arxiv_2402_15669
