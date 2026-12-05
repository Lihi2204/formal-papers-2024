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

public import Papers.arxiv_2402_15669.GraphTransformations

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Star Grafting and Pendant-Leaf Merging Inequalities (Lemmas 2.8 (ii) and 2.9)

Formalizes the star-grafting comparison (Lemma 2.8 (ii)) and the two-vertex leaf-merging
strict inequality (Lemma 2.9) from Section 2 of T. Wu, X. Dong, H.-J. Lai, and X. Zeng,
*Solution to an open problem on Laplacian ratio* (`arXiv:2402.15669v1`, CC BY 4.0):

* `degreeProd_attachLeaves`, `degreeProd_graftTree`: degree-product transformation laws.
* `laplacianRatio_graftTree_star_ge_attachLeaves`,
  `laplacianRatio_graftTree_star_gt_attachLeaves`: Lemma 2.8 (ii) (grafting a star at its
  center yields a Laplacian ratio at least as large as attaching all leaves directly to `u`,
  with strict inequality when `1 ≤ H.degree u` and `1 ≤ m`).
* `laplacianRatio_attachLeaves_two_gt_min`: Lemma 2.9 (given a tree `T''` with two distinct
  degree-2 vertices `u` and `v` and integers `1 ≤ t ≤ s`, attaching `s` leaves at `u` and `t`
  leaves at `v` produces a tree `T` with `π(T) > min {π(T₁), π(T₂)}`).

## Source correspondence

* Section 2 (`line 308`): `laplacianRatio_graftTree_star_ge_attachLeaves`,
  `laplacianRatio_graftTree_star_gt_attachLeaves`.
* Section 2 (`lines 440-442`): `laplacianRatio_attachLeaves_two_gt_min`.

## Formalization Notes

* Lemma 2.9 (`lines 611, 622-623, 649-656`): uses the exact Lemma 2.3 identity
  `per L_u(T') = per L_u(T'') + 2t per L_{u,v}(T'')` together with
  `per L_u(T'') ≤ 4 per L_{u,v}(T'')` and the corrected comparison branches (`Δ₁ > 0` when
  `per L_u(T'') ≤ per L_v(T'')` and `Δ₂ > 0` when `per L_v(T'') ≤ per L_u(T'')`).
-/

@[expose] public section

namespace Papers.arxiv_2402_15669

open SimpleGraph Matrix Finset Equiv

/-! ### 1. Degree Products under Leaf Attachment and Tree Grafting -/

section DegreeProductFormulas

variable {V₁ V₂ : Type*} [Fintype V₁] [Fintype V₂]

/-- Degree product after attaching `r` pendant leaves at `u`:
`PD(attachLeaves H u r) * d = PD(H) * (d + r)` whenever `H.degree u = d`. -/
theorem degreeProd_attachLeaves (H : SimpleGraph V₁) [DecidableRel H.Adj] (u : V₁) (r : ℕ)
    {d : ℕ} (hd : H.degree u = d) :
    degreeProd (attachLeaves H u r) * d = degreeProd H * (d + r) := by
  classical
  have h1 : (∏ l : Fin r, (attachLeaves H u r).degree (.inr l)) = 1 :=
    Finset.prod_eq_one fun l _ ↦ degree_attachLeaves_inr H u r l
  have hsplit : (∏ x : V₁, (attachLeaves H u r).degree (.inl x)) * d =
      (∏ x : V₁, H.degree x) * (d + r) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
      degree_attachLeaves_inl_self, hd]
    have herase : (∏ x ∈ Finset.univ.erase u, (attachLeaves H u r).degree (.inl x)) =
        ∏ x ∈ Finset.univ.erase u, H.degree x := by
      refine Finset.prod_congr rfl fun x hx ↦ ?_
      exact degree_attachLeaves_inl_of_ne H (Finset.ne_of_mem_erase hx) r
    rw [herase]
    ring
  rw [degreeProd_def, degreeProd_def, Fintype.prod_sum_type, h1, mul_one]
  exact hsplit

/-- Degree product after grafting `T₂` at `v` onto `H` at `u`:
`PD(graftTree H T₂ u v) * (d_H(u) * d_{T₂}(v)) =
  PD(H) * PD(T₂) * ((d_H(u) + 1) * (d_{T₂}(v) + 1))`. -/
theorem degreeProd_graftTree (H : SimpleGraph V₁) (T₂ : SimpleGraph V₂)
    [DecidableRel H.Adj] [DecidableRel T₂.Adj] (u : V₁) (v : V₂) :
    degreeProd (graftTree H T₂ u v) * (H.degree u * T₂.degree v) =
      degreeProd H * degreeProd T₂ * ((H.degree u + 1) * (T₂.degree v + 1)) := by
  classical
  have hleft : (∏ x : V₁, (graftTree H T₂ u v).degree (.inl x)) * H.degree u =
      (∏ x : V₁, H.degree x) * (H.degree u + 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ u),
      degree_graftTree_inl_self]
    have herase : (∏ x ∈ Finset.univ.erase u, (graftTree H T₂ u v).degree (.inl x)) =
        ∏ x ∈ Finset.univ.erase u, H.degree x :=
      Finset.prod_congr rfl fun x hx ↦
        degree_graftTree_inl_of_ne H T₂ (Finset.ne_of_mem_erase hx) v
    rw [herase]
    ring
  have hright : (∏ y : V₂, (graftTree H T₂ u v).degree (.inr y)) * T₂.degree v =
      (∏ y : V₂, T₂.degree y) * (T₂.degree v + 1) := by
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ v),
      degree_graftTree_inr_self]
    have herase : (∏ y ∈ Finset.univ.erase v, (graftTree H T₂ u v).degree (.inr y)) =
        ∏ y ∈ Finset.univ.erase v, T₂.degree y :=
      Finset.prod_congr rfl fun y hy ↦
        degree_graftTree_inr_of_ne H T₂ u (Finset.ne_of_mem_erase hy)
    rw [herase]
    ring
  rw [degreeProd_def, degreeProd_def, degreeProd_def, Fintype.prod_sum_type]
  calc ((∏ x : V₁, (graftTree H T₂ u v).degree (.inl x)) *
          (∏ y : V₂, (graftTree H T₂ u v).degree (.inr y))) * (H.degree u * T₂.degree v)
      = ((∏ x : V₁, (graftTree H T₂ u v).degree (.inl x)) * H.degree u) *
          ((∏ y : V₂, (graftTree H T₂ u v).degree (.inr y)) * T₂.degree v) := by ring
    _ = ((∏ x : V₁, H.degree x) * (H.degree u + 1)) *
          ((∏ y : V₂, T₂.degree y) * (T₂.degree v + 1)) := by rw [hleft, hright]
    _ = (∏ x : V₁, H.degree x) * (∏ y : V₂, T₂.degree y) *
          ((H.degree u + 1) * (T₂.degree v + 1)) := by ring

end DegreeProductFormulas

/-! ### 2. Lemma 2.8 (ii): Grafting a Star Centered at `v` -/

section Lemma2_8_ii

variable {V₁ : Type*} [Fintype V₁]

/-- Exact formula for `psiCoeff` when `T₂` is a star `starGraph (.inl ())` on `Unit ⊕ Fin m`. -/
lemma psiCoeff_starGraph (H : SimpleGraph V₁) [DecidableRel H.Adj] (u : V₁) (m : ℕ) :
    psiCoeff H (starGraph (Sum.inl () : Unit ⊕ Fin m)) u (.inl ()) =
      (1 : ℝ) / (((H.degree u + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) +
        (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by
  classical
  let S := starGraph (Sum.inl () : Unit ⊕ Fin m)
  have hdeg_v : S.degree (.inl ()) = m := by
    have hset : S.neighborFinset (.inl ()) =
        (Finset.univ : Finset (Fin m)).map ⟨Sum.inr, Sum.inr_injective⟩ := by
      ext (a | i) <;> simp [S, mem_neighborFinset]
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_map, Finset.card_univ, Fintype.card_fin]
  have hdeg_leaf : ∀ i : Fin m, S.degree (.inr i) = 1 := by
    intro i
    have hset : S.neighborFinset (.inr i) = {.inl ()} := by
      ext (a | j) <;> simp [S, mem_neighborFinset]
    rw [← card_neighborFinset_eq_degree, hset, Finset.card_singleton]
  let embStar : Fin m ↪ Sym2 (Unit ⊕ Fin m) :=
    ⟨fun i ↦ s((.inl () : Unit ⊕ Fin m), .inr i), fun i j h ↦ by
      simp only [Sym2.eq_iff, Sum.inr.injEq, reduceCtorEq, and_false, or_false] at h
      exact h.2⟩
  have hedge_set : ∀ inst,
      @SimpleGraph.edgeFinset _ (starGraph (Sum.inl () : Unit ⊕ Fin m)) inst =
        (Finset.univ : Finset (Fin m)).map embStar := by
    intro inst
    ext e
    induction e using Sym2.ind with | _ x y =>
    rw [mem_edgeFinset, Finset.mem_map]
    rcases x with a | i <;> rcases y with b | j
    · simp only [Sym2.mk_isDiag_iff, notMem_edgeSet_of_isDiag, mem_univ, true_and, false_iff,
        not_exists]
      intro k h; change s((.inl () : Unit ⊕ Fin m), .inr k) = _ at h
      rw [Sym2.eq_iff] at h; simp at h
    · simp only [mem_edgeSet, starGraph_adj, ne_eq, reduceCtorEq, not_false_eq_true, or_false,
        and_self, mem_univ, true_and, true_iff]
      exact ⟨j, rfl⟩
    · simp only [mem_edgeSet, starGraph_adj, ne_eq, reduceCtorEq, not_false_eq_true, or_true,
        and_self, mem_univ, true_and, true_iff]
      exact ⟨i, Sym2.eq_swap⟩
    · simp only [mem_edgeSet, starGraph_adj, ne_eq, Sum.inr.injEq, reduceCtorEq, or_self,
        and_false, mem_univ, true_and, false_iff, not_exists]
      intro k h; change s((.inl () : Unit ⊕ Fin m), .inr k) = _ at h
      rw [Sym2.eq_iff] at h; simp at h
  have hd_center : ∀ inst,
      @SimpleGraph.degree _ (starGraph (Sum.inl () : Unit ⊕ Fin m)) (.inl ()) inst = m :=
    fun inst ↦ by convert hdeg_v
  rw [psiCoeff_def, degree_graftTree_inl_self, degree_graftTree_inr_self, hd_center _, hedge_set _,
    Finset.sum_map]
  have hterm : ∀ i : Fin m,
      (1 : ℝ) / (matchingDegreeProd
        (graftTree H (starGraph (Sum.inl () : Unit ⊕ Fin m)) u (.inl ()))
        {(embStar i).map Sum.inr} : ℝ) =
      (1 : ℝ) / ((m + 1 : ℕ) : ℝ) := by
    intro i
    change (1 : ℝ) / (matchingDegreeProd
      (graftTree H (starGraph (Sum.inl () : Unit ⊕ Fin m)) u (.inl ()))
      {s((.inr (.inl ()) : V₁ ⊕ (Unit ⊕ Fin m)), .inr (.inr i))} : ℝ) = _
    rw [matchingDegreeProd_singleton]
    have hd0 : ∀ inst1 inst2,
        @SimpleGraph.degree _ (graftTree H (starGraph (Sum.inl () : Unit ⊕ Fin m)) u (.inl ()))
          (.inr (.inl ())) inst1 =
        @SimpleGraph.degree _ (starGraph (Sum.inl () : Unit ⊕ Fin m)) (Sum.inl ()) inst2 + 1 :=
      fun inst1 inst2 ↦ by
        convert degree_graftTree_inr_self H (starGraph (Sum.inl () : Unit ⊕ Fin m)) u (Sum.inl ())
    have hd_inr : ∀ inst1 inst2,
        @SimpleGraph.degree _ (graftTree H (starGraph (Sum.inl () : Unit ⊕ Fin m)) u (.inl ()))
          (.inr (.inr i)) inst1 =
        @SimpleGraph.degree _ (starGraph (Sum.inl () : Unit ⊕ Fin m)) (Sum.inr i) inst2 :=
      fun inst1 inst2 ↦ by
        convert degree_graftTree_inr_of_ne H (starGraph (Sum.inl () : Unit ⊕ Fin m)) u
          Sum.inr_ne_inl
    rw [hd0 _ inferInstance, hd_inr _ inferInstance]
    have hd1 : ∀ inst,
        @SimpleGraph.degree _ (starGraph (Sum.inl () : Unit ⊕ Fin m)) (.inl ()) inst = m :=
      fun inst ↦ by convert hdeg_v
    have hd2 : ∀ inst,
        @SimpleGraph.degree _ (starGraph (Sum.inl () : Unit ⊕ Fin m)) (.inr i) inst = 1 :=
      fun inst ↦ by convert hdeg_leaf i
    rw [hd1 _, hd2 _, mul_one]
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Exact formula for `thetaCoeff` when `T₂` is a star `starGraph (.inl ())` on `Unit ⊕ Fin m`. -/
lemma thetaCoeff_starGraph (H : SimpleGraph V₁) [DecidableRel H.Adj] (u : V₁) (m : ℕ) :
    thetaCoeff H (starGraph (Sum.inl () : Unit ⊕ Fin m)) u (.inl ()) =
      ((m + 1 : ℕ) : ℝ) / ((H.degree u + m + 1 : ℕ) : ℝ) := by
  classical
  rw [thetaCoeff_def, degree_graftTree_inl_self]
  have hcard : Fintype.card (Unit ⊕ Fin m) = m + 1 := by simp; omega
  rw [hcard]
  congr 2
  omega

/-- Lemma 2.8 (ii) (`line 308`): if `T_r` is a star `S_{m+1}` centered at `v`, then
`π(graftTree H S_{m+1} u v) ≥ π(attachLeaves H u (m + 1))`. -/
theorem laplacianRatio_graftTree_star_ge_attachLeaves {H : SimpleGraph V₁} (hH : H.IsTree)
    (u : V₁) (m : ℕ) :
    laplacianRatio (attachLeaves H u (m + 1)) ≤
      laplacianRatio (graftTree H (starGraph (Sum.inl () : Unit ⊕ Fin m)) u (.inl ())) := by
  classical
  have hcard : Fintype.card (Unit ⊕ Fin m) = m + 1 := by simp; omega
  have hS_tree : (starGraph (Sum.inl () : Unit ⊕ Fin m)).IsTree := SimpleGraph.isTree_starGraph _
  rw [← hcard]
  refine laplacianRatio_graftTree_ge_attachLeaves_of_psi_ge_theta hH hS_tree u (.inl ()) ?_
  rw [psiCoeff_starGraph, thetaCoeff_starGraph]
  have hd_pos : (0 : ℝ) < ((H.degree u + 1 : ℕ) : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hdm_pos : (0 : ℝ) < ((H.degree u + m + 1 : ℕ) : ℝ) := by positivity
  have hsum :
      1 / (((H.degree u + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) +
        ((m : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) =
      (1 + ((H.degree u + 1 : ℕ) : ℝ) * ((m : ℕ) : ℝ)) /
        (((H.degree u + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
    field_simp
  rw [hsum, div_le_div_iff₀ hdm_pos (mul_pos hd_pos hm_pos)]
  push_cast
  have hid :
      ((m : ℝ) + 1) * (((H.degree u : ℝ) + 1) * ((m : ℝ) + 1)) +
        (m : ℝ) * ((H.degree u : ℝ) ^ 2) =
      (1 + ((H.degree u : ℝ) + 1) * (m : ℝ)) *
        ((H.degree u : ℝ) + (m : ℝ) + 1) := by ring
  have hnn : (0 : ℝ) ≤ (m : ℝ) * ((H.degree u : ℝ) ^ 2) := by positivity
  exact (le_add_of_nonneg_right hnn).trans_eq hid

/-- Strict form of Lemma 2.8 (ii): when `1 ≤ H.degree u` (i.e. `d_{G₁}(u) ≥ 2`) and `1 ≤ m`,
`π(attachLeaves H u (m + 1)) < π(graftTree H S_{m+1} u v)` strictly. -/
theorem laplacianRatio_graftTree_star_gt_attachLeaves {H : SimpleGraph V₁} [DecidableRel H.Adj]
    (hH : H.IsTree) {u : V₁} (hdegu : 1 ≤ H.degree u) {m : ℕ} (hm : 1 ≤ m) :
    laplacianRatio (attachLeaves H u (m + 1)) <
      laplacianRatio (graftTree H (starGraph (Sum.inl () : Unit ⊕ Fin m)) u (.inl ())) := by
  classical
  have hcard : Fintype.card (Unit ⊕ Fin m) = m + 1 := by simp; omega
  have hS_tree : (starGraph (Sum.inl () : Unit ⊕ Fin m)).IsTree := SimpleGraph.isTree_starGraph _
  rw [← hcard]
  refine laplacianRatio_graftTree_gt_attachLeaves_of_psi_gt_theta hH hS_tree (by omega) u (.inl ())
    ?_
  rw [psiCoeff_starGraph, thetaCoeff_starGraph]
  have hd_pos : (0 : ℝ) < ((H.degree u + 1 : ℕ) : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
  have hdm_pos : (0 : ℝ) < ((H.degree u + m + 1 : ℕ) : ℝ) := by positivity
  have hsum :
      1 / (((H.degree u + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) +
        ((m : ℕ) : ℝ) / ((m + 1 : ℕ) : ℝ) =
      (1 + ((H.degree u + 1 : ℕ) : ℝ) * ((m : ℕ) : ℝ)) /
        (((H.degree u + 1 : ℕ) : ℝ) * ((m + 1 : ℕ) : ℝ)) := by
    field_simp
  rw [hsum, div_lt_div_iff₀ hdm_pos (mul_pos hd_pos hm_pos)]
  push_cast
  have hid :
      ((m : ℝ) + 1) * (((H.degree u : ℝ) + 1) * ((m : ℝ) + 1)) +
        (m : ℝ) * ((H.degree u : ℝ) ^ 2) =
      (1 + ((H.degree u : ℝ) + 1) * (m : ℝ)) *
        ((H.degree u : ℝ) + (m : ℝ) + 1) := by ring
  have hm_pos' : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hd_pos' : (0 : ℝ) < (H.degree u : ℝ) := Nat.cast_pos.mpr hdegu
  have hpos : (0 : ℝ) < (m : ℝ) * ((H.degree u : ℝ) ^ 2) := by positivity
  exact (lt_add_of_pos_right _ hpos).trans_eq hid

end Lemma2_8_ii

/-! ### 3. Minor-Expansion Bounds and Lemma 2.9 (Leaf Merging at Two Degree-2 Vertices) -/

section Lemma2_9

variable {V : Type*} [Fintype V]

private lemma lapMinorPerm_attachLeaves_inl_pair (R : Type*) [CommRing R]
    {G : SimpleGraph V} (hG : G.IsTree) (u v : V) (t : ℕ) :
    lapMinorPerm R (attachLeaves G v t) {.inl u, .inl v} = lapMinorPerm R G {u, v} := by
  classical
  induction t with
  | zero =>
    let e : attachLeaves G v 0 ≃g G :=
      { toFun := fun x ↦ match x with | .inl a => a | .inr k => Fin.elim0 k
        invFun := .inl
        left_inv := fun x ↦ match x with | .inl _ => rfl | .inr k => Fin.elim0 k
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by
          rintro (a | k) (b | l)
          · simp
          · exact Fin.elim0 l
          · exact Fin.elim0 k
          · exact Fin.elim0 k }
    have h1 := Iso.lapMinorPerm_eq (R := R) e {.inl u, .inl v}
    have hset' : (e '' ({.inl u, .inl v} : Set (V ⊕ Fin 0))) = {u, v} := by
      ext a; simp [e]
    rwa [hset'] at h1
  | succ s ihs =>
    let Gs := attachLeaves G v s
    let Gs1 := attachLeaves G v (s + 1)
    let ws : V ⊕ Fin (s + 1) := .inr (Fin.last s)
    have hGs1_acyc : Gs1.IsAcyclic := (isTree_attachLeaves hG v (s + 1)).isAcyclic
    have hws_not : ws ∉ ({.inl u, .inl v} : Set (V ⊕ Fin (s + 1))) := by simp [ws]
    have hleaf_exp : lapMinorPerm R Gs1 {.inl u, .inl v} =
        lapMinorPerm R Gs1 (insert ws {.inl u, .inl v}) := by
      rw [IsAcyclic.lapMinorPerm_eq_degree_mul_add_sum hGs1_acyc (R := R) {.inl u, .inl v} hws_not]
      have hdeg_ws : Gs1.degree ws = 1 := degree_attachLeaves_inr G v (s + 1) (Fin.last s)
      rw [hdeg_ws, Nat.cast_one, one_mul, add_eq_left]
      refine Finset.sum_eq_zero fun z hz ↦ ?_
      simp only [Finset.mem_filter, mem_neighborFinset, Set.mem_insert_iff,
        Set.mem_singleton_iff, not_or, ws] at hz
      rcases z with a | l
      · simp only [Gs1, attachLeaves_adj_inr_inl] at hz
        exact absurd (congrArg Sum.inl hz.1) hz.2.2
      · simp [Gs1] at hz
    have hnbh : ∀ x : V ⊕ Fin (s + 1),
        x ∉ insert ws ({.inl u, .inl v} : Set (V ⊕ Fin (s + 1))) → ¬ Gs1.Adj x ws := by
      intro x hx hadj
      rcases x with a | l
      · simp only [Gs1, ws, attachLeaves_adj_inl_inr] at hadj
        exact hx (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (hadj ▸ rfl)))
      · simp only [Gs1, ws, attachLeaves_adj_inr_inr] at hadj
    have hind := lapMinorPerm_induce_ne (R := R) Gs1 ws {.inl u, .inl v} hnbh
    let eDel : Gs1.induce {x : V ⊕ Fin (s + 1) | x ≠ ws} ≃g Gs :=
      { toFun := fun x ↦ match hx : x.1 with
          | .inl a => .inl a
          | .inr k => .inr ⟨k.1, by
              have hne : k ≠ Fin.last s := fun h ↦ x.2 (hx.trans (congrArg Sum.inr h))
              have hk : k.1 ≠ s := fun h ↦ hne (Fin.ext h)
              omega⟩
        invFun := fun x ↦ match x with
          | .inl a => ⟨.inl a, Sum.inl_ne_inr⟩
          | .inr k => ⟨.inr k.castSucc, fun h ↦ by
              have hk := congrArg Fin.val (Sum.inr.inj h)
              simp at hk; omega⟩
        left_inv := fun x ↦ by rcases x with ⟨a | k, hx⟩ <;> rfl
        right_inv := fun x ↦ by rcases x with a | k <;> rfl
        map_rel_iff' := by
          rintro ⟨a | k, ha⟩ ⟨b | l, hb⟩ <;> simp [Gs1, Gs] }
    have h1 := Iso.lapMinorPerm_eq (R := R) eDel
      {x : {x : V ⊕ Fin (s + 1) | x ≠ ws} | x.1 ∈ ({.inl u, .inl v} : Set _)}
    have hset1 : (eDel '' {x : {x : V ⊕ Fin (s + 1) | x ≠ ws} |
        x.1 ∈ ({.inl u, .inl v} : Set _)}) = {.inl u, .inl v} := by
      ext z
      simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
        eDel]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨a | k, hne⟩, (h | h), rfl⟩
        · simp [Sum.inl.inj h]
        · simp [Sum.inl.inj h]
        · exact absurd h Sum.inr_ne_inl
        · exact absurd h Sum.inr_ne_inl
      · rintro (rfl | rfl)
        · exact ⟨⟨.inl u, Sum.inl_ne_inr⟩, Or.inl rfl, rfl⟩
        · exact ⟨⟨.inl v, Sum.inl_ne_inr⟩, Or.inr rfl, rfl⟩
    dsimp only [Gs1, Gs, ws] at hleaf_exp hind h1
    rw [hset1] at h1
    exact hleaf_exp.trans (hind.symm.trans (h1.trans ihs))

/-- Deleting `.inl u` (`u ≠ v`) from `attachLeaves G v t` leaves `t` pendant leaves attached to
`.inl v`, so `per L_{.inl u}(attachLeaves G v t) = per L_u(G) + 2 t per L_{u, v}(G)`. -/
theorem lapMinorPerm_attachLeaves_inl_of_ne (R : Type*) [CommRing R]
    {G : SimpleGraph V} (hG : G.IsTree) {u v : V} (huv : u ≠ v) (t : ℕ) :
    lapMinorPerm R (attachLeaves G v t) {.inl u} =
      lapMinorPerm R G {u} + 2 * (t : R) * lapMinorPerm R G {u, v} := by
  classical
  induction t with
  | zero =>
    let e : attachLeaves G v 0 ≃g G :=
      { toFun := fun x ↦ match x with | .inl a => a | .inr k => Fin.elim0 k
        invFun := .inl
        left_inv := fun x ↦ match x with | .inl _ => rfl | .inr k => Fin.elim0 k
        right_inv := fun _ ↦ rfl
        map_rel_iff' := by
          rintro (a | k) (b | l)
          · simp
          · exact Fin.elim0 l
          · exact Fin.elim0 k
          · exact Fin.elim0 k }
    have h1 := Iso.lapMinorPerm_eq (R := R) e {.inl u}
    have hset : (e '' ({.inl u} : Set (V ⊕ Fin 0))) = {u} := by ext a; simp [e]
    rw [hset] at h1
    simp [h1]
  | succ t ih =>
    let Gt := attachLeaves G v t
    let Gt1 := attachLeaves G v (t + 1)
    let w : V ⊕ Fin (t + 1) := .inr (Fin.last t)
    have hGt1_acyc : Gt1.IsAcyclic := (isTree_attachLeaves hG v (t + 1)).isAcyclic
    have hw_not : w ∉ ({.inl u} : Set (V ⊕ Fin (t + 1))) := by simp [w]
    rw [IsAcyclic.lapMinorPerm_eq_degree_mul_add_sum hGt1_acyc (R := R) {.inl u} hw_not]
    have hdeg_w : Gt1.degree w = 1 := degree_attachLeaves_inr G v (t + 1) (Fin.last t)
    rw [hdeg_w, Nat.cast_one, one_mul]
    rw [Finset.sum_eq_single (Sum.inl v)]
    · have hminor_Gt : lapMinorPerm R Gt {.inl v, .inl u} = lapMinorPerm R G {u, v} := by
        rw [Set.pair_comm]
        exact lapMinorPerm_attachLeaves_inl_pair R hG u v t
      have hterm1 : lapMinorPerm R Gt1 (insert w {.inl u}) =
          lapMinorPerm R Gt {.inl u} + lapMinorPerm R G {u, v} := by
        let eSub : {x : V ⊕ Fin (t + 1) // x ∉ insert w ({.inl u} : Set (V ⊕ Fin (t + 1)))} ≃
            {x : V ⊕ Fin t // x ∉ ({.inl u} : Set (V ⊕ Fin t))} :=
          { toFun := fun x ↦
              match hx : x.1 with
              | .inl a => ⟨.inl a, fun h ↦ x.2 (Set.mem_insert_of_mem _
                  (hx.trans (congrArg Sum.inl (Sum.inl.inj (Set.mem_singleton_iff.mp h)))))⟩
              | .inr k => ⟨.inr ⟨k.1, by
                  have hne : k ≠ Fin.last t := fun h ↦ x.2 (Set.mem_insert_iff.mpr
                    (Or.inl (hx.trans (congrArg Sum.inr h))))
                  have hk : k.1 ≠ t := fun h ↦ hne (Fin.ext h)
                  omega⟩, Sum.inr_ne_inl⟩
            invFun := fun y ↦
              match hy : y.1 with
              | .inl a => ⟨.inl a, by
                  rintro (h1 | h2)
                  · exact Sum.inl_ne_inr h1
                  · exact y.2 (hy.trans
                      (congrArg Sum.inl (Sum.inl.inj (Set.mem_singleton_iff.mp h2))))⟩
              | .inr k => ⟨.inr k.castSucc, by
                  rintro (h1 | h2)
                  · have hk := congrArg Fin.val (Sum.inr.inj h1)
                    simp at hk
                    omega
                  · exact Sum.inr_ne_inl h2⟩
            left_inv := fun x ↦ by rcases x with ⟨a | k, hx⟩ <;> rfl
            right_inv := fun y ↦ by rcases y with ⟨a | k, hy⟩ <;> rfl }
        have hv_not : (.inl v : V ⊕ Fin t) ∉ ({.inl u} : Set (V ⊕ Fin t)) := by
          simp [huv.symm]
        have hupd : ((lapMinor R Gt {.inl u}).updateRow ⟨.inl v, hv_not⟩
            (fun y ↦ lapMinor R Gt {.inl u} ⟨.inl v, hv_not⟩ y +
              if y = ⟨.inl v, hv_not⟩ then 1 else 0)).permanent =
            lapMinorPerm R Gt {.inl u} + lapMinorPerm R G {u, v} := by
          have h0 := lapMinorPerm_update_diag (R := R) Gt {.inl u} hv_not 1
          rw [one_mul, hminor_Gt] at h0
          convert h0
        rw [← hupd, lapMinorPerm_eq_permanent, Matrix.permanent, Matrix.permanent]
        refine Finset.sum_bij (fun σ _ ↦ Equiv.permCongr eSub σ)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ (Equiv.permCongr eSub).injective h)
          (fun π _ ↦ ⟨(Equiv.permCongr eSub).symm π, Finset.mem_univ _,
            Equiv.apply_symm_apply _ _⟩)
          fun σ _ ↦ ?_
        refine Finset.prod_bij (fun x _ ↦ eSub x)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ eSub.injective h)
          (fun y _ ↦ ⟨eSub.symm y, Finset.mem_univ _, eSub.apply_symm_apply _⟩)
          fun x _ ↦ ?_
        simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply]
        by_cases hrow : eSub (σ x) = ⟨.inl v, hv_not⟩
        · simp only [Matrix.updateRow_apply, hrow, ↓reduceIte]
          have hσv : (σ x).1 = .inl v := by
            rcases hσ : σ x with ⟨b | l, hσm⟩
            · have h1 := congrArg Subtype.val hrow
              simp only [eSub, hσ] at h1
              exact congrArg Sum.inl (Sum.inl.inj h1)
            · simp only [eSub, hσ] at hrow
              exact absurd (congrArg Subtype.val hrow) Sum.inr_ne_inl
          by_cases hσx : σ x = x
          · have heSubx : eSub x = ⟨.inl v, hv_not⟩ := hσx ▸ hrow
            have hxv : x.1 = .inl v := hσx ▸ hσv
            simp only [lapMinor_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
              SimpleGraph.adjMatrix, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply,
              hσx, hxv, heSubx, ↓reduceIte, SimpleGraph.irrefl, sub_zero]
            dsimp only [Gt1, Gt]
            rw [degree_attachLeaves_inl_self, degree_attachLeaves_inl_self]
            push_cast; ring
          · have heSubx_ne : eSub x ≠ ⟨.inl v, hv_not⟩ :=
              fun h ↦ hσx (eSub.injective (hrow.trans h.symm))
            have hxv_ne : x.1 ≠ .inl v := fun h ↦ hσx (Subtype.ext (hσv.trans h.symm))
            simp only [lapMinor_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
              SimpleGraph.adjMatrix, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply,
              hσv, heSubx_ne, ↓reduceIte, add_zero]
            rcases x with ⟨a | k, hx⟩
            · have hav : v ≠ a := fun h ↦ hxv_ne (congrArg Sum.inl h.symm)
              simp [eSub, Gt1, Gt, hav]
            · simp [eSub, Gt1, Gt]
        · simp only [Matrix.updateRow_apply, hrow, ↓reduceIte]
          have hσ_ne_v : (σ x).1 ≠ .inl v := by
            intro h
            rcases hσ : σ x with ⟨b | l, hσm⟩
            · simp only [hσ] at h
              cases Sum.inl.inj h
              exact hrow (Subtype.ext (by simp [eSub, hσ]))
            · simp only [hσ] at h
              exact Sum.inr_ne_inl h
          by_cases hσx : σ x = x
          · have hxv_ne : x.1 ≠ .inl v := hσx ▸ hσ_ne_v
            simp only [lapMinor_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
              SimpleGraph.adjMatrix, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply,
              hσx, ↓reduceIte, SimpleGraph.irrefl, sub_zero]
            rcases x with ⟨a | k, hx⟩
            · have hav : a ≠ v := fun h ↦ hxv_ne (congrArg Sum.inl h)
              change ((attachLeaves G v (t + 1)).degree (.inl a) : R) =
                ((attachLeaves G v t).degree (.inl a) : R)
              rw [degree_attachLeaves_inl_of_ne G hav (t + 1),
                degree_attachLeaves_inl_of_ne G hav t]
            · change ((attachLeaves G v (t + 1)).degree (.inr k) : R) =
                ((attachLeaves G v t).degree (.inr ⟨k.1, _⟩) : R)
              rw [degree_attachLeaves_inr G v (t + 1), degree_attachLeaves_inr G v t]
          · have hne_σ : (σ x).1 ≠ x.1 := fun h ↦ hσx (Subtype.ext h)
            have hne_e : (eSub (σ x)).1 ≠ (eSub x).1 :=
              fun h ↦ hσx (eSub.injective (Subtype.ext h))
            simp only [lapMinor_apply, SimpleGraph.lapMatrix, SimpleGraph.degMatrix,
              SimpleGraph.adjMatrix, Matrix.sub_apply, Matrix.diagonal_apply, Matrix.of_apply,
              hne_σ, hne_e, ↓reduceIte]
            rcases hσ : σ x with ⟨b | l, hσm⟩ <;> rcases x with ⟨a | k, hx⟩ <;>
              simp [eSub, Gt1, Gt]
      have hterm2 : lapMinorPerm R Gt1 (insert (.inl v) (insert w {.inl u})) =
          lapMinorPerm R G {u, v} := by
        have hset_pair : insert (.inl v) (insert w ({.inl u} : Set (V ⊕ Fin (t + 1)))) =
            insert w ({.inl u, .inl v} : Set (V ⊕ Fin (t + 1))) := by
          ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto
        rw [hset_pair]
        have hnbh : ∀ x : V ⊕ Fin (t + 1),
            x ∉ insert w ({.inl u, .inl v} : Set (V ⊕ Fin (t + 1))) → ¬ Gt1.Adj x w := by
          intro x hx hadj
          rcases x with a | l
          · have ha : a = v := by
              simp only [Gt1, w, attachLeaves_adj_inl_inr] at hadj
              exact hadj
            exact hx (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (ha ▸ rfl)))
          · simp only [Gt1, w, attachLeaves_adj_inr_inr] at hadj
        have hind := lapMinorPerm_induce_ne (R := R) Gt1 w {.inl u, .inl v} hnbh
        let eDel : Gt1.induce {x : V ⊕ Fin (t + 1) | x ≠ w} ≃g Gt :=
          { toFun := fun x ↦ match hx : x.1 with
              | .inl a => .inl a
              | .inr k => .inr ⟨k.1, by
                  have hne : k ≠ Fin.last t := fun h ↦ x.2 (hx.trans (congrArg Sum.inr h))
                  have hk : k.1 ≠ t := fun h ↦ hne (Fin.ext h)
                  omega⟩
            invFun := fun x ↦ match x with
              | .inl a => ⟨.inl a, Sum.inl_ne_inr⟩
              | .inr k => ⟨.inr k.castSucc, fun h ↦ by
                  have hk := congrArg Fin.val (Sum.inr.inj h)
                  simp at hk; omega⟩
            left_inv := fun x ↦ by rcases x with ⟨a | k, hx⟩ <;> rfl
            right_inv := fun x ↦ by rcases x with a | k <;> rfl
            map_rel_iff' := by
              rintro ⟨a | k, ha⟩ ⟨b | l, hb⟩ <;> simp [Gt1, Gt] }
        have h1 := Iso.lapMinorPerm_eq (R := R) eDel
          {x : {x : V ⊕ Fin (t + 1) | x ≠ w} | x.1 ∈ ({.inl u, .inl v} : Set _)}
        have hset1 : (eDel '' {x : {x : V ⊕ Fin (t + 1) | x ≠ w} |
            x.1 ∈ ({.inl u, .inl v} : Set _)}) = {.inl u, .inl v} := by
          ext z
          simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff,
            eDel]
          refine ⟨?_, ?_⟩
          · rintro ⟨⟨a | k, hne⟩, (h | h), rfl⟩
            · simp [Sum.inl.inj h]
            · simp [Sum.inl.inj h]
            · exact absurd h Sum.inr_ne_inl
            · exact absurd h Sum.inr_ne_inl
          · rintro (rfl | rfl)
            · exact ⟨⟨.inl u, Sum.inl_ne_inr⟩, Or.inl rfl, rfl⟩
            · exact ⟨⟨.inl v, Sum.inl_ne_inr⟩, Or.inr rfl, rfl⟩
        dsimp only [Gt1, Gt, w] at hind h1
        rw [hset1] at h1
        exact hind.symm.trans (h1.trans (lapMinorPerm_attachLeaves_inl_pair R hG u v t))
      rw [hterm1, hterm2, ih]
      push_cast
      ring
    · intro z hz hne
      simp only [Finset.mem_filter, mem_neighborFinset, Set.mem_singleton_iff, w] at hz
      rcases z with a | l
      · simp only [Gt1, attachLeaves_adj_inr_inl] at hz
        exact absurd (congrArg Sum.inl hz.1) hne
      · simp [Gt1] at hz
    · intro hnot
      exfalso
      apply hnot
      simp [Finset.mem_filter, mem_neighborFinset, Gt1, w, huv.symm]

/-- Upper bound at a degree-2 vertex `v ∉ S` of a tree `T`:
`per L_S(T) ≤ 4 * per L_{insert v S}(T)`. -/
theorem lapMinorPerm_le_four_mul_insert {T : SimpleGraph V} [DecidableRel T.Adj] (hT : T.IsTree)
    (S : Set V) {v : V} (hv : v ∉ S) (hdeg : T.degree v = 2) :
    lapMinorPerm ℝ T S ≤ 4 * lapMinorPerm ℝ T (insert v S) := by
  classical
  have hins_nn : ∀ (x : V) (U : Set V), 0 ≤ lapMinorPerm ℝ T (insert x U) := fun x U ↦
    (IsTree.lapMinorPerm_pos_of_nonempty hT ⟨x, Set.mem_insert x U⟩).le
  rw [IsAcyclic.lapMinorPerm_eq_degree_mul_add_sum hT.isAcyclic (R := ℝ) S hv, hdeg,
    Nat.cast_ofNat]
  have hterm : ∀ w ∈ (T.neighborFinset v).filter (fun w ↦ w ∉ S),
      lapMinorPerm ℝ T (insert w (insert v S)) ≤ lapMinorPerm ℝ T (insert v S) := by
    intro w hw
    have hw_nbh : T.Adj v w := (mem_neighborFinset T v w).mp (Finset.mem_filter.mp hw).1
    have hw_notS : w ∉ S := (Finset.mem_filter.mp hw).2
    have hw_not : w ∉ insert v S := by
      simp only [Set.mem_insert_iff, not_or]
      exact ⟨(T.ne_of_adj hw_nbh).symm, hw_notS⟩
    have hdeg_w : (1 : ℝ) ≤ (T.degree w : ℝ) := by
      exact_mod_cast (SimpleGraph.degree_pos_iff_exists_adj T w).mpr ⟨v, hw_nbh.symm⟩
    rw [IsAcyclic.lapMinorPerm_eq_degree_mul_add_sum hT.isAcyclic (R := ℝ) (insert v S) hw_not]
    have hsum_nn : 0 ≤ ∑ z ∈ (T.neighborFinset w).filter (fun z ↦ z ∉ insert v S),
        lapMinorPerm ℝ T (insert z (insert w (insert v S))) :=
      Finset.sum_nonneg fun z _ ↦ hins_nn z _
    have h1 : lapMinorPerm ℝ T (insert w (insert v S)) ≤
        (T.degree w : ℝ) * lapMinorPerm ℝ T (insert w (insert v S)) := by
      simpa using mul_le_mul_of_nonneg_right hdeg_w (hins_nn w _)
    have h2 := le_add_of_le_of_nonneg h1 hsum_nn
    convert h2
  have hcard_le : ((T.neighborFinset v).filter (fun w ↦ w ∉ S)).card ≤ 2 := by
    calc ((T.neighborFinset v).filter (fun w ↦ w ∉ S)).card
        ≤ (T.neighborFinset v).card := Finset.card_filter_le _ _
      _ = T.degree v := card_neighborFinset_eq_degree T v
      _ = 2 := hdeg
  have hsum_le :
      (∑ w ∈ (T.neighborFinset v).filter (fun w ↦ w ∉ S),
        lapMinorPerm ℝ T (insert w (insert v S))) ≤
      2 * lapMinorPerm ℝ T (insert v S) := by
    calc (∑ w ∈ (T.neighborFinset v).filter (fun w ↦ w ∉ S),
          lapMinorPerm ℝ T (insert w (insert v S)))
        ≤ ∑ _w ∈ (T.neighborFinset v).filter (fun w ↦ w ∉ S),
            lapMinorPerm ℝ T (insert v S) := Finset.sum_le_sum hterm
      _ = (((T.neighborFinset v).filter (fun w ↦ w ∉ S)).card : ℝ) *
            lapMinorPerm ℝ T (insert v S) := by simp
      _ ≤ 2 * lapMinorPerm ℝ T (insert v S) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (hins_nn v S)
  linarith

/-- Strict upper bound `per L(T) < 4 * per L_u(T)` when `T` is a tree containing two distinct
degree-2 vertices `u ≠ v`. -/
private lemma permanent_lapMatrix_lt_four_mul_minor [DecidableEq V] {T : SimpleGraph V}
    [DecidableRel T.Adj] (hT : T.IsTree)
    {u v : V} (huv : u ≠ v) (hdegu : T.degree u = 2) (hdegv : T.degree v = 2) :
    (T.lapMatrix ℝ).permanent < 4 * lapMinorPerm ℝ T {u} := by
  classical
  have hins_nn : ∀ (x : V) (U : Set V), 0 ≤ lapMinorPerm ℝ T (insert x U) := fun x U ↦
    (IsTree.lapMinorPerm_pos_of_nonempty hT ⟨x, Set.mem_insert x U⟩).le
  obtain ⟨p0⟩ := hT.connected u v
  let p := p0.bypass
  have hp : p.IsPath := Walk.bypass_isPath p0
  have hex_w : ∃ w ∈ T.neighborFinset u, 2 ≤ T.degree w := by
    rcases hp_eq : p with _ | ⟨huw, q⟩
    · exact absurd rfl huv
    · rename_i w
      refine ⟨w, (mem_neighborFinset T u w).mpr huw, ?_⟩
      by_cases hwv : w = v
      · subst hwv; omega
      · rcases hq_eq : q with _ | ⟨hwz, r⟩
        · exact absurd rfl hwv
        · rename_i z
          have hnodup : (Walk.cons huw (Walk.cons hwz r)).support.Nodup := by
            rw [← hq_eq, ← hp_eq]
            exact hp.support_nodup
          simp only [Walk.support_cons, List.nodup_cons, List.mem_cons, not_or] at hnodup
          have hne_uz : u ≠ z := fun h ↦ hnodup.1.2 (h ▸ Walk.start_mem_support r)
          have hsub : ({u, z} : Finset V) ⊆ T.neighborFinset w := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with hxu | hxz
            · rw [hxu]; exact (mem_neighborFinset T w u).mpr huw.symm
            · rw [hxz]; exact (mem_neighborFinset T w z).mpr hwz
          calc 2 = ({u, z} : Finset V).card := (Finset.card_pair hne_uz).symm
            _ ≤ (T.neighborFinset w).card := Finset.card_le_card hsub
            _ = T.degree w := card_neighborFinset_eq_degree T w
  obtain ⟨w₀, hw₀_mem, hw₀_deg⟩ := hex_w
  rw [IsAcyclic.permanent_lapMatrix_eq_degree_mul_add_sum hT.isAcyclic (R := ℝ) u, hdegu,
    Nat.cast_ofNat]
  have hbound_all : ∀ w ∈ T.neighborFinset u, lapMinorPerm ℝ T {w, u} ≤ lapMinorPerm ℝ T {u} := by
    intro w hw
    have hw_nbh : T.Adj u w := (mem_neighborFinset T u w).mp hw
    have hw_not : w ∉ ({u} : Set V) := by simp [(T.ne_of_adj hw_nbh).symm]
    have hdeg_w : (1 : ℝ) ≤ (T.degree w : ℝ) := by
      exact_mod_cast (SimpleGraph.degree_pos_iff_exists_adj T w).mpr ⟨u, hw_nbh.symm⟩
    rw [IsAcyclic.lapMinorPerm_eq_degree_mul_add_sum hT.isAcyclic (R := ℝ) {u} hw_not]
    have hsum_nn : 0 ≤ ∑ z ∈ (T.neighborFinset w).filter (fun z ↦ z ∉ ({u} : Set V)),
        lapMinorPerm ℝ T (insert z (insert w {u})) :=
      Finset.sum_nonneg fun z _ ↦ hins_nn z _
    have h1 : lapMinorPerm ℝ T {w, u} ≤ (T.degree w : ℝ) * lapMinorPerm ℝ T {w, u} := by
      simpa using mul_le_mul_of_nonneg_right hdeg_w (hins_nn w _)
    have h2 := le_add_of_le_of_nonneg h1 hsum_nn
    convert h2
  have hbound_w₀ : 2 * lapMinorPerm ℝ T {w₀, u} ≤ lapMinorPerm ℝ T {u} := by
    have hw₀_nbh : T.Adj u w₀ := (mem_neighborFinset T u w₀).mp hw₀_mem
    have hw₀_not : w₀ ∉ ({u} : Set V) := by simp [(T.ne_of_adj hw₀_nbh).symm]
    have hdeg_w₀ : (2 : ℝ) ≤ (T.degree w₀ : ℝ) := by exact_mod_cast hw₀_deg
    rw [IsAcyclic.lapMinorPerm_eq_degree_mul_add_sum hT.isAcyclic (R := ℝ) {u} hw₀_not]
    have hsum_nn : 0 ≤ ∑ z ∈ (T.neighborFinset w₀).filter (fun z ↦ z ∉ ({u} : Set V)),
        lapMinorPerm ℝ T (insert z (insert w₀ {u})) :=
      Finset.sum_nonneg fun z _ ↦ hins_nn z _
    have h1 : 2 * lapMinorPerm ℝ T {w₀, u} ≤ (T.degree w₀ : ℝ) * lapMinorPerm ℝ T {w₀, u} :=
      mul_le_mul_of_nonneg_right hdeg_w₀ (hins_nn w₀ _)
    have h2 := le_add_of_le_of_nonneg h1 hsum_nn
    convert h2
  have hpos_w₀ : 0 < lapMinorPerm ℝ T {w₀, u} :=
    IsTree.lapMinorPerm_pos_of_nonempty hT ⟨w₀, Set.mem_insert w₀ _⟩
  rw [← Finset.add_sum_erase (T.neighborFinset u) _ hw₀_mem]
  have herase_card : ((T.neighborFinset u).erase w₀).card = 1 := by
    rw [Finset.card_erase_of_mem hw₀_mem, card_neighborFinset_eq_degree, hdegu]
  have herase_le : (∑ w ∈ (T.neighborFinset u).erase w₀, lapMinorPerm ℝ T {w, u}) ≤
      lapMinorPerm ℝ T {u} := by
    calc (∑ w ∈ (T.neighborFinset u).erase w₀, lapMinorPerm ℝ T {w, u})
        ≤ ∑ _w ∈ (T.neighborFinset u).erase w₀, lapMinorPerm ℝ T {u} :=
          Finset.sum_le_sum fun w hw ↦ hbound_all w (Finset.mem_of_mem_erase hw)
      _ = (((T.neighborFinset u).erase w₀).card : ℝ) * lapMinorPerm ℝ T {u} := by simp
      _ = lapMinorPerm ℝ T {u} := by rw [herase_card, Nat.cast_one, one_mul]
  linarith

/-- Lemma 2.9 (`line 440`): let `T''` be a tree containing two distinct vertices `u ≠ v` of
degree `2`, and let `1 ≤ t ≤ s`. If `T` is obtained from `T''` by attaching `s` leaves to `u`
and `t` leaves to `v`, `T₁` by attaching `s + t` leaves to `u`, and `T₂` by attaching `s + t`
leaves to `v`, then `π(T) > min {π(T₁), π(T₂)}`. -/
theorem laplacianRatio_attachLeaves_two_gt_min {T'' : SimpleGraph V} [DecidableRel T''.Adj]
    (hT'' : T''.IsTree) {u v : V} (huv : u ≠ v)
    (hdegu : T''.degree u = 2) (hdegv : T''.degree v = 2)
    {s t : ℕ} (ht : 1 ≤ t) (hts : t ≤ s) :
    min (laplacianRatio (attachLeaves T'' u (s + t)))
        (laplacianRatio (attachLeaves T'' v (s + t))) <
      laplacianRatio (attachLeaves (attachLeaves T'' v t) (.inl u) s) := by
  classical
  have : Nontrivial V := ⟨⟨u, v, huv⟩⟩
  let T' := attachLeaves T'' v t
  let T := attachLeaves T' (.inl u) s
  let T₁ := attachLeaves T'' u (s + t)
  let T₂ := attachLeaves T'' v (s + t)
  let P : ℝ := (T''.lapMatrix ℝ).permanent
  let U : ℝ := lapMinorPerm ℝ T'' {u}
  let Vm : ℝ := lapMinorPerm ℝ T'' {v}
  let W : ℝ := lapMinorPerm ℝ T'' {u, v}
  let D : ℝ := (degreeProd T'' : ℝ)
  have hD_pos : 0 < D := Nat.cast_pos.mpr (degreeProd_pos_of_isTree hT'')
  have hU_pos : 0 < U := IsTree.lapMinorPerm_pos_of_nonempty hT'' ⟨u, Set.mem_singleton u⟩
  have hV_pos : 0 < Vm := IsTree.lapMinorPerm_pos_of_nonempty hT'' ⟨v, Set.mem_singleton v⟩
  have hP_lt_4U : P < 4 * U := permanent_lapMatrix_lt_four_mul_minor hT'' huv hdegu hdegv
  have hP_lt_4V : P < 4 * Vm := permanent_lapMatrix_lt_four_mul_minor hT'' huv.symm hdegv hdegu
  have hU_le_4W : U ≤ 4 * W := by
    have hv_not : v ∉ ({u} : Set V) := by simp [huv.symm]
    have h1 := lapMinorPerm_le_four_mul_insert hT'' {u} hv_not hdegv
    rw [Set.pair_comm] at h1
    exact h1
  have hper_T₁ : (T₁.lapMatrix ℝ).permanent = P + 2 * ((s + t : ℕ) : ℝ) * U :=
    permanent_lapMatrix_attachLeaves (R := ℝ) T'' u (s + t)
  have hper_T₂ : (T₂.lapMatrix ℝ).permanent = P + 2 * ((s + t : ℕ) : ℝ) * Vm :=
    permanent_lapMatrix_attachLeaves (R := ℝ) T'' v (s + t)
  have hper_T' : (T'.lapMatrix ℝ).permanent = P + 2 * (t : ℝ) * Vm :=
    permanent_lapMatrix_attachLeaves (R := ℝ) T'' v t
  have hminor_T' : lapMinorPerm ℝ T' {.inl u} = U + 2 * (t : ℝ) * W :=
    lapMinorPerm_attachLeaves_inl_of_ne (R := ℝ) hT'' huv t
  have hper_T : (T.lapMatrix ℝ).permanent =
      P + 2 * (s : ℝ) * (U + 2 * (t : ℝ) * W) + 2 * (t : ℝ) * Vm := by
    rw [permanent_lapMatrix_attachLeaves (R := ℝ) T' (.inl u) s, hper_T', hminor_T']
    ring
  have hdeg_T'_u : T'.degree (.inl u) = 2 := by
    rw [degree_attachLeaves_inl_of_ne T'' huv t, hdegu]
  have hdeg_T'_u' : ∀ inst, @SimpleGraph.degree _ T' (.inl u) inst = 2 :=
    fun inst ↦ by convert hdeg_T'_u
  have hPD_T' : (degreeProd T' : ℝ) = D * ((t : ℝ) + 2) / 2 := by
    have h2 := degreeProd_attachLeaves T'' v t hdegv
    have h3 : ((degreeProd T' * 2 : ℕ) : ℝ) = ((degreeProd T'' * (2 + t) : ℕ) : ℝ) :=
      congrArg Nat.cast h2
    push_cast at h3
    linarith
  have hPD_T : (degreeProd T : ℝ) = D * ((s : ℝ) + 2) * ((t : ℝ) + 2) / 4 := by
    have h2 := degreeProd_attachLeaves T' (.inl u) s (hdeg_T'_u' _)
    have h3 : ((degreeProd T * 2 : ℕ) : ℝ) = ((degreeProd T' * (2 + s) : ℕ) : ℝ) :=
      congrArg Nat.cast h2
    push_cast at h3
    rw [hPD_T'] at h3
    linarith
  have hPD_T₁ : (degreeProd T₁ : ℝ) = D * ((s : ℝ) + (t : ℝ) + 2) / 2 := by
    have h2 := degreeProd_attachLeaves T'' u (s + t) hdegu
    have h3 : ((degreeProd T₁ * 2 : ℕ) : ℝ) = ((degreeProd T'' * (2 + (s + t)) : ℕ) : ℝ) :=
      congrArg Nat.cast h2
    push_cast at h3
    linarith
  have hPD_T₂ : (degreeProd T₂ : ℝ) = D * ((s : ℝ) + (t : ℝ) + 2) / 2 := by
    have h2 := degreeProd_attachLeaves T'' v (s + t) hdegv
    have h3 : ((degreeProd T₂ * 2 : ℕ) : ℝ) = ((degreeProd T'' * (2 + (s + t)) : ℕ) : ℝ) :=
      congrArg Nat.cast h2
    push_cast at h3
    linarith
  have htR : (1 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht
  have hsR : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (le_trans ht hts)
  have hden1_pos : 0 < D * ((s : ℝ) + 2) * ((t : ℝ) + 2) / 4 := by positivity
  have hden2_pos : 0 < D * ((s : ℝ) + (t : ℝ) + 2) / 2 := by positivity
  let sR : ℝ := (s : ℝ)
  let tR : ℝ := (t : ℝ)
  have hst_pos : 0 < sR * tR := by positivity
  have hP_term_U : ((sR + 2) * (tR + 2) - 2 * (sR + tR + 2)) * P <
      (sR * tR) * (4 * U) := by
    have hcoeff : (sR + 2) * (tR + 2) - 2 * (sR + tR + 2) = sR * tR := by ring
    rw [hcoeff]
    exact mul_lt_mul_of_pos_left hP_lt_4U hst_pos
  have hW_term_U : (2 * sR * tR * (sR + tR + 2)) * U ≤ 8 * sR * tR * (sR + tR + 2) * W := by
    have hcoeff_nn : 0 ≤ 2 * sR * tR * (sR + tR + 2) := by positivity
    calc (2 * sR * tR * (sR + tR + 2)) * U
        ≤ (2 * sR * tR * (sR + tR + 2)) * (4 * W) := mul_le_mul_of_nonneg_left hU_le_4W hcoeff_nn
      _ = 8 * sR * tR * (sR + tR + 2) * W := by ring
  rw [min_lt_iff]
  by_cases hUV : U ≤ Vm
  · left
    have hVm_term : 4 * tR * (sR + tR + 2) * U ≤ 4 * tR * (sR + tR + 2) * Vm :=
      mul_le_mul_of_nonneg_left hUV (by positivity)
    have hnum_lt :
        (P + 2 * (sR + tR) * U) * ((sR + 2) * (tR + 2)) <
          (P + 2 * sR * (U + 2 * tR * W) + 2 * tR * Vm) * (2 * (sR + tR + 2)) := by
      have hid1 :
          (P + 2 * sR * (U + 2 * tR * W) + 2 * tR * Vm) * (2 * (sR + tR + 2)) -
            (P + 2 * (sR + tR) * U) * ((sR + 2) * (tR + 2)) =
          (8 * sR * tR * (sR + tR + 2) * W - (2 * sR * tR * (sR + tR + 2)) * U) +
            (4 * tR * (sR + tR + 2) * Vm - 4 * tR * (sR + tR + 2) * U) +
            ((sR * tR) * (4 * U) - ((sR + 2) * (tR + 2) - 2 * (sR + tR + 2)) * P) := by ring
      linarith
    rw [laplacianRatio_def, laplacianRatio_def, hper_T, hper_T₁, hPD_T, hPD_T₁,
      div_lt_div_iff₀ hden2_pos hden1_pos]
    push_cast
    change (P + 2 * (sR + tR) * U) * (D * (sR + 2) * (tR + 2) / 4) <
      (P + 2 * sR * (U + 2 * tR * W) + 2 * tR * Vm) * (D * (sR + tR + 2) / 2)
    have hfac1 : (P + 2 * (sR + tR) * U) * (D * (sR + 2) * (tR + 2) / 4) =
        (D / 4) * ((P + 2 * (sR + tR) * U) * ((sR + 2) * (tR + 2))) := by ring
    have hfac2 : (P + 2 * sR * (U + 2 * tR * W) + 2 * tR * Vm) * (D * (sR + tR + 2) / 2) =
        (D / 4) * ((P + 2 * sR * (U + 2 * tR * W) + 2 * tR * Vm) * (2 * (sR + tR + 2))) := by ring
    rw [hfac1, hfac2]
    exact mul_lt_mul_of_pos_left hnum_lt (by positivity)
  · right
    push Not at hUV
    have hP_term_V : ((sR + 2) * (tR + 2) - 2 * (sR + tR + 2)) * P <
        (sR * tR) * (4 * Vm) := by
      have hcoeff : (sR + 2) * (tR + 2) - 2 * (sR + tR + 2) = sR * tR := by ring
      rw [hcoeff]
      exact mul_lt_mul_of_pos_left hP_lt_4V hst_pos
    have hW_term_V : (2 * sR * tR * (sR + tR + 2)) * Vm ≤ 8 * sR * tR * (sR + tR + 2) * W := by
      have hcoeff_nn : 0 ≤ 2 * sR * tR * (sR + tR + 2) := by positivity
      calc (2 * sR * tR * (sR + tR + 2)) * Vm
          ≤ (2 * sR * tR * (sR + tR + 2)) * U := mul_le_mul_of_nonneg_left hUV.le hcoeff_nn
        _ ≤ 8 * sR * tR * (sR + tR + 2) * W := hW_term_U
    have hU_term : 4 * sR * (sR + tR + 2) * Vm ≤ 4 * sR * (sR + tR + 2) * U :=
      mul_le_mul_of_nonneg_left hUV.le (by positivity)
    have hnum_lt :
        (P + 2 * (sR + tR) * Vm) * ((sR + 2) * (tR + 2)) <
          (P + 2 * sR * (U + 2 * tR * W) + 2 * tR * Vm) * (2 * (sR + tR + 2)) := by
      have hid2 :
          (P + 2 * sR * (U + 2 * tR * W) + 2 * tR * Vm) * (2 * (sR + tR + 2)) -
            (P + 2 * (sR + tR) * Vm) * ((sR + 2) * (tR + 2)) =
          (8 * sR * tR * (sR + tR + 2) * W - (2 * sR * tR * (sR + tR + 2)) * Vm) +
            (4 * sR * (sR + tR + 2) * U - 4 * sR * (sR + tR + 2) * Vm) +
            ((sR * tR) * (4 * Vm) - ((sR + 2) * (tR + 2) - 2 * (sR + tR + 2)) * P) := by ring
      linarith
    rw [laplacianRatio_def, laplacianRatio_def, hper_T, hper_T₂, hPD_T, hPD_T₂,
      div_lt_div_iff₀ hden2_pos hden1_pos]
    push_cast
    change (P + 2 * (sR + tR) * Vm) * (D * (sR + 2) * (tR + 2) / 4) <
      (P + 2 * sR * (U + 2 * tR * W) + 2 * tR * Vm) * (D * (sR + tR + 2) / 2)
    have hfac1 : (P + 2 * (sR + tR) * Vm) * (D * (sR + 2) * (tR + 2) / 4) =
        (D / 4) * ((P + 2 * (sR + tR) * Vm) * ((sR + 2) * (tR + 2))) := by ring
    have hfac2 : (P + 2 * sR * (U + 2 * tR * W) + 2 * tR * Vm) * (D * (sR + tR + 2) / 2) =
        (D / 4) * ((P + 2 * sR * (U + 2 * tR * W) + 2 * tR * Vm) * (2 * (sR + tR + 2))) := by ring
    rw [hfac1, hfac2]
    exact mul_lt_mul_of_pos_left hnum_lt (by positivity)

end Lemma2_9

end Papers.arxiv_2402_15669
