module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eunou Lee, Ojas Parekh, "An improved
   Quantum Max Cut approximation via matching", arXiv:2401.03616,
   https://arxiv.org/abs/2401.03616. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_03616.MGraphPolytope
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.Extreme
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Schrijver's Induction for the Perfect Matching Polytope

Proves `PMPolytope H ⊆ PMConvexHull H` on finite loopless multigraphs of even order (Schrijver,
1983) and `FracPMPolytope H ⊆ PMConvexHull H` on finite bipartite loopless multigraphs. Used
internally by `Papers.arxiv_2401_03616.MatchingPolytope` to prove Edmonds' Matching Polytope
Theorem (`\cite{Ed65}`, `main.tex:319-327`) and the bipartite remark (`main.tex:430-432`).
-/

public section

namespace Papers.arxiv_2401_03616

open scoped BigOperators
open Finset

private theorem card_subtype_ne_fin {m : ℕ} (e₀ : Fin m) :
    Fintype.card { e : Fin m // e ≠ e₀ } = m - 1 := by
  have h1 : Fintype.card { e : Fin m // e = e₀ } = 1 := Fintype.card_unique
  have h2 := Fintype.card_subtype_compl (fun e : Fin m ↦ e = e₀)
  rw [Fintype.card_fin, h1] at h2
  exact h2

/-- Lift a convex combination of perfect matchings after deleting an edge `e₀` with `x e₀ = 0`. -/
private theorem lift_pmConvexHull_delete_zero {n m : ℕ} {H : MGraph (Fin n) (Fin m)}
    {x : Fin m → ℝ} {e₀ : Fin m} (he₀ : x e₀ = 0)
    (hsub : (fun e : { e : Fin m // e ≠ e₀ } ↦ x e.1) ∈
      PMConvexHull (MGraph.mk (fun e : { e : Fin m // e ≠ e₀ } ↦ H.ends e.1)
        (fun e ↦ H.loopless e.1))) :
    x ∈ PMConvexHull H := by
  let Hsub : MGraph (Fin n) { e : Fin m // e ≠ e₀ } :=
    ⟨fun e ↦ H.ends e.1, fun e ↦ H.loopless e.1⟩
  rw [pmConvexHull_eq, mem_convexHull_iff_exists_fintype] at hsub ⊢
  rcases hsub with ⟨ι, _, w, z, hw, hsum, hz, hcomb⟩
  choose M hM hzEq using hz
  refine ⟨ι, inferInstance, w, fun i ↦ pmInd ((M i).image Subtype.val), hw, hsum, ?_, ?_⟩
  · intro i
    refine ⟨(M i).image Subtype.val, isPM_iff.mpr fun v ↦ ?_, rfl⟩
    have hfilt : ((M i).image Subtype.val).filter (fun e ↦ v ∈ H.ends e) =
        ((M i).filter fun e ↦ v ∈ Hsub.ends e).image Subtype.val := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_image, Subtype.exists]
      constructor
      · rintro ⟨⟨e', h', hm, rfl⟩, hv⟩; exact ⟨e', h', ⟨hm, hv⟩, rfl⟩
      · rintro ⟨e', h', ⟨hm, hv⟩, rfl⟩; exact ⟨⟨e', h', hm, rfl⟩, hv⟩
    rw [hfilt, Finset.card_image_of_injective _ Subtype.val_injective, isPM_iff.mp (hM i) v]
  · funext e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases he : e = e₀
    · rcases he with rfl
      rw [he₀]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hnot : e ∉ (M i).image Subtype.val := by
        rintro hmem
        rcases Finset.mem_image.mp hmem with ⟨e', _, hEq⟩
        exact e'.2 hEq
      simp [pmInd_apply, hnot]
    · have hval := congrFun hcomb ⟨e, he⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
      rw [← hval]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hzEq i]
      simp only [pmInd_apply, Finset.mem_image, Subtype.exists]
      by_cases hm : ⟨e, he⟩ ∈ M i
      · simp [hm, he]
      · simp [hm, he]

/-- Lift a convex combination of perfect matchings after deleting an edge `e₀` with `x e₀ = 1`
and its two endpoints `u₀, v₀`. -/
private theorem lift_pmConvexHull_delete_one {n m : ℕ} {H : MGraph (Fin n) (Fin m)}
    {x : Fin m → ℝ} {e₀ : Fin m} {u₀ v₀ : Fin n} (he₀ : x e₀ = 1)
    (he₀_ends : H.ends e₀ = s(u₀, v₀))
    (honly_u₀ : ∀ e, u₀ ∈ H.ends e → e = e₀)
    (honly_v₀ : ∀ e, v₀ ∈ H.ends e → e = e₀)
    (Hsub : MGraph { v : Fin n // v ≠ u₀ ∧ v ≠ v₀ } { e : Fin m // e ≠ e₀ })
    (hHsub_mem : ∀ e v, v ∈ Hsub.ends e ↔ v.1 ∈ H.ends e.1)
    (hsub : (fun e : { e : Fin m // e ≠ e₀ } ↦ x e.1) ∈ PMConvexHull Hsub) :
    x ∈ PMConvexHull H := by
  rw [pmConvexHull_eq, mem_convexHull_iff_exists_fintype] at hsub ⊢
  rcases hsub with ⟨ι, _, w, z, hw, hsum, hz, hcomb⟩
  choose M hM hzEq using hz
  refine ⟨ι, inferInstance, w, fun i ↦ pmInd (insert e₀ ((M i).image Subtype.val)),
    hw, hsum, ?_, ?_⟩
  · intro i
    refine ⟨insert e₀ ((M i).image Subtype.val), isPM_iff.mpr fun v ↦ ?_, rfl⟩
    by_cases hvu : v = u₀
    · rcases hvu with rfl
      have hEq : (insert e₀ ((M i).image Subtype.val)).filter (fun e ↦ v ∈ H.ends e) = {e₀} := by
        ext e
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image, Subtype.exists,
          Finset.mem_singleton]
        constructor
        · rintro ⟨_, hv⟩; exact honly_u₀ e hv
        · rintro rfl; exact ⟨Or.inl rfl, he₀_ends ▸ Sym2.mem_mk_left _ _⟩
      rw [hEq, Finset.card_singleton]
    · by_cases hvv : v = v₀
      · rcases hvv with rfl
        have hEq :
            (insert e₀ ((M i).image Subtype.val)).filter (fun e ↦ v ∈ H.ends e) = {e₀} := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image, Subtype.exists,
            Finset.mem_singleton]
          constructor
          · rintro ⟨_, hv⟩; exact honly_v₀ e hv
          · rintro rfl; exact ⟨Or.inl rfl, he₀_ends ▸ Sym2.mem_mk_right _ _⟩
        rw [hEq, Finset.card_singleton]
      · have hEq : (insert e₀ ((M i).image Subtype.val)).filter (fun e ↦ v ∈ H.ends e) =
            ((M i).filter fun e ↦ ⟨v, hvu, hvv⟩ ∈ Hsub.ends e).image Subtype.val := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_image, Subtype.exists,
            hHsub_mem]
          constructor
          · rintro ⟨rfl | ⟨e', h', hm, rfl⟩, hv⟩
            · rw [he₀_ends, Sym2.mem_iff] at hv; rcases hv with rfl | rfl <;> contradiction
            · exact ⟨e', h', ⟨hm, hv⟩, rfl⟩
          · rintro ⟨e', h', ⟨hm, hv⟩, rfl⟩; exact ⟨Or.inr ⟨e', h', hm, rfl⟩, hv⟩
        rw [hEq, Finset.card_image_of_injective _ Subtype.val_injective,
          isPM_iff.mp (hM i) ⟨v, hvu, hvv⟩]
  · funext e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    by_cases he : e = e₀
    · rcases he with rfl; simp [pmInd_apply, he₀, hsum]
    · have hval := congrFun hcomb ⟨e, he⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at hval
      rw [← hval]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [hzEq i]
      simp only [pmInd_apply, Finset.mem_insert, he, false_or, Finset.mem_image, Subtype.exists]
      by_cases hm : ⟨e, he⟩ ∈ M i
      · simp [hm, he]
      · simp [hm, he]

private theorem exists_deleteOneMGraph_ends {n m : ℕ} (H : MGraph (Fin n) (Fin m))
    {e₀ : Fin m} {u₀ v₀ : Fin n}
    (hends_in : ∀ (e : { e : Fin m // e ≠ e₀ }) (v : Fin n),
      v ∈ H.ends e.1 → v ≠ u₀ ∧ v ≠ v₀)
    (e : { e : Fin m // e ≠ e₀ }) :
    ∃ z : Sym2 { v : Fin n // v ≠ u₀ ∧ v ≠ v₀ }, z.map Subtype.val = H.ends e.1 := by
  rcases h : H.ends e.1 with ⟨a, b⟩
  have h0 : H.ends e.1 = s(a, b) := h
  exact ⟨s(⟨a, hends_in e a (h0 ▸ Sym2.mem_mk_left a b)⟩,
           ⟨b, hends_in e b (h0 ▸ Sym2.mem_mk_right a b)⟩), rfl⟩

/-- Construct the induced sub-multigraph after deleting edge `e₀` and its two endpoints `u₀, v₀`
when no other edge touches `u₀` or `v₀`. -/
private noncomputable def deleteOneMGraph {n m : ℕ} (H : MGraph (Fin n) (Fin m))
    {e₀ : Fin m} {u₀ v₀ : Fin n}
    (hends_in : ∀ (e : { e : Fin m // e ≠ e₀ }) (v : Fin n),
      v ∈ H.ends e.1 → v ≠ u₀ ∧ v ≠ v₀) :
    MGraph { v : Fin n // v ≠ u₀ ∧ v ≠ v₀ } { e : Fin m // e ≠ e₀ } where
  ends e := (exists_deleteOneMGraph_ends H hends_in e).choose
  loopless e hdiag := by
    rcases hz : (exists_deleteOneMGraph_ends H hends_in e).choose with ⟨a, b⟩
    have hz0 : (exists_deleteOneMGraph_ends H hends_in e).choose = s(a, b) := hz
    rw [hz0, Sym2.mk_isDiag_iff] at hdiag
    subst hdiag
    have hmap := (exists_deleteOneMGraph_ends H hends_in e).choose_spec
    rw [hz0] at hmap
    have hEq : s(a.1, a.1) = H.ends e.1 := hmap
    exact H.loopless e.1 (hEq ▸ Sym2.mk_isDiag_iff.mpr rfl)

private theorem deleteOneMGraph_mem {n m : ℕ} (H : MGraph (Fin n) (Fin m))
    {e₀ : Fin m} {u₀ v₀ : Fin n}
    (hends_in : ∀ (e : { e : Fin m // e ≠ e₀ }) (v : Fin n),
      v ∈ H.ends e.1 → v ≠ u₀ ∧ v ≠ v₀)
    (e : { e : Fin m // e ≠ e₀ }) (v : { v : Fin n // v ≠ u₀ ∧ v ≠ v₀ }) :
    v ∈ (deleteOneMGraph H hends_in).ends e ↔ v.1 ∈ H.ends e.1 := by
  have hmap : ((deleteOneMGraph H hends_in).ends e).map Subtype.val = H.ends e.1 :=
    (exists_deleteOneMGraph_ends H hends_in e).choose_spec
  rw [← hmap, Sym2.mem_map]
  constructor
  · intro hw; exact ⟨v, hw, rfl⟩
  · rintro ⟨w, hw, hEq⟩; exact (Subtype.ext hEq) ▸ hw

private theorem only_edge_of_eq_one {n m : ℕ} {H : MGraph (Fin n) (Fin m)}
    {x : Fin m → ℝ} (hx_frac : x ∈ FracPMPolytope H) (hx_pos : ∀ e, 0 < x e)
    {e₀ : Fin m} (he₀ : x e₀ = 1) {u : Fin n} (hu : u ∈ H.ends e₀) :
    ∀ e : Fin m, u ∈ H.ends e → e = e₀ := by
  rw [mem_fracPMPolytope_iff] at hx_frac
  intro e he
  by_contra hne
  have hsub : ({e₀, e} : Finset (Fin m)) ⊆ mInc H u := by
    intro f hf
    rw [Finset.mem_insert, Finset.mem_singleton] at hf
    rcases hf with rfl | rfl
    · exact (mem_mInc H u _).mpr hu
    · exact (mem_mInc H u _).mpr he
  have h1 : x e₀ + x e ≤ ∑ f ∈ mInc H u, x f := by
    calc
      x e₀ + x e = ∑ f ∈ ({e₀, e} : Finset (Fin m)), x f :=
        (Finset.sum_pair (Ne.symm hne)).symm
      _ ≤ ∑ f ∈ mInc H u, x f :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun f _ _ ↦ hx_frac.1 f
  linarith [hx_frac.2 u, hx_pos e]

/-- **Schrijver's Perfect Matching Polytope Theorem** (1983): on any finite loopless multigraph
with an even number of vertices, `PMPolytope H ⊆ PMConvexHull H`. -/
theorem pmPolytope_subset_pmConvexHull_fin :
    ∀ N : ℕ, ∀ (n m : ℕ) (H : MGraph (Fin n) (Fin m)),
      n + m = N → Even n → PMPolytope H ⊆ PMConvexHull H := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro n m H hnm heven
    have hextr : (PMPolytope H).extremePoints ℝ ⊆ PMConvexHull H := by
      intro x hx_ext
      have hx_mem : x ∈ PMPolytope H := hx_ext.1
      have hx := mem_pmPolytope_iff.mp hx_mem
      by_cases hn0 : n = 0
      · subst hn0
        have hm0 : m = 0 := by
          by_contra hne
          rcases h : H.ends ⟨0, Nat.pos_of_ne_zero hne⟩ with ⟨a, _⟩
          exact Fin.elim0 a
        subst hm0
        have hEq : x = pmInd (∅ : Finset (Fin 0)) := funext fun e ↦ Fin.elim0 e
        rw [hEq]
        exact pmInd_mem_pmConvexHull H (isPM_iff.mpr fun v ↦ Fin.elim0 v)
      by_cases hzero : ∃ e₀ : Fin m, x e₀ = 0
      · obtain ⟨e₀, he₀⟩ := hzero
        let E' := { e : Fin m // e ≠ e₀ }
        have hcardE' : Fintype.card E' = m - 1 := card_subtype_ne_fin e₀
        let eE : E' ≃ Fin (m - 1) := Fintype.equivFinOfCardEq hcardE'
        let Hsub : MGraph (Fin n) E' := ⟨fun e ↦ H.ends e.1, fun e ↦ H.loopless e.1⟩
        let H' := equivMGraph (Equiv.refl (Fin n)) eE Hsub
        have hlt : n + (m - 1) < N := by have := Fin.pos e₀; omega
        have hx_sub : (fun e : E' ↦ x e.1) ∈ PMPolytope Hsub := by
          rw [mem_pmPolytope_iff]
          refine ⟨fun e ↦ hx.1 e.1, fun v ↦ ?_, fun S hS ↦ ?_⟩
          · have hsum : ∑ e ∈ mInc Hsub v, x e.1 = ∑ e ∈ mInc H v, x e := by
              rw [← Finset.sum_subset (Finset.erase_subset e₀ (mInc H v)) (fun e he hnot ↦ by
                have hEq : e = e₀ := by
                  by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, he⟩)
                rw [hEq, he₀])]
              refine Finset.sum_nbij (fun e ↦ e.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
              · intro e he
                refine Finset.mem_erase.mpr ⟨e.2, ?_⟩
                rw [mem_mInc] at he ⊢; exact he
              · intro a _ b _ h; exact Subtype.ext h
              · intro e he
                rw [Finset.mem_coe] at he
                obtain ⟨hne, hinc⟩ := Finset.mem_erase.mp he
                refine ⟨⟨e, hne⟩, ?_, rfl⟩
                rw [Finset.mem_coe, mem_mInc]; exact (mem_mInc H v e).mp hinc
            rw [hsum, hx.2.1 v]
          · have hsum : ∑ e ∈ mCut Hsub S, x e.1 = ∑ e ∈ mCut H S, x e := by
              rw [← Finset.sum_subset (Finset.erase_subset e₀ (mCut H S)) (fun e he hnot ↦ by
                have hEq : e = e₀ := by
                  by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, he⟩)
                rw [hEq, he₀])]
              refine Finset.sum_nbij (fun e ↦ e.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
              · intro e he
                refine Finset.mem_erase.mpr ⟨e.2, ?_⟩
                rcases h : H.ends e.1 with ⟨a, b⟩
                have h0 : H.ends e.1 = s(a, b) := h
                rw [mem_mCut_mk Hsub S h0] at he
                exact (mem_mCut_mk H S h0).mpr he
              · intro a _ b _ h; exact Subtype.ext h
              · intro e he
                rw [Finset.mem_coe] at he
                obtain ⟨hne, hcut⟩ := Finset.mem_erase.mp he
                refine ⟨⟨e, hne⟩, ?_, rfl⟩
                rw [Finset.mem_coe]
                rcases h : H.ends e with ⟨a, b⟩
                have h0 : H.ends e = s(a, b) := h
                rw [mem_mCut_mk H S h0] at hcut
                exact (mem_mCut_mk Hsub S h0).mpr hcut
            rw [hsum]; exact hx.2.2 S hS
        have hx' := pmPolytope_of_equiv (Equiv.refl (Fin n)) eE Hsub hx_sub
        have hconv' := ih (n + (m - 1)) hlt n (m - 1) H' rfl heven hx'
        have hconvSub := mem_pmConvexHull_of_equiv (Equiv.refl (Fin n)) eE Hsub
          (x := fun e : E' ↦ x e.1) hconv'
        exact lift_pmConvexHull_delete_zero he₀ hconvSub
      push Not at hzero
      have hx_pos : ∀ e, 0 < x e := fun e ↦ lt_of_le_of_ne (hx.1 e) (Ne.symm (hzero e))
      by_cases hone : ∃ e₀ : Fin m, x e₀ = 1
      · obtain ⟨e₀, he₀⟩ := hone
        rcases he₀_ends_raw : H.ends e₀ with ⟨u₀, v₀⟩
        have he₀_ends : H.ends e₀ = s(u₀, v₀) := he₀_ends_raw
        have huv₀ : u₀ ≠ v₀ := by
          intro hEq; subst hEq; exact H.loopless e₀ (he₀_ends ▸ Sym2.mk_isDiag_iff.mpr rfl)
        have honly_u₀ := only_edge_of_eq_one (mem_fracPMPolytope_iff.mpr ⟨hx.1, hx.2.1⟩) hx_pos he₀
          (he₀_ends ▸ Sym2.mem_mk_left _ _)
        have honly_v₀ := only_edge_of_eq_one (mem_fracPMPolytope_iff.mpr ⟨hx.1, hx.2.1⟩) hx_pos he₀
          (he₀_ends ▸ Sym2.mem_mk_right _ _)
        let V' := { v : Fin n // v ≠ u₀ ∧ v ≠ v₀ }
        let E' := { e : Fin m // e ≠ e₀ }
        have hcardV' : Fintype.card V' = n - 2 := by
          have hEq : (Finset.univ.filter fun v : Fin n ↦ v ≠ u₀ ∧ v ≠ v₀) =
              Finset.univ \ {u₀, v₀} := by ext v; simp [not_or]
          rw [Fintype.card_subtype, hEq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin, Finset.card_pair huv₀]
        have hcardE' : Fintype.card E' = m - 1 := card_subtype_ne_fin e₀
        let eV : V' ≃ Fin (n - 2) := Fintype.equivFinOfCardEq hcardV'
        let eE : E' ≃ Fin (m - 1) := Fintype.equivFinOfCardEq hcardE'
        have hends_in : ∀ (e : E') (v : Fin n), v ∈ H.ends e.1 → v ≠ u₀ ∧ v ≠ v₀ :=
          fun e v hv ↦ ⟨fun h ↦ e.2 (honly_u₀ e.1 (h ▸ hv)), fun h ↦ e.2 (honly_v₀ e.1 (h ▸ hv))⟩
        let Hsub := deleteOneMGraph H hends_in
        have hHsub_mem := deleteOneMGraph_mem H hends_in
        let H' := equivMGraph eV eE Hsub
        have hn2_ge : 2 ≤ n := by
          have : ({u₀, v₀} : Finset (Fin n)).card ≤ n := by
            simpa using Finset.card_le_univ ({u₀, v₀} : Finset (Fin n))
          rwa [Finset.card_pair huv₀] at this
        have heven' : Even (n - 2) := by obtain ⟨k, hk⟩ := heven; exact ⟨k - 1, by omega⟩
        have hlt : (n - 2) + (m - 1) < N := by have := Fin.pos e₀; omega
        have hx_sub : (fun e : E' ↦ x e.1) ∈ PMPolytope Hsub := by
          rw [mem_pmPolytope_iff]
          refine ⟨fun e ↦ hx.1 e.1, fun v ↦ ?_, fun S₂ hS₂ ↦ ?_⟩
          · have hsum : ∑ e ∈ mInc Hsub v, x e.1 = ∑ e ∈ mInc H v.1, x e := by
              refine Finset.sum_nbij (fun e ↦ e.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
              · intro e he
                rw [mem_mInc] at he ⊢
                exact (hHsub_mem e v).mp he
              · intro a _ b _ h; exact Subtype.ext h
              · intro e he
                rw [Finset.mem_coe, mem_mInc] at he
                have hne : e ≠ e₀ := by
                  intro hEq; subst hEq; rw [he₀_ends, Sym2.mem_iff] at he
                  rcases he with h | h
                  · exact v.2.1 h
                  · exact v.2.2 h
                refine ⟨⟨e, hne⟩, ?_, rfl⟩
                rw [Finset.mem_coe, mem_mInc]
                exact (hHsub_mem ⟨e, hne⟩ v).mpr he
            rw [hsum, hx.2.1 v.1]
          · let S : Finset (Fin n) := S₂.image Subtype.val
            have hS_odd : Odd S.card := by
              rw [Finset.card_image_of_injective _ Subtype.val_injective]; exact hS₂
            have hsum : ∑ e ∈ mCut Hsub S₂, x e.1 = ∑ e ∈ mCut H S, x e := by
              refine Finset.sum_nbij (fun e ↦ e.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
              · intro e he
                rcases h : H.ends e.1 with ⟨a, b⟩
                have h0 : H.ends e.1 = s(a, b) := h
                have ha' := hends_in e a (h0 ▸ Sym2.mem_mk_left a b)
                have hb' := hends_in e b (h0 ▸ Sym2.mem_mk_right a b)
                have hsub_ends : Hsub.ends e = s(⟨a, ha'⟩, ⟨b, hb'⟩) := by
                  ext w; rw [hHsub_mem, h0, Sym2.mem_iff, Sym2.mem_iff]
                  simp only [Subtype.ext_iff]
                rw [mem_mCut_mk Hsub S₂ hsub_ends] at he
                rw [mem_mCut_mk H S h0]
                have hmem : ∀ (u : V'), u.1 ∈ S ↔ u ∈ S₂ := fun u ↦ by
                  simp [S, u.2]
                rwa [hmem ⟨a, ha'⟩, hmem ⟨b, hb'⟩]
              · intro a _ b _ h; exact Subtype.ext h
              · intro e he
                rw [Finset.mem_coe] at he
                have hne : e ≠ e₀ := by
                  intro hEq; subst hEq
                  rw [mem_mCut_mk H S he₀_ends] at he
                  have hu0 : u₀ ∉ S := by
                    simp only [S, Finset.mem_image, not_exists, not_and]
                    intro w _; exact w.2.1
                  have hv0 : v₀ ∉ S := by
                    simp only [S, Finset.mem_image, not_exists, not_and]
                    intro w _; exact w.2.2
                  tauto
                refine ⟨⟨e, hne⟩, ?_, rfl⟩
                rw [Finset.mem_coe]
                rcases h : H.ends e with ⟨a, b⟩
                have h0 : H.ends e = s(a, b) := h
                have ha' := hends_in ⟨e, hne⟩ a (h0 ▸ Sym2.mem_mk_left a b)
                have hb' := hends_in ⟨e, hne⟩ b (h0 ▸ Sym2.mem_mk_right a b)
                have hsub_ends : Hsub.ends ⟨e, hne⟩ = s(⟨a, ha'⟩, ⟨b, hb'⟩) := by
                  ext w; rw [hHsub_mem, h0, Sym2.mem_iff, Sym2.mem_iff]
                  simp only [Subtype.ext_iff]
                rw [mem_mCut_mk H S h0] at he
                rw [mem_mCut_mk Hsub S₂ hsub_ends]
                have hmem : ∀ (u : V'), u.1 ∈ S ↔ u ∈ S₂ := fun u ↦ by
                  simp [S, u.2]
                rwa [hmem ⟨a, ha'⟩, hmem ⟨b, hb'⟩] at he
            rw [hsum]; exact hx.2.2 S hS_odd
        have hx' := pmPolytope_of_equiv eV eE Hsub hx_sub
        have hconv' := ih ((n - 2) + (m - 1)) hlt (n - 2) (m - 1) H' rfl heven' hx'
        have hconvSub := mem_pmConvexHull_of_equiv eV eE Hsub (x := fun e : E' ↦ x e.1) hconv'
        exact lift_pmConvexHull_delete_one he₀ he₀_ends honly_u₀ honly_v₀ Hsub hHsub_mem hconvSub
      push Not at hone
      have hx_lt_one : ∀ e, x e < 1 := fun e ↦
        lt_of_le_of_ne (le_one_of_mem_fracPMPolytope (mem_fracPMPolytope_iff.mpr ⟨hx.1, hx.2.1⟩) e)
          (hone e)
      by_cases hn2 : n = 2
      · subst hn2
        have hall_edges : ∀ e : Fin m, H.ends e = s(0, 1) := fun e ↦ by
          rcases h : H.ends e with ⟨a, b⟩
          have h0 : H.ends e = s(a, b) := h
          have hab : a ≠ b := by
            intro hEq; subst hEq; exact H.loopless e (h0 ▸ Sym2.mk_isDiag_iff.mpr rfl)
          fin_cases a <;> fin_cases b
          · exact absurd rfl hab
          · rfl
          · exact Sym2.eq_swap
          · exact absurd rfl hab
        have hinc0 : mInc H (0 : Fin 2) = Finset.univ := by
          ext e; simp [mem_mInc, hall_edges e]
        have hsumx : ∑ e : Fin m, x e = 1 := by have := hx.2.1 0; rwa [hinc0] at this
        rw [pmConvexHull_eq, mem_convexHull_iff_exists_fintype]
        refine ⟨Fin m, inferInstance, x, fun e ↦ pmInd {e}, hx.1, hsumx, ?_, ?_⟩
        · intro e
          refine ⟨{e}, isPM_iff.mpr fun v ↦ ?_, rfl⟩
          have hv : v ∈ H.ends e := by rw [hall_edges e]; fin_cases v <;> simp
          simp [Finset.filter_singleton, hv]
        · funext e
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, pmInd_apply,
            Finset.mem_singleton]
          rw [Finset.sum_eq_single e]
          · simp
          · intro f _ hfe; simp [Ne.symm hfe]
          · intro h; exact absurd (Finset.mem_univ e) h
      have hn_ge4 : 4 ≤ n := by obtain ⟨k, hk⟩ := heven; omega
      by_cases htight : ∃ S : Finset (Fin n), Odd S.card ∧ 3 ≤ S.card ∧ S.card ≤ n - 3 ∧
          ∑ e ∈ mCut H S, x e = 1
      · obtain ⟨S, hS_odd, hS_lo, hS_hi, hS_tight⟩ := htight
        have hSc_odd : Odd Sᶜ.card := by
          rw [Finset.card_compl, Fintype.card_fin]
          obtain ⟨a, ha⟩ := heven; obtain ⟨b, hb⟩ := hS_odd; exact ⟨a - b - 1, by omega⟩
        have hSc_tight : ∑ e ∈ mCut H Sᶜ, x e = 1 := by rw [mCut_compl]; exact hS_tight
        let H₁ := contractGraph H S
        let H₂ := contractGraph H Sᶜ
        have hcardV1 : Fintype.card (Option { v : Fin n // v ∉ S }) = n - S.card + 1 := by
          rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe]
        have hcardV2 : Fintype.card (Option { v : Fin n // v ∉ Sᶜ }) = S.card + 1 := by
          rw [Fintype.card_option, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe,
            Finset.card_compl, Fintype.card_fin]
          have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
          omega
        let n₁ := n - S.card + 1
        let m₁ := Fintype.card { e : Fin m // ¬(∀ v ∈ H.ends e, v ∈ S) }
        let n₂ := S.card + 1
        let m₂ := Fintype.card { e : Fin m // ¬(∀ v ∈ H.ends e, v ∈ Sᶜ) }
        let eV₁ := Fintype.equivFinOfCardEq hcardV1
        let eE₁ := Fintype.equivFin { e : Fin m // ¬(∀ v ∈ H.ends e, v ∈ S) }
        let eV₂ := Fintype.equivFinOfCardEq hcardV2
        let eE₂ := Fintype.equivFin { e : Fin m // ¬(∀ v ∈ H.ends e, v ∈ Sᶜ) }
        have hm₁_le : m₁ ≤ m := (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin])
        have hm₂_le : m₂ ≤ m := (Fintype.card_subtype_le _).trans (by rw [Fintype.card_fin])
        have hn₁_even : Even n₁ := by
          obtain ⟨a, ha⟩ := heven; obtain ⟨b, hb⟩ := hS_odd; exact ⟨a - b, by omega⟩
        have hn₂_even : Even n₂ := by obtain ⟨b, hb⟩ := hS_odd; exact ⟨b + 1, by omega⟩
        have hlt₁ : n₁ + m₁ < N := by omega
        have hlt₂ : n₂ + m₂ < N := by omega
        have hx₁_raw := contract_mem_pmPolytope hx_mem hS_odd hS_tight
        have hx₂_raw := contract_mem_pmPolytope hx_mem hSc_odd hSc_tight
        have hconv₁ := mem_pmConvexHull_of_equiv eV₁ eE₁ H₁ (x := fun e ↦ x e.1)
          (ih (n₁ + m₁) hlt₁ n₁ m₁ (equivMGraph eV₁ eE₁ H₁) rfl hn₁_even
            (pmPolytope_of_equiv eV₁ eE₁ H₁ hx₁_raw))
        have hconv₂ := mem_pmConvexHull_of_equiv eV₂ eE₂ H₂ (x := fun e ↦ x e.1)
          (ih (n₂ + m₂) hlt₂ n₂ m₂ (equivMGraph eV₂ eE₂ H₂) rfl hn₂_even
            (pmPolytope_of_equiv eV₂ eE₂ H₂ hx₂_raw))
        exact glue_pmConvexHull hx_pos S hconv₁ hconv₂
      exfalso
      push Not at htight
      have hcut_gt : ∀ S : Finset (Fin n), Odd S.card → 3 ≤ S.card → S.card ≤ n - 3 →
          1 < ∑ e ∈ mCut H S, x e := fun S hS hlo hhi ↦
        lt_of_le_of_ne (hx.2.2 S hS) (Ne.symm (htight S hS hlo hhi))
      have hker_zero : ∀ d : Fin m → ℝ, (∀ v : Fin n, ∑ e ∈ mInc H v, d e = 0) → d = 0 := by
        intro d hd
        let oddSets : Finset (Finset (Fin n)) :=
          Finset.univ.filter fun S : Finset (Fin n) ↦ Odd S.card ∧ 3 ≤ S.card ∧ S.card ≤ n - 3
        have hm_pos : 0 < m := by
          by_contra hm0
          have hm0' : m = 0 := by omega
          have h0 := hx.2.1 ⟨0, by omega⟩
          have hempty : mInc H ⟨0, by omega⟩ = ∅ := by ext e; exact Fin.elim0 (hm0' ▸ e)
          rw [hempty, Finset.sum_empty] at h0; norm_num at h0
        let epsE : ℝ := Finset.univ.inf' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
          (fun e ↦ x e / (|d e| + 1))
        have hepsE_pos : 0 < epsE :=
          Finset.lt_inf'_iff _ |>.mpr fun e _ ↦ div_pos (hx_pos e) (by positivity)
        let epsS : ℝ :=
          if hne : oddSets.Nonempty then
            oddSets.inf' hne fun S ↦ (∑ e ∈ mCut H S, x e - 1) / (∑ e ∈ mCut H S, |d e| + 1)
          else 1
        have hepsS_pos : 0 < epsS := by
          dsimp only [epsS]
          split_ifs with hne
          · rw [Finset.lt_inf'_iff]
            intro S hS
            obtain ⟨hodd, hlo, hhi⟩ := (Finset.mem_filter.mp hS).2
            have hgt := hcut_gt S hodd hlo hhi
            have hden : 0 < ∑ e ∈ mCut H S, |d e| + 1 := by
              have : 0 ≤ ∑ e ∈ mCut H S, |d e| := Finset.sum_nonneg fun e _ ↦ abs_nonneg _
              linarith
            exact div_pos (by linarith) hden
          · norm_num
        let ε : ℝ := min epsE epsS
        have hε_pos : 0 < ε := lt_min hepsE_pos hepsS_pos
        have hmem_pm : ∀ sgn : ℝ, |sgn| = 1 → (x + (sgn * ε) • d) ∈ PMPolytope H := by
          intro sgn hsgn
          have habs_sε : |sgn * ε| = ε := by rw [abs_mul, hsgn, one_mul, abs_of_pos hε_pos]
          rw [mem_pmPolytope_iff]
          refine ⟨fun e ↦ ?_, fun v ↦ ?_, fun S hS ↦ ?_⟩
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have hle : ε ≤ x e / (|d e| + 1) :=
              le_trans (min_le_left _ _) (Finset.inf'_le _ (Finset.mem_univ e))
            have h1 : ε * (|d e| + 1) ≤ x e := (le_div_iff₀ (by positivity)).mp hle
            have h2 := neg_abs_le (sgn * ε * d e)
            rw [abs_mul, habs_sε] at h2
            linarith
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hx.2.1 v, hd v, mul_zero, add_zero]
          · by_cases hS1 : S.card = 1
            · obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hS1
              rw [mCut_singleton]
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
                ← Finset.mul_sum, hx.2.1 v, hd v, mul_zero, add_zero, le_refl]
            · by_cases hSn1 : S.card = n - 1
              · have hSc1 : Sᶜ.card = 1 := by rw [Finset.card_compl, Fintype.card_fin]; omega
                obtain ⟨v, hv⟩ := Finset.card_eq_one.mp hSc1
                rw [← mCut_compl, hv, mCut_singleton]
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
                  ← Finset.mul_sum, hx.2.1 v, hd v, mul_zero, add_zero, le_refl]
              · have hSmem : S ∈ oddSets := by
                  refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, hS, ?_, ?_⟩
                  · obtain ⟨a, ha⟩ := hS; omega
                  · obtain ⟨a, ha⟩ := hS; obtain ⟨b, hb⟩ := heven
                    have hle : S.card ≤ n := by simpa using Finset.card_le_univ S
                    omega
                have hne : oddSets.Nonempty := ⟨S, hSmem⟩
                have hle : ε ≤ (∑ e ∈ mCut H S, x e - 1) / (∑ e ∈ mCut H S, |d e| + 1) := by
                  refine le_trans (min_le_right _ _) ?_
                  simp only [epsS, hne, ↓reduceDIte]
                  exact Finset.inf'_le _ hSmem
                have hden : 0 < ∑ e ∈ mCut H S, |d e| + 1 := by
                  have : 0 ≤ ∑ e ∈ mCut H S, |d e| := Finset.sum_nonneg fun e _ ↦ abs_nonneg _
                  linarith
                have h1 : ε * (∑ e ∈ mCut H S, |d e| + 1) ≤ ∑ e ∈ mCut H S, x e - 1 :=
                  (le_div_iff₀ hden).mp hle
                simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
                  ← Finset.mul_sum]
                have h2 : -(ε * ∑ e ∈ mCut H S, |d e|) ≤ sgn * ε * ∑ e ∈ mCut H S, d e := by
                  have habs : |∑ e ∈ mCut H S, d e| ≤ ∑ e ∈ mCut H S, |d e| :=
                    Finset.abs_sum_le_sum_abs _ _
                  have h3 := neg_abs_le (sgn * ε * ∑ e ∈ mCut H S, d e)
                  rw [abs_mul, habs_sε] at h3
                  nlinarith
                linarith
        have hp := hmem_pm 1 (by norm_num)
        have hm' := hmem_pm (-1) (by norm_num)
        have hmid : x ∈ openSegment ℝ (x + (1 * ε) • d) (x + (-1 * ε) • d) := by
          refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
          funext e; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hEq := hx_ext.2 hp hm' hmid
        have hd0 : ε • d = 0 := by
          funext e
          have h := congrFun hEq e
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply] at h ⊢
          linarith
        exact (smul_eq_zero.mp hd0).resolve_left (ne_of_gt hε_pos)
      let L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
        { toFun := fun d v ↦ ∑ e ∈ mInc H v, d e
          map_add' := fun d₁ d₂ ↦ by funext v; simp [Finset.sum_add_distrib]
          map_smul' := fun c d ↦ by funext v; simp [Finset.mul_sum] }
      have hm_le_n : m ≤ n := by
        have hLinj : Function.Injective L := by
          rw [injective_iff_map_eq_zero]; intro d hd; exact hker_zero d (fun v ↦ congrFun hd v)
        simpa using LinearMap.finrank_le_finrank_of_injective hLinj
      have hdeg_ge2 : ∀ v : Fin n, 2 ≤ (mInc H v).card := fun v ↦ by
        by_contra hlt
        have hle1 : (mInc H v).card ≤ 1 := by omega
        rcases (mInc H v).eq_empty_or_nonempty with hempty | ⟨e, he⟩
        · have h1 := hx.2.1 v; rw [hempty, Finset.sum_empty] at h1; norm_num at h1
        · have hEq : mInc H v = {e} :=
            Finset.eq_singleton_iff_unique_mem.mpr
              ⟨he, fun f hf ↦ Finset.card_le_one.mp hle1 f hf e he⟩
          have h1 := hx.2.1 v; rw [hEq, Finset.sum_singleton] at h1
          exact ne_of_lt (hx_lt_one e) h1
      have hhand := handshaking_mgraph H
      rw [Fintype.card_fin] at hhand
      have hsum_ge : 2 * n ≤ ∑ v : Fin n, (mInc H v).card := by
        calc
          2 * n = ∑ _v : Fin n, 2 := by simp [mul_comm]
          _ ≤ ∑ v : Fin n, (mInc H v).card := Finset.sum_le_sum fun v _ ↦ hdeg_ge2 v
      have hdeg_eq2 : ∀ v : Fin n, (mInc H v).card = 2 := fun v ↦ by
        by_contra hne
        have hstrict : ∑ _u : Fin n, 2 < ∑ u : Fin n, (mInc H u).card :=
          Finset.sum_lt_sum (fun u _ ↦ hdeg_ge2 u)
            ⟨v, Finset.mem_univ v, lt_of_le_of_ne (hdeg_ge2 v) (Ne.symm hne)⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hstrict
        omega
      rcases two_regular_cycle_or_odd_cut H (by omega) hdeg_eq2 none (fun _ h ↦ by simp at h) with
        ⟨d, hdne, hd0⟩ | ⟨_, S, hSodd, hcut_empty⟩
      · exact hdne (hker_zero d hd0)
      · have h1 := hx.2.2 S hSodd; rw [hcut_empty, Finset.sum_empty] at h1; norm_num at h1
    have h1 : convexHull ℝ ((PMPolytope H).extremePoints ℝ) ⊆ PMConvexHull H :=
      convexHull_min hextr (convex_pmConvexHull H)
    have h2 : closure (convexHull ℝ ((PMPolytope H).extremePoints ℝ)) ⊆ PMConvexHull H :=
      closure_minimal h1 (isClosed_pmConvexHull H)
    rw [closure_convexHull_extremePoints (isCompact_pmPolytope H) (convex_pmPolytope H)] at h2
    exact h2

/-- Bipartite counterpart: on a bipartite finite loopless multigraph,
`FracPMPolytope H ⊆ PMConvexHull H` without any odd-cut constraints (`main.tex:430-432`). -/
theorem bipartite_fracPMPolytope_subset_pmConvexHull_fin :
    ∀ N : ℕ, ∀ (n m : ℕ) (H : MGraph (Fin n) (Fin m)) (col : Fin n → Bool),
      n + m = N → (∀ e u v, H.ends e = s(u, v) → col u ≠ col v) →
      FracPMPolytope H ⊆ PMConvexHull H := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro n m H col hnm hcol
    have hextr : (FracPMPolytope H).extremePoints ℝ ⊆ PMConvexHull H := by
      intro x hx_ext
      have hx_mem : x ∈ FracPMPolytope H := hx_ext.1
      have hx := mem_fracPMPolytope_iff.mp hx_mem
      by_cases hn0 : n = 0
      · subst hn0
        have hm0 : m = 0 := by
          by_contra hne
          rcases h : H.ends ⟨0, Nat.pos_of_ne_zero hne⟩ with ⟨a, _⟩
          exact Fin.elim0 a
        subst hm0
        have hEq : x = pmInd (∅ : Finset (Fin 0)) := funext fun e ↦ Fin.elim0 e
        rw [hEq]
        exact pmInd_mem_pmConvexHull H (isPM_iff.mpr fun v ↦ Fin.elim0 v)
      by_cases hzero : ∃ e₀ : Fin m, x e₀ = 0
      · obtain ⟨e₀, he₀⟩ := hzero
        let E' := { e : Fin m // e ≠ e₀ }
        have hcardE' : Fintype.card E' = m - 1 := card_subtype_ne_fin e₀
        let eE : E' ≃ Fin (m - 1) := Fintype.equivFinOfCardEq hcardE'
        let Hsub : MGraph (Fin n) E' := ⟨fun e ↦ H.ends e.1, fun e ↦ H.loopless e.1⟩
        let H' := equivMGraph (Equiv.refl (Fin n)) eE Hsub
        have hlt : n + (m - 1) < N := by have := Fin.pos e₀; omega
        have hx_sub : (fun e : E' ↦ x e.1) ∈ FracPMPolytope Hsub := by
          rw [mem_fracPMPolytope_iff]
          refine ⟨fun e ↦ hx.1 e.1, fun v ↦ ?_⟩
          have hsum : ∑ e ∈ mInc Hsub v, x e.1 = ∑ e ∈ mInc H v, x e := by
            rw [← Finset.sum_subset (Finset.erase_subset e₀ (mInc H v)) (fun e he hnot ↦ by
              have hEq : e = e₀ := by
                by_contra hne; exact hnot (Finset.mem_erase.mpr ⟨hne, he⟩)
              rw [hEq, he₀])]
            refine Finset.sum_nbij (fun e ↦ e.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
            · intro e he
              refine Finset.mem_erase.mpr ⟨e.2, ?_⟩
              rw [mem_mInc] at he ⊢; exact he
            · intro a _ b _ h; exact Subtype.ext h
            · intro e he
              rw [Finset.mem_coe] at he
              obtain ⟨hne, hinc⟩ := Finset.mem_erase.mp he
              refine ⟨⟨e, hne⟩, ?_, rfl⟩
              rw [Finset.mem_coe, mem_mInc]; exact (mem_mInc H v e).mp hinc
          rw [hsum, hx.2 v]
        have hx' := fracPMPolytope_of_equiv (Equiv.refl (Fin n)) eE Hsub hx_sub
        have hcol' : ∀ e u v, H'.ends e = s(u, v) → col u ≠ col v := fun e u v h ↦ by
          rw [equivMGraph_ends] at h
          change (H.ends (eE.symm e).1).map id = s(u, v) at h
          rw [Sym2.map_id] at h
          exact hcol (eE.symm e).1 u v h
        have hconv' := ih (n + (m - 1)) hlt n (m - 1) H' col rfl hcol' hx'
        have hconvSub := mem_pmConvexHull_of_equiv (Equiv.refl (Fin n)) eE Hsub
          (x := fun e : E' ↦ x e.1) hconv'
        exact lift_pmConvexHull_delete_zero he₀ hconvSub
      push Not at hzero
      have hx_pos : ∀ e, 0 < x e := fun e ↦ lt_of_le_of_ne (hx.1 e) (Ne.symm (hzero e))
      by_cases hone : ∃ e₀ : Fin m, x e₀ = 1
      · obtain ⟨e₀, he₀⟩ := hone
        rcases he₀_ends_raw : H.ends e₀ with ⟨u₀, v₀⟩
        have he₀_ends : H.ends e₀ = s(u₀, v₀) := he₀_ends_raw
        have huv₀ : u₀ ≠ v₀ := by
          intro hEq; subst hEq; exact H.loopless e₀ (he₀_ends ▸ Sym2.mk_isDiag_iff.mpr rfl)
        have honly_u₀ := only_edge_of_eq_one hx_mem hx_pos he₀ (he₀_ends ▸ Sym2.mem_mk_left _ _)
        have honly_v₀ := only_edge_of_eq_one hx_mem hx_pos he₀ (he₀_ends ▸ Sym2.mem_mk_right _ _)
        let V' := { v : Fin n // v ≠ u₀ ∧ v ≠ v₀ }
        let E' := { e : Fin m // e ≠ e₀ }
        have hcardV' : Fintype.card V' = n - 2 := by
          have hEq : (Finset.univ.filter fun v : Fin n ↦ v ≠ u₀ ∧ v ≠ v₀) =
              Finset.univ \ {u₀, v₀} := by ext v; simp [not_or]
          rw [Fintype.card_subtype, hEq, Finset.card_sdiff_of_subset (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin, Finset.card_pair huv₀]
        have hcardE' : Fintype.card E' = m - 1 := card_subtype_ne_fin e₀
        let eV : V' ≃ Fin (n - 2) := Fintype.equivFinOfCardEq hcardV'
        let eE : E' ≃ Fin (m - 1) := Fintype.equivFinOfCardEq hcardE'
        have hends_in : ∀ (e : E') (v : Fin n), v ∈ H.ends e.1 → v ≠ u₀ ∧ v ≠ v₀ :=
          fun e v hv ↦ ⟨fun h ↦ e.2 (honly_u₀ e.1 (h ▸ hv)), fun h ↦ e.2 (honly_v₀ e.1 (h ▸ hv))⟩
        let Hsub := deleteOneMGraph H hends_in
        have hHsub_mem := deleteOneMGraph_mem H hends_in
        let H' := equivMGraph eV eE Hsub
        have hlt : (n - 2) + (m - 1) < N := by
          have hmpos := Fin.pos e₀
          have hn2 : 2 ≤ n := by
            have : ({u₀, v₀} : Finset (Fin n)).card ≤ n := by
              simpa using Finset.card_le_univ ({u₀, v₀} : Finset (Fin n))
            rwa [Finset.card_pair huv₀] at this
          omega
        have hx_sub : (fun e : E' ↦ x e.1) ∈ FracPMPolytope Hsub := by
          rw [mem_fracPMPolytope_iff]
          refine ⟨fun e ↦ hx.1 e.1, fun v ↦ ?_⟩
          have hsum : ∑ e ∈ mInc Hsub v, x e.1 = ∑ e ∈ mInc H v.1, x e := by
            refine Finset.sum_nbij (fun e ↦ e.1) ?_ ?_ ?_ (fun _ _ ↦ rfl)
            · intro e he
              rw [mem_mInc] at he ⊢; exact (hHsub_mem e v).mp he
            · intro a _ b _ h; exact Subtype.ext h
            · intro e he
              rw [Finset.mem_coe, mem_mInc] at he
              have hne : e ≠ e₀ := by
                intro hEq; subst hEq; rw [he₀_ends, Sym2.mem_iff] at he
                rcases he with h | h
                · exact v.2.1 h
                · exact v.2.2 h
              refine ⟨⟨e, hne⟩, ?_, rfl⟩
              rw [Finset.mem_coe, mem_mInc]; exact (hHsub_mem ⟨e, hne⟩ v).mpr he
          rw [hsum, hx.2 v.1]
        have hx' := fracPMPolytope_of_equiv eV eE Hsub hx_sub
        let col' : Fin (n - 2) → Bool := fun v₂ ↦ col (eV.symm v₂).1
        have hcol' : ∀ e u v, H'.ends e = s(u, v) → col' u ≠ col' v := fun e u v h ↦ by
          have hu : (eV.symm u).1 ∈ H.ends (eE.symm e).1 := by
            rw [← hHsub_mem]
            have : u ∈ H'.ends e := h ▸ Sym2.mem_mk_left _ _
            rw [equivMGraph_ends, Sym2.mem_map] at this
            rcases this with ⟨w, hw, hwEq⟩
            exact (eV.injective (hwEq.trans (Equiv.apply_symm_apply eV u).symm)) ▸ hw
          have hv : (eV.symm v).1 ∈ H.ends (eE.symm e).1 := by
            rw [← hHsub_mem]
            have : v ∈ H'.ends e := h ▸ Sym2.mem_mk_right _ _
            rw [equivMGraph_ends, Sym2.mem_map] at this
            rcases this with ⟨w, hw, hwEq⟩
            exact (eV.injective (hwEq.trans (Equiv.apply_symm_apply eV v).symm)) ▸ hw
          have huv : u ≠ v := by
            intro hEq; subst hEq; exact H'.loopless e (h ▸ Sym2.mk_isDiag_iff.mpr rfl)
          have hne_val : (eV.symm u).1 ≠ (eV.symm v).1 := fun hEq ↦
            huv (eV.symm.injective (Subtype.ext hEq))
          rcases h0_raw : H.ends (eE.symm e).1 with ⟨a, b⟩
          have h0 : H.ends (eE.symm e).1 = s(a, b) := h0_raw
          rw [h0, Sym2.mem_iff] at hu hv
          have hsEq : H.ends (eE.symm e).1 = s((eV.symm u).1, (eV.symm v).1) := by
            rw [h0, Sym2.eq_iff]
            rcases hu with h1 | h1 <;> rcases hv with h2 | h2
            · exact absurd (h1.trans h2.symm) hne_val
            · exact Or.inl ⟨h1.symm, h2.symm⟩
            · exact Or.inr ⟨h2.symm, h1.symm⟩
            · exact absurd (h1.trans h2.symm) hne_val
          exact hcol _ _ _ hsEq
        have hconv' := ih ((n - 2) + (m - 1)) hlt (n - 2) (m - 1) H' col' rfl hcol' hx'
        have hconvSub := mem_pmConvexHull_of_equiv eV eE Hsub (x := fun e : E' ↦ x e.1) hconv'
        exact lift_pmConvexHull_delete_one he₀ he₀_ends honly_u₀ honly_v₀ Hsub hHsub_mem hconvSub
      push Not at hone
      have hx_lt_one : ∀ e, x e < 1 := fun e ↦
        lt_of_le_of_ne (le_one_of_mem_fracPMPolytope hx_mem e) (hone e)
      exfalso
      have hm_pos : 0 < m := by
        by_contra hm0
        have hm0' : m = 0 := by omega
        have h0 := hx.2 ⟨0, Nat.pos_of_ne_zero hn0⟩
        have hempty : mInc H ⟨0, Nat.pos_of_ne_zero hn0⟩ = ∅ := by
          ext e; exact Fin.elim0 (hm0' ▸ e)
        rw [hempty, Finset.sum_empty] at h0; norm_num at h0
      have hker_zero : ∀ d : Fin m → ℝ, (∀ v : Fin n, ∑ e ∈ mInc H v, d e = 0) → d = 0 := by
        intro d hd
        let ε : ℝ := Finset.univ.inf' ⟨⟨0, hm_pos⟩, Finset.mem_univ _⟩
          (fun e ↦ x e / (|d e| + 1))
        have hε_pos : 0 < ε :=
          Finset.lt_inf'_iff _ |>.mpr fun e _ ↦ div_pos (hx_pos e) (by positivity)
        have hmem : ∀ sgn : ℝ, |sgn| = 1 → (x + (sgn * ε) • d) ∈ FracPMPolytope H := by
          intro sgn hsgn
          have habs : |sgn * ε| = ε := by rw [abs_mul, hsgn, one_mul, abs_of_pos hε_pos]
          rw [mem_fracPMPolytope_iff]
          refine ⟨fun e ↦ ?_, fun v ↦ ?_⟩
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
            have hle : ε ≤ x e / (|d e| + 1) := Finset.inf'_le _ (Finset.mem_univ e)
            have h1 : ε * (|d e| + 1) ≤ x e := (le_div_iff₀ (by positivity)).mp hle
            have h2 := neg_abs_le (sgn * ε * d e)
            rw [abs_mul, habs] at h2
            linarith
          · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
              ← Finset.mul_sum, hx.2 v, hd v, mul_zero, add_zero]
        have hp := hmem 1 (by norm_num)
        have hm' := hmem (-1) (by norm_num)
        have hmid : x ∈ openSegment ℝ (x + (1 * ε) • d) (x + (-1 * ε) • d) := by
          refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, ?_⟩
          funext e; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
        have hEq := hx_ext.2 hp hm' hmid
        have hd0 : ε • d = 0 := by
          funext e
          have h := congrFun hEq e
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul, Pi.zero_apply] at h ⊢
          linarith
        exact (smul_eq_zero.mp hd0).resolve_left (ne_of_gt hε_pos)
      let L : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) :=
        { toFun := fun d v ↦ ∑ e ∈ mInc H v, d e
          map_add' := fun d₁ d₂ ↦ by funext v; simp [Finset.sum_add_distrib]
          map_smul' := fun c d ↦ by funext v; simp [Finset.mul_sum] }
      have hm_le_n : m ≤ n := by
        have hLinj : Function.Injective L := by
          rw [injective_iff_map_eq_zero]; intro d hd; exact hker_zero d (fun v ↦ congrFun hd v)
        simpa using LinearMap.finrank_le_finrank_of_injective hLinj
      have hdeg_ge2 : ∀ v : Fin n, 2 ≤ (mInc H v).card := fun v ↦ by
        by_contra hlt
        have hle1 : (mInc H v).card ≤ 1 := by omega
        rcases (mInc H v).eq_empty_or_nonempty with hempty | ⟨e, he⟩
        · have h1 := hx.2 v; rw [hempty, Finset.sum_empty] at h1; norm_num at h1
        · have hEq : mInc H v = {e} :=
            Finset.eq_singleton_iff_unique_mem.mpr
              ⟨he, fun f hf ↦ Finset.card_le_one.mp hle1 f hf e he⟩
          have h1 := hx.2 v; rw [hEq, Finset.sum_singleton] at h1
          exact ne_of_lt (hx_lt_one e) h1
      have hhand := handshaking_mgraph H
      rw [Fintype.card_fin] at hhand
      have hsum_ge : 2 * n ≤ ∑ v : Fin n, (mInc H v).card := by
        calc
          2 * n = ∑ _v : Fin n, 2 := by simp [mul_comm]
          _ ≤ ∑ v : Fin n, (mInc H v).card := Finset.sum_le_sum fun v _ ↦ hdeg_ge2 v
      have hdeg_eq2 : ∀ v : Fin n, (mInc H v).card = 2 := fun v ↦ by
        by_contra hne
        have hstrict : ∑ _u : Fin n, 2 < ∑ u : Fin n, (mInc H u).card :=
          Finset.sum_lt_sum (fun u _ ↦ hdeg_ge2 u)
            ⟨v, Finset.mem_univ v, lt_of_le_of_ne (hdeg_ge2 v) (Ne.symm hne)⟩
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hstrict
        omega
      rcases two_regular_cycle_or_odd_cut H hm_pos hdeg_eq2 (some col)
        (fun c hc ↦ by cases hc; exact hcol) with ⟨d, hdne, hd0⟩ | ⟨hnone, _⟩
      · exact hdne (hker_zero d hd0)
      · simp at hnone
    have h1 : convexHull ℝ ((FracPMPolytope H).extremePoints ℝ) ⊆ PMConvexHull H :=
      convexHull_min hextr (convex_pmConvexHull H)
    have h2 : closure (convexHull ℝ ((FracPMPolytope H).extremePoints ℝ)) ⊆ PMConvexHull H :=
      closure_minimal h1 (isClosed_pmConvexHull H)
    rw [closure_convexHull_extremePoints (isCompact_fracPMPolytope H)
      (convex_fracPMPolytope H)] at h2
    exact h2

end Papers.arxiv_2401_03616
