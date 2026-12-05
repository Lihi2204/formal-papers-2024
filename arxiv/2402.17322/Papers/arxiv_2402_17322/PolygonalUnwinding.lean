module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timothy M. Chan, Qizheng He, Jie Xue,
   "Enclosing Points with Geometric Objects", arXiv:2402.17322,
   https://arxiv.org/abs/2402.17322. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17322.PolygonalWinding

import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Polygonal Cycle Unwinding

This module proves the polygonal cycle-unwinding lemma of Chan, He, and Xue,
*Enclosing Points with Geometric Objects* (`arXiv:2402.17322`, `main.tex:374-397`), unconditionally
under standard Lean axioms: every closed polygonal cycle `vs` of length `m` decomposes into
finitely many simple polygons whose edges are subsegments of edges of `vs`, preserving
`polySignedWind` off `polyTrace vs`, with total edge count at most `3 * m - 6` (and `0` when
`m ≤ 2`).
-/

public section

namespace Papers.arxiv_2402_17322

open Complex Set

/-! ### Polygonal cycle unwinding (`main.tex:374-397`) -/

section CycleUnwinding

private theorem exists_cons_cons {L : List ℂ} (h : 2 ≤ L.length) :
    ∃ a b tail, L = a :: b :: tail := by
  rcases L with _ | ⟨a, _ | ⟨b, tail⟩⟩
  · simp at h
  · simp at h
  · exact ⟨a, b, tail, rfl⟩

private theorem exists_cons_cons_cons {L : List ℂ} (h : 3 ≤ L.length) :
    ∃ a b c tail, L = a :: b :: c :: tail := by
  rcases L with _ | ⟨a, _ | ⟨b, _ | ⟨c, tail⟩⟩⟩
  · simp at h
  · simp at h
  · simp at h
  · exact ⟨a, b, c, tail, rfl⟩

private theorem finRotate_val_last {n : ℕ} (hn : 0 < n) :
    (finRotate n ⟨n - 1, by omega⟩).1 = 0 := by
  cases n with
  | zero => omega
  | succ k =>
    have hfin : (⟨k + 1 - 1, by omega⟩ : Fin (k + 1)) = Fin.last k := Fin.ext (by simp)
    rw [hfin, finRotate_last]; rfl

private theorem finRotate_val_mod {n : ℕ} (i : Fin n) :
    (finRotate n i).1 = (i.1 + 1) % n := by
  by_cases hi : i.1 + 1 < n
  · rw [finRotate_val_of_lt i hi, Nat.mod_eq_of_lt hi]
  · have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
    have hi_val : i.1 = n - 1 := by omega
    have hieq : i = ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩ := Fin.ext hi_val
    rw [hieq, finRotate_val_last hn]
    have hadd : n - 1 + 1 = n := Nat.sub_add_cancel hn
    dsimp only
    rw [hadd, Nat.mod_self]

private theorem signedRayCross_sum_polyEdges_eq_zero_of_len_le_two (vs : List ℂ)
    (h : vs.length ≤ 2) (z : ℂ) : polySignedWind vs z = 0 := by
  rcases vs with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩
  · simp [polySignedWind_eq_sum_map, polyEdges_nil]
  · simp [polySignedWind_eq_sum_map, polyEdges_cons]
  · simp only [polySignedWind_eq_sum_map, polyEdges_cons, List.cons_append, List.nil_append,
      List.zip_cons_cons, List.zip_nil_right, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    rw [signedRayCross_reverse a b z]
    omega
  · simp at h

private def rotList (k : ℕ) (vs : List ℂ) : List ℂ :=
  vs.drop k ++ vs.take k

private theorem length_rotList (k : ℕ) (vs : List ℂ) : (rotList k vs).length = vs.length := by
  simp only [rotList, List.length_append, List.length_drop, List.length_take]
  omega

private theorem mem_polyEdges_rotList_iff {k : ℕ} {vs : List ℂ} (hk : k < vs.length)
    (e : ℂ × ℂ) : e ∈ polyEdges (rotList k vs) ↔ e ∈ polyEdges vs := by
  have hperm : ∀ (u v : List ℂ) (a b : ℂ),
      List.Perm (polyEdges ((a :: u) ++ (b :: v))) (polyEdges ((b :: v) ++ (a :: u))) := by
    intro u v a b
    have hzip : ∀ (l₁ l₂ : List ℂ) (x y z : ℂ),
        ((x :: l₁) ++ (y :: l₂)).zip (l₁ ++ (y :: l₂) ++ [z]) =
        (x :: l₁).zip (l₁ ++ [y]) ++ (y :: l₂).zip (l₂ ++ [z]) := by
      intro l₁ l₂ x y z
      induction l₁ generalizing x with
      | nil => simp
      | cons c cs ih =>
        simp only [List.cons_append, List.zip_cons_cons]
        congr 1
        exact ih c
    have h1 : ((a :: u) ++ (b :: v)).zip ((u ++ b :: v) ++ [a]) =
        (a :: u).zip (u ++ [b]) ++ (b :: v).zip (v ++ [a]) := by
      simpa [List.append_assoc] using hzip u v a b a
    have h2 : ((b :: v) ++ (a :: u)).zip ((v ++ a :: u) ++ [b]) =
        (b :: v).zip (v ++ [a]) ++ (a :: u).zip (u ++ [b]) := by
      simpa [List.append_assoc] using hzip v u b a b
    have heq1 : polyEdges ((a :: u) ++ (b :: v)) =
        ((a :: u) ++ (b :: v)).zip ((u ++ b :: v) ++ [a]) := by
      rw [List.cons_append, polyEdges_cons]
    have heq2 : polyEdges ((b :: v) ++ (a :: u)) =
        ((b :: v) ++ (a :: u)).zip ((v ++ a :: u) ++ [b]) := by
      rw [List.cons_append, polyEdges_cons]
    rw [heq1, heq2, h1, h2]
    exact List.perm_append_comm
  by_cases hk0 : k = 0
  · subst hk0; simp [rotList]
  · have htake_ne : vs.take k ≠ [] := by
      intro hnil
      have hlen0 : (vs.take k).length = 0 := by rw [hnil]; rfl
      rw [List.length_take] at hlen0; omega
    have hdrop_ne : vs.drop k ≠ [] := by
      intro hnil
      have hlen0 : (vs.drop k).length = 0 := by rw [hnil]; rfl
      rw [List.length_drop] at hlen0; omega
    cases ht : vs.take k with
    | nil => exact absurd ht htake_ne
    | cons a u =>
      cases hd : vs.drop k with
      | nil => exact absurd hd hdrop_ne
      | cons b v =>
        have hvs : vs = (a :: u) ++ (b :: v) := by
          rw [← ht, ← hd, List.take_append_drop]
        have hrot : rotList k vs = (b :: v) ++ (a :: u) := by
          simp [rotList, ht, hd]
        rw [hrot, hvs]
        exact (hperm u v a b).symm.mem_iff

private theorem polySignedWind_rotList {k : ℕ} {vs : List ℂ} (hk : k < vs.length) (z : ℂ) :
    polySignedWind (rotList k vs) z = polySignedWind vs z := by
  have hperm : List.Perm (polyEdges (rotList k vs)) (polyEdges vs) := by
    by_cases hk0 : k = 0
    · subst hk0; simp [rotList]
    · have htake_ne : vs.take k ≠ [] := by
        intro hnil
        have hlen0 : (vs.take k).length = 0 := by rw [hnil]; rfl
        rw [List.length_take] at hlen0; omega
      have hdrop_ne : vs.drop k ≠ [] := by
        intro hnil
        have hlen0 : (vs.drop k).length = 0 := by rw [hnil]; rfl
        rw [List.length_drop] at hlen0; omega
      cases ht : vs.take k with
      | nil => exact absurd ht htake_ne
      | cons a u =>
        cases hd : vs.drop k with
        | nil => exact absurd hd hdrop_ne
        | cons b v =>
          have hvs : vs = (a :: u) ++ (b :: v) := by rw [← ht, ← hd, List.take_append_drop]
          have hrot : rotList k vs = (b :: v) ++ (a :: u) := by simp [rotList, ht, hd]
          rw [hrot, hvs]
          have hzip : ∀ (l₁ l₂ : List ℂ) (x y w : ℂ),
              ((x :: l₁) ++ (y :: l₂)).zip (l₁ ++ (y :: l₂) ++ [w]) =
              (x :: l₁).zip (l₁ ++ [y]) ++ (y :: l₂).zip (l₂ ++ [w]) := by
            intro l₁ l₂ x y w
            induction l₁ generalizing x with
            | nil => simp
            | cons c cs ih =>
              simp only [List.cons_append, List.zip_cons_cons]
              congr 1; exact ih c
          have h1 : polyEdges ((a :: u) ++ (b :: v)) =
              (a :: u).zip (u ++ [b]) ++ (b :: v).zip (v ++ [a]) := by
            rw [List.cons_append, polyEdges_cons]
            simpa [List.append_assoc] using hzip u v a b a
          have h2 : polyEdges ((b :: v) ++ (a :: u)) =
              (b :: v).zip (v ++ [a]) ++ (a :: u).zip (u ++ [b]) := by
            rw [List.cons_append, polyEdges_cons]
            simpa [List.append_assoc] using hzip v u b a b
          rw [h1, h2]
          exact List.perm_append_comm
  rw [polySignedWind_eq_sum_map, polySignedWind_eq_sum_map]
  exact (hperm.map _).sum_eq

private theorem collinear_mem_segment_of_inter_ne {a b c x : ℂ}
    (hxab : x ∈ segment ℝ a b) (hxbc : x ∈ segment ℝ b c) (hxb : x ≠ b) :
    a ∈ segment ℝ b c ∨ c ∈ segment ℝ a b := by
  rw [segment_eq_image'] at hxab hxbc
  obtain ⟨s, hs, hxs⟩ := hxab
  obtain ⟨t, ht, hxt⟩ := hxbc
  have h1s_pos : 0 < 1 - s := by
    by_contra hle
    have hs1 : s = 1 := by linarith [hs.2]
    subst hs1
    simp at hxs
    exact hxb hxs.symm
  have ht_pos : 0 < t := by
    by_contra hle
    have ht0 : t = 0 := by linarith [ht.1]
    subst ht0
    simp at hxt
    exact hxb hxt.symm
  have hvec : (1 - s) • (a - b) = t • (c - b) := by
    dsimp only at hxs hxt
    have h1 : x - b = (1 - s) • (a - b) := by
      rw [← hxs, sub_smul, one_smul, smul_sub, smul_sub]; abel
    have h2 : x - b = t • (c - b) := by rw [← hxt]; abel
    exact h1.symm.trans h2
  rcases le_total (1 - s) t with hle | hle
  · right
    rw [segment_symm, segment_eq_image']
    refine ⟨(1 - s) / t, ⟨div_nonneg h1s_pos.le ht_pos.le, (div_le_one ht_pos).mpr hle⟩, ?_⟩
    dsimp only
    have hmul : ((1 - s) / t) • (a - b) = c - b := by
      rw [div_eq_inv_mul, mul_smul, hvec, inv_smul_smul₀ (ne_of_gt ht_pos)]
    rw [hmul]; abel
  · left
    rw [segment_eq_image']
    refine ⟨t / (1 - s), ⟨div_nonneg ht_pos.le h1s_pos.le, (div_le_one h1s_pos).mpr hle⟩, ?_⟩
    dsimp only
    have hmul : (t / (1 - s)) • (c - b) = a - b := by
      rw [div_eq_inv_mul, mul_smul, ← hvec, inv_smul_smul₀ (ne_of_gt h1s_pos)]
    rw [hmul]; abel

private theorem mem_openSegment_iff_lineMap {a b x : ℂ} (hab : a ≠ b) :
    x ∈ segment ℝ a b ∧ x ≠ a ∧ x ≠ b ↔
      ∃ t ∈ Set.Ioo (0 : ℝ) 1, AffineMap.lineMap a b t = x := by
  constructor
  · rintro ⟨hx, hxa, hxb⟩
    rw [segment_eq_image] at hx
    obtain ⟨t, ht, hxt⟩ := hx
    dsimp only at hxt
    refine ⟨t, ⟨?_, ?_⟩, ?_⟩
    · exact lt_of_le_of_ne ht.1 (fun h0 ↦ hxa (by subst h0; simpa using hxt.symm))
    · exact lt_of_le_of_ne ht.2 (fun h1 ↦ hxb (by subst h1; simpa using hxt.symm))
    · rw [AffineMap.lineMap_apply_module', smul_sub]
      rw [sub_smul, one_smul] at hxt
      linear_combination hxt
  · rintro ⟨t, ht, rfl⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [segment_eq_image]
      refine ⟨t, ⟨ht.1.le, ht.2.le⟩, ?_⟩
      dsimp only
      rw [AffineMap.lineMap_apply_module', sub_smul, one_smul, smul_sub]
      abel
    · intro heq
      rw [AffineMap.lineMap_apply_module'] at heq
      have h0 : t • (b - a) = 0 := by linear_combination heq
      rcases smul_eq_zero.mp h0 with ht0 | hba
      · linarith [ht.1]
      · exact hab (sub_eq_zero.mp hba).symm
    · intro heq
      rw [AffineMap.lineMap_apply_module'] at heq
      have h0 : (1 - t) • (b - a) = 0 := by
        have h1 : t • (b - a) + a - b = -((1 - t) • (b - a)) := by
          rw [sub_smul, one_smul]; abel
        have h2 : -((1 - t) • (b - a)) = 0 := by rw [← h1, heq, sub_self]
        exact neg_eq_zero.mp h2
      rcases smul_eq_zero.mp h0 with ht1 | hba
      · linarith [ht.2]
      · exact hab (sub_eq_zero.mp hba).symm

/-- Edge-subdivision property: every edge of `P` is a subsegment of some edge of `vs`. -/
def EdgesSubsegmentOf (P vs : List ℂ) : Prop :=
  ∀ e ∈ polyEdges P, ∃ e₀ ∈ polyEdges vs, segment ℝ e.1 e.2 ⊆ segment ℝ e₀.1 e₀.2

/-- Pointwise characterization of `EdgesSubsegmentOf`. -/
theorem edgesSubsegmentOf_iff {P vs : List ℂ} :
    EdgesSubsegmentOf P vs ↔
      ∀ e ∈ polyEdges P, ∃ e₀ ∈ polyEdges vs, segment ℝ e.1 e.2 ⊆ segment ℝ e₀.1 e₀.2 := by
  rfl

theorem EdgesSubsegmentOf.refl (vs : List ℂ) : EdgesSubsegmentOf vs vs :=
  fun e he ↦ ⟨e, he, Set.Subset.rfl⟩

theorem EdgesSubsegmentOf.trans {P₁ P₂ P₃ : List ℂ}
    (h12 : EdgesSubsegmentOf P₁ P₂) (h23 : EdgesSubsegmentOf P₂ P₃) :
    EdgesSubsegmentOf P₁ P₃ := fun e he ↦ by
  obtain ⟨e₁, he₁, hsub₁⟩ := h12 e he
  obtain ⟨e₂, he₂, hsub₂⟩ := h23 e₁ he₁
  exact ⟨e₂, he₂, hsub₁.trans hsub₂⟩

theorem EdgesSubsegmentOf.polyTrace_subset {P vs : List ℂ} (h : EdgesSubsegmentOf P vs) :
    polyTrace P ⊆ polyTrace vs := by
  intro z hz
  rw [polyTrace_eq_biUnion_polyEdges] at hz ⊢
  simp only [Set.mem_iUnion, exists_prop] at hz ⊢
  obtain ⟨e, he, hze⟩ := hz
  obtain ⟨e₀, he₀, hsub⟩ := h e he
  exact ⟨e₀, he₀, hsub hze⟩

private theorem signedRayCross_collinear_cancel {a b c : ℂ} (hab : a ≠ b) (hbc : b ≠ c)
    (h : a ∈ segment ℝ b c ∨ c ∈ segment ℝ a b) (z : ℂ) :
    signedRayCross a b z + signedRayCross b c z = signedRayCross a c z := by
  by_cases hac : a = c
  · subst hac
    rw [signedRayCross_reverse a b z, signedRayCross_self]
    omega
  · rcases h with ha | hc
    · obtain ⟨t, ht, hline⟩ := (mem_openSegment_iff_lineMap hbc).mp ⟨ha, hab, hac⟩
      have hsp := signedRayCross_split b c z ht
      rw [hline, signedRayCross_reverse a b z] at hsp
      omega
    · obtain ⟨t, ht, hline⟩ :=
        (mem_openSegment_iff_lineMap hab).mp ⟨hc, Ne.symm hac, Ne.symm hbc⟩
      have hsp := signedRayCross_split a b z ht
      rw [hline, signedRayCross_reverse b c z] at hsp
      omega

private theorem poly_drop_second {a b c : ℂ} {t : List ℂ} (hab : a ≠ b) (hbc : b ≠ c)
    (hcol : a ∈ segment ℝ b c ∨ c ∈ segment ℝ a b) :
    EdgesSubsegmentOf (a :: c :: t) (a :: b :: c :: t) ∧
      ∀ z : ℂ, polySignedWind (a :: b :: c :: t) z = polySignedWind (a :: c :: t) z := by
  refine ⟨?_, ?_⟩
  · intro e he
    rw [polyEdges_cons] at he; simp only [List.cons_append, List.zip_cons_cons] at he
    have he_big : polyEdges (a :: b :: c :: t) =
        (a, b) :: (b, c) :: (c :: t).zip (t ++ [a]) := by
      rw [polyEdges_cons]; simp only [List.cons_append, List.zip_cons_cons]
    rcases List.mem_cons.mp he with rfl | het
    · rcases hcol with ha | hc
      · refine ⟨(b, c), by rw [he_big]; exact List.mem_cons_of_mem (a, b) List.mem_cons_self, ?_⟩
        exact (convex_segment b c).segment_subset ha (right_mem_segment ℝ b c)
      · refine ⟨(a, b), by rw [he_big]; exact List.mem_cons_self, ?_⟩
        exact (convex_segment a b).segment_subset (left_mem_segment ℝ a b) hc
    · exact ⟨e, by rw [he_big]; exact List.mem_cons_of_mem (a, b) (List.mem_cons_of_mem (b, c) het),
        Set.Subset.rfl⟩
  · intro z
    rw [polySignedWind_eq_sum_map, polySignedWind_eq_sum_map, polyEdges_cons, polyEdges_cons]
    simp only [List.cons_append, List.zip_cons_cons]
    simp only [List.map_cons, List.sum_cons]
    have hc := signedRayCross_collinear_cancel hab hbc hcol z
    omega

private theorem polyEdges_split_at {vs : List ℂ} {j : ℕ} (hj1 : 1 ≤ j) (hjm : j < vs.length) :
    let u := vs.take j
    let v := vs.drop j
    let v₀ := vs[0]'(by omega)
    let vj := vs[j]'hjm
    let vj1 := vs[j - 1]'(by omega)
    let vlast := vs[vs.length - 1]'(by omega)
    (∀ z : ℂ, polySignedWind vs z =
        polySignedWind u z + polySignedWind v z -
          signedRayCross vj1 v₀ z - signedRayCross vlast vj z +
          signedRayCross vj1 vj z + signedRayCross vlast v₀ z) ∧
      (∀ e ∈ polyEdges u, e = (vj1, v₀) ∨ e ∈ polyEdges vs) ∧
      (∀ e ∈ polyEdges v, e = (vlast, vj) ∨ e ∈ polyEdges vs) := by
  have hzip_append : ∀ (l₁ l₂ : List ℂ) (x y z : ℂ),
      ((x :: l₁) ++ (y :: l₂)).zip (l₁ ++ (y :: l₂) ++ [z]) =
      (x :: l₁).zip (l₁ ++ [y]) ++ (y :: l₂).zip (l₂ ++ [z]) := by
    intro l₁ l₂ x y z
    induction l₁ generalizing x with
    | nil => simp
    | cons c cs ih =>
      simp only [List.cons_append, List.zip_cons_cons]
      congr 1
      exact ih c
  have hzip_last : ∀ (l : List ℂ) (a c : ℂ),
      (a :: l).zip (l ++ [c]) =
        (a :: l).zip l ++ [((a :: l)[l.length]'(by simp), c)] := by
    intro l a c
    induction l generalizing a with
    | nil => simp
    | cons b s ih =>
      simp only [List.cons_append, List.zip_cons_cons, List.length_cons, List.getElem_cons_succ]
      congr 1
      exact ih b
  have hu_ne : vs.take j ≠ [] := by
    intro h; have hlen0 : (vs.take j).length = 0 := by rw [h]; rfl
    rw [List.length_take] at hlen0; omega
  have hv_ne : vs.drop j ≠ [] := by
    intro h; have hlen0 : (vs.drop j).length = 0 := by rw [h]; rfl
    rw [List.length_drop] at hlen0; omega
  obtain ⟨a, l₁, hu⟩ : ∃ a l₁, vs.take j = a :: l₁ := by
    cases h : vs.take j with
    | nil => exact absurd h hu_ne
    | cons a l₁ => exact ⟨a, l₁, rfl⟩
  obtain ⟨b, l₂, hv⟩ : ∃ b l₂, vs.drop j = b :: l₂ := by
    cases h : vs.drop j with
    | nil => exact absurd h hv_ne
    | cons b l₂ => exact ⟨b, l₂, rfl⟩
  have hvs : vs = (a :: l₁) ++ (b :: l₂) := by rw [← hu, ← hv, List.take_append_drop]
  have hl1_len : l₁.length = j - 1 := by
    have := congrArg List.length hu; simp at this; omega
  have hl2_len : l₂.length = vs.length - j - 1 := by
    have := congrArg List.length hv; simp at this; omega
  have ha_eq : a = vs[0]'(by omega) := by
    have h : (vs.take j)[0]'(by rw [hu]; simp) = a := by simp [hu]
    simpa [List.getElem_take] using h.symm
  have hb_eq : b = vs[j]'hjm := by
    have h : (vs.drop j)[0]'(by rw [hv]; simp) = b := by simp [hv]
    simpa [List.getElem_drop] using h.symm
  have hl1_last : (a :: l₁)[l₁.length]'(by simp) = vs[j - 1]'(by omega) := by
    have h : (vs.take j)[j - 1]'(by rw [List.length_take]; omega) = vs[j - 1]'(by omega) :=
      List.getElem_take
    simpa [hu, hl1_len] using h
  have hl2_last : (b :: l₂)[l₂.length]'(by simp) = vs[vs.length - 1]'(by omega) := by
    have h : (vs.drop j)[vs.length - 1 - j]'(by rw [List.length_drop]; omega) =
        vs[j + (vs.length - 1 - j)]'(by omega) := List.getElem_drop
    have hidx : vs[j + (vs.length - 1 - j)]'(by omega) = vs[vs.length - 1]'(by omega) := by
      congr 1; omega
    have hidx2 : vs.length - 1 - j = l₂.length := by omega
    rw [hidx] at h
    simpa [hv, hidx2] using h
  have hE_vs : polyEdges vs =
      ((a :: l₁).zip l₁ ++ [((a :: l₁)[l₁.length]'(by simp), b)]) ++
      ((b :: l₂).zip l₂ ++ [((b :: l₂)[l₂.length]'(by simp), a)]) := by
    have h1 : polyEdges vs = (a :: l₁).zip (l₁ ++ [b]) ++ (b :: l₂).zip (l₂ ++ [a]) := by
      conv_lhs => rw [hvs]
      simpa [polyEdges_cons, List.append_assoc] using hzip_append l₁ l₂ a b a
    rw [h1, hzip_last l₁ a b, hzip_last l₂ b a]
  have hE_u : polyEdges (a :: l₁) =
      (a :: l₁).zip l₁ ++ [((a :: l₁)[l₁.length]'(by simp), a)] := by
    simpa [polyEdges_cons] using hzip_last l₁ a a
  have hE_v : polyEdges (b :: l₂) =
      (b :: l₂).zip l₂ ++ [((b :: l₂)[l₂.length]'(by simp), b)] := by
    simpa [polyEdges_cons] using hzip_last l₂ b b
  refine ⟨fun z ↦ ?_, fun e he ↦ ?_, fun e he ↦ ?_⟩
  · rw [hu, hv, polySignedWind_eq_sum_map, polySignedWind_eq_sum_map,
      polySignedWind_eq_sum_map, hE_vs, hE_u, hE_v]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil, add_zero]
    rw [hl1_last, hl2_last, ha_eq, hb_eq]
    omega
  · rw [hu, hE_u, List.mem_append, List.mem_singleton] at he
    rcases he with h1 | rfl
    · right; rw [hE_vs]; exact List.mem_append_left _ (List.mem_append_left _ h1)
    · left; rw [hl1_last, ha_eq]
  · rw [hv, hE_v, List.mem_append, List.mem_singleton] at he
    rcases he with h1 | rfl
    · right; rw [hE_vs]; exact List.mem_append_right _ (List.mem_append_left _ h1)
    · left; rw [hl2_last, hb_eq]

private theorem poly_split_vertex_on_edge {ws : List ℂ} {j : ℕ}
    (hj1 : 1 ≤ j) (hjm : j + 1 < ws.length)
    (hmem : ws[0]'(by omega) ∈ segment ℝ (ws[j]'(by omega)) (ws[j + 1]'hjm))
    (hne1 : ws[0]'(by omega) ≠ ws[j]'(by omega))
    (hne2 : ws[0]'(by omega) ≠ ws[j + 1]'hjm) :
    let v₀ := ws[0]'(by omega)
    let u₁ := ws.take (j + 1)
    let u₂ := v₀ :: ws.drop (j + 1)
    u₁.length = j + 1 ∧ u₂.length = ws.length - j ∧
      EdgesSubsegmentOf u₁ ws ∧ EdgesSubsegmentOf u₂ ws ∧
      ∀ z : ℂ, polySignedWind ws z = polySignedWind u₁ z + polySignedWind u₂ z := by
  have hne_edge : ws[j]'(by omega) ≠ ws[j + 1]'hjm := fun heq ↦
    hne1 (by
      rw [heq, segment_same, Set.mem_singleton_iff] at hmem
      exact hmem.trans heq.symm)
  obtain ⟨t, ht, hline⟩ := (mem_openSegment_iff_lineMap hne_edge).mp ⟨hmem, hne1, hne2⟩
  have hsp := polyEdges_split_at (vs := ws) (j := j + 1) (by omega) hjm
  have hdrop_ne : ws.drop (j + 1) ≠ [] := by
    intro h; have := congrArg List.length h; simp at this; omega
  obtain ⟨c, rest, hd⟩ : ∃ c rest, ws.drop (j + 1) = c :: rest := by
    cases h : ws.drop (j + 1) with
    | nil => exact absurd h hdrop_ne
    | cons c rest => exact ⟨c, rest, rfl⟩
  have hc_eq : c = ws[j + 1]'hjm := by
    have h : (ws.drop (j + 1))[0]'(by rw [hd]; simp) = c := by simp [hd]
    simpa [List.getElem_drop] using h.symm
  have hlast_eq : (c :: rest)[rest.length]'(by simp) = ws[ws.length - 1]'(by omega) := by
    have hlen_d : (c :: rest).length = ws.length - (j + 1) := by rw [← hd, List.length_drop]
    have h : (ws.drop (j + 1))[rest.length]'(by rw [hd]; simp) =
        ws[j + 1 + rest.length]'(by simp at hlen_d; omega) := List.getElem_drop
    have hidx : ws[j + 1 + rest.length]'(by simp at hlen_d; omega) =
        ws[ws.length - 1]'(by omega) := by
      congr 1; simp at hlen_d; omega
    rw [hidx] at h
    simpa [hd] using h
  have hzip_last : ∀ (l : List ℂ) (a b : ℂ),
      (a :: l).zip (l ++ [b]) = (a :: l).zip l ++ [((a :: l)[l.length]'(by simp), b)] := by
    intro l a b
    induction l generalizing a with
    | nil => simp
    | cons x xs ih =>
      simp only [List.cons_append, List.zip_cons_cons, List.length_cons, List.getElem_cons_succ]
      congr 1; exact ih x
  set v₀ := ws[0]'(by omega)
  have hE_u2 : polyEdges (v₀ :: c :: rest) =
      (v₀, c) :: ((c :: rest).zip rest ++ [(ws[ws.length - 1]'(by omega), v₀)]) := by
    rw [polyEdges_cons]
    simp only [List.cons_append, List.zip_cons_cons]
    congr 1
    rw [hzip_last rest c v₀, hlast_eq]
  have hE_drop : polyEdges (c :: rest) =
      (c :: rest).zip rest ++ [(ws[ws.length - 1]'(by omega), c)] := by
    rw [polyEdges_cons]
    rw [hzip_last rest c c, hlast_eq]
  have hedge_j_mem : (ws[j]'(by omega), ws[j + 1]'hjm) ∈ polyEdges ws := by
    have hg := getElem_polyEdges ws j (by omega)
    have hrot : (finRotate ws.length ⟨j, by omega⟩).1 = j + 1 :=
      finRotate_val_of_lt _ (by omega)
    have hmem_e : (polyEdges ws)[j]'(by rw [length_polyEdges]; omega) ∈ polyEdges ws :=
      List.getElem_mem _
    rw [hg, polyOfList_apply, polyOfList_apply] at hmem_e
    simp only [hrot] at hmem_e
    exact hmem_e
  have hlast_mem : (ws[ws.length - 1]'(by omega), v₀) ∈ polyEdges ws := by
    have hg := getElem_polyEdges ws (ws.length - 1) (by omega)
    have hrot : (finRotate ws.length ⟨ws.length - 1, by omega⟩).1 = 0 :=
      finRotate_val_last (by omega)
    have hmem_e : (polyEdges ws)[ws.length - 1]'(by rw [length_polyEdges]; omega) ∈
        polyEdges ws := List.getElem_mem _
    rw [hg, polyOfList_apply, polyOfList_apply] at hmem_e
    simp only [hrot] at hmem_e
    exact hmem_e
  refine ⟨by simp; omega, by simp; omega, ?_, ?_, ?_⟩
  · intro e he
    rcases hsp.2.1 e he with rfl | hws
    · refine ⟨(ws[j]'(by omega), ws[j + 1]'hjm), hedge_j_mem, ?_⟩
      exact (convex_segment _ _).segment_subset (left_mem_segment ℝ _ _)
        (by simpa [v₀] using hmem)
    · exact ⟨e, hws, Set.Subset.rfl⟩
  · intro e he
    rw [hd, hE_u2] at he
    rcases List.mem_cons.mp he with rfl | he'
    · refine ⟨(ws[j]'(by omega), ws[j + 1]'hjm), hedge_j_mem, ?_⟩
      rw [hc_eq]
      exact (convex_segment _ _).segment_subset (by simpa [v₀] using hmem)
        (right_mem_segment ℝ _ _)
    · rcases List.mem_append.mp he' with hzip_m | hlast_m
      · have hzip_in : ∀ p ∈ (c :: rest).zip rest, p ∈ polyEdges ws := by
          intro p hp
          have hlen_z : ((c :: rest).zip rest).length = rest.length := by simp
          obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hp
          rw [hlen_z] at hr
          have hlen_d : (c :: rest).length = ws.length - (j + 1) := by
            rw [← hd, List.length_drop]
          have hr_ws : j + 1 + r + 1 < ws.length := by simp at hlen_d; omega
          have hg := getElem_polyEdges ws (j + 1 + r) (by omega)
          have hrot : (finRotate ws.length ⟨j + 1 + r, by omega⟩).1 = j + 1 + r + 1 :=
            finRotate_val_of_lt _ (by omega)
          have hp1 : ((c :: rest).zip rest)[r]'(by simp; omega) =
              (ws[j + 1 + r]'(by omega), ws[j + 1 + r + 1]'hr_ws) := by
            rw [List.getElem_zip]
            apply Prod.ext
            · have h := List.getElem_drop (xs := ws) (i := j + 1) (j := r)
                (h := by rw [List.length_drop]; omega)
              simpa [hd] using h
            · have h := List.getElem_drop (xs := ws) (i := j + 1) (j := r + 1)
                (h := by rw [List.length_drop]; omega)
              have hget : (c :: rest)[r + 1]'(by simp; omega) = rest[r]'hr := rfl
              rw [← hget]
              simpa [hd, Nat.add_assoc] using h
          rw [hp1]
          have hmem_e : (polyEdges ws)[j + 1 + r]'(by rw [length_polyEdges]; omega) ∈
              polyEdges ws := List.getElem_mem _
          rw [hg, polyOfList_apply, polyOfList_apply] at hmem_e
          simp only [hrot] at hmem_e
          exact hmem_e
        exact ⟨e, hzip_in e hzip_m, Set.Subset.rfl⟩
      · rw [List.mem_singleton.mp hlast_m]
        exact ⟨_, hlast_mem, Set.Subset.rfl⟩
  · intro z
    have hw_split := hsp.1 z
    have hsrc_split := signedRayCross_split (ws[j]'(by omega)) (ws[j + 1]'hjm) z ht
    rw [hline] at hsrc_split
    have hwind_u2 : polySignedWind (v₀ :: ws.drop (j + 1)) z =
        polySignedWind (ws.drop (j + 1)) z -
          signedRayCross (ws[ws.length - 1]'(by omega)) (ws[j + 1]'hjm) z +
          signedRayCross v₀ (ws[j + 1]'hjm) z +
          signedRayCross (ws[ws.length - 1]'(by omega)) v₀ z := by
      rw [hd, polySignedWind_eq_sum_map, polySignedWind_eq_sum_map, hE_u2, hE_drop, hc_eq]
      simp only [List.map_cons, List.map_append, List.map_nil, List.sum_cons, List.sum_append,
        List.sum_nil, add_zero]
      omega
    have hsub1 : j + 1 - 1 = j := by omega
    simp only [hsub1] at hw_split
    omega

private theorem poly_split_interior_crossing {ws : List ℂ} {j : ℕ} {x : ℂ}
    (hj2 : 2 ≤ j) (hjm : j + 2 ≤ ws.length)
    (hx0 : x ∈ segment ℝ (ws[0]'(by omega)) (ws[1]'(by omega)))
    (hx0_ne1 : x ≠ ws[0]'(by omega)) (hx0_ne2 : x ≠ ws[1]'(by omega))
    (hxj : x ∈ segment ℝ (ws[j]'(by omega)) (ws[j + 1]'(by omega)))
    (hxj_ne1 : x ≠ ws[j]'(by omega)) (hxj_ne2 : x ≠ ws[j + 1]'(by omega)) :
    let u₁ := x :: (ws.drop 1).take j
    let u₂ := x :: ws.drop (j + 1) ++ [ws[0]'(by omega)]
    u₁.length = j + 1 ∧ u₂.length = ws.length - j + 1 ∧
      EdgesSubsegmentOf u₁ ws ∧ EdgesSubsegmentOf u₂ ws ∧
      ∀ z : ℂ, polySignedWind ws z = polySignedWind u₁ z + polySignedWind u₂ z := by
  have hne0 : ws[0]'(by omega) ≠ ws[1]'(by omega) := fun heq ↦
    hx0_ne1 (by rw [heq, segment_same, Set.mem_singleton_iff] at hx0; exact hx0.trans heq.symm)
  have hnej : ws[j]'(by omega) ≠ ws[j + 1]'(by omega) := fun heq ↦
    hxj_ne1 (by rw [heq, segment_same, Set.mem_singleton_iff] at hxj; exact hxj.trans heq.symm)
  obtain ⟨t₀, ht₀, hline₀⟩ := (mem_openSegment_iff_lineMap hne0).mp ⟨hx0, hx0_ne1, hx0_ne2⟩
  obtain ⟨tj, htj, hlinej⟩ := (mem_openSegment_iff_lineMap hnej).mp ⟨hxj, hxj_ne1, hxj_ne2⟩
  -- Insert `x` after vertex `0` to get `ws' = x :: ws.drop 1 ++ [ws[0]]` of length `m + 1`,
  -- then apply `poly_split_vertex_on_edge`!
  obtain ⟨v₀, v₁, rest', hws_eq⟩ : ∃ v₀ v₁ rest', ws = v₀ :: v₁ :: rest' := by
    rcases ws with _ | ⟨v₀, _ | ⟨v₁, rest'⟩⟩
    · simp at hjm
    · simp at hjm
    · exact ⟨v₀, v₁, rest', rfl⟩
  have hv₀ : v₀ = ws[0]'(by omega) := by simp [hws_eq]
  have hv₁ : v₁ = ws[1]'(by omega) := by simp [hws_eq]
  let ws' : List ℂ := x :: v₁ :: rest' ++ [v₀]
  have hws'_len : ws'.length = ws.length + 1 := by simp [ws', hws_eq]
  have hws'_edges : polyEdges ws' =
      (x, v₁) :: (v₁ :: rest').zip (rest' ++ [v₀]) ++ [(v₀, x)] := by
    have hzip_append : ∀ (l₁ : List ℂ) (a b c : ℂ),
        ((a :: l₁) ++ [b]).zip ((l₁ ++ [b]) ++ [c]) =
          (a :: l₁).zip (l₁ ++ [b]) ++ [(b, c)] := by
      intro l₁ a b c
      induction l₁ generalizing a with
      | nil => simp
      | cons y ys ih =>
        simp only [List.cons_append, List.zip_cons_cons]
        congr 1; exact ih y
    dsimp only [ws']
    rw [List.cons_append, polyEdges_cons]
    simp only [List.cons_append, List.zip_cons_cons]
    exact congrArg ((x, v₁) :: ·) (hzip_append rest' v₁ v₀ x)
  have hws_edges : polyEdges ws = (v₀, v₁) :: (v₁ :: rest').zip (rest' ++ [v₀]) := by
    rw [hws_eq, polyEdges_cons]; simp
  have hws'_sub : EdgesSubsegmentOf ws' ws := by
    intro e he
    rw [hws'_edges] at he
    rcases List.mem_append.mp he with h1 | h2
    · rcases List.mem_cons.mp h1 with rfl | hmid
      · refine ⟨(v₀, v₁), by rw [hws_edges]; exact List.mem_cons_self, ?_⟩
        exact (convex_segment v₀ v₁).segment_subset (by simpa [hv₀, hv₁] using hx0)
          (right_mem_segment ℝ v₀ v₁)
      · exact ⟨e, by rw [hws_edges]; exact List.mem_cons_of_mem _ hmid, Set.Subset.rfl⟩
    · rw [List.mem_singleton.mp h2]
      refine ⟨(v₀, v₁), by rw [hws_edges]; exact List.mem_cons_self, ?_⟩
      exact (convex_segment v₀ v₁).segment_subset (left_mem_segment ℝ v₀ v₁)
        (by simpa [hv₀, hv₁] using hx0)
  have hws'_wind : ∀ z : ℂ, polySignedWind ws' z = polySignedWind ws z := by
    intro z
    rw [polySignedWind_eq_sum_map, polySignedWind_eq_sum_map, hws'_edges, hws_edges]
    simp only [List.map_append, List.sum_append, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil, add_zero]
    have hsp0 := signedRayCross_split (ws[0]'(by omega)) (ws[1]'(by omega)) z ht₀
    rw [hline₀, ← hv₀, ← hv₁] at hsp0
    omega
  -- In `ws'`, index `0` is `x`, index `j` is `ws[j]`, index `j + 1` is `ws[j + 1]`!
  have hws'_0 : ws'[0]'(by omega) = x := rfl
  have hws'_j : ws'[j]'(by omega) = ws[j]'(by omega) := by
    have h1 : j < (x :: v₁ :: rest').length := by
      have hlen_ws : ws.length = rest'.length + 2 := by simp [hws_eq]
      simp; omega
    have h2 : ws' = (x :: v₁ :: rest') ++ [v₀] := rfl
    have hget : ws'[j]'(by omega) = (x :: v₁ :: rest')[j]'h1 := by
      simp only [h2, List.getElem_append_left h1]
    rw [hget]
    have hwsj : ws[j]'(by omega) = (v₀ :: v₁ :: rest')[j]'(by rw [← hws_eq]; omega) := by
      simp [hws_eq]
    rw [hwsj]
    cases j with
    | zero => omega
    | succ k => simp
  have hws'_j1 : ws'[j + 1]'(by omega) = ws[j + 1]'(by omega) := by
    have h1 : j + 1 < (x :: v₁ :: rest').length := by
      have hlen_ws : ws.length = rest'.length + 2 := by simp [hws_eq]
      simp; omega
    have h2 : ws' = (x :: v₁ :: rest') ++ [v₀] := rfl
    have hget : ws'[j + 1]'(by omega) = (x :: v₁ :: rest')[j + 1]'h1 := by
      simp only [h2, List.getElem_append_left h1]
    rw [hget]
    have hwsj1 : ws[j + 1]'(by omega) = (v₀ :: v₁ :: rest')[j + 1]'(by rw [← hws_eq]; omega) := by
      simp [hws_eq]
    rw [hwsj1]
    simp
  have hsp := poly_split_vertex_on_edge (ws := ws') (j := j) (by omega) (by omega)
    (by rw [hws'_0, hws'_j, hws'_j1]; exact hxj)
    (by rw [hws'_0, hws'_j]; exact hxj_ne1)
    (by rw [hws'_0, hws'_j1]; exact hxj_ne2)
  have hu1_eq : ws'.take (j + 1) = x :: (ws.drop 1).take j := by
    have h2 : ws' = x :: ((ws.drop 1) ++ [v₀]) := by simp [ws', hws_eq]
    rw [h2, List.take_succ_cons, List.take_append_of_le_length (by simp; omega)]
  have hu2_eq : ws'[0]'(by omega) :: ws'.drop (j + 1) =
      x :: ws.drop (j + 1) ++ [ws[0]'(by omega)] := by
    have h2 : ws' = x :: ((ws.drop 1) ++ [v₀]) := by simp [ws', hws_eq]
    rw [hws'_0, h2, List.drop_succ_cons, List.drop_append_of_le_length (by simp; omega),
      List.drop_drop, ← hv₀]
    simp [Nat.add_comm]
  obtain ⟨h1_len, h2_len, h1_sub, h2_sub, h12_wind⟩ := hsp
  rw [hu1_eq] at h1_len h1_sub h12_wind
  rw [hu2_eq] at h2_len h2_sub h12_wind
  refine ⟨h1_len, by omega, h1_sub.trans hws'_sub, h2_sub.trans hws'_sub, fun z ↦ ?_⟩
  rw [← hws'_wind z]
  exact h12_wind z

/-- **Polygonal cycle unwinding (`main.tex:374-397`)**: any closed polygonal loop `vs` of length
`m` decomposes into finitely many simple polygons whose edges are subsegments of edges of `vs`,
preserving `polySignedWind` off `polyTrace vs`, with total edge count at most `3 * m - 6`
(and `0` when `m ≤ 2`). -/
theorem exists_unwindPolygon :
    ∀ (m : ℕ) (vs : List ℂ), vs.length = m →
      ∃ simples : List (List ℂ),
        (∀ P ∈ simples, IsSimplePoly P) ∧
        (∀ P ∈ simples, EdgesSubsegmentOf P vs) ∧
        (∀ z : ℂ, z ∉ polyTrace vs →
          polySignedWind vs z = (simples.map fun P ↦ polySignedWind P z).sum) ∧
        (simples.map List.length).sum ≤ if 3 ≤ m then 3 * m - 6 else 0 := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro vs hlen
    by_cases hm3 : m < 3
    · refine ⟨[], by simp, by simp, fun z _ ↦ ?_, by simp [not_le.mpr hm3]⟩
      simpa using signedRayCross_sum_polyEdges_eq_zero_of_len_le_two vs (by omega) z
    · push Not at hm3
      by_cases hsimp : IsSimplePoly vs
      · refine ⟨[vs], by simpa using hsimp, by simpa using EdgesSubsegmentOf.refl vs,
          fun z _ ↦ by simp, ?_⟩
        simp [hm3, hlen]; omega
      · -- Helper: invoke IH on a strictly shorter list `u`.
        have hrec : ∀ (u : List ℂ), u.length < m →
            ∃ simples : List (List ℂ),
              (∀ P ∈ simples, IsSimplePoly P) ∧
              (∀ P ∈ simples, EdgesSubsegmentOf P u) ∧
              (∀ z : ℂ, z ∉ polyTrace u →
                polySignedWind u z = (simples.map fun P ↦ polySignedWind P z).sum) ∧
              (simples.map List.length).sum ≤ if 3 ≤ u.length then 3 * u.length - 6 else 0 :=
          fun u hu ↦ ih u.length hu u rfl
        -- Helper: reduce to a rotated list `rotList k vs`.
        have hrot_inv : ∀ (k : ℕ) (hk : k < vs.length),
            EdgesSubsegmentOf (rotList k vs) vs ∧
            (∀ z, polySignedWind (rotList k vs) z = polySignedWind vs z) ∧
            polyTrace (rotList k vs) = polyTrace vs := by
          intro k hk
          refine ⟨fun e he ↦ ⟨e, (mem_polyEdges_rotList_iff hk e).mp he, Set.Subset.rfl⟩,
            polySignedWind_rotList hk, ?_⟩
          rw [polyTrace_eq_biUnion_polyEdges, polyTrace_eq_biUnion_polyEdges]
          ext w; simp [mem_polyEdges_rotList_iff hk]
        -- Helper: drop vertex `0` when `v₀ = v₁` or `v₀ → v₁ → v₂` reverses collinearly,
        -- or drop vertex `1` when `v₁` is redundant (`v₀ → v₂` is a subsegment of `v₀ → v₁` or
        -- `v₁ → v₂` and winding agrees).
        have hdrop_single : ∀ (u : List ℂ), u.length = m - 1 →
            EdgesSubsegmentOf u vs →
            (∀ z, z ∉ polyTrace vs → polySignedWind vs z = polySignedWind u z) →
            ∃ simples : List (List ℂ),
              (∀ P ∈ simples, IsSimplePoly P) ∧
              (∀ P ∈ simples, EdgesSubsegmentOf P vs) ∧
              (∀ z : ℂ, z ∉ polyTrace vs →
                polySignedWind vs z = (simples.map fun P ↦ polySignedWind P z).sum) ∧
              (simples.map List.length).sum ≤ if 3 ≤ m then 3 * m - 6 else 0 := by
          intro u hulen hsub_u hwind_u
          obtain ⟨S, hS_simp, hS_sub, hS_wind, hS_len⟩ := hrec u (by omega)
          refine ⟨S, hS_simp, fun P hP ↦ (hS_sub P hP).trans hsub_u, fun z hz ↦ ?_, ?_⟩
          · rw [hwind_u z hz]
            exact hS_wind z fun hzu ↦ hz (hsub_u.polyTrace_subset hzu)
          · rw [ite_eq_left hm3]
            split_ifs at hS_len <;> omega
        -- Helper: split into two strictly shorter cycles with `u₁.length + u₂.length ≤ m + 2`.
        have hsplit_two : ∀ (u₁ u₂ : List ℂ),
            u₁.length < m → u₂.length < m → u₁.length + u₂.length ≤ m + 2 →
            EdgesSubsegmentOf u₁ vs → EdgesSubsegmentOf u₂ vs →
            (∀ z, z ∉ polyTrace vs →
              polySignedWind vs z = polySignedWind u₁ z + polySignedWind u₂ z) →
            ∃ simples : List (List ℂ),
              (∀ P ∈ simples, IsSimplePoly P) ∧
              (∀ P ∈ simples, EdgesSubsegmentOf P vs) ∧
              (∀ z : ℂ, z ∉ polyTrace vs →
                polySignedWind vs z = (simples.map fun P ↦ polySignedWind P z).sum) ∧
              (simples.map List.length).sum ≤ if 3 ≤ m then 3 * m - 6 else 0 := by
          intro u₁ u₂ hu₁ hu₂ hsum_len hsub₁ hsub₂ hwind
          obtain ⟨S₁, h1_simp, h1_sub, h1_wind, h1_len⟩ := hrec u₁ hu₁
          obtain ⟨S₂, h2_simp, h2_sub, h2_wind, h2_len⟩ := hrec u₂ hu₂
          refine ⟨S₁ ++ S₂, ?_, ?_, fun z hz ↦ ?_, ?_⟩
          · intro P hP; rcases List.mem_append.mp hP with h | h
            · exact h1_simp P h
            · exact h2_simp P h
          · intro P hP; rcases List.mem_append.mp hP with h | h
            · exact (h1_sub P h).trans hsub₁
            · exact (h2_sub P h).trans hsub₂
          · rw [List.map_append, List.sum_append, hwind z hz,
              h1_wind z fun hz1 ↦ hz (hsub₁.polyTrace_subset hz1),
              h2_wind z fun hz2 ↦ hz (hsub₂.polyTrace_subset hz2)]
          · rw [List.map_append, List.sum_append, ite_eq_left hm3]
            split_ifs at h1_len h2_len <;> omega
        -- Analyze why `IsSimplePoly vs` fails.
        have hnot_simp : ¬ (polyOfList vs).IsSimple ℝ :=
          fun hs ↦ hsimp ((isSimplePoly_iff vs).mpr ⟨by omega, hs⟩)
        by_cases hdeg : ¬ (polyOfList vs).HasNondegenerateEdges
        · -- Case 1: adjacent duplicate vertex `v_i = v_{i+1}`.
          unfold Polygon.HasNondegenerateEdges at hdeg
          push Not at hdeg
          obtain ⟨i, hi_eq⟩ := hdeg
          let ws := rotList i.1 vs
          have hws_len : ws.length = m := (length_rotList i.1 vs).trans hlen
          obtain ⟨hws_sub, hws_wind, hws_tr⟩ := hrot_inv i.1 i.2
          have hw01 : ws[0]'(by omega) = ws[1]'(by omega) := by
            have h0 : ws[0]'(by omega) = polyOfList vs i := by
              simp only [ws, rotList, polyOfList_apply]
              rw [List.getElem_append_left (by rw [List.length_drop]; omega), List.getElem_drop]
              simp
            have h1 : ws[1]'(by omega) = polyOfList vs (finRotate vs.length i) := by
              simp only [ws, rotList, polyOfList_apply]
              by_cases hlast : i.1 + 1 < vs.length
              · rw [List.getElem_append_left (by rw [List.length_drop]; omega), List.getElem_drop]
                have hrot : (finRotate vs.length i).1 = i.1 + 1 :=
                  finRotate_val_of_lt i (by omega)
                congr 1; exact hrot.symm
              · have hieq : i.1 = vs.length - 1 := by omega
                rw [List.getElem_append_right (by rw [List.length_drop]; omega)]
                have hidx : 1 - (vs.drop i.1).length = 0 := by rw [List.length_drop]; omega
                have hrot : (finRotate vs.length i).1 = 0 := by
                  have hfin2 : i = ⟨vs.length - 1, by omega⟩ := Fin.ext hieq
                  rw [hfin2]; exact finRotate_val_last (by omega)
                simp only [hidx, List.getElem_take]
                congr 1; exact hrot.symm
            rw [h0, h1]; exact hi_eq
          obtain ⟨a, b, tail, hws_eq⟩ := exists_cons_cons (L := ws) (by omega)
          have hab : a = b := by simpa [hws_eq] using hw01
          subst hab
          have hlen_drop : (a :: tail).length = m - 1 := by
            have h' := congrArg List.length hws_eq
            rw [hws_len] at h'; simp only [List.length_cons] at h' ⊢; omega
          refine hdrop_single (a :: tail) hlen_drop ?_ ?_
          · refine EdgesSubsegmentOf.trans ?_ hws_sub
            intro e he
            refine ⟨e, ?_, Set.Subset.rfl⟩
            have h1 : polyEdges ws = (a, a) :: polyEdges (a :: tail) := by
              rw [hws_eq, polyEdges_cons, polyEdges_cons]
              simp only [List.cons_append, List.zip_cons_cons]
            rw [h1]
            exact List.mem_cons_of_mem (a, a) he
          · intro z _
            have h1 : polyEdges ws = (a, a) :: polyEdges (a :: tail) := by
              rw [hws_eq, polyEdges_cons, polyEdges_cons]
              simp only [List.cons_append, List.zip_cons_cons]
            rw [← hws_wind z, polySignedWind_eq_sum_map, polySignedWind_eq_sum_map, h1]
            simp only [List.map_cons, List.sum_cons, signedRayCross_self, zero_add]
        · -- Now all edges are nondegenerate (`hnondeg`).
          push Not at hdeg
          have hbad_pair : ∃ (i j : Fin vs.length) (x : ℂ),
              i ≠ j ∧ x ∈ (polyOfList vs).edgeSet ℝ i ∧ x ∈ (polyOfList vs).edgeSet ℝ j ∧
              ¬ ((j = finRotate vs.length i ∧ x = polyOfList vs j) ∨
                 (i = finRotate vs.length j ∧ x = polyOfList vs i)) := by
            by_contra hall
            push Not at hall
            exact hnot_simp ⟨hdeg, fun i j x hne hi hj ↦ hall i j x hne hi hj⟩
          obtain ⟨i, j, x, hij, hxi, hxj, hnot_consec⟩ := hbad_pair
          -- Rotate `vs` so edge `i` becomes edge `0`.
          let ws := rotList i.1 vs
          have hws_len : ws.length = m := (length_rotList i.1 vs).trans hlen
          obtain ⟨hws_sub, hws_wind, hws_tr⟩ := hrot_inv i.1 i.2
          let j' : ℕ := (j.1 + vs.length - i.1) % vs.length
          have hj'_lt : j' < ws.length := by
            rw [hws_len, ← hlen]; exact Nat.mod_lt _ (by omega)
          have hj'_ne0 : j' ≠ 0 := by
            intro h0
            have hdvd : vs.length ∣ j.1 + vs.length - i.1 := Nat.dvd_of_mod_eq_zero h0
            rcases le_or_gt i.1 j.1 with hle | hgt
            · have : j.1 + vs.length - i.1 = vs.length + (j.1 - i.1) := by omega
              rw [this] at hdvd
              have h2 : vs.length ∣ j.1 - i.1 := (Nat.dvd_add_right (dvd_refl _)).mp hdvd
              have hlt : j.1 - i.1 < vs.length := by omega
              have hz : j.1 - i.1 = 0 := Nat.eq_zero_of_dvd_of_lt h2 hlt
              exact hij (Fin.ext (by omega))
            · have hlt : j.1 + vs.length - i.1 < vs.length := by omega
              have hz : j.1 + vs.length - i.1 = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hlt
              omega
          -- Translate vertex lookup from `ws` back to `vs`.
          have hws_get : ∀ (r : ℕ) (hr : r < ws.length),
              ws[r]'hr = vs[(i.1 + r) % vs.length]'(Nat.mod_lt _ (by omega)) := by
            intro r hr
            simp only [ws, rotList]
            by_cases h1 : r < (vs.drop i.1).length
            · rw [List.getElem_append_left h1, List.getElem_drop]
              have hlt : i.1 + r < vs.length := by simp at h1; omega
              congr 1; exact (Nat.mod_eq_of_lt hlt).symm
            · rw [List.getElem_append_right (not_lt.mp h1), List.getElem_take]
              have hge : vs.length ≤ i.1 + r := by simp at h1; omega
              have hlt : i.1 + r < 2 * vs.length := by omega
              have hmod : (i.1 + r) % vs.length = r - (vs.drop i.1).length := by
                have hdrop : (vs.drop i.1).length = vs.length - i.1 := List.length_drop
                rw [hdrop, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
                omega
              congr 1; exact hmod.symm
          have hws_edge : ∀ (r : ℕ) (hr : r < ws.length),
              (polyOfList ws ⟨r, hr⟩, polyOfList ws (finRotate ws.length ⟨r, hr⟩)) =
              (polyOfList vs ⟨(i.1 + r) % vs.length, Nat.mod_lt _ (by omega)⟩,
               polyOfList vs (finRotate vs.length
                 ⟨(i.1 + r) % vs.length, Nat.mod_lt _ (by omega)⟩)) := by
            intro r hr
            apply Prod.ext
            · simp only [polyOfList_apply]; exact hws_get r hr
            · have hnext : (finRotate ws.length ⟨r, hr⟩).1 = (r + 1) % ws.length :=
                finRotate_val_mod ⟨r, hr⟩
              have hnext_vs : (finRotate vs.length
                  ⟨(i.1 + r) % vs.length, Nat.mod_lt _ (by omega)⟩).1 =
                  (i.1 + (r + 1)) % vs.length := by
                rw [finRotate_val_mod]
                dsimp only
                rw [show i.1 + (r + 1) = (i.1 + r) + 1 by omega, Nat.add_mod, Nat.mod_mod,
                  ← Nat.add_mod]
              simp only [polyOfList_apply]
              rw [hws_get _ _]
              have hlen_eq : ws.length = vs.length := length_rotList i.1 vs
              congr 1
              rw [hnext, hnext_vs, hlen_eq, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          have hj'_mod : (i.1 + j') % vs.length = j.1 := by
            dsimp only [j']
            rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
            have : i.1 + (j.1 + vs.length - i.1) = j.1 + vs.length := by omega
            rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt j.2]
          have hxi_ws : x ∈ segment ℝ (ws[0]'(by omega)) (ws[1]'(by omega)) := by
            have he := hws_edge 0 (by omega)
            have hrot0 : (finRotate ws.length ⟨0, by omega⟩).1 = 1 :=
              finRotate_val_of_lt ⟨0, by omega⟩ (show 0 + 1 < ws.length by omega)
            have h0_eq : (i.1 + 0) % vs.length = i.1 := by simp [Nat.mod_eq_of_lt i.2]
            have h1 : polyOfList ws ⟨0, by omega⟩ =
                polyOfList vs ⟨(i.1 + 0) % vs.length, Nat.mod_lt _ (by omega)⟩ :=
              congrArg Prod.fst he
            have h2 : polyOfList ws (finRotate ws.length ⟨0, by omega⟩) =
                polyOfList vs (finRotate vs.length
                  ⟨(i.1 + 0) % vs.length, Nat.mod_lt _ (by omega)⟩) :=
              congrArg Prod.snd he
            have hxi' : x ∈ segment ℝ (polyOfList vs i)
                (polyOfList vs (finRotate vs.length i)) := by
              rwa [Polygon.edgeSet, affineSegment_eq_segment] at hxi
            have hfin : (⟨(i.1 + 0) % vs.length, Nat.mod_lt _ (by omega)⟩ : Fin vs.length) = i :=
              Fin.ext h0_eq
            rw [hfin] at h1 h2
            rw [← h1, ← h2] at hxi'
            rw [polyOfList_apply, polyOfList_apply] at hxi'
            simp only [hrot0] at hxi'
            exact hxi'
          have hxj_ws : x ∈ segment ℝ (ws[j']'hj'_lt)
              (ws[(j' + 1) % ws.length]'(Nat.mod_lt _ (by omega))) := by
            have he := hws_edge j' hj'_lt
            have hfin : (⟨(i.1 + j') % vs.length, Nat.mod_lt _ (by omega)⟩ : Fin vs.length) = j :=
              Fin.ext hj'_mod
            rw [hfin] at he
            have h1 : polyOfList ws ⟨j', hj'_lt⟩ = polyOfList vs j := congrArg Prod.fst he
            have h2 : polyOfList ws (finRotate ws.length ⟨j', hj'_lt⟩) =
                polyOfList vs (finRotate vs.length j) := congrArg Prod.snd he
            have hxj' : x ∈ segment ℝ (polyOfList vs j)
                (polyOfList vs (finRotate vs.length j)) := by
              rwa [Polygon.edgeSet, affineSegment_eq_segment] at hxj
            rw [← h1, ← h2] at hxj'
            have hrotj : (finRotate ws.length ⟨j', hj'_lt⟩).1 = (j' + 1) % ws.length :=
              finRotate_val_mod ⟨j', hj'_lt⟩
            rw [polyOfList_apply, polyOfList_apply] at hxj'
            simp only [hrotj] at hxj'
            exact hxj'
          have hws_nondeg : ∀ r (hr : r < ws.length),
              ws[r]'hr ≠ ws[(r + 1) % ws.length]'(Nat.mod_lt _ (by omega)) := by
            intro r hr
            have he := hws_edge r hr
            have h1 : polyOfList ws ⟨r, hr⟩ =
                polyOfList vs ⟨(i.1 + r) % vs.length, Nat.mod_lt _ (by omega)⟩ :=
              congrArg Prod.fst he
            have h2 : polyOfList ws (finRotate ws.length ⟨r, hr⟩) =
                polyOfList vs (finRotate vs.length
                  ⟨(i.1 + r) % vs.length, Nat.mod_lt _ (by omega)⟩) :=
              congrArg Prod.snd he
            have hnd := hdeg ⟨(i.1 + r) % vs.length, Nat.mod_lt _ (by omega)⟩
            rw [← h1, ← h2] at hnd
            have hrotr : (finRotate ws.length ⟨r, hr⟩).1 = (r + 1) % ws.length :=
              finRotate_val_mod ⟨r, hr⟩
            rw [polyOfList_apply, polyOfList_apply] at hnd
            simp only [hrotr] at hnd
            exact hnd
          -- Now split by `j' = 1`, `j' = m - 1`, or `2 ≤ j' ≤ m - 2`.
          have hnot_consec_ws : ¬ ((j' = 1 ∧ x = ws[1]'(by omega)) ∨
              (j' = ws.length - 1 ∧ x = ws[0]'(by omega))) := by
            rintro (⟨hj1, hx1⟩ | ⟨hjm1, hx0⟩)
            · apply hnot_consec; left
              have hj_eq : j = finRotate vs.length i := by
                apply Fin.ext
                have hj'1 : (i.1 + 1) % vs.length = j.1 := by rw [← hj1]; exact hj'_mod
                rw [finRotate_val_mod, hj'1]
              refine ⟨hj_eq, ?_⟩
              rw [hx1, hws_get 1 (by omega)]
              have hj'1 : (i.1 + 1) % vs.length = j.1 := by rw [← hj1]; exact hj'_mod
              simp only [polyOfList_apply]; congr 1
            · apply hnot_consec; right
              have hi_eq : i = finRotate vs.length j := by
                apply Fin.ext
                rw [finRotate_val_mod]
                have hmod : (j.1 + 1) % vs.length = (i.1 + (j' + 1)) % vs.length := by
                  rw [← hj'_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
                rw [hmod, show j' + 1 = vs.length by omega, Nat.add_mod_right,
                  Nat.mod_eq_of_lt i.2]
              refine ⟨hi_eq, ?_⟩
              rw [hx0, hws_get 0 (by omega)]
              simp only [polyOfList_apply]
              congr 1; simp [Nat.mod_eq_of_lt i.2]
          by_cases hj1 : j' = 1
          · -- Consecutive reversal `(w₀, w₁)` and `(w₁, w₂)` with `x ≠ w₁`.
            have hx_ne1 : x ≠ ws[1]'(by omega) := fun heq ↦ hnot_consec_ws (Or.inl ⟨hj1, heq⟩)
            obtain ⟨w₀, w₁, w₂, t₃, hws_eq⟩ := exists_cons_cons_cons (L := ws) (by omega)
            have hx01 : x ∈ segment ℝ w₀ w₁ := by simpa [hws_eq] using hxi_ws
            have hx12 : x ∈ segment ℝ w₁ w₂ := by
              have hmod : (1 + 1) % ws.length = 2 := Nat.mod_eq_of_lt (by omega)
              have hxj1 := hxj_ws
              simp only [hj1, hmod] at hxj1
              simpa [hws_eq] using hxj1
            have hxne : x ≠ w₁ := by simpa [hws_eq] using hx_ne1
            have hcol := collinear_mem_segment_of_inter_ne hx01 hx12 hxne
            have hab : w₀ ≠ w₁ := by
              have hmod : (0 + 1) % ws.length = 1 := Nat.mod_eq_of_lt (by omega)
              have hnd0 := hws_nondeg 0 (by omega)
              simp only [hmod] at hnd0
              simpa [hws_eq] using hnd0
            have hbc : w₁ ≠ w₂ := by
              have hmod : (1 + 1) % ws.length = 2 := Nat.mod_eq_of_lt (by omega)
              have hnd1 := hws_nondeg 1 (by omega)
              simp only [hmod] at hnd1
              simpa [hws_eq] using hnd1
            obtain ⟨hsub_d, hwind_d⟩ := poly_drop_second (t := t₃) hab hbc hcol
            have hlen_d : (w₀ :: w₂ :: t₃).length = m - 1 := by
              have h' := congrArg List.length hws_eq
              rw [hws_len] at h'; simp only [List.length_cons] at h' ⊢; omega
            refine hdrop_single (w₀ :: w₂ :: t₃) hlen_d
              (hsub_d.trans (hws_eq ▸ hws_sub)) fun z _ ↦ ?_
            have hwz : polySignedWind ws z = polySignedWind vs z := hws_wind z
            rw [← hwz, hws_eq, hwind_d z]
          · by_cases hjm1 : j' = ws.length - 1
            · -- Consecutive reversal `(w_{m-1}, w₀)` and `(w₀, w₁)` with `x ≠ w₀`: rotate `m - 1`.
              have hx_ne0 : x ≠ ws[0]'(by omega) := fun heq ↦ hnot_consec_ws (Or.inr ⟨hjm1, heq⟩)
              let zs := rotList (ws.length - 1) ws
              have hzs_len : zs.length = m := (length_rotList _ ws).trans hws_len
              have hzs_sub : EdgesSubsegmentOf zs vs :=
                EdgesSubsegmentOf.trans
                  (fun e he ↦ ⟨e, (mem_polyEdges_rotList_iff (by omega) e).mp he, Set.Subset.rfl⟩)
                  hws_sub
              have hzs_wind : ∀ z, polySignedWind zs z = polySignedWind vs z := fun z ↦
                (polySignedWind_rotList (by omega) z).trans (hws_wind z)
              have hdrop_len1 : (ws.drop (ws.length - 1)).length = 1 := by
                rw [List.length_drop]; omega
              have hz0 : zs[0]'(by omega) = ws[ws.length - 1]'(by omega) := by
                simp only [zs, rotList]
                rw [List.getElem_append_left (by omega), List.getElem_drop]
                simp
              have hz1 : zs[1]'(by omega) = ws[0]'(by omega) := by
                simp only [zs, rotList]
                rw [List.getElem_append_right (by omega), List.getElem_take]
                congr 1; omega
              have hz2 : zs[2]'(by omega) = ws[1]'(by omega) := by
                simp only [zs, rotList]
                rw [List.getElem_append_right (by omega), List.getElem_take]
                congr 1; omega
              obtain ⟨w₀, w₁, w₂, t₃, hzs_eq⟩ := exists_cons_cons_cons (L := zs) (by omega)
              have hw0 : w₀ = ws[ws.length - 1]'(by omega) := by simpa [hzs_eq] using hz0
              have hw1 : w₁ = ws[0]'(by omega) := by simpa [hzs_eq] using hz1
              have hw2 : w₂ = ws[1]'(by omega) := by simpa [hzs_eq] using hz2
              have hx01 : x ∈ segment ℝ w₀ w₁ := by
                have hmod : (ws.length - 1 + 1) % ws.length = 0 := by
                  rw [show ws.length - 1 + 1 = ws.length by omega, Nat.mod_self]
                have hxj1 := hxj_ws
                simp only [hjm1, hmod] at hxj1
                rw [hw0, hw1]; exact hxj1
              have hx12 : x ∈ segment ℝ w₁ w₂ := by rw [hw1, hw2]; exact hxi_ws
              have hcol := collinear_mem_segment_of_inter_ne hx01 hx12 (hw1 ▸ hx_ne0)
              have hab : w₀ ≠ w₁ := by
                have hmod : (ws.length - 1 + 1) % ws.length = 0 := by
                  rw [show ws.length - 1 + 1 = ws.length by omega, Nat.mod_self]
                have hnd := hws_nondeg (ws.length - 1) (by omega)
                simp only [hmod] at hnd
                rw [hw0, hw1]; exact hnd
              have hbc : w₁ ≠ w₂ := by
                have hmod : (0 + 1) % ws.length = 1 := Nat.mod_eq_of_lt (by omega)
                have hnd := hws_nondeg 0 (by omega)
                simp only [hmod] at hnd
                rw [hw1, hw2]; exact hnd
              obtain ⟨hsub_d, hwind_d⟩ := poly_drop_second (t := t₃) hab hbc hcol
              have hlen_d : (w₀ :: w₂ :: t₃).length = m - 1 := by
                have h' := congrArg List.length hzs_eq
                rw [hzs_len] at h'; simp only [List.length_cons] at h' ⊢; omega
              refine hdrop_single (w₀ :: w₂ :: t₃) hlen_d
                (hsub_d.trans (hzs_eq ▸ hzs_sub)) fun z _ ↦ ?_
              have hwz : polySignedWind zs z = polySignedWind vs z := hzs_wind z
              rw [← hwz, hzs_eq, hwind_d z]
            · -- Non-consecutive edges: `2 ≤ j'` and `j' + 2 ≤ ws.length` (so `4 ≤ m`).
              have hj2 : 2 ≤ j' := by omega
              have hjm2 : j' + 2 ≤ ws.length := by omega
              have hmod_j : (j' + 1) % ws.length = j' + 1 := Nat.mod_eq_of_lt (by omega)
              have hxj_ws' : x ∈ segment ℝ (ws[j']'hj'_lt) (ws[j' + 1]'(by omega)) := by
                simpa [hmod_j] using hxj_ws
              -- Helper for repeated vertex `L[0] = L[k]` (`2 ≤ k ≤ L.length - 2`) on any rotation.
              have hvertex_eq_split : ∀ (L : List ℂ) (k : ℕ) (hLlen : L.length = m),
                  EdgesSubsegmentOf L vs → (∀ z, polySignedWind L z = polySignedWind vs z) →
                  (hk2 : 2 ≤ k) → (hkm : k + 2 ≤ L.length) →
                  L[0]'(by omega) = L[k]'(by omega) →
                  ∃ simples : List (List ℂ),
                    (∀ P ∈ simples, IsSimplePoly P) ∧
                    (∀ P ∈ simples, EdgesSubsegmentOf P vs) ∧
                    (∀ z : ℂ, z ∉ polyTrace vs →
                      polySignedWind vs z = (simples.map fun P ↦ polySignedWind P z).sum) ∧
                    (simples.map List.length).sum ≤ if 3 ≤ m then 3 * m - 6 else 0 := by
                intro L k hLlen hLsub hLwind hk2 hkm hLk
                have hsp := polyEdges_split_at (vs := L) (j := k) (by omega) (by omega)
                have hlast_mem : (L[L.length - 1]'(by omega), L[0]'(by omega)) ∈ polyEdges L := by
                  have hg := getElem_polyEdges L (L.length - 1) (by omega)
                  have hrot : (finRotate L.length ⟨L.length - 1, by omega⟩).1 = 0 :=
                    finRotate_val_last (by omega)
                  have hm := List.getElem_mem (l := polyEdges L)
                    (n := L.length - 1) (by rw [length_polyEdges]; omega)
                  rw [hg, polyOfList_apply, polyOfList_apply] at hm
                  simp only [hrot] at hm
                  exact hm
                have hk1_mem : (L[k - 1]'(by omega), L[k]'(by omega)) ∈ polyEdges L := by
                  have hg := getElem_polyEdges L (k - 1) (by omega)
                  have hrot : (finRotate L.length ⟨k - 1, by omega⟩).1 = k := by
                    have hlt : (⟨k - 1, by omega⟩ : Fin L.length).1 + 1 < L.length := by
                      dsimp only; omega
                    rw [finRotate_val_of_lt _ hlt]; dsimp only; omega
                  have hm := List.getElem_mem (l := polyEdges L)
                    (n := k - 1) (by rw [length_polyEdges]; omega)
                  rw [hg, polyOfList_apply, polyOfList_apply] at hm
                  simp only [hrot] at hm
                  exact hm
                refine hsplit_two (L.take k) (L.drop k)
                  (by simp; omega) (by simp; omega) (by simp; omega) ?_ ?_ fun z _ ↦ ?_
                · refine EdgesSubsegmentOf.trans (fun e he ↦ ?_) hLsub
                  rcases hsp.2.1 e he with rfl | hmem
                  · exact ⟨_, hLk ▸ hk1_mem, Set.Subset.rfl⟩
                  · exact ⟨e, hmem, Set.Subset.rfl⟩
                · refine EdgesSubsegmentOf.trans (fun e he ↦ ?_) hLsub
                  rcases hsp.2.2 e he with rfl | hmem
                  · exact ⟨_, hLk ▸ hlast_mem, Set.Subset.rfl⟩
                  · exact ⟨e, hmem, Set.Subset.rfl⟩
                · rw [← hLwind z, hsp.1 z, hLk]
                  omega
              -- Helper for vertex `L[0]` in open interior of edge `k` (`1 ≤ k`, `k + 1 < m`).
              have hvertex_edge_split : ∀ (L : List ℂ) (k : ℕ) (hLlen : L.length = m),
                  EdgesSubsegmentOf L vs → (∀ z, polySignedWind L z = polySignedWind vs z) →
                  (hk1 : 1 ≤ k) → (hkm : k + 1 < L.length) →
                  L[0]'(by omega) ∈ segment ℝ (L[k]'(by omega)) (L[k + 1]'(by omega)) →
                  L[0]'(by omega) ≠ L[k]'(by omega) →
                  L[0]'(by omega) ≠ L[k + 1]'(by omega) →
                  ∃ simples : List (List ℂ),
                    (∀ P ∈ simples, IsSimplePoly P) ∧
                    (∀ P ∈ simples, EdgesSubsegmentOf P vs) ∧
                    (∀ z : ℂ, z ∉ polyTrace vs →
                      polySignedWind vs z = (simples.map fun P ↦ polySignedWind P z).sum) ∧
                    (simples.map List.length).sum ≤ if 3 ≤ m then 3 * m - 6 else 0 := by
                intro L k hLlen hLsub hLwind hk1 hkm hmem hne1 hne2
                obtain ⟨h1_len, h2_len, h1_sub, h2_sub, h12_wind⟩ :=
                  poly_split_vertex_on_edge hk1 hkm hmem hne1 hne2
                refine hsplit_two (L.take (k + 1)) (L[0]'(by omega) :: L.drop (k + 1))
                  (by omega) (by omega) (by omega) (h1_sub.trans hLsub) (h2_sub.trans hLsub)
                  fun z _ ↦ ?_
                rw [← hLwind z]; exact h12_wind z
              -- Helper for rotating `ws` by `r < ws.length`.
              have hrot_ws : ∀ (r : ℕ) (hr : r < ws.length),
                  (rotList r ws).length = m ∧
                  EdgesSubsegmentOf (rotList r ws) vs ∧
                  (∀ z, polySignedWind (rotList r ws) z = polySignedWind vs z) ∧
                  ∀ (s : ℕ) (hs : s < (rotList r ws).length),
                    (rotList r ws)[s]'hs =
                      ws[(r + s) % ws.length]'(Nat.mod_lt _ (by omega)) := by
                intro r hr
                refine ⟨(length_rotList r ws).trans hws_len,
                  EdgesSubsegmentOf.trans
                    (fun e he ↦ ⟨e, (mem_polyEdges_rotList_iff hr e).mp he, Set.Subset.rfl⟩)
                    hws_sub,
                  fun z ↦ (polySignedWind_rotList hr z).trans (hws_wind z), fun s hs ↦ ?_⟩
                simp only [rotList]
                by_cases h1 : s < (ws.drop r).length
                · rw [List.getElem_append_left h1, List.getElem_drop]
                  have hlt : r + s < ws.length := by simp at h1; omega
                  congr 1; exact (Nat.mod_eq_of_lt hlt).symm
                · rw [List.getElem_append_right (not_lt.mp h1), List.getElem_take]
                  have hge : ws.length ≤ r + s := by simp at h1; omega
                  have hlt : r + s < 2 * ws.length := by rw [length_rotList] at hs; omega
                  have hmod : (r + s) % ws.length = s - (ws.drop r).length := by
                    have hdrop : (ws.drop r).length = ws.length - r := List.length_drop
                    rw [hdrop, Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt (by omega)]
                    omega
                  congr 1; exact hmod.symm
              -- Dispatch on whether `x` hits any endpoint of edge `0` or edge `j'`.
              by_cases hx_w0 : x = ws[0]'(by omega)
              · by_cases hx_wj : x = ws[j']'hj'_lt
                · exact hvertex_eq_split ws j' hws_len hws_sub hws_wind hj2 hjm2
                    (hx_w0.symm.trans hx_wj)
                · by_cases hx_wj1 : x = ws[j' + 1]'(by omega)
                  · by_cases hj_last : j' + 1 = ws.length - 1
                    · exfalso
                      have hnd := hws_nondeg (ws.length - 1) (by omega)
                      have hmod0 : (ws.length - 1 + 1) % ws.length = 0 := by
                        rw [show ws.length - 1 + 1 = ws.length by omega, Nat.mod_self]
                      simp only [hmod0] at hnd
                      have heq : ws[ws.length - 1]'(by omega) = ws[0]'(by omega) := by
                        rw [← hx_w0, hx_wj1]; congr 1; exact hj_last.symm
                      exact hnd heq
                    · exact hvertex_eq_split ws (j' + 1) hws_len hws_sub hws_wind (by omega)
                        (by omega) (hx_w0.symm.trans hx_wj1)
                  · exact hvertex_edge_split ws j' hws_len hws_sub hws_wind (by omega) (by omega)
                      (hx_w0 ▸ hxj_ws') (hx_w0 ▸ hx_wj) (hx_w0 ▸ hx_wj1)
              · by_cases hx_w1 : x = ws[1]'(by omega)
                · let L := rotList 1 ws
                  obtain ⟨hLlen, hLsub, hLwind, hLget⟩ := hrot_ws 1 (by omega)
                  have hLlen_eq : L.length = m := hLlen
                  have hL0 : L[0]'(by omega) = ws[1]'(by omega) := by
                    simpa [L, Nat.mod_eq_of_lt (by omega : 1 < ws.length)] using hLget 0 (by omega)
                  have hLj : L[j' - 1]'(by omega) = ws[j']'hj'_lt := by
                    have h1 : (1 + (j' - 1)) % ws.length = j' := by
                      rw [show 1 + (j' - 1) = j' by omega, Nat.mod_eq_of_lt hj'_lt]
                    simpa [L, h1] using hLget (j' - 1) (by omega)
                  have hLj1 : L[j']'(by omega) = ws[j' + 1]'(by omega) := by
                    have h1 : (1 + j') % ws.length = j' + 1 := by
                      rw [show 1 + j' = j' + 1 by omega, Nat.mod_eq_of_lt (by omega)]
                    simpa [L, h1] using hLget j' (by omega)
                  by_cases hx_wj : x = ws[j']'hj'_lt
                  · by_cases hj_eq2 : j' = 2
                    · exfalso
                      have hnd := hws_nondeg 1 (by omega)
                      have hmod2 : (1 + 1) % ws.length = 2 := Nat.mod_eq_of_lt (by omega)
                      simp only [hmod2] at hnd
                      have heq : ws[1]'(by omega) = ws[2]'(by omega) := by
                        rw [← hx_w1, hx_wj]; congr 1
                      exact hnd heq
                    · exact hvertex_eq_split L (j' - 1) hLlen_eq hLsub hLwind (by omega) (by omega)
                        (by rw [hL0, hLj, ← hx_w1, hx_wj])
                  · by_cases hx_wj1 : x = ws[j' + 1]'(by omega)
                    · exact hvertex_eq_split L j' hLlen_eq hLsub hLwind hj2 (by omega)
                        (by rw [hL0, hLj1, ← hx_w1, hx_wj1])
                    · have hLj1' : L[j' - 1 + 1]'(by omega) = ws[j' + 1]'(by omega) := by
                        rw [← hLj1]; congr 1; omega
                      exact hvertex_edge_split L (j' - 1) hLlen_eq hLsub hLwind (by omega)
                        (by omega)
                        (by rw [hL0, hLj, hLj1', ← hx_w1]; exact hxj_ws')
                        (by rw [hL0, hLj, ← hx_w1]; exact hx_wj)
                        (by rw [hL0, hLj1', ← hx_w1]; exact hx_wj1)
                · by_cases hx_wj : x = ws[j']'hj'_lt
                  · let L := rotList j' ws
                    obtain ⟨hLlen, hLsub, hLwind, hLget⟩ := hrot_ws j' hj'_lt
                    have hLlen_eq : L.length = m := hLlen
                    let k := ws.length - j'
                    have hL0 : L[0]'(by omega) = ws[j']'hj'_lt := by
                      simpa [L, Nat.mod_eq_of_lt hj'_lt] using hLget 0 (by omega)
                    have hLk : L[k]'(by omega) = ws[0]'(by omega) := by
                      have h1 : (j' + k) % ws.length = 0 := by
                        rw [show j' + k = ws.length by omega, Nat.mod_self]
                      simpa [L, h1] using hLget k (by omega)
                    have hLk1 : L[k + 1]'(by omega) = ws[1]'(by omega) := by
                      have h1 : (j' + (k + 1)) % ws.length = 1 := by
                        rw [show j' + (k + 1) = ws.length + 1 by omega, Nat.add_mod_left,
                          Nat.mod_eq_of_lt (by omega)]
                      simpa [L, h1] using hLget (k + 1) (by omega)
                    exact hvertex_edge_split L k hLlen_eq hLsub hLwind (by omega) (by omega)
                      (by rw [hL0, hLk, hLk1, ← hx_wj]; exact hxi_ws)
                      (by rw [hL0, hLk, ← hx_wj]; exact hx_w0)
                      (by rw [hL0, hLk1, ← hx_wj]; exact hx_w1)
                  · by_cases hx_wj1 : x = ws[j' + 1]'(by omega)
                    · let L := rotList (j' + 1) ws
                      obtain ⟨hLlen, hLsub, hLwind, hLget⟩ := hrot_ws (j' + 1) (by omega)
                      have hLlen_eq : L.length = m := hLlen
                      let k := ws.length - (j' + 1)
                      have hL0 : L[0]'(by omega) = ws[j' + 1]'(by omega) := by
                        simpa [L, Nat.mod_eq_of_lt (by omega : j' + 1 < ws.length)] using
                          hLget 0 (by omega)
                      have hLk : L[k]'(by omega) = ws[0]'(by omega) := by
                        have h1 : (j' + 1 + k) % ws.length = 0 := by
                          rw [show j' + 1 + k = ws.length by omega, Nat.mod_self]
                        simpa [L, h1] using hLget k (by omega)
                      have hLk1 : L[k + 1]'(by omega) = ws[1]'(by omega) := by
                        have h1 : (j' + 1 + (k + 1)) % ws.length = 1 := by
                          rw [show j' + 1 + (k + 1) = ws.length + 1 by omega, Nat.add_mod_left,
                            Nat.mod_eq_of_lt (by omega)]
                        simpa [L, h1] using hLget (k + 1) (by omega)
                      exact hvertex_edge_split L k hLlen_eq hLsub hLwind (by omega) (by omega)
                        (by rw [hL0, hLk, hLk1, ← hx_wj1]; exact hxi_ws)
                        (by rw [hL0, hLk, ← hx_wj1]; exact hx_w0)
                        (by rw [hL0, hLk1, ← hx_wj1]; exact hx_w1)
                    · -- Genuine interior crossing of edges `0` and `j'` at `x`!
                      obtain ⟨h1_len, h2_len, h1_sub, h2_sub, h12_wind⟩ :=
                        poly_split_interior_crossing hj2 hjm2 hxi_ws hx_w0 hx_w1 hxj_ws'
                          hx_wj hx_wj1
                      refine hsplit_two (x :: (ws.drop 1).take j')
                        (x :: ws.drop (j' + 1) ++ [ws[0]'(by omega)])
                        (by omega) (by omega) (by omega)
                        (h1_sub.trans hws_sub) (h2_sub.trans hws_sub) fun z _ ↦ ?_
                      rw [← hws_wind z]; exact h12_wind z

end CycleUnwinding

end Papers.arxiv_2402_17322
