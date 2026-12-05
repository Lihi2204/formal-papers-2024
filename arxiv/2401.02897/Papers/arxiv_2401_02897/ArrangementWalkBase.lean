module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Thijs van der Horst, Tom
   Peters, Bettina Speckmann, Frank Staals, "Robust Bichromatic Classification using Two Lines",
   arXiv:2401.02897, https://arxiv.org/abs/2401.02897. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2401_02897.ArrangementStep

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# Incremental Zone Walk and Line Insertion for Planar Arrangements

This module implements `walkZoneM` and `insertLineM` for inserting a single line `ℓ` into a planar
arrangement `A(L)` inside a bounding box `box` in `O(|L|)` time (charged to the Zone Theorem bound
`sum_zone_face_lengths_le`), proving full preservation of `ArrInvWith` and exact `nextSub`/`splitBy`
sub-edge refinement (`SubStepRefines`).

## Main definitions

- `SubStepRefines`: exact half-edge refinement predicate across one line insertion.
- `walkZoneM`: walks the zone of `ℓ` across faces from left to right, splitting each visited face.
- `insertLineM`: inserts a single line `ℓ` into an existing arrangement in `O(|L| + 1)` time.

## Main results

- `insertLineM_spec`: preserves `ArrInvWith`, proves `SubStepRefines`, bounds face/edge growth,
  and proves time complexity `≤ 34 * L.length + 20` via `sum_zone_face_lengths_le`.
-/

public section

namespace Papers.arxiv_2401_02897

open Cslib.Algorithms.Lean

/-! ### Section 1: Geometric and Combinatorial Helper Lemmas -/

/-- `segCrossPt` is symmetric in its endpoints whenever they lie on opposite sides of `ℓ`. -/
theorem segCrossPt_symm {a b ℓ : ℝ × ℝ}
    (hdiff : (lineSign ℓ a < 0 ∧ 0 < lineSign ℓ b) ∨
             (0 < lineSign ℓ a ∧ lineSign ℓ b < 0)) :
    segCrossPt b a ℓ = segCrossPt a b ℓ := by
  have h1 := segCrossPt_spec hdiff
  have h2 := segCrossPt_spec (by
    rcases hdiff with h | h
    · exact Or.inr ⟨h.2, h.1⟩
    · exact Or.inl ⟨h.2, h.1⟩)
  obtain ⟨t₁, _, _, hq₁⟩ := h1.1
  obtain ⟨t₂, _, _, hq₂⟩ := h2.1
  have hs₁ := h1.2; rw [hq₁] at hs₁
  have hs₂ := h2.2; rw [hq₂] at hs₂
  have ht : t₁ + t₂ = 1 := by
    have e1 : (1 - t₁) * lineSign ℓ a + t₁ * lineSign ℓ b = 0 := by
      simp only [lineSign_eq_sub, affEval_eq_mul_add] at hs₁ ⊢; linarith
    have e2 : (1 - t₂) * lineSign ℓ b + t₂ * lineSign ℓ a = 0 := by
      simp only [lineSign_eq_sub, affEval_eq_mul_add] at hs₂ ⊢; linarith
    rcases hdiff with ⟨_, _⟩ | ⟨_, _⟩ <;> nlinarith
  have ht₂ : t₂ = 1 - t₁ := by linarith
  rw [hq₁, hq₂, ht₂]; ext <;> dsimp only <;> ring

/-- Mutual twin half-edges on `.line i` with reversed endpoints automatically satisfy the exact
sign-flip condition of `TwinOK` directly from their `EdgeGeom` invariants. -/
theorem twin_sign_of_edgeGeom {L : List (ℝ × ℝ)} {box : BoundingBox}
    {σ₁ σ₂ : Fin L.length → Bool} {he₁ he₂ : ArrHalfEdge} {i : ℕ}
    (hg₁ : EdgeGeom L box σ₁ he₁) (hg₂ : EdgeGeom L box σ₂ he₂)
    (ht₁ : he₁.tag = .line i) (ht₂ : he₂.tag = .line i)
    (hs : he₂.pStart = he₁.pEnd) (he : he₂.pEnd = he₁.pStart) :
    ∀ j : Fin L.length, if j.1 = i then σ₂ j = !σ₁ j else σ₂ j = σ₁ j := by
  set m : ℝ × ℝ := ((he₁.pStart.1 + he₁.pEnd.1) / 2, (he₁.pStart.2 + he₁.pEnd.2) / 2)
  have hm₁ : onOpenSeg he₁.pStart he₁.pEnd m :=
    ⟨1 / 2, by norm_num, by norm_num, by ext <;> dsimp only [m] <;> ring⟩
  have hm₂ : onOpenSeg he₂.pStart he₂.pEnd m :=
    ⟨1 / 2, by norm_num, by norm_num, by rw [hs, he]; ext <;> dsimp only [m] <;> ring⟩
  have hst₁ := hg₁.interior_strict m hm₁
  have hst₂ := hg₂.interior_strict m hm₂
  rw [ht₁] at hst₁; rw [ht₂] at hst₂
  obtain ⟨hi₁, _, hstrict₁⟩ := hst₁
  obtain ⟨hi₂, _, hstrict₂⟩ := hst₂
  intro j
  by_cases hji : j.1 = i
  · simp only [hji, ↓reduceIte]
    have hd₁ := (edgeDirOK_of_line ht₁).mp hg₁.dir
    have hd₂ := (edgeDirOK_of_line ht₂).mp hg₂.dir
    obtain ⟨hi₁', _, _, hcmp₁⟩ := hd₁
    obtain ⟨hi₂', _, _, hcmp₂⟩ := hd₂
    have hj₁ : j = ⟨i, hi₁'⟩ := Fin.ext hji
    have h2_eq : (⟨i, hi₂'⟩ : Fin L.length) = ⟨i, hi₁'⟩ := rfl
    rw [h2_eq] at hcmp₂
    rw [hj₁]
    rw [hs, he] at hcmp₂
    cases h1 : σ₁ ⟨i, hi₁'⟩ <;> cases h2 : σ₂ ⟨i, hi₁'⟩
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hcmp₁ hcmp₂; linarith
    · rfl
    · rfl
    · simp only [h1, h2, ↓reduceIte] at hcmp₁ hcmp₂; linarith
  · simp only [hji, ↓reduceIte]
    have hne₁ : j ≠ ⟨i, hi₁⟩ := fun h ↦ hji (congrArg Fin.val h)
    have hne₂ : j ≠ ⟨i, hi₂⟩ := fun h ↦ hji (congrArg Fin.val h)
    have hs1 := hstrict₁ j hne₁
    have hs2 := hstrict₂ j hne₂
    cases h1 : σ₁ j <;> cases h2 : σ₂ j
    · rfl
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2; linarith
    · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hs1 hs2; linarith
    · rfl

/-- Splitting a wall edge `target` in a valid `WallChainOK` at `m` into `(target, newAfter)`
preserves `WallChainOK` and adds 1 to the wall chain length. -/
theorem wallChainOK_split {arr arr' : Arrangement} {w : Wall} {pF pL m : ℝ × ℝ}
    {ws : List ℕ} {target newAfter : ℕ}
    (hw : WallChainOK arr w pF pL ws) (hmem : target ∈ ws) (hnot : newAfter ∉ ws)
    (ht_lt : target < arr'.edges.size) (hn_lt : newAfter < arr'.edges.size)
    (ht_tag : (getEdge arr' target).tag = .wall w)
    (hn_tag : (getEdge arr' newAfter).tag = .wall w)
    (ht_start : (getEdge arr' target).pStart = (getEdge arr target).pStart)
    (ht_end : (getEdge arr' target).pEnd = m)
    (hn_start : (getEdge arr' newAfter).pStart = m)
    (hn_end : (getEdge arr' newAfter).pEnd = (getEdge arr target).pEnd)
    (hother : ∀ e ∈ ws, e ≠ target →
      e < arr'.edges.size ∧ (getEdge arr' e).tag = .wall w ∧
      (getEdge arr' e).pStart = (getEdge arr e).pStart ∧
      (getEdge arr' e).pEnd = (getEdge arr e).pEnd) :
    let ws' := (splitWallListM target newAfter ws).ret
    WallChainOK arr' w pF pL ws' ∧ ws'.length = ws.length + 1 ∧
    (∀ e, e ∈ ws' ↔ e ∈ ws ∨ e = newAfter) := by
  obtain ⟨_, pref, suff, hws, hret⟩ := splitWallListM_spec target newAfter ws hmem
  set ws' := (splitWallListM target newAfter ws).ret
  have hlen : ws'.length = ws.length + 1 := by
    rw [hret, hws]; simp only [List.length_append, List.length_cons]; omega
  have hmem_iff : ∀ e, e ∈ ws' ↔ e ∈ ws ∨ e = newAfter := by
    intro e; rw [hret, hws]
    simp only [List.mem_append, List.mem_cons]
    tauto
  have hne' : ws' ≠ [] := by rw [hret]; cases pref <;> simp
  have hnd' : ws'.Nodup := by
    have hnd := hw.nodup; rw [hws] at hnd
    rw [hret]
    rw [List.nodup_append] at hnd ⊢
    rcases hnd with ⟨hnp, hns, hdisj⟩
    have hnot_p : newAfter ∉ pref := fun h ↦ hnot (by rw [hws]; exact List.mem_append_left _ h)
    have hnot_t : newAfter ≠ target := fun h ↦ hnot (by rw [hws, h]; simp)
    have hnot_s : newAfter ∉ suff := fun h ↦ hnot (by rw [hws]; simp [h])
    refine ⟨hnp, ?_, ?_⟩
    · rw [List.nodup_cons] at hns ⊢
      refine ⟨fun h ↦ ?_, List.nodup_cons.mpr ⟨hnot_s, hns.2⟩⟩
      rcases List.mem_cons.mp h with heq | hm
      · exact hnot_t heq.symm
      · exact hns.1 hm
    · intro x hx y hy
      rcases List.mem_cons.mp hy with hyt | hy'
      · rw [hyt]; exact hdisj x hx target List.mem_cons_self
      · rcases List.mem_cons.mp hy' with rfl | hy''
        · exact fun h ↦ hnot_p (h ▸ hx)
        · exact hdisj x hx y (List.mem_cons_of_mem _ hy'')
  have hmem_ok' : ∀ e ∈ ws', ∃ he : e < arr'.edges.size, arr'.edges[e].tag = .wall w := by
    intro e he
    rcases (hmem_iff e).mp he with hm | rfl
    · by_cases het : e = target
      · subst het; exact ⟨ht_lt, by rw [← getEdge_eq arr' ht_lt]; exact ht_tag⟩
      · have ho := hother e hm het
        exact ⟨ho.1, by rw [← getEdge_eq arr' ho.1]; exact ho.2.1⟩
    · exact ⟨hn_lt, by rw [← getEdge_eq arr' hn_lt]; exact hn_tag⟩
  have htarget_not_pref : target ∉ pref := by
    have hnd := hw.nodup; rw [hws, List.nodup_append] at hnd
    intro hp; exact hnd.2.2 target hp target List.mem_cons_self rfl
  have htarget_not_suff : target ∉ suff := by
    have hnd := hw.nodup; rw [hws, List.nodup_append] at hnd
    exact (List.nodup_cons.mp hnd.2.1).1
  have hfirst : (getEdge arr' (ws'[0]'(List.length_pos_of_ne_nil hne'))).pStart = pF := by
    have hf0 := hw.first_start
    cases pref with
    | nil =>
      simp only [List.nil_append] at hws hret
      have h0 : ws'[0]'(List.length_pos_of_ne_nil hne') = target := by simp [hret]
      have h0' : ws[0]'(List.length_pos_of_ne_nil hw.ne_nil) = target := by simp [hws]
      rw [h0, ht_start, ← h0']; exact hf0
    | cons p ps =>
      have h0 : ws'[0]'(List.length_pos_of_ne_nil hne') = p := by simp [hret]
      have h0' : ws[0]'(List.length_pos_of_ne_nil hw.ne_nil) = p := by simp [hws]
      have hp_ne : p ≠ target := fun h ↦ htarget_not_pref (h ▸ List.mem_cons_self)
      have hp_mem : p ∈ ws := by rw [hws]; exact List.mem_cons_self
      rw [h0, (hother p hp_mem hp_ne).2.2.1, ← h0']; exact hf0
  have hlast : (getEdge arr' (ws'[ws'.length - 1]'(Nat.sub_lt
      (List.length_pos_of_ne_nil hne') one_pos))).pEnd = pL := by
    have hl0 := hw.last_end
    cases suff using List.reverseRecOn with
    | nil =>
      have h1 : ws'[ws'.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne') one_pos) =
          newAfter := by
        have hlen' : ws'.length = pref.length + 2 := by rw [hret]; simp
        have : ws'[pref.length + 1]'(by omega) = newAfter := by
          simp only [hret, List.getElem_append_right (by omega : pref.length ≤ pref.length + 1)]
          have : pref.length + 1 - pref.length = 1 := by omega
          simp [this]
        have hidx : ws'.length - 1 = pref.length + 1 := by omega
        simpa [hidx] using this
      have h2 : ws[ws.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hw.ne_nil) one_pos) =
          target := by
        have hlen0 : ws.length = pref.length + 1 := by rw [hws]; simp
        have : ws[pref.length]'(by omega) = target := by
          simp only [hws, List.getElem_append_right (le_refl pref.length)]
          simp
        have hidx : ws.length - 1 = pref.length := by omega
        simpa [hidx] using this
      rw [h1, hn_end, ← h2]; exact hl0
    | append_singleton ss s =>
      have hlen' : ws'.length = pref.length + ss.length + 3 := by rw [hret]; simp; omega
      have hlen0 : ws.length = pref.length + ss.length + 2 := by rw [hws]; simp; omega
      have h1 : ws'[ws'.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne') one_pos) = s := by
        have hidx : ws'.length - 1 = pref.length + (ss.length + 2) := by omega
        have heq : ws'[pref.length + (ss.length + 2)]'(by omega) = s := by
          simp only [hret,
            List.getElem_append_right (by omega : pref.length ≤ pref.length + (ss.length + 2))]
          have : pref.length + (ss.length + 2) - pref.length = ss.length + 2 := by omega
          simp only [this, List.getElem_cons_succ]
          have : (ss ++ [s])[ss.length]'(by simp) = s := by simp
          exact this
        simpa [hidx] using heq
      have h2 : ws[ws.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hw.ne_nil) one_pos) =
          s := by
        have hidx : ws.length - 1 = pref.length + (ss.length + 1) := by omega
        have heq : ws[pref.length + (ss.length + 1)]'(by omega) = s := by
          simp only [hws,
            List.getElem_append_right (by omega : pref.length ≤ pref.length + (ss.length + 1))]
          have : pref.length + (ss.length + 1) - pref.length = ss.length + 1 := by omega
          simp only [this, List.getElem_cons_succ]
          have : (ss ++ [s])[ss.length]'(by simp) = s := by simp
          exact this
        simpa [hidx] using heq
      have hs_ne : s ≠ target := fun h ↦ htarget_not_suff (by simp [h])
      have hs_mem : s ∈ ws := by rw [hws]; simp
      rw [h1, (hother s hs_mem hs_ne).2.2.2, ← h2]; exact hl0
  have hchain' : ∀ (k : ℕ) (hk : k + 1 < ws'.length),
      (getEdge arr' ws'[k]).pEnd = (getEdge arr' ws'[k + 1]).pStart := by
    intro k hk
    have hget_lt : ∀ j (hj : j < pref.length),
        ws'[j]'(by rw [hret]; simp; omega) = ws[j]'(by rw [hws]; simp; omega) := by
      intro j hj
      simp only [hret, hws, List.getElem_append_left hj]
    have hget_gt : ∀ j (hj : pref.length + 2 ≤ j) (hjl : j < ws'.length),
        ws'[j]'hjl = ws[j - 1]'(by omega) := by
      intro j hj hjl
      have h1 : ws'[j]'hjl = (target :: newAfter :: suff)[j - pref.length]'(by
          rw [hret, List.length_append] at hjl; omega) := by
        simp only [hret, List.getElem_append_right (by omega : pref.length ≤ j)]
      have h2 : ws[j - 1]'(by omega) = (target :: suff)[j - 1 - pref.length]'(by
          rw [hws, List.length_append] at hlen; omega) := by
        simp only [hws, List.getElem_append_right (by omega : pref.length ≤ j - 1)]
      rw [h1, h2]
      set d := j - pref.length - 2
      have hidx1 : j - pref.length = d + 2 := by omega
      have hidx2 : j - 1 - pref.length = d + 1 := by omega
      simp only [hidx1, hidx2, List.getElem_cons_succ]
    have hget_t : ws'[pref.length]'(by rw [hret]; simp) = target := by
      simp only [hret, List.getElem_append_right (le_refl pref.length)]; simp
    have hget_n : ws'[pref.length + 1]'(by rw [hret]; simp) = newAfter := by
      simp only [hret, List.getElem_append_right (by omega : pref.length ≤ pref.length + 1)]
      have : pref.length + 1 - pref.length = 1 := by omega
      simp [this]
    have hget_t0 : ws[pref.length]'(by rw [hws]; simp) = target := by
      simp only [hws, List.getElem_append_right (le_refl pref.length)]; simp
    by_cases h1 : k + 1 < pref.length
    · have hk_lt : k < pref.length := by omega
      rw [hget_lt k hk_lt, hget_lt (k + 1) h1]
      have hm1 : ws[k]'(by rw [hws]; simp; omega) ∈ pref := by
        have : ws[k]'(by rw [hws]; simp; omega) = pref[k]'hk_lt := by
          simp only [hws, List.getElem_append_left hk_lt]
        rw [this]; exact List.getElem_mem hk_lt
      have hm2 : ws[k + 1]'(by rw [hws]; simp; omega) ∈ pref := by
        have : ws[k + 1]'(by rw [hws]; simp; omega) = pref[k + 1]'h1 := by
          simp only [hws, List.getElem_append_left h1]
        rw [this]; exact List.getElem_mem h1
      have hne1 : ws[k]'(by rw [hws]; simp; omega) ≠ target := fun h ↦ htarget_not_pref (h ▸ hm1)
      have hne2 : ws[k + 1]'(by rw [hws]; simp; omega) ≠ target :=
        fun h ↦ htarget_not_pref (h ▸ hm2)
      rw [(hother _ (List.getElem_mem _) hne1).2.2.2, (hother _ (List.getElem_mem _) hne2).2.2.1]
      exact hw.chain k (by rw [hws]; simp; omega)
    · by_cases h2 : k + 1 = pref.length
      · have hk_lt : k < pref.length := by omega
        have hk1_eq : ws'[k + 1]'hk = target := by simp only [h2, hget_t]
        rw [hget_lt k hk_lt, hk1_eq, ht_start]
        have hm1 : ws[k]'(by rw [hws]; simp; omega) ∈ pref := by
          have : ws[k]'(by rw [hws]; simp; omega) = pref[k]'hk_lt := by
            simp only [hws, List.getElem_append_left hk_lt]
          rw [this]; exact List.getElem_mem hk_lt
        have hne1 : ws[k]'(by rw [hws]; simp; omega) ≠ target := fun h ↦ htarget_not_pref (h ▸ hm1)
        rw [(hother _ (List.getElem_mem _) hne1).2.2.2]
        have hc := hw.chain k (by rw [hws]; simp; omega)
        have hkt : ws[k + 1]'(by rw [hws]; simp; omega) = target := by simp only [h2, hget_t0]
        rw [hkt] at hc; exact hc
      · by_cases h3 : k = pref.length
        · have hk_eq : ws'[k]'(by omega) = target := by simp only [h3, hget_t]
          have hk1_eq : ws'[k + 1]'hk = newAfter := by simp only [h3, hget_n]
          rw [hk_eq, hk1_eq, ht_end, hn_start]
        · by_cases h4 : k = pref.length + 1
          · have hk_eq : ws'[k]'(by omega) = newAfter := by simp only [h4, hget_n]
            rw [hk_eq, hn_end, hget_gt (k + 1) (by omega) hk]
            have hidx_k1 : k + 1 - 1 = pref.length + 1 := by omega
            have hm2 : ws[k + 1 - 1]'(by omega) ∈ suff := by
              have hlen_s : 0 < suff.length := by rw [hret] at hk; simp at hk; omega
              have : ws[k + 1 - 1]'(by omega) = suff[0]'hlen_s := by
                simp only [hws, hidx_k1,
                  List.getElem_append_right (by omega : pref.length ≤ pref.length + 1)]
                have : pref.length + 1 - pref.length = 1 := by omega
                simp [this]
              rw [this]; exact List.getElem_mem hlen_s
            have hne2 : ws[k + 1 - 1]'(by omega) ≠ target := fun h ↦ htarget_not_suff (h ▸ hm2)
            rw [(hother _ (List.getElem_mem _) hne2).2.2.1]
            have hc := hw.chain pref.length (by omega)
            rw [hget_t0] at hc
            simpa only [hidx_k1] using hc
          · have hk_ge : pref.length + 2 ≤ k := by omega
            rw [hget_gt k hk_ge (by omega), hget_gt (k + 1) (by omega) hk]
            have hmem_s : ∀ j (_ : pref.length + 1 ≤ j) (hjl : j < ws.length),
                ws[j]'hjl ∈ suff := by
              intro j hj hjl
              have hlen_sub : j - pref.length - 1 < suff.length := by
                rw [hws] at hjl; simp at hjl; omega
              have : ws[j]'hjl = suff[j - pref.length - 1]'hlen_sub := by
                simp only [hws, List.getElem_append_right (by omega : pref.length ≤ j)]
                set d := j - pref.length - 1
                have heq : j - pref.length = d + 1 := by omega
                simp only [heq, List.getElem_cons_succ, Nat.add_sub_cancel]
              rw [this]; exact List.getElem_mem _
            have hne1 : ws[k - 1]'(by omega) ≠ target :=
              fun h ↦ htarget_not_suff (h ▸ hmem_s (k - 1) (by omega) (by omega))
            have hne2 : ws[k + 1 - 1]'(by omega) ≠ target :=
              fun h ↦ htarget_not_suff (h ▸ hmem_s (k + 1 - 1) (by omega) (by omega))
            rw [(hother _ (List.getElem_mem _) hne1).2.2.2,
              (hother _ (List.getElem_mem _) hne2).2.2.1]
            have hc := hw.chain (k - 1) (by omega)
            have hidx : k - 1 + 1 = k + 1 - 1 := by omega
            simpa only [hidx] using hc
  exact ⟨⟨hne', hnd', hmem_ok', hfirst, hlast, hchain'⟩, hlen, hmem_iff⟩

/-- Cyclic continuity for BOTH halves created by `splitOneFaceM` on `e_in :: cA ++ e_out :: cB`. -/
theorem cyclicEdges_split_both {arr : Arrangement} {ℓ : ℝ × ℝ} {lineIdx e_in : ℕ}
    {prevLoTwin prevHiTwin : Option ℕ} {f : ℕ} {cA : List ℕ} {e_out : ℕ} {cB : List ℕ}
    {res : TimeM ℕ SplitFaceResult}
    (hcyc : CyclicEdges arr (e_in :: cA ++ e_out :: cB))
    (hnd : (e_in :: cA ++ e_out :: cB).Nodup)
    (hcA_lt : ∀ e ∈ cA, e < arr.edges.size)
    (hcB_lt : ∀ e ∈ cB, e < arr.edges.size)
    (hlo_cA : ∀ e ∈ cA, prevLoTwin ≠ some e) (hhi_cA : ∀ e ∈ cA, prevHiTwin ≠ some e)
    (hspec : SplitOneFaceSpec arr ℓ lineIdx e_in prevLoTwin prevHiTwin f cA e_out cB res) :
    let sz := arr.edges.size
    CyclicEdges res.ret.arr (sz :: cA ++ [e_out, sz + 2]) ∧
    CyclicEdges res.ret.arr ((sz + 1) :: cB ++ [e_in, sz + 3]) := by
  set arr' := res.ret.arr
  set sz := arr.edges.size
  set rot := e_in :: cA ++ e_out :: cB
  have hrot_len : rot.length = cA.length + cB.length + 2 := by
    dsimp only [rot]; simp only [List.length_cons, List.length_append]; omega
  have hrot_cons : rot = e_in :: (cA ++ e_out :: cB) := rfl
  have hcA_not_in : e_in ∉ cA := fun h ↦ (List.nodup_cons.mp hnd).1 (by simp [h])
  have hcA_not_out : e_out ∉ cA := by
    have h1 : (cA ++ e_out :: cB).Nodup := (List.nodup_cons.mp hnd).2
    rw [List.nodup_append] at h1
    intro h; exact h1.2.2 e_out h e_out List.mem_cons_self rfl
  have hcA_disj_cB : ∀ e ∈ cA, e ∉ cB := by
    have h1 : (cA ++ e_out :: cB).Nodup := (List.nodup_cons.mp hnd).2
    rw [List.nodup_append] at h1
    intro e he hB; exact h1.2.2 e he e (List.mem_cons_of_mem _ hB) rfl
  have hcA_eq : ∀ e ∈ cA, getEdge arr' e = getEdge arr e := fun e he ↦
    hspec.edge_other e (hcA_lt e he) (fun h ↦ hcA_not_in (h ▸ he))
      (fun h ↦ hcA_not_out (h ▸ he)) (hlo_cA e he) (hhi_cA e he) (hcA_disj_cB e he)
  have hcB_pts : ∀ e ∈ cB,
      (getEdge arr' e).pStart = (getEdge arr e).pStart ∧
      (getEdge arr' e).pEnd = (getEdge arr e).pEnd := fun e he ↦ by
    have h := hspec.edge_cB e he (hcB_lt e he)
    exact ⟨by rw [h], by rw [h]⟩
  -- Helper: adjacent edges in `rot = e_in :: (cA ++ e_out :: cB)` match endpoints in `arr`.
  have hrot_adj : ∀ k (hk : k + 1 < rot.length),
      (getEdge arr (rot[k]'(by omega))).pEnd = (getEdge arr (rot[k + 1]'hk)).pStart := by
    intro k hk
    have h := hcyc k (by omega)
    have hmod : (k + 1) % rot.length = k + 1 := Nat.mod_eq_of_lt hk
    simpa only [hmod] using h
  have hrot_wrap : (getEdge arr (rot[rot.length - 1]'(by omega))).pEnd =
      (getEdge arr e_in).pStart := by
    have h := hcyc (rot.length - 1) (by omega)
    have hmod : (rot.length - 1 + 1) % rot.length = 0 := by
      have : rot.length - 1 + 1 = rot.length := by omega
      rw [this, Nat.mod_self]
    have h0 : rot[0]'(by omega) = e_in := rfl
    simpa only [hmod, h0] using h
  have hrot_cA : ∀ j (hj : j < cA.length), rot[j + 1]'(by omega) = cA[j]'hj := by
    intro j hj
    dsimp only [rot]
    simp only [List.cons_append, List.getElem_cons_succ, List.getElem_append_left hj]
  have hrot_out : rot[cA.length + 1]'(by omega) = e_out := by
    dsimp only [rot]
    simp only [List.cons_append, List.getElem_cons_succ,
      List.getElem_append_right (le_refl cA.length)]
    simp
  have hrot_0 : rot[0]'(by omega) = e_in := rfl
  have hrot_cB : ∀ j (hj : j < cB.length), rot[cA.length + 2 + j]'(by omega) = cB[j]'hj := by
    intro j hj
    have hidx : cA.length + 2 + j = (cA.length + 1 + j) + 1 := by omega
    simp only [rot, hidx, List.cons_append, List.getElem_cons_succ,
      List.getElem_append_right (by omega : cA.length ≤ cA.length + 1 + j)]
    have hsub : cA.length + 1 + j - cA.length = j + 1 := by omega
    simp only [hsub, List.getElem_cons_succ]
  constructor
  · -- Lower face: `sz :: cA ++ [e_out, sz + 2]`
    set esLo := sz :: cA ++ [e_out, sz + 2]
    have hlo_len : esLo.length = cA.length + 3 := by dsimp only [esLo]; simp
    have hlo_0 : esLo[0]'(by omega) = sz := rfl
    have hlo_cA : ∀ j (hj : j < cA.length), esLo[j + 1]'(by omega) = cA[j]'hj := by
      intro j hj; dsimp only [esLo]
      simp only [List.cons_append, List.getElem_cons_succ, List.getElem_append_left hj]
    have hlo_out : esLo[cA.length + 1]'(by omega) = e_out := by
      dsimp only [esLo]
      simp only [List.cons_append, List.getElem_cons_succ,
        List.getElem_append_right (le_refl cA.length)]
      simp
    have hlo_ch : esLo[cA.length + 2]'(by omega) = sz + 2 := by
      dsimp only [esLo]
      simp only [List.cons_append, List.getElem_cons_succ,
        List.getElem_append_right (by omega : cA.length ≤ cA.length + 1)]
      have : cA.length + 1 - cA.length = 1 := by omega
      simp [this]
    refine cyclicEdges_of_chain (by dsimp only [esLo]; simp) ?_ ?_
    · intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        rw [hlo_0, hspec.edge_in_lo]; dsimp only
        cases hcA_eq0 : cA with
        | nil =>
          have h1 : esLo[1]'hk = e_out := by
            have := hlo_out; simp only [hcA_eq0, List.length_nil, Nat.zero_add] at this; exact this
          rw [h1, hspec.edge_out_lo]; dsimp only
          have ha := hrot_adj 0 (by omega)
          have hr1 : rot[1]'(by omega) = e_out := by
            have := hrot_out; simp only [hcA_eq0, List.length_nil, Nat.zero_add] at this; exact this
          simpa only [hrot_0, hr1] using ha
        | cons a as =>
          have h1 : esLo[1]'hk = a := by
            have := hlo_cA 0 (by simp [hcA_eq0]); simpa [hcA_eq0] using this
          rw [h1, hcA_eq a (by simp [hcA_eq0])]
          have ha := hrot_adj 0 (by omega)
          have hr1 : rot[1]'(by omega) = a := by
            have := hrot_cA 0 (by simp [hcA_eq0]); simpa [hcA_eq0] using this
          simpa only [hrot_0, hr1] using ha
      · by_cases hk1 : k < cA.length
        · have hj1 : k - 1 < cA.length := by omega
          have hj2 : k < cA.length := hk1
          have h1 : esLo[k]'(by omega) = cA[k - 1]'hj1 := by
            have hidx : k - 1 + 1 = k := by omega
            simpa only [hidx] using hlo_cA (k - 1) hj1
          have h2 : esLo[k + 1]'hk = cA[k]'hj2 := hlo_cA k hj2
          rw [h1, h2, hcA_eq _ (List.getElem_mem hj1), hcA_eq _ (List.getElem_mem hj2)]
          have ha := hrot_adj k (by omega)
          have hr1 : rot[k]'(by omega) = cA[k - 1]'hj1 := by
            have hidx : k - 1 + 1 = k := by omega
            simpa only [hidx] using hrot_cA (k - 1) hj1
          have hr2 : rot[k + 1]'(by omega) = cA[k]'hj2 := hrot_cA k hj2
          simpa only [hr1, hr2] using ha
        · by_cases hk2 : k = cA.length
          · subst hk2
            have hj : cA.length - 1 < cA.length := by omega
            have h1 : esLo[cA.length]'(by omega) = cA[cA.length - 1]'hj := by
              have hidx : cA.length - 1 + 1 = cA.length := by omega
              simpa only [hidx] using hlo_cA (cA.length - 1) hj
            rw [h1, hlo_out, hcA_eq _ (List.getElem_mem hj), hspec.edge_out_lo]; dsimp only
            have ha := hrot_adj cA.length (by omega)
            have hr1 : rot[cA.length]'(by omega) = cA[cA.length - 1]'hj := by
              have hidx : cA.length - 1 + 1 = cA.length := by omega
              simpa only [hidx] using hrot_cA (cA.length - 1) hj
            simpa only [hr1, hrot_out] using ha
          · have hk3 : k = cA.length + 1 := by omega
            subst hk3
            rw [hlo_out, hlo_ch, hspec.edge_out_lo, hspec.edge_chord_lo]
    · have hlast : esLo[esLo.length - 1]'(by omega) = sz + 2 := by
        have hidx : esLo.length - 1 = cA.length + 2 := by omega
        simpa only [hidx] using hlo_ch
      rw [hlast, hlo_0, hspec.edge_chord_lo, hspec.edge_in_lo]
  · -- Upper face: `(sz + 1) :: cB ++ [e_in, sz + 3]`
    set esHi := (sz + 1) :: cB ++ [e_in, sz + 3]
    have hhi_len : esHi.length = cB.length + 3 := by dsimp only [esHi]; simp
    have hhi_0 : esHi[0]'(by omega) = sz + 1 := rfl
    have hhi_cB : ∀ j (hj : j < cB.length), esHi[j + 1]'(by omega) = cB[j]'hj := by
      intro j hj; dsimp only [esHi]
      simp only [List.cons_append, List.getElem_cons_succ, List.getElem_append_left hj]
    have hhi_in : esHi[cB.length + 1]'(by omega) = e_in := by
      dsimp only [esHi]
      simp only [List.cons_append, List.getElem_cons_succ,
        List.getElem_append_right (le_refl cB.length)]
      simp
    have hhi_ch : esHi[cB.length + 2]'(by omega) = sz + 3 := by
      dsimp only [esHi]
      simp only [List.cons_append, List.getElem_cons_succ,
        List.getElem_append_right (by omega : cB.length ≤ cB.length + 1)]
      have : cB.length + 1 - cB.length = 1 := by omega
      simp [this]
    refine cyclicEdges_of_chain (by dsimp only [esHi]; simp) ?_ ?_
    · intro k hk
      by_cases hk0 : k = 0
      · subst hk0
        rw [hhi_0, hspec.edge_out_hi]; dsimp only
        cases hcB_eq0 : cB with
        | nil =>
          have h1 : esHi[1]'hk = e_in := by
            have := hhi_in; simp only [hcB_eq0, List.length_nil, Nat.zero_add] at this; exact this
          rw [h1, hspec.edge_in_hi]; dsimp only
          have hidx : rot.length - 1 = cA.length + 1 := by simp [hrot_len, hcB_eq0]
          simpa only [hidx, hrot_out] using hrot_wrap
        | cons b bs =>
          have h1 : esHi[1]'hk = b := by
            have := hhi_cB 0 (by simp [hcB_eq0]); simpa [hcB_eq0] using this
          rw [h1, (hcB_pts b (by simp [hcB_eq0])).1]
          have ha := hrot_adj (cA.length + 1) (by rw [hrot_len, hcB_eq0]; simp)
          have hr2 : rot[cA.length + 1 + 1]'(by rw [hrot_len, hcB_eq0]; simp) = b := by
            have := hrot_cB 0 (by simp [hcB_eq0]); simpa [hcB_eq0] using this
          simpa only [hrot_out, hr2] using ha
      · by_cases hk1 : k < cB.length
        · have hj1 : k - 1 < cB.length := by omega
          have hj2 : k < cB.length := hk1
          have h1 : esHi[k]'(by omega) = cB[k - 1]'hj1 := by
            have hidx : k - 1 + 1 = k := by omega
            simpa only [hidx] using hhi_cB (k - 1) hj1
          have h2 : esHi[k + 1]'hk = cB[k]'hj2 := hhi_cB k hj2
          rw [h1, h2, (hcB_pts _ (List.getElem_mem hj1)).2, (hcB_pts _ (List.getElem_mem hj2)).1]
          have ha := hrot_adj (cA.length + 2 + (k - 1)) (by omega)
          have hr1 : rot[cA.length + 2 + (k - 1)]'(by omega) = cB[k - 1]'hj1 :=
            hrot_cB (k - 1) hj1
          have hr2 : rot[cA.length + 2 + (k - 1) + 1]'(by omega) = cB[k]'hj2 := by
            have := hrot_cB k hj2
            have hidx : cA.length + 2 + (k - 1) + 1 = cA.length + 2 + k := by omega
            simpa only [hidx] using this
          simpa only [hr1, hr2] using ha
        · by_cases hk2 : k = cB.length
          · subst hk2
            have hj : cB.length - 1 < cB.length := by omega
            have h1 : esHi[cB.length]'(by omega) = cB[cB.length - 1]'hj := by
              have hidx : cB.length - 1 + 1 = cB.length := by omega
              simpa only [hidx] using hhi_cB (cB.length - 1) hj
            rw [h1, hhi_in, (hcB_pts _ (List.getElem_mem hj)).2, hspec.edge_in_hi]; dsimp only
            have hidx : rot.length - 1 = cA.length + 2 + (cB.length - 1) := by omega
            have hrl : rot[rot.length - 1]'(by omega) = cB[cB.length - 1]'hj := by
              simpa only [hidx] using hrot_cB (cB.length - 1) hj
            simpa only [hrl] using hrot_wrap
          · have hk3 : k = cB.length + 1 := by omega
            subst hk3
            rw [hhi_in, hhi_ch, hspec.edge_in_hi, hspec.edge_chord_hi]
    · have hlast : esHi[esHi.length - 1]'(by omega) = sz + 3 := by
        have hidx : esHi.length - 1 = cB.length + 2 := by omega
        simpa only [hidx] using hhi_ch
      rw [hlast, hhi_0, hspec.edge_chord_hi, hspec.edge_out_hi]

/-- For a zone face `f` entered across `e_in` (`+ → -`, `q_in`) and exited across `e_out`
(`- → +`, `q_out`): (1) every `x ∈ (q_in.1, q_out.1)` lies in `InCell L (σ f) (x, affEval ℓ x)`,
and (2) every `x` with `InCell L (σ f) (x, affEval ℓ x)` satisfies `q_in.1 < x` if `e_in` is a
line edge and `x < q_out.1` if `e_out` is a line edge. -/
theorem zone_face_x_interval {L : List (ℝ × ℝ)} {ℓ : ℝ × ℝ} {box : BoundingBox}
    {σ : Fin L.length → Bool} {he_in he_out : ArrHalfEdge}
    (hbox : box.Valid (L ++ [ℓ]))
    (hg_in : EdgeGeom L box σ he_in) (hg_out : EdgeGeom L box σ he_out)
    (htag_ne : he_in.tag ≠ he_out.tag)
    (hin : 0 < lineSign ℓ he_in.pStart ∧ lineSign ℓ he_in.pEnd < 0)
    (hout : lineSign ℓ he_out.pStart < 0 ∧ 0 < lineSign ℓ he_out.pEnd)
    (hx_lt : (segCrossPt he_in.pStart he_in.pEnd ℓ).1 <
      (segCrossPt he_out.pStart he_out.pEnd ℓ).1) :
    let q_in := segCrossPt he_in.pStart he_in.pEnd ℓ
    let q_out := segCrossPt he_out.pStart he_out.pEnd ℓ
    (∀ x, q_in.1 < x → x < q_out.1 → InCell L σ (x, affEval ℓ x)) ∧
    (∀ x, InCell L σ (x, affEval ℓ x) →
      (∀ i, he_in.tag = .line i → q_in.1 < x) ∧
      (∀ i, he_out.tag = .line i → x < q_out.1)) := by
  set q_in := segCrossPt he_in.pStart he_in.pEnd ℓ
  set q_out := segCrossPt he_out.pStart he_out.pEnd ℓ
  have hq_in := segCrossPt_spec (Or.inr hin)
  have hq_out := segCrossPt_spec (Or.inl hout)
  have hq_in_y : q_in.2 = affEval ℓ q_in.1 := by
    have := hq_in.2; simp only [lineSign_eq_sub] at this; linarith
  have hq_out_y : q_out.2 = affEval ℓ q_out.1 := by
    have := hq_out.2; simp only [lineSign_eq_sub] at this; linarith
  constructor
  · intro x hx1 hx2
    have hchord := edgeGeom_chord hbox hg_in hg_out htag_ne hq_in.1 hq_in.2 hq_out.1 hq_out.2
      hx_lt true none 0
    have hseg : onOpenSeg q_in q_out (x, affEval ℓ x) := by
      set t := (x - q_in.1) / (q_out.1 - q_in.1)
      have hden : q_out.1 - q_in.1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt hx_lt)
      refine ⟨t, div_pos (by linarith) (by linarith),
        (div_lt_one (by linarith)).mpr (by linarith), ?_⟩
      ext
      · dsimp only [t]; field_simp [hden]; ring
      · dsimp only [t]; rw [hq_in_y,
        hq_out_y]; simp only [affEval_eq_mul_add]; field_simp [hden]; ring
    have hst := hchord.interior_strict (x, affEval ℓ x) hseg
    dsimp only at hst
    obtain ⟨_, _, hall⟩ := hst
    intro j
    have hj_lt : j.1 < (L ++ [ℓ]).length := by simp [Nat.lt_succ_of_lt j.2]
    have hj_ne : (⟨j.1, hj_lt⟩ : Fin (L ++ [ℓ]).length) ≠ ⟨L.length, by simp⟩ :=
      fun h ↦ absurd (congrArg Fin.val h) (ne_of_lt j.2)
    have h := hall ⟨j.1, hj_lt⟩ hj_ne
    rw [extendSign_lt σ true ⟨j.1, hj_lt⟩ j.2] at h
    have hlj : (L ++ [ℓ])[(⟨j.1, hj_lt⟩ : Fin (L ++ [ℓ]).length)] = L[j] := by
      simp only [Fin.getElem_fin]; exact List.getElem_append_left j.2
    rw [hlj] at h
    exact h
  · intro x hx
    have hℓ_on : lineSign ℓ (x, affEval ℓ x) = 0 := by simp only [lineSign_eq_sub]; ring
    have hclosed : InClosedCell L σ (x, affEval ℓ x) := fun j ↦ by
      have h := hx j
      cases hσ : σ j <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte] at h ⊢ <;> linarith
    -- For a line edge `he`, `orient2D_nonneg` needs `closedBox` ONLY for wall edges; for `.line i`
    -- it holds for EVERY `p` in `InClosedCell L σ p` (even outside `box`!).
    have horient_line : ∀ {he : ArrHalfEdge} {i : ℕ}, EdgeGeom L box σ he → he.tag = .line i →
        0 ≤ orient2D he.pStart he.pEnd (x, affEval ℓ x) := by
      intro he i hg htag
      have hd := (edgeDirOK_of_line htag).mp hg.dir
      obtain ⟨hi, hs, he', hdir⟩ := hd
      have hpi := hclosed ⟨i, hi⟩
      simp only [orient2D_eq_det]
      have hfac : (he.pEnd.1 - he.pStart.1) * (affEval ℓ x - he.pStart.2) -
          (he.pEnd.2 - he.pStart.2) * (x - he.pStart.1) =
          (he.pEnd.1 - he.pStart.1) * (affEval ℓ x - affEval L[i] x) := by
        rw [← hs, ← he']; simp only [affEval_eq_mul_add]; ring
      rw [hfac]
      cases hσ : σ ⟨i, hi⟩ <;>
        simp only [hσ, Bool.false_eq_true, ↓reduceIte, Fin.getElem_fin] at hdir hpi
      · exact mul_nonneg_of_nonpos_of_nonpos (le_of_lt (sub_neg.mpr hdir)) (sub_nonpos.mpr hpi)
      · exact mul_nonneg (le_of_lt (sub_pos.mpr hdir)) (sub_nonneg.mpr hpi)
    constructor
    · intro i htag
      have ho := horient_line hg_in htag
      rw [orient2D_line_crossing hq_in.1 hq_in.2 hℓ_on] at ho
      have hle : q_in.1 ≤ x := by nlinarith [hin.1, hin.2]
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hd := (edgeDirOK_of_line htag).mp hg_in.dir
      obtain ⟨hi, hs, he', _⟩ := hd
      obtain ⟨t, _, _, hq_eq⟩ := hq_in.1
      have hq_on_i : affEval L[i] q_in.1 = q_in.2 := by
        have h1 : q_in.1 = he_in.pStart.1 + t * (he_in.pEnd.1 - he_in.pStart.1) :=
          congrArg Prod.fst hq_eq
        have h2 : q_in.2 = he_in.pStart.2 + t * (he_in.pEnd.2 - he_in.pStart.2) :=
          congrArg Prod.snd hq_eq
        rw [h1, h2]; simp only [affEval_eq_mul_add] at hs he' ⊢; nlinarith
      have hxi := hx ⟨i, hi⟩
      rw [← heq, ← hq_in_y] at hxi
      cases hσ : σ ⟨i, hi⟩ <;>
        simp only [hσ, Bool.false_eq_true, ↓reduceIte, Fin.getElem_fin] at hxi <;> linarith
    · intro i htag
      have ho := horient_line hg_out htag
      rw [orient2D_line_crossing hq_out.1 hq_out.2 hℓ_on] at ho
      have hle : x ≤ q_out.1 := by nlinarith [hout.1, hout.2]
      refine lt_of_le_of_ne hle fun heq ↦ ?_
      have hd := (edgeDirOK_of_line htag).mp hg_out.dir
      obtain ⟨hi, hs, he', _⟩ := hd
      obtain ⟨t, _, _, hq_eq⟩ := hq_out.1
      have hq_on_i : affEval L[i] q_out.1 = q_out.2 := by
        have h1 : q_out.1 = he_out.pStart.1 + t * (he_out.pEnd.1 - he_out.pStart.1) :=
          congrArg Prod.fst hq_eq
        have h2 : q_out.2 = he_out.pStart.2 + t * (he_out.pEnd.2 - he_out.pStart.2) :=
          congrArg Prod.snd hq_eq
        rw [h1, h2]; simp only [affEval_eq_mul_add] at hs he' ⊢; nlinarith
      have hxi := hx ⟨i, hi⟩
      rw [heq, ← hq_out_y] at hxi
      cases hσ : σ ⟨i, hi⟩ <;>
        simp only [hσ, Bool.false_eq_true, ↓reduceIte, Fin.getElem_fin] at hxi <;> linarith

/-- Any face `f` NOT in the zone of `ℓ` lies strictly on a single side `b : Bool` of `ℓ`: all its
edges AND all interior points of `InCell L (σ f)` satisfy the strict `lineSign ℓ` inequality for
`b`. -/
theorem unvisited_face_side {L : List (ℝ × ℝ)} {ℓ : ℝ × ℝ} {box : BoundingBox}
    {arr : Arrangement} {σ : ℕ → (Fin L.length → Bool)}
    (hinv : ArrInvWith L box arr σ) (hgp : LinesGP (L ++ [ℓ])) (hbox : box.Valid (L ++ [ℓ]))
    {f : ℕ} (hf : f < arr.faces.size) (hnot : ¬ CellInZone L ℓ (σ f)) :
    ∃ b : Bool,
      (∀ e ∈ arr.faces[f].edges,
        if b then 0 < lineSign ℓ (getEdge arr e).pStart ∧ 0 < lineSign ℓ (getEdge arr e).pEnd
        else lineSign ℓ (getEdge arr e).pStart < 0 ∧ lineSign ℓ (getEdge arr e).pEnd < 0) ∧
      (∀ p : ℝ × ℝ, InCell L (σ f) p →
        if b then 0 < lineSign ℓ p else lineSign ℓ p < 0) := by
  have hno_vert := no_vertex_on_new_line hinv hgp hbox
  set es := arr.faces[f].edges
  have hne : es ≠ [] := hinv.face_edges_ne f hf
  have hpos : 0 < es.length := List.length_pos_of_ne_nil hne
  have hcyc_es : CyclicEdges arr es := hinv.face_cyc f hf
  have hno_in : ∀ e ∈ es,
      ¬ (0 < lineSign ℓ (getEdge arr e).pStart ∧ lineSign ℓ (getEdge arr e).pEnd < 0) := by
    intro e he hc
    obtain ⟨_, _, _, _, _, _, _, _, hzone, _⟩ :=
      face_zone_split_unique hinv hgp hbox hf he hc.1 hc.2
    exact hnot hzone
  have hvert_ne : ∀ e ∈ es,
      lineSign ℓ (getEdge arr e).pStart ≠ 0 ∧ lineSign ℓ (getEdge arr e).pEnd ≠ 0 := by
    intro e he
    have helt := hinv.face_edges_lt f hf e he
    rw [getEdge_eq arr helt]; exact hno_vert e helt
  -- All vertices around the cycle `es` have the same strict sign of `lineSign ℓ`:
  -- otherwise a sign flip from `+` to `-` must occur somewhere in the closed cycle.
  have hall_same :
      (∀ e ∈ es, 0 < lineSign ℓ (getEdge arr e).pStart ∧ 0 < lineSign ℓ (getEdge arr e).pEnd) ∨
      (∀ e ∈ es, lineSign ℓ (getEdge arr e).pStart < 0 ∧ lineSign ℓ (getEdge arr e).pEnd < 0) := by
    have h0_ne := (hvert_ne (es[0]'hpos) (List.getElem_mem hpos)).1
    rcases lt_or_gt_of_ne h0_ne with h0_neg | h0_pos
    · right
      have hall_neg : ∀ k (hk : k < es.length),
          lineSign ℓ (getEdge arr (es[k]'hk)).pStart < 0 ∧
          lineSign ℓ (getEdge arr (es[k]'hk)).pEnd < 0 := by
        -- If any edge reaches `> 0`, walking forward around the cycle to `es[0].pStart < 0`
        -- must encounter a `(+ → -)` crossing!
        have hno_pos : ∀ k (hk : k < es.length),
            ¬ (0 < lineSign ℓ (getEdge arr (es[k]'hk)).pEnd) := by
          intro k hk
          -- Reverse induction on `es.length - 1 - k`
          suffices ∀ d (hd : d < es.length),
              ¬ (0 < lineSign ℓ (getEdge arr (es[es.length - 1 - d]'(by omega))).pEnd) by
            have := this (es.length - 1 - k) (by omega)
            have hidx : es.length - 1 - (es.length - 1 - k) = k := by omega
            simpa only [hidx] using this
          intro d
          induction d with
          | zero =>
            intro hd hgt
            have hcyc := hcyc_es (es.length - 1) (by omega)
            have hmod : (es.length - 1 + 1) % es.length = 0 := by
              have : es.length - 1 + 1 = es.length := by omega
              rw [this, Nat.mod_self]
            simp only [hmod] at hcyc
            have hsub : es.length - 1 - 0 = es.length - 1 := by omega
            simp only [hsub] at hgt
            rw [hcyc] at hgt; linarith
          | succ d ih =>
            intro hd hgt
            have hnext_neg :
                ¬ (0 < lineSign ℓ (getEdge arr (es[es.length - 1 - d]'(by omega))).pEnd) :=
              ih (by omega)
            have hne_end := (hvert_ne (es[es.length - 1 - d]'(by omega)) (List.getElem_mem _)).2
            have hend_lt : lineSign ℓ (getEdge arr (es[es.length - 1 - d]'(by omega))).pEnd < 0 :=
              lt_of_le_of_ne (not_lt.mp hnext_neg) hne_end
            have hcyc := hcyc_es (es.length - 1 - (d + 1)) (by omega)
            have hmod : (es.length - 1 - (d + 1) + 1) % es.length = es.length - 1 - d := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            simp only [hmod] at hcyc
            rw [hcyc] at hgt
            exact hno_in (es[es.length - 1 - d]'(by omega)) (List.getElem_mem _) ⟨hgt, hend_lt⟩
        intro k hk
        have hend : lineSign ℓ (getEdge arr (es[k]'hk)).pEnd < 0 :=
          lt_of_le_of_ne (not_lt.mp (hno_pos k hk)) (hvert_ne _ (List.getElem_mem hk)).2
        refine ⟨?_, hend⟩
        cases k with
        | zero => exact h0_neg
        | succ k' =>
          have hcyc := hcyc_es k' (by omega)
          have hmod : (k' + 1) % es.length = k' + 1 := Nat.mod_eq_of_lt hk
          simp only [hmod] at hcyc
          rw [← hcyc]
          exact lt_of_le_of_ne (not_lt.mp (hno_pos k' (by omega)))
            (hvert_ne _ (List.getElem_mem (by omega))).2
      intro e he
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
      exact hall_neg k hk
    · left
      have hall_pos : ∀ k (hk : k < es.length),
          0 < lineSign ℓ (getEdge arr (es[k]'hk)).pStart ∧
          0 < lineSign ℓ (getEdge arr (es[k]'hk)).pEnd := by
        intro k
        induction k with
        | zero =>
          intro hk
          have hne_e := (hvert_ne (es[0]'hk) (List.getElem_mem hk)).2
          rcases lt_or_gt_of_ne hne_e with hneg | hgt
          · exact absurd ⟨h0_pos, hneg⟩ (hno_in _ (List.getElem_mem hk))
          · exact ⟨h0_pos, hgt⟩
        | succ k ih =>
          intro hk
          have hprev := (ih (by omega)).2
          have hcyc := hcyc_es k (by omega)
          have hmod : (k + 1) % es.length = k + 1 := Nat.mod_eq_of_lt hk
          simp only [hmod] at hcyc
          have hs : 0 < lineSign ℓ (getEdge arr (es[k + 1]'hk)).pStart := by rwa [← hcyc]
          have hne_e := (hvert_ne (es[k + 1]'hk) (List.getElem_mem hk)).2
          rcases lt_or_gt_of_ne hne_e with hneg | hgt
          · exact absurd ⟨hs, hneg⟩ (hno_in _ (List.getElem_mem hk))
          · exact ⟨hs, hgt⟩
      intro e he
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
      exact hall_pos k hk
  -- Now deduce that every `p` with `InCell L (σ f) p` has the exact same side `b`.
  set e0 := es[0]'hpos
  have he0_lt : e0 < arr.edges.size := hinv.face_edges_lt f hf e0 (List.getElem_mem hpos)
  have he0_own : arr.edges[e0].face = f := by
    have := hinv.face_edges_owner f hf e0 (List.getElem_mem hpos)
    rwa [getEdge_eq arr he0_lt] at this
  have hg0 : EdgeGeom L box (σ f) (getEdge arr e0) := by
    rw [getEdge_eq arr he0_lt]
    have hg := hinv.edge_geom e0 he0_lt; rw [he0_own] at hg; exact hg
  have hmid_in_cell : ∀ {a p : ℝ × ℝ}, InClosedCell L (σ f) a → InCell L (σ f) p →
      ∀ q, onOpenSeg a p q → InCell L (σ f) q := by
    intro a p ha hp q hq
    obtain ⟨t, ht0, ht1, rfl⟩ := hq
    intro j
    have haj := ha j; have hpj := hp j
    cases hσ : σ f j <;> simp only [hσ, Bool.false_eq_true, ↓reduceIte,
      affEval_eq_mul_add] at haj hpj ⊢ <;>
      nlinarith
  rcases hall_same with hpos_all | hneg_all
  · refine ⟨true, fun e he ↦ by simp only [↓reduceIte]; exact hpos_all e he, fun p hp ↦ ?_⟩
    simp only [↓reduceIte]
    by_contra hle; push Not at hle
    rcases eq_or_lt_of_le hle with h0 | hlt
    · have hp_y : p.2 = affEval ℓ p.1 := by simp only [lineSign_eq_sub] at h0; linarith
      exact hnot ⟨p.1, by simpa only [← hp_y] using hp⟩
    · have ha_pos := (hpos_all e0 (List.getElem_mem hpos)).1
      have hq := segCrossPt_spec (Or.inr ⟨ha_pos, hlt⟩)
      set q := segCrossPt (getEdge arr e0).pStart p ℓ
      have hq_cell := hmid_in_cell hg0.start_cell hp q hq.1
      have hq_y : q.2 = affEval ℓ q.1 := by
        have := hq.2; simp only [lineSign_eq_sub] at this; linarith
      exact hnot ⟨q.1, by simpa only [← hq_y] using hq_cell⟩
  · refine ⟨false, fun e he ↦ by simp only [Bool.false_eq_true, ↓reduceIte]; exact hneg_all e he,
      fun p hp ↦ ?_⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    by_contra hge; push Not at hge
    rcases eq_or_lt_of_le hge with h0 | hgt
    · have hp_y : p.2 = affEval ℓ p.1 := by simp only [lineSign_eq_sub] at h0; linarith
      exact hnot ⟨p.1, by simpa only [← hp_y] using hp⟩
    · have ha_neg := (hneg_all e0 (List.getElem_mem hpos)).1
      have hq := segCrossPt_spec (Or.inl ⟨ha_neg, hgt⟩)
      set q := segCrossPt (getEdge arr e0).pStart p ℓ
      have hq_cell := hmid_in_cell hg0.start_cell hp q hq.1
      have hq_y : q.2 = affEval ℓ q.1 := by
        have := hq.2; simp only [lineSign_eq_sub] at this; linarith
      exact hnot ⟨q.1, by simpa only [← hq_y] using hq_cell⟩

/-! ### Section 2: `SubStepRefines`, `walkZoneM`, and `insertLineM` -/

/-- Exact half-edge refinement predicate across inserting a single line `ℓ` at index `lineIdx`:
every pre-existing half-edge `e < arr0.edges.size` is either kept (both endpoints on the same strict
side of `ℓ`) or split at `segCrossPt` into `e` (`nextSub = some e2`, `splitBy = some lineIdx`) and
a unique fresh edge `e2 ≥ arr0.edges.size` inheriting `e`'s previous `nextSub`/`splitBy`. -/
structure SubStepRefines (ℓ : ℝ × ℝ) (lineIdx : ℕ) (arr0 arr1 : Arrangement) : Prop where
  /-- Edge count never decreases. -/
  edges_mono : arr0.edges.size ≤ arr1.edges.size
  /-- Every pre-existing edge is either uncrossed & kept, or cleanly split into `(e, e2)`. -/
  split_or_kept : ∀ e < arr0.edges.size,
    let old := getEdge arr0 e
    let cur := getEdge arr1 e
    (cur.tag = old.tag ∧ cur.pStart = old.pStart ∧ cur.pEnd = old.pEnd ∧
     cur.nextSub = old.nextSub ∧ cur.splitBy = old.splitBy ∧
     ((0 < lineSign ℓ old.pStart ∧ 0 < lineSign ℓ old.pEnd) ∨
      (lineSign ℓ old.pStart < 0 ∧ lineSign ℓ old.pEnd < 0))) ∨
    (∃ e2, arr0.edges.size ≤ e2 ∧ e2 < arr1.edges.size ∧
     let q := segCrossPt old.pStart old.pEnd ℓ
     ((0 < lineSign ℓ old.pStart ∧ lineSign ℓ old.pEnd < 0) ∨
      (lineSign ℓ old.pStart < 0 ∧ 0 < lineSign ℓ old.pEnd)) ∧
     cur.tag = old.tag ∧ cur.pStart = old.pStart ∧ cur.pEnd = q ∧
     cur.nextSub = some e2 ∧ cur.splitBy = some lineIdx ∧
     (getEdge arr1 e2).tag = old.tag ∧
     (getEdge arr1 e2).pStart = q ∧
     (getEdge arr1 e2).pEnd = old.pEnd ∧
     (getEdge arr1 e2).nextSub = old.nextSub ∧
     (getEdge arr1 e2).splitBy = old.splitBy)
  /-- Distinct split edges receive distinct fresh successor slots `e2 ≥ arr0.edges.size`. -/
  split_inj : ∀ e₁ < arr0.edges.size, ∀ e₂ < arr0.edges.size, ∀ e2,
    arr0.edges.size ≤ e2 →
    (getEdge arr1 e₁).nextSub = some e2 →
    (getEdge arr1 e₂).nextSub = some e2 →
    e₁ = e₂
  /-- Any `splitBy = some k` in `arr1` is either `lineIdx` or came from `arr0`. -/
  splitBy_bound : ∀ e < arr1.edges.size, ∀ k,
    (getEdge arr1 e).splitBy = some k →
    k = lineIdx ∨ (∃ e0 < arr0.edges.size, (getEdge arr0 e0).splitBy = some k)

/-- Walks the zone of `ℓ` from left to right starting after the first split, returning the updated
arrangement and the final right-wall `(eOut, eOutHi)` pair. -/
noncomputable def walkZoneM (ℓ : ℝ × ℝ) (lineIdx : ℕ) :
    ℕ → Arrangement → ℕ → ℕ → ℕ → TimeM ℕ (Arrangement × ℕ × ℕ)
  | 0, arr, _, _, _ => pure (arr, 0, 0)
  | fuel + 1, arr, e_in, prevLo, prevHi => do
    let r ← splitOneFaceM arr ℓ lineIdx e_in (some prevLo) (some prevHi)
    match r.nextEnter with
    | none => pure (r.arr, r.eOut, r.eOutHi)
    | some nextE => walkZoneM ℓ lineIdx fuel r.arr nextE r.eOut r.eOutHi

/-- Inserts a single line `ℓ` (with index `lineIdx = L.length`) into an arrangement `arr` inside
bounding box `box` in `O(|L| + 1)` time. -/
noncomputable def insertLineM (arr : Arrangement) (box : BoundingBox)
    (ℓ : ℝ × ℝ) (lineIdx : ℕ) : TimeM ℕ Arrangement := do
  let yIn := affEval ℓ (-box.M)
  let e0Opt ← findLeftEntryM arr yIn arr.leftWall
  match e0Opt with
  | none => pure arr
  | some e0 => do
    let r0 ← splitOneFaceM arr ℓ lineIdx e0 none none
    let lw' ← splitWallListM e0 r0.eInLo r0.arr.leftWall
    let arr1 := { r0.arr with leftWall := lw' }
    let (arr2, eOutF, eOutHiF) ← match r0.nextEnter with
      | none => pure (arr1, r0.eOut, r0.eOutHi)
      | some nextE => walkZoneM ℓ lineIdx (lineIdx + 1) arr1 nextE r0.eOut r0.eOutHi
    let rw' ← splitWallListM eOutF eOutHiF arr2.rightWall
    pure { arr2 with rightWall := rw' }

/-- One-step recursion equation for `walkZoneM`. -/
theorem walkZoneM_succ (ℓ : ℝ × ℝ) (lineIdx fuel : ℕ) (arr : Arrangement)
    (e_in prevLo prevHi : ℕ) :
    walkZoneM ℓ lineIdx (fuel + 1) arr e_in prevLo prevHi =
      (do
        let r ← splitOneFaceM arr ℓ lineIdx e_in (some prevLo) (some prevHi)
        match r.nextEnter with
        | none => pure (r.arr, r.eOut, r.eOutHi)
        | some nextE => walkZoneM ℓ lineIdx fuel r.arr nextE r.eOut r.eOutHi) := by
  rfl

/-- Reduction of `insertLineM` once `findLeftEntryM` returns `some e0`. -/
theorem insertLineM_of_leftEntry {arr : Arrangement} {box : BoundingBox}
    {ℓ : ℝ × ℝ} {lineIdx e0 : ℕ}
    (he0 : (findLeftEntryM arr (affEval ℓ (-box.M)) arr.leftWall).ret = some e0) :
    let r0 := (splitOneFaceM arr ℓ lineIdx e0 none none).ret
    let arr1 := { r0.arr with leftWall := (splitWallListM e0 r0.eInLo r0.arr.leftWall).ret }
    let w := match r0.nextEnter with
      | none => pure (arr1, r0.eOut, r0.eOutHi)
      | some nextE => walkZoneM ℓ lineIdx (lineIdx + 1) arr1 nextE r0.eOut r0.eOutHi
    (insertLineM arr box ℓ lineIdx).ret =
      { w.ret.1 with rightWall := (splitWallListM w.ret.2.1 w.ret.2.2 w.ret.1.rightWall).ret } ∧
    (insertLineM arr box ℓ lineIdx).time =
      (findLeftEntryM arr (affEval ℓ (-box.M)) arr.leftWall).time +
      ((splitOneFaceM arr ℓ lineIdx e0 none none).time +
      ((splitWallListM e0 r0.eInLo r0.arr.leftWall).time +
      (w.time + (splitWallListM w.ret.2.1 w.ret.2.2 w.ret.1.rightWall).time))) := by
  dsimp only
  constructor
  · unfold insertLineM
    rw [TimeM.ret_bind, he0]
    simp only [TimeM.ret_bind]
    cases (splitOneFaceM arr ℓ lineIdx e0 none none).ret.nextEnter <;>
      simp only [TimeM.ret_bind, TimeM.ret_pure]
  · unfold insertLineM
    rw [TimeM.time_bind, he0]
    simp only [TimeM.time_bind]
    cases (splitOneFaceM arr ℓ lineIdx e0 none none).ret.nextEnter <;>
      simp only [TimeM.time_bind, TimeM.time_pure, add_zero]


/-! ### Section 3: Zone-Walk Invariant Structures -/

/-- Partial half-edge refinement invariant during a zone walk (after splitting `visited`). -/
structure PartialRefines (ℓ : ℝ × ℝ) (lineIdx : ℕ) (arr0 arr : Arrangement)
    (visited : List ℕ) : Prop where
  /-- Edge count never decreases. -/
  edges_mono : arr0.edges.size ≤ arr.edges.size
  /-- Every `nextSub` pointer stays strictly in bounds. -/
  nextSub_lt : ∀ e < arr.edges.size, ∀ k, (getEdge arr e).nextSub = some k → k < arr.edges.size
  /-- Every original edge of a visited face is either uncrossed & kept, or split at `segCrossPt`. -/
  visited_ref : ∀ e < arr0.edges.size, (getEdge arr0 e).face ∈ visited →
    let old := getEdge arr0 e
    let cur := getEdge arr e
    (cur.tag = old.tag ∧ cur.pStart = old.pStart ∧ cur.pEnd = old.pEnd ∧
     cur.nextSub = old.nextSub ∧ cur.splitBy = old.splitBy ∧
     ((0 < lineSign ℓ old.pStart ∧ 0 < lineSign ℓ old.pEnd) ∨
      (lineSign ℓ old.pStart < 0 ∧ lineSign ℓ old.pEnd < 0))) ∨
    (∃ e2, arr0.edges.size ≤ e2 ∧ e2 < arr.edges.size ∧
     let q := segCrossPt old.pStart old.pEnd ℓ
     ((0 < lineSign ℓ old.pStart ∧ lineSign ℓ old.pEnd < 0) ∨
      (lineSign ℓ old.pStart < 0 ∧ 0 < lineSign ℓ old.pEnd)) ∧
     cur.tag = old.tag ∧ cur.pStart = old.pStart ∧ cur.pEnd = q ∧
     cur.nextSub = some e2 ∧ cur.splitBy = some lineIdx ∧
     (getEdge arr e2).tag = old.tag ∧
     (getEdge arr e2).pStart = q ∧
     (getEdge arr e2).pEnd = old.pEnd ∧
     (getEdge arr e2).nextSub = old.nextSub ∧
     (getEdge arr e2).splitBy = old.splitBy)
  /-- Distinct split edges receive distinct fresh successor slots `e2 ≥ arr0.edges.size`. -/
  split_inj : ∀ e₁ < arr0.edges.size, ∀ e₂ < arr0.edges.size, ∀ e2,
    arr0.edges.size ≤ e2 →
    (getEdge arr e₁).nextSub = some e2 →
    (getEdge arr e₂).nextSub = some e2 →
    e₁ = e₂
  /-- Any `splitBy = some k` in `arr` is either `lineIdx` or came from `arr0`. -/
  splitBy_bound : ∀ e < arr.edges.size, ∀ k,
    (getEdge arr e).splitBy = some k →
    k = lineIdx ∨ (∃ e0 < arr0.edges.size, (getEdge arr0 e0).splitBy = some k)

/-- Combinatorial/geometric core invariant shared across intermediate and finished walk states. -/
structure WalkCoreInv (L : List (ℝ × ℝ)) (ℓ : ℝ × ℝ) (box : BoundingBox)
    (arr0 : Arrangement) (σ0 : ℕ → (Fin L.length → Bool))
    (arr : Arrangement) (visited : List ℕ) : Prop where
  /-- Visited original face IDs are pairwise distinct. -/
  visited_nodup : visited.Nodup
  /-- Every visited face is a valid zone face of `arr0`. -/
  visited_ok : ∀ f ∈ visited, f < arr0.faces.size ∧ CellInZone L ℓ (σ0 f)
  /-- Face count equals original count plus number of split faces. -/
  faces_size : arr.faces.size = arr0.faces.size + visited.length
  /-- Edge count equals original count plus 4 per split face. -/
  edges_size : arr.edges.size = arr0.edges.size + 4 * visited.length
  /-- Unvisited faces and all their half-edges are byte-for-byte identical to `arr0`. -/
  unvisited_same : ∀ f < arr0.faces.size, f ∉ visited →
    arr.faces.getD f ⟨[]⟩ = arr0.faces.getD f ⟨[]⟩ ∧
    ∀ e ∈ (arr0.faces.getD f ⟨[]⟩).edges, getEdge arr e = getEdge arr0 e
  /-- Every face has a nonempty edge cycle. -/
  face_edges_ne : ∀ f < arr.faces.size, (arr.faces.getD f ⟨[]⟩).edges ≠ []
  /-- Edge IDs around each face are pairwise distinct. -/
  face_edges_nodup : ∀ f < arr.faces.size, (arr.faces.getD f ⟨[]⟩).edges.Nodup
  /-- All edge IDs in every face are in bounds. -/
  face_edges_lt : ∀ f < arr.faces.size, ∀ e ∈ (arr.faces.getD f ⟨[]⟩).edges, e < arr.edges.size
  /-- Every half-edge in `f.edges` records `face = f`. -/
  face_edges_owner : ∀ f < arr.faces.size,
    ∀ e ∈ (arr.faces.getD f ⟨[]⟩).edges, (getEdge arr e).face = f
  /-- Every live half-edge points to a valid face index. -/
  edge_face_lt : ∀ e < arr.edges.size, (getEdge arr e).face < arr.faces.size
  /-- Every live half-edge appears in its owner face's edge list. -/
  edge_in_owner : ∀ e < arr.edges.size,
    e ∈ (arr.faces.getD (getEdge arr e).face ⟨[]⟩).edges
  /-- Carrier tags around each face are pairwise distinct. -/
  face_tags_nodup : ∀ f < arr.faces.size,
    ((arr.faces.getD f ⟨[]⟩).edges.map (fun e ↦ (getEdge arr e).tag)).Nodup
  /-- Half-edges around every face form a closed endpoint-matching cycle. -/
  face_cyc : ∀ f < arr.faces.size, CyclicEdges arr (arr.faces.getD f ⟨[]⟩).edges
  /-- Every half-edge of a visited or newly created upper face satisfies `EdgeGeom`. -/
  edge_geom_split : ∀ (e : ℕ) (he : e < arr.edges.size),
    let f := (getEdge arr e).face
    (f ∈ visited → EdgeGeom (L ++ [ℓ]) box (extendSign (σ0 f) false) (getEdge arr e)) ∧
    (∀ hge : arr0.faces.size ≤ f,
      EdgeGeom (L ++ [ℓ]) box
        (extendSign (σ0 (visited[f - arr0.faces.size]'(by
          have := edge_face_lt e he; omega))) true) (getEdge arr e))
  /-- Top-wall edge ID is unchanged from `arr0`. -/
  topWall_eq : arr.topWall = arr0.topWall
  /-- Bottom-wall edge ID is unchanged from `arr0`. -/
  botWall_eq : arr.botWall = arr0.botWall
  /-- Top-wall edge stays geometrically intact. -/
  topWall_ok : arr.topWall < arr.edges.size ∧
    (getEdge arr arr.topWall).tag = .wall .top ∧
    (getEdge arr arr.topWall).pStart = (box.M, box.Y) ∧
    (getEdge arr arr.topWall).pEnd = (-box.M, box.Y)
  /-- Bottom-wall edge stays geometrically intact. -/
  botWall_ok : arr.botWall < arr.edges.size ∧
    (getEdge arr arr.botWall).tag = .wall .bot ∧
    (getEdge arr arr.botWall).pStart = (-box.M, -box.Y) ∧
    (getEdge arr arr.botWall).pEnd = (box.M, -box.Y)
  /-- Right-wall list pointer is still `arr0.rightWall` before final split. -/
  rightWall_eq : arr.rightWall = arr0.rightWall
  /-- Exact partial refinement of pre-existing edges. -/
  refines : PartialRefines ℓ L.length arr0 arr visited

/-- Full pre-step invariant before splitting the next zone face at `xCur` (covers both step 0 and
interior walk steps). -/
structure BaseWalkInv (L : List (ℝ × ℝ)) (ℓ : ℝ × ℝ) (box : BoundingBox)
    (arr0 : Arrangement) (σ0 : ℕ → (Fin L.length → Bool))
    (arr : Arrangement) (visited : List ℕ) (xCur : ℝ)
    (dangling : List ℕ) : Prop where
  /-- Core structural, geometric, and refinement invariants. -/
  core : WalkCoreInv L ℓ box arr0 σ0 arr visited
  /-- Combinatorial twin consistency for all non-dangling half-edges. -/
  twin_comb : ∀ e < arr.edges.size, e ∉ dangling →
    match (getEdge arr e).tag with
    | .wall _ => (getEdge arr e).twin = none
    | .line i => ∃ e' < arr.edges.size, e' ∉ dangling ∧
        (getEdge arr e).twin = some e' ∧
        (getEdge arr e').twin = some e ∧
        (getEdge arr e').tag = .line i ∧
        (getEdge arr e').pStart = (getEdge arr e).pEnd ∧
        (getEdge arr e').pEnd = (getEdge arr e).pStart
  /-- Right-wall chain is intact while `xCur < box.M`. -/
  rightWall_ok : WallChainOK arr .right (box.M, -box.Y) (box.M, box.Y) arr.rightWall
  /-- Every right-wall half-edge lies in `arr.rightWall`. -/
  rightWall_cov : ∀ e < arr.edges.size, (getEdge arr e).tag = .wall .right → e ∈ arr.rightWall
  /-- Every visited face only meets `ℓ` strictly left of `xCur`. -/
  visited_x_lt : ∀ f ∈ visited, ∀ x, InCell L (σ0 f) (x, affEval ℓ x) → x < xCur
  /-- Every generic `x ∈ (-M, xCur)` along `ℓ` is already covered by some visited face. -/
  cov_left : ∀ x, -box.M < x → x < xCur →
    (∀ j : Fin L.length, affEval L[j] x ≠ affEval ℓ x) →
    ∃ f ∈ visited, InCell L (σ0 f) (x, affEval ℓ x)

/-- Clean state right after the final right-wall face has been split (before `splitWallListM` on
`rightWall`). -/
structure FinishedWalkInv (L : List (ℝ × ℝ)) (ℓ : ℝ × ℝ) (box : BoundingBox)
    (arr0 : Arrangement) (σ0 : ℕ → (Fin L.length → Bool))
    (arr : Arrangement) (visited : List ℕ) (eOutF eOutHiF : ℕ) : Prop where
  /-- Core structural, geometric, and refinement invariants. -/
  core : WalkCoreInv L ℓ box arr0 σ0 arr visited
  /-- Complete combinatorial twin consistency with zero dangling half-edges. -/
  twin_comb : ∀ e < arr.edges.size,
    match (getEdge arr e).tag with
    | .wall _ => (getEdge arr e).twin = none
    | .line i => ∃ e' < arr.edges.size,
        (getEdge arr e).twin = some e' ∧
        (getEdge arr e').twin = some e ∧
        (getEdge arr e').tag = .line i ∧
        (getEdge arr e').pStart = (getEdge arr e).pEnd ∧
        (getEdge arr e').pEnd = (getEdge arr e).pStart
  /-- Updated left-wall chain of length `L.length + 2`. -/
  leftWall_ok : WallChainOK arr .left (-box.M, box.Y) (-box.M, -box.Y) arr.leftWall
  /-- Exact left-wall length `L.length + 2`. -/
  leftWall_len : arr.leftWall.length = L.length + 2
  /-- Every left-wall half-edge belongs to `arr.leftWall`. -/
  leftWall_cov : ∀ e < arr.edges.size, (getEdge arr e).tag = .wall .left → e ∈ arr.leftWall
  /-- Final exit edge belongs to `arr0.rightWall`. -/
  eOutF_mem : eOutF ∈ arr0.rightWall
  /-- New upper right-wall half-edge is in bounds. -/
  eOutHiF_lt : eOutHiF < arr.edges.size
  /-- New upper right-wall half-edge is fresh (not in `arr0.rightWall`). -/
  eOutHiF_not_rw : eOutHiF ∉ arr0.rightWall
  /-- Final exit edge is in bounds. -/
  eOutF_lt : eOutF < arr.edges.size
  /-- Final exit edge is tagged `.wall .right`. -/
  eOutF_tag : (getEdge arr eOutF).tag = .wall .right
  /-- New upper right-wall half-edge is tagged `.wall .right`. -/
  eOutHiF_tag : (getEdge arr eOutHiF).tag = .wall .right
  /-- Lower right-wall half-edge keeps its start vertex. -/
  eOutF_start : (getEdge arr eOutF).pStart = (getEdge arr0 eOutF).pStart
  /-- Lower right-wall half-edge ends at the right-wall crossing point. -/
  eOutF_end : (getEdge arr eOutF).pEnd =
    segCrossPt (getEdge arr0 eOutF).pStart (getEdge arr0 eOutF).pEnd ℓ
  /-- Upper right-wall half-edge starts at the right-wall crossing point. -/
  eOutHiF_start : (getEdge arr eOutHiF).pStart =
    segCrossPt (getEdge arr0 eOutF).pStart (getEdge arr0 eOutF).pEnd ℓ
  /-- Upper right-wall half-edge keeps its end vertex. -/
  eOutHiF_end : (getEdge arr eOutHiF).pEnd = (getEdge arr0 eOutF).pEnd
  /-- Every other right-wall edge retains its geometry from `arr0`. -/
  rw_other : ∀ e ∈ arr0.rightWall, e ≠ eOutF →
    e < arr.edges.size ∧ (getEdge arr e).tag = .wall .right ∧
    (getEdge arr e).pStart = (getEdge arr0 e).pStart ∧
    (getEdge arr e).pEnd = (getEdge arr0 e).pEnd
  /-- Every right-wall half-edge belongs to `arr0.rightWall` or equals `eOutHiF`. -/
  rightWall_cov : ∀ e < arr.edges.size, (getEdge arr e).tag = .wall .right →
    e ∈ arr0.rightWall ∨ e = eOutHiF
  /-- Every generic `x ∈ (-M, M)` along `ℓ` is covered by some visited face. -/
  cov_all : ∀ x, -box.M < x → x < box.M →
    (∀ j : Fin L.length, affEval L[j] x ≠ affEval ℓ x) →
    ∃ f ∈ visited, InCell L (σ0 f) (x, affEval ℓ x)

end Papers.arxiv_2401_02897
