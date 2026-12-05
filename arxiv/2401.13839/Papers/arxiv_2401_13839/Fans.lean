module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukasz Kowalik, "Edge-coloring sparse
   graphs with $\Delta$ colors in quasilinear time", arXiv:2401.13839,
   https://arxiv.org/abs/2401.13839. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2401_13839.KempePaths
import Mathlib.Tactic.Linarith

/-!
# Fans, Fan Rotation, and $O(\Delta)$-Time Minimal Active Fan Construction

Formalization of Section 3.1–3.2 (`main.tex:437-565`) of Łukasz Kowalik,
*Edge-coloring sparse graphs with $\Delta$ colors in quasilinear time* (`arXiv:2401.13839`):

- Fans `IsFan`, active fans `IsActiveFan`, and minimal active fans `IsMinimalActiveFan`
  (`main.tex:437-445, 486-491`).
- Algorithm 1 (`alg:rotate`, `main.tex:452-468`) and its correctness lemma (`main.tex:471-473`):
  `rotateFanM`, `rotateFanM_spec`.
- Lemma (`lem:total-free`, `main.tex:495-499`): `card_biUnion_freeColors_ge`.
- Lemma (`lem:extend`, `main.tex:508-512`): `exists_extend_fan`.
- Lemma (`lem:fan-building-x`, `main.tex:531-534`): `findMinimalActiveFanM`,
  `findMinimalActiveFanM_spec` (in time `O(D)`), and local congruence `findMinimalActiveFanM_congr`.
-/

public section

namespace Papers.arxiv_2401_13839

open SimpleGraph Cslib.Algorithms.Lean

section Fans

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}

/-- A fan `F = (x, y₁, ..., y_k)` with respect to partial `D`-edge-coloring `π` satisfies
conditions `(F1)`–`(F4)` of `main.tex:439-444`. -/
structure IsFan (π : PartialEdgeColoring G D) (x : V) (ys : List V) : Prop where
  /-- The fan has size `k ≥ 1`. -/
  nonempty : ys ≠ []
  /-- `(F1)` The vertices `y₁, ..., y_k` are pairwise distinct. -/
  nodup : ys.Nodup
  /-- `(F1)` Every `y_i` is a neighbor of `x`. -/
  adj : ∀ y ∈ ys, G.Adj x y
  /-- `(F2)` The edge `xy₁` is uncolored. -/
  first_uncolored : ∀ h : 0 < ys.length, π.color s(x, ys[0]'h) = none
  /-- `(F3)` For every `i ≥ 1` (0-indexed), `xy_i` is colored with a color free at some `y_j`
  with `j < i`. -/
  fan_color : ∀ (i : ℕ) (hi : i < ys.length), 1 ≤ i →
    ∃ c : Fin D, π.color s(x, ys[i]'hi) = some c ∧
      ∃ (j : ℕ) (hj : j < i), c ∈ π.freeColors (ys[j]'(Nat.lt_trans hj hi))
  /-- `(F4)` For every `i ≥ 1` (0-indexed), `d(y_i) < D`. -/
  deg_lt : ∀ (i : ℕ) (hi : i < ys.length), 1 ≤ i → G.degree (ys[i]'hi) < D

/-- Condition `(A1)` of `main.tex:488`: some fan vertex shares a free color with `x`. -/
@[expose] def HasA1 (π : PartialEdgeColoring G D) (x : V) (ys : List V) : Prop :=
  ∃ y ∈ ys, (π.freeColors y ∩ π.freeColors x).Nonempty

/-- Condition `(A2)` of `main.tex:489`: two distinct fan vertices share a free color. -/
@[expose] def HasA2 (π : PartialEdgeColoring G D) (ys : List V) : Prop :=
  ∃ (i j : ℕ) (hi : i < ys.length) (hj : j < ys.length),
    i ≠ j ∧ (π.freeColors (ys[i]'hi) ∩ π.freeColors (ys[j]'hj)).Nonempty

/-- A fan is active when `(A1)` or `(A2)` holds (`main.tex:486-490`). -/
@[expose] def IsActiveFan (π : PartialEdgeColoring G D) (x : V) (ys : List V) : Prop :=
  HasA1 G π x ys ∨ HasA2 G π ys

/-- A fan is minimal active when it is an active fan and removing its last vertex yields a
non-active fan (`main.tex:491`). -/
@[expose] def IsMinimalActiveFan (π : PartialEdgeColoring G D) (x : V) (ys : List V) : Prop :=
  IsFan G π x ys ∧ IsActiveFan G π x ys ∧ (1 < ys.length → ¬ IsActiveFan G π x ys.dropLast)

/-- Any nonempty prefix `ys.take (m + 1)` of a fan is a fan. -/
theorem IsFan.take {π : PartialEdgeColoring G D} {x : V} {ys : List V} (hF : IsFan G π x ys)
    {m : ℕ} (hm : m < ys.length) : IsFan G π x (ys.take (m + 1)) where
  nonempty := by
    intro h
    have hlen := congrArg List.length h
    simp only [List.length_take, List.length_nil] at hlen
    omega
  nodup := hF.nodup.take
  adj y hy := hF.adj y (List.mem_of_mem_take hy)
  first_uncolored h := by
    rw [List.getElem_take]
    exact hF.first_uncolored (by omega)
  fan_color i hi hi1 := by
    have hil : i < ys.length := by
      have := List.length_take_le (m + 1) ys; omega
    obtain ⟨c, hcol, j, hj, hfree⟩ := hF.fan_color i hil hi1
    refine ⟨c, ?_, j, hj, ?_⟩
    · rw [List.getElem_take]; exact hcol
    · rw [List.getElem_take]; exact hfree
  deg_lt i hi hi1 := by
    have hil : i < ys.length := by
      have := List.length_take_le (m + 1) ys; omega
    rw [List.getElem_take]
    exact hF.deg_lt i hil hi1

/-- A singleton `[y₁]` is a fan whenever `xy₁` is an uncolored edge of `G`. -/
theorem isFan_singleton {π : PartialEdgeColoring G D} {x y₁ : V} (hadj : G.Adj x y₁)
    (hnone : π.color s(x, y₁) = none) : IsFan G π x [y₁] where
  nonempty := List.cons_ne_nil _ _
  nodup := List.nodup_singleton y₁
  adj y hy := by simp only [List.mem_singleton] at hy; exact hy ▸ hadj
  first_uncolored _ := hnone
  fan_color i hi hi1 := by simp at hi; omega
  deg_lt i hi hi1 := by simp at hi; omega

/-- **Algorithm 1** (`alg:rotate`, `main.tex:452-468`), backward loop from index `i` down to `0`
(0-indexed, corresponding to `i = k, ..., 1` in 1-based indexing). -/
noncomputable def rotateFanAux [DecidableEq V] (π : PartialEdgeColoring G D) (x : V) (ys : List V) :
    (i : ℕ) → (hi : i < ys.length) → (c : Fin D) →
    (hF : IsFan G π x (ys.take (i + 1))) →
    (hcx : c ∈ π.freeColors x) →
    (hcj : ∃ (j : ℕ) (hj : j ≤ i), c ∈ π.freeColors (ys[j]'(Nat.lt_of_le_of_lt hj hi))) →
    TimeM ℕ (PartialEdgeColoring G D)
  | 0, hi, c, hF, hcx, hcj => do
    TimeM.tick 3
    have hcy0 : c ∈ π.freeColors (ys[0]'hi) := by
      obtain ⟨j, hj, hmem⟩ := hcj
      have hj0 : j = 0 := by omega
      subst hj0
      exact hmem
    have hadj0 : G.Adj x (ys[0]'hi) := by
      have h0 : 0 < (ys.take 1).length := by simp [Nat.min_eq_left hi]
      have hmem : ys[0]'hi ∈ ys.take 1 := by
        rw [← List.getElem_take (h := h0)]
        exact List.getElem_mem h0
      exact hF.adj _ hmem
    pure (π.setColor hadj0 c hcx hcy0)
  | i + 1, hi, c, hF, hcx, hcj => do
    let _ : Decidable (c ∈ π.freeColors (ys[i + 1]'hi)) := Classical.propDecidable _
    TimeM.tick 1
    if hcy : c ∈ π.freeColors (ys[i + 1]'hi) then
      TimeM.tick 2
      have hi_take : i + 1 < (ys.take (i + 2)).length := by
        rw [List.length_take]; omega
      have hget : (ys.take (i + 2))[i + 1]'hi_take = ys[i + 1]'hi := List.getElem_take
      have hadj_i : G.Adj x (ys[i + 1]'hi) := by
        rw [← hget]; exact hF.adj _ (List.getElem_mem hi_take)
      have hfc := hF.fan_color (i + 1) hi_take (by omega)
      let c' : Fin D := hfc.choose
      have hc'_spec : π.color s(x, ys[i + 1]'hi) = some c' ∧
          ∃ (j : ℕ) (hj : j < i + 1),
            c' ∈ π.freeColors ((ys.take (i + 2))[j]'(Nat.lt_trans hj hi_take)) :=
        hget ▸ hfc.choose_spec
      let π₁ := π.setColor hadj_i c hcx hcy
      have hcx₁ : c' ∈ π₁.freeColors x :=
        π.old_mem_freeColors_setColor_left hadj_i hc'_spec.1 c hcx hcy
      have hys_ne : ∀ (j : ℕ) (hj : j ≤ i), ys[j]'(by omega) ≠ ys[i + 1]'hi := by
        intro j hj heq
        have hj_take : j < (ys.take (i + 2)).length := by rw [List.length_take]; omega
        have hinj := List.nodup_iff_injective_getElem.mp hF.nodup
        have h1 : (ys.take (i + 2))[j]'hj_take = (ys.take (i + 2))[i + 1]'hi_take := by
          simp only [List.getElem_take]; exact heq
        have h2 := hinj (a₁ := ⟨j, hj_take⟩) (a₂ := ⟨i + 1, hi_take⟩) h1
        simp only [Fin.mk.injEq] at h2
        omega
      have hfree_eq : ∀ (j : ℕ) (hj : j ≤ i),
          π₁.freeColors (ys[j]'(by omega)) = π.freeColors (ys[j]'(by omega)) := by
        intro j hj
        have hne_x : ys[j]'(by omega) ≠ x := by
          have hj_take : j < (ys.take (i + 2)).length := by rw [List.length_take]; omega
          have hadj_j : G.Adj x (ys[j]'(by omega)) := by
            rw [← List.getElem_take (h := hj_take)]
            exact hF.adj _ (List.getElem_mem hj_take)
          exact (G.ne_of_adj hadj_j).symm
        exact PartialEdgeColoring.freeColors_eq_of_usedColors_eq
          (π.usedColors_setColor_of_ne hadj_i c hcx hcy hne_x (hys_ne j hj))
      have hcolor_eq : ∀ (j : ℕ) (hj : j ≤ i),
          π₁.color s(x, ys[j]'(by omega)) = π.color s(x, ys[j]'(by omega)) := by
        intro j hj
        have hne_e : s(x, ys[j]'(by omega)) ≠ s(x, ys[i + 1]'hi) := by
          intro h
          rw [Sym2.eq_iff] at h
          rcases h with ⟨_, h2⟩ | ⟨h1, _⟩
          · exact hys_ne j hj h2
          · exact G.loopless.irrefl _ (h1 ▸ hadj_i)
        simp [π₁, PartialEdgeColoring.setColor_apply, hne_e]
      have hF₁ : IsFan G π₁ x (ys.take (i + 1)) := by
        have htake_eq : ys.take (i + 1) = (ys.take (i + 2)).take (i + 1) := by
          rw [List.take_take, Nat.min_eq_left (by omega)]
        have hF_pre : IsFan G π x (ys.take (i + 1)) := by
          rw [htake_eq]
          exact hF.take G (by rw [List.length_take]; omega)
        refine ⟨hF_pre.nonempty, hF_pre.nodup, hF_pre.adj, ?_, ?_, hF_pre.deg_lt⟩
        · intro h0
          rw [List.getElem_take, hcolor_eq 0 (Nat.zero_le i)]
          simpa [List.getElem_take] using hF_pre.first_uncolored h0
        · intro r hr hr1
          have hr_le : r ≤ i := by
            rw [List.length_take] at hr; omega
          obtain ⟨col, hcol, j, hj, hfr⟩ := hF_pre.fan_color r hr hr1
          refine ⟨col, ?_, j, hj, ?_⟩
          · rw [List.getElem_take, hcolor_eq r hr_le]
            simpa [List.getElem_take] using hcol
          · rw [List.getElem_take, hfree_eq j (by omega)]
            simpa [List.getElem_take] using hfr
      have hcj₁ : ∃ (j : ℕ) (hj : j ≤ i),
          c' ∈ π₁.freeColors (ys[j]'(Nat.lt_of_le_of_lt hj (by omega))) := by
        obtain ⟨j, hj, hfr⟩ := hc'_spec.2
        refine ⟨j, by omega, ?_⟩
        rw [hfree_eq j (by omega)]
        simpa [List.getElem_take] using hfr
      rotateFanAux π₁ x ys i (by omega) c' hF₁ hcx₁ hcj₁
    else
      have htake_eq : ys.take (i + 1) = (ys.take (i + 2)).take (i + 1) := by
        rw [List.take_take, Nat.min_eq_left (by omega)]
      have hF' : IsFan G π x (ys.take (i + 1)) := by
        rw [htake_eq]
        exact hF.take G (by rw [List.length_take]; omega)
      have hcj' : ∃ (j : ℕ) (hj : j ≤ i),
          c ∈ π.freeColors (ys[j]'(Nat.lt_of_le_of_lt hj (by omega))) := by
        obtain ⟨j, hj, hfr⟩ := hcj
        have hne : j ≠ i + 1 := by
          rintro rfl; exact hcy hfr
        exact ⟨j, by omega, hfr⟩
      rotateFanAux π x ys i (by omega) c hF' hcx hcj'

/-- **Algorithm 1** (`alg:rotate`, `main.tex:452-468`): rotate a fan `F = (x, y₁, ..., y_k)`
starting from a color `c ∈ freeColors x ∩ freeColors y_k`. -/
noncomputable def rotateFanM [DecidableEq V] (π : PartialEdgeColoring G D) (x : V) (ys : List V)
    (c : Fin D) (hF : IsFan G π x ys) (hcx : c ∈ π.freeColors x)
    (hcyk : c ∈ π.freeColors (ys.getLast hF.nonempty)) : TimeM ℕ (PartialEdgeColoring G D) :=
  have hpos : 0 < ys.length := List.length_pos_of_ne_nil hF.nonempty
  have htake : ys.take (ys.length - 1 + 1) = ys := by
    rw [show ys.length - 1 + 1 = ys.length by omega, List.take_length]
  rotateFanAux G π x ys (ys.length - 1) (by omega) c (htake.symm ▸ hF) hcx
    ⟨ys.length - 1, le_rfl, by rwa [List.getLast_eq_getElem] at hcyk⟩

/-- Combined specification for `rotateFanAux`: time `≤ 3 * (i + 1)`, exact `coloredEdges`,
only edges incident to `x` change, and only vertices in `N[x]` can have `usedColors` changed. -/
private theorem rotateFanAux_spec [DecidableEq V] (x : V) (ys : List V) :
    ∀ (i : ℕ) (hi : i < ys.length) (π : PartialEdgeColoring G D) (c : Fin D)
      (hF : IsFan G π x (ys.take (i + 1))) (hcx : c ∈ π.freeColors x)
      (hcj : ∃ (j : ℕ) (hj : j ≤ i), c ∈ π.freeColors (ys[j]'(Nat.lt_of_le_of_lt hj hi))),
      let res := rotateFanAux G π x ys i hi c hF hcx hcj
      res.ret.coloredEdges = insert s(x, ys[0]'(by omega)) π.coloredEdges ∧
      (∀ e : Sym2 V, x ∉ e → res.ret.color e = π.color e) ∧
      (∀ v : V, v ≠ x → ¬ G.Adj x v → res.ret.usedColors v = π.usedColors v) ∧
      res.time ≤ 3 * (i + 1)
  | 0, hi, π, c, hF, hcx, hcj => by
    simp only [rotateFanAux, TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
      TimeM.time_pure, add_zero]
    refine ⟨PartialEdgeColoring.coloredEdges_setColor _ _ _ _ _, ?_, ?_, by omega⟩
    · intro e hxe
      have hne : e ≠ s(x, ys[0]'hi) := fun h ↦ hxe (h ▸ Sym2.mem_mk_left _ _)
      simp [PartialEdgeColoring.setColor_apply, hne]
    · intro v hvx hna
      have hvy : v ≠ ys[0]'hi := by
        rintro rfl
        have h0 : 0 < (ys.take 1).length := by simp [Nat.min_eq_left hi]
        have hmem : ys[0]'hi ∈ ys.take 1 := by
          rw [← List.getElem_take (h := h0)]; exact List.getElem_mem h0
        exact hna (hF.adj _ hmem)
      exact π.usedColors_setColor_of_ne _ c hcx _ hvx hvy
  | i + 1, hi, π, c, hF, hcx, hcj => by
    dsimp only
    unfold rotateFanAux
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    split_ifs with hcy
    · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      have hi_take : i + 1 < (ys.take (i + 2)).length := by rw [List.length_take]; omega
      have hget : (ys.take (i + 2))[i + 1]'hi_take = ys[i + 1]'hi := List.getElem_take
      have hsome : (π.color s(x, ys[i + 1]'hi)).isSome := by
        obtain ⟨c', hc', _⟩ := hF.fan_color (i + 1) hi_take (by omega)
        rw [hget] at hc'
        simp [hc']
      have hadj_i : G.Adj x (ys[i + 1]'hi) := by
        rw [← hget]; exact hF.adj _ (List.getElem_mem hi_take)
      have hmem_old : s(x, ys[i + 1]'hi) ∈ π.coloredEdges :=
        π.mem_coloredEdges.mpr ⟨hadj_i, hsome⟩
      have hce_eq : (π.setColor hadj_i c hcx hcy).coloredEdges = π.coloredEdges := by
        rw [PartialEdgeColoring.coloredEdges_setColor, Finset.insert_eq_of_mem hmem_old]
      have hstep : ∀ (c₁ : Fin D) (hF₁ : IsFan G (π.setColor hadj_i c hcx hcy) x (ys.take (i + 1)))
          (hcx₁ : c₁ ∈ (π.setColor hadj_i c hcx hcy).freeColors x)
          (hcj₁ : ∃ (j : ℕ) (hj : j ≤ i),
            c₁ ∈ (π.setColor hadj_i c hcx hcy).freeColors
              (ys[j]'(Nat.lt_of_le_of_lt hj (by omega)))),
          let r := rotateFanAux G (π.setColor hadj_i c hcx hcy) x ys i (by omega) c₁ hF₁ hcx₁ hcj₁
          r.ret.coloredEdges = insert s(x, ys[0]'(by omega)) π.coloredEdges ∧
          (∀ e : Sym2 V, x ∉ e → r.ret.color e = π.color e) ∧
          (∀ v : V, v ≠ x → ¬ G.Adj x v → r.ret.usedColors v = π.usedColors v) ∧
          1 + (2 + r.time) ≤ 3 * (i + 1 + 1) := by
        intro c₁ hF₁ hcx₁ hcj₁
        have ih := rotateFanAux_spec x ys i (by omega) (π.setColor hadj_i c hcx hcy)
          c₁ hF₁ hcx₁ hcj₁
        refine ⟨?_, ?_, ?_, by omega⟩
        · rw [ih.1, hce_eq]
        · intro e hxe
          rw [ih.2.1 e hxe]
          have hne : e ≠ s(x, ys[i + 1]'hi) := fun h ↦ hxe (h ▸ Sym2.mem_mk_left _ _)
          simp [PartialEdgeColoring.setColor_apply, hne]
        · intro v hvx hna
          rw [ih.2.2.1 v hvx hna]
          have hvy : v ≠ ys[i + 1]'hi := fun h ↦ hna (h ▸ hadj_i)
          exact π.usedColors_setColor_of_ne hadj_i c hcx hcy hvx hvy
      exact hstep _ _ _ _
    · have hstep : ∀ (hF' : IsFan G π x (ys.take (i + 1)))
          (hcj' : ∃ (j : ℕ) (hj : j ≤ i),
            c ∈ π.freeColors (ys[j]'(Nat.lt_of_le_of_lt hj (by omega)))),
          let r := rotateFanAux G π x ys i (by omega) c hF' hcx hcj'
          r.ret.coloredEdges = insert s(x, ys[0]'(by omega)) π.coloredEdges ∧
          (∀ e : Sym2 V, x ∉ e → r.ret.color e = π.color e) ∧
          (∀ v : V, v ≠ x → ¬ G.Adj x v → r.ret.usedColors v = π.usedColors v) ∧
          1 + r.time ≤ 3 * (i + 1 + 1) := by
        intro hF' hcj'
        have ih := rotateFanAux_spec x ys i (by omega) π c hF' hcx hcj'
        exact ⟨ih.1, ih.2.1, ih.2.2.1, by omega⟩
      exact hstep _ _

/-- **Lemma on Algorithm 1** (`main.tex:471-473`): rotating a fan `F = (x, y₁, ..., y_k)` with
`c ∈ freeColors x ∩ freeColors y_k` yields a partial `D`-edge-coloring that colors
`π.coloredEdges ∪ {xy₁}`, differs from `π` only on edges incident to `x`, leaves `usedColors`
unchanged outside `N[x]`, and takes at most `3 * k` steps. -/
theorem rotateFanM_spec [DecidableEq V] (π : PartialEdgeColoring G D) (x : V) (ys : List V)
    (c : Fin D) (hF : IsFan G π x ys) (hcx : c ∈ π.freeColors x)
    (hcyk : c ∈ π.freeColors (ys.getLast hF.nonempty)) :
    let res := rotateFanM G π x ys c hF hcx hcyk
    res.ret.coloredEdges =
      insert s(x, ys[0]'(List.length_pos_of_ne_nil hF.nonempty)) π.coloredEdges ∧
    (∀ e : Sym2 V, x ∉ e → res.ret.color e = π.color e) ∧
    (∀ v : V, v ≠ x → ¬ G.Adj x v → res.ret.usedColors v = π.usedColors v) ∧
    res.time ≤ 3 * ys.length := by
  have hpos : 0 < ys.length := List.length_pos_of_ne_nil hF.nonempty
  have htake : ys.take (ys.length - 1 + 1) = ys := by
    rw [show ys.length - 1 + 1 = ys.length by omega, List.take_length]
  have hspec := rotateFanAux_spec G x ys (ys.length - 1) (by omega) π c (htake.symm ▸ hF) hcx
    ⟨ys.length - 1, le_rfl, by rwa [List.getLast_eq_getElem] at hcyk⟩
  simpa [rotateFanM, show ys.length - 1 + 1 = ys.length by omega] using hspec

/-- **Lemma** (`lem:total-free`, `main.tex:495-499`): if a fan `F = (x, y₁, ..., y_k)` is not
active (under `G.maxDegree ≤ D`), then `|⋃_{i=1}^k freeColors y_i| ≥ D - d(y₁) + k`. -/
theorem card_biUnion_freeColors_ge [DecidableEq V] (hD : G.maxDegree ≤ D)
    {π : PartialEdgeColoring G D} {x : V} {ys : List V} (hF : IsFan G π x ys)
    (hnot : ¬ IsActiveFan G π x ys) :
    D - G.degree (ys[0]'(List.length_pos_of_ne_nil hF.nonempty)) + ys.length ≤
      (ys.toFinset.biUnion π.freeColors).card := by
  have hnotA2 : ¬ HasA2 G π ys := fun h ↦ hnot (Or.inr h)
  have hdisj : Set.PairwiseDisjoint (ys.toFinset : Set V) π.freeColors := by
    intro u hu v hv huv
    change Disjoint (π.freeColors u) (π.freeColors v)
    rw [Finset.disjoint_iff_inter_eq_empty]
    by_contra hne
    have hne' : (π.freeColors u ∩ π.freeColors v).Nonempty :=
      Finset.nonempty_iff_ne_empty.mpr hne
    simp only [Finset.mem_coe, List.mem_toFinset, List.mem_iff_getElem] at hu hv
    obtain ⟨i, hi, rfl⟩ := hu
    obtain ⟨j, hj, rfl⟩ := hv
    exact hnotA2 ⟨i, j, hi, hj, fun h ↦ huv (by subst h; rfl), hne'⟩
  rw [Finset.card_biUnion hdisj]
  have hpos : 0 < ys.length := List.length_pos_of_ne_nil hF.nonempty
  set y₀ := ys[0]'hpos
  have hy0_mem : y₀ ∈ ys.toFinset := List.mem_toFinset.mpr (List.getElem_mem hpos)
  rw [← Finset.add_sum_erase _ _ hy0_mem]
  have hy0_free : D - G.degree y₀ + 1 ≤ (π.freeColors y₀).card := by
    have h1 := π.card_usedColors_add_freeColors y₀
    have h2 := π.card_usedColors_add_uncoloredDeg y₀
    have hmem_uncol : x ∈ (G.neighborFinset y₀).filter fun w ↦ π.color s(y₀, w) = none := by
      refine Finset.mem_filter.mpr ⟨(G.mem_neighborFinset y₀ x).mpr
        (hF.adj y₀ (List.getElem_mem hpos)).symm, ?_⟩
      rw [Sym2.eq_swap]
      exact hF.first_uncolored hpos
    have hu1 : 1 ≤ π.uncoloredDeg y₀ := by
      rw [π.uncoloredDeg_eq_card]
      exact Finset.card_pos.mpr ⟨x, hmem_uncol⟩
    have hd_le : G.degree y₀ ≤ D := (G.degree_le_maxDegree y₀).trans hD
    omega
  have hrest_ge : ys.length - 1 ≤ ∑ y ∈ ys.toFinset.erase y₀, (π.freeColors y).card := by
    have hterm : ∀ y ∈ ys.toFinset.erase y₀, 1 ≤ (π.freeColors y).card := by
      intro y hy
      rw [Finset.mem_erase, List.mem_toFinset, List.mem_iff_getElem] at hy
      obtain ⟨hne, i, hi, rfl⟩ := hy
      have hi1 : 1 ≤ i := by
        by_contra h0
        have hiz : i = 0 := by omega
        subst hiz; exact hne rfl
      have hdeg : G.degree (ys[i]'hi) < D := hF.deg_lt i hi hi1
      have h1 := π.card_usedColors_add_freeColors (ys[i]'hi)
      have h2 := π.card_usedColors_le_degree (ys[i]'hi)
      omega
    calc ys.length - 1
        = (ys.toFinset.erase y₀).card := by
          rw [Finset.card_erase_of_mem hy0_mem, List.toFinset_card_of_nodup hF.nodup]
      _ = ∑ _y ∈ ys.toFinset.erase y₀, 1 := by simp
      _ ≤ ∑ y ∈ ys.toFinset.erase y₀, (π.freeColors y).card := Finset.sum_le_sum hterm
  omega

/-- **Lemma** (`lem:extend`, `main.tex:508-512`): if `xy₁` is `(D, x)`-weak and
`F = (x, y₁, ..., y_k)` is a non-active fan (under `G.maxDegree ≤ D`), then `F` extends to a
fan `F' = (x, y₁, ..., y_k, y_{k+1})`. -/
theorem exists_extend_fan (hD : G.maxDegree ≤ D) {π : PartialEdgeColoring G D} {x : V}
    {ys : List V} (hF : IsFan G π x ys)
    (hweak : IsWeakAt G D x (ys[0]'(List.length_pos_of_ne_nil hF.nonempty)))
    (hnot : ¬ IsActiveFan G π x ys) :
    ∃ yNext : V, IsFan G π x (ys ++ [yNext]) := by
  classical
  have hpos : 0 < ys.length := List.length_pos_of_ne_nil hF.nonempty
  set y₀ := ys[0]'hpos
  set U : Finset (Fin D) := ys.toFinset.biUnion π.freeColors
  have hU_card : D - G.degree y₀ + ys.length ≤ U.card :=
    card_biUnion_freeColors_ge G hD hF hnot
  have hU_used : ∀ c ∈ U, c ∈ π.usedColors x := by
    intro c hc
    rw [Finset.mem_biUnion] at hc
    obtain ⟨y, hy, hcy⟩ := hc
    by_contra hfree
    exact hnot (Or.inl ⟨y, List.mem_toFinset.mp hy,
      ⟨c, Finset.mem_inter.mpr ⟨hcy, π.mem_freeColors.mpr hfree⟩⟩⟩)
  let Z : Finset V := (G.neighborFinset x).filter fun z ↦
    ∃ c ∈ U, π.color s(x, z) = some c
  have hZ_card : Z.card = U.card := by
    symm
    refine Finset.card_bij (fun c hc ↦ ((π.mem_usedColors.mp (hU_used c hc)).choose))
      ?_ ?_ ?_
    · intro c hc
      have hspec := (π.mem_usedColors.mp (hU_used c hc)).choose_spec
      exact Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x _).mpr hspec.1, ⟨c, hc, hspec.2⟩⟩
    · intro c₁ hc₁ c₂ hc₂ heq
      have h1 := (π.mem_usedColors.mp (hU_used c₁ hc₁)).choose_spec.2
      have h2 := (π.mem_usedColors.mp (hU_used c₂ hc₂)).choose_spec.2
      rw [heq] at h1
      exact Option.some.inj (h1.symm.trans h2)
    · intro z hz
      simp only [Z, Finset.mem_filter, G.mem_neighborFinset] at hz
      obtain ⟨_, c, hc, hcol⟩ := hz
      refine ⟨c, hc, ?_⟩
      have hspec := (π.mem_usedColors.mp (hU_used c hc)).choose_spec
      exact π.eq_of_color_eq hspec.2 hcol
  have hy0_notMem_Z : y₀ ∉ Z := by
    intro hy0Z
    simp only [Z, Finset.mem_filter] at hy0Z
    obtain ⟨_, c, _, hcol⟩ := hy0Z
    rw [hF.first_uncolored hpos] at hcol
    cases hcol
  let Z_lt : Finset V := Z.filter fun z ↦ G.degree z < D
  let Z_eq : Finset V := Z.filter fun z ↦ G.degree z = D
  have hZ_split : Z_lt.card + Z_eq.card = Z.card := by
    have hpart := Finset.card_filter_add_card_filter_not (s := Z)
      (p := fun z ↦ G.degree z = D)
    rw [add_comm] at hpart
    convert hpart using 2
    congr 1
    ext z
    simp only [Z_lt, Finset.mem_filter]
    constructor
    · rintro ⟨hz, hlt⟩; exact ⟨hz, Nat.ne_of_lt hlt⟩
    · rintro ⟨hz, hne⟩
      exact ⟨hz, lt_of_le_of_ne ((G.degree_le_maxDegree z).trans hD) hne⟩
  have hZ_eq_le : Z_eq.card ≤ D - G.degree y₀ := by
    have hd_le : G.degree y₀ ≤ D := (G.degree_le_maxDegree y₀).trans hD
    have hsub : Z_eq ⊆ (G.neighborFinset x).filter fun z ↦ G.degree z = D := by
      intro z hz
      simp only [Z_eq, Z, Finset.mem_filter] at hz ⊢
      exact ⟨hz.1.1, hz.2⟩
    by_cases hy0D : G.degree y₀ = D
    · have hsub_erase : Z_eq ⊆ ((G.neighborFinset x).filter fun z ↦ G.degree z = D).erase y₀ := by
        intro z hz
        exact Finset.mem_erase.mpr ⟨fun h ↦ hy0_notMem_Z (h ▸ (Finset.mem_filter.mp hz).1), hsub hz⟩
      have hy0_in : y₀ ∈ (G.neighborFinset x).filter fun z ↦ G.degree z = D :=
        Finset.mem_filter.mpr ⟨(G.mem_neighborFinset x y₀).mpr hweak.1, hy0D⟩
      have hcard := Finset.card_le_card hsub_erase
      rw [Finset.card_erase_of_mem hy0_in] at hcard
      have hwk := hweak.2
      simp only [hy0D, ↓reduceIte, degCount_eq_card_filter] at hwk
      omega
    · have hcard := Finset.card_le_card hsub
      have hwk := hweak.2
      simp only [hy0D, ↓reduceIte, add_zero, degCount_eq_card_filter] at hwk
      omega
  have hZ_lt_ge : ys.length ≤ Z_lt.card := by omega
  have hdiff_pos : 0 < (Z_lt \ ys.toFinset.erase y₀).card := by
    have hcard_erase : (ys.toFinset.erase y₀).card = ys.length - 1 := by
      rw [Finset.card_erase_of_mem (List.mem_toFinset.mpr (List.getElem_mem hpos)),
        List.toFinset_card_of_nodup hF.nodup]
    have hsdiff := Finset.le_card_sdiff (ys.toFinset.erase y₀) Z_lt
    omega
  obtain ⟨yNext, hyNext⟩ := Finset.card_pos.mp hdiff_pos
  rw [Finset.mem_sdiff, Finset.mem_erase] at hyNext
  have hyNext_Z : yNext ∈ Z := (Finset.mem_filter.mp hyNext.1).1
  have hyNext_deg : G.degree yNext < D := (Finset.mem_filter.mp hyNext.1).2
  have hyNext_notMem : yNext ∉ ys := by
    intro hmem
    have hne : yNext ≠ y₀ := fun h ↦ hy0_notMem_Z (h ▸ hyNext_Z)
    exact hyNext.2 ⟨hne, List.mem_toFinset.mpr hmem⟩
  simp only [Z, Finset.mem_filter, G.mem_neighborFinset] at hyNext_Z
  obtain ⟨hadj_next, c, hcU, hcol_next⟩ := hyNext_Z
  refine ⟨yNext, ?_⟩
  refine ⟨List.append_ne_nil_of_right_ne_nil ys (List.cons_ne_nil _ _), ?_, ?_, ?_, ?_, ?_⟩
  · exact List.nodup_append.mpr ⟨hF.nodup, List.nodup_singleton _, fun a ha b hb ↦ by
      simp only [List.mem_singleton] at hb; subst hb; exact fun h ↦ hyNext_notMem (h ▸ ha)⟩
  · intro y hy
    rcases List.mem_append.mp hy with hy1 | hy2
    · exact hF.adj y hy1
    · simp only [List.mem_singleton] at hy2; exact hy2 ▸ hadj_next
  · intro h0
    rw [List.getElem_append_left hpos]
    exact hF.first_uncolored hpos
  · intro i hi hi1
    by_cases hilt : i < ys.length
    · obtain ⟨col, hcol, j, hj, hfr⟩ := hF.fan_color i hilt hi1
      refine ⟨col, ?_, j, hj, ?_⟩
      · rw [List.getElem_append_left hilt]; exact hcol
      · rw [List.getElem_append_left (Nat.lt_trans hj hilt)]; exact hfr
    · have hieq : i = ys.length := by
        simp only [List.length_append, List.length_singleton] at hi; omega
      subst hieq
      rw [Finset.mem_biUnion] at hcU
      obtain ⟨y, hy, hcy⟩ := hcU
      rw [List.mem_toFinset, List.mem_iff_getElem] at hy
      obtain ⟨j, hj, rfl⟩ := hy
      refine ⟨c, ?_, j, hj, ?_⟩
      · rw [List.getElem_append_right le_rfl]; simp [hcol_next]
      · rw [List.getElem_append_left hj]; exact hcy
  · intro i hi hi1
    by_cases hilt : i < ys.length
    · rw [List.getElem_append_left hilt]; exact hF.deg_lt i hilt hi1
    · have hieq : i = ys.length := by
        simp only [List.length_append, List.length_singleton] at hi; omega
      subst hieq
      have hget : (ys ++ [yNext])[ys.length]'(by simp) = yNext := by simp
      rw [hget]
      exact hyNext_deg

end Fans

section FanBuilding

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {D : ℕ}

/-- Result of Lemma (`lem:fan-building-x`, `main.tex:531-534`): a minimal active fan `ys`, the
witness color `witnessColor`, and `isA1 = true` if `(A1)` holds (else `(A2)` holds). -/
@[ext]
structure FanBuildResult (V : Type*) (D : ℕ) where
  /-- The vertices `[y₁, ..., y_k]` of the minimal active fan. -/
  ys : List V
  /-- The witness color making `(A1)` or `(A2)` hold. -/
  witnessColor : Fin D
  /-- `true` if `(A1)` holds (`witnessColor ∈ free(x) ∩ free(y_k)`), `false` if `(A2)` holds. -/
  isA1 : Bool

/-- Activity-checking loop of Lemma (`lem:fan-building-x`, `main.tex:547-548`): inspects each
color `c ∈ free(y_i)` in `1` tick per color, stopping immediately upon witnessing `(A1)` or
`(A2)`, otherwise inserting `c` into bitmap `S` and queue `Q`. -/
def checkActivityLoop (π : PartialEdgeColoring G D) (x : V) (S : Finset (Fin D))
    (Q : List (Fin D)) : List (Fin D) → TimeM ℕ ((Fin D × Bool) ⊕ (Finset (Fin D) × List (Fin D)))
  | [] => pure (Sum.inr (S, Q))
  | c :: cs => do
    TimeM.tick 1
    if c ∈ π.freeColors x then
      pure (Sum.inl (c, true))
    else if c ∈ S then
      pure (Sum.inl (c, false))
    else
      checkActivityLoop π x (insert c S) (Q ++ [c]) cs

/-- Extension loop of Lemma (`lem:fan-building-x`, `main.tex:552-553`): pops colors `c` from
queue `Q` in `1` tick per pop and looks up `M_x[c]` until finding a neighbor `z` of `x` with
`d(z) < D`. -/
noncomputable def extendLoop (π : PartialEdgeColoring G D) (x : V) :
    List (Fin D) → TimeM ℕ (Option (V × List (Fin D)))
  | [] => pure none
  | c :: Q' => do
    TimeM.tick 1
    match π.colorNeighbor x c with
    | none => extendLoop π x Q'
    | some z =>
      if G.degree z < D then
        pure (some (z, Q'))
      else
        extendLoop π x Q'

/-- Fuel-bounded fan-building loop combining `checkActivityLoop` and `extendLoop`
(`main.tex:538-554`). -/
noncomputable def buildFanLoop (π : PartialEdgeColoring G D) (x : V) :
    ℕ → List V → V → Finset (Fin D) → List (Fin D) → TimeM ℕ (Option (FanBuildResult V D))
  | 0, _, _, _, _ => pure none
  | fuel + 1, ys, yLast, S, Q => do
    let act := checkActivityLoop G π x S Q (π.freeColorList yLast)
    TimeM.tick act.time
    match act.ret with
    | Sum.inl (c, isA1) => pure (some ⟨ys, c, isA1⟩)
    | Sum.inr (S', Q') =>
      let extRes ← extendLoop G π x Q'
      match extRes with
      | none => pure none
      | some (yNext, Q'') => buildFanLoop π x fuel (ys ++ [yNext]) yNext S' Q''

/-- **Lemma** (`lem:fan-building-x`, `main.tex:531-534`): given an uncolored `(D, x)`-weak edge
`xy₁`, builds a minimal active fan `F = (x, y₁, ..., y_k)` and its `(A1)`/`(A2)` witness color in
`O(D)` steps (charging `D` ticks for initializing bitmap `S`, plus `1` tick per iteration of the
activity-checking and extension loops). -/
noncomputable def findMinimalActiveFanM (π : PartialEdgeColoring G D) (x y₁ : V) :
    TimeM ℕ (Option (FanBuildResult V D)) := do
  TimeM.tick D
  buildFanLoop G π x (D + 1) [y₁] y₁ ∅ []

private theorem checkActivityLoop_spec (π : PartialEdgeColoring G D) (x : V) :
    ∀ (cs : List (Fin D)) (S : Finset (Fin D)) (Q : List (Fin D)),
      cs.Nodup →
      S ⊆ π.usedColors x →
      Q.Nodup →
      (∀ c ∈ Q, c ∈ S) →
      let res := checkActivityLoop G π x S Q cs
      match res.ret with
      | Sum.inl (c, true) =>
          c ∈ cs ∧ c ∈ π.freeColors x ∧
          res.time + S.card ≤ (π.usedColors x).card + 1
      | Sum.inl (c, false) =>
          c ∈ cs ∧ c ∈ S ∧
          (∀ c' ∈ cs, c' ∉ π.freeColors x → True) ∧
          res.time + S.card ≤ (π.usedColors x).card + 1
      | Sum.inr (S', Q') =>
          (∀ c ∈ cs, c ∈ π.usedColors x ∧ c ∉ S) ∧
          S' = S ∪ cs.toFinset ∧
          S' ⊆ π.usedColors x ∧
          Q' = Q ++ cs ∧
          Q'.Nodup ∧
          res.time = cs.length ∧
          S'.card = S.card + cs.length
  | [], S, Q, _, hS, hQnd, _ => by
    simp [checkActivityLoop, TimeM.ret_pure, TimeM.time_pure, hS, hQnd]
  | c :: cs, S, Q, hnd, hS, hQnd, hQS => by
    rw [List.nodup_cons] at hnd
    unfold checkActivityLoop
    split_ifs with hfx hcS
    · simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
        add_zero]
      have hSle : S.card ≤ (π.usedColors x).card := Finset.card_le_card hS
      exact ⟨List.mem_cons_self, hfx, by omega⟩
    · simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure,
        add_zero]
      have hSle : S.card ≤ (π.usedColors x).card := Finset.card_le_card hS
      exact ⟨List.mem_cons_self, hcS, fun _ _ _ ↦ trivial, by omega⟩
    · simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
      have hc_used : c ∈ π.usedColors x := by
        rw [PartialEdgeColoring.mem_freeColors] at hfx; exact not_not.mp hfx
      have hS1 : insert c S ⊆ π.usedColors x := Finset.insert_subset hc_used hS
      have hQ1_nd : (Q ++ [c]).Nodup := List.nodup_append.mpr
        ⟨hQnd, List.nodup_singleton c, fun a ha b hb ↦ by
          simp only [List.mem_singleton] at hb; subst hb; exact fun h ↦ hcS (h ▸ hQS a ha)⟩
      have hQ1S : ∀ a ∈ Q ++ [c], a ∈ insert c S := by
        intro a ha
        rcases List.mem_append.mp ha with ha1 | ha2
        · exact Finset.mem_insert_of_mem (hQS a ha1)
        · simp only [List.mem_singleton] at ha2; subst ha2; exact Finset.mem_insert_self _ _
      have ih := checkActivityLoop_spec π x cs (insert c S) (Q ++ [c]) hnd.2 hS1 hQ1_nd hQ1S
      dsimp only at ih
      have hcard_ins : (insert c S).card = S.card + 1 := Finset.card_insert_of_notMem hcS
      cases hret : (checkActivityLoop G π x (insert c S) (Q ++ [c]) cs).ret with
      | inl p =>
        rw [hret] at ih
        cases p with
        | mk col isA1 =>
          cases isA1
          · obtain ⟨hmem, hcolS, _, htime⟩ := ih
            have hcolS' : col ∈ S := by
              rw [Finset.mem_insert] at hcolS
              rcases hcolS with rfl | hmem'
              · exact False.elim (hnd.1 hmem)
              · exact hmem'
            exact ⟨List.mem_cons_of_mem _ hmem, hcolS', fun _ _ _ ↦ trivial, by omega⟩
          · obtain ⟨hmem, hcolx, htime⟩ := ih
            exact ⟨List.mem_cons_of_mem _ hmem, hcolx, by omega⟩
      | inr p =>
        rw [hret] at ih
        obtain ⟨hall, hS', hS'sub, hQ', hQ'nd, htime, hScard⟩ := ih
        refine ⟨?_, ?_, hS'sub, ?_, hQ'nd, ?_, ?_⟩
        · intro a ha
          rcases List.mem_cons.mp ha with rfl | ha'
          · exact ⟨hc_used, hcS⟩
          · have ⟨hu, hns⟩ := hall a ha'
            exact ⟨hu, fun h ↦ hns (Finset.mem_insert_of_mem h)⟩
        · rw [hS', List.toFinset_cons]
          ext a; simp only [Finset.mem_union, Finset.mem_insert]; tauto
        · rw [hQ', List.append_assoc]; rfl
        · simp only [List.length_cons]; omega
        · simp only [List.length_cons]; omega

private theorem extendLoop_spec (π : PartialEdgeColoring G D) (x : V) :
    ∀ (Q : List (Fin D)),
      (∀ c ∈ Q, c ∈ π.usedColors x) →
      let res := extendLoop G π x Q
      match res.ret with
      | none =>
          (∀ c ∈ Q, ∀ z, G.Adj x z → π.color s(x, z) = some c → D ≤ G.degree z) ∧
          res.time = Q.length
      | some (z, Q') =>
          ∃ (popped : List (Fin D)) (c : Fin D),
            Q = popped ++ c :: Q' ∧
            G.Adj x z ∧ π.color s(x, z) = some c ∧ G.degree z < D ∧
            (∀ c' ∈ popped, ∀ w, G.Adj x w → π.color s(x, w) = some c' → D ≤ G.degree w) ∧
            res.time = popped.length + 1
  | [], _ => by simp [extendLoop, TimeM.ret_pure, TimeM.time_pure]
  | c :: Q', hQ => by
    unfold extendLoop
    have hc_used : c ∈ π.usedColors x := hQ c List.mem_cons_self
    obtain ⟨z, hxz, hcol⟩ := π.mem_usedColors.mp hc_used
    have hcn : π.colorNeighbor x c = some z := π.colorNeighbor_eq_some_iff.mpr ⟨hxz, hcol⟩
    simp only [hcn, TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    split_ifs with hdeg
    · simp only [TimeM.ret_pure, TimeM.time_pure, add_zero]
      exact ⟨[], c, rfl, hxz, hcol, hdeg, fun _ h ↦ False.elim (List.not_mem_nil h), rfl⟩
    · have ih := extendLoop_spec π x Q' (fun a ha ↦ hQ a (List.mem_cons_of_mem _ ha))
      dsimp only at ih
      cases hret : (extendLoop G π x Q').ret with
      | none =>
        rw [hret] at ih
        refine ⟨fun a ha w hxw hcolw ↦ ?_, by simp only [List.length_cons]; omega⟩
        rcases List.mem_cons.mp ha with rfl | ha'
        · have hwz : w = z := π.eq_of_color_eq hcolw hcol
          subst hwz; omega
        · exact ih.1 a ha' w hxw hcolw
      | some p =>
        rw [hret] at ih
        obtain ⟨z', Q''⟩ := p
        obtain ⟨popped, c', hQ'eq, hxz', hcol', hdeg', hpop, htime⟩ := ih
        refine ⟨c :: popped, c', by simp [hQ'eq], hxz', hcol', hdeg', ?_, by
          simp only [List.length_cons]; omega⟩
        intro a ha w hxw hcolw
        rcases List.mem_cons.mp ha with rfl | ha'
        · have hwz : w = z := π.eq_of_color_eq hcolw hcol
          subst hwz; omega
        · exact hpop a ha' w hxw hcolw

private theorem buildFanLoop_spec [DecidableEq V] (hD : G.maxDegree ≤ D)
    {π : PartialEdgeColoring G D} {x y₁ : V} (hweak : IsWeakAt G D x y₁) :
    ∀ (fuel : ℕ) (ys : List V) (yLast : V) (S : Finset (Fin D)) (Q : List (Fin D))
      (popped : Finset (Fin D)) (hne : ys ≠ []),
      ys.getLast hne = yLast →
      ys[0]'(List.length_pos_of_ne_nil hne) = y₁ →
      IsFan G π x ys →
      (1 < ys.length → ¬ IsActiveFan G π x ys.dropLast) →
      S = (ys.dropLast).toFinset.biUnion π.freeColors →
      S ⊆ π.usedColors x →
      Q.Nodup →
      Disjoint popped Q.toFinset →
      S = popped ∪ Q.toFinset →
      (∀ c ∈ popped, ∀ z, G.Adj x z → π.color s(x, z) = some c →
        G.degree z = D ∨ z ∈ ys) →
      (∀ c ∈ Q, ∀ z ∈ ys, π.color s(x, z) ≠ some c) →
      (π.usedColors x).card + 1 ≤ popped.card + fuel →
      ∃ res : FanBuildResult V D,
        (buildFanLoop G π x fuel ys yLast S Q).ret = some res ∧
        ∃ hne' : res.ys ≠ [],
          res.ys[0]'(List.length_pos_of_ne_nil hne') = y₁ ∧
          IsMinimalActiveFan G π x res.ys ∧
          (res.isA1 = true →
            res.witnessColor ∈ π.freeColors (res.ys.getLast hne') ∧
            res.witnessColor ∈ π.freeColors x) ∧
          (res.isA1 = false →
            ∃ (i : ℕ) (hi : i + 1 < res.ys.length),
              res.witnessColor ∈ π.freeColors (res.ys[i]'(by omega)) ∧
              res.witnessColor ∈ π.freeColors (res.ys.getLast hne')) ∧
          (buildFanLoop G π x fuel ys yLast S Q).time + S.card + popped.card ≤
            2 * (π.usedColors x).card + 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro ys yLast S Q popped _ _ _ _ _ _ hSsub _ _ hSpop _ _ hfuel
    have hpop_le : popped.card ≤ (π.usedColors x).card := by
      have : popped ⊆ π.usedColors x := (hSpop ▸ Finset.subset_union_left).trans hSsub
      exact Finset.card_le_card this
    omega
  | succ fuel ih =>
    intro ys yLast S Q popped hne hlast hy0 hF hdrop hS hSsub hQnd hdisj hSpop hpop_spec
      hQ_not_ys hfuel
    have hQS : ∀ c ∈ Q, c ∈ S := fun c hc ↦ by
      rw [hSpop]; exact Finset.mem_union_right _ (List.mem_toFinset.mpr hc)
    have hact := checkActivityLoop_spec G π x (π.freeColorList yLast) S Q
      (π.nodup_freeColorList yLast) hSsub hQnd hQS
    dsimp only at hact
    unfold buildFanLoop
    simp only [TimeM.ret_bind, TimeM.time_bind, TimeM.time_tick]
    have hyLast_mem_ys : yLast ∈ ys := hlast ▸ List.getLast_mem hne
    have hys_drop_append : ys.dropLast ++ [yLast] = ys := by
      rw [← hlast]; exact List.dropLast_append_getLast hne
    cases hret : (checkActivityLoop G π x S Q (π.freeColorList yLast)).ret with
    | inl p =>
      rw [hret] at hact
      cases p with
      | mk col isA1 =>
        simp only [TimeM.ret_pure, TimeM.time_pure, add_zero]
        have hpop_le : popped.card ≤ (π.usedColors x).card :=
          Finset.card_le_card ((hSpop ▸ Finset.subset_union_left).trans hSsub)
        cases isA1
        · -- `(A2)` triggered
          obtain ⟨hmem_list, hcolS, _, htime⟩ := hact
          have hcol_last : col ∈ π.freeColors yLast := (π.mem_freeColorList).mp hmem_list
          rw [hS, Finset.mem_biUnion] at hcolS
          obtain ⟨yi, hyi_mem, hcol_yi⟩ := hcolS
          rw [List.mem_toFinset, List.mem_iff_getElem] at hyi_mem
          obtain ⟨i, hi_drop, rfl⟩ := hyi_mem
          have hi1 : i + 1 < ys.length := by rw [List.length_dropLast] at hi_drop; omega
          have hget_drop : ys.dropLast[i]'hi_drop = ys[i]'(by omega) :=
            List.getElem_dropLast hi_drop
          rw [hget_drop] at hcol_yi
          have hA2 : HasA2 G π ys :=
            ⟨i, ys.length - 1, by omega, by omega, by omega,
              ⟨col, Finset.mem_inter.mpr ⟨hcol_yi, by rwa [← List.getLast_eq_getElem, hlast]⟩⟩⟩
          refine ⟨⟨ys, col, false⟩, rfl, ⟨hne, hy0, ⟨hF, Or.inr hA2, hdrop⟩,
            (fun h ↦ by cases h), fun _ ↦ ⟨i, hi1, hcol_yi, by rwa [hlast]⟩, by omega⟩⟩
        · -- `(A1)` triggered
          obtain ⟨hmem_list, hcolx, htime⟩ := hact
          have hcol_last : col ∈ π.freeColors yLast := (π.mem_freeColorList).mp hmem_list
          have hA1 : HasA1 G π x ys :=
            ⟨yLast, hyLast_mem_ys, ⟨col, Finset.mem_inter.mpr ⟨hcol_last, hcolx⟩⟩⟩
          refine ⟨⟨ys, col, true⟩, rfl, ⟨hne, hy0, ⟨hF, Or.inl hA1, hdrop⟩,
            fun _ ↦ ⟨by rwa [hlast], hcolx⟩, (fun h ↦ by cases h), by omega⟩⟩
    | inr p =>
      rw [hret] at hact
      obtain ⟨S', Q'⟩ := p
      obtain ⟨hall, hS'eq, hS'sub, hQ'eq, hQ'nd, htime_act, hS'card⟩ := hact
      -- `ys` is NOT active!
      have hnot_active : ¬ IsActiveFan G π x ys := by
        rintro (hA1 | hA2)
        · obtain ⟨y, hy, ⟨c, hc⟩⟩ := hA1
          rw [Finset.mem_inter] at hc
          rw [← hys_drop_append, List.mem_append, List.mem_singleton] at hy
          rcases hy with hy_drop | hy_eq
          · have hcS : c ∈ S := by
              rw [hS, Finset.mem_biUnion]
              exact ⟨y, List.mem_toFinset.mpr hy_drop, hc.1⟩
            exact (π.mem_freeColors.mp hc.2) (hSsub hcS)
          · rw [hy_eq] at hc
            have hcmem : c ∈ π.freeColorList yLast := (π.mem_freeColorList).mpr hc.1
            exact (π.mem_freeColors.mp hc.2) (hall c hcmem).1
        · obtain ⟨i, j, hi, hj, hne_ij, ⟨c, hc⟩⟩ := hA2
          rw [Finset.mem_inter] at hc
          by_cases hil : i = ys.length - 1
          · have hj_lt : j < ys.dropLast.length := by rw [List.length_dropLast]; omega
            have hcS : c ∈ S := by
              rw [hS, Finset.mem_biUnion]
              refine ⟨ys.dropLast[j]'hj_lt, List.mem_toFinset.mpr (List.getElem_mem hj_lt), ?_⟩
              rw [List.getElem_dropLast]; exact hc.2
            have hclast : c ∈ π.freeColorList yLast := by
              rw [π.mem_freeColorList, ← hlast, List.getLast_eq_getElem]
              have heq : ys[ys.length - 1]'(by omega) = ys[i]'hi := by congr 1; exact hil.symm
              rw [heq]; exact hc.1
            exact (hall c hclast).2 hcS
          · by_cases hjl : j = ys.length - 1
            · have hi_lt : i < ys.dropLast.length := by rw [List.length_dropLast]; omega
              have hcS : c ∈ S := by
                rw [hS, Finset.mem_biUnion]
                refine ⟨ys.dropLast[i]'hi_lt, List.mem_toFinset.mpr (List.getElem_mem hi_lt), ?_⟩
                rw [List.getElem_dropLast]; exact hc.1
              have hclast : c ∈ π.freeColorList yLast := by
                rw [π.mem_freeColorList, ← hlast, List.getLast_eq_getElem]
                have heq : ys[ys.length - 1]'(by omega) = ys[j]'hj := by congr 1; exact hjl.symm
                rw [heq]; exact hc.2
              exact (hall c hclast).2 hcS
            · have hlen2 : 1 < ys.length := by omega
              have hi_lt : i < ys.dropLast.length := by rw [List.length_dropLast]; omega
              have hj_lt : j < ys.dropLast.length := by rw [List.length_dropLast]; omega
              exact hdrop hlen2 (Or.inr ⟨i, j, hi_lt, hj_lt, hne_ij,
                ⟨c, Finset.mem_inter.mpr ⟨by rw [List.getElem_dropLast hi_lt]; exact hc.1,
                  by rw [List.getElem_dropLast hj_lt]; exact hc.2⟩⟩⟩)
      have hS'_biUnion : S' = ys.toFinset.biUnion π.freeColors := by
        have hys_toFinset : ys.toFinset = insert yLast ys.dropLast.toFinset := by
          rw [← hys_drop_append, List.toFinset_append]
          ext v; simp
        rw [hS'eq, hS, hys_toFinset, Finset.biUnion_insert, Finset.union_comm]
        congr 1
        ext c; simp [π.mem_freeColorList]
      have hQ'_used : ∀ c ∈ Q', c ∈ π.usedColors x := by
        intro c hc
        rw [hQ'eq, List.mem_append] at hc
        rcases hc with hc1 | hc2
        · exact hSsub (hQS c hc1)
        · exact (hall c hc2).1
      have hQ'_disj_pop : Disjoint popped Q'.toFinset := by
        rw [Finset.disjoint_left]
        intro c hcp hcQ'
        rw [List.mem_toFinset, hQ'eq, List.mem_append] at hcQ'
        rcases hcQ' with hc1 | hc2
        · exact Finset.disjoint_left.mp hdisj hcp (List.mem_toFinset.mpr hc1)
        · exact (hall c hc2).2 (hSpop ▸ Finset.mem_union_left _ hcp)
      have hS'_split : S' = popped ∪ Q'.toFinset := by
        rw [hS'eq, hSpop, hQ'eq, List.toFinset_append, Finset.union_assoc]
      have hext := extendLoop_spec G π x Q' hQ'_used
      dsimp only at hext
      simp only [TimeM.ret_bind, TimeM.time_bind]
      cases hext_ret : (extendLoop G π x Q').ret with
      | none =>
        -- Contradiction with Lemma `exists_extend_fan`!
        rw [hext_ret] at hext
        obtain ⟨yNext, hFnext⟩ := exists_extend_fan G hD hF (hy0.symm ▸ hweak) hnot_active
        have hidx : ys.length < (ys ++ [yNext]).length := by simp
        obtain ⟨c, hcol, j, hj, hfr⟩ := hFnext.fan_color ys.length hidx
          (List.length_pos_of_ne_nil hne)
        rw [List.getElem_append_right le_rfl] at hcol
        simp only [Nat.sub_self, List.getElem_cons_zero] at hcol
        rw [List.getElem_append_left hj] at hfr
        have hcS' : c ∈ S' := by
          rw [hS'_biUnion, Finset.mem_biUnion]
          exact ⟨ys[j]'hj, List.mem_toFinset.mpr (List.getElem_mem hj), hfr⟩
        have hyNext_deg : G.degree yNext < D := by
          have h1 := hFnext.deg_lt ys.length hidx (List.length_pos_of_ne_nil hne)
          have hget : (ys ++ [yNext])[ys.length]'hidx = yNext := by simp
          rwa [hget] at h1
        have hyNext_adj : G.Adj x yNext := hFnext.adj yNext (by simp)
        have hyNext_not_ys : yNext ∉ ys := by
          have hnd := List.nodup_append.mp hFnext.nodup
          intro hm; exact hnd.2.2 yNext hm yNext (List.mem_singleton.mpr rfl) rfl
        rw [hS'_split, Finset.mem_union, List.mem_toFinset] at hcS'
        rcases hcS' with hcp | hcQ'
        · rcases hpop_spec c hcp yNext hyNext_adj hcol with hdeg_eq | hmem_ys
          · omega
          · exact False.elim (hyNext_not_ys hmem_ys)
        · have hge := hext.1 c hcQ' yNext hyNext_adj hcol
          omega
      | some p =>
        rw [hext_ret] at hext
        obtain ⟨yNext, Q''⟩ := p
        obtain ⟨popList, cNext, hQ'split, hadj_next, hcol_next, hdeg_next, hpopList, htime_ext⟩ :=
          hext
        -- Show `yNext ∉ ys` and `ys ++ [yNext]` is a valid fan!
        have hcNext_in_Q' : cNext ∈ Q' := by rw [hQ'split]; simp
        have hcNext_not_ys : ∀ z ∈ ys, π.color s(x, z) ≠ some cNext := by
          intro z hz hcolz
          rw [hQ'eq, List.mem_append] at hcNext_in_Q'
          rcases hcNext_in_Q' with hc1 | hc2
          · exact hQ_not_ys cNext hc1 z hz hcolz
          · -- `cNext ∈ freeColorList yLast` means `cNext ∉ S`, contradicting `z ∈ ys`!
            rw [← hys_drop_append, List.mem_append, List.mem_singleton] at hz
            -- If `z = y₁`, `s(x, y₁)` is uncolored; otherwise `z = ys[r]` (`r ≥ 1`), so `π(x z) ∈
            -- free(ys[j])` for `j < r ≤ ys.length - 1`, hence `cNext ∈ S`!
            rw [List.mem_iff_getElem] at hz
            rcases hz with ⟨r, hr, rfl⟩ | hz_eq
            · by_cases hr0 : r = 0
              · subst hr0
                have h0 : 0 < ys.length := List.length_pos_of_ne_nil hne
                rw [List.getElem_dropLast] at hcolz
                rw [hF.first_uncolored h0] at hcolz
                cases hcolz
              · have hr_lt : r < ys.length := by rw [List.length_dropLast] at hr; omega
                rw [List.getElem_dropLast] at hcolz
                obtain ⟨col, hcol', j, hj, hfr⟩ := hF.fan_color r hr_lt (by omega)
                rw [hcolz] at hcol'
                cases Option.some.inj hcol'
                have hj_drop : j < ys.dropLast.length := by rw [List.length_dropLast]; omega
                have hcS : cNext ∈ S := by
                  rw [hS, Finset.mem_biUnion]
                  exact ⟨ys.dropLast[j]'hj_drop, List.mem_toFinset.mpr (List.getElem_mem hj_drop),
                    by rwa [List.getElem_dropLast]⟩
                exact (hall cNext hc2).2 hcS
            · -- `z = yLast = ys[ys.length - 1]`
              rw [hz_eq] at hcolz
              have hlen_pos : 0 < ys.length := List.length_pos_of_ne_nil hne
              by_cases hlen1 : ys.length = 1
              · have hyl : yLast = ys[0]'(by omega) := by
                  rw [← hlast, List.getLast_eq_getElem]; congr 1; omega
                rw [hyl, hF.first_uncolored (by omega)] at hcolz
                cases hcolz
              · obtain ⟨col, hcol', j, hj, hfr⟩ :=
                  hF.fan_color (ys.length - 1) (by omega) (by omega)
                have hyl : ys[ys.length - 1]'(by omega) = yLast := by
                  rw [← hlast, List.getLast_eq_getElem]
                rw [hyl, hcolz] at hcol'
                cases Option.some.inj hcol'
                have hj_drop : j < ys.dropLast.length := by rw [List.length_dropLast]; omega
                have hcS : cNext ∈ S := by
                  rw [hS, Finset.mem_biUnion]
                  exact ⟨ys.dropLast[j]'hj_drop, List.mem_toFinset.mpr (List.getElem_mem hj_drop),
                    by rwa [List.getElem_dropLast]⟩
                exact (hall cNext hc2).2 hcS
        have hyNext_not_ys : yNext ∉ ys := fun hm ↦ hcNext_not_ys yNext hm hcol_next
        have hcNext_in_S' : cNext ∈ S' := by
          rw [hS'_split]; exact Finset.mem_union_right _ (List.mem_toFinset.mpr hcNext_in_Q')
        have hF_next : IsFan G π x (ys ++ [yNext]) := by
          refine ⟨List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _), ?_, ?_, ?_, ?_, ?_⟩
          · exact List.nodup_append.mpr ⟨hF.nodup, List.nodup_singleton _, fun a ha b hb ↦ by
              simp only [List.mem_singleton] at hb; subst hb; exact fun h ↦ hyNext_not_ys (h ▸ ha)⟩
          · intro y hy
            rcases List.mem_append.mp hy with hy1 | hy2
            · exact hF.adj y hy1
            · simp only [List.mem_singleton] at hy2; exact hy2 ▸ hadj_next
          · intro h0
            rw [List.getElem_append_left (List.length_pos_of_ne_nil hne)]
            exact hF.first_uncolored _
          · intro i hi hi1
            by_cases hilt : i < ys.length
            · obtain ⟨col, hcol, j, hj, hfr⟩ := hF.fan_color i hilt hi1
              refine ⟨col, ?_, j, hj, ?_⟩
              · rw [List.getElem_append_left hilt]; exact hcol
              · rw [List.getElem_append_left (Nat.lt_trans hj hilt)]; exact hfr
            · have hieq : i = ys.length := by
                simp only [List.length_append, List.length_singleton] at hi; omega
              subst hieq
              rw [hS'_biUnion, Finset.mem_biUnion] at hcNext_in_S'
              obtain ⟨y, hy, hcy⟩ := hcNext_in_S'
              rw [List.mem_toFinset, List.mem_iff_getElem] at hy
              obtain ⟨j, hj, rfl⟩ := hy
              refine ⟨cNext, ?_, j, hj, ?_⟩
              · rw [List.getElem_append_right le_rfl]; simp [hcol_next]
              · rw [List.getElem_append_left hj]; exact hcy
          · intro i hi hi1
            by_cases hilt : i < ys.length
            · rw [List.getElem_append_left hilt]; exact hF.deg_lt i hilt hi1
            · have hieq : i = ys.length := by
                simp only [List.length_append, List.length_singleton] at hi; omega
              subst hieq
              have hget : (ys ++ [yNext])[ys.length]'(by simp) = yNext := by simp
              rw [hget]
              exact hdeg_next
        -- Update `popped' = popped ∪ (popList ++ [cNext]).toFinset`!
        let popped' : Finset (Fin D) := popped ∪ insert cNext popList.toFinset
        have hnd_split : popList.Nodup ∧ (cNext :: Q'').Nodup ∧
            (∀ a ∈ popList, a ∉ cNext :: Q'') := by
          rw [hQ'split, List.nodup_append] at hQ'nd
          exact ⟨hQ'nd.1, hQ'nd.2.1, fun a ha hm ↦ hQ'nd.2.2 a ha a hm rfl⟩
        have hcNext_not_Q'' : cNext ∉ Q'' := (List.nodup_cons.mp hnd_split.2.1).1
        have hQ''nd : Q''.Nodup := (List.nodup_cons.mp hnd_split.2.1).2
        have hdisj' : Disjoint popped' Q''.toFinset := by
          rw [Finset.disjoint_left]
          intro a hap haQ''
          rw [List.mem_toFinset] at haQ''
          simp only [popped', Finset.mem_union, Finset.mem_insert, List.mem_toFinset] at hap
          rcases hap with h1 | rfl | h2
          · exact Finset.disjoint_left.mp hQ'_disj_pop h1
              (List.mem_toFinset.mpr (by rw [hQ'split]; simp [haQ'']))
          · exact hcNext_not_Q'' haQ''
          · exact hnd_split.2.2 a h2 (List.mem_cons_of_mem _ haQ'')
        have hS'_split' : S' = popped' ∪ Q''.toFinset := by
          rw [hS'_split, hQ'split, List.toFinset_append, List.toFinset_cons]
          ext a; simp only [popped', Finset.mem_union, Finset.mem_insert]; tauto
        have hpop'_card : popped'.card = popped.card + popList.length + 1 := by
          have hd1 : Disjoint popped (insert cNext popList.toFinset) := by
            rw [Finset.disjoint_left]
            intro a hap ha2
            refine Finset.disjoint_left.mp hQ'_disj_pop hap ?_
            rw [List.mem_toFinset, hQ'split]
            simp only [Finset.mem_insert, List.mem_toFinset] at ha2
            rcases ha2 with rfl | hm
            · simp
            · simp [hm]
          have hc_not_pop : cNext ∉ popList.toFinset := by
            rw [List.mem_toFinset]
            intro h; exact hnd_split.2.2 cNext h List.mem_cons_self
          rw [Finset.card_union_of_disjoint hd1, Finset.card_insert_of_notMem hc_not_pop,
            List.toFinset_card_of_nodup hnd_split.1]
          omega
        have hQ''_not_ys : ∀ c ∈ Q'', ∀ z ∈ ys ++ [yNext], π.color s(x, z) ≠ some c := by
          intro c hc z hz hcolz
          have hc_in_Q' : c ∈ Q' := by rw [hQ'split]; simp [hc]
          rcases List.mem_append.mp hz with hz1 | hz2
          · rw [hQ'eq, List.mem_append] at hc_in_Q'
            rcases hc_in_Q' with hc1 | hc2
            · exact hQ_not_ys c hc1 z hz1 hcolz
            · -- same argument as for `cNext`
              rw [List.mem_iff_getElem] at hz1
              obtain ⟨r, hr, rfl⟩ := hz1
              by_cases hr0 : r = 0
              · subst hr0; rw [hF.first_uncolored (List.length_pos_of_ne_nil hne)] at hcolz
                cases hcolz
              · obtain ⟨col, hcol', j, hj, hfr⟩ := hF.fan_color r hr (by omega)
                rw [hcolz] at hcol'; cases Option.some.inj hcol'
                have hj_drop : j < ys.dropLast.length := by rw [List.length_dropLast]; omega
                have hcS : c ∈ S := by
                  rw [hS, Finset.mem_biUnion]
                  exact ⟨ys.dropLast[j]'hj_drop, List.mem_toFinset.mpr (List.getElem_mem hj_drop),
                    by rwa [List.getElem_dropLast]⟩
                exact (hall c hc2).2 hcS
          · simp only [List.mem_singleton] at hz2; subst hz2
            rw [hcol_next] at hcolz
            cases Option.some.inj hcolz
            exact hcNext_not_Q'' hc
        have hpop'_spec : ∀ c ∈ popped', ∀ z, G.Adj x z → π.color s(x, z) = some c →
            G.degree z = D ∨ z ∈ ys ++ [yNext] := by
          intro c hc z hxz hcolz
          simp only [popped', Finset.mem_union, Finset.mem_insert, List.mem_toFinset] at hc
          rcases hc with h1 | rfl | h2
          · rcases hpop_spec c h1 z hxz hcolz with hd | hm
            · exact Or.inl hd
            · exact Or.inr (List.mem_append_left _ hm)
          · have hzeq : z = yNext := π.eq_of_color_eq hcolz hcol_next
            exact Or.inr (by simp [hzeq])
          · have hge := hpopList c h2 z hxz hcolz
            exact Or.inl (le_antisymm ((G.degree_le_maxDegree z).trans hD) hge)
        have hne' : ys ++ [yNext] ≠ [] :=
          List.append_ne_nil_of_right_ne_nil _ (List.cons_ne_nil _ _)
        have hih := ih (ys ++ [yNext]) yNext S' Q'' popped' hne'
          (List.getLast_append_singleton _)
          (by rw [List.getElem_append_left (List.length_pos_of_ne_nil hne)]; exact hy0)
          hF_next
          (fun _ ↦ by simpa [List.dropLast_append_of_ne_nil] using hnot_active)
          (by simpa [List.dropLast_append_of_ne_nil] using hS'_biUnion)
          hS'sub hQ''nd hdisj' hS'_split' hpop'_spec hQ''_not_ys (by omega)
        obtain ⟨res, hres_ret, hres_ne, hres_0, hres_min, hres_a1, hres_a2, hres_time⟩ := hih
        refine ⟨res, hres_ret, ⟨hres_ne, hres_0, hres_min, hres_a1, hres_a2, ?_⟩⟩
        dsimp only
        omega

/-- **Lemma** (`lem:fan-building-x`, `main.tex:531-534`): given an uncolored `(D, x)`-weak edge
`xy₁` (under `G.maxDegree ≤ D`), `findMinimalActiveFanM` returns a minimal active fan
`F = (x, y₁, ..., y_k)` and its `(A1)`/`(A2)` witness color in time at most `3 * D + 1`. -/
theorem findMinimalActiveFanM_spec (hD : G.maxDegree ≤ D) {π : PartialEdgeColoring G D} {x y₁ : V}
    (hweak : IsWeakAt G D x y₁) (hnone : π.color s(x, y₁) = none) :
    ∃ res : FanBuildResult V D,
      (findMinimalActiveFanM G π x y₁).ret = some res ∧
      ∃ hne : res.ys ≠ [],
        res.ys[0]'(List.length_pos_of_ne_nil hne) = y₁ ∧
        IsMinimalActiveFan G π x res.ys ∧
        (res.isA1 = true →
          res.witnessColor ∈ π.freeColors (res.ys.getLast hne) ∧
          res.witnessColor ∈ π.freeColors x) ∧
        (res.isA1 = false →
          ∃ (i : ℕ) (hi : i + 1 < res.ys.length),
            res.witnessColor ∈ π.freeColors (res.ys[i]'(by omega)) ∧
            res.witnessColor ∈ π.freeColors (res.ys.getLast hne)) ∧
        (findMinimalActiveFanM G π x y₁).time ≤ 3 * D + 1 := by
  classical
  have hused_le : (π.usedColors x).card ≤ D :=
    (π.card_usedColors_le_degree x).trans ((G.degree_le_maxDegree x).trans hD)
  have hloop := buildFanLoop_spec G hD hweak (D + 1) [y₁] y₁ ∅ [] ∅
    (List.cons_ne_nil _ _) rfl rfl (isFan_singleton G hweak.1 hnone)
    (by simp) (by simp) (Finset.empty_subset _) List.nodup_nil
    (Finset.disjoint_empty_left _) (by simp) (by simp) (by simp) (by simp; omega)
  obtain ⟨res, hret, hne, h0, hmin, ha1, ha2, htime⟩ := hloop
  refine ⟨res, by simpa [findMinimalActiveFanM, TimeM.ret_bind] using hret,
    ⟨hne, h0, hmin, ha1, ha2, ?_⟩⟩
  simp only [findMinimalActiveFanM, TimeM.time_bind, TimeM.time_tick]
  simp only [Finset.card_empty, add_zero] at htime
  omega

/-- Local dependence of `checkActivityLoop` on `π` at `x`. -/
private theorem checkActivityLoop_congr {π₁ π₂ : PartialEdgeColoring G D} {x : V}
    (hx : π₁.usedColors x = π₂.usedColors x) (S : Finset (Fin D)) (Q cs : List (Fin D)) :
    (checkActivityLoop G π₁ x S Q cs).ret = (checkActivityLoop G π₂ x S Q cs).ret := by
  induction cs generalizing S Q with
  | nil => rfl
  | cons c cs ih =>
    unfold checkActivityLoop
    have hfx : (c ∈ π₁.freeColors x) ↔ (c ∈ π₂.freeColors x) := by
      rw [PartialEdgeColoring.freeColors_eq_of_usedColors_eq hx]
    simp only [TimeM.ret_bind, hfx]
    split_ifs <;> [rfl; rfl; exact ih _ _]

/-- Local dependence of `extendLoop` on `π` at `x`. -/
private theorem extendLoop_congr {π₁ π₂ : PartialEdgeColoring G D} {x : V}
    (hxz : ∀ z : V, G.Adj x z → π₁.color s(x, z) = π₂.color s(x, z)) (Q : List (Fin D)) :
    (extendLoop G π₁ x Q).ret = (extendLoop G π₂ x Q).ret := by
  induction Q with
  | nil => rfl
  | cons c Q' ih =>
    unfold extendLoop
    simp only [TimeM.ret_bind, PartialEdgeColoring.colorNeighbor_congr hxz c]
    cases π₂.colorNeighbor x c with
    | none => exact ih
    | some z =>
      dsimp only
      split_ifs <;> [rfl; exact ih]

/-- Local dependence of `buildFanLoop` on `{(π(xz), π(z)) | z ∈ N(x)}`. -/
private theorem buildFanLoop_congr {π₁ π₂ : PartialEdgeColoring G D} {x : V}
    (hxz : ∀ z : V, G.Adj x z → π₁.color s(x, z) = π₂.color s(x, z))
    (huz : ∀ z : V, G.Adj x z → π₁.usedColors z = π₂.usedColors z) :
    ∀ (fuel : ℕ) (ys : List V) (yLast : V) (S : Finset (Fin D)) (Q : List (Fin D)),
      G.Adj x yLast →
      (buildFanLoop G π₁ x fuel ys yLast S Q).ret =
        (buildFanLoop G π₂ x fuel ys yLast S Q).ret
  | 0, _, _, _, _, _ => by rfl
  | fuel + 1, ys, yLast, S, Q, hadj => by
    unfold buildFanLoop
    have hux : π₁.usedColors x = π₂.usedColors x := PartialEdgeColoring.usedColors_congr hxz
    have hfl : π₁.freeColorList yLast = π₂.freeColorList yLast :=
      PartialEdgeColoring.freeColorList_congr (huz yLast hadj)
    simp only [TimeM.ret_bind]
    rw [hfl, checkActivityLoop_congr G hux S Q (π₂.freeColorList yLast)]
    cases (checkActivityLoop G π₂ x S Q (π₂.freeColorList yLast)).ret with
    | inl _ => rfl
    | inr p =>
      rcases p with ⟨S', Q'⟩
      dsimp only
      simp only [TimeM.ret_bind]
      rw [extendLoop_congr G hxz Q']
      cases hext : (extendLoop G π₂ x Q').ret with
      | none => rfl
      | some q =>
        rcases q with ⟨yNext, Q''⟩
        have hnext_adj : G.Adj x yNext := by
          -- Every `some (z, _)` returned by `extendLoop` came from `π₂.colorNeighbor x c = some z`.
          have hmem : ∀ (L : List (Fin D)) (z : V) (R : List (Fin D)),
              (extendLoop G π₂ x L).ret = some (z, R) → G.Adj x z := by
            intro L
            induction L with
            | nil => intro z R h; simp [extendLoop, TimeM.ret_pure] at h
            | cons c L' ihL =>
              intro z R h
              unfold extendLoop at h
              simp only [TimeM.ret_bind] at h
              cases hcn : π₂.colorNeighbor x c with
              | none => rw [hcn] at h; exact ihL z R h
              | some w =>
                rw [hcn] at h
                dsimp only at h
                split_ifs at h with hd
                · simp only [TimeM.ret_pure, Option.some.injEq, Prod.mk.injEq] at h
                  exact h.1 ▸ (π₂.colorNeighbor_eq_some_iff.mp hcn).1
                · exact ihL z R h
          exact hmem Q' yNext Q'' hext
        exact buildFanLoop_congr hxz huz fuel (ys ++ [yNext]) yNext S' Q'' hnext_adj

/-- **Local dependence of fan building**: `findMinimalActiveFanM` depends only on
`{(π(xz), π(z)) | z ∈ N(x)}`. -/
theorem findMinimalActiveFanM_congr {π₁ π₂ : PartialEdgeColoring G D} {x y₁ : V} (hadj : G.Adj x y₁)
    (hxz : ∀ z : V, G.Adj x z → π₁.color s(x, z) = π₂.color s(x, z))
    (huz : ∀ z : V, G.Adj x z → π₁.usedColors z = π₂.usedColors z) :
    (findMinimalActiveFanM G π₁ x y₁).ret = (findMinimalActiveFanM G π₂ x y₁).ret := by
  simp only [findMinimalActiveFanM, TimeM.ret_bind]
  exact buildFanLoop_congr G hxz huz (D + 1) [y₁] y₁ ∅ [] hadj

/-- Every vertex in the fan returned by `findMinimalActiveFanM` is adjacent to `x`. -/
theorem findMinimalActiveFanM_adj_of_mem {π : PartialEdgeColoring G D} {x y₁ : V}
    (hadj : G.Adj x y₁) {res : FanBuildResult V D}
    (hret : (findMinimalActiveFanM G π x y₁).ret = some res) :
    ∀ z ∈ res.ys, G.Adj x z := by
  have hloop_adj : ∀ (fuel : ℕ) (ys : List V) (yL : V) (S : Finset (Fin D))
      (Q : List (Fin D)), (∀ z ∈ ys, G.Adj x z) →
      (buildFanLoop G π x fuel ys yL S Q).ret = some res →
      ∀ z ∈ res.ys, G.Adj x z := by
    intro fuel
    induction fuel with
    | zero =>
      intro _ _ _ _ _ h
      rw [buildFanLoop.eq_def] at h
      cases h
    | succ f ihf =>
      intro ys yL S Q hall h
      unfold buildFanLoop at h
      simp only [TimeM.ret_bind] at h
      cases hact : (checkActivityLoop G π x S Q (π.freeColorList yL)).ret with
      | inl p =>
        rcases p with ⟨c, isA1⟩
        rw [hact] at h
        simp only [TimeM.ret_pure, Option.some.injEq] at h
        subst h; exact hall
      | inr p =>
        rcases p with ⟨S', Q'⟩
        rw [hact] at h
        dsimp only at h
        simp only [TimeM.ret_bind] at h
        cases he : (extendLoop G π x Q').ret with
        | none =>
          rw [he] at h
          cases h
        | some q =>
          rcases q with ⟨yNext, Q''⟩
          rw [he] at h
          have hq : G.Adj x yNext := by
            have hmem : ∀ (L : List (Fin D)) (z : V) (R : List (Fin D)),
                (extendLoop G π x L).ret = some (z, R) → G.Adj x z := by
              intro L; induction L with
              | nil => intro z R h1; simp [extendLoop, TimeM.ret_pure] at h1
              | cons c L' ihL =>
                intro z R h1; unfold extendLoop at h1; simp only [TimeM.ret_bind] at h1
                cases hcn : π.colorNeighbor x c with
                | none => rw [hcn] at h1; exact ihL z R h1
                | some w =>
                  rw [hcn] at h1
                  dsimp only at h1
                  split_ifs at h1 with hd
                  · simp only [TimeM.ret_pure, Option.some.injEq, Prod.mk.injEq] at h1
                    exact h1.1 ▸ (π.colorNeighbor_eq_some_iff.mp hcn).1
                  · exact ihL z R h1
            exact hmem Q' yNext Q'' he
          refine ihf (ys ++ [yNext]) yNext S' Q'' (fun z hz ↦ ?_) h
          rcases List.mem_append.mp hz with h1 | h2
          · exact hall z h1
          · simp only [List.mem_singleton] at h2; exact h2 ▸ hq
  exact hloop_adj (D + 1) [y₁] y₁ ∅ []
    (fun z hz ↦ by simp only [List.mem_singleton] at hz; exact hz ▸ hadj)
    (by simpa [findMinimalActiveFanM, TimeM.ret_bind] using hret)

end FanBuilding

end Papers.arxiv_2401_13839
