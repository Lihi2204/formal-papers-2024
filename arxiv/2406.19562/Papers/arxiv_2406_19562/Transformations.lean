module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chassidy Bozeman, Christine Cheng, Pamela
   E. Harris, Stephen Lasinis, Shanise Walker, "The Pinnacle Sets of a Graph", arXiv:2406.19562,
   https://arxiv.org/abs/2406.19562v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_19562.Defs
public import PaperLib.Combinatorics.SimpleGraph.GeneralizedPetersen.Basic

import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Pinnacle Sets of Graphs: Transformations and Ordered Tree Partitions

This module formalizes Section 4 of Bozeman, Cheng, Harris, Lasinis, and Walker,
*The Pinnacle Sets of a Graph* (`arXiv:2406.19562`), under standard Lean axioms:

1. **Switching labels upward**: swapping a pinnacle labeled `p` with a non-pinnacle labeled
   `p + 1` increments the pinnacle `p` to `p + 1` (`pinnacleSet_swap_succ`, `nextpinnacleset`).
   Iterating this step establishes the coordinatewise monotonicity theorem (`bigthm2`), which
   in turn shows that `topPinnacleSet (Fintype.card V) k` is a pinnacle set whenever any size-`k`
   pinnacle set exists (`isPinnacleSet_topPinnacleSet_of_bigthm2`), illustrated on the Petersen
   graph `SimpleGraph.generalizedPetersenGraph 5 2`.
2. **Switching labels downward**: swapping a non-adjacent pinnacle `w` labeled `p` and
   non-pinnacle `x` labeled `p - 1` decrements the pinnacle `p` to `p - 1`
   (`pinnacleSet_swap_pred`, `downpinnacleset_general`, `downpinnacleset`), together with a
   concrete 10-vertex witness transforming `{3, 6, 8, 10}` to `{2, 6, 8, 10}`.
3. **Ordered tree partitions**: every labeled graph `(G, lam)` with `k` pinnacles `q_0 < ...`
   admits an `OrderedTreePartition G k` whose prefix tree sizes satisfy
   `∑_{j ≤ i} |V(T_j)| ≤ q_i` (`otp1`, `otp1_exact`), and conversely every
   `OrderedTreePartition G k` admits a labeling whose pinnacle set consists precisely of the
   prefix sums `otpPrefixSum P i` (`otp2`).
4. **Dropping smaller pinnacles**: an edge between `T_i` and `T_j` with `i < j` allows removing
   `q_i` from a pinnacle set (`otp_erase_of_edge_between`). In a connected graph, such an edge
   always exits `T_0`, yielding `bigthm3_drop_first` and `bigthm3`, illustrated on the 8-vertex
   example with pinnacle sets `{5, 8}` and `{8}`.

## Main declarations

- `Papers.arxiv_2406_19562.pinnacleSet_swap_succ`,
  `Papers.arxiv_2406_19562.nextpinnacleset`, `Papers.arxiv_2406_19562.bigthm2`,
  `Papers.arxiv_2406_19562.isPinnacleSet_topPinnacleSet_of_bigthm2`
- `Papers.arxiv_2406_19562.lamFig5a`, `Papers.arxiv_2406_19562.lamFig5f`,
  `Papers.arxiv_2406_19562.pinnacleSet_lamFig5a`,
  `Papers.arxiv_2406_19562.pinnacleSet_lamFig5f`,
  `Papers.arxiv_2406_19562.pinnacleSet_lamFig5a_swap_7_9`
- `Papers.arxiv_2406_19562.pinnacleSet_swap_pred`,
  `Papers.arxiv_2406_19562.downpinnacleset_general`,
  `Papers.arxiv_2406_19562.downpinnacleset`,
  `Papers.arxiv_2406_19562.downExampleGraph`
- `Papers.arxiv_2406_19562.otp1`, `Papers.arxiv_2406_19562.otp1_exact`,
  `Papers.arxiv_2406_19562.otpPrefixSum`, `Papers.arxiv_2406_19562.otpPrevSum`,
  `Papers.arxiv_2406_19562.otp2`
- `Papers.arxiv_2406_19562.otp_erase_of_edge_between`,
  `Papers.arxiv_2406_19562.bigthm3_drop_first`,
  `Papers.arxiv_2406_19562.bigthm3`, `Papers.arxiv_2406_19562.fig7Graph`,
  `Papers.arxiv_2406_19562.fig7OTP`, `Papers.arxiv_2406_19562.lamFig7`,
  `Papers.arxiv_2406_19562.lamFig8`

## Source correspondence

Corresponds to `mainarxiv.tex` (`arXiv:2406.19562v1`), Section 4:
- Section 4.1 (lines 894–937): `pinnacleSet_swap_succ`, `nextpinnacleset`, `bigthm2`.
- Section 4.1, Petersen example (lines 940–1131): `lamFig5a`, `lamFig5f`,
  `pinnacleSet_lamFig5a`, `pinnacleSet_lamFig5f`, `pinnacleSet_lamFig5a_swap_7_9`.
- Section 4.1, Remark (lines 1139–1144): `isPinnacleSet_topPinnacleSet_of_bigthm2`.
- Section 4.1, downward swap (lines 1149–1170): `pinnacleSet_swap_pred`,
  `downpinnacleset_general`, `downpinnacleset`, `downExampleGraph`.
- Section 4.2, `otp1` and `otp2` (lines 1289–1325): `otp1`, `otp1_exact`, `otpPrefixSum`,
  `otpPrevSum`, `otp2`.
- Section 4.2, `bigthm3`, Remark, and 8-vertex example (lines 1331–1527):
  `otp_erase_of_edge_between`, `bigthm3_drop_first`, `bigthm3`, `fig7Graph`, `fig7OTP`,
  `lamFig7`, `lamFig8`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2406_19562

/-! ### 1. Switching Labels Upward -/

section SwitchUp

private theorem labelVal_swap_left {V : Type*} [Fintype V] (lam : VertexLabeling V) (w x : V) :
    labelVal (lam.trans (Equiv.swap (lam w) (lam x))) w = labelVal lam x := by
  simp [labelVal_def]

private theorem labelVal_swap_right {V : Type*} [Fintype V] (lam : VertexLabeling V) (w x : V) :
    labelVal (lam.trans (Equiv.swap (lam w) (lam x))) x = labelVal lam w := by
  simp [labelVal_def]

private theorem labelVal_swap_of_ne {V : Type*} [Fintype V] (lam : VertexLabeling V)
    {w x v : V} (hvw : v ≠ w) (hvx : v ≠ x) :
    labelVal (lam.trans (Equiv.swap (lam w) (lam x))) v = labelVal lam v := by
  simp only [labelVal_def, Equiv.trans_apply]
  rw [Equiv.swap_apply_of_ne_of_ne (lam.injective.ne hvw) (lam.injective.ne hvx)]

private theorem pinnacleSet_swap_eq_insert_erase {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : VertexLabeling V) {p q : ℕ} (hq_not : q ∉ pinnacleSet G lam)
    {w x : V} (hw : labelVal lam w = p) (hx : labelVal lam x = q)
    (hw'_pin : IsPinnacle G (lam.trans (Equiv.swap (lam w) (lam x))) w)
    (hx'_not : ¬IsPinnacle G (lam.trans (Equiv.swap (lam w) (lam x))) x)
    (hother : ∀ v : V, v ≠ w → v ≠ x →
      (IsPinnacle G (lam.trans (Equiv.swap (lam w) (lam x))) v ↔ IsPinnacle G lam v)) :
    pinnacleSet G (lam.trans (Equiv.swap (lam w) (lam x))) =
      insert q ((pinnacleSet G lam).erase p) := by
  have hw'_val : labelVal (lam.trans (Equiv.swap (lam w) (lam x))) w = q := by
    rw [labelVal_swap_left, hx]
  ext r
  simp only [mem_pinnacleSet_iff, Finset.mem_insert, Finset.mem_erase]
  constructor
  · rintro ⟨v, hrv, hv⟩
    by_cases hvw : v = w
    · subst hvw; exact Or.inl (hrv.symm.trans hw'_val)
    · by_cases hvx : v = x
      · subst hvx; exact False.elim (hx'_not hv)
      · right
        have hval : labelVal lam v = r := (labelVal_swap_of_ne lam hvw hvx).symm.trans hrv
        have hne : r ≠ p := fun hqp ↦ hvw (labelVal_injective lam (hval.trans (hqp.trans hw.symm)))
        exact ⟨hne, ⟨v, hval, (hother v hvw hvx).mp hv⟩⟩
  · rintro (rfl | ⟨hne, ⟨v, hrv, hv⟩⟩)
    · exact ⟨w, hw'_val, hw'_pin⟩
    · have hvw : v ≠ w := by rintro rfl; exact hne (hrv.symm.trans hw)
      have hvx : v ≠ x := by
        rintro rfl; exact hq_not (hx ▸ labelVal_mem_pinnacleSet_iff.mpr hv)
      exact ⟨v, (labelVal_swap_of_ne lam hvw hvx).trans hrv, (hother v hvw hvx).mpr hv⟩

/-- Swapping the labels of a pinnacle `w` (label `p`) and a non-pinnacle `x` (label `p + 1`)
replaces `p` by `p + 1` in the pinnacle set without altering the status of any other label. -/
theorem pinnacleSet_swap_succ_of_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : VertexLabeling V) {p : ℕ} (hp : p ∈ pinnacleSet G lam)
    (hp1 : p + 1 ∉ pinnacleSet G lam) {w x : V} (hw : labelVal lam w = p)
    (hx : labelVal lam x = p + 1) :
    pinnacleSet G (lam.trans (Equiv.swap (lam w) (lam x))) =
      insert (p + 1) ((pinnacleSet G lam).erase p) := by
  let lam' : VertexLabeling V := lam.trans (Equiv.swap (lam w) (lam x))
  have hw_pin : IsPinnacle G lam w := labelVal_mem_pinnacleSet_iff.mp (hw.symm ▸ hp)
  have hx_not : ¬IsPinnacle G lam x := fun h ↦ hp1 (hx ▸ labelVal_mem_pinnacleSet_iff.mpr h)
  have hnadj_wx : ¬G.Adj w x := fun hadj ↦ by have hlt := hw_pin.lt_of_adj hadj; omega
  have hw'_pin : IsPinnacle G lam' w := by
    rw [isPinnacle_def]; intro u hadj
    have hux : u ≠ x := by rintro rfl; exact hnadj_wx hadj
    rw [labelVal_swap_of_ne lam hadj.ne.symm hux, labelVal_swap_left, hx]
    have hlt := hw_pin.lt_of_adj hadj; omega
  have hx'_not : ¬IsPinnacle G lam' x := by
    rw [isPinnacle_def] at hx_not ⊢; push Not at hx_not ⊢
    obtain ⟨u, hadj, hle⟩ := hx_not
    have hlt : labelVal lam x < labelVal lam u :=
      lt_of_le_of_ne hle (fun heq ↦ hadj.ne.symm (labelVal_injective lam heq.symm))
    have huw : u ≠ w := by rintro rfl; omega
    refine ⟨u, hadj, ?_⟩
    rw [labelVal_swap_of_ne lam huw hadj.ne.symm, labelVal_swap_right, hw]; omega
  have hother : ∀ v : V, v ≠ w → v ≠ x → (IsPinnacle G lam' v ↔ IsPinnacle G lam v) := by
    intro v hvw hvx; constructor
    · intro hv u hadj
      have hvu := hv.lt_of_adj hadj
      by_cases huw : u = w
      · subst huw; rw [labelVal_swap_left, hx, labelVal_swap_of_ne lam hvw hvx] at hvu; omega
      · by_cases hux : u = x
        · subst hux; rw [labelVal_swap_right, hw, labelVal_swap_of_ne lam hvw hvx] at hvu
          have hne : labelVal lam v ≠ p + 1 :=
            fun h ↦ hvx (labelVal_injective lam (h.trans hx.symm))
          rw [hx]; omega
        · rw [labelVal_swap_of_ne lam huw hux, labelVal_swap_of_ne lam hvw hvx] at hvu; exact hvu
    · intro hv u hadj
      have hvu := hv.lt_of_adj hadj
      by_cases huw : u = w
      · subst huw
        exact False.elim (isIndepSet_preimagePinnacleSet G lam
          (mem_preimagePinnacleSet_iff.mpr hv) (mem_preimagePinnacleSet_iff.mpr hw_pin) hvw hadj)
      · by_cases hux : u = x
        · subst hux; rw [labelVal_swap_right, hw, labelVal_swap_of_ne lam hvw hvx]; omega
        · rw [labelVal_swap_of_ne lam huw hux, labelVal_swap_of_ne lam hvw hvx]; exact hvu
  exact pinnacleSet_swap_eq_insert_erase G lam hp1 hw hx hw'_pin hx'_not hother

/-- Swapping the vertices with labels `p` (a pinnacle) and `p + 1` (a non-pinnacle) updates the
pinnacle set by replacing `p` with `p + 1`. -/
theorem pinnacleSet_swap_succ {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : VertexLabeling V) {p : ℕ} (hp : p ∈ pinnacleSet G lam)
    (hp1 : p + 1 ∉ pinnacleSet G lam) (hle : p + 1 ≤ Fintype.card V) :
    let w := vertexOfLabel lam (Finset.mem_Icc.mp (pinnacleSet_subset_Icc G lam hp)).1
      (Nat.le_of_succ_le hle)
    let x := vertexOfLabel lam (Nat.succ_pos p) hle
    pinnacleSet G (lam.trans (Equiv.swap (lam w) (lam x))) =
      insert (p + 1) ((pinnacleSet G lam).erase p) := by
  intro w x
  exact pinnacleSet_swap_succ_of_eq G lam hp hp1 (labelVal_vertexOfLabel lam _ _)
    (labelVal_vertexOfLabel lam _ _)

/-- If `P` is a pinnacle set of `G` and `p_i + 1 < p_{i+1}`, then replacing `p_i` by `p_i + 1`
yields another pinnacle set of `G`. -/
theorem nextpinnacleset {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {P : Finset ℕ}
    (hP : IsPinnacleSet G P) (hcard : P.card = k) (i : Fin k) (hi : i.1 + 1 < k)
    (hgap : 1 < P.orderEmbOfFin hcard ⟨i.1 + 1, hi⟩ - P.orderEmbOfFin hcard i) :
    IsPinnacleSet G
      (insert (P.orderEmbOfFin hcard i + 1) (P.erase (P.orderEmbOfFin hcard i))) := by
  rcases hP with ⟨lam, rfl⟩
  let e := (pinnacleSet G lam).orderEmbOfFin hcard
  let next : Fin k := ⟨i.1 + 1, hi⟩
  have hmem_i : e i ∈ pinnacleSet G lam := Finset.orderEmbOfFin_mem _ hcard i
  have hmem_next : e next ∈ pinnacleSet G lam := Finset.orderEmbOfFin_mem _ hcard next
  have hnext_le : e next ≤ Fintype.card V :=
    (Finset.mem_Icc.mp (pinnacleSet_subset_Icc G lam hmem_next)).2
  have hle : e i + 1 ≤ Fintype.card V := by change 1 < e next - e i at hgap; omega
  have hnot : e i + 1 ∉ pinnacleSet G lam := by
    intro hmem
    have himg : e i + 1 ∈ Finset.univ.image e :=
      (Finset.image_orderEmbOfFin_univ _ hcard).symm ▸ hmem
    rcases Finset.mem_image.mp himg with ⟨j, _, hj⟩
    have hij : i < j := e.lt_iff_lt.mp (by rw [hj]; omega)
    have hjnext : j < next := e.lt_iff_lt.mp (by rw [hj]; change 1 < e next - e i at hgap; omega)
    change i.1 < j.1 at hij; change j.1 < i.1 + 1 at hjnext; omega
  let w := vertexOfLabel lam (Finset.mem_Icc.mp (pinnacleSet_subset_Icc G lam hmem_i)).1
    (Nat.le_of_succ_le hle)
  let x := vertexOfLabel lam (Nat.succ_pos (e i)) hle
  exact ⟨lam.trans (Equiv.swap (lam w) (lam x)), pinnacleSet_swap_succ G lam hmem_i hnot hle⟩

private theorem isPinnacleSet_of_sum_diff {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} :
    ∀ (d : ℕ) (P Q : Finset ℕ),
      IsPinnacleSet G P → Q ⊆ Finset.Icc 1 (Fintype.card V) →
      ∀ (hcardP : P.card = k) (hcardQ : Q.card = k),
        (∀ i : Fin k, P.orderEmbOfFin hcardP i ≤ Q.orderEmbOfFin hcardQ i) →
        (∑ i : Fin k, (Q.orderEmbOfFin hcardQ i - P.orderEmbOfFin hcardP i)) = d →
        IsPinnacleSet G Q := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro P Q hP hQsub hcardP hcardQ hle hsum
    by_cases hd0 : d = 0
    · subst hd0
      have heq_coord : ∀ i : Fin k,
          P.orderEmbOfFin hcardP i = Q.orderEmbOfFin hcardQ i := fun i ↦ by
        have hzero := Finset.sum_eq_zero_iff.mp hsum i (Finset.mem_univ i)
        have hle_i := hle i; omega
      have hPQ : P = Q := by
        rw [← Finset.image_orderEmbOfFin_univ P hcardP,
          ← Finset.image_orderEmbOfFin_univ Q hcardQ]
        congr 1; funext i; exact heq_coord i
      exact hPQ ▸ hP
    · let eP := P.orderEmbOfFin hcardP
      let eQ := Q.orderEmbOfFin hcardQ
      let S : Finset (Fin k) := Finset.univ.filter fun i ↦ eP i < eQ i
      have hS_ne : S.Nonempty := by
        by_contra hS_empty
        rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
        have hzero : ∑ i : Fin k, (eQ i - eP i) = 0 := Finset.sum_eq_zero fun i _ ↦ by
          have hi : i ∉ S := hS_empty ▸ Finset.notMem_empty i
          simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hi
          have hle_i := hle i; omega
        exact hd0 (hsum.symm.trans hzero)
      let j : Fin k := S.max' hS_ne
      have hj_lt : eP j < eQ j := (Finset.mem_filter.mp (Finset.max'_mem S hS_ne)).2
      have hk_pos : 0 < k := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      obtain ⟨p₀, hp₀⟩ := Finset.card_pos.mp (hcardP.symm ▸ hk_pos)
      have hnonempty : Nonempty V := Fintype.card_pos_iff.mp (by
        have hmem := Finset.mem_Icc.mp (isPinnacleSet_subset_Icc hP hp₀); omega)
      let last : Fin k := ⟨k - 1, Nat.sub_lt hk_pos Nat.one_pos⟩
      have heP_last : eP last = Fintype.card V := by
        have himg : Fintype.card V ∈ Finset.univ.image eP :=
          (Finset.image_orderEmbOfFin_univ P hcardP).symm ▸ card_mem_of_isPinnacleSet hP
        rcases Finset.mem_image.mp himg with ⟨m, _, hm⟩
        have heP_le : eP m ≤ eP last := eP.monotone (Nat.le_sub_one_of_lt m.isLt)
        have hlast_le : eP last ≤ Fintype.card V :=
          (Finset.mem_Icc.mp (isPinnacleSet_subset_Icc hP
            (Finset.orderEmbOfFin_mem P hcardP last))).2
        omega
      have hj_lt_last : j.1 < k - 1 := by
        rcases eq_or_lt_of_le (Nat.le_sub_one_of_lt j.isLt : j ≤ last) with heq | hlt
        · exfalso
          have hjeq : j = last := Fin.ext heq
          have heQ_le : eQ j ≤ Fintype.card V :=
            (Finset.mem_Icc.mp (hQsub (Finset.orderEmbOfFin_mem Q hcardQ j))).2
          rw [hjeq] at hj_lt heQ_le; rw [heP_last] at hj_lt; omega
        · exact hlt
      have hj1_lt : j.1 + 1 < k := by omega
      let j1 : Fin k := ⟨j.1 + 1, hj1_lt⟩
      have hj1_not : j1 ∉ S := fun hmem ↦ by
        have hle_j : j1.1 ≤ j.1 := Finset.le_max' S j1 hmem
        change j.1 + 1 ≤ j.1 at hle_j; omega
      have heP_j1_eq : eP j1 = eQ j1 := by
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hj1_not
        exact le_antisymm (hle j1) hj1_not
      have heQ_lt : eQ j < eQ j1 := eQ.strictMono (by change j.1 < j.1 + 1; omega)
      have hgap : 1 < eP j1 - eP j := by rw [heP_j1_eq]; omega
      let P' : Finset ℕ := insert (eP j + 1) (P.erase (eP j))
      have hP' : IsPinnacleSet G P' := nextpinnacleset hP hcardP j hj1_lt hgap
      let g : Fin k → ℕ := fun i ↦ if i = j then eP j + 1 else eP i
      have hg_mono : StrictMono g := fun a b hab ↦ by
        dsimp [g]
        split_ifs with ha hb hb
        · subst ha hb; exact absurd rfl (ne_of_lt hab)
        · have hj1_le : j1 ≤ b := by
            change j.1 + 1 ≤ b.1; have hlt : j < b := ha ▸ hab; exact hlt
          have := eP.monotone hj1_le; omega
        · have := eP.strictMono (hb ▸ hab); omega
        · exact eP.strictMono hab
      have hP'_eq : P' = Finset.univ.image g := by
        ext x
        simp only [P', Finset.mem_insert, Finset.mem_erase, Finset.mem_image, Finset.mem_univ,
          true_and, g]
        constructor
        · rintro (rfl | ⟨hne, hxP⟩)
          · exact ⟨j, by simp⟩
          · have himg : x ∈ Finset.univ.image eP :=
              (Finset.image_orderEmbOfFin_univ P hcardP).symm ▸ hxP
            rcases Finset.mem_image.mp himg with ⟨i, _, rfl⟩
            have hij : i ≠ j := fun h ↦ hne (congrArg eP h)
            exact ⟨i, by simp [hij]⟩
        · rintro ⟨i, rfl⟩
          split_ifs with hij
          · exact Or.inl rfl
          · exact Or.inr ⟨fun h ↦ hij (eP.injective h), Finset.orderEmbOfFin_mem P hcardP i⟩
      have hcardP' : P'.card = k := by
        rw [hP'_eq, Finset.card_image_of_injective _ hg_mono.injective, Finset.card_univ,
          Fintype.card_fin]
      have heP'_eq : P'.orderEmbOfFin hcardP' = g :=
        (Finset.orderEmbOfFin_unique hcardP'
          (fun i ↦ hP'_eq ▸ Finset.mem_image_of_mem g (Finset.mem_univ i)) hg_mono).symm
      have hle' : ∀ i : Fin k, P'.orderEmbOfFin hcardP' i ≤ eQ i := fun i ↦ by
        rw [heP'_eq]; dsimp [g]; split_ifs with hij
        · subst hij; omega
        · exact hle i
      let d' := ∑ i : Fin k, (eQ i - P'.orderEmbOfFin hcardP' i)
      have hd'_add : d' + 1 = d := by
        rw [← hsum]
        dsimp [d']
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
          ← Finset.add_sum_erase Finset.univ (fun i ↦ eQ i - eP i) (Finset.mem_univ j)]
        have hrest :
            ∑ i ∈ Finset.univ.erase j, (eQ i - P'.orderEmbOfFin hcardP' i) =
              ∑ i ∈ Finset.univ.erase j, (eQ i - eP i) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [heP'_eq]; simp [g, (Finset.mem_erase.mp hi).1]
        rw [hrest, heP'_eq]; dsimp [g]; simp only [↓reduceIte]; omega
      exact ih d' (by omega) P' Q hP' hQsub hcardP' hcardQ hle' rfl

/-- Coordinatewise monotonicity for pinnacle sets: if `P` and `Q` are `k`-element subsets of
`{1, ..., Fintype.card V}` with `P` a pinnacle set of `G` and `p_i ≤ q_i` for every index `i`,
then `Q` is also a pinnacle set of `G`. -/
theorem bigthm2 {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ} {P Q : Finset ℕ}
    (hP : IsPinnacleSet G P) (hQsub : Q ⊆ Finset.Icc 1 (Fintype.card V))
    (hcardP : P.card = k) (hcardQ : Q.card = k)
    (hle : ∀ i : Fin k, P.orderEmbOfFin hcardP i ≤ Q.orderEmbOfFin hcardQ i) :
    IsPinnacleSet G Q :=
  isPinnacleSet_of_sum_diff _ P Q hP hQsub hcardP hcardQ hle rfl

/-- Any graph admitting a size-`k` pinnacle set also admits the top `k`-element interval
`topPinnacleSet (Fintype.card V) k` as a pinnacle set. -/
theorem isPinnacleSet_topPinnacleSet_of_bigthm2 {V : Type*} [Fintype V] {G : SimpleGraph V}
    {k : ℕ} {P : Finset ℕ} (hP : IsPinnacleSet G P) (hcard : P.card = k) :
    IsPinnacleSet G (topPinnacleSet (Fintype.card V) k) := by
  by_cases hk0 : k = 0
  · subst hk0; rw [topPinnacleSet_zero, ← Finset.card_eq_zero.mp hcard]; exact hP
  · have hk_le : k ≤ Fintype.card V := by
      calc k = P.card := hcard.symm
        _ ≤ (Finset.Icc 1 (Fintype.card V)).card :=
          Finset.card_le_card (isPinnacleSet_subset_Icc hP)
        _ = Fintype.card V := by rw [Nat.card_Icc]; omega
    exact bigthm2 hP (topPinnacleSet_subset_Icc (Fintype.card V) k) hcard
      (card_topPinnacleSet hk_le)
      (fun i ↦ orderEmbOfFin_le_topPinnacleSet (mem_pinnacleSetsOfCard_iff.mpr ⟨hP, hcard⟩)
        hcard i)

end SwitchUp

/-! ### 2. Petersen Graph Transformation Example -/

section PetersenExample

private lemma orderEmbOfFin_triple {a b c : ℕ} (hab : a < b) (hbc : b < c)
    (hcard : ({a, b, c} : Finset ℕ).card = 3) :
    ({a, b, c} : Finset ℕ).orderEmbOfFin hcard =
      fun i : Fin 3 ↦ if i = 0 then a else if i = 1 then b else c := by
  refine (Finset.orderEmbOfFin_unique hcard (fun i ↦ ?_) (fun i j hij ↦ ?_)).symm
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases j <;> simp_all [Nat.lt_trans hab hbc]

/-- Initial labeling of the Petersen graph `GP(5, 2)` with pinnacle set `{4, 7, 10}`. -/
def lamFig5a : VertexLabeling (ZMod 5 ⊕ ZMod 5) :=
  let toF : ZMod 5 ⊕ ZMod 5 → Fin 10
    | .inl 0 => 6 | .inl 1 => 4 | .inl 2 => 2 | .inl 3 => 9 | .inl 4 => 5
    | .inr 0 => 0 | .inr 1 => 7 | .inr 2 => 3 | .inr 3 => 8 | .inr 4 => 1
  let invF : Fin 10 → ZMod 5 ⊕ ZMod 5
    | 0 => .inr 0 | 1 => .inr 4 | 2 => .inl 2 | 3 => .inr 2 | 4 => .inl 1
    | 5 => .inl 4 | 6 => .inl 0 | 7 => .inr 1 | 8 => .inr 3 | 9 => .inl 3
  ({ toFun := toF, invFun := invF, left_inv := by decide, right_inv := by decide } :
      ZMod 5 ⊕ ZMod 5 ≃ Fin 10).trans
    (Fin.castOrderIso (by decide : 10 = Fintype.card (ZMod 5 ⊕ ZMod 5))).toEquiv

/-- Transformed labeling of the Petersen graph `GP(5, 2)` with pinnacle set `{7, 9, 10}`. -/
def lamFig5f : VertexLabeling (ZMod 5 ⊕ ZMod 5) :=
  let toF : ZMod 5 ⊕ ZMod 5 → Fin 10
    | .inl 0 => 8 | .inl 1 => 3 | .inl 2 => 2 | .inl 3 => 9 | .inl 4 => 4
    | .inr 0 => 0 | .inr 1 => 5 | .inr 2 => 6 | .inr 3 => 7 | .inr 4 => 1
  let invF : Fin 10 → ZMod 5 ⊕ ZMod 5
    | 0 => .inr 0 | 1 => .inr 4 | 2 => .inl 2 | 3 => .inl 1 | 4 => .inl 4
    | 5 => .inr 1 | 6 => .inr 2 | 7 => .inr 3 | 8 => .inl 0 | 9 => .inl 3
  ({ toFun := toF, invFun := invF, left_inv := by decide, right_inv := by decide } :
      ZMod 5 ⊕ ZMod 5 ≃ Fin 10).trans
    (Fin.castOrderIso (by decide : 10 = Fintype.card (ZMod 5 ⊕ ZMod 5))).toEquiv

private theorem pinnacleSet_eq_image_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (lam : VertexLabeling V) :
    pinnacleSet G lam = (Finset.univ.filter (IsPinnacle G lam)).image (labelVal lam) := by
  rw [pinnacleSet_def, preimagePinnacleSet_eq_filter]

/-- The initial Petersen labeling `lamFig5a` has pinnacle set `{4, 7, 10}`. -/
theorem pinnacleSet_lamFig5a :
    pinnacleSet (SimpleGraph.generalizedPetersenGraph 5 2) lamFig5a = {4, 7, 10} := by
  rw [pinnacleSet_eq_image_filter]; decide

/-- The transformed Petersen labeling `lamFig5f` has pinnacle set `{7, 9, 10}`. -/
theorem pinnacleSet_lamFig5f :
    pinnacleSet (SimpleGraph.generalizedPetersenGraph 5 2) lamFig5f = {7, 9, 10} := by
  rw [pinnacleSet_eq_image_filter]; decide

/-- `{7, 9, 10}` is a pinnacle set of the Petersen graph `GP(5, 2)`, deduced via `bigthm2` from
`{4, 7, 10}`. -/
theorem isPinnacleSet_petersen_7_9_10_of_bigthm2 :
    IsPinnacleSet (SimpleGraph.generalizedPetersenGraph 5 2) {7, 9, 10} := by
  have hP : IsPinnacleSet (SimpleGraph.generalizedPetersenGraph 5 2) {4, 7, 10} :=
    ⟨lamFig5a, pinnacleSet_lamFig5a⟩
  have hQsub : ({7, 9, 10} : Finset ℕ) ⊆ Finset.Icc 1 (Fintype.card (ZMod 5 ⊕ ZMod 5)) := by
    decide
  have h1 := orderEmbOfFin_triple (by decide : 4 < 7) (by decide : 7 < 10)
    (by decide : ({4, 7, 10} : Finset ℕ).card = 3)
  have h2 := orderEmbOfFin_triple (by decide : 7 < 9) (by decide : 9 < 10)
    (by decide : ({7, 9, 10} : Finset ℕ).card = 3)
  refine bigthm2 (k := 3) hP hQsub (by decide) (by decide) (fun i ↦ ?_)
  rw [h1, h2]
  fin_cases i <;> decide

theorem labelVal_lamFig5a_inl0 : labelVal lamFig5a (.inl 0) = 7 := by decide

theorem labelVal_lamFig5a_inr3 : labelVal lamFig5a (.inr 3) = 9 := by decide

/-- Swapping labels `7` (`.inl 0`) and `9` (`.inr 3`) directly in `lamFig5a` creates a new
pinnacle at `8` (`.inr 1`), giving `{4, 8, 9, 10}` rather than `{4, 9, 10}`. -/
theorem pinnacleSet_lamFig5a_swap_7_9 :
    pinnacleSet (SimpleGraph.generalizedPetersenGraph 5 2)
      (lamFig5a.trans (Equiv.swap (lamFig5a (.inl 0)) (lamFig5a (.inr 3)))) =
        {4, 8, 9, 10} := by
  rw [pinnacleSet_eq_image_filter]; decide

theorem pinnacleSet_lamFig5a_swap_7_9_ne :
    pinnacleSet (SimpleGraph.generalizedPetersenGraph 5 2)
      (lamFig5a.trans (Equiv.swap (lamFig5a (.inl 0)) (lamFig5a (.inr 3)))) ≠
        {4, 9, 10} := by
  rw [pinnacleSet_lamFig5a_swap_7_9]; decide

end PetersenExample

/-! ### 3. Switching Labels Downward -/

section SwitchDown

/-- Swapping the labels of a pinnacle `w` (label `p ≥ 2`) and a non-adjacent non-pinnacle `x`
(label `p - 1`) replaces `p` by `p - 1` in the pinnacle set. -/
theorem pinnacleSet_swap_pred {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : VertexLabeling V) {p : ℕ} (hp2 : 2 ≤ p) (hp : p ∈ pinnacleSet G lam)
    (hp1 : p - 1 ∉ pinnacleSet G lam) {w x : V} (hw : labelVal lam w = p)
    (hx : labelVal lam x = p - 1) (hnadj : ¬G.Adj w x) :
    pinnacleSet G (lam.trans (Equiv.swap (lam w) (lam x))) =
      insert (p - 1) ((pinnacleSet G lam).erase p) := by
  let lam'' : VertexLabeling V := lam.trans (Equiv.swap (lam w) (lam x))
  have hw_pin : IsPinnacle G lam w := labelVal_mem_pinnacleSet_iff.mp (hw.symm ▸ hp)
  have hx_not : ¬IsPinnacle G lam x := fun h ↦ hp1 (hx ▸ labelVal_mem_pinnacleSet_iff.mpr h)
  have hw''_pin : IsPinnacle G lam'' w := by
    rw [isPinnacle_def]; intro u hadj
    have hux : u ≠ x := by rintro rfl; exact hnadj hadj
    rw [labelVal_swap_of_ne lam hadj.ne.symm hux, labelVal_swap_left, hx]
    have hlt := hw_pin.lt_of_adj hadj
    have hne : labelVal lam u ≠ p - 1 := fun h ↦ hux (labelVal_injective lam (h.trans hx.symm))
    omega
  have hx''_not : ¬IsPinnacle G lam'' x := by
    rw [isPinnacle_def] at hx_not ⊢; push Not at hx_not ⊢
    obtain ⟨u, hadj, hle⟩ := hx_not
    have hlt : labelVal lam x < labelVal lam u :=
      lt_of_le_of_ne hle (fun heq ↦ hadj.ne.symm (labelVal_injective lam heq.symm))
    have huw : u ≠ w := by rintro rfl; exact hnadj hadj.symm
    have hne : labelVal lam u ≠ p := fun h ↦ huw (labelVal_injective lam (h.trans hw.symm))
    refine ⟨u, hadj, ?_⟩
    rw [labelVal_swap_of_ne lam huw hadj.ne.symm, labelVal_swap_right, hw]; omega
  have hother : ∀ v : V, v ≠ w → v ≠ x → (IsPinnacle G lam'' v ↔ IsPinnacle G lam v) := by
    intro v hvw hvx; constructor
    · intro hv u hadj
      have hvu := hv.lt_of_adj hadj
      by_cases huw : u = w
      · subst huw; rw [labelVal_swap_left, hx, labelVal_swap_of_ne lam hvw hvx] at hvu
        have hne : labelVal lam v ≠ p := fun h ↦ hvw (labelVal_injective lam (h.trans hw.symm))
        rw [hw]; omega
      · by_cases hux : u = x
        · subst hux; rw [labelVal_swap_right, hw, labelVal_swap_of_ne lam hvw hvx] at hvu; omega
        · rw [labelVal_swap_of_ne lam huw hux, labelVal_swap_of_ne lam hvw hvx] at hvu; exact hvu
    · intro hv u hadj
      have hvu := hv.lt_of_adj hadj
      by_cases huw : u = w
      · subst huw
        exact False.elim (isIndepSet_preimagePinnacleSet G lam
          (mem_preimagePinnacleSet_iff.mpr hv) (mem_preimagePinnacleSet_iff.mpr hw_pin) hvw hadj)
      · by_cases hux : u = x
        · subst hux; rw [labelVal_swap_right, hw, labelVal_swap_of_ne lam hvw hvx]
          have hne : labelVal lam v ≠ p := fun h ↦ hvw (labelVal_injective lam (h.trans hw.symm))
          omega
        · rw [labelVal_swap_of_ne lam huw hux, labelVal_swap_of_ne lam hvw hvx]; exact hvu
  exact pinnacleSet_swap_eq_insert_erase G lam hp1 hw hx hw''_pin hx''_not hother

/-- Generalized downward pinnacle-set step: if `2 ≤ p_i`, `p_i - 1 ∉ P`, and the vertices labeled
`p_i` and `p_i - 1` under `lam` are non-adjacent, then `(P \ {p_i}) ∪ {p_i - 1}` is a pinnacle
set of `G`. -/
theorem downpinnacleset_general {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (lam : VertexLabeling V) {P : Finset ℕ} (hP : pinnacleSet G lam = P)
    (hcard : P.card = k) (i : Fin k) (h2 : 2 ≤ P.orderEmbOfFin hcard i)
    (hnot : P.orderEmbOfFin hcard i - 1 ∉ P) {w x : V}
    (hw : labelVal lam w = P.orderEmbOfFin hcard i)
    (hx : labelVal lam x = P.orderEmbOfFin hcard i - 1) (hnadj : ¬G.Adj w x) :
    IsPinnacleSet G
      (insert (P.orderEmbOfFin hcard i - 1) (P.erase (P.orderEmbOfFin hcard i))) := by
  have hp : P.orderEmbOfFin hcard i ∈ pinnacleSet G lam :=
    hP ▸ Finset.orderEmbOfFin_mem P hcard i
  refine ⟨lam.trans (Equiv.swap (lam w) (lam x)), ?_⟩
  rw [pinnacleSet_swap_pred G lam h2 hp (hP ▸ hnot) hw hx hnadj, hP]

/-- Downward pinnacle-set lemma with lower sentinel `p_0 = 2`: if `2 ≤ p_1`, `p_i - p_{i-1} > 1`,
and the vertices labeled `p_i` and `p_i - 1` under `lam` are non-adjacent, then
`(P \ {p_i}) ∪ {p_i - 1}` is a pinnacle set of `G`. -/
theorem downpinnacleset {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (lam : VertexLabeling V) {P : Finset ℕ} (hP : pinnacleSet G lam = P)
    (hcard : P.card = k) (i : Fin k)
    (hge2 : 2 ≤ P.orderEmbOfFin hcard ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩)
    (hgap : 1 < P.orderEmbOfFin hcard i -
      if hi0 : i.1 = 0 then 2 else P.orderEmbOfFin hcard ⟨i.1 - 1, by omega⟩)
    {w x : V} (hw : labelVal lam w = P.orderEmbOfFin hcard i)
    (hx : labelVal lam x = P.orderEmbOfFin hcard i - 1) (hnadj : ¬G.Adj w x) :
    IsPinnacleSet G
      (insert (P.orderEmbOfFin hcard i - 1) (P.erase (P.orderEmbOfFin hcard i))) := by
  let e := P.orderEmbOfFin hcard
  have h2 : 2 ≤ e i := le_trans hge2 (e.monotone (Nat.zero_le i.1))
  have hnot : e i - 1 ∉ P := by
    intro hmem
    have himg : e i - 1 ∈ Finset.univ.image e :=
      (Finset.image_orderEmbOfFin_univ P hcard).symm ▸ hmem
    rcases Finset.mem_image.mp himg with ⟨j, _, hj⟩
    by_cases hi0 : i.1 = 0
    · have hi_eq : i = ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩ := Fin.ext hi0
      have h0_le : e i ≤ e j := e.monotone (by rw [hi_eq]; exact Nat.zero_le j.1)
      omega
    · let prev : Fin k := ⟨i.1 - 1, by omega⟩
      have hgap' : 1 < e i - e prev := by simpa [hi0] using hgap
      have hprev_lt : prev < j := e.lt_iff_lt.mp (by rw [hj]; omega)
      have hj_lt : j < i := e.lt_iff_lt.mp (by rw [hj]; omega)
      have hp1 : prev.1 < j.1 := hprev_lt
      have hp2 : j.1 < i.1 := hj_lt
      dsimp [prev] at hp1; omega
  exact downpinnacleset_general lam hP hcard i h2 hnot hw hx hnadj

private lemma orderEmbOfFin_quad {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hcard : ({a, b, c, d} : Finset ℕ).card = 4) :
    ({a, b, c, d} : Finset ℕ).orderEmbOfFin hcard =
      fun i : Fin 4 ↦ if i = 0 then a else if i = 1 then b else if i = 2 then c else d := by
  refine (Finset.orderEmbOfFin_unique hcard (fun i ↦ ?_) (fun i j hij ↦ ?_)).symm
  · fin_cases i <;> simp
  · fin_cases i <;> fin_cases j <;> simp_all [Nat.lt_trans hab hbc, Nat.lt_trans hbc hcd,
      Nat.lt_trans (Nat.lt_trans hab hbc) hcd]

/-- Connected 10-vertex witness graph whose standard labeling has pinnacle set `{3, 6, 8, 10}`
and non-adjacent vertices labeled `3` and `2`, allowing transformation to `{2, 6, 8, 10}`. -/
def downExampleGraph : SimpleGraph (Fin 10) where
  Adj a b :=
    let f : Fin 10 → Fin 10 → Bool := fun x y ↦
      (x == 0 && y == 2) || (x == 0 && y == 5) || (x == 0 && y == 7) || (x == 0 && y == 9) ||
      (x == 1 && y == 5) || (x == 3 && y == 5) || (x == 4 && y == 5) ||
      (x == 6 && y == 7) || (x == 8 && y == 9)
    (f a b || f b a) = true
  symm := ⟨fun _ _ h ↦ (Bool.or_comm _ _).trans h⟩
  loopless := ⟨fun x h ↦ by fin_cases x <;> simp at h⟩

instance instDecidableRelDownExampleGraphAdj : DecidableRel downExampleGraph.Adj :=
  fun _ _ ↦ by dsimp [downExampleGraph]; infer_instance

/-- Standard vertex labeling `v ↦ v + 1` on `Fin 10`. -/
def downExampleLam : VertexLabeling (Fin 10) :=
  (Fin.castOrderIso (by decide : Fintype.card (Fin 10) = 10)).toEquiv

theorem downExampleGraph_connected : downExampleGraph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨0, fun v ↦ ?_⟩
  fin_cases v <;> first
    | exact SimpleGraph.Reachable.refl _
    | exact (by decide : downExampleGraph.Adj 0 _).reachable
    | exact (by decide : downExampleGraph.Adj 0 5).reachable.trans
        (by decide : downExampleGraph.Adj 5 _).reachable
    | exact (by decide : downExampleGraph.Adj 0 7).reachable.trans
        (by decide : downExampleGraph.Adj 7 _).reachable
    | exact (by decide : downExampleGraph.Adj 0 9).reachable.trans
        (by decide : downExampleGraph.Adj 9 _).reachable

theorem pinnacleSet_downExampleGraph :
    pinnacleSet downExampleGraph downExampleLam = {3, 6, 8, 10} := by
  rw [pinnacleSet_eq_image_filter]; decide

theorem downExampleGraph_not_adj_two_one : ¬downExampleGraph.Adj 2 1 := by decide

/-- Witness for transforming `{3, 6, 8, 10}` into `{2, 6, 8, 10}` via `downpinnacleset_general`. -/
theorem isPinnacleSet_downExample_transformed :
    IsPinnacleSet downExampleGraph {2, 6, 8, 10} := by
  have hP := pinnacleSet_downExampleGraph
  have hcard : ({3, 6, 8, 10} : Finset ℕ).card = 4 := by decide
  have he := orderEmbOfFin_quad (by decide : 3 < 6) (by decide : 6 < 8)
    (by decide : 8 < 10) hcard
  have h0 : ({3, 6, 8, 10} : Finset ℕ).orderEmbOfFin hcard 0 = 3 := by rw [he]; rfl
  have hw : labelVal downExampleLam 2 = ({3, 6, 8, 10} : Finset ℕ).orderEmbOfFin hcard 0 := by
    rw [h0]; decide
  have hx : labelVal downExampleLam 1 = ({3, 6, 8, 10} : Finset ℕ).orderEmbOfFin hcard 0 - 1 := by
    rw [h0]; decide
  have hres := downpinnacleset_general downExampleLam hP hcard 0 (by rw [h0]; decide)
    (by rw [h0]; decide) hw hx downExampleGraph_not_adj_two_one
  have hset : insert (({3, 6, 8, 10} : Finset ℕ).orderEmbOfFin hcard 0 - 1)
      (({3, 6, 8, 10} : Finset ℕ).erase (({3, 6, 8, 10} : Finset ℕ).orderEmbOfFin hcard 0)) =
      {2, 6, 8, 10} := by rw [h0]; decide
  exact hset ▸ hres

end SwitchDown

/-! ### 4. Ordered Tree Partitions and Labelings (`otp1` and `otp2`) -/

section OTP

section OTP1Aux

private lemma exists_adj_lt_of_not_isPinnacle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {lam : VertexLabeling V} {v : V} (hv : ¬IsPinnacle G lam v) :
    ∃ u : V, G.Adj v u ∧ labelVal lam v < labelVal lam u := by
  rw [isPinnacle_def] at hv; push Not at hv
  obtain ⟨u, hadj, hle⟩ := hv
  exact ⟨u, hadj, lt_of_le_of_ne hle (fun h ↦ hadj.ne (labelVal_injective lam h))⟩

private noncomputable def otpParent {V : Type*} [Fintype V] (G : SimpleGraph V)
    (lam : VertexLabeling V) {k : ℕ} (r : Fin k → V) (v : V) : V := by
  classical
  exact if hv : IsPinnacle G lam v then v
  else if hex : ∃ i : Fin k, G.Adj v (r i) then
    r ((Finset.univ.filter fun i ↦ G.Adj v (r i)).min'
      ⟨Classical.choose hex, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec hex⟩⟩)
  else
    Classical.choose (exists_adj_lt_of_not_isPinnacle hv)

private lemma otpParent_adj {V : Type*} [Fintype V] {G : SimpleGraph V}
    {lam : VertexLabeling V} {k : ℕ} {r : Fin k → V} {v : V} (hv : ¬IsPinnacle G lam v) :
    G.Adj v (otpParent G lam r v) := by
  classical
  simp only [otpParent, hv, ↓reduceDIte]
  split_ifs with hex
  · set S := Finset.univ.filter fun i ↦ G.Adj v (r i)
    have hne : S.Nonempty :=
      ⟨Classical.choose hex, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec hex⟩⟩
    exact (Finset.mem_filter.mp (Finset.min'_mem S hne)).2
  · exact (Classical.choose_spec (exists_adj_lt_of_not_isPinnacle hv)).1

private lemma otpParent_spec {V : Type*} [Fintype V] {G : SimpleGraph V}
    {lam : VertexLabeling V} {k : ℕ} (r : Fin k → V)
    (hr_pin : ∀ i, IsPinnacle G lam (r i)) {v : V} (hv : ¬IsPinnacle G lam v) :
    G.Adj v (otpParent G lam r v) ∧ labelVal lam v < labelVal lam (otpParent G lam r v) := by
  classical
  refine ⟨otpParent_adj hv, ?_⟩
  simp only [otpParent, hv, ↓reduceDIte]
  split_ifs with hex
  · set S := Finset.univ.filter fun i ↦ G.Adj v (r i)
    have hne : S.Nonempty :=
      ⟨Classical.choose hex, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec hex⟩⟩
    exact (hr_pin _).lt_of_adj (Finset.mem_filter.mp (Finset.min'_mem S hne)).2.symm
  · exact (Classical.choose_spec (exists_adj_lt_of_not_isPinnacle hv)).2

private lemma otpParent_adj_root {V : Type*} [Fintype V] {G : SimpleGraph V}
    {lam : VertexLabeling V} {k : ℕ} (r : Fin k → V)
    (hr_pin : ∀ i, IsPinnacle G lam (r i)) {u : V} (hex : ∃ i : Fin k, G.Adj u (r i)) :
    ∃ h : Fin k, otpParent G lam r u = r h ∧ G.Adj u (r h) ∧ ∀ j, G.Adj u (r j) → h ≤ j := by
  classical
  have hu : ¬IsPinnacle G lam u := fun hpin ↦ by
    obtain ⟨i, hadj⟩ := hex
    have h1 := hpin.lt_of_adj hadj; have h2 := (hr_pin i).lt_of_adj hadj.symm; omega
  let S := Finset.univ.filter fun i ↦ G.Adj u (r i)
  have hSne : S.Nonempty :=
    ⟨Classical.choose hex, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Classical.choose_spec hex⟩⟩
  let h := S.min' hSne
  refine ⟨h, ?_, (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2, fun j hj ↦
    Finset.min'_le S j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)⟩
  simp only [otpParent, hu, ↓reduceDIte, hex, ↓reduceDIte]; rfl

private def otpForest {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : VertexLabeling V)
    {k : ℕ} (r : Fin k → V) : SimpleGraph V where
  Adj u v :=
    (¬IsPinnacle G lam u ∧ otpParent G lam r u = v) ∨
      (¬IsPinnacle G lam v ∧ otpParent G lam r v = u)
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ by
    rcases h with ⟨hu, heq⟩ | ⟨hu, heq⟩ <;> exact (otpParent_adj hu).ne heq.symm⟩

private lemma otpForest_le {V : Type*} [Fintype V] {G : SimpleGraph V}
    {lam : VertexLabeling V} {k : ℕ} {r : Fin k → V} :
    otpForest G lam r ≤ G := fun _ _ huv ↦ by
  rcases huv with ⟨hu, rfl⟩ | ⟨hv, rfl⟩
  · exact otpParent_adj hu
  · exact (otpParent_adj hv).symm

private lemma otpForest_isAcyclic {V : Type*} [Fintype V] {G : SimpleGraph V}
    {lam : VertexLabeling V} {k : ℕ} (r : Fin k → V) (hr_pin : ∀ i, IsPinnacle G lam (r i)) :
    (otpForest G lam r).IsAcyclic := by
  refine SimpleGraph.isAcyclic_of_forall_adj_le_eq
    (fun v ↦ Fintype.card V - labelVal lam v) ?_
  intro v u w hvu hvw hu_le hw_le
  have hv_le := labelVal_le lam v
  have hu_le' := labelVal_le lam u
  have hw_le' := labelVal_le lam w
  have hpu : ¬IsPinnacle G lam v ∧ otpParent G lam r v = u := by
    rcases hvu with h | ⟨hu, rfl⟩
    · exact h
    · exfalso; have hlt := (otpParent_spec r hr_pin hu).2; omega
  have hpw : ¬IsPinnacle G lam v ∧ otpParent G lam r v = w := by
    rcases hvw with h | ⟨hw, rfl⟩
    · exact h
    · exfalso; have hlt := (otpParent_spec r hr_pin hw).2; omega
  exact hpu.2.symm.trans hpw.2

private noncomputable def otpRootOf {V : Type*} [Fintype V] {G : SimpleGraph V}
    (lam : VertexLabeling V) [DecidablePred (IsPinnacle G lam)]
    {k : ℕ} (r : Fin k → V) (hr_pin : ∀ i, IsPinnacle G lam (r i))
    (hr_surj : ∀ v, IsPinnacle G lam v → ∃ i, r i = v) (v : V) : Fin k :=
  if hp : IsPinnacle G lam v then
    Classical.choose (hr_surj v hp)
  else
    otpRootOf lam r hr_pin hr_surj (otpParent G lam r v)
termination_by Fintype.card V - labelVal lam v
decreasing_by
  have hlt := (otpParent_spec r hr_pin hp).2
  have hle := labelVal_le lam (otpParent G lam r v); omega

private lemma otpRootOf_eq_of_root {V : Type*} [Fintype V] {G : SimpleGraph V}
    {lam : VertexLabeling V} [DecidablePred (IsPinnacle G lam)]
    {k : ℕ} {r : Fin k → V} (hr_pin : ∀ i, IsPinnacle G lam (r i))
    (hr_inj : Function.Injective r) (hr_surj : ∀ v, IsPinnacle G lam v → ∃ i, r i = v)
    (i : Fin k) :
    otpRootOf lam r hr_pin hr_surj (r i) = i := by
  rw [otpRootOf]; simp only [hr_pin i, ↓reduceDIte]
  exact hr_inj (Classical.choose_spec (hr_surj (r i) (hr_pin i)))

private lemma otpRootOf_of_not_isPinnacle {V : Type*} [Fintype V] {G : SimpleGraph V}
    {lam : VertexLabeling V} [DecidablePred (IsPinnacle G lam)]
    {k : ℕ} {r : Fin k → V} (hr_pin : ∀ i, IsPinnacle G lam (r i))
    (hr_surj : ∀ v, IsPinnacle G lam v → ∃ i, r i = v) {v : V} (hv : ¬IsPinnacle G lam v) :
    otpRootOf lam r hr_pin hr_surj v =
      otpRootOf lam r hr_pin hr_surj (otpParent G lam r v) := by
  rw [otpRootOf]; simp only [hv, ↓reduceDIte]

private lemma labelVal_le_rootOf_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    {lam : VertexLabeling V} [DecidablePred (IsPinnacle G lam)]
    {k : ℕ} {r : Fin k → V} (hr_pin : ∀ i, IsPinnacle G lam (r i))
    (hr_surj : ∀ v, IsPinnacle G lam v → ∃ i, r i = v) :
    ∀ (n : ℕ) (v : V), Fintype.card V - labelVal lam v = n →
      labelVal lam v ≤ labelVal lam (r (otpRootOf lam r hr_pin hr_surj v)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v hn
    by_cases hp : IsPinnacle G lam v
    · rw [otpRootOf]; simp only [hp, ↓reduceDIte]; rw [Classical.choose_spec (hr_surj v hp)]
    · rw [otpRootOf_of_not_isPinnacle hr_pin hr_surj hp]
      have hlt := (otpParent_spec r hr_pin hp).2
      have hle := labelVal_le lam (otpParent G lam r v)
      exact le_trans (le_of_lt hlt)
        (ih _ (by omega) (otpParent G lam r v) rfl)

private lemma otpSubgraph_reachable_aux {V : Type*} [Fintype V] {G : SimpleGraph V}
    {lam : VertexLabeling V} [DecidablePred (IsPinnacle G lam)]
    {k : ℕ} {r : Fin k → V} (hr_pin : ∀ i, IsPinnacle G lam (r i))
    (hr_surj : ∀ v, IsPinnacle G lam v → ∃ i, r i = v)
    (T : Fin k → G.Subgraph)
    (hT_verts : ∀ i v, v ∈ (T i).verts ↔ otpRootOf lam r hr_pin hr_surj v = i)
    (hT_adj : ∀ i u v, (T i).Adj u v ↔
      (otpForest G lam r).Adj u v ∧
        otpRootOf lam r hr_pin hr_surj u = i ∧ otpRootOf lam r hr_pin hr_surj v = i) :
    ∀ (n : ℕ) (v : V) (i : Fin k) (hv : v ∈ (T i).verts) (hr : r i ∈ (T i).verts),
      Fintype.card V - labelVal lam v = n →
      (T i).coe.Reachable ⟨v, hv⟩ ⟨r i, hr⟩ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro v i hv hr hn
    by_cases hp : IsPinnacle G lam v
    · have hri : r i = v := by
        have h1 : otpRootOf lam r hr_pin hr_surj v = i := (hT_verts i v).mp hv
        rw [otpRootOf] at h1; simp only [hp, ↓reduceDIte] at h1
        rw [← h1]; exact Classical.choose_spec (hr_surj v hp)
      rw [show (⟨v, hv⟩ : (T i).verts) = ⟨r i, hr⟩ from Subtype.ext hri.symm]
    · have hp_mem : otpParent G lam r v ∈ (T i).verts := by
        rw [hT_verts, ← otpRootOf_of_not_isPinnacle hr_pin hr_surj hp]
        exact (hT_verts i v).mp hv
      have hadj : (T i).coe.Adj ⟨v, hv⟩ ⟨otpParent G lam r v, hp_mem⟩ := by
        change (T i).Adj v (otpParent G lam r v); rw [hT_adj]
        exact ⟨Or.inl ⟨hp, rfl⟩, (hT_verts i v).mp hv, (hT_verts i _).mp hp_mem⟩
      have hlt := (otpParent_spec r hr_pin hp).2
      have hle := labelVal_le lam (otpParent G lam r v)
      exact hadj.reachable.trans (ih _ (by omega) (otpParent G lam r v) i hp_mem hr rfl)

end OTP1Aux

/-- Given a labeled graph `(G, lam)` with pinnacle set `Q` of size `k`, there exists an ordered
tree partition `P` of `G` whose roots have labels `q_0 < ... < q_{k-1}` and whose cumulative tree
sizes satisfy `∑_{j ≤ i} |V(T_j)| ≤ q_i` for every `i`. -/
theorem otp1_exact {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : VertexLabeling V)
    {Q : Finset ℕ} (hQ : pinnacleSet G lam = Q) {k : ℕ} (hcard : Q.card = k) :
    ∃ P : OrderedTreePartition G k,
      (∀ i : Fin k, labelVal lam (P.root i) = Q.orderEmbOfFin hcard i) ∧
      (∀ i : Fin k,
        (∑ j ∈ Finset.univ.filter (· ≤ i), (P.partFinset j).card) ≤
          Q.orderEmbOfFin hcard i) := by
  classical
  let eQ := Q.orderEmbOfFin hcard
  have hr_bounds : ∀ i : Fin k, 1 ≤ eQ i ∧ eQ i ≤ Fintype.card V := fun i ↦
    Finset.mem_Icc.mp (pinnacleSet_subset_Icc G lam (hQ ▸ Finset.orderEmbOfFin_mem Q hcard i))
  let r : Fin k → V := fun i ↦ vertexOfLabel lam (hr_bounds i).1 (hr_bounds i).2
  have hr_val : ∀ i : Fin k, labelVal lam (r i) = eQ i := fun i ↦ labelVal_vertexOfLabel lam _ _
  have hr_pin : ∀ i : Fin k, IsPinnacle G lam (r i) := fun i ↦ by
    rw [← labelVal_mem_pinnacleSet_iff, hr_val, hQ]
    exact Finset.orderEmbOfFin_mem Q hcard i
  have hr_inj : Function.Injective r := fun i j hij ↦ by
    apply eQ.injective; rw [← hr_val i, ← hr_val j, hij]
  have hr_surj : ∀ v : V, IsPinnacle G lam v → ∃ i : Fin k, r i = v := fun v hv ↦ by
    have himg : labelVal lam v ∈ Finset.univ.image eQ :=
      (Finset.image_orderEmbOfFin_univ Q hcard).symm ▸ (hQ ▸ labelVal_mem_pinnacleSet_iff.mpr hv)
    rcases Finset.mem_image.mp himg with ⟨i, _, hi⟩
    refine ⟨i, labelVal_injective lam ?_⟩; rw [hr_val, hi]
  let rootOf : V → Fin k := otpRootOf lam r hr_pin hr_surj
  let F := otpForest G lam r
  have hF_le : F ≤ G := otpForest_le
  have hF_acyc : F.IsAcyclic := otpForest_isAcyclic r hr_pin
  let T : Fin k → G.Subgraph := fun i ↦
    { verts := {v : V | rootOf v = i}
      Adj := fun u v ↦ F.Adj u v ∧ rootOf u = i ∧ rootOf v = i
      adj_sub := fun h ↦ hF_le h.1
      edge_vert := fun h ↦ h.2.1
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩ }
  have hT_verts : ∀ i v, v ∈ (T i).verts ↔ rootOf v = i := fun _ _ ↦ Iff.rfl
  have hT_adj : ∀ i u v, (T i).Adj u v ↔ F.Adj u v ∧ rootOf u = i ∧ rootOf v = i :=
    fun _ _ _ ↦ Iff.rfl
  have hroot_mem : ∀ i : Fin k, r i ∈ (T i).verts :=
    fun i ↦ otpRootOf_eq_of_root hr_pin hr_inj hr_surj i
  let P : OrderedTreePartition G k :=
    { tree := T
      root := r
      isTree := fun i ↦ by
        rw [SimpleGraph.isTree_iff]
        refine ⟨?_, hF_acyc.comap ⟨Subtype.val, fun h ↦ h.1⟩ Subtype.val_injective⟩
        rw [SimpleGraph.connected_iff_exists_forall_reachable]
        refine ⟨⟨r i, hroot_mem i⟩, fun ⟨v, hv⟩ ↦ ?_⟩
        exact (otpSubgraph_reachable_aux hr_pin hr_surj T hT_verts hT_adj _ v i hv
          (hroot_mem i) rfl).symm
      root_mem := hroot_mem
      roots_indep := by
        rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ huv hadj
        exact isIndepSet_preimagePinnacleSet G lam
          (mem_preimagePinnacleSet_iff.mpr (hr_pin i))
          (mem_preimagePinnacleSet_iff.mpr (hr_pin j)) huv hadj
      pairwise_disjoint := fun i j hij ↦ Set.disjoint_left.mpr fun v hvi hvj ↦
        hij ((hT_verts i v).mp hvi |>.symm.trans ((hT_verts j v).mp hvj))
      iUnion_eq_univ := by
        ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]; exact ⟨rootOf v, rfl⟩
      adj_root_spec := by
        intro u hex
        obtain ⟨h, hpar, hadj_h, hmin⟩ := otpParent_adj_root r hr_pin hex
        have hu_np : ¬IsPinnacle G lam u := fun hpin ↦ by
          obtain ⟨i, hadj_i⟩ := hex
          have h1 := hpin.lt_of_adj hadj_i; have h2 := (hr_pin i).lt_of_adj hadj_i.symm; omega
        have hroot_u : rootOf u = h := by
          change otpRootOf lam r hr_pin hr_surj u = h
          rw [otpRootOf_of_not_isPinnacle hr_pin hr_surj hu_np, hpar]
          exact otpRootOf_eq_of_root hr_pin hr_inj hr_surj h
        refine ⟨h, hadj_h, hmin, ?_⟩
        rw [hT_adj]; exact ⟨Or.inr ⟨hu_np, hpar⟩, hroot_mem h, hroot_u⟩ }
  refine ⟨P, hr_val, fun i ↦ ?_⟩
  let filt := Finset.univ.filter (· ≤ i)
  have hsum_eq : ∑ j ∈ filt, (P.partFinset j).card = (filt.biUnion P.partFinset).card :=
    (Finset.card_biUnion (fun a _ b _ hab ↦ P.pairwise_disjoint_partFinset hab)).symm
  rw [hsum_eq, ← Finset.card_image_of_injective (filt.biUnion P.partFinset)
    (labelVal_injective lam)]
  have hsub : (filt.biUnion P.partFinset).image (labelVal lam) ⊆ Finset.Icc 1 (eQ i) := by
    intro q hq
    rcases Finset.mem_image.mp hq with ⟨v, hv, rfl⟩
    rcases Finset.mem_biUnion.mp hv with ⟨j, hj, hvj⟩
    have hj_le : j ≤ i := (Finset.mem_filter.mp hj).2
    have hroot_v : rootOf v = j := (P.mem_partFinset_iff).mp hvj
    have hle_j : labelVal lam v ≤ labelVal lam (r j) := by
      rw [← hroot_v]; exact labelVal_le_rootOf_aux hr_pin hr_surj _ v rfl
    exact Finset.mem_Icc.mpr ⟨labelVal_pos lam v,
      le_trans hle_j (by rw [hr_val]; exact eQ.monotone hj_le)⟩
  calc ((filt.biUnion P.partFinset).image (labelVal lam)).card
      ≤ (Finset.Icc 1 (eQ i)).card := Finset.card_le_card hsub
    _ = eQ i := by rw [Nat.card_Icc]; omega

/-- Given a labeled graph `(G, lam)` with pinnacle set `Q` of size `k`, there exists an ordered
tree partition `P` of `G` whose cumulative tree sizes satisfy `∑_{j ≤ i} |V(T_j)| ≤ q_i` for
every `i`. -/
theorem otp1 {V : Type*} [Fintype V] (G : SimpleGraph V) (lam : VertexLabeling V)
    {Q : Finset ℕ} (hQ : pinnacleSet G lam = Q) {k : ℕ} (hcard : Q.card = k) :
    ∃ P : OrderedTreePartition G k,
      ∀ i : Fin k,
        (∑ j ∈ Finset.univ.filter (· ≤ i), (P.partFinset j).card) ≤
          Q.orderEmbOfFin hcard i :=
  let ⟨P, _, h⟩ := otp1_exact G lam hQ hcard
  ⟨P, h⟩

/-- The cumulative vertex-count prefix sum `∑_{j ≤ i} |V(T_j)|` of an ordered tree partition. -/
noncomputable def otpPrefixSum {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (P : OrderedTreePartition G k) (i : Fin k) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· ≤ i), (P.partFinset j).card

theorem otpPrefixSum_def {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (P : OrderedTreePartition G k) (i : Fin k) :
    otpPrefixSum P i = ∑ j ∈ Finset.univ.filter (· ≤ i), (P.partFinset j).card := rfl

/-- The strict prefix sum `∑_{j < i} |V(T_j)|` of an ordered tree partition. -/
noncomputable def otpPrevSum {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (P : OrderedTreePartition G k) (i : Fin k) : ℕ :=
  ∑ j ∈ Finset.univ.filter (· < i), (P.partFinset j).card

theorem otpPrevSum_def {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (P : OrderedTreePartition G k) (i : Fin k) :
    otpPrevSum P i = ∑ j ∈ Finset.univ.filter (· < i), (P.partFinset j).card := rfl

theorem otpPrevSum_add_card_eq_otpPrefixSum {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (P : OrderedTreePartition G k) (i : Fin k) :
    otpPrevSum P i + (P.partFinset i).card = otpPrefixSum P i := by
  classical
  have hfilt : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    exact le_iff_eq_or_lt
  rw [otpPrefixSum_def, otpPrevSum_def, hfilt, Finset.sum_insert (by simp), add_comm]

theorem otpPrefixSum_le_otpPrevSum_of_lt {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (P : OrderedTreePartition G k) {i j : Fin k} (hij : i < j) :
    otpPrefixSum P i ≤ otpPrevSum P j := by
  rw [otpPrefixSum_def, otpPrevSum_def]
  refine Finset.sum_le_sum_of_subset fun l hl ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hl ⊢
  exact lt_of_le_of_lt hl hij

theorem otpPrefixSum_strictMono {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (P : OrderedTreePartition G k) : StrictMono (otpPrefixSum P) := fun _ j hij ↦ by
  have hle := otpPrefixSum_le_otpPrevSum_of_lt P hij
  have hpos := Finset.card_pos.mpr (P.nonempty_partFinset j)
  have hadd := otpPrevSum_add_card_eq_otpPrefixSum P j; omega

theorem otpPrefixSum_pos {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (P : OrderedTreePartition G k) (i : Fin k) : 0 < otpPrefixSum P i := by
  have hpos := Finset.card_pos.mpr (P.nonempty_partFinset i)
  have hadd := otpPrevSum_add_card_eq_otpPrefixSum P i; omega

theorem otpPrefixSum_le_card {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (P : OrderedTreePartition G k) (i : Fin k) : otpPrefixSum P i ≤ Fintype.card V := by
  rw [otpPrefixSum_def, ← P.sum_card_partFinset]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)

private lemma exists_labeling_of_treeRoots {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (P : OrderedTreePartition G k) (c : ∀ l : Fin k, (P.tree l).verts) :
    ∃ lam : VertexLabeling V,
      (∀ (l : Fin k) (v : V), v ∈ P.partFinset l →
        otpPrevSum P l + 1 ≤ labelVal lam v ∧ labelVal lam v ≤ otpPrefixSum P l) ∧
      (∀ l : Fin k, labelVal lam (c l).1 = otpPrefixSum P l) ∧
      (∀ (l : Fin k) (v : V), v ∈ (P.tree l).verts → v ≠ (c l).1 → ¬IsPinnacle G lam v) ∧
      (∀ l : Fin k, (c l).1 = P.root l → IsPinnacle G lam (P.root l)) := by
  classical
  let L : Fin k → Finset ℕ := fun l ↦ Finset.Icc (otpPrevSum P l + 1) (otpPrefixSum P l)
  have hL_card : ∀ l : Fin k, (L l).card = (P.partFinset l).card := fun l ↦ by
    have hadd := otpPrevSum_add_card_eq_otpPrefixSum P l
    dsimp [L]; rw [Nat.card_Icc]; omega
  have htree_card : ∀ l : Fin k, Fintype.card (P.tree l).verts = (P.partFinset l).card := fun l ↦ by
    rw [Fintype.card_subtype]; congr 1; ext v; simp
  have hL_sub : ∀ l : Fin k, L l ⊆ Finset.Icc 1 (Fintype.card V) := fun l x hx ↦ by
    rcases Finset.mem_Icc.mp hx with ⟨hx1, hx2⟩
    exact Finset.mem_Icc.mpr ⟨by omega, le_trans hx2 (otpPrefixSum_le_card P l)⟩
  have hL_disj_lt : ∀ {a b : Fin k}, a < b → Disjoint (L a) (L b) := fun {a b} hab ↦ by
    rw [Finset.disjoint_left]; intro x hxa hxb
    have h1 := (Finset.mem_Icc.mp hxa).2; have h2 := (Finset.mem_Icc.mp hxb).1
    have hpre := otpPrefixSum_le_otpPrevSum_of_lt P hab; omega
  have hL_disj : Pairwise fun l₁ l₂ ↦ Disjoint (L l₁) (L l₂) := fun l₁ l₂ hne ↦ by
    rcases lt_trichotomy l₁ l₂ with h | rfl | h
    · exact hL_disj_lt h
    · exact absurd rfl hne
    · exact (hL_disj_lt h).symm
  have hex_basic : ∀ l : Fin k,
      ∃ f : (P.tree l).verts ↪ L l, IsBasicLabeling (P.tree l).coe (L l) {c l} f := fun l ↦
    exists_isBasicLabeling (P.tree l).coe (L l) {c l}
      (fun v ↦ ⟨c l, Finset.mem_singleton_self _, (P.isTree l).connected (c l) v⟩)
      (by rw [htree_card, hL_card])
  choose f hf using hex_basic
  let rawVal : V → ℕ := fun v ↦ (f (P.partOf v) ⟨v, P.mem_tree_partOf v⟩ : ℕ)
  have hcast : ∀ {l₁ l₂ : Fin k} (h : l₁ = l₂) {u : V}
      (h₁ : u ∈ (P.tree l₁).verts) (h₂ : u ∈ (P.tree l₂).verts),
      (f l₁ ⟨u, h₁⟩ : ℕ) = (f l₂ ⟨u, h₂⟩ : ℕ) := by rintro l₁ _ rfl u h₁ h₂; rfl
  have hraw_eq_on : ∀ (l : Fin k) (u : (P.tree l).verts), rawVal u.1 = (f l u : ℕ) :=
    fun l u ↦ hcast ((P.partOf_eq_iff).mpr u.2) _ _
  have hraw_mem_L : ∀ l v, v ∈ (P.tree l).verts → rawVal v ∈ L l := fun l v hv ↦ by
    rw [hraw_eq_on l ⟨v, hv⟩]; exact (f l ⟨v, hv⟩).2
  have hraw_mem_Icc : ∀ v : V, rawVal v ∈ Finset.Icc 1 (Fintype.card V) :=
    fun v ↦ hL_sub (P.partOf v) (f (P.partOf v) ⟨v, P.mem_tree_partOf v⟩).2
  have hraw_inj : Function.Injective rawVal := fun u v huv ↦ by
    have hpart : P.partOf u = P.partOf v := by
      by_contra hne
      exact Finset.disjoint_left.mp (hL_disj hne)
        (hraw_mem_L (P.partOf u) u (P.mem_tree_partOf u))
        (huv ▸ hraw_mem_L (P.partOf v) v (P.mem_tree_partOf v))
    let l := P.partOf u
    have hu_in : u ∈ (P.tree l).verts := P.mem_tree_partOf u
    have hv_in : v ∈ (P.tree l).verts := (P.partOf_eq_iff).mp hpart.symm
    have hfeq : (f l ⟨u, hu_in⟩ : ℕ) = (f l ⟨v, hv_in⟩ : ℕ) := by
      rw [← hraw_eq_on l ⟨u, hu_in⟩, ← hraw_eq_on l ⟨v, hv_in⟩, huv]
    exact congrArg Subtype.val ((f l).injective (Subtype.ext hfeq))
  let toFin : V → Fin (Fintype.card V) := fun v ↦
    ⟨rawVal v - 1, by have hm := Finset.mem_Icc.mp (hraw_mem_Icc v); omega⟩
  have htoFin_inj : Function.Injective toFin := fun u v huv ↦ by
    apply hraw_inj
    have hu1 := (Finset.mem_Icc.mp (hraw_mem_Icc u)).1
    have hv1 := (Finset.mem_Icc.mp (hraw_mem_Icc v)).1
    have h1 := congrArg Fin.val huv; dsimp [toFin] at h1; omega
  let lam : VertexLabeling V := Equiv.ofBijective toFin
    ((Fintype.bijective_iff_injective_and_card toFin).mpr ⟨htoFin_inj, by simp⟩)
  have hlabelVal : ∀ v : V, labelVal lam v = rawVal v := fun v ↦ by
    have hv1 := (Finset.mem_Icc.mp (hraw_mem_Icc v)).1
    change (toFin v).1 + 1 = rawVal v; dsimp [toFin]; omega
  have hL_max : ∀ l : Fin k,
      (L l).max' ⟨otpPrefixSum P l, Finset.mem_Icc.mpr ⟨by
        have hpos := Finset.card_pos.mpr (P.nonempty_partFinset l)
        have hadd := otpPrevSum_add_card_eq_otpPrefixSum P l; omega, le_rfl⟩⟩ =
        otpPrefixSum P l := fun l ↦ by
    apply le_antisymm
    · exact Finset.max'_le (L l) _ _ fun _ hx ↦ (Finset.mem_Icc.mp hx).2
    · apply Finset.le_max'
      have hpos := Finset.card_pos.mpr (P.nonempty_partFinset l)
      have hadd := otpPrevSum_add_card_eq_otpPrefixSum P l
      exact Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩
  refine ⟨lam, ?_, ?_, ?_, ?_⟩
  · intro l v hv; rw [hlabelVal]
    exact Finset.mem_Icc.mp (hraw_mem_L l v ((P.mem_partFinset_iff).mp hv))
  · intro l
    rw [hlabelVal, hraw_eq_on l (c l), (hf l).apply_eq_max'_of_singleton
      (fun v ↦ ⟨c l, Finset.mem_singleton_self _, (P.isTree l).connected (c l) v⟩)]
    exact hL_max l
  · intro l v hv hne hpin
    have hnot : (⟨v, hv⟩ : (P.tree l).verts) ∉ ({c l} : Finset _) := by
      simp only [Finset.mem_singleton]; exact fun heq ↦ hne (congrArg Subtype.val heq)
    obtain ⟨u, hadj_tree, hlt⟩ := (hf l).exists_adj_gt_of_notMem
      (fun w ↦ ⟨c l, Finset.mem_singleton_self _, (P.isTree l).connected (c l) w⟩) hnot
    have hlt_lam : labelVal lam v < labelVal lam u.1 := by
      rw [hlabelVal, hlabelVal, hraw_eq_on l ⟨v, hv⟩, hraw_eq_on l u]; exact hlt
    have hgt := hpin.lt_of_adj hadj_tree.adj_sub; omega
  · intro l hc
    rw [isPinnacle_def]; intro w hadj
    let j := P.partOf w
    have hw_mem : w ∈ (P.tree j).verts := P.mem_tree_partOf w
    have hw_child : P.IsChildIn j (P.root j) w := by
      by_contra hnot; exact orderedTreePartition_not_child_not_adj P hw_mem hnot l hadj.symm
    have hj_le : j ≤ l := by
      by_contra hlt
      exact orderedTreePartition_child_not_adj_lt P hw_child (lt_of_not_ge hlt) hadj.symm
    rcases eq_or_lt_of_le hj_le with rfl | hjl
    · have hne_c : (⟨w, hw_mem⟩ : (P.tree j).verts) ≠ c j := fun heq ↦
        hadj.ne (hc ▸ (congrArg Subtype.val heq).symm)
      have hlt := (hf j).lt_of_ne_singleton
        (fun u ↦ ⟨c j, Finset.mem_singleton_self _, (P.isTree j).connected (c j) u⟩) hne_c
      have hc_val : labelVal lam (P.root j) = (f j (c j) : ℕ) := by
        rw [← hc, hlabelVal, hraw_eq_on j (c j)]
      rw [hc_val, hlabelVal, hraw_eq_on j ⟨w, hw_mem⟩]; exact hlt
    · have hw_le : labelVal lam w ≤ otpPrefixSum P j := by
        rw [hlabelVal]; exact (Finset.mem_Icc.mp (hraw_mem_L j w hw_mem)).2
      have hroot_val : labelVal lam (P.root l) = otpPrefixSum P l := by
        rw [← hc, hlabelVal, hraw_eq_on l (c l), (hf l).apply_eq_max'_of_singleton
          (fun u ↦ ⟨c l, Finset.mem_singleton_self _, (P.isTree l).connected (c l) u⟩)]
        exact hL_max l
      have hlt_pre := otpPrefixSum_strictMono P hjl; omega

/-- Every ordered tree partition `P` admits a vertex labeling whose pinnacle set is the image of
`otpPrefixSum P`, with each root `P.root i` receiving label `otpPrefixSum P i` and each part
`P.partFinset i` receiving labels in `[otpPrevSum P i + 1, otpPrefixSum P i]`. -/
theorem otp2 {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (P : OrderedTreePartition G k) :
    ∃ lam : VertexLabeling V,
      pinnacleSet G lam = Finset.univ.image (otpPrefixSum P) ∧
      (∀ i : Fin k, labelVal lam (P.root i) = otpPrefixSum P i) ∧
      (∀ (i : Fin k) (v : V), v ∈ P.partFinset i →
        (∑ j ∈ Finset.univ.filter (· < i), (P.partFinset j).card) + 1 ≤ labelVal lam v ∧
          labelVal lam v ≤ otpPrefixSum P i) := by
  let c : ∀ l : Fin k, (P.tree l).verts := fun l ↦ ⟨P.root l, P.root_mem l⟩
  obtain ⟨lam, hrange, hroot_c, hnot_pin, hpin_c⟩ := exists_labeling_of_treeRoots P c
  refine ⟨lam, ?_, hroot_c, hrange⟩
  ext q; simp only [mem_pinnacleSet_iff, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨v, hqv, hv⟩
    let l := P.partOf v
    have hveq : v = (c l).1 := by
      by_contra hne; exact hnot_pin l v (P.mem_tree_partOf v) hne hv
    exact ⟨l, by rw [← hqv, hveq]; exact (hroot_c l).symm⟩
  · rintro ⟨i, rfl⟩; exact ⟨P.root i, hroot_c i, hpin_c i rfl⟩

end OTP

/-! ### 5. Dropping Pinnacles via Ordered Tree Partitions (`bigthm3` and Fig. 7/8) -/

section BigThm3

/-- If an ordered tree partition `P` satisfies `otpPrefixSum P ≤ Q.orderEmbOfFin hcard` and some
vertex in `T_i` is adjacent in `G` to a vertex in `T_j` with `i < j`, then `Q.erase (eQ i)` is
also a pinnacle set of `G`. -/
theorem otp_erase_of_edge_between {V : Type*} [Fintype V] {G : SimpleGraph V} {k : ℕ}
    (P : OrderedTreePartition G k) {Q : Finset ℕ} (hQ : IsPinnacleSet G Q)
    (hcard : Q.card = k) (hle : ∀ l : Fin k, otpPrefixSum P l ≤ Q.orderEmbOfFin hcard l)
    {i j : Fin k} (hij : i < j)
    (hedge : ∃ x ∈ (P.tree i).verts, ∃ y ∈ (P.tree j).verts, G.Adj x y) :
    IsPinnacleSet G (Q.erase (Q.orderEmbOfFin hcard i)) := by
  classical
  obtain ⟨x, hx, y, hy, hadj⟩ := hedge
  let c : ∀ l : Fin k, (P.tree l).verts :=
    fun l ↦ if hl : l = i then ⟨x, hl ▸ hx⟩ else ⟨P.root l, P.root_mem l⟩
  obtain ⟨lam, hrange, hroot_c, hnot_pin, hpin_c⟩ := exists_labeling_of_treeRoots P c
  have hci : (c i).1 = x := by simp [c]
  have hx_not_pin : ¬IsPinnacle G lam x := fun hpin ↦ by
    have hlt := hpin.lt_of_adj hadj
    have hx_val : labelVal lam x = otpPrefixSum P i := by rw [← hci]; exact hroot_c i
    have hy_lo := (hrange j y ((P.mem_partFinset_iff).mpr hy)).1
    have hpre := otpPrefixSum_le_otpPrevSum_of_lt P hij; omega
  have hpinn_eq : pinnacleSet G lam = (Finset.univ.erase i).image (otpPrefixSum P) := by
    ext q
    simp only [mem_pinnacleSet_iff, Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
    constructor
    · rintro ⟨v, hqv, hv⟩
      let l := P.partOf v
      have hveq : v = (c l).1 := by
        by_contra hne; exact hnot_pin l v (P.mem_tree_partOf v) hne hv
      have hli : l ≠ i := fun heq ↦ by
        subst heq; rw [hveq, hci] at hv; exact hx_not_pin hv
      exact ⟨l, hli, by rw [← hqv, hveq]; exact (hroot_c l).symm⟩
    · rintro ⟨l, hli, rfl⟩
      have hcl : (c l).1 = P.root l := by simp [c, hli]
      exact ⟨P.root l, by rw [← hcl]; exact hroot_c l, hpin_c l hcl⟩
  have hk_pos : 1 ≤ k := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
  have hk2 : 2 ≤ k := by omega
  obtain ⟨m, hm⟩ : ∃ m : ℕ, k = m + 1 := ⟨k - 1, by omega⟩
  subst hm
  let P_drop := pinnacleSet G lam
  let Q_drop := Q.erase (Q.orderEmbOfFin hcard i)
  have hP_card : P_drop.card = m := by
    rw [show P_drop = (Finset.univ.erase i).image (otpPrefixSum P) from hpinn_eq,
      Finset.card_image_of_injective _ (otpPrefixSum_strictMono P).injective,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]
    omega
  have hQ_card : Q_drop.card = m := by
    rw [show Q_drop = Q.erase (Q.orderEmbOfFin hcard i) from rfl,
      Finset.card_erase_of_mem (Finset.orderEmbOfFin_mem Q hcard i), hcard]; omega
  have heP_eq : P_drop.orderEmbOfFin hP_card = fun a ↦ otpPrefixSum P (i.succAbove a) :=
    (Finset.orderEmbOfFin_unique hP_card (fun a ↦ by
      rw [show P_drop = (Finset.univ.erase i).image (otpPrefixSum P) from hpinn_eq]
      exact Finset.mem_image.mpr
        ⟨i.succAbove a, Finset.mem_erase.mpr ⟨Fin.succAbove_ne i a, Finset.mem_univ _⟩, rfl⟩)
      ((otpPrefixSum_strictMono P).comp (Fin.strictMono_succAbove i))).symm
  have heQ_eq : Q_drop.orderEmbOfFin hQ_card = fun a ↦ Q.orderEmbOfFin hcard (i.succAbove a) :=
    (Finset.orderEmbOfFin_unique hQ_card (fun a ↦ Finset.mem_erase.mpr
      ⟨fun heq ↦ Fin.succAbove_ne i a ((Q.orderEmbOfFin hcard).injective heq),
        Finset.orderEmbOfFin_mem Q hcard _⟩)
      ((Q.orderEmbOfFin hcard).strictMono.comp (Fin.strictMono_succAbove i))).symm
  refine bigthm2 ⟨lam, rfl⟩ ((Finset.erase_subset _ _).trans (isPinnacleSet_subset_Icc hQ))
    hP_card hQ_card (fun a ↦ ?_)
  rw [heP_eq, heQ_eq]; exact hle (i.succAbove a)

private lemma exists_adj_mem_notMem_of_walk {V : Type*} {G : SimpleGraph V} (S : Set V)
    {u v : V} (w : G.Walk u v) (hu : u ∈ S) (hv : v ∉ S) :
    ∃ a ∈ S, ∃ b ∉ S, G.Adj a b := by
  induction w with
  | nil => exact absurd hu hv
  | @cons u x v hadj w' ih =>
    by_cases hx : x ∈ S
    · exact ih hx hv
    · exact ⟨u, hu, x, hx, hadj⟩

/-- In a connected graph `G`, removing the smallest element from any pinnacle set `Q` of size
at least `2` yields another pinnacle set of `G`. -/
theorem bigthm3_drop_first {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {Q : Finset ℕ} (hQ : IsPinnacleSet G Q) (hcard2 : 2 ≤ Q.card) :
    IsPinnacleSet G (Q.erase (Q.min' (Finset.card_pos.mp (by omega)))) := by
  obtain ⟨lam, hlam⟩ := hQ
  obtain ⟨P, hle⟩ := otp1 G lam hlam rfl
  let i0 : Fin Q.card := ⟨0, by omega⟩
  let i1 : Fin Q.card := ⟨1, by omega⟩
  have hr1 : P.root i1 ∉ (P.tree i0).verts := fun hmem ↦ by
    have hne : i0 ≠ i1 := fun h ↦ by
      have hval := congrArg Fin.val h; dsimp [i0, i1] at hval; omega
    exact Set.disjoint_left.mp (P.pairwise_disjoint hne) hmem (P.root_mem i1)
  obtain ⟨w⟩ := hconn (P.root i0) (P.root i1)
  obtain ⟨x, hx, y, hy, hadj⟩ :=
    exists_adj_mem_notMem_of_walk (P.tree i0).verts w (P.root_mem i0) hr1
  let j := P.partOf y
  have hyj : y ∈ (P.tree j).verts := P.mem_tree_partOf y
  have hj_ne : j ≠ i0 := fun h ↦ hy (by rw [← h]; exact hyj)
  have hj_gt : i0 < j := lt_of_le_of_ne (Nat.zero_le j.1) (Ne.symm hj_ne)
  have hmin : Q.orderEmbOfFin rfl i0 = Q.min' (Finset.card_pos.mp (by omega)) :=
    Finset.orderEmbOfFin_zero rfl (by omega)
  rw [← hmin]
  exact otp_erase_of_edge_between P ⟨lam, hlam⟩ rfl hle hj_gt ⟨x, hx, y, hyj, hadj⟩

private theorem bigthm3_aux {V : Type*} [Fintype V] {G : SimpleGraph V} (hconn : G.Connected) :
    ∀ (d k : ℕ) (Q : Finset ℕ), IsPinnacleSet G Q → ∀ (hcard : Q.card = k) (m : Fin k),
      m.1 = d →
      IsPinnacleSet G
        ((Finset.univ.filter fun j : Fin k ↦ m ≤ j).image (Q.orderEmbOfFin hcard)) := by
  intro d
  induction d with
  | zero =>
    intro k Q hQ hcard m hm
    have hfilt : (Finset.univ.filter fun j : Fin k ↦ m ≤ j) = Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      change m.1 ≤ j.1; rw [hm]; exact Nat.zero_le _
    rw [hfilt, Finset.image_orderEmbOfFin_univ]; exact hQ
  | succ d ih =>
    intro k Q hQ hcard m hm
    have hk2 : 2 ≤ Q.card := by omega
    have hne : Q.Nonempty := Finset.card_pos.mp (by omega)
    let Q' := Q.erase (Q.min' hne)
    have hQ' := bigthm3_drop_first hconn hQ hk2
    have hcard' : Q'.card = k - 1 := by
      rw [show Q' = Q.erase (Q.min' hne) from rfl,
        Finset.card_erase_of_mem (Finset.min'_mem Q hne), hcard]
    let m' : Fin (k - 1) := ⟨d, by omega⟩
    have hres := ih (k - 1) Q' hQ' hcard' m' rfl
    let g : Fin (k - 1) → ℕ := fun a ↦ Q.orderEmbOfFin hcard ⟨a.1 + 1, by omega⟩
    have hg_mono : StrictMono g := fun a b hab ↦
      (Q.orderEmbOfFin hcard).strictMono (by
        change a.1 + 1 < b.1 + 1; change a.1 < b.1 at hab; omega)
    have hg_mem : ∀ a : Fin (k - 1), g a ∈ Q' := fun a ↦ by
      refine Finset.mem_erase.mpr ⟨?_, Finset.orderEmbOfFin_mem Q hcard _⟩
      rw [(Finset.orderEmbOfFin_zero hcard (by omega)).symm]
      exact ne_of_gt ((Q.orderEmbOfFin hcard).strictMono (by change 0 < a.1 + 1; omega))
    have heQ'_eq : Q'.orderEmbOfFin hcard' = g :=
      (Finset.orderEmbOfFin_unique hcard' hg_mem hg_mono).symm
    have himg_eq :
        (Finset.univ.filter fun j : Fin (k - 1) ↦ m' ≤ j).image (Q'.orderEmbOfFin hcard') =
          (Finset.univ.filter fun j : Fin k ↦ m ≤ j).image (Q.orderEmbOfFin hcard) := by
      rw [heQ'_eq]; ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, ha, rfl⟩
        refine ⟨⟨a.1 + 1, by omega⟩, ?_, rfl⟩
        change m.1 ≤ a.1 + 1; change d ≤ a.1 at ha; omega
      · rintro ⟨j, hj, rfl⟩
        have hjpos : 1 ≤ j.1 := by change m.1 ≤ j.1 at hj; omega
        refine ⟨⟨j.1 - 1, by omega⟩, ?_, ?_⟩
        · change d ≤ j.1 - 1; change m.1 ≤ j.1 at hj; omega
        · dsimp [g]; congr 1; ext; dsimp; omega
    exact himg_eq ▸ hres

/-- Upper-tail pinnacle sets of a connected graph: if `G` is connected and
`Q = {q_0 < ... < q_{k-1}}` is a pinnacle set of `G`, then for every `m : Fin k`, the upper tail
`{q_j | m ≤ j}` is also a pinnacle set of `G`. -/
theorem bigthm3 {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) {Q : Finset ℕ} (hQ : IsPinnacleSet G Q)
    {k : ℕ} (hcard : Q.card = k) (m : Fin k) :
    IsPinnacleSet G
      ((Finset.univ.filter fun j : Fin k ↦ m ≤ j).image (Q.orderEmbOfFin hcard)) :=
  bigthm3_aux hconn m.1 k Q hQ hcard m rfl

end BigThm3

/-! ### 6. Eight-Vertex Ordered Tree Partition Example -/

section Fig78Example

/-- Eight-vertex connected graph (`v₁..v₃, r₁, v₄, v₅, r₂, v₆`) from the ordered tree partition
illustration. -/
def fig7Graph : SimpleGraph (Fin 8) where
  Adj a b :=
    let f : Fin 8 → Fin 8 → Bool := fun x y ↦
      (x == 0 && y == 1) || (x == 0 && y == 2) || (x == 1 && y == 2) ||
      (x == 2 && y == 3) || (x == 3 && y == 4) || (x == 4 && y == 5) ||
      (x == 5 && y == 6) || (x == 5 && y == 7) || (x == 6 && y == 7)
    (f a b || f b a) = true
  symm := ⟨fun _ _ h ↦ (Bool.or_comm _ _).trans h⟩
  loopless := ⟨fun x h ↦ by fin_cases x <;> simp at h⟩

instance instDecidableRelFig7GraphAdj : DecidableRel fig7Graph.Adj :=
  fun _ _ ↦ by dsimp [fig7Graph]; infer_instance

theorem fig7Graph_connected : fig7Graph.Connected := by
  rw [SimpleGraph.connected_iff_exists_forall_reachable]
  refine ⟨3, fun v ↦ ?_⟩
  fin_cases v <;> first
    | exact SimpleGraph.Reachable.refl _
    | exact (by decide : fig7Graph.Adj 3 _).reachable
    | exact (by decide : fig7Graph.Adj 3 2).reachable.trans
        (by decide : fig7Graph.Adj 2 _).reachable
    | exact (by decide : fig7Graph.Adj 3 4).reachable.trans
        (by decide : fig7Graph.Adj 4 5).reachable
    | exact (by decide : fig7Graph.Adj 3 4).reachable.trans
        ((by decide : fig7Graph.Adj 4 5).reachable.trans
          (by decide : fig7Graph.Adj 5 _).reachable)

/-- First component tree subgraph (`{0, 1, 2, 3, 4}` rooted at `3`) of the 8-vertex example. -/
def fig7Tree0 : fig7Graph.Subgraph where
  verts := {v : Fin 8 | v.1 ≤ 4}
  Adj a b :=
    let f : Fin 8 → Fin 8 → Bool := fun x y ↦
      (x == 0 && y == 2) || (x == 1 && y == 2) || (x == 2 && y == 3) || (x == 4 && y == 3)
    (f a b || f b a) = true
  adj_sub := fun {a b} h ↦ by revert a b h; decide
  edge_vert := fun {a b} h ↦ by revert a b h; decide
  symm := ⟨fun _ _ h ↦ (Bool.or_comm _ _).trans h⟩

/-- Second component tree subgraph (`{5, 6, 7}` rooted at `6`) of the 8-vertex example. -/
def fig7Tree1 : fig7Graph.Subgraph where
  verts := {v : Fin 8 | 5 ≤ v.1}
  Adj a b :=
    let f : Fin 8 → Fin 8 → Bool := fun x y ↦ (x == 5 && y == 6) || (x == 7 && y == 6)
    (f a b || f b a) = true
  adj_sub := fun {a b} h ↦ by revert a b h; decide
  edge_vert := fun {a b} h ↦ by revert a b h; decide
  symm := ⟨fun _ _ h ↦ (Bool.or_comm _ _).trans h⟩

instance instDecidablePredFig7Tree0Verts : DecidablePred (· ∈ fig7Tree0.verts) :=
  fun x ↦ decidable_of_iff (x.1 ≤ 4) Iff.rfl

instance instDecidablePredFig7Tree1Verts : DecidablePred (· ∈ fig7Tree1.verts) :=
  fun x ↦ decidable_of_iff (5 ≤ x.1) Iff.rfl

instance instDecidableRelFig7Tree0AdjRaw : DecidableRel fig7Tree0.Adj := fun u v ↦
  let f : Fin 8 → Fin 8 → Bool := fun x y ↦
    (x == 0 && y == 2) || (x == 1 && y == 2) || (x == 2 && y == 3) || (x == 4 && y == 3)
  decidable_of_iff ((f u v || f v u) = true) Iff.rfl

instance instDecidableRelFig7Tree1AdjRaw : DecidableRel fig7Tree1.Adj := fun u v ↦
  let f : Fin 8 → Fin 8 → Bool := fun x y ↦ (x == 5 && y == 6) || (x == 7 && y == 6)
  decidable_of_iff ((f u v || f v u) = true) Iff.rfl

instance instDecidableRelFig7Tree0Adj : DecidableRel fig7Tree0.coe.Adj :=
  fun u v ↦ instDecidableRelFig7Tree0AdjRaw u.1 v.1

instance instDecidableRelFig7Tree1Adj : DecidableRel fig7Tree1.coe.Adj :=
  fun u v ↦ instDecidableRelFig7Tree1AdjRaw u.1 v.1

private lemma fig7Tree0_isTree : fig7Tree0.coe.IsTree := by
  rw [SimpleGraph.isTree_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨3, by decide⟩, fun ⟨v, hv⟩ ↦ ?_⟩
    fin_cases v
    all_goals first
      | exact absurd hv (by decide)
      | exact SimpleGraph.Reachable.refl _
      | exact (by decide : fig7Tree0.coe.Adj ⟨3, by decide⟩ ⟨_, by decide⟩).reachable
      | exact (by decide : fig7Tree0.coe.Adj ⟨3, by decide⟩ ⟨2, by decide⟩).reachable.trans
          (by decide : fig7Tree0.coe.Adj ⟨2, by decide⟩ ⟨_, by decide⟩).reachable
  · let ht : Fin 8 → ℕ := fun | 3 => 0 | 2 => 1 | 4 => 1 | 0 => 2 | 1 => 2 | _ => 99
    exact SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun v : fig7Tree0.verts ↦ ht v.1) (by
      decide : ∀ (v u w : fig7Tree0.verts), fig7Tree0.coe.Adj v u → fig7Tree0.coe.Adj v w →
        ht v.1 ≥ ht u.1 → ht v.1 ≥ ht w.1 → u = w)

private lemma fig7Tree1_isTree : fig7Tree1.coe.IsTree := by
  rw [SimpleGraph.isTree_iff]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.connected_iff_exists_forall_reachable]
    refine ⟨⟨6, by decide⟩, fun ⟨v, hv⟩ ↦ ?_⟩
    fin_cases v
    all_goals first
      | exact absurd hv (by decide)
      | exact SimpleGraph.Reachable.refl _
      | exact (by decide : fig7Tree1.coe.Adj ⟨6, by decide⟩ ⟨_, by decide⟩).reachable
  · let ht : Fin 8 → ℕ := fun | 6 => 0 | 5 => 1 | 7 => 1 | _ => 99
    exact SimpleGraph.isAcyclic_of_forall_adj_le_eq (fun v : fig7Tree1.verts ↦ ht v.1) (by
      decide : ∀ (v u w : fig7Tree1.verts), fig7Tree1.coe.Adj v u → fig7Tree1.coe.Adj v w →
        ht v.1 ≥ ht u.1 → ht v.1 ≥ ht w.1 → u = w)

/-- Ordered tree partition `(T₁, T₂)` of `fig7Graph` with sizes `5` and `3`, rooted at `r₁ = 3`
and `r₂ = 6`. -/
def fig7OTP : OrderedTreePartition fig7Graph 2 where
  tree := fun i ↦ if i = 0 then fig7Tree0 else fig7Tree1
  root := fun i ↦ if i = 0 then 3 else 6
  isTree := fun i ↦ by
    fin_cases i
    · exact fig7Tree0_isTree
    · exact fig7Tree1_isTree
  root_mem := fun i ↦ by fin_cases i <;> dsimp <;> decide
  roots_indep := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ _ hadj
    fin_cases i <;> fin_cases j <;> exact absurd hadj (by decide)
  pairwise_disjoint := fun i j hij ↦ by
    dsimp; rw [Set.disjoint_left]; intro v hvi hvj
    fin_cases i <;> fin_cases j <;> fin_cases v <;> simp_all [fig7Tree0, fig7Tree1]
  iUnion_eq_univ := by
    ext v; simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    fin_cases v <;> first | exact ⟨0, by dsimp; decide⟩ | exact ⟨1, by dsimp; decide⟩
  adj_root_spec := by
    intro u ⟨i, hadj⟩
    fin_cases u <;> fin_cases i
    all_goals
      first
      | exact absurd hadj (by dsimp at *; decide)
      | exact ⟨0, by dsimp; decide, fun j _ ↦ Fin.zero_le j, by dsimp; decide⟩
      | exact ⟨1, by dsimp; decide, fun j hj ↦ by
          fin_cases j
          · exact absurd hj (by dsimp at *; decide)
          · exact le_rfl, by dsimp; decide⟩

/-- Explicit 8-vertex labeling yielding pinnacle set `{5, 8}`. -/
def lamFig7 : VertexLabeling (Fin 8) :=
  let toF : Fin 8 → Fin 8
    | 0 => 1 | 1 => 0 | 2 => 3 | 3 => 4 | 4 => 2 | 5 => 6 | 6 => 7 | 7 => 5
  let invF : Fin 8 → Fin 8
    | 0 => 1 | 1 => 0 | 2 => 4 | 3 => 2 | 4 => 3 | 5 => 7 | 6 => 5 | 7 => 6
  ({ toFun := toF, invFun := invF, left_inv := by decide, right_inv := by decide } :
      Fin 8 ≃ Fin 8).trans
    (Fin.castOrderIso (by decide : 8 = Fintype.card (Fin 8))).toEquiv

/-- Re-oriented 8-vertex labeling (rooting `T₁` at `v₄`) yielding pinnacle set `{8}`. -/
def lamFig8 : VertexLabeling (Fin 8) :=
  let toF : Fin 8 → Fin 8
    | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 6 | 6 => 7 | 7 => 5
  let invF : Fin 8 → Fin 8
    | 0 => 1 | 1 => 0 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 7 | 6 => 5 | 7 => 6
  ({ toFun := toF, invFun := invF, left_inv := by decide, right_inv := by decide } :
      Fin 8 ≃ Fin 8).trans
    (Fin.castOrderIso (by decide : 8 = Fintype.card (Fin 8))).toEquiv

theorem pinnacleSet_lamFig7 : pinnacleSet fig7Graph lamFig7 = {5, 8} := by
  rw [pinnacleSet_eq_image_filter]; decide

theorem pinnacleSet_lamFig8 : pinnacleSet fig7Graph lamFig8 = {8} := by
  rw [pinnacleSet_eq_image_filter]; decide

theorem isPinnacleSet_fig7_5_8_via_otp2 : IsPinnacleSet fig7Graph {5, 8} := by
  obtain ⟨lam, hpinn, _⟩ := otp2 fig7OTP
  have hverts0 : fig7OTP.partFinset 0 = {0, 1, 2, 3, 4} := by
    ext v; rw [fig7OTP.mem_partFinset_iff]; dsimp [fig7OTP]; fin_cases v <;> decide
  have hverts1 : fig7OTP.partFinset 1 = {5, 6, 7} := by
    ext v; rw [fig7OTP.mem_partFinset_iff]; dsimp [fig7OTP]; fin_cases v <;> decide
  have h0 : otpPrefixSum fig7OTP 0 = 5 := by
    rw [otpPrefixSum_def, show Finset.univ.filter (· ≤ (0 : Fin 2)) = {0} from by decide,
      Finset.sum_singleton, hverts0]; decide
  have h1 : otpPrefixSum fig7OTP 1 = 8 := by
    rw [← otpPrevSum_add_card_eq_otpPrefixSum fig7OTP 1, otpPrevSum_def,
      show Finset.univ.filter (· < (1 : Fin 2)) = {0} from by decide,
      Finset.sum_singleton, hverts0, hverts1]; decide
  have himg : Finset.univ.image (otpPrefixSum fig7OTP) = {5, 8} := by
    ext x
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩; fin_cases i
      · exact Or.inl h0
      · exact Or.inr h1
    · rintro (rfl | rfl)
      · exact ⟨0, h0⟩
      · exact ⟨1, h1⟩
  exact ⟨lam, hpinn.trans himg⟩

theorem isPinnacleSet_fig7_8_via_bigthm3 : IsPinnacleSet fig7Graph {8} := by
  have hQ : IsPinnacleSet fig7Graph {5, 8} := ⟨lamFig7, pinnacleSet_lamFig7⟩
  have hcard : ({5, 8} : Finset ℕ).card = 2 := by decide
  have hres := bigthm3 fig7Graph_connected hQ hcard 1
  have he : ⇑(({5, 8} : Finset ℕ).orderEmbOfFin hcard) =
      fun i : Fin 2 ↦ if i = 0 then 5 else 8 := by
    refine (Finset.orderEmbOfFin_unique hcard (fun i ↦ ?_) (fun i j hij ↦ ?_)).symm
    · fin_cases i <;> simp
    · fin_cases i <;> fin_cases j <;> simp_all
  have hset : (Finset.univ.filter fun j : Fin 2 ↦ (1 : Fin 2) ≤ j).image
      (({5, 8} : Finset ℕ).orderEmbOfFin hcard) = {8} := by
    rw [he]; ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨j, hj, rfl⟩; have hj1 : j = 1 := Fin.ext (by omega); subst hj1; rfl
    · rintro rfl; exact ⟨1, le_rfl, rfl⟩
  exact hset ▸ hres

end Fig78Example

end Papers.arxiv_2406_19562
