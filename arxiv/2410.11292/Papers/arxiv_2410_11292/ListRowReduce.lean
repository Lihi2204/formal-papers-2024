module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hidetada Wachi, "Decision problem on
   interactions", arXiv:2410.11292, https://arxiv.org/abs/2410.11292v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_11292.ConservedBasis

/-!
# Computable Rational Row Reduction for Separability (`lem:separable-decide`)

Implements list-based rational Gauss-Jordan elimination (`listRowReduce`, `listKernelVector`) and
proves soundness and completeness (`isSeparableBool_eq_true_iff`) relative to
`(ofArcList n L).IsSeparable` (`lem:separable-decide`, `main.tex:287-296`).

## Main declarations

- `Papers.arxiv_2410_11292.listRowSub`, `Papers.arxiv_2410_11292.listRowReduceStep`,
  `Papers.arxiv_2410_11292.listRowReduce`, `Papers.arxiv_2410_11292.listKernelVector`:
  computable rational row reduction and kernel basis on `List (List ℚ)`.
- `Papers.arxiv_2410_11292.isSeparableBool`: computable boolean decision procedure for
  separability.
- `Papers.arxiv_2410_11292.isSeparableBool_eq_true_iff`: equivalence between
  `isSeparableBool n L = true` and `(ofArcList n L).IsSeparable`.
-/

@[expose] public section

namespace Papers.arxiv_2410_11292

open Finset

/-- Elementary row subtraction `w - c • p` on rational coordinate lists. -/
def listRowSub (c : ℚ) (p w : List ℚ) : List ℚ :=
  List.zipWith (fun a b ↦ a - c * b) w p

/-- Single column elimination step of rational Gauss-Jordan reduction on `(pivots, rows)`. -/
def listRowReduceStep (j : ℕ) (s : List (ℕ × List ℚ) × List (List ℚ)) :
    List (ℕ × List ℚ) × List (List ℚ) :=
  match s.2.find? fun w ↦ decide (w.getD j 0 ≠ 0) with
  | none => s
  | some v =>
    let p := v.map (fun x ↦ (v.getD j 0)⁻¹ * x)
    (s.1.map (fun q ↦ (q.1, listRowSub (q.2.getD j 0) p q.2)) ++ [(j, p)],
      s.2.map fun w ↦ listRowSub (w.getD j 0) p w)

/-- Iterated column elimination over a list of column indices. -/
def listRowReduceAux : List ℕ → List (ℕ × List ℚ) × List (List ℚ) →
    List (ℕ × List ℚ) × List (List ℚ)
  | [], s => s
  | j :: cs, s => listRowReduceAux cs (listRowReduceStep j s)

/-- Reduced row echelon pivot list `(pivotCol, row)` computed from `L` across `n` columns. -/
def listRowReduce (n : ℕ) (L : List (List ℚ)) : List (ℕ × List ℚ) :=
  (listRowReduceAux (List.range n) ([], L)).1

/-- Fundamental kernel basis vector associated with free column `j` in RREF pivot list `rr`. -/
def listKernelVector (n : ℕ) (rr : List (ℕ × List ℚ)) (j : ℕ) : List ℚ :=
  (List.range n).map fun c ↦
    if c = j then 1
    else match rr.find? (fun q ↦ decide (q.1 = c)) with
      | some q => -q.2.getD j 0
      | none => 0

private def listToVec (n : ℕ) (xs : List ℚ) : Fin n → ℚ :=
  fun j ↦ xs.getD j.1 0

/-- Boolean decision procedure checking whether all state pairs in `Fin n` are separated by the
computed kernel basis of conserved quantities of `ofArcList n L`. -/
def isSeparableBool (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) : Bool :=
  let rows :=
    (L.filter fun e ↦ e.1.1 < n && e.1.2 < n && e.2.1 < n && e.2.2 < n).map fun e ↦
      (List.range n).map fun j ↦
        (if e.1.1 = j then (1 : ℚ) else 0) + (if e.1.2 = j then 1 else 0) -
          (if e.2.1 = j then 1 else 0) - (if e.2.2 = j then 1 else 0)
  let rr := listRowReduce n rows
  let basis := ((List.range n).filter fun j ↦ rr.all fun q ↦ q.1 != j).map
    (listKernelVector n rr)
  (List.range n).all fun s ↦ (List.range n).all fun t ↦
    (s == t) || basis.any fun v ↦ decide (v.getD s 0 ≠ v.getD t 0)

/-- Definitional equation for `listRowSub`. -/
lemma listRowSub_def (c : ℚ) (p w : List ℚ) :
    listRowSub c p w = List.zipWith (fun a b ↦ a - c * b) w p :=
  rfl

/-- Definitional equation for `listRowReduceStep`. -/
lemma listRowReduceStep_def (j : ℕ) (s : List (ℕ × List ℚ) × List (List ℚ)) :
    listRowReduceStep j s =
      match s.2.find? fun w ↦ decide (w.getD j 0 ≠ 0) with
      | none => s
      | some v =>
        let p := v.map (fun x ↦ (v.getD j 0)⁻¹ * x)
        (s.1.map (fun q ↦ (q.1, listRowSub (q.2.getD j 0) p q.2)) ++ [(j, p)],
          s.2.map fun w ↦ listRowSub (w.getD j 0) p w) :=
  rfl

/-- Base case equation for `listRowReduceAux`. -/
lemma listRowReduceAux_nil (s : List (ℕ × List ℚ) × List (List ℚ)) :
    listRowReduceAux [] s = s :=
  rfl

/-- Recursive step equation for `listRowReduceAux`. -/
lemma listRowReduceAux_cons (j : ℕ) (cs : List ℕ) (s : List (ℕ × List ℚ) × List (List ℚ)) :
    listRowReduceAux (j :: cs) s = listRowReduceAux cs (listRowReduceStep j s) :=
  rfl

/-- Definitional equation for `listRowReduce`. -/
lemma listRowReduce_def (n : ℕ) (L : List (List ℚ)) :
    listRowReduce n L = (listRowReduceAux (List.range n) ([], L)).1 :=
  rfl

/-- Definitional equation for `listKernelVector`. -/
lemma listKernelVector_def (n : ℕ) (rr : List (ℕ × List ℚ)) (j : ℕ) :
    listKernelVector n rr j =
      (List.range n).map fun c ↦
        if c = j then 1
        else match rr.find? (fun q ↦ decide (q.1 = c)) with
          | some q => -q.2.getD j 0
          | none => 0 :=
  rfl

/-- Definitional equation for `isSeparableBool`. -/
lemma isSeparableBool_def (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    isSeparableBool n L =
      let rows :=
        (L.filter fun e ↦ e.1.1 < n && e.1.2 < n && e.2.1 < n && e.2.2 < n).map fun e ↦
          (List.range n).map fun j ↦
            (if e.1.1 = j then (1 : ℚ) else 0) + (if e.1.2 = j then 1 else 0) -
              (if e.2.1 = j then 1 else 0) - (if e.2.2 = j then 1 else 0)
      let rr := listRowReduce n rows
      let basis := ((List.range n).filter fun j ↦ rr.all fun q ↦ q.1 != j).map
        (listKernelVector n rr)
      (List.range n).all fun s ↦ (List.range n).all fun t ↦
        (s == t) || basis.any fun v ↦ decide (v.getD s 0 ≠ v.getD t 0) :=
  rfl

private lemma getD_eq_zero_of_lt {xs : List ℚ} {n k : ℕ} (hlen : xs.length = n) (hk : k < n) :
    xs.getD k 0 = xs[k]'(hlen ▸ hk) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (hlen ▸ hk)]
  rfl

private lemma listRowSub_length {n : ℕ} {c : ℚ} {p w : List ℚ} (hp : p.length = n)
    (hw : w.length = n) :
    (listRowSub c p w).length = n := by
  simp [listRowSub, hp, hw]

private lemma listRowSub_getD {c : ℚ} {p w : List ℚ} {n k : ℕ} (hp : p.length = n)
    (hw : w.length = n) (hk : k < n) :
    (listRowSub c p w).getD k 0 = w.getD k 0 - c * p.getD k 0 := by
  rw [getD_eq_zero_of_lt (listRowSub_length hp hw) hk, getD_eq_zero_of_lt hw hk,
    getD_eq_zero_of_lt hp hk]
  simp [listRowSub]

private lemma listToVec_sub {c : ℚ} {p w : List ℚ} {n : ℕ} (hp : p.length = n)
    (hw : w.length = n) :
    listToVec n (listRowSub c p w) = listToVec n w - c • listToVec n p := by
  ext k
  dsimp only [listToVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  exact listRowSub_getD hp hw k.2

private lemma listToVec_map_smul {c : ℚ} {v : List ℚ} {n : ℕ} (hv : v.length = n) :
    listToVec n (v.map (c * ·)) = c • listToVec n v := by
  ext k
  have hlen : (v.map (c * ·)).length = n := by simpa using hv
  rw [listToVec, getD_eq_zero_of_lt hlen k.2, Pi.smul_apply, smul_eq_mul, listToVec,
    getD_eq_zero_of_lt hv k.2, List.getElem_map]

private structure IsListRREFState (n : ℕ) (cs : List ℕ)
    (s : List (ℕ × List ℚ) × List (List ℚ)) : Prop where
  fst_lt : ∀ q ∈ s.1, q.1 < n
  fst_len : ∀ q ∈ s.1, q.2.length = n
  snd_len : ∀ w ∈ s.2, w.length = n
  pivot_lt : ∀ q ∈ s.1, ∀ j ∈ cs, q.1 < j
  pivot_pairwise : (s.1.map Prod.fst).Pairwise (· < ·)
  self : ∀ q ∈ s.1, q.2.getD q.1 0 = 1
  eq_zero_of_ne : ∀ q ∈ s.1, ∀ q' ∈ s.1, q'.1 ≠ q.1 → q.2.getD q'.1 0 = 0
  todo_eq_zero : ∀ w ∈ s.2, ∀ d < n, d ∉ cs → w.getD d 0 = 0

private lemma isListRREFState_rowReduceStep {n : ℕ} {cs : List ℕ} {j : ℕ}
    {s : List (ℕ × List ℚ) × List (List ℚ)} (hj : j < n)
    (hcs : (j :: cs).Pairwise (· < ·)) (hs : IsListRREFState n (j :: cs) s) :
    IsListRREFState n cs (listRowReduceStep j s) := by
  rw [listRowReduceStep]
  rcases hfind : s.2.find? (fun w ↦ decide (w.getD j 0 ≠ 0)) with _ | v
  · rw [hfind]
    have hzero : ∀ w ∈ s.2, w.getD j 0 = 0 := by
      intro w hw
      simpa using List.find?_eq_none.mp hfind w hw
    exact
      { fst_lt := hs.fst_lt
        fst_len := hs.fst_len
        snd_len := hs.snd_len
        pivot_lt := fun q hq c hc ↦ hs.pivot_lt q hq c (List.mem_cons_of_mem _ hc)
        pivot_pairwise := hs.pivot_pairwise
        self := hs.self
        eq_zero_of_ne := hs.eq_zero_of_ne
        todo_eq_zero := fun w hw d hd hnot ↦ by
          rcases eq_or_ne d j with rfl | hne
          · exact hzero w hw
          · exact hs.todo_eq_zero w hw d hd (by simp [hne, hnot]) }
  · rw [hfind]
    have hv : v ∈ s.2 := List.mem_of_find?_eq_some hfind
    have hvlen : v.length = n := hs.snd_len v hv
    have hvj : v.getD j 0 ≠ 0 := by simpa using List.find?_some hfind
    let p : List ℚ := v.map fun x ↦ (v.getD j 0)⁻¹ * x
    have hplen : p.length = n := by simpa [p] using hvlen
    have hpj : p.getD j 0 = 1 := by
      rw [getD_eq_zero_of_lt hplen hj]
      simp only [p, List.getElem_map]
      rw [← getD_eq_zero_of_lt hvlen hj]
      exact inv_mul_cancel₀ hvj
    have hp0 : ∀ d < n, d ∉ j :: cs → p.getD d 0 = 0 := by
      intro d hd hnot
      rw [getD_eq_zero_of_lt hplen hd]
      simp only [p, List.getElem_map]
      rw [← getD_eq_zero_of_lt hvlen hd, hs.todo_eq_zero v hv d hd hnot, mul_zero]
    have hgt : ∀ c ∈ cs, j < c := (List.pairwise_cons.mp hcs).1
    have hplow : ∀ d : ℕ, d < j → p.getD d 0 = 0 := fun d hd ↦
      hp0 d (lt_trans hd hj) fun h ↦ (List.mem_cons.mp h).elim hd.ne fun h ↦ (hgt d h).asymm hd
    have hppivot : ∀ q ∈ s.1, p.getD q.1 0 = 0 := fun q hq ↦
      hplow q.1 (hs.pivot_lt q hq j List.mem_cons_self)
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ h
      rcases List.mem_append.mp h with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨q, hq, rfl⟩
        exact hs.fst_lt q hq
      · rcases List.mem_singleton.mp h2 with rfl
        exact hj
    · rintro _ h
      rcases List.mem_append.mp h with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨q, hq, rfl⟩
        exact listRowSub_length hplen (hs.fst_len q hq)
      · rcases List.mem_singleton.mp h2 with rfl
        exact hplen
    · rintro _ h
      rcases List.mem_map.mp h with ⟨w, hw, rfl⟩
      exact listRowSub_length hplen (hs.snd_len w hw)
    · rintro _ h c hc
      rcases List.mem_append.mp h with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨q, hq, rfl⟩
        exact hs.pivot_lt q hq c (List.mem_cons_of_mem _ hc)
      · rcases List.mem_singleton.mp h2 with rfl
        exact hgt c hc
    · rw [List.map_append, List.map_map]
      refine List.pairwise_append.mpr ⟨hs.pivot_pairwise, by simp, ?_⟩
      rintro x hx y hy
      rcases List.mem_map.mp hx with ⟨q, hq, rfl⟩
      simp only [List.map_cons, List.map_nil, List.mem_singleton] at hy
      rw [hy]
      exact hs.pivot_lt q hq j List.mem_cons_self
    · rintro _ h
      rcases List.mem_append.mp h with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨q, hq, rfl⟩
        rw [listRowSub_getD hplen (hs.fst_len q hq) (hs.fst_lt q hq), hs.self q hq,
          hppivot q hq, mul_zero, sub_zero]
      · rcases List.mem_singleton.mp h2 with rfl
        exact hpj
    · rintro x hx y hy hne
      rcases List.mem_append.mp hx with hx1 | hx2 <;>
        rcases List.mem_append.mp hy with hy1 | hy2
      · rcases List.mem_map.mp hx1 with ⟨a, ha, rfl⟩
        rcases List.mem_map.mp hy1 with ⟨b, hb, rfl⟩
        rw [listRowSub_getD hplen (hs.fst_len a ha) (hs.fst_lt b hb),
          hs.eq_zero_of_ne a ha b hb hne, hppivot b hb, mul_zero, sub_zero]
      · rcases List.mem_map.mp hx1 with ⟨a, ha, rfl⟩
        rcases List.mem_singleton.mp hy2 with rfl
        rw [listRowSub_getD hplen (hs.fst_len a ha) hj, hpj, mul_one, sub_self]
      · rcases List.mem_singleton.mp hx2 with rfl
        rcases List.mem_map.mp hy1 with ⟨b, hb, rfl⟩
        exact hppivot b hb
      · rcases List.mem_singleton.mp hx2 with rfl
        rcases List.mem_singleton.mp hy2 with rfl
        exact absurd rfl hne
    · rintro _ h d hd hnot
      rcases List.mem_map.mp h with ⟨w, hw, rfl⟩
      rw [listRowSub_getD hplen (hs.snd_len w hw) hd]
      rcases eq_or_ne d j with rfl | hne
      · rw [hpj, mul_one, sub_self]
      · have hdmem : d ∉ j :: cs := by simp [hne, hnot]
        rw [hs.todo_eq_zero w hw d hd hdmem, hp0 d hd hdmem, mul_zero, sub_zero]

private lemma isListRREFState_rowReduceAux {n : ℕ} (cs : List ℕ)
    {s : List (ℕ × List ℚ) × List (List ℚ)} (hcb : ∀ j ∈ cs, j < n)
    (hcs : cs.Pairwise (· < ·)) (hs : IsListRREFState n cs s) :
    IsListRREFState n [] (listRowReduceAux cs s) := by
  induction cs generalizing s with
  | nil => exact hs
  | cons j cs ih =>
    rw [listRowReduceAux]
    exact ih (fun c hc ↦ hcb c (List.mem_cons_of_mem _ hc)) (List.pairwise_cons.mp hcs).2
      (isListRREFState_rowReduceStep (hcb j List.mem_cons_self) hcs hs)

private def listRowSpan (n : ℕ) (s : List (ℕ × List ℚ) × List (List ℚ)) :
    Submodule ℚ (Fin n → ℚ) :=
  Submodule.span ℚ {u | ∃ l ∈ s.1.map Prod.snd ++ s.2, u = listToVec n l}

private lemma listRowSpan_le {n : ℕ} {s : List (ℕ × List ℚ) × List (List ℚ)}
    {P : Submodule ℚ (Fin n → ℚ)} (h1 : ∀ q ∈ s.1, listToVec n q.2 ∈ P)
    (h2 : ∀ w ∈ s.2, listToVec n w ∈ P) : listRowSpan n s ≤ P := by
  refine Submodule.span_le.mpr fun u hu ↦ ?_
  obtain ⟨l, hl, rfl⟩ := hu
  simp only [List.mem_append, List.mem_map] at hl
  rcases hl with ⟨q, hq, rfl⟩ | hw
  · exact h1 q hq
  · exact h2 l hw

private lemma listRowSpan_step {n : ℕ} (j : ℕ) {s : List (ℕ × List ℚ) × List (List ℚ)}
    (hs1 : ∀ q ∈ s.1, q.2.length = n) (hs2 : ∀ w ∈ s.2, w.length = n) :
    listRowSpan n (listRowReduceStep j s) = listRowSpan n s := by
  rw [listRowReduceStep]
  rcases hfind : s.2.find? (fun w ↦ decide (w.getD j 0 ≠ 0)) with _ | v
  · rw [hfind]
  · rw [hfind]
    have hv : v ∈ s.2 := List.mem_of_find?_eq_some hfind
    have hvlen : v.length = n := hs2 v hv
    let p : List ℚ := v.map fun x ↦ (v.getD j 0)⁻¹ * x
    have hplen : p.length = n := by simpa [p] using hvlen
    have hp_vec : listToVec n p = (v.getD j 0)⁻¹ • listToVec n v := listToVec_map_smul hvlen
    have hp_mem : listToVec n p ∈ listRowSpan n s := by
      rw [hp_vec]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨v, List.mem_append_right _ hv, rfl⟩)
    let s' := (s.1.map (fun q ↦ (q.1, listRowSub (q.2.getD j 0) p q.2)) ++ [(j, p)],
      s.2.map fun w ↦ listRowSub (w.getD j 0) p w)
    change listRowSpan n s' = listRowSpan n s
    have hp_mem' : listToVec n p ∈ listRowSpan n s' :=
      Submodule.subset_span ⟨p, List.mem_append_left _
        (List.mem_map.mpr ⟨(j, p), by simp [s'], rfl⟩), rfl⟩
    refine le_antisymm (listRowSpan_le ?_ ?_) (listRowSpan_le ?_ ?_)
    · rintro _ h
      rcases List.mem_append.mp h with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨q, hq, rfl⟩
        rw [listToVec_sub hplen (hs1 q hq)]
        exact sub_mem (Submodule.subset_span ⟨q.2, List.mem_append_left _ (List.mem_map_of_mem hq),
          rfl⟩) (Submodule.smul_mem _ _ hp_mem)
      · rcases List.mem_singleton.mp h2 with rfl
        exact hp_mem
    · rintro _ h
      rcases List.mem_map.mp h with ⟨w, hw, rfl⟩
      rw [listToVec_sub hplen (hs2 w hw)]
      exact sub_mem (Submodule.subset_span ⟨w, List.mem_append_right _ hw, rfl⟩)
        (Submodule.smul_mem _ _ hp_mem)
    · intro q hq
      have hsub : listToVec n (listRowSub (q.2.getD j 0) p q.2) ∈ listRowSpan n s' :=
        Submodule.subset_span ⟨_, List.mem_append_left _ (List.mem_map.mpr
          ⟨(q.1, listRowSub (q.2.getD j 0) p q.2),
            List.mem_append_left _ (List.mem_map_of_mem hq), rfl⟩), rfl⟩
      rw [listToVec_sub hplen (hs1 q hq)] at hsub
      simpa using add_mem hsub (Submodule.smul_mem _ (q.2.getD j 0) hp_mem')
    · intro w hw
      have hsub : listToVec n (listRowSub (w.getD j 0) p w) ∈ listRowSpan n s' :=
        Submodule.subset_span ⟨_, List.mem_append_right _ (List.mem_map_of_mem hw), rfl⟩
      rw [listToVec_sub hplen (hs2 w hw)] at hsub
      simpa using add_mem hsub (Submodule.smul_mem _ (w.getD j 0) hp_mem')

private lemma listRowSpan_aux {n : ℕ} (cs : List ℕ) {s : List (ℕ × List ℚ) × List (List ℚ)}
    (hcb : ∀ j ∈ cs, j < n) (hcs : cs.Pairwise (· < ·)) (hs : IsListRREFState n cs s) :
    listRowSpan n (listRowReduceAux cs s) = listRowSpan n s := by
  induction cs generalizing s with
  | nil => rfl
  | cons j cs ih =>
    rw [listRowReduceAux]
    have hs' := isListRREFState_rowReduceStep (hcb j List.mem_cons_self) hcs hs
    rw [ih (fun c hc ↦ hcb c (List.mem_cons_of_mem _ hc)) (List.pairwise_cons.mp hcs).2 hs',
      listRowSpan_step j hs.fst_len hs.snd_len]

private lemma listRowReduce_span {n : ℕ} (L : List (List ℚ)) (hlen : ∀ r ∈ L, r.length = n) :
    Submodule.span ℚ {u | ∃ q ∈ listRowReduce n L, u = listToVec n q.2} =
      Submodule.span ℚ {u | ∃ r ∈ L, u = listToVec n r} := by
  have hs0 : IsListRREFState n (List.range n) ([], L) :=
    { fst_lt := by simp
      fst_len := by simp
      snd_len := hlen
      pivot_lt := by simp
      pivot_pairwise := by simp
      self := by simp
      eq_zero_of_ne := by simp
      todo_eq_zero := fun _ _ d hd hnot ↦ absurd (List.mem_range.mpr hd) hnot }
  have hcb : ∀ j ∈ List.range n, j < n := fun _ hj ↦ List.mem_range.mp hj
  have hpw : (List.range n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j _ _ hij
    simpa using hij
  have hend := isListRREFState_rowReduceAux (List.range n) hcb hpw hs0
  have hspan := listRowSpan_aux (List.range n) hcb hpw hs0
  have hinit : listRowSpan n ([], L) = Submodule.span ℚ {u | ∃ r ∈ L, u = listToVec n r} := by
    simp [listRowSpan]
  rw [hinit] at hspan
  rw [← hspan]
  refine le_antisymm (Submodule.span_le.mpr fun u ⟨q, hq, hu⟩ ↦
    Submodule.subset_span ⟨q.2, List.mem_append_left _ (List.mem_map_of_mem hq), hu⟩)
    (listRowSpan_le (fun q hq ↦ Submodule.subset_span ⟨q, hq, rfl⟩) fun w hw ↦ ?_)
  have hw0 : listToVec n w = 0 := by
    ext d
    exact hend.todo_eq_zero w hw d.1 d.2 (by simp)
  rw [hw0]
  exact zero_mem _

private lemma find?_fst_eq_some {α : Type*} {xs : List (ℕ × α)}
    (hnd : (xs.map Prod.fst).Nodup) {r : ℕ × α} (hr : r ∈ xs) :
    xs.find? (fun r' ↦ decide (r'.1 = r.1)) = some r := by
  induction xs with
  | nil => cases hr
  | cons x xs ih =>
    simp only [List.map_cons, List.nodup_cons, List.mem_map] at hnd
    rcases List.mem_cons.mp hr with rfl | hr
    · simp
    · have hne : x.1 ≠ r.1 := fun hx ↦ hnd.1 ⟨r, hr, hx.symm⟩
      simp [hne, ih hnd.2 hr]

private lemma listKernelVector_dotProduct_zero {n : ℕ} {rr : List (ℕ × List ℚ)}
    (hs : IsListRREFState n [] (rr, [])) {j : ℕ} (hj : j < n)
    (hfree : rr.all (fun q ↦ q.1 != j) = true) :
    ∀ q ∈ rr, listToVec n q.2 ⬝ᵥ listToVec n (listKernelVector n rr j) = 0 := by
  intro q hq
  have hnd : (rr.map Prod.fst).Nodup := (hs.pivot_pairwise.imp ne_of_lt).nodup
  have hval : ∀ c : Fin n, listToVec n (listKernelVector n rr j) c =
      (if c.1 = j then 1 else 0) -
        match rr.find? (fun r ↦ decide (r.1 = c.1)) with
        | some r => r.2.getD j 0
        | none => 0 := by
    intro c
    have hlen : (listKernelVector n rr j).length = n := by simp [listKernelVector]
    rw [listToVec, getD_eq_zero_of_lt hlen c.2]
    simp only [listKernelVector, List.getElem_map, List.getElem_range]
    split_ifs with hcj
    · have hnone : rr.find? (fun r ↦ decide (r.1 = c.1)) = none := by
        rw [List.find?_eq_none]
        intro r hr
        have hne := List.all_eq_true.mp hfree r hr
        simp only [bne_iff_ne, ne_eq, decide_eq_true_eq] at hne ⊢
        exact fun hrc ↦ hne (hrc.trans hcj)
      rw [hnone]; ring
    · cases rr.find? (fun r ↦ decide (r.1 = c.1)) <;> ring
  have hdot1 : ∑ c : Fin n, listToVec n q.2 c * (if c.1 = j then (1 : ℚ) else 0) =
      q.2.getD j 0 := by
    rw [Finset.sum_eq_single ⟨j, hj⟩ (fun c _ hne ↦ by
        rw [ite_eq_right (fun h ↦ hne (Fin.ext h)), mul_zero])
      (fun h ↦ absurd (Finset.mem_univ _) h), ite_eq_left rfl, mul_one]
    rfl
  have hdot2 : ∑ c : Fin n, listToVec n q.2 c *
      (match rr.find? (fun r ↦ decide (r.1 = c.1)) with
        | some r => r.2.getD j 0
        | none => 0) = q.2.getD j 0 := by
    rw [Finset.sum_eq_single ⟨q.1, hs.fst_lt q hq⟩]
    · rw [find?_fst_eq_some hnd hq, listToVec, hs.self q hq, one_mul]
    · intro c _ hcne
      rcases hfc : rr.find? (fun r ↦ decide (r.1 = c.1)) with _ | r
      · rw [hfc, mul_zero]
      · have hr : r ∈ rr := List.mem_of_find?_eq_some hfc
        have hrc : r.1 = c.1 := by simpa using List.find?_some hfc
        have hrq : r.1 ≠ q.1 := fun h ↦ hcne (Fin.ext (hrc.symm.trans h))
        rw [hfc]
        dsimp only
        rw [listToVec, ← hrc, hs.eq_zero_of_ne q hq r hr hrq, zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [dotProduct, hval, mul_sub, Finset.sum_sub_distrib, hdot1, hdot2, sub_self]

/-- Soundness and completeness of `isSeparableBool` (`lem:separable-decide`). -/
theorem isSeparableBool_eq_true_iff (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    isSeparableBool n L = true ↔ (ofArcList n L).IsSeparable := by
  classical
  let rows : List (List ℚ) :=
    (L.filter fun e ↦ e.1.1 < n && e.1.2 < n && e.2.1 < n && e.2.2 < n).map fun e ↦
      (List.range n).map fun j ↦
        (if e.1.1 = j then (1 : ℚ) else 0) + (if e.1.2 = j then 1 else 0) -
          (if e.2.1 = j then 1 else 0) - (if e.2.2 = j then 1 else 0)
  have hrows_len : ∀ r ∈ rows, r.length = n := by
    intro r hr
    dsimp only [rows] at hr
    rcases List.mem_map.mp hr with ⟨_, _, rfl⟩
    simp
  have hrows_vec : {u | ∃ r ∈ rows, u = listToVec n r} =
      {u | ∃ k : Fin (validArcRowsRat n L).length, u = validArcMatrixRat n L k} := by
    have hvr : rows = (validArcRowsRat n L).map List.ofFn := by
      simp only [rows, validArcRowsRat_def, List.map_map]
      refine List.map_congr_left fun e _ ↦ List.ext_getElem (by simp) fun k _ _ ↦ by simp
    ext u
    simp only [hvr, List.mem_map, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, ⟨r, hr, rfl⟩, rfl⟩
      obtain ⟨k, hk⟩ := List.get_of_mem hr
      refine ⟨k, ?_⟩
      ext c
      rw [validArcMatrixRat_apply, hk, listToVec, getD_eq_zero_of_lt (by simp) c.2,
        List.getElem_ofFn]
    · rintro ⟨k, rfl⟩
      refine ⟨List.ofFn (validArcMatrixRat n L k), ⟨validArcMatrixRat n L k, ?_, rfl⟩, ?_⟩
      · rw [validArcMatrixRat_apply]; exact List.get_mem _ _
      · ext c
        rw [listToVec, getD_eq_zero_of_lt (by simp) c.2, List.getElem_ofFn]
  have hs0 : IsListRREFState n (List.range n) ([], rows) :=
    { fst_lt := by simp, fst_len := by simp, snd_len := hrows_len, pivot_lt := by simp,
      pivot_pairwise := by simp, self := by simp, eq_zero_of_ne := by simp,
      todo_eq_zero := fun _ _ d hd hnot ↦ absurd (List.mem_range.mpr hd) hnot }
  have hcb : ∀ j ∈ List.range n, j < n := fun _ hj ↦ List.mem_range.mp hj
  have hpw : (List.range n).Pairwise (· < ·) := by
    rw [List.pairwise_iff_getElem]; exact fun _ _ _ _ h ↦ by simpa using h
  have hend := isListRREFState_rowReduceAux (List.range n) hcb hpw hs0
  let rr := listRowReduce n rows
  have hend_rr : IsListRREFState n [] (rr, []) :=
    { fst_lt := hend.fst_lt, fst_len := hend.fst_len, snd_len := by simp,
      pivot_lt := by simp, pivot_pairwise := hend.pivot_pairwise, self := hend.self,
      eq_zero_of_ne := hend.eq_zero_of_ne, todo_eq_zero := by simp }
  have hspan := listRowReduce_span rows hrows_len
  simp only [isSeparableBool, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true, List.mem_map, List.mem_filter, decide_eq_true_eq]
  constructor
  · intro h s t hξ
    by_contra hne
    rcases h s.1 s.2 t.1 t.2 with hst | ⟨v, ⟨j, ⟨hj, hfree⟩, rfl⟩, hdiff⟩
    · exact hne (Fin.ext hst)
    · have hdot_rr : ∀ q ∈ rr, listToVec n q.2 ⬝ᵥ listToVec n (listKernelVector n rr j) = 0 :=
        listKernelVector_dotProduct_zero hend_rr hj (List.all_eq_true.mpr hfree)
      have hdot_rows : ∀ r ∈ rows, listToVec n r ⬝ᵥ listToVec n (listKernelVector n rr j) = 0 := by
        intro r hr
        have hmem : listToVec n r ∈ Submodule.span ℚ {u | ∃ q ∈ rr, u = listToVec n q.2} := by
          rw [hspan]
          exact Submodule.subset_span ⟨r, hr, rfl⟩
        generalize hvec : listToVec n r = u at hmem ⊢
        clear hvec hr
        induction hmem using Submodule.span_induction with
        | mem u hu => obtain ⟨q, hq, rfl⟩ := hu; exact hdot_rr q hq
        | zero => simp [dotProduct]
        | add x y _ _ hx hy =>
          simp only [dotProduct, Pi.add_apply, add_mul, Finset.sum_add_distrib] at hx hy ⊢
          linarith
        | smul a x _ hx =>
          simp only [dotProduct, Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum] at hx ⊢
          rw [hx, mul_zero]
      have hmem_phi : (fun c : Fin n ↦ ((listToVec n (listKernelVector n rr j) c : ℚ) : ℝ)) ∈
          (ofArcList n L).mapPhi := by
        rw [mem_mapPhi_ofArcList_iff_dot]
        intro k
        have hmem_vec : validArcMatrixRat n L k ∈ {u | ∃ r ∈ rows, u = listToVec n r} := by
          rw [hrows_vec]; exact ⟨k, rfl⟩
        obtain ⟨r, hr, heq⟩ := hmem_vec
        have hd := hdot_rows r hr
        rw [← heq] at hd
        have hcast : ((validArcMatrixRat n L k ⬝ᵥ listToVec n (listKernelVector n rr j) : ℚ) : ℝ) =
            0 := by simp [hd]
        simpa [dotProduct, Rat.cast_sum, Rat.cast_mul] using hcast
      have hξ0 := hξ ⟨_, hmem_phi⟩
      have hrat0 := Rat.cast_injective (α := ℝ) hξ0
      exact hdiff (by simpa [listToVec] using hrat0)
  · intro h s hs t ht
    rcases eq_or_ne s t with rfl | hne
    · exact Or.inl rfl
    · right
      have hne_fin : (⟨s, hs⟩ : Fin n) ≠ ⟨t, ht⟩ := fun h' ↦ hne (congrArg Fin.val h')
      have hnot : ¬ ∀ ξ : (ofArcList n L).mapPhi,
          (ξ : Fin n → ℝ) ⟨s, hs⟩ = (ξ : Fin n → ℝ) ⟨t, ht⟩ := fun hall ↦ hne_fin (h _ _ hall)
      push Not at hnot
      obtain ⟨ξ, hξ⟩ := hnot
      have hdot_rr : ∀ q ∈ rr,
          (fun c : Fin n ↦ (listToVec n q.2 c : ℝ)) ⬝ᵥ (ξ : Fin n → ℝ) = 0 := by
        have hdot_rows : ∀ r ∈ rows,
            (fun c : Fin n ↦ (listToVec n r c : ℝ)) ⬝ᵥ (ξ : Fin n → ℝ) = 0 := by
          intro r hr
          have hmem : listToVec n r ∈
              {u | ∃ k : Fin (validArcRowsRat n L).length, u = validArcMatrixRat n L k} := by
            rw [← hrows_vec]; exact ⟨r, hr, rfl⟩
          obtain ⟨k, hk⟩ := hmem
          rw [hk]
          exact (mem_mapPhi_ofArcList_iff_dot ξ.1).mp ξ.2 k
        intro q hq
        have hmem : listToVec n q.2 ∈ Submodule.span ℚ {u | ∃ r ∈ rows, u = listToVec n r} := by
          rw [← hspan]
          exact Submodule.subset_span ⟨q, hq, rfl⟩
        generalize hvec : listToVec n q.2 = u at hmem ⊢
        clear hvec
        induction hmem using Submodule.span_induction with
        | mem u hu => obtain ⟨r, hr, rfl⟩ := hu; exact hdot_rows r hr
        | zero => simp [dotProduct]
        | add x y _ _ hx hy =>
          simp only [Pi.add_apply, Rat.cast_add, add_mul, Finset.sum_add_distrib, dotProduct]
            at hx hy ⊢
          linarith
        | smul a x _ hx =>
          simp only [Pi.smul_apply, smul_eq_mul, Rat.cast_mul, mul_assoc, ← Finset.mul_sum,
            dotProduct] at hx ⊢
          rw [hx, mul_zero]
      have hexp : ∀ c : Fin n,
          (ξ : Fin n → ℝ) c = ∑ j ∈ (Finset.univ.filter fun j : Fin n ↦
            rr.all fun q ↦ q.1 != j.1),
            (ξ : Fin n → ℝ) j * ((listKernelVector n rr j.1).getD c.1 0 : ℝ) := by
        intro c
        have hnd : (rr.map Prod.fst).Nodup := (hend.pivot_pairwise.imp ne_of_lt).nodup
        by_cases hcf : rr.all (fun q ↦ q.1 != c.1) = true
        · rw [Finset.sum_eq_single c
            (fun j hj hne ↦ by
              have hlen : (listKernelVector n rr j.1).length = n := by simp [listKernelVector]
              rw [getD_eq_zero_of_lt hlen c.2]
              simp only [listKernelVector, List.getElem_map, List.getElem_range]
              have hne' : c.1 ≠ j.1 := fun heq ↦ hne (Fin.ext heq.symm)
              have hnone : rr.find? (fun q ↦ decide (q.1 = c.1)) = none := by
                rw [List.find?_eq_none]
                intro q hq
                have := List.all_eq_true.mp hcf q hq
                simpa using this
              simp [hne', hnone])
            (fun h ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ c, hcf⟩) h)]
          have hlen : (listKernelVector n rr c.1).length = n := by simp [listKernelVector]
          rw [getD_eq_zero_of_lt hlen c.2]
          simp [listKernelVector]
        · simp only [List.all_eq_true, bne_iff_ne, ne_eq, not_forall, not_not] at hcf
          obtain ⟨q, hq, hqc⟩ := hcf
          have hfind_c : rr.find? (fun r ↦ decide (r.1 = c.1)) = some q := by
            simpa [hqc] using find?_fst_eq_some hnd hq
          have hdotq := hdot_rr q hq
          have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun d : Fin n ↦ rr.all (fun r ↦ r.1 != d.1))
            (fun d : Fin n ↦ (listToVec n q.2 d : ℝ) * (ξ : Fin n → ℝ) d)
          have hnot_free : ∑ d ∈ Finset.univ.filter (fun d : Fin n ↦
              ¬ (rr.all (fun r ↦ r.1 != d.1) = true)),
              (listToVec n q.2 d : ℝ) * (ξ : Fin n → ℝ) d = (ξ : Fin n → ℝ) c := by
            rw [Finset.sum_eq_single c]
            · rw [listToVec, ← hqc, hend.self q hq, Rat.cast_one, one_mul]
            · intro d hd hdc
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.all_eq_true, bne_iff_ne,
                ne_eq, not_forall, not_not] at hd
              obtain ⟨r, hr, hrd⟩ := hd
              have hrq : r.1 ≠ q.1 := fun h ↦ hdc (Fin.ext (hrd.symm.trans (h.trans hqc)))
              rw [listToVec, ← hrd, hend.eq_zero_of_ne q hq r hr hrq, Rat.cast_zero, zero_mul]
            · intro hc_not
              exfalso
              apply hc_not
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.all_eq_true, bne_iff_ne,
                ne_eq, not_forall, not_not]
              exact ⟨q, hq, hqc⟩
          rw [dotProduct] at hdotq
          rw [hnot_free, hdotq] at hsplit
          have hker_term : ∑ j ∈ (Finset.univ.filter fun j : Fin n ↦ rr.all fun r ↦ r.1 != j.1),
              (ξ : Fin n → ℝ) j * ((listKernelVector n rr j.1).getD c.1 0 : ℝ) =
              - ∑ d ∈ (Finset.univ.filter fun d : Fin n ↦ rr.all fun r ↦ r.1 != d.1),
                (listToVec n q.2 d : ℝ) * (ξ : Fin n → ℝ) d := by
            rw [← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjfree := (Finset.mem_filter.mp hj).2
            have hcj : c.1 ≠ j.1 := fun heq ↦ by
              have := List.all_eq_true.mp hjfree q hq
              simp [← heq, hqc] at this
            have hlen : (listKernelVector n rr j.1).length = n := by simp [listKernelVector]
            rw [getD_eq_zero_of_lt hlen c.2]
            simp only [listKernelVector, List.getElem_map, List.getElem_range]
            simp only [hcj, ↓reduceIte, hfind_c, Rat.cast_neg, listToVec]
            ring
          linarith
      have hsome : ∃ j : Fin n, (rr.all fun q ↦ q.1 != j.1) = true ∧
          (listKernelVector n rr j.1).getD s 0 ≠ (listKernelVector n rr j.1).getD t 0 := by
        by_contra hall
        push Not at hall
        apply hξ
        rw [hexp ⟨s, hs⟩, hexp ⟨t, ht⟩]
        exact Finset.sum_congr rfl fun j hj ↦ by rw [hall j (Finset.mem_filter.mp hj).2]
      obtain ⟨j, hjfree, hdiff⟩ := hsome
      refine ⟨listKernelVector n rr j.1,
        ⟨j.1, ⟨j.2, List.all_eq_true.mp hjfree⟩, rfl⟩, hdiff⟩

end Papers.arxiv_2410_11292
