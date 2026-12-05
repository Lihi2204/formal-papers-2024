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

public import Papers.arxiv_2410_11292.ListRowReduce
public import Mathlib.Computability.RE

import PaperLib.Computability.ComputableAnalysis.EffectiveEncoding

/-!
# Constructive Decidability of Separability (`lem:separable-decide`)

Constructive `PrimrecPred` (hence `ComputablePred`) proof of `lem:separable-decide`
(`main.tex:287-296`) showing that `(ofArcList p.1 p.2).IsSeparable` is decidable. To keep the
primitive-recursive encoding fast and elementary, rational entries are represented as integer pairs
`(num, den) : ℤ × ℤ` with nonzero denominators and simulated against `isSeparableBool`.

## Main declarations

- `Papers.arxiv_2410_11292.computablePred_isSeparable`: computability of
  `(ofArcList n L).IsSeparable`.
-/

@[expose] public section

namespace Papers.arxiv_2410_11292

private abbrev QPair := ℤ × ℤ

private def qToRat (x : QPair) : ℚ :=
  (x.1 : ℚ) / (x.2 : ℚ)

private def qZero : QPair := (0, 1)
private def qOne : QPair := (1, 1)

private def qNeg (x : QPair) : QPair := (-x.1, x.2)
private def qAdd (x y : QPair) : QPair := (x.1 * y.2 + y.1 * x.2, x.2 * y.2)
private def qSub (x y : QPair) : QPair := (x.1 * y.2 - y.1 * x.2, x.2 * y.2)
private def qMul (x y : QPair) : QPair := (x.1 * y.1, x.2 * y.2)
private def qInv (x : QPair) : QPair := (x.2, x.1)

private def qNeZero (x : QPair) : Bool :=
  decide (x.1 ≠ 0) && decide (x.2 ≠ 0)

private def qNe (x y : QPair) : Bool :=
  decide (x.1 * y.2 ≠ y.1 * x.2)

private lemma qToRat_zero : qToRat qZero = 0 := by simp [qToRat, qZero]
private lemma qToRat_one : qToRat qOne = 1 := by simp [qToRat, qOne]

private lemma qToRat_neg (x : QPair) : qToRat (qNeg x) = -qToRat x := by
  simp [qToRat, qNeg, neg_div]

private lemma qToRat_add {x y : QPair} (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    qToRat (qAdd x y) = qToRat x + qToRat y := by
  have hx' : (x.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hx
  have hy' : (y.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
  simp only [qToRat, qAdd, Int.cast_add, Int.cast_mul]
  field_simp [hx', hy']

private lemma qToRat_sub {x y : QPair} (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    qToRat (qSub x y) = qToRat x - qToRat y := by
  have hx' : (x.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hx
  have hy' : (y.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
  simp only [qToRat, qSub, Int.cast_sub, Int.cast_mul]
  field_simp [hx', hy']

private lemma qToRat_mul (x y : QPair) :
    qToRat (qMul x y) = qToRat x * qToRat y := by
  simp only [qToRat, qMul, Int.cast_mul]
  ring

private lemma qToRat_inv (x : QPair) :
    qToRat (qInv x) = (qToRat x)⁻¹ := by
  simp [qToRat, qInv, inv_div]

private lemma qNeZero_eq_true_iff {x : QPair} (hx : x.2 ≠ 0) :
    qNeZero x = true ↔ qToRat x ≠ 0 := by
  have hx' : (x.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hx
  simp [qNeZero, qToRat, hx, hx', Int.cast_eq_zero]

private lemma qNe_eq_true_iff {x y : QPair} (hx : x.2 ≠ 0) (hy : y.2 ≠ 0) :
    qNe x y = true ↔ qToRat x ≠ qToRat y := by
  have hx' : (x.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hx
  have hy' : (y.2 : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hy
  simp only [qNe, decide_eq_true_eq, qToRat, ne_eq]
  rw [div_eq_div_iff hx' hy']
  exact_mod_cast Iff.rfl

private def qRowSub (c : QPair) (p w : List QPair) : List QPair :=
  List.zipWith (fun a b ↦ qSub a (qMul c b)) w p

private def qRowReduceStep (j : ℕ) (s : List (ℕ × List QPair) × List (List QPair)) :
    List (ℕ × List QPair) × List (List QPair) :=
  match s.2.find? fun w ↦ qNeZero (w.getD j qZero) with
  | none => s
  | some v =>
    let p := v.map (fun x ↦ qMul (qInv (v.getD j qZero)) x)
    (s.1.map (fun q ↦ (q.1, qRowSub (q.2.getD j qZero) p q.2)) ++ [(j, p)],
      s.2.map fun w ↦ qRowSub (w.getD j qZero) p w)

private def qRowReduceAux : List ℕ → List (ℕ × List QPair) × List (List QPair) →
    List (ℕ × List QPair) × List (List QPair)
  | [], s => s
  | j :: cs, s => qRowReduceAux cs (qRowReduceStep j s)

private def qRowReduce (n : ℕ) (L : List (List QPair)) : List (ℕ × List QPair) :=
  (qRowReduceAux (List.range n) ([], L)).1

private def qKernelVector (n : ℕ) (rr : List (ℕ × List QPair)) (j : ℕ) : List QPair :=
  (List.range n).map fun c ↦
    if c = j then qOne
    else match rr.find? (fun q ↦ decide (q.1 = c)) with
      | some q => qNeg (q.2.getD j qZero)
      | none => qZero

private def validRowCell (e : (ℕ × ℕ) × (ℕ × ℕ)) (j : ℕ) : QPair :=
  (((if e.1.1 = j then (1 : ℤ) else 0) + (if e.1.2 = j then 1 else 0) -
    (if e.2.1 = j then 1 else 0) - (if e.2.2 = j then 1 else 0)), 1)

private def validRow (n : ℕ) (e : (ℕ × ℕ) × (ℕ × ℕ)) : List QPair :=
  (List.range n).map (validRowCell e)

private def validRowsPair (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) : List (List QPair) :=
  (L.filter fun e ↦ e.1.1 < n && e.1.2 < n && e.2.1 < n && e.2.2 < n).map (validRow n)

private def isSeparablePairBool (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) : Bool :=
  let rr := qRowReduce n (validRowsPair n L)
  let basis := ((List.range n).filter fun j ↦ rr.all fun q ↦ q.1 != j).map
    (qKernelVector n rr)
  (List.range n).all fun s ↦ (List.range n).all fun t ↦
    (s == t) || basis.any fun v ↦ qNe (v.getD s qZero) (v.getD t qZero)

private def RowDenNeZero (w : List QPair) : Prop :=
  ∀ x ∈ w, x.2 ≠ 0

private def StateDenNeZero (s : List (ℕ × List QPair) × List (List QPair)) : Prop :=
  (∀ q ∈ s.1, RowDenNeZero q.2) ∧ ∀ w ∈ s.2, RowDenNeZero w

private def stateToRat (s : List (ℕ × List QPair) × List (List QPair)) :
    List (ℕ × List ℚ) × List (List ℚ) :=
  (s.1.map fun q ↦ (q.1, q.2.map qToRat), s.2.map fun w ↦ w.map qToRat)

private lemma getD_qToRat (w : List QPair) (j : ℕ) :
    (w.map qToRat).getD j 0 = qToRat (w.getD j qZero) := by
  induction w generalizing j with
  | nil => simp [qToRat_zero]
  | cons a as ih =>
    cases j with
    | zero => rfl
    | succ j => simpa using ih j

private lemma getD_den_ne_zero {w : List QPair} (hw : RowDenNeZero w) (j : ℕ) :
    (w.getD j qZero).2 ≠ 0 := by
  induction w generalizing j with
  | nil => simp [qZero]
  | cons a as ih =>
    cases j with
    | zero => exact hw a List.mem_cons_self
    | succ j => exact ih (fun x hx ↦ hw x (List.mem_cons_of_mem _ hx)) j

private lemma qRowSub_den_ne_zero {c : QPair} {p w : List QPair} (hc : c.2 ≠ 0)
    (hp : RowDenNeZero p) (hw : RowDenNeZero w) : RowDenNeZero (qRowSub c p w) := by
  intro x hx
  induction w generalizing p with
  | nil => simp [qRowSub] at hx
  | cons a as ih =>
    cases p with
    | nil => simp [qRowSub] at hx
    | cons b bs =>
      simp only [qRowSub, List.zipWith_cons_cons, List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact mul_ne_zero (hw a List.mem_cons_self) (mul_ne_zero hc (hp b List.mem_cons_self))
      · exact ih (fun y hy ↦ hp y (List.mem_cons_of_mem _ hy))
          (fun y hy ↦ hw y (List.mem_cons_of_mem _ hy)) hx

private lemma qRowSub_map_qToRat {c : QPair} {p w : List QPair} (hc : c.2 ≠ 0)
    (hp : RowDenNeZero p) (hw : RowDenNeZero w) :
    (qRowSub c p w).map qToRat = listRowSub (qToRat c) (p.map qToRat) (w.map qToRat) := by
  rw [listRowSub_def]
  induction w generalizing p with
  | nil => simp [qRowSub]
  | cons a as ih =>
    cases p with
    | nil => simp [qRowSub]
    | cons b bs =>
      have ha := hw a List.mem_cons_self
      have hb := hp b List.mem_cons_self
      have hcb : (qMul c b).2 ≠ 0 := mul_ne_zero hc hb
      simp only [qRowSub, List.zipWith_cons_cons, List.map_cons]
      refine congrArg₂ (· :: ·) ?_
        (ih (fun x hx ↦ hp x (List.mem_cons_of_mem _ hx))
          (fun x hx ↦ hw x (List.mem_cons_of_mem _ hx)))
      rw [qToRat_sub ha hcb, qToRat_mul]

private lemma qRowReduceStep_spec (j : ℕ) {s : List (ℕ × List QPair) × List (List QPair)}
    (hs : StateDenNeZero s) :
    StateDenNeZero (qRowReduceStep j s) ∧
      stateToRat (qRowReduceStep j s) = listRowReduceStep j (stateToRat s) := by
  rw [listRowReduceStep_def]
  dsimp only [qRowReduceStep, stateToRat]
  have hfind : ∀ l : List (List QPair), (∀ w ∈ l, RowDenNeZero w) →
      (l.map fun w ↦ w.map qToRat).find? (fun w ↦ decide (w.getD j 0 ≠ 0)) =
        (l.find? fun w ↦ qNeZero (w.getD j qZero)).map (List.map qToRat) := by
    intro l hl
    induction l with
    | nil => rfl
    | cons w ws ih =>
      have hw := hl w List.mem_cons_self
      have hden := getD_den_ne_zero hw j
      rw [List.map_cons, List.find?_cons, List.find?_cons, getD_qToRat]
      by_cases h0 : qToRat (w.getD j qZero) = 0
      · have hq : qNeZero (w.getD j qZero) = false :=
          Bool.eq_false_iff.mpr fun ht ↦ (qNeZero_eq_true_iff hden).mp ht h0
        simp only [h0, hq, ne_eq, not_true_eq_false, decide_false]
        exact ih fun u hu ↦ hl u (List.mem_cons_of_mem _ hu)
      · have hq : qNeZero (w.getD j qZero) = true := (qNeZero_eq_true_iff hden).mpr h0
        simp only [h0, hq, ne_eq, not_false_eq_true, decide_true, Option.map_some]
  rw [hfind s.2 hs.2]
  rcases hres : s.2.find? (fun w ↦ qNeZero (w.getD j qZero)) with _ | v
  · rw [hres]
    exact ⟨hs, rfl⟩
  · rw [hres]
    have hv_mem : v ∈ s.2 := List.mem_of_find?_eq_some hres
    have hv_den : RowDenNeZero v := hs.2 v hv_mem
    have hvj_nz : qNeZero (v.getD j qZero) = true := by simpa using List.find?_some hres
    have hvj_den : (v.getD j qZero).2 ≠ 0 := getD_den_ne_zero hv_den j
    have hvj_num : (v.getD j qZero).1 ≠ 0 := by
      simp only [qNeZero, Bool.and_eq_true, decide_eq_true_eq] at hvj_nz
      exact hvj_nz.1
    let p : List QPair := v.map fun x ↦ qMul (qInv (v.getD j qZero)) x
    have hp_den : RowDenNeZero p := by
      intro x hx
      rcases List.mem_map.mp hx with ⟨a, ha, rfl⟩
      exact mul_ne_zero hvj_num (hv_den a ha)
    have hp_rat : p.map qToRat = (v.map qToRat).map fun x ↦ ((v.map qToRat).getD j 0)⁻¹ * x := by
      simp only [p, List.map_map, getD_qToRat]
      refine List.map_congr_left fun a _ ↦ ?_
      simp [qToRat_mul, qToRat_inv]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro _ h
      rcases List.mem_append.mp h with h1 | h2
      · rcases List.mem_map.mp h1 with ⟨q, hq, rfl⟩
        exact qRowSub_den_ne_zero (getD_den_ne_zero (hs.1 q hq) j) hp_den (hs.1 q hq)
      · rcases List.mem_singleton.mp h2 with rfl
        exact hp_den
    · rintro _ h
      rcases List.mem_map.mp h with ⟨w, hw, rfl⟩
      exact qRowSub_den_ne_zero (getD_den_ne_zero (hs.2 w hw) j) hp_den (hs.2 w hw)
    · simp only [Option.map_some, List.map_append, List.map_map, List.map_cons, List.map_nil,
        Prod.mk.injEq, getD_qToRat]
      refine ⟨congrArg₂ (· ++ [·])
        (List.map_congr_left fun q hq ↦ ?_) ?_,
        List.map_congr_left fun w hw ↦ ?_⟩
      · simp only [Function.comp_apply, Prod.mk.injEq, true_and]
        have hstep := qRowSub_map_qToRat (getD_den_ne_zero (hs.1 q hq) j) hp_den (hs.1 q hq)
        simpa only [hp_rat, List.map_map, getD_qToRat] using hstep
      · simp only [Prod.mk.injEq, true_and]
        simpa only [p, getD_qToRat, List.map_map] using hp_rat
      · simp only [Function.comp_apply]
        have hstep := qRowSub_map_qToRat (getD_den_ne_zero (hs.2 w hw) j) hp_den (hs.2 w hw)
        simpa only [hp_rat, List.map_map, getD_qToRat] using hstep

private lemma qRowReduceAux_spec (cs : List ℕ) {s : List (ℕ × List QPair) × List (List QPair)}
    (hs : StateDenNeZero s) :
    StateDenNeZero (qRowReduceAux cs s) ∧
      stateToRat (qRowReduceAux cs s) = listRowReduceAux cs (stateToRat s) := by
  induction cs generalizing s with
  | nil => exact ⟨hs, rfl⟩
  | cons j cs ih =>
    obtain ⟨hs', heq'⟩ := qRowReduceStep_spec j hs
    obtain ⟨hs'', heq''⟩ := ih hs'
    exact ⟨hs'', by rw [listRowReduceAux_cons]; simp only [qRowReduceAux, heq'', heq']⟩

private lemma qKernelVector_spec (n : ℕ) {rr : List (ℕ × List QPair)}
    (hrr : ∀ q ∈ rr, RowDenNeZero q.2) (j : ℕ) :
    RowDenNeZero (qKernelVector n rr j) ∧
      (qKernelVector n rr j).map qToRat =
        listKernelVector n (rr.map fun q ↦ (q.1, q.2.map qToRat)) j := by
  have hfind : ∀ l : List (ℕ × List QPair), ∀ c : ℕ,
      (l.map fun q ↦ (q.1, q.2.map qToRat)).find? (fun r ↦ decide (r.1 = c)) =
        (l.find? fun r ↦ decide (r.1 = c)).map fun r ↦ (r.1, r.2.map qToRat) := by
    intro l c
    induction l with
    | nil => rfl
    | cons r rs ih =>
      simp only [List.map_cons, List.find?_cons]
      cases decide (r.1 = c) <;> simp [ih]
  refine ⟨?_, ?_⟩
  · intro x hx
    simp only [qKernelVector, List.mem_map, List.mem_range] at hx
    obtain ⟨c, _, rfl⟩ := hx
    split_ifs with hcj
    · simp [qOne]
    · rcases hres : rr.find? (fun q ↦ decide (q.1 = c)) with _ | r
      · rw [hres]
        simp [qZero]
      · rw [hres]
        have hr : r ∈ rr := List.mem_of_find?_eq_some hres
        exact getD_den_ne_zero (hrr r hr) j
  · rw [listKernelVector_def]
    simp only [qKernelVector, List.map_map]
    refine List.map_congr_left fun c _ ↦ ?_
    simp only [Function.comp_apply, hfind rr c]
    split_ifs with hcj
    · exact qToRat_one
    · rcases hres : rr.find? (fun q ↦ decide (q.1 = c)) with _ | r
      · rw [hres]
        exact qToRat_zero
      · rw [hres]
        dsimp only [Option.map_some]
        rw [qToRat_neg, getD_qToRat]

private lemma isSeparablePairBool_eq_isSeparableBool (n : ℕ) (L : List ((ℕ × ℕ) × (ℕ × ℕ))) :
    isSeparablePairBool n L = isSeparableBool n L := by
  let L' := L.filter fun e ↦ e.1.1 < n && e.1.2 < n && e.2.1 < n && e.2.2 < n
  let rowsP : List (List QPair) := validRowsPair n L
  let rowsQ : List (List ℚ) := L'.map fun e ↦
    (List.range n).map fun j ↦
      (if e.1.1 = j then (1 : ℚ) else 0) + (if e.1.2 = j then 1 else 0) -
        (if e.2.1 = j then 1 else 0) - (if e.2.2 = j then 1 else 0)
  have hrows_den : ∀ w ∈ rowsP, RowDenNeZero w := by
    intro w hw
    rcases List.mem_map.mp hw with ⟨e, _, rfl⟩
    intro x hx
    rcases List.mem_map.mp hx with ⟨j, _, rfl⟩
    exact one_ne_zero
  have hrows_rat : rowsP.map (List.map qToRat) = rowsQ := by
    simp only [rowsP, rowsQ, validRowsPair, List.map_map]
    refine List.map_congr_left fun e _ ↦ ?_
    simp only [Function.comp_apply, validRow, List.map_map]
    refine List.map_congr_left fun j _ ↦ ?_
    simp only [Function.comp_apply, validRowCell, qToRat, Int.cast_one, div_one, Int.cast_sub,
      Int.cast_add]
    split_ifs <;> norm_num
  obtain ⟨hs_den, hs_rat⟩ :=
    qRowReduceAux_spec (s := ([], rowsP)) (List.range n) ⟨by simp, hrows_den⟩
  let rrP := qRowReduce n rowsP
  let rrQ := listRowReduce n rowsQ
  have hrr_den : ∀ q ∈ rrP, RowDenNeZero q.2 := hs_den.1
  have hrr_rat : rrP.map (fun q ↦ (q.1, q.2.map qToRat)) = rrQ := by
    have h1 := congrArg Prod.fst hs_rat
    rw [show rrQ = (listRowReduceAux (List.range n) ([], rowsQ)).1 from listRowReduce_def n rowsQ]
    simpa [rrP, qRowReduce, stateToRat, hrows_rat] using h1
  have hall_eq : ∀ j : ℕ, (rrP.all fun q ↦ q.1 != j) = (rrQ.all fun q ↦ q.1 != j) := by
    intro j
    rw [← hrr_rat]
    induction rrP with
    | nil => rfl
    | cons q qs ih => simp [ih]
  let basisP :=
    ((List.range n).filter fun j ↦ rrP.all fun q ↦ q.1 != j).map (qKernelVector n rrP)
  let basisQ :=
    ((List.range n).filter fun j ↦ rrQ.all fun q ↦ q.1 != j).map (listKernelVector n rrQ)
  have hbasis_den : ∀ v ∈ basisP, RowDenNeZero v := by
    intro v hv
    rcases List.mem_map.mp hv with ⟨j, _, rfl⟩
    exact (qKernelVector_spec n hrr_den j).1
  have hbasis_rat : basisP.map (List.map qToRat) = basisQ := by
    have hfilt : ((List.range n).filter fun j ↦ rrP.all fun q ↦ q.1 != j) =
        ((List.range n).filter fun j ↦ rrQ.all fun q ↦ q.1 != j) := by
      refine List.filter_congr fun j _ ↦ by rw [hall_eq j]
    simp only [basisP, basisQ, hfilt, List.map_map]
    refine List.map_congr_left fun j _ ↦ ?_
    simp only [Function.comp_apply, (qKernelVector_spec n hrr_den j).2, hrr_rat]
  have hany_eq : ∀ s t : ℕ,
      (basisP.any fun v ↦ qNe (v.getD s qZero) (v.getD t qZero)) =
        (basisQ.any fun v ↦ decide (v.getD s 0 ≠ v.getD t 0)) := by
    intro s t
    rw [← hbasis_rat]
    revert hbasis_den
    generalize basisP = bP
    intro hbasis_den
    induction bP with
    | nil => rfl
    | cons v vs ih =>
      have hv := hbasis_den v List.mem_cons_self
      have hds := getD_den_ne_zero hv s
      have hdt := getD_den_ne_zero hv t
      simp only [List.any_cons, List.map_cons, getD_qToRat]
      have hq : qNe (v.getD s qZero) (v.getD t qZero) =
          decide (qToRat (v.getD s qZero) ≠ qToRat (v.getD t qZero)) :=
        Bool.eq_iff_iff.mpr (by simpa using qNe_eq_true_iff hds hdt)
      rw [hq, ih (fun w hw ↦ hbasis_den w (List.mem_cons_of_mem _ hw))]
  rw [isSeparableBool_def]
  simp only [isSeparablePairBool]
  change (List.range n).all (fun s ↦ (List.range n).all fun t ↦
      (s == t) || basisP.any fun v ↦ qNe (v.getD s qZero) (v.getD t qZero)) =
    (List.range n).all (fun s ↦ (List.range n).all fun t ↦
      (s == t) || basisQ.any fun v ↦ decide (v.getD s 0 ≠ v.getD t 0))
  simp_rw [hany_eq]

private lemma primrec_list_any {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α × β → Bool} (hf : Primrec f) (hp : Primrec p) :
    Primrec (fun a ↦ (f a).any fun b ↦ p (a, b)) := by
  have hmap : Primrec (fun a ↦ (f a).map fun b ↦ p (a, b)) := Primrec.list_map hf hp
  have hfold : Primrec (fun bs : List Bool ↦ bs.foldl (· || ·) false) :=
    Primrec.list_foldl Primrec.id (Primrec.const false)
      (Primrec.or.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  refine (hfold.comp hmap).of_eq fun a ↦ ?_
  clear hmap hfold hf hp
  induction (f a) with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.foldl_cons, Bool.false_or, List.any_cons]
    cases p (a, x)
    · simpa using ih
    · clear ih
      induction xs with
      | nil => simp
      | cons y ys ihy => simpa [List.foldl_cons] using ihy

private lemma primrec_list_all {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α × β → Bool} (hf : Primrec f) (hp : Primrec p) :
    Primrec (fun a ↦ (f a).all fun b ↦ p (a, b)) := by
  have hnot : Primrec (fun x : α × β ↦ !p x) := Primrec.not.comp hp
  refine (Primrec.not.comp (primrec_list_any hf hnot)).of_eq fun a ↦ ?_
  clear hnot hf hp
  induction (f a) <;> simp [*]

private lemma primrec_list_filter {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α × β → Bool} (hf : Primrec f) (hp : Primrec p) :
    Primrec (fun a ↦ (f a).filter fun b ↦ p (a, b)) := by
  have hflat : Primrec (fun a ↦ (f a).flatMap fun b ↦ if p (a, b) then [b] else []) :=
    Primrec.list_flatMap hf <|
      Primrec.ite (Primrec.eq.comp hp (Primrec.const true))
        (Primrec.list_cons.comp Primrec.snd (Primrec.const []))
        (Primrec.const [])
  refine hflat.of_eq fun a ↦ ?_
  clear hflat hf hp
  induction (f a) with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.filter_cons]
    cases p (a, x) <;> simp [ih]

private lemma primrec_list_find {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {p : α × β → Bool} (hf : Primrec f) (hp : Primrec p) :
    Primrec (fun a ↦ (f a).find? fun b ↦ p (a, b)) := by
  have hfold : Primrec (fun a ↦ (f a).foldr
      (fun b acc ↦ if p (a, b) then some b else acc) none) :=
    Primrec.list_foldr hf (Primrec.const (none : Option β)) <|
      (Primrec.ite (Primrec.eq.comp
          (hp.comp (Primrec.pair Primrec.fst (Primrec.fst.comp Primrec.snd)))
          (Primrec.const true))
        (Primrec.option_some.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)).to₂
  refine hfold.of_eq fun a ↦ ?_
  clear hfold hf hp
  induction (f a) with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.foldr_cons, List.find?_cons]
    cases p (a, x) <;> simp [ih]

private lemma primrec_qNeg : Primrec qNeg :=
  Primrec.pair (Computability.primrec_int_neg.comp Primrec.fst) Primrec.snd

private lemma primrec_qAdd : Primrec₂ qAdd :=
  Primrec₂.mk <| Primrec.pair
    (Computability.primrec_int_add.comp
      (Computability.primrec_int_mul.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd))
      (Computability.primrec_int_mul.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.fst)))
    (Computability.primrec_int_mul.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd))

private lemma primrec_qSub : Primrec₂ qSub :=
  Primrec₂.mk <| Primrec.pair
    (Computability.primrec_int_sub.comp
      (Computability.primrec_int_mul.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.snd.comp Primrec.snd))
      (Computability.primrec_int_mul.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.fst)))
    (Computability.primrec_int_mul.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd))

private lemma primrec_qMul : Primrec₂ qMul :=
  Primrec₂.mk <| Primrec.pair
    (Computability.primrec_int_mul.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.fst.comp Primrec.snd))
    (Computability.primrec_int_mul.comp (Primrec.snd.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd))

private lemma primrec_qInv : Primrec qInv :=
  Primrec.pair Primrec.snd Primrec.fst

private lemma primrec_qNeZero : Primrec qNeZero :=
  Primrec.and.comp
    (Primrec.not.comp (Primrec.beq.comp Primrec.fst (Primrec.const (0 : ℤ))))
    (Primrec.not.comp (Primrec.beq.comp Primrec.snd (Primrec.const (0 : ℤ))))

private lemma primrec_qNe : Primrec₂ qNe :=
  Primrec₂.mk <| Primrec.not.comp <| Primrec.beq.comp
    (Computability.primrec_int_mul.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.snd))
    (Computability.primrec_int_mul.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.fst))

private lemma primrec_qRowSub :
    Primrec (fun q : QPair × List QPair × List QPair ↦ qRowSub q.1 q.2.1 q.2.2) := by
  have hlen : Primrec (fun q : QPair × List QPair × List QPair ↦
      List.range (min q.2.2.length q.2.1.length)) :=
    Primrec.list_range.comp (Primrec.nat_min.comp
      (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.list_length.comp (Primrec.fst.comp Primrec.snd)))
  have hterm : Primrec₂ (fun (q : QPair × List QPair × List QPair) (i : ℕ) ↦
      qSub (q.2.2.getD i qZero) (qMul q.1 (q.2.1.getD i qZero))) :=
    Primrec₂.mk <| primrec_qSub.comp
      ((Primrec.list_getD qZero).comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
        Primrec.snd)
      (primrec_qMul.comp (Primrec.fst.comp Primrec.fst)
        ((Primrec.list_getD qZero).comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          Primrec.snd))
  refine (Primrec.list_map hlen hterm).of_eq fun q ↦ ?_
  refine List.ext_getElem (by simp [qRowSub]) fun i hi1 _ ↦ ?_
  have hl1 : i < q.2.2.length := by simp at hi1; omega
  have hl2 : i < q.2.1.length := by simp at hi1; omega
  simp [qRowSub, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hl1,
    List.getElem?_eq_getElem hl2]

private lemma primrec_qRowReduceStep :
    Primrec (fun q : ℕ × (List (ℕ × List QPair) × List (List QPair)) ↦
      qRowReduceStep q.1 q.2) := by
  let Q := ℕ × (List (ℕ × List QPair) × List (List QPair))
  let R := Q × List QPair
  have hq1 : Primrec (fun q : Q ↦ q.1) := Primrec.fst
  have hq2 : Primrec (fun q : Q ↦ q.2) := Primrec.snd
  have hq21 : Primrec (fun q : Q ↦ q.2.1) := Primrec.fst.comp hq2
  have hq22 : Primrec (fun q : Q ↦ q.2.2) := Primrec.snd.comp hq2
  have hfind : Primrec (fun q : Q ↦ q.2.2.find? fun w ↦ qNeZero (w.getD q.1 qZero)) :=
    primrec_list_find hq22
      (primrec_qNeZero.comp
        ((Primrec.list_getD qZero).comp Primrec.snd (hq1.comp Primrec.fst)))
  have hr1 : Primrec (fun r : R ↦ r.1) := Primrec.fst
  have hr2 : Primrec (fun r : R ↦ r.2) := Primrec.snd
  have hr11 : Primrec (fun r : R ↦ r.1.1) := hq1.comp hr1
  have hp : Primrec (fun r : R ↦ r.2.map fun x ↦ qMul (qInv (r.2.getD r.1.1 qZero)) x) :=
    Primrec.list_map hr2 <| Primrec₂.mk <| primrec_qMul.comp
      (primrec_qInv.comp ((Primrec.list_getD qZero).comp (hr2.comp Primrec.fst)
        (hr11.comp Primrec.fst)))
      Primrec.snd
  have hmap1 : Primrec (fun r : R ↦
      r.1.2.1.map fun q ↦
        (q.1, qRowSub (q.2.getD r.1.1 qZero)
          (r.2.map fun x ↦ qMul (qInv (r.2.getD r.1.1 qZero)) x) q.2)) :=
    Primrec.list_map (hq21.comp hr1) <| Primrec₂.mk <|
      Primrec.pair (Primrec.fst.comp Primrec.snd) <|
        primrec_qRowSub.comp <| Primrec.pair
          ((Primrec.list_getD qZero).comp (Primrec.snd.comp Primrec.snd) (hr11.comp Primrec.fst))
          (Primrec.pair (hp.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  have hsing : Primrec (fun r : R ↦
      [(r.1.1, r.2.map fun x ↦ qMul (qInv (r.2.getD r.1.1 qZero)) x)]) :=
    Primrec.list_cons.comp (Primrec.pair hr11 hp)
      (Primrec.const ([] : List (ℕ × List QPair)))
  have h2 : Primrec (fun r : R ↦
      r.1.2.2.map fun w ↦
        qRowSub (w.getD r.1.1 qZero)
          (r.2.map fun x ↦ qMul (qInv (r.2.getD r.1.1 qZero)) x) w) :=
    Primrec.list_map (hq22.comp hr1) <| Primrec₂.mk <|
      primrec_qRowSub.comp <| Primrec.pair
        ((Primrec.list_getD qZero).comp Primrec.snd (hr11.comp Primrec.fst))
        (Primrec.pair (hp.comp Primrec.fst) Primrec.snd)
  have hsome : Primrec (fun r : R ↦
      (r.1.2.1.map (fun q ↦ (q.1, qRowSub (q.2.getD r.1.1 qZero)
          (r.2.map fun x ↦ qMul (qInv (r.2.getD r.1.1 qZero)) x) q.2)) ++
        [(r.1.1, r.2.map fun x ↦ qMul (qInv (r.2.getD r.1.1 qZero)) x)],
        r.1.2.2.map fun w ↦
          qRowSub (w.getD r.1.1 qZero)
            (r.2.map fun x ↦ qMul (qInv (r.2.getD r.1.1 qZero)) x) w)) :=
    Primrec.pair (Primrec.list_append.comp hmap1 hsing) h2
  refine (Primrec.option_casesOn hfind hq2 hsome.to₂).of_eq fun q ↦ ?_
  dsimp only [qRowReduceStep]
  cases q.2.2.find? (fun w ↦ qNeZero (w.getD q.1 qZero)) <;> rfl

private lemma primrec_qKernelVector :
    Primrec (fun q : (ℕ × List (ℕ × List QPair)) × ℕ ↦ qKernelVector q.1.1 q.1.2 q.2) := by
  let Q := (ℕ × List (ℕ × List QPair)) × ℕ
  have hq1 : Primrec (fun q : Q ↦ q.1) := Primrec.fst
  have hq2 : Primrec (fun q : Q ↦ q.2) := Primrec.snd
  have hq11 : Primrec (fun q : Q ↦ q.1.1) := Primrec.fst.comp hq1
  have hq12 : Primrec (fun q : Q ↦ q.1.2) := Primrec.snd.comp hq1
  have hfind : Primrec (fun x : Q × ℕ ↦ x.1.1.2.find? fun r ↦ decide (r.1 = x.2)) :=
    primrec_list_find (hq12.comp Primrec.fst)
      ((Primrec.eq (α := ℕ)).decide.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.snd.comp Primrec.fst))
  have hsome : Primrec (fun x : (Q × ℕ) × (ℕ × List QPair) ↦
      qNeg (x.2.2.getD x.1.1.2 qZero)) :=
    primrec_qNeg.comp ((Primrec.list_getD qZero).comp (Primrec.snd.comp Primrec.snd)
      ((hq2.comp Primrec.fst).comp Primrec.fst))
  have hterm : Primrec₂ (fun (q : Q) (c : ℕ) ↦
      if c = q.2 then qOne
      else match q.1.2.find? (fun r ↦ decide (r.1 = c)) with
        | some r => qNeg (r.2.getD q.2 qZero)
        | none => qZero) :=
    Primrec₂.mk <| (Primrec.ite
      (Primrec.eq.comp Primrec.snd (hq2.comp Primrec.fst))
      (Primrec.const qOne)
      (Primrec.option_casesOn hfind (Primrec.const qZero) hsome.to₂)).of_eq fun p ↦ by
      dsimp only
      split_ifs with hc
      · rfl
      · cases p.1.1.2.find? (fun r ↦ decide (r.1 = p.2)) <;> rfl
  exact (Primrec.list_map (Primrec.list_range.comp hq11) hterm).of_eq fun q ↦ by
    simp [qKernelVector]

private lemma primrec_qRowReduce :
    Primrec (fun p : ℕ × List (List QPair) ↦ qRowReduce p.1 p.2) := by
  let S := List (ℕ × List QPair) × List (List QPair)
  have hzero : Primrec (fun p : ℕ × List (List QPair) ↦
      (([] : List (ℕ × List QPair)), p.2)) :=
    Primrec.pair (Primrec.const ([] : List (ℕ × List QPair))) Primrec.snd
  have hstep : Primrec₂ (fun (_ : ℕ × List (List QPair)) (ns : ℕ × S) ↦
      qRowReduceStep ns.1 ns.2) :=
    (primrec_qRowReduceStep.comp (Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.snd.comp Primrec.snd))).to₂
  have haux : Primrec (fun p : ℕ × List (List QPair) ↦
      Nat.rec (motive := fun _ ↦ S) ([], p.2) (fun j s ↦ qRowReduceStep j s) p.1) :=
    Primrec.nat_rec' Primrec.fst hzero hstep
  have hrr_eq : ∀ n : ℕ, ∀ L : List (List QPair),
      qRowReduce n L =
        (Nat.rec (motive := fun _ ↦ S) ([], L) (fun j s ↦ qRowReduceStep j s) n).1 := by
    intro n L
    rw [qRowReduce]
    suffices ∀ m s,
        qRowReduceAux (List.range m) s =
          Nat.rec (motive := fun _ ↦ S) s (fun j acc ↦ qRowReduceStep j acc) m from
      congrArg Prod.fst (this n ([], L))
    intro m
    induction m with
    | zero => intro s; rfl
    | succ m ih =>
      intro s
      have aux_append : ∀ cs₁ cs₂ t, qRowReduceAux (cs₁ ++ cs₂) t =
          qRowReduceAux cs₂ (qRowReduceAux cs₁ t) := by
        intro cs₁ cs₂ t
        induction cs₁ generalizing t with
        | nil => rfl
        | cons a as ihcs => exact ihcs _
      rw [List.range_succ, aux_append, ih]
      rfl
  exact (Primrec.fst.comp haux).of_eq fun p ↦ (hrr_eq _ _).symm

private lemma primrec_validRowCell :
    Primrec (fun y : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦ validRowCell y.1 y.2) := by
  have hu11 : Primrec (fun y : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦
      if y.1.1.1 = y.2 then (1 : ℤ) else 0) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      (Primrec.const 1) (Primrec.const 0)
  have hu12 : Primrec (fun y : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦
      if y.1.1.2 = y.2 then (1 : ℤ) else 0) :=
    Primrec.ite (Primrec.eq.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      (Primrec.const 1) (Primrec.const 0)
  have hu21 : Primrec (fun y : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦
      if y.1.2.1 = y.2 then (1 : ℤ) else 0) :=
    Primrec.ite (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
      (Primrec.const 1) (Primrec.const 0)
  have hu22 : Primrec (fun y : ((ℕ × ℕ) × (ℕ × ℕ)) × ℕ ↦
      if y.1.2.2 = y.2 then (1 : ℤ) else 0) :=
    Primrec.ite (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
      (Primrec.const 1) (Primrec.const 0)
  have hnum := Computability.primrec_int_sub.comp
    (Computability.primrec_int_sub.comp (Computability.primrec_int_add.comp hu11 hu12) hu21) hu22
  exact (Primrec.pair hnum (Primrec.const (1 : ℤ))).of_eq fun _ ↦ rfl

private lemma primrec_validRow :
    Primrec (fun q : ℕ × ((ℕ × ℕ) × (ℕ × ℕ)) ↦ validRow q.1 q.2) := by
  let Q := ℕ × ((ℕ × ℕ) × (ℕ × ℕ))
  have hg : Primrec₂ (fun (q : Q) (j : ℕ) ↦ validRowCell q.2 j) :=
    Primrec₂.mk <| primrec_validRowCell.comp (Primrec.pair (Primrec.snd.comp Primrec.fst)
      Primrec.snd)
  exact (Primrec.list_map (f := fun q : Q ↦ List.range q.1)
    (g := fun (q : Q) (j : ℕ) ↦ validRowCell q.2 j)
    (Primrec.list_range.comp Primrec.fst) hg).of_eq fun _ ↦ rfl

private lemma primrec_validRowsPair :
    Primrec (fun p : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ)) ↦ validRowsPair p.1 p.2) := by
  let P := ℕ × List ((ℕ × ℕ) × (ℕ × ℕ))
  let E := (ℕ × ℕ) × (ℕ × ℕ)
  have hpred : Primrec (fun q : P × E ↦
      decide (q.2.1.1 < q.1.1) && decide (q.2.1.2 < q.1.1) &&
      decide (q.2.2.1 < q.1.1) && decide (q.2.2.2 < q.1.1)) :=
    Primrec.and.comp (Primrec.and.comp (Primrec.and.comp
      (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp Primrec.fst)).decide
      (Primrec.nat_lt.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.fst.comp Primrec.fst)).decide)
      (Primrec.nat_lt.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp Primrec.fst)).decide)
      (Primrec.nat_lt.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp Primrec.fst)).decide
  have hfilt : Primrec (fun p : P ↦
      p.2.filter fun e ↦ e.1.1 < p.1 && e.1.2 < p.1 && e.2.1 < p.1 && e.2.2 < p.1) :=
    (primrec_list_filter Primrec.snd hpred).of_eq fun _ ↦ rfl
  have hcoeff2 : Primrec₂ (fun (p : P) (e : E) ↦ validRow p.1 e) :=
    Primrec₂.mk <| primrec_validRow.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) Primrec.snd)
  exact (Primrec.list_map
    (f := fun p : P ↦ p.2.filter fun e ↦ e.1.1 < p.1 && e.1.2 < p.1 && e.2.1 < p.1 && e.2.2 < p.1)
    (g := fun (p : P) (e : E) ↦ validRow p.1 e)
    hfilt hcoeff2).of_eq fun _ ↦ rfl

private lemma primrec_isSeparablePairBool :
    Primrec (fun p : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ)) ↦ isSeparablePairBool p.1 p.2) := by
  let P := ℕ × List ((ℕ × ℕ) × (ℕ × ℕ))
  have hrr := primrec_qRowReduce.comp (Primrec.pair Primrec.fst primrec_validRowsPair)
  have hfree : Primrec (fun q : ℕ × List (ℕ × List QPair) ↦
      (List.range q.1).filter fun j ↦ q.2.all fun r ↦ r.1 != j) :=
    primrec_list_filter (Primrec.list_range.comp Primrec.fst)
      (primrec_list_all (Primrec.snd.comp Primrec.fst)
        (Primrec.not.comp (Primrec.beq.comp (Primrec.fst.comp Primrec.snd)
          (Primrec.snd.comp Primrec.fst))))
  have hkv : Primrec₂ (fun (p : P) (j : ℕ) ↦
      qKernelVector p.1 (qRowReduce p.1 (validRowsPair p.1 p.2)) j) :=
    Primrec₂.mk <| primrec_qKernelVector.comp
      (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst) (hrr.comp Primrec.fst))
        Primrec.snd)
  have hbasis : Primrec (fun p : P ↦
      ((List.range p.1).filter fun j ↦ (qRowReduce p.1 (validRowsPair p.1 p.2)).all fun q ↦
        q.1 != j).map (qKernelVector p.1 (qRowReduce p.1 (validRowsPair p.1 p.2)))) :=
    (Primrec.list_map
      (f := fun p : P ↦
        (List.range p.1).filter fun j ↦ (qRowReduce p.1 (validRowsPair p.1 p.2)).all fun q ↦
          q.1 != j)
      (g := fun (p : P) (j : ℕ) ↦ qKernelVector p.1 (qRowReduce p.1 (validRowsPair p.1 p.2)) j)
      (hfree.comp (Primrec.pair Primrec.fst hrr)) hkv).of_eq fun _ ↦ rfl
  have hcheck : Primrec (fun q : (ℕ × List (List QPair)) × ℕ ↦
      (List.range q.1.1).all fun t ↦
        (q.2 == t) || q.1.2.any fun v ↦ qNe (v.getD q.2 qZero) (v.getD t qZero)) := by
    refine primrec_list_all
      (p := fun r : ((ℕ × List (List QPair)) × ℕ) × ℕ ↦
        (r.1.2 == r.2) || r.1.1.2.any fun v ↦ qNe (v.getD r.1.2 qZero) (v.getD r.2 qZero))
      (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) ?_
    have hany := primrec_list_any
      (α := ((ℕ × List (List QPair)) × ℕ) × ℕ) (β := List QPair)
      (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (primrec_qNe.comp
        ((Primrec.list_getD qZero).comp Primrec.snd
          (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
        ((Primrec.list_getD qZero).comp Primrec.snd
          (Primrec.snd.comp Primrec.fst)))
    exact Primrec.or.comp
      ((Primrec.beq (α := ℕ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd) hany
  refine (primrec_list_all (β := ℕ) (Primrec.list_range.comp Primrec.fst)
    (hcheck.comp (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst)
      (hbasis.comp Primrec.fst)) Primrec.snd))).of_eq fun p ↦ ?_
  rfl

/-- Decidability of separability (`lem:separable-decide`, `main.tex:287-296`): testing whether
`(S, φ)` is separable is primitive recursive, hence computable. -/
theorem computablePred_isSeparable :
    ComputablePred fun p : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ)) ↦
      (ofArcList p.1 p.2).IsSeparable := by
  classical
  refine (PrimrecPred.computablePred (p := fun p : ℕ × List ((ℕ × ℕ) × (ℕ × ℕ)) ↦
      isSeparablePairBool p.1 p.2 = true)
    (Primrec.eq.comp primrec_isSeparablePairBool (Primrec.const true))).of_eq fun p ↦ ?_
  rw [isSeparablePairBool_eq_isSeparableBool, isSeparableBool_eq_true_iff]

end Papers.arxiv_2410_11292
