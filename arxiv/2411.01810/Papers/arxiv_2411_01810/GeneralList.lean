module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryoga Mahara, "A Polynomial-Time Algorithm
   for Fair and Efficient Allocation with a Fixed Number of Agents", arXiv:2411.01810v1,
   https://arxiv.org/abs/2411.01810v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01810.ListCorrectness
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Executable Hall-Deficiency Reduction (`arxiv-2411.01810`)

Implements the Section 2.2 Hall-deficiency reduction (`injLists`, `bestInjAux`, `solveForAstar`,
`chooseBestAstarAux`, `generalAlgorithmList`) on arbitrary nonnegative `n × m` rational valuation
matrices and proves full correctness (`generalAlgorithmList_spec`: completeness, `EF1`, `fPO`,
and `e^{1/e}`-NSW approximation over `ℝ`).

## Main definitions

* `Papers.«arxiv-2411.01810».generalAlgorithmList`: executable algorithm for arbitrary nonnegative
  `n × m` rational valuation matrices.

## Main results

* `Papers.«arxiv-2411.01810».generalAlgorithmList_spec`: full correctness for every valid `n × m`
  nonnegative rational valuation matrix (`n > 0`).
-/

public section

namespace Papers.arxiv_2411_01810

open Cslib.GameTheory.FairDivision.Indivisible
open Turing.MultiTapeTM

/-! ### Executable Section 2.2 Hall-Deficiency Reduction (`generalAlgorithmList`) -/

section ExecutableGeneralReduction

/-- All `Nodup` lists whose elements come from `Astar` (constant finite list for fixed `Astar`).
-/
@[expose] def injLists : List ℕ → List (List ℕ)
  | [] => [[]]
  | a :: rest =>
    let sub := injLists rest
    sub ++ sub.flatMap fun l =>
      (List.range (l.length + 1)).map fun pos => l.take pos ++ [a] ++ l.drop pos

theorem mem_injLists_iff {Astar : List ℕ} (hnd : Astar.Nodup) (l : List ℕ) :
    l ∈ injLists Astar ↔ l.Nodup ∧ ∀ x ∈ l, x ∈ Astar := by
  induction Astar generalizing l with
  | nil =>
    simp only [injLists, List.mem_singleton, List.not_mem_nil]
    constructor
    · rintro rfl; exact ⟨List.nodup_nil, fun _ h => by simp at h⟩
    · rintro ⟨_, hall⟩
      cases l with
      | nil => rfl
      | cons x _ => exact (hall x List.mem_cons_self).elim
  | cons a rest ih =>
    obtain ⟨ha_not, hnd_rest⟩ := List.nodup_cons.1 hnd
    simp only [injLists, List.mem_append, List.mem_flatMap, List.mem_map, List.mem_range]
    constructor
    · rintro (hl | ⟨l', hl', pos, hpos, rfl⟩)
      · obtain ⟨h1, h2⟩ := (ih hnd_rest l).1 hl
        exact ⟨h1, fun x hx => List.mem_cons_of_mem a (h2 x hx)⟩
      · obtain ⟨h1, h2⟩ := (ih hnd_rest l').1 hl'
        have ha_not_l' : a ∉ l' := fun ha => ha_not (h2 a ha)
        have hperm : (l'.take pos ++ [a] ++ l'.drop pos).Perm (a :: l') := by
          have h1' : (l'.take pos ++ [a] ++ l'.drop pos).Perm
              ([a] ++ (l'.take pos ++ l'.drop pos)) := by
            rw [List.append_assoc]
            exact (List.perm_append_comm_assoc [a] (l'.take pos) (l'.drop pos)).symm
          simpa [List.take_append_drop] using h1'
        refine ⟨hperm.nodup_iff.2 (List.nodup_cons.2 ⟨ha_not_l', h1⟩), fun x hx => ?_⟩
        rcases List.mem_cons.1 (hperm.subset hx) with rfl | hx'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem a (h2 x hx')
    · rintro ⟨hnd_l, hsub⟩
      by_cases hal : a ∈ l
      · right
        obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hal
        have hperm : (l₁ ++ a :: l₂).Perm (a :: (l₁ ++ l₂)) :=
          List.perm_middle
        have hcons_nd : (a :: (l₁ ++ l₂)).Nodup := hperm.nodup_iff.1 hnd_l
        obtain ⟨ha_not_12, hnd_12⟩ := List.nodup_cons.1 hcons_nd
        have hsub_12 : ∀ x ∈ l₁ ++ l₂, x ∈ rest := fun x hx => by
          have hx_in : x ∈ l₁ ++ a :: l₂ := hperm.symm.subset (List.mem_cons_of_mem a hx)
          rcases List.mem_cons.1 (hsub x hx_in) with rfl | hrest
          · exact (ha_not_12 hx).elim
          · exact hrest
        refine ⟨l₁ ++ l₂, (ih hnd_rest _).2 ⟨hnd_12, hsub_12⟩, l₁.length,
          by simp, ?_⟩
        simp
      · left
        refine (ih hnd_rest l).2 ⟨hnd_l, fun x hx => ?_⟩
        rcases List.mem_cons.1 (hsub x hx) with rfl | hrest
        · exact (hal hx).elim
        · exact hrest

/-- Fixed-candidate search for the maximum-product positive injection of `Gstar` into `Astar`. -/
@[expose] def bestInjAux (mat : List (List ℚ)) (Gstar : List ℕ) : List (List ℕ) → ℚ × List ℕ
  | [] => (0, [])
  | seq :: rest =>
    let best := bestInjAux mat Gstar rest
    let ok := (seq.length == Gstar.length) &&
      seq.zipIdx.all fun p => decide (0 < matGet mat p.1 (Gstar.getD p.2 0))
    let prod := seq.zipIdx.foldl (fun acc p => acc * matGet mat p.1 (Gstar.getD p.2 0)) 1
    if ok && decide (best.1 < prod) then (prod, seq) else best

/-- Executable solver for a fixed candidate subset `Astar ⊆ {0, ..., n - 1}`. -/
@[expose] def solveForAstar (n : ℕ) (Astar : List ℕ) (mat : List (List ℚ)) : List ℕ :=
  let m := matNumGoods mat
  let Nrem := (List.range n).filter fun i => !Astar.contains i
  let Gstar := (List.range m).filter fun g => Astar.any fun i => decide (0 < matGet mat i g)
  let Mrem := (List.range m).filter fun g =>
    (Nrem.any fun i => decide (0 < matGet mat i g)) &&
      !(Astar.any fun i => decide (0 < matGet mat i g))
  let bestSeq := (bestInjAux mat Gstar (injLists Astar)).2
  let subMat := Nrem.map fun i => Mrem.map fun g => matGet mat i g
  let remOwner := (mainAlgorithmListAux Nrem.length subMat).1
  (List.range m).map fun g =>
    if Astar.any fun i => decide (0 < matGet mat i g) then
      bestSeq.getD (Gstar.idxOf g) 0
    else if Nrem.any fun i => decide (0 < matGet mat i g) then
      Nrem.getD (remOwner.getD (Mrem.idxOf g) 0) 0
    else 0

/-- Constant-list recursion over subsets `Astar ∈ (List.range n).sublists`, picking a deficiency
maximizer (breaking ties in favor of `∅` when max deficiency `≤ 0`) and returning its allocation.
-/
@[expose] def chooseBestAstarAux (n : ℕ) (mat : List (List ℚ)) :
    List (List ℕ) → ℕ × ℕ × List ℕ
  | [] => (0, 0, solveForAstar n [] mat)
  | Astar :: rest =>
    let best := chooseBestAstarAux n mat rest
    let curA := Astar.length
    let curG := (List.range (matNumGoods mat)).countP fun g =>
      Astar.any fun i => decide (0 < matGet mat i g)
    if decide (best.1 + curG < curA + best.2.1) then
      (curA, curG, solveForAstar n Astar mat)
    else
      best

/-- **Full executable algorithm for arbitrary nonnegative `n × m` rational matrices** (Section 2.2
Hall-deficiency reduction + Algorithm 1). Returns a length-`m` ownership list (`0 ≤ owner[g] < n`)
on valid matrices and `[]` on invalid inputs. -/
@[expose] def generalAlgorithmList (n : ℕ) (mat : List (List ℚ)) : List ℕ :=
  if isValidMatrixB n mat then
    (chooseBestAstarAux n mat (List.range n).sublists).2.2
  else []

theorem bestInjAux_nil (mat : List (List ℚ)) (Gstar : List ℕ) :
    bestInjAux mat Gstar [] = (0, []) :=
  rfl

theorem bestInjAux_cons (mat : List (List ℚ)) (Gstar : List ℕ) (seq : List ℕ)
    (rest : List (List ℕ)) :
    bestInjAux mat Gstar (seq :: rest) =
      let best := bestInjAux mat Gstar rest
      let ok := (seq.length == Gstar.length) &&
        seq.zipIdx.all fun p => decide (0 < matGet mat p.1 (Gstar.getD p.2 0))
      let prod := seq.zipIdx.foldl (fun acc p => acc * matGet mat p.1 (Gstar.getD p.2 0)) 1
      if ok && decide (best.1 < prod) then (prod, seq) else best :=
  rfl

theorem solveForAstar_eq_map (n : ℕ) (Astar : List ℕ) (mat : List (List ℚ)) :
    solveForAstar n Astar mat =
      let m := matNumGoods mat
      let Nrem := (List.range n).filter fun i => !Astar.contains i
      let Gstar := (List.range m).filter fun g => Astar.any fun i => decide (0 < matGet mat i g)
      let Mrem := (List.range m).filter fun g =>
        (Nrem.any fun i => decide (0 < matGet mat i g)) &&
          !(Astar.any fun i => decide (0 < matGet mat i g))
      let bestSeq := (bestInjAux mat Gstar (injLists Astar)).2
      let subMat := Nrem.map fun i => Mrem.map fun g => matGet mat i g
      let remOwner := (mainAlgorithmListAux Nrem.length subMat).1
      (List.range m).map fun g =>
        if Astar.any fun i => decide (0 < matGet mat i g) then
          bestSeq.getD (Gstar.idxOf g) 0
        else if Nrem.any fun i => decide (0 < matGet mat i g) then
          Nrem.getD (remOwner.getD (Mrem.idxOf g) 0) 0
        else 0 :=
  rfl

theorem chooseBestAstarAux_nil (n : ℕ) (mat : List (List ℚ)) :
    chooseBestAstarAux n mat [] = (0, 0, solveForAstar n [] mat) :=
  rfl

theorem chooseBestAstarAux_cons (n : ℕ) (mat : List (List ℚ)) (Astar : List ℕ)
    (rest : List (List ℕ)) :
    chooseBestAstarAux n mat (Astar :: rest) =
      let best := chooseBestAstarAux n mat rest
      let curA := Astar.length
      let curG := (List.range (matNumGoods mat)).countP fun g =>
        Astar.any fun i => decide (0 < matGet mat i g)
      if decide (best.1 + curG < curA + best.2.1) then
        (curA, curG, solveForAstar n Astar mat)
      else best :=
  rfl

theorem generalAlgorithmList_eq_ite (n : ℕ) (mat : List (List ℚ)) :
    generalAlgorithmList n mat =
      if isValidMatrixB n mat then
        (chooseBestAstarAux n mat (List.range n).sublists).2.2
      else [] :=
  rfl

private theorem zipIdx_foldl_mul_eq {α : Type*} (l : List α) (f : α → ℕ → ℚ) :
    ∀ (k : ℕ) (acc : ℚ),
      (l.zipIdx k).foldl (fun a p => a * f p.1 p.2) acc =
        acc * ∏ i : Fin l.length, f l[i.val] (k + i.val) := by
  induction l with
  | nil => intro k acc; simp
  | cons x xs ih =>
    intro k acc
    rw [List.zipIdx_cons, List.foldl_cons, ih (k + 1)]
    change acc * f x k * ∏ i : Fin xs.length, f xs[i.val] (k + 1 + i.val) =
      acc * ∏ i : Fin (xs.length + 1), f (x :: xs)[i.val] (k + i.val)
    rw [Fin.prod_univ_succ, mul_assoc]
    congr 1
    simp only [Fin.val_zero, Nat.add_zero, List.getElem_cons_zero, Fin.val_succ,
      List.getElem_cons_succ]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1; omega

private theorem sorted_filter_range_getElem_eq_orderIso {m : ℕ} (p : ℕ → Bool)
    (S : Finset (Fin m)) (hS : S = Finset.univ.filter fun g => p g.val = true) :
    let L := (List.range m).filter p
    ∃ hlen : L.length = S.card,
      ∀ i : Fin S.card, L[i.val]'(hlen.symm ▸ i.isLt) = ((S.orderIsoOfFin rfl) i).1.val := by
  subst hS
  intro L
  set S : Finset (Fin m) := Finset.univ.filter fun g => p g.val = true
  have hnodup : L.Nodup := List.nodup_range.filter _
  have hsorted : L.Pairwise (· < ·) := List.pairwise_lt_range.filter _
  have hmap : S.map ⟨Fin.val, Fin.val_injective⟩ = L.toFinset := by
    ext x
    simp only [Finset.mem_map, Function.Embedding.coeFn_mk, S, Finset.mem_filter, Finset.mem_univ,
      true_and, List.mem_toFinset, L, List.mem_filter, List.mem_range]
    exact ⟨fun ⟨g, hg, hEq⟩ => ⟨hEq ▸ g.isLt, hEq ▸ hg⟩, fun ⟨hx, hp⟩ => ⟨⟨x, hx⟩, hp, rfl⟩⟩
  have hlen : L.length = S.card := by
    rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hmap, List.toFinset_card_of_nodup hnodup]
  refine ⟨hlen, ?_⟩
  have hstrict : StrictMono fun i : Fin S.card => (⟨L[i.val]'(hlen.symm ▸ i.isLt),
      (List.mem_range.1
        (List.mem_filter.1 (List.getElem_mem (hlen.symm ▸ i.isLt))).1)⟩ : Fin m) := by
    intro a b hab
    exact List.pairwise_iff_getElem.1 hsorted a.val b.val (hlen.symm ▸ a.isLt) (hlen.symm ▸ b.isLt)
      hab
  let f : Fin S.card ↪o Fin m := OrderEmbedding.ofStrictMono
    (fun i => ⟨L[i.val]'(hlen.symm ▸ i.isLt),
      List.mem_range.1 (List.mem_filter.1 (List.getElem_mem (hlen.symm ▸ i.isLt))).1⟩)
    hstrict
  have hrange : Set.range f = (S : Set (Fin m)) := by
    ext g
    simp only [Set.mem_range, Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact (List.mem_filter.1 (List.getElem_mem (hlen.symm ▸ i.isLt))).2
    · intro hg
      have hmem : g.val ∈ L := List.mem_filter.2 ⟨List.mem_range.2 g.isLt, hg⟩
      obtain ⟨idx, hidx, hEq⟩ := List.getElem_of_mem hmem
      exact ⟨⟨idx, hlen ▸ hidx⟩, Fin.ext hEq⟩
  have huniq : (f : Fin S.card → Fin m) = S.orderEmbOfFin rfl :=
    Finset.orderEmbOfFin_unique rfl (fun i => by
      have : f i ∈ Set.range f := ⟨i, rfl⟩
      rwa [hrange] at this) f.strictMono
  intro i
  have := congrArg (fun g : Fin S.card → Fin m => (g i).val) huniq
  simpa [f, Finset.orderEmbOfFin_apply] using this

/-- **Full correctness of `generalAlgorithmList`**: for every `n > 0` and valid nonnegative `n × m`
rational matrix `mat`, `generalAlgorithmList n mat` returns a length-`m` assignment `< n` whose
induced complete allocation is `EF1`, `fPO`, and an `e^{1/e}`-approximation to maximum Nash social
welfare over `ℝ`. -/
theorem generalAlgorithmList_spec {n m : ℕ} (hn : 0 < n) {mat : List (List ℚ)}
    (hmat : IsValidMatrix n m mat) :
    let out := generalAlgorithmList n mat
    out.length = m ∧
    (∀ g : Fin m, out.getD g.val 0 < n) ∧
    ∀ hlt : ∀ g : Fin m, out.getD g.val 0 < n,
      let W := valuationToReal (matrixToValuation mat hmat)
      let A := BundleAllocation.ofAssignment fun g : Fin m => ⟨out.getD g.val 0, hlt g⟩
      A.IsComplete ∧ W.toMonotoneValuation.IsEF1 A ∧ IsFractionalParetoOptimal W A ∧
        ∀ B : BundleAllocation n m, B.IsComplete →
          nashSocialWelfare W B ≤ Real.exp (Real.exp (-1)) * nashSocialWelfare W A := by
  set Wq := matrixToValuation mat hmat
  set Wr := valuationToReal Wq
  have hm : matNumGoods mat = m := matNumGoods_eq_of_isValidMatrix hn hmat
  -- Analyze `chooseBestAstarAux n mat (List.range n).sublists`: it picks a sublist `Astar`
  -- maximizing `hallDeficiency Wr`, equal to `[]` if max deficiency `≤ 0`.
  have hchoose : ∀ cands : List (List ℕ),
      (∀ L ∈ cands, L ∈ (List.range n).sublists) →
      ∃ Astar : List ℕ, (Astar = [] ∨ Astar ∈ cands) ∧ Astar ∈ (List.range n).sublists ∧
        (chooseBestAstarAux n mat cands).1 = Astar.length ∧
        (chooseBestAstarAux n mat cands).2.1 =
          ((List.range m).countP fun g => Astar.any fun i => decide (0 < matGet mat i g)) ∧
        (chooseBestAstarAux n mat cands).2.2 = solveForAstar n Astar mat ∧
        (∀ L ∈ cands,
          (L.length : ℤ) - ((List.range m).countP fun g =>
              L.any fun i => decide (0 < matGet mat i g)) ≤
            (Astar.length : ℤ) - ((List.range m).countP fun g =>
              Astar.any fun i => decide (0 < matGet mat i g))) ∧
        ((∀ L ∈ cands,
          (L.length : ℤ) - ((List.range m).countP fun g =>
              L.any fun i => decide (0 < matGet mat i g)) ≤ 0) → Astar = []) := by
    intro cands
    induction cands with
    | nil =>
      intro _
      refine ⟨[], Or.inl rfl, List.mem_sublists.2 (List.nil_sublist _), rfl,
        by simp [chooseBestAstarAux], rfl, fun _ h => by simp at h, fun _ => rfl⟩
    | cons A rest ih =>
      intro hc
      obtain ⟨B, hBmem, hBsub, hB1, hB2, hB3, hBmax, hBzero⟩ :=
        ih fun L hL => hc L (List.mem_cons_of_mem A hL)
      dsimp only [chooseBestAstarAux]
      rw [hm, hB1, hB2]
      set curG := (List.range m).countP fun g => A.any fun i => decide (0 < matGet mat i g)
      set bG := (List.range m).countP fun g => B.any fun i => decide (0 < matGet mat i g)
      split_ifs with hlt
      · have hlt' : B.length + curG < A.length + bG := of_decide_eq_true hlt
        refine ⟨A, Or.inr List.mem_cons_self, hc A List.mem_cons_self, rfl, rfl, rfl, ?_, ?_⟩
        · intro L hL
          rcases List.mem_cons.1 hL with rfl | hrest
          · exact le_rfl
          · have h1 := hBmax L hrest
            omega
        · intro hall
          have hA0 := hall A List.mem_cons_self
          have hB0 : B = [] := hBzero fun L hL => hall L (List.mem_cons_of_mem A hL)
          subst hB0
          have hbG0 : bG = 0 := by simp [bG]
          omega
      · have hge' : A.length + bG ≤ B.length + curG := by
          have := decide_eq_false_iff_not.1 (Bool.eq_false_iff.2 hlt)
          omega
        refine ⟨B, hBmem.imp_right (List.mem_cons_of_mem A), hBsub, hB1, hB2, hB3, ?_, ?_⟩
        · intro L hL
          rcases List.mem_cons.1 hL with rfl | hrest
          · omega
          · exact hBmax L hrest
        · intro hall
          exact hBzero fun L hL => hall L (List.mem_cons_of_mem A hL)
  obtain ⟨AstarL, -, hAstar_sub, _, _, hchoose_eq, hAstar_max_L, hAstar_zero_L⟩ :=
    hchoose (List.range n).sublists (fun _ h => h)
  have hvalidB : isValidMatrixB n mat = true := by
    rw [isValidMatrixB_eq_true_iff mat, hm]; exact hmat
  have hout_eq : generalAlgorithmList n mat = solveForAstar n AstarL mat := by
    simp [generalAlgorithmList, hvalidB, hchoose_eq]
  -- Relate `AstarL` to `Astar : Finset (Fin n)` and check `hallDeficiency` maximality.
  obtain ⟨hA_nd, hA_lt, Astar, hA_card, hA_mem⟩ := sublist_range_to_finset hAstar_sub
  have hcount_eq_card : ∀ (L : List ℕ) (S : Finset (Fin n)),
      (∀ i : Fin n, i ∈ S ↔ i.val ∈ L) →
      (List.range m).countP (fun g => L.any fun i => decide (0 < matGet mat i g)) =
        (valNeighborsOn Wr (posGoods Wr) S).card := by
    intro L S hLS
    rw [countP_range_eq_card_filter]
    congr 1
    ext g
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.any_eq_true, decide_eq_true_eq,
      mem_valNeighborsOn, mem_posGoods]
    constructor
    · rintro ⟨i, hiL, hpos⟩
      have hi_lt : i < n := by
        by_contra hge
        have hrow : mat[i]? = none := List.getElem?_eq_none (hmat.1.symm ▸ not_lt.1 hge)
        simp [matGet_eq_getD, List.getD_eq_getElem?_getD, hrow] at hpos
      have hposR : (0 : ℝ) < Wr.weight ⟨i, hi_lt⟩ g := Rat.cast_pos.2 hpos
      exact ⟨⟨⟨i, hi_lt⟩, hposR⟩, ⟨i, hi_lt⟩, (hLS _).2 hiL, hposR⟩
    · rintro ⟨_, i, hiS, hposR⟩
      have hpos : (0 : ℚ) < matGet mat i.val g.val := Rat.cast_pos.1 hposR
      exact ⟨i.val, (hLS i).1 hiS, hpos⟩
  have hmax : ∀ S : Finset (Fin n), hallDeficiency Wr S ≤ hallDeficiency Wr Astar := by
    intro S
    obtain ⟨SL, hSL_mem, _, hSL_len, hSL_iff⟩ := finset_to_sublist_range S
    have hS_iff : ∀ i : Fin n, i ∈ S ↔ i.val ∈ SL := fun i =>
      ⟨fun h => (hSL_iff i.val).2 ⟨i.isLt, h⟩, fun h => by
        obtain ⟨_, hS⟩ := (hSL_iff i.val).1 h; exact hS⟩
    have h1 := hAstar_max_L SL hSL_mem
    rw [hSL_len, ← hA_card, hcount_eq_card SL S hS_iff,
      hcount_eq_card AstarL Astar hA_mem] at h1
    exact h1
  have hzero_iff : (∀ S : Finset (Fin n), hallDeficiency Wr S ≤ 0) → Astar = ∅ := by
    intro hall
    have hL0 : ∀ L ∈ (List.range n).sublists,
        (L.length : ℤ) - ((List.range m).countP fun g =>
          L.any fun i => decide (0 < matGet mat i g)) ≤ 0 := by
      intro L hL
      obtain ⟨_, _, S, hSc, hSm⟩ := sublist_range_to_finset hL
      rw [← hSc, hcount_eq_card L S hSm]
      exact hall S
    have hA0 := hAstar_zero_L hL0
    ext i
    simp [hA_mem i, hA0]
  -- Apply `hallDecomp_properties` for `Gstar`, `Nrem`, `Mrem`, and a positive injection.
  set Mpos := posGoods Wr
  set Gstar := valNeighborsOn Wr Mpos Astar
  set Nrem := Finset.univ \ Astar
  set Mrem := Mpos \ Gstar
  obtain ⟨hhall_rem, hpos_rem, _, hex_f⟩ := hallDecomp_properties hmax
  -- Relate list `NremL`, `GstarL`, `MremL` to `Nrem`, `Gstar`, `Mrem`.
  set NremL := (List.range n).filter fun i => !AstarL.contains i
  set GstarL := (List.range m).filter fun g => AstarL.any fun i => decide (0 < matGet mat i g)
  set MremL := (List.range m).filter fun g =>
    (NremL.any fun i => decide (0 < matGet mat i g)) &&
      !(AstarL.any fun i => decide (0 < matGet mat i g))
  have hNrem_filter :
      Nrem = Finset.univ.filter fun i : Fin n => (!AstarL.contains i.val) = true := by
    ext i
    simp only [Nrem, Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_filter,
      Bool.not_eq_true', List.contains_eq_mem, decide_eq_false_iff_not, hA_mem i]
  have hGstar_filter : Gstar = Finset.univ.filter fun g : Fin m =>
      (AstarL.any fun i => decide (0 < matGet mat i g.val)) = true := by
    ext g
    simp only [Gstar, mem_valNeighborsOn, Mpos, mem_posGoods, Finset.mem_filter, Finset.mem_univ,
      true_and, List.any_eq_true, decide_eq_true_eq]
    constructor
    · rintro ⟨_, i, hi, hposR⟩
      exact ⟨i.val, (hA_mem i).1 hi, Rat.cast_pos.1 hposR⟩
    · rintro ⟨i, hiL, hpos⟩
      have hilt : i < n := hA_lt i hiL
      have hposR : (0 : ℝ) < Wr.weight ⟨i, hilt⟩ g := Rat.cast_pos.2 hpos
      exact ⟨⟨⟨i, hilt⟩, hposR⟩, ⟨i, hilt⟩, (hA_mem ⟨i, hilt⟩).2 hiL, hposR⟩
  have hMrem_filter : Mrem = Finset.univ.filter fun g : Fin m =>
      ((NremL.any fun i => decide (0 < matGet mat i g.val)) &&
        !(AstarL.any fun i => decide (0 < matGet mat i g.val))) = true := by
    ext g
    simp only [Mrem, Finset.mem_sdiff, Mpos, mem_posGoods, hGstar_filter, Finset.mem_filter,
      Finset.mem_univ, true_and, Bool.and_eq_true, Bool.not_eq_true', List.any_eq_true,
      decide_eq_true_eq, not_exists, not_and]
    constructor
    · rintro ⟨⟨i, hposR⟩, hnotG⟩
      have hpos : (0 : ℚ) < matGet mat i.val g.val := Rat.cast_pos.1 hposR
      have hiNotA : i.val ∉ AstarL := fun h => hnotG i.val h hpos
      refine ⟨⟨i.val, List.mem_filter.2 ⟨List.mem_range.2 i.isLt, by
        simp [List.contains_eq_mem, hiNotA]⟩, hpos⟩, ?_⟩
      by_contra htrue
      have ⟨j, hjL, hjpos⟩ := (List.any_eq_true.1 (Bool.eq_true_of_not_eq_false htrue))
      exact hnotG j hjL (of_decide_eq_true hjpos)
    · rintro ⟨⟨i, hiN, hpos⟩, hnotA⟩
      have hilt : i < n := List.mem_range.1 (List.mem_filter.1 hiN).1
      refine ⟨⟨⟨i, hilt⟩, Rat.cast_pos.2 hpos⟩, fun j hjL hjpos => ?_⟩
      have htrue : (AstarL.any fun i => decide (0 < matGet mat i g.val)) = true :=
        List.any_eq_true.2 ⟨j, hjL, decide_eq_true hjpos⟩
      rw [htrue] at hnotA
      exact Bool.noConfusion hnotA
  obtain ⟨hNrem_len, hNrem_get⟩ := sorted_filter_range_getElem_eq_orderIso (m := n)
    (fun i => !AstarL.contains i) Nrem hNrem_filter
  obtain ⟨hGstar_len, hGstar_get⟩ := sorted_filter_range_getElem_eq_orderIso (m := m)
    (fun g => AstarL.any fun i => decide (0 < matGet mat i g)) Gstar hGstar_filter
  obtain ⟨hMrem_len, hMrem_get⟩ := sorted_filter_range_getElem_eq_orderIso (m := m)
    (fun g => (NremL.any fun i => decide (0 < matGet mat i g)) &&
      !(AstarL.any fun i => decide (0 < matGet mat i g))) Mrem hMrem_filter
  -- Analyze `bestInjAux mat GstarL (injLists AstarL)`: it selects a max-product positive injection
  -- `f : Gstar → Astar`.
  have hbestInj_aux : ∀ cands : List (List ℕ),
      (bestInjAux mat GstarL cands).1 = 0 ∨
      ((bestInjAux mat GstarL cands).2 ∈ cands ∧
        (bestInjAux mat GstarL cands).2.length = GstarL.length ∧
        (∀ idx : Fin GstarL.length,
          0 < matGet mat ((bestInjAux mat GstarL cands).2.getD idx.val 0)
            (GstarL.getD idx.val 0)) ∧
        (bestInjAux mat GstarL cands).1 =
          ∏ idx : Fin GstarL.length,
            matGet mat ((bestInjAux mat GstarL cands).2.getD idx.val 0)
              (GstarL.getD idx.val 0)) := by
    intro cands
    induction cands with
    | nil => exact Or.inl rfl
    | cons seq rest ih =>
      dsimp only [bestInjAux]
      split_ifs with hcond
      · right
        simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq] at hcond
        have hlen : seq.length = GstarL.length := hcond.1.1
        refine ⟨List.mem_cons_self, hlen, fun idx => ?_, ?_⟩
        · have hidx_s : idx.val < seq.length := hlen.symm ▸ idx.isLt
          have hmem : (seq[idx.val]'hidx_s, idx.val) ∈ seq.zipIdx := by
            rw [List.mem_iff_getElem]
            refine ⟨idx.val, by simp [hidx_s], ?_⟩
            simp [List.getElem_zipIdx]
          have hp := hcond.1.2 _ hmem
          have hget : seq.getD idx.val 0 = seq[idx.val]'hidx_s := by
            simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_s]
          rwa [hget]
        · rw [zipIdx_foldl_mul_eq seq (fun a j => matGet mat a (GstarL.getD j 0)) 0 1, one_mul]
          refine Finset.prod_bij (fun (i : Fin seq.length) _ => ⟨i.val, hlen ▸ i.isLt⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
            (fun b _ => ⟨⟨b.val, hlen.symm ▸ b.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun i _ => ?_)
          simp [List.getD_eq_getElem?_getD]
      · exact ih.imp_right fun ⟨hm, h1, h2, h3⟩ => ⟨List.mem_cons_of_mem seq hm, h1, h2, h3⟩
  have hbestInj_max : ∀ (cands : List (List ℕ)) (seq : List ℕ),
      seq ∈ cands → seq.length = GstarL.length →
      (∀ idx : Fin GstarL.length, 0 < matGet mat (seq.getD idx.val 0) (GstarL.getD idx.val 0)) →
      (∏ idx : Fin GstarL.length, matGet mat (seq.getD idx.val 0) (GstarL.getD idx.val 0)) ≤
        (bestInjAux mat GstarL cands).1 := by
    intro cands seq
    induction cands with
    | nil => intro h; simp at h
    | cons s rest ih =>
      intro hmem hlen hpos
      dsimp only [bestInjAux]
      have hge_rest : (bestInjAux mat GstarL rest).1 ≤
          (if ((s.length == GstarL.length) &&
              s.zipIdx.all fun p => decide (0 < matGet mat p.1 (GstarL.getD p.2 0))) &&
              decide ((bestInjAux mat GstarL rest).1 <
                s.zipIdx.foldl (fun acc p => acc * matGet mat p.1 (GstarL.getD p.2 0)) 1)
            then (s.zipIdx.foldl (fun acc p => acc * matGet mat p.1 (GstarL.getD p.2 0)) 1, s)
            else bestInjAux mat GstarL rest).1 := by
        split_ifs with hc
        · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
          exact hc.2.le
        · exact le_rfl
      rcases List.mem_cons.1 hmem with rfl | hrest
      · have hok : ((seq.length == GstarL.length) &&
            seq.zipIdx.all fun p => decide (0 < matGet mat p.1 (GstarL.getD p.2 0))) = true := by
          simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq]
          refine ⟨hlen, fun p hp => ?_⟩
          obtain ⟨idx, hidx, hEq⟩ := List.mem_iff_getElem.1 hp
          simp only [List.length_zipIdx] at hidx
          simp only [List.getElem_zipIdx, Nat.zero_add] at hEq
          have hp1 : p.1 = seq.getD idx 0 := by
            rw [← hEq]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]
          have hp2 : p.2 = idx := by rw [← hEq]
          rw [hp1, hp2]
          exact hpos ⟨idx, hlen ▸ hidx⟩
        have hprod_eq : seq.zipIdx.foldl (fun acc p => acc * matGet mat p.1 (GstarL.getD p.2 0)) 1 =
            ∏ idx : Fin GstarL.length, matGet mat (seq.getD idx.val 0) (GstarL.getD idx.val 0) := by
          rw [zipIdx_foldl_mul_eq seq (fun a j => matGet mat a (GstarL.getD j 0)) 0 1, one_mul]
          refine Finset.prod_bij (fun (i : Fin seq.length) _ => ⟨i.val, hlen ▸ i.isLt⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
            (fun b _ => ⟨⟨b.val, hlen.symm ▸ b.isLt⟩, Finset.mem_univ _, Fin.ext rfl⟩)
            (fun i _ => ?_)
          simp [List.getD_eq_getElem?_getD]
        rw [hok, Bool.true_and, hprod_eq]
        split_ifs with hlt
        · exact le_rfl
        · exact le_of_not_gt (by simpa using hlt)
      · exact (ih hrest hlen hpos).trans hge_rest
  -- Convert any positive injection `f' : Gstar → Astar` into a sequence in `injLists AstarL`.
  have hinj_to_seq : ∀ (f' : {g : Fin m // g ∈ Gstar} → {i : Fin n // i ∈ Astar}),
      Function.Injective f' → (∀ g, 0 < Wr.weight (f' g).1 g.1) →
      ∃ seq ∈ injLists AstarL, seq.length = GstarL.length ∧
        (∀ idx : Fin GstarL.length, 0 < matGet mat (seq.getD idx.val 0) (GstarL.getD idx.val 0)) ∧
        ((∏ idx : Fin GstarL.length,
            matGet mat (seq.getD idx.val 0) (GstarL.getD idx.val 0) : ℚ) : ℝ) =
          ∏ g : {g : Fin m // g ∈ Gstar}, Wr.weight (f' g).1 g.1 := by
    intro f' hfinj hfpos
    let eG := Gstar.orderIsoOfFin rfl
    let seq : List ℕ := (List.finRange Gstar.card).map fun idx => (f' (eG idx)).1.val
    have hseq_len : seq.length = GstarL.length := by
      simp only [seq, List.length_map, List.length_finRange]
      exact hGstar_len.symm
    have hseq_nd : seq.Nodup := by
      refine (List.nodup_finRange Gstar.card).map fun a b hEq => ?_
      exact eG.injective (hfinj (Subtype.ext (Fin.ext hEq)))
    have hseq_sub : ∀ x ∈ seq, x ∈ AstarL := by
      intro x hx
      obtain ⟨idx, _, rfl⟩ := List.mem_map.1 hx
      exact (hA_mem (f' (eG idx)).1).1 (f' (eG idx)).2
    have hseq_mem : seq ∈ injLists AstarL := (mem_injLists_iff hA_nd seq).2 ⟨hseq_nd, hseq_sub⟩
    have hget_match : ∀ idx : Fin Gstar.card,
        matGet mat (seq.getD idx.val 0) (GstarL.getD idx.val 0) =
          Wq.weight (f' (eG idx)).1 (eG idx).1 := by
      intro idx
      have h1 : seq.getD idx.val 0 = (f' (eG idx)).1.val := by
        simp [seq, List.getD_eq_getElem?_getD, idx.isLt]
      have h2 : GstarL.getD idx.val 0 = (eG idx).1.val := by
        have hlt : idx.val < GstarL.length := hGstar_len.symm ▸ idx.isLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
        exact hGstar_get idx
      rw [h1, h2]; rfl
    refine ⟨seq, hseq_mem, hseq_len, fun idx => ?_, ?_⟩
    · have := hget_match ⟨idx.val, hGstar_len ▸ idx.isLt⟩
      rw [this]
      exact Rat.cast_pos.1 (hfpos (eG ⟨idx.val, hGstar_len ▸ idx.isLt⟩))
    · rw [Rat.cast_prod]
      refine Finset.prod_bij
        (fun (idx : Fin GstarL.length) _ => eG ⟨idx.val, hGstar_len ▸ idx.isLt⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun _ _ _ _ h => Fin.ext (Fin.mk.inj (eG.injective h)))
        (fun g _ => ⟨⟨(eG.symm g).val, hGstar_len.symm ▸ (eG.symm g).isLt⟩, Finset.mem_univ _,
          by simp⟩)
        (fun idx _ => ?_)
      have := hget_match ⟨idx.val, hGstar_len ▸ idx.isLt⟩
      rw [this]; rfl
  -- Extract the chosen `bestSeq` and verify it defines a max-product positive injection `f`.
  obtain ⟨f₀, hf₀_inj, hf₀_pos⟩ := hex_f
  obtain ⟨seq₀, hseq₀_mem, hseq₀_len, hseq₀_pos, _⟩ := hinj_to_seq f₀ hf₀_inj hf₀_pos
  have hprod₀_pos : (0 : ℚ) <
      ∏ idx : Fin GstarL.length, matGet mat (seq₀.getD idx.val 0) (GstarL.getD idx.val 0) :=
    Finset.prod_pos fun idx _ => hseq₀_pos idx
  have hbest_pos : (0 : ℚ) < (bestInjAux mat GstarL (injLists AstarL)).1 :=
    lt_of_lt_of_le hprod₀_pos (hbestInj_max _ seq₀ hseq₀_mem hseq₀_len hseq₀_pos)
  set bestSeq := (bestInjAux mat GstarL (injLists AstarL)).2
  have hbest_spec := (hbestInj_aux (injLists AstarL)).resolve_left hbest_pos.ne'
  obtain ⟨hbest_in, hbest_len, hbest_entry_pos, hbest_prod_eq⟩ := hbest_spec
  obtain ⟨hbest_nd, hbest_sub⟩ := (mem_injLists_iff hA_nd bestSeq).1 hbest_in
  have hGstar_idxOf : ∀ g : {g : Fin m // g ∈ Gstar},
      GstarL.idxOf g.1.val = ((Gstar.orderIsoOfFin rfl).symm g).val := by
    intro g
    set idx := (Gstar.orderIsoOfFin rfl).symm g
    have hlt : idx.val < GstarL.length := hGstar_len.symm ▸ idx.isLt
    have hEq : GstarL[idx.val]'hlt = g.1.val := by
      rw [hGstar_get idx]
      simp [idx]
    have hndG : GstarL.Nodup := List.nodup_range.filter _
    rw [← hEq, List.Nodup.idxOf_getElem hndG idx.val hlt]
  have hbest_mem_A : ∀ g : {g : Fin m // g ∈ Gstar},
      ∃ hlt : bestSeq.getD (GstarL.idxOf g.1.val) 0 < n,
        (⟨bestSeq.getD (GstarL.idxOf g.1.val) 0, hlt⟩ : Fin n) ∈ Astar := by
    intro g
    have hidx_lt : GstarL.idxOf g.1.val < bestSeq.length := by
      rw [hGstar_idxOf g, hbest_len, hGstar_len]; exact ((Gstar.orderIsoOfFin rfl).symm g).isLt
    have hget : bestSeq.getD (GstarL.idxOf g.1.val) 0 = bestSeq[GstarL.idxOf g.1.val]'hidx_lt := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx_lt]
    have hmem : bestSeq.getD (GstarL.idxOf g.1.val) 0 ∈ AstarL :=
      hget ▸ hbest_sub _ (List.getElem_mem hidx_lt)
    exact ⟨hA_lt _ hmem, (hA_mem ⟨_, hA_lt _ hmem⟩).2 hmem⟩
  let f : {g : Fin m // g ∈ Gstar} → {i : Fin n // i ∈ Astar} :=
    fun g => ⟨⟨bestSeq.getD (GstarL.idxOf g.1.val) 0, (hbest_mem_A g).1⟩, (hbest_mem_A g).2⟩
  have hfinj : Function.Injective f := by
    intro g₁ g₂ hEq
    have hval : bestSeq.getD (GstarL.idxOf g₁.1.val) 0 = bestSeq.getD (GstarL.idxOf g₂.1.val) 0 :=
      congrArg (fun x => x.1.val) hEq
    have h1 : GstarL.idxOf g₁.1.val < bestSeq.length := by
      rw [hGstar_idxOf g₁, hbest_len, hGstar_len]; exact ((Gstar.orderIsoOfFin rfl).symm g₁).isLt
    have h2 : GstarL.idxOf g₂.1.val < bestSeq.length := by
      rw [hGstar_idxOf g₂, hbest_len, hGstar_len]; exact ((Gstar.orderIsoOfFin rfl).symm g₂).isLt
    simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2,
      Option.getD_some] at hval
    have hidx_eq : GstarL.idxOf g₁.1.val = GstarL.idxOf g₂.1.val :=
      (List.Nodup.getElem_inj_iff hbest_nd).1 hval
    rw [hGstar_idxOf g₁, hGstar_idxOf g₂] at hidx_eq
    exact (Gstar.orderIsoOfFin rfl).symm.injective (Fin.ext hidx_eq)
  have hfpos : ∀ g : {g : Fin m // g ∈ Gstar}, 0 < Wr.weight (f g).1 g.1 := by
    intro g
    set idx := (Gstar.orderIsoOfFin rfl).symm g
    have hlt : idx.val < GstarL.length := hGstar_len.symm ▸ idx.isLt
    have hp := hbest_entry_pos ⟨idx.val, hlt⟩
    have hGg : GstarL.getD idx.val 0 = g.1.val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some,
        hGstar_get idx]
      simp [idx]
    rw [hGg, ← hGstar_idxOf g] at hp
    exact Rat.cast_pos.2 hp
  have hfmax : ∀ f' : {g : Fin m // g ∈ Gstar} → {i : Fin n // i ∈ Astar},
      Function.Injective f' → (∀ g, 0 < Wr.weight (f' g).1 g.1) →
      (∏ g : {g : Fin m // g ∈ Gstar}, Wr.weight (f' g).1 g.1) ≤
        ∏ g : {g : Fin m // g ∈ Gstar}, Wr.weight (f g).1 g.1 := by
    intro f' h1 h2
    obtain ⟨seq', hseq'_mem, hseq'_len, hseq'_pos, hseq'_prod⟩ := hinj_to_seq f' h1 h2
    have hle_q := hbestInj_max _ seq' hseq'_mem hseq'_len hseq'_pos
    have hle_r : ((∏ idx : Fin GstarL.length,
        matGet mat (seq'.getD idx.val 0) (GstarL.getD idx.val 0) : ℚ) : ℝ) ≤
        (((bestInjAux mat GstarL (injLists AstarL)).1 : ℚ) : ℝ) := Rat.cast_le.2 hle_q
    rw [hseq'_prod, hbest_prod_eq, Rat.cast_prod] at hle_r
    refine hle_r.trans_eq ?_
    refine Finset.prod_bij (fun (idx : Fin GstarL.length) _ =>
        (Gstar.orderIsoOfFin rfl) ⟨idx.val, hGstar_len ▸ idx.isLt⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj ((Gstar.orderIsoOfFin rfl).injective h)))
      (fun g _ => ⟨⟨((Gstar.orderIsoOfFin rfl).symm g).val,
          hGstar_len.symm ▸ ((Gstar.orderIsoOfFin rfl).symm g).isLt⟩, Finset.mem_univ _, by simp⟩)
      (fun idx _ => ?_)
    set g := (Gstar.orderIsoOfFin rfl) ⟨idx.val, hGstar_len ▸ idx.isLt⟩
    have hidx_eq : GstarL.idxOf g.1.val = idx.val := by
      rw [hGstar_idxOf g]; simp [g]
    have hGg : GstarL.getD idx.val 0 = g.1.val := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem idx.isLt, Option.getD_some,
        hGstar_get ⟨idx.val, hGstar_len ▸ idx.isLt⟩]
    rw [hGg, ← hidx_eq]; rfl
  -- Analyze `subMat` and `remOwner = (mainAlgorithmListAux NremL.length subMat).1`.
  set subMat := NremL.map fun i => MremL.map fun g => matGet mat i g
  have hsubMat : IsValidMatrix NremL.length MremL.length subMat := by
    refine ⟨by simp [subMat], fun row hrow => ?_⟩
    obtain ⟨i, hiN, rfl⟩ := List.mem_map.1 hrow
    have hilt : i < n := List.mem_range.1 (List.mem_filter.1 hiN).1
    refine ⟨by simp, fun q hq => ?_⟩
    obtain ⟨g, hgM, rfl⟩ := List.mem_map.1 hq
    have hglt : g < m := List.mem_range.1 (List.mem_filter.1 hgM).1
    exact Wq.weight_nonneg ⟨i, hilt⟩ ⟨g, hglt⟩
  let eN : Fin Nrem.card ↪ Fin n :=
    (Nrem.orderIsoOfFin rfl).toEmbedding.trans (Function.Embedding.subtype _)
  let eM : Fin Mrem.card ↪ Fin m :=
    (Mrem.orderIsoOfFin rfl).toEmbedding.trans (Function.Embedding.subtype _)
  have heN_mem : ∀ i : Fin Nrem.card, eN i ∈ Nrem := fun i => (Nrem.orderIsoOfFin rfl i).2
  have heM_mem : ∀ g : Fin Mrem.card, eM g ∈ Mrem := fun g => (Mrem.orderIsoOfFin rfl g).2
  have heN_surj : ∀ i ∈ Nrem, ∃ i' : Fin Nrem.card, eN i' = i := fun i hi =>
    ⟨(Nrem.orderIsoOfFin rfl).symm ⟨i, hi⟩, by simp [eN]⟩
  have heM_surj : ∀ g ∈ Mrem, ∃ g' : Fin Mrem.card, eM g' = g := fun g hg =>
    ⟨(Mrem.orderIsoOfFin rfl).symm ⟨g, hg⟩, by simp [eM]⟩
  have hMrem_idxOf : ∀ g : Fin m, ∀ hg : g ∈ Mrem,
      MremL.idxOf g.val = ((Mrem.orderIsoOfFin rfl).symm ⟨g, hg⟩).val := by
    intro g hg
    set idx := (Mrem.orderIsoOfFin rfl).symm ⟨g, hg⟩
    have hlt : idx.val < MremL.length := hMrem_len.symm ▸ idx.isLt
    have hEq : MremL[idx.val]'hlt = g.val := by
      rw [hMrem_get idx]; simp [idx]
    exact hEq ▸ List.Nodup.idxOf_getElem (List.nodup_range.filter _) idx.val hlt
  have hsubMat_get : ∀ (i : Fin NremL.length) (g : Fin MremL.length),
      matGet subMat i.val g.val =
        Wq.weight (eN ⟨i.val, hNrem_len ▸ i.isLt⟩) (eM ⟨g.val, hMrem_len ▸ g.isLt⟩) := by
    intro i g
    simp only [matGet_eq_getD, subMat, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_eq_getElem i.isLt, Option.map_some, Option.getD_some,
      List.getElem?_eq_getElem g.isLt]
    rw [hNrem_get ⟨i.val, hNrem_len ▸ i.isLt⟩, hMrem_get ⟨g.val, hMrem_len ▸ g.isLt⟩]
    rfl
  set Wsub := matrixToValuation subMat hsubMat
  have hhall_sub : SatisfiesHallCondition Wsub := by
    intro S
    let S' : Finset (Fin n) := S.map ⟨fun i : Fin NremL.length => eN ⟨i.val, hNrem_len ▸ i.isLt⟩,
      fun a b h => Fin.ext (Fin.mk.inj (eN.injective h))⟩
    have hS'_sub : S' ⊆ Nrem := fun x hx => by
      obtain ⟨i, -, rfl⟩ := Finset.mem_map.1 hx; exact heN_mem _
    have hle := hhall_rem S' hS'_sub
    rw [Finset.card_map] at hle
    refine hle.trans ?_
    have hEq : (valNeighbors Wsub S).map
        ⟨fun g : Fin MremL.length => eM ⟨g.val, hMrem_len ▸ g.isLt⟩,
          fun a b h => Fin.ext (Fin.mk.inj (eM.injective h))⟩ = valNeighborsOn Wr Mrem S' := by
      ext g
      simp only [Finset.mem_map, mem_valNeighbors, mem_valNeighborsOn, S']
      constructor
      · rintro ⟨g', ⟨i', hi', hpos⟩, rfl⟩
        refine ⟨heM_mem _, eN ⟨i'.val, hNrem_len ▸ i'.isLt⟩, ⟨i', hi', rfl⟩, ?_⟩
        rw [show Wsub.weight i' g' = matGet subMat i'.val g'.val from rfl,
          hsubMat_get i' g'] at hpos
        exact Rat.cast_pos.2 hpos
      · rintro ⟨hgM, _, ⟨i', hi', rfl⟩, hposR⟩
        obtain ⟨g', rfl⟩ := heM_surj g hgM
        refine ⟨⟨g'.val, hMrem_len.symm ▸ g'.isLt⟩, ⟨i', hi', ?_⟩, rfl⟩
        rw [show Wsub.weight i' ⟨g'.val, hMrem_len.symm ▸ g'.isLt⟩ =
          matGet subMat i'.val g'.val from rfl, hsubMat_get i' ⟨g'.val, hMrem_len.symm ▸ g'.isLt⟩]
        exact Rat.cast_pos.1 hposR
    rw [← hEq, Finset.card_map]
  have hvalid_sub : IsValidInstance Wsub := by
    refine ⟨fun g' => ?_, fun i' => hhall_sub.agent_has_pos_good i'⟩
    obtain ⟨i, hiN, hposR⟩ := hpos_rem (eM ⟨g'.val, hMrem_len ▸ g'.isLt⟩) (heM_mem _)
    obtain ⟨i', rfl⟩ := heN_surj i hiN
    refine ⟨⟨i'.val, hNrem_len.symm ▸ i'.isLt⟩, ?_⟩
    rw [show Wsub.weight ⟨i'.val, hNrem_len.symm ▸ i'.isLt⟩ g' =
      matGet subMat i'.val g'.val from rfl, hsubMat_get ⟨i'.val, hNrem_len.symm ▸ i'.isLt⟩ g']
    exact Rat.cast_pos.1 hposR
  -- Extract bounds and correctness of `remOwner` (via `mainAlgorithmListAux_spec` when `Nrem ≠ ∅`).
  have hout_len : (generalAlgorithmList n mat).length = m := by
    rw [hout_eq]; simp [solveForAstar, hm]
  have hlt_all : ∀ g : Fin m, (generalAlgorithmList n mat).getD g.val 0 < n := by
    intro g
    rw [hout_eq]
    dsimp only [solveForAstar]
    rw [hm, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range g.isLt,
      Option.map_some, Option.getD_some]
    by_cases hgG : g ∈ Gstar
    · have hcond : (AstarL.any fun i => decide (0 < matGet mat i g.val)) = true := by
        rw [hGstar_filter] at hgG; exact (Finset.mem_filter.1 hgG).2
      rw [hcond, ite_eq_left rfl]
      exact (hbest_mem_A ⟨g, hgG⟩).1
    · have hcond : (AstarL.any fun i => decide (0 < matGet mat i g.val)) = false := by
        by_contra h
        have htrue := Bool.eq_true_of_not_eq_false h
        exact hgG (hGstar_filter.symm ▸ Finset.mem_filter.2 ⟨Finset.mem_univ g, htrue⟩)
      rw [hcond, ite_eq_right Bool.false_ne_true]
      by_cases hgM : g ∈ Mrem
      · have hcondN : (NremL.any fun i => decide (0 < matGet mat i g.val)) = true := by
          rw [hMrem_filter] at hgM
          have h := (Finset.mem_filter.1 hgM).2
          rw [Bool.and_eq_true] at h
          exact h.1
        rw [hcondN, ite_eq_left rfl]
        have hNpos : 0 < NremL.length := by
          obtain ⟨i, hiN, _⟩ := hpos_rem g hgM
          rw [hNrem_len]; exact Finset.card_pos.2 ⟨i, hiN⟩
        obtain ⟨hrel_sub, _⟩ := mainAlgorithmListAux_spec hsubMat hNpos hhall_sub
          (L := (encList (encList encRat) subMat).length + 6)
          (fun i' g' => by
            obtain ⟨row, hrow, hq⟩ := matGet_mem_row_of_isValidMatrix hsubMat i' g'
            have h1 : (encRat (matGet subMat i'.val g'.val)).length ≤
                (encList encRat row).length := by
              have := sum_length_le_length_encList encRat row
              have hle := List.single_le_sum (fun x _ => Nat.zero_le _)
                ((encRat (matGet subMat i'.val g'.val)).length)
                (List.mem_map_of_mem (f := fun x => (encRat x).length) hq)
              omega
            have h2 : (encList encRat row).length ≤ (encList (encList encRat) subMat).length := by
              have := sum_length_le_length_encList (encList encRat) subMat
              have hle := List.single_le_sum (fun x _ => Nat.zero_le _)
                ((encList encRat row).length)
                (List.mem_map_of_mem (f := fun x => (encList encRat x).length) hrow)
              omega
            change (encRat (matGet subMat i'.val g'.val)).length ≤ _
            omega) NremL.length le_rfl
        have hcomp := (thm_correctness_field hNpos hvalid_sub hhall_sub).1
        set idxM : Fin MremL.length :=
          ⟨((Mrem.orderIsoOfFin rfl).symm ⟨g, hgM⟩).val,
            hMrem_len.symm ▸ ((Mrem.orderIsoOfFin rfl).symm ⟨g, hgM⟩).isLt⟩
        obtain ⟨i', hi'⟩ := hcomp idxM
        have hown_eq : (mainAlgorithmListAux NremL.length subMat).1.getD (MremL.idxOf g.val) 0 =
            i'.val := by
          rw [hMrem_idxOf g hgM]
          change (mainAlgorithmListAux NremL.length subMat).1.getD idxM.val 0 = i'.val
          have h1 := (hrel_sub.owner_spec i' idxM).1 hi'
          have hlt_len : idxM.val < (mainAlgorithmListAux NremL.length subMat).1.length :=
            hrel_sub.owner_len.symm ▸ idxM.isLt
          simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_len,
            Option.getD_some] at h1 ⊢
          exact h1
        rw [hown_eq]
        have hilt : i'.val < NremL.length := i'.isLt
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hilt, Option.getD_some,
          hNrem_get ⟨i'.val, hNrem_len ▸ hilt⟩]
        exact ((Nrem.orderIsoOfFin rfl) ⟨i'.val, hNrem_len ▸ hilt⟩).1.isLt
      · have hcondN : (NremL.any fun i => decide (0 < matGet mat i g.val)) = false := by
          by_contra h
          have htrue := Bool.eq_true_of_not_eq_false h
          exact hgM (hMrem_filter.symm ▸ Finset.mem_filter.2 ⟨Finset.mem_univ g, by
            simp [htrue, hcond]⟩)
        rw [hcondN, ite_eq_right Bool.false_ne_true]
        exact hn
  refine ⟨hout_len, hlt_all, fun hlt => ?_⟩
  let Acomb := BundleAllocation.ofAssignment fun g : Fin m =>
    ⟨(generalAlgorithmList n mat).getD g.val 0, hlt g⟩
  -- Define `prem : Fin m → ℝ` from `(mainAlgorithm Wsub).2` and verify all hypotheses of
  -- `isEF1_fPO_nsw_of_hallDecomp`.
  let resSub := mainAlgorithm Wsub
  let Arem := resSub.1
  let prem_q := resSub.2
  let prem : Fin m → ℝ := fun g =>
    if hR : g ∈ Mrem then
      (prem_q ⟨((Mrem.orderIsoOfFin rfl).symm ⟨g, hR⟩).val,
        hMrem_len.symm ▸ ((Mrem.orderIsoOfFin rfl).symm ⟨g, hR⟩).isLt⟩ : ℝ)
    else 1
  have hrel_rem_of_pos : ∀ hNpos : 0 < NremL.length,
      StateRel Arem prem_q (mainAlgorithmListAux NremL.length subMat) := fun hNpos =>
    (mainAlgorithmListAux_spec hsubMat hNpos hhall_sub
      (L := (encList (encList encRat) subMat).length + 6)
      (fun i' g' => by
        obtain ⟨row, hrow, hq⟩ := matGet_mem_row_of_isValidMatrix hsubMat i' g'
        have h1 : (encRat (matGet subMat i'.val g'.val)).length ≤
            (encList encRat row).length := by
          have := sum_length_le_length_encList encRat row
          have hle := List.single_le_sum (fun x _ => Nat.zero_le _)
            ((encRat (matGet subMat i'.val g'.val)).length)
            (List.mem_map_of_mem (f := fun x => (encRat x).length) hq)
          omega
        have h2 : (encList encRat row).length ≤ (encList (encList encRat) subMat).length := by
          have := sum_length_le_length_encList (encList encRat) subMat
          have hle := List.single_le_sum (fun x _ => Nat.zero_le _)
            ((encList encRat row).length)
            (List.mem_map_of_mem (f := fun x => (encList encRat x).length) hrow)
          omega
        change (encRat (matGet subMat i'.val g'.val)).length ≤ _
        omega) NremL.length le_rfl).1
  have hG_assign : ∀ g : {g : Fin m // g ∈ Gstar}, g.1 ∈ Acomb.bundle (f g).1 := by
    intro g
    simp only [Acomb, BundleAllocation.mem_ofAssignment]
    apply Fin.ext
    dsimp only [f]
    rw [hout_eq]
    dsimp only [solveForAstar]
    rw [hm, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range g.1.isLt,
      Option.map_some, Option.getD_some]
    have hcond : (AstarL.any fun i => decide (0 < matGet mat i g.1.val)) = true := by
      have hg : g.1 ∈ Finset.univ.filter (fun x : Fin m =>
          (AstarL.any fun i => decide (0 < matGet mat i x.val)) = true) :=
        hGstar_filter ▸ g.2
      exact (Finset.mem_filter.1 hg).2
    rw [hcond, ite_eq_left rfl]
  have hassign_R : ∀ (g : Fin m) (hR : g ∈ Mrem),
      ∃ i' : Fin NremL.length,
        (⟨(generalAlgorithmList n mat).getD g.val 0, hlt g⟩ : Fin n) =
          eN ⟨i'.val, hNrem_len ▸ i'.isLt⟩ ∧
        ⟨((Mrem.orderIsoOfFin rfl).symm ⟨g, hR⟩).val,
          hMrem_len.symm ▸ ((Mrem.orderIsoOfFin rfl).symm ⟨g, hR⟩).isLt⟩ ∈ Arem.bundle i' := by
    intro g hR
    have hNpos : 0 < NremL.length := by
      obtain ⟨i, hiN, _⟩ := hpos_rem g hR
      rw [hNrem_len]; exact Finset.card_pos.2 ⟨i, hiN⟩
    have hrel_sub := hrel_rem_of_pos hNpos
    have hcomp := (thm_correctness_field hNpos hvalid_sub hhall_sub).1
    set idxM : Fin MremL.length :=
      ⟨((Mrem.orderIsoOfFin rfl).symm ⟨g, hR⟩).val,
        hMrem_len.symm ▸ ((Mrem.orderIsoOfFin rfl).symm ⟨g, hR⟩).isLt⟩
    obtain ⟨i', hi'⟩ := hcomp idxM
    refine ⟨i', ?_, hi'⟩
    apply Fin.ext
    dsimp only
    rw [hout_eq]
    dsimp only [solveForAstar]
    rw [hm, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range g.isLt,
      Option.map_some, Option.getD_some]
    have hgNotG : g ∉ Gstar := (Finset.mem_sdiff.1 hR).2
    have hcondA : (AstarL.any fun i => decide (0 < matGet mat i g.val)) = false := by
      by_contra h
      exact hgNotG (hGstar_filter.symm ▸ Finset.mem_filter.2
        ⟨Finset.mem_univ g, Bool.eq_true_of_not_eq_false h⟩)
    have hcondN : (NremL.any fun i => decide (0 < matGet mat i g.val)) = true := by
      rw [hMrem_filter] at hR
      have h := (Finset.mem_filter.1 hR).2
      rw [Bool.and_eq_true] at h
      exact h.1
    rw [hcondA, ite_eq_right Bool.false_ne_true, hcondN, ite_eq_left rfl, hMrem_idxOf g hR]
    have hown_eq : (mainAlgorithmListAux NremL.length subMat).1.getD idxM.val 0 = i'.val := by
      have h1 := (hrel_sub.owner_spec i' idxM).1 hi'
      have hlt_len : idxM.val < (mainAlgorithmListAux NremL.length subMat).1.length :=
        hrel_sub.owner_len.symm ▸ idxM.isLt
      simp only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt_len,
        Option.getD_some] at h1 ⊢
      exact h1
    rw [hown_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem i'.isLt, Option.getD_some,
      hNrem_get ⟨i'.val, hNrem_len ▸ i'.isLt⟩]
    rfl
  have hMrem_assign : ∀ g ∈ Mrem, ∃ i ∈ Nrem, g ∈ Acomb.bundle i := fun g hR => by
    obtain ⟨i', hiEq, _⟩ := hassign_R g hR
    exact ⟨eN ⟨i'.val, hNrem_len ▸ i'.isLt⟩, heN_mem _, by
      rw [BundleAllocation.mem_ofAssignment]; exact hiEq⟩
  have hprem_pos : ∀ g ∈ Mrem, 0 < prem g := fun g hR => by
    have hNpos : 0 < NremL.length := by
      obtain ⟨i, hiN, _⟩ := hpos_rem g hR
      rw [hNrem_len]; exact Finset.card_pos.2 ⟨i, hiN⟩
    dsimp only [prem]
    rw [dite_eq_left hR]
    exact Rat.cast_pos.2 ((thm_correctness_field hNpos hvalid_sub hhall_sub).2.1 _)
  have hbun_rem : ∀ i' : Fin NremL.length,
      Acomb.bundle (eN ⟨i'.val, hNrem_len ▸ i'.isLt⟩) ∩ Mrem =
        (Arem.bundle i').map ⟨fun g' : Fin MremL.length => eM ⟨g'.val, hMrem_len ▸ g'.isLt⟩,
          fun a b h => Fin.ext (Fin.mk.inj (eM.injective h))⟩ := by
    intro i'
    ext g
    simp only [Finset.mem_inter, Acomb, BundleAllocation.mem_ofAssignment, Finset.mem_map]
    constructor
    · rintro ⟨hEq, hgR⟩
      obtain ⟨j', hjEq, hgj⟩ := hassign_R g hgR
      have hij : j' = i' := Fin.ext (Fin.mk.inj (eN.injective (hjEq.symm.trans hEq)))
      subst hij
      refine ⟨⟨((Mrem.orderIsoOfFin rfl).symm ⟨g, hgR⟩).val,
        hMrem_len.symm ▸ ((Mrem.orderIsoOfFin rfl).symm ⟨g, hgR⟩).isLt⟩, hgj, ?_⟩
      dsimp only [eM]
      exact congrArg Subtype.val ((Mrem.orderIsoOfFin rfl).apply_symm_apply ⟨g, hgR⟩)
    · rintro ⟨g', hg', rfl⟩
      have hgR : eM ⟨g'.val, hMrem_len ▸ g'.isLt⟩ ∈ Mrem := heM_mem _
      obtain ⟨j', hjEq, hgj⟩ := hassign_R _ hgR
      set s := (Mrem.orderIsoOfFin rfl).symm ⟨eM ⟨g'.val, hMrem_len ▸ g'.isLt⟩, hgR⟩
      have hsymm : s.val = g'.val := by
        have := (Mrem.orderIsoOfFin rfl).symm_apply_apply ⟨g'.val, hMrem_len ▸ g'.isLt⟩
        exact congrArg Fin.val this
      have hgj' : g' ∈ Arem.bundle j' := by
        have hEq_g : (⟨s.val, hMrem_len.symm ▸ s.isLt⟩ : Fin MremL.length) = g' :=
          Fin.ext hsymm
        exact hEq_g ▸ hgj
      have hij : j' = i' := Arem.eq_of_mem_bundle hgj' hg'
      exact ⟨hjEq.trans (by subst hij; rfl), hgR⟩
  have hrem_mbb : ∀ i ∈ Nrem, ∀ g ∈ Acomb.bundle i ∩ Mrem, g ∈ mbbSetOn Wr Mrem prem i := by
    intro i hiN g hg
    obtain ⟨i0, rfl⟩ := heN_surj i hiN
    set i' : Fin NremL.length := ⟨i0.val, hNrem_len.symm ▸ i0.isLt⟩
    have heN_eq : eN i0 = eN ⟨i'.val, hNrem_len ▸ i'.isLt⟩ := rfl
    rw [heN_eq, hbun_rem i'] at hg
    obtain ⟨g', hg', rfl⟩ := Finset.mem_map.1 hg
    have hNpos : 0 < NremL.length := by rw [hNrem_len]; exact Finset.card_pos.2 ⟨eN i0, hiN⟩
    have hmbb_sub := (thm_correctness_field hNpos hvalid_sub hhall_sub).2.2.2 i' hg'
    have hbpb_eq : ∀ h' : Fin MremL.length,
        bangPerBuck Wr prem (eN i0) (eM ⟨h'.val, hMrem_len ▸ h'.isLt⟩) =
          ((bangPerBuck Wsub prem_q i' h' : ℚ) : ℝ) := fun h' => by
      have hgR := heM_mem ⟨h'.val, hMrem_len ▸ h'.isLt⟩
      set s := (Mrem.orderIsoOfFin rfl).symm ⟨eM ⟨h'.val, hMrem_len ▸ h'.isLt⟩, hgR⟩
      have hsymm : s.val = h'.val := congrArg Fin.val
        ((Mrem.orderIsoOfFin rfl).symm_apply_apply ⟨h'.val, hMrem_len ▸ h'.isLt⟩)
      have hidx_eq : (⟨s.val, hMrem_len.symm ▸ s.isLt⟩ : Fin MremL.length) = h' :=
        Fin.ext hsymm
      simp only [bangPerBuck_eq_div, prem, dite_eq_left hgR]
      rw [hidx_eq, Rat.cast_div]
      congr 1
      have hget := hsubMat_get i' h'
      change (Wq.weight (eN i0) (eM ⟨h'.val, hMrem_len ▸ h'.isLt⟩) : ℝ) = (Wsub.weight i' h' : ℝ)
      rw [show Wsub.weight i' h' = matGet subMat i'.val h'.val from rfl, hget]
    have hα_eq : mbbRatioOn Wr Mrem prem (eN i0) = ((mbbRatio Wsub prem_q i' : ℚ) : ℝ) := by
      have hne : Mrem.Nonempty := ⟨eM ⟨g'.val, hMrem_len ▸ g'.isLt⟩, heM_mem _⟩
      apply le_antisymm
      · obtain ⟨h, hhR, hhmbb⟩ := exists_mem_mbbSetOn Wr hne prem (eN i0)
        rw [← (mem_mbbSetOn_iff.1 hhmbb).2]
        obtain ⟨h0, rfl⟩ := heM_surj h hhR
        rw [hbpb_eq ⟨h0.val, hMrem_len.symm ▸ h0.isLt⟩]
        exact Rat.cast_le.2 (bangPerBuck_le_mbbRatioOn Wsub prem_q i' (Finset.mem_univ _))
      · obtain ⟨h', -, hhmbb⟩ :=
          exists_mem_mbbSetOn Wsub ⟨g', Finset.mem_univ g'⟩ prem_q i'
        rw [mbbRatio_eq_mbbRatioOn, ← (mem_mbbSetOn_iff.1 hhmbb).2, ← hbpb_eq h']
        exact bangPerBuck_le_mbbRatioOn Wr prem (eN i0) (heM_mem _)
    rw [mem_mbbSetOn_iff, ← heN_eq, hα_eq]
    change eM ⟨g'.val, hMrem_len ▸ g'.isLt⟩ ∈ Mrem ∧
      bangPerBuck Wr prem (eN i0) (eM ⟨g'.val, hMrem_len ▸ g'.isLt⟩) = _
    rw [hbpb_eq g']
    exact ⟨heM_mem _, congrArg Rat.cast (mem_mbbSetOn_iff.1 hmbb_sub).2⟩
  have hrem_pef1 : ∀ i ∈ Nrem, ∀ j ∈ Nrem,
      spending prem (Acomb.bundle i ∩ Mpos) < spending prem (Acomb.bundle j ∩ Mpos) →
      ∃ g ∈ Acomb.bundle j ∩ Mpos,
        spending prem ((Acomb.bundle j ∩ Mpos) \ {g}) ≤
          spending prem (Acomb.bundle i ∩ Mpos) := by
    intro i hiN j hjN hlt
    obtain ⟨i0, rfl⟩ := heN_surj i hiN
    obtain ⟨j0, rfl⟩ := heN_surj j hjN
    set i' : Fin NremL.length := ⟨i0.val, hNrem_len.symm ▸ i0.isLt⟩
    set j' : Fin NremL.length := ⟨j0.val, hNrem_len.symm ▸ j0.isLt⟩
    have hNpos : 0 < NremL.length := by rw [hNrem_len]; exact Finset.card_pos.2 ⟨eN i0, hiN⟩
    have hpef1_sub := (thm_correctness_field hNpos hvalid_sub hhall_sub).2.2.1
    let eM' : Fin MremL.length ↪ Fin m :=
      ⟨fun g' => eM ⟨g'.val, hMrem_len ▸ g'.isLt⟩,
        fun a b h => Fin.ext (Fin.mk.inj (eM.injective h))⟩
    have hinter_eq : ∀ k' : Fin NremL.length,
        Acomb.bundle (eN ⟨k'.val, hNrem_len ▸ k'.isLt⟩) ∩ Mpos = (Arem.bundle k').map eM' := by
      intro k'
      have hsub_eq : Acomb.bundle (eN ⟨k'.val, hNrem_len ▸ k'.isLt⟩) ∩ Mpos =
          Acomb.bundle (eN ⟨k'.val, hNrem_len ▸ k'.isLt⟩) ∩ Mrem := by
        ext g
        simp only [Finset.mem_inter, Mrem, Finset.mem_sdiff]
        exact ⟨fun ⟨hg, hgM⟩ => ⟨hg, hgM, fun hgG =>
          (Finset.mem_sdiff.1 (heN_mem _)).2
            ((Acomb.eq_of_mem_bundle hg (hG_assign ⟨g, hgG⟩)) ▸ (f ⟨g, hgG⟩).2)⟩,
          fun ⟨hg, hgM, _⟩ => ⟨hg, hgM⟩⟩
      rw [hsub_eq, hbun_rem k']
    have hsp_eq : ∀ S : Finset (Fin MremL.length),
        spending prem (S.map eM') = ((spending prem_q S : ℚ) : ℝ) := fun S => by
      rw [spending_eq_sum, spending_eq_sum, Finset.sum_map, Rat.cast_sum]
      refine Finset.sum_congr rfl fun g' _ => ?_
      have hgR : eM' g' ∈ Mrem := heM_mem _
      dsimp only [prem]
      rw [dite_eq_left hgR]
      have hsymm : ((Mrem.orderIsoOfFin rfl).symm ⟨eM' g', hgR⟩).val = g'.val :=
        congrArg Fin.val ((Mrem.orderIsoOfFin rfl).symm_apply_apply ⟨g'.val, hMrem_len ▸ g'.isLt⟩)
      congr 2; exact Fin.ext hsymm
    have hlt_q : spending prem_q (Arem.bundle i') < spending prem_q (Arem.bundle j') := by
      have hi_eq : eN i0 = eN ⟨i'.val, hNrem_len ▸ i'.isLt⟩ := rfl
      have hj_eq : eN j0 = eN ⟨j'.val, hNrem_len ▸ j'.isLt⟩ := rfl
      rw [hi_eq, hj_eq, hinter_eq i', hinter_eq j', hsp_eq, hsp_eq] at hlt
      exact Rat.cast_lt.1 hlt
    obtain ⟨g', hg', hple⟩ := hpef1_sub i' j' hlt_q
    have hi_eq : eN i0 = eN ⟨i'.val, hNrem_len ▸ i'.isLt⟩ := rfl
    have hj_eq : eN j0 = eN ⟨j'.val, hNrem_len ▸ j'.isLt⟩ := rfl
    refine ⟨eM' g', by rw [hj_eq, hinter_eq j']; exact Finset.mem_map_of_mem eM' hg', ?_⟩
    rw [hi_eq, hj_eq, hinter_eq i', hinter_eq j']
    have hsdiff : (Arem.bundle j').map eM' \ {eM' g'} = (Arem.bundle j' \ {g'}).map eM' := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_map, Finset.mem_singleton]
      constructor
      · rintro ⟨⟨a, ha, rfl⟩, hne⟩
        exact ⟨a, ⟨ha, fun hEq => hne (congrArg eM' hEq)⟩, rfl⟩
      · rintro ⟨a, ⟨ha, hne⟩, rfl⟩
        exact ⟨⟨a, ha, rfl⟩, fun hEq => hne (eM'.injective hEq)⟩
    rw [hsdiff, hsp_eq, hsp_eq]
    exact Rat.cast_le.2 hple
  obtain ⟨hef1, hfpo, hnsw⟩ :=
    isEF1_fPO_nsw_of_hallDecomp hn hmax hzero_iff hfinj hfpos hfmax
      (BundleAllocation.isComplete_ofAssignment _) hG_assign hMrem_assign hprem_pos
      hrem_mbb hrem_pef1
  refine ⟨BundleAllocation.isComplete_ofAssignment _, hef1, hfpo, fun B hB => ?_⟩
  have h1 := hnsw B hB
  have heq : -(1 / Real.exp (1 : ℝ)) = -(Real.exp (-1 : ℝ)) := by
    rw [Real.exp_neg, one_div]
  rw [heq, Real.exp_neg] at h1
  have hpos : (0 : ℝ) < Real.exp (Real.exp (-1)) := Real.exp_pos _
  have h2 := mul_le_mul_of_nonneg_left h1 hpos.le
  rw [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at h2
  exact h2

end ExecutableGeneralReduction

end Papers.arxiv_2411_01810
