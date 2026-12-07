module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Radu Curticapean, Daniel Neuen, "Counting
   Small Induced Subgraphs: Hardness via Fourier Analysis", arXiv:2407.07051v3,
   https://arxiv.org/abs/2407.07051. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_07051.ComputabilityBridge
import CslibFrontier.Computability.GenericRAM.Native.Certificate
import CslibFrontier.Computability.GenericRAM.Native.Combinators
import CslibFrontier.Computability.GenericRAM.Native.IndexFold
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.LinearSpaceArith
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Int.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Streaming Vertex-Cover Homomorphism Counter (`homCountVC`)

This module implements and certifies the streaming vertex-cover homomorphism counter `homCountVC`
used in Theorem 3.9 (`algorithm_alternating_enumerator_vc`) and Corollary 5.5 (`algorithm_allEven`):

* `homCountVC`: evaluates `#Hom(F → G)` via `Cslib.GenericRAM.IndexFold.run` over the `n^{|C|}`
  assignments to a vertex cover `C` of `F`, computing the independent-set product at each step.
* `homCountVC_eq_card_hom`: exact equality
  `homCountVC m (encEdgesOfFin F) C G = Nat.card (F →g G.induced)`.
* `exists_computableInO_homCountVC`: uniform native `MultiTapeTM` time bound
  `O((n + 1)^{|C|} · (|encHomVCIn| + 1)^{dVC})` and polynomial space bound
  `O((|encHomVCIn| + 1)^{dVC})` for a universal constant `dVC : ℕ`.
-/

public section

namespace Papers.arxiv_2407_07051

open Cslib.Complexity Cslib.GenericRAM Turing.MultiTapeTM SimpleGraph Finset
open scoped BigOperators

section HomCountVC

/-- Encoding of a vertex-cover pattern `(m, F_edges, C, coeff)` where the small pattern data
`(m, F_edges, C)` are in unary and `coeff : ℚ` is in `encRat`. -/
abbrev VCPattern : Type := (ℕ × List (ℕ × ℕ)) × (List ℕ × ℚ)

/-- Binary encoding of `VCPattern`. -/
abbrev encVCPattern : VCPattern ↪ List Bool :=
  encPair (encPair encUnary (encList (encPair encUnary encUnary)))
    (encPair (encList encUnary) encRat)

theorem length_encVCPattern (pat : VCPattern) :
    (encVCPattern pat).length =
      2 * (2 * (encUnary pat.1.1).length + 1 +
          (encList (encPair encUnary encUnary) pat.1.2).length) + 1 +
        (2 * (encList encUnary pat.2.1).length + 1 + (encRat pat.2.2).length) := by
  rcases pat with ⟨⟨m, es⟩, ⟨C, coeff⟩⟩
  simp only [encVCPattern, length_encPair]

/-- Executable undirected pair membership test on unary-encoded edge lists. -/
def memEdgeListU (edges : List (ℕ × ℕ)) (a b : ℕ) : Bool :=
  decide (a ≠ b) &&
    (edges.any (fun e => decide (e = (a, b))) || edges.any (fun e => decide (e = (b, a))))

theorem memEdgeListU_eq_true_iff (edges : List (ℕ × ℕ)) (a b : ℕ) :
    memEdgeListU edges a b = true ↔ a ≠ b ∧ ((a, b) ∈ edges ∨ (b, a) ∈ edges) := by
  unfold memEdgeListU
  simp only [Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hne, ⟨e, he, rfl⟩ | ⟨e, he, rfl⟩⟩
    · exact ⟨hne, Or.inl he⟩
    · exact ⟨hne, Or.inr he⟩
  · rintro ⟨hne, h | h⟩
    · exact ⟨hne, Or.inl ⟨(a, b), h, rfl⟩⟩
    · exact ⟨hne, Or.inr ⟨(b, a), h, rfl⟩⟩

@[fun_prop]
theorem computableInPolyTime_memEdgeListU :
    ComputableInPolyTime (fun p : (List (ℕ × ℕ) × ℕ) × ℕ => memEdgeListU p.1.1 p.1.2 p.2)
      (encPair (encPair (encList (encPair encUnary encUnary)) encUnary) encUnary) encBool := by
  unfold memEdgeListU
  fun_prop

@[fun_prop]
theorem computableInPolyTime_memEdgeListU_comp {γ : Type} {enc : γ ↪ List Bool}
    {es : γ → List (ℕ × ℕ)} {a b : γ → ℕ}
    (hes : ComputableInPolyTime es enc (encList (encPair encUnary encUnary)))
    (ha : ComputableInPolyTime a enc encUnary) (hb : ComputableInPolyTime b enc encUnary) :
    ComputableInPolyTime (fun x => memEdgeListU (es x) (a x) (b x)) enc encBool :=
  computableInPolyTime_memEdgeListU.comp ((hes.prod ha).prod hb)

/-- Decode one base-`max V.length 1` digit of `st.1` into a vertex from `V`. -/
def decodeAssignStep (V : List ℕ) (st : ℕ × List ℕ) : ℕ × List ℕ :=
  let n := max V.length 1
  (st.1 / n, st.2 ++ [V.getD (min V.length (st.1 % n)) 0])

/-- Decode `idx` into a length-`c` list of vertices from `V`. -/
def decodeAssign (V : List ℕ) (c idx : ℕ) : List ℕ :=
  ((decodeAssignStep V)^[c] (idx, [])).2

/-- Check that `assign` (for cover vertices `C`) preserves all edges of `Fedges` inside `C`. -/
def isValidCoverAssign (Fedges : List (ℕ × ℕ)) (C : List ℕ)
    (G : Cslib.Complexity.Graph) (assign : List ℕ) : Bool :=
  (List.range C.length).all fun i =>
    (List.range C.length).all fun j =>
      !memEdgeListU Fedges (C.getD i 0) (C.getD j 0) ||
        G.adjBool (assign.getD i 0) (assign.getD j 0)

/-- Number of valid choices `x ∈ G.distinctVertices` for an independent-set vertex `w` given the
cover assignment `assign`. -/
def extCount (Fedges : List (ℕ × ℕ)) (C : List ℕ) (G : Cslib.Complexity.Graph)
    (assign : List ℕ) (w : ℕ) : ℕ :=
  (G.distinctVertices.filter fun x =>
    (List.range C.length).all fun i =>
      !memEdgeListU Fedges w (C.getD i 0) || G.adjBool x (assign.getD i 0)).length

/-- Contribution of cover assignment index `idx` to `#Hom(F → G)`. -/
def homCountVCTerm (m : ℕ) (Fedges : List (ℕ × ℕ)) (C : List ℕ)
    (G : Cslib.Complexity.Graph) (idx : ℕ) : ℕ :=
  let assign := decodeAssign G.distinctVertices C.length idx
  if isValidCoverAssign Fedges C G assign then
    (List.range m).foldl (fun acc w =>
      acc * if w ∈ C then 1 else extCount Fedges C G assign w) 1
  else 0

/-- Executable streaming vertex-cover homomorphism counter `#Hom(F → G)` via `IndexFold.run`. -/
def homCountVC (m : ℕ) (Fedges : List (ℕ × ℕ)) (C : List ℕ)
    (G : Cslib.Complexity.Graph) : ℕ :=
  if m = 0 then 1
  else if G.distinctVertices.length = 0 then 0
  else
    (IndexFold.run
      (fun p : ℕ × ℕ => p.2 + homCountVCTerm m Fedges C G p.1)
      (G.distinctVertices.length ^ C.length) 0).2

/-- Elementary adjacency/arithmetic operation count of `homCountVC` on `(m, C, G)`. -/
@[expose] def homCountVCOpCount (m c n : ℕ) : ℕ :=
  (c * c + m * (c + 1) + 1) * (n + 1) ^ (c + 1)

theorem homCountVCOpCount_le_of_le {m c k t n : ℕ} (hm : m ≤ k) (hc : c ≤ t) (hck : c ≤ k) :
    homCountVCOpCount m c n ≤ (2 * k * k + k + 2) * (n + 1) ^ (t + 1) := by
  unfold homCountVCOpCount
  refine Nat.mul_le_mul (by nlinarith only [hm, hck])
    (Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.add_le_add_right hc 1))

private theorem decodeAssign_getD (V : List ℕ) (hV : 0 < V.length) (c idx i : ℕ) (hi : i < c) :
    (decodeAssign V c idx).getD i 0 = V.getD ((idx / V.length ^ i) % V.length) 0 := by
  have hmax : max V.length 1 = V.length := max_eq_left hV
  unfold decodeAssign
  suffices h : ∀ (c idx : ℕ) (acc : List ℕ) (i : ℕ), i < c →
      (((decodeAssignStep V)^[c] (idx, acc)).2).getD (acc.length + i) 0 =
        V.getD ((idx / V.length ^ i) % V.length) 0 by
    simpa using h c idx [] i hi
  intro c
  induction c with
  | zero => intro _ _ _ hi; omega
  | succ c ih =>
    intro idx acc i hi
    rw [Function.iterate_succ_apply, decodeAssignStep, hmax]
    have hmin : min V.length (idx % V.length) = idx % V.length :=
      min_eq_right (Nat.mod_lt idx hV).le
    rw [hmin]
    cases i with
    | zero =>
      have hpref : ∀ (r q : ℕ) (xs : List ℕ),
          xs.length ≤ (((decodeAssignStep V)^[r] (q, xs)).2).length ∧
          ∀ j < xs.length, (((decodeAssignStep V)^[r] (q, xs)).2).getD j 0 = xs.getD j 0 := by
        intro r
        induction r with
        | zero => intro q xs; exact ⟨le_rfl, fun _ _ => rfl⟩
        | succ r ihr =>
          intro q xs
          rw [Function.iterate_succ_apply, decodeAssignStep]
          dsimp only
          have h1 := ihr (q / max V.length 1)
            (xs ++ [V.getD (min V.length (q % max V.length 1)) 0])
          refine ⟨by simp only [List.length_append, List.length_singleton] at h1; omega,
            fun j hj => ?_⟩
          rw [h1.2 j (by simp only [List.length_append, List.length_singleton]; omega)]
          simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
      have hp := (hpref c (idx / V.length) (acc ++ [V.getD (idx % V.length) 0])).2 acc.length
        (by simp)
      simpa [Nat.pow_zero, Nat.div_one, List.getD_eq_getElem?_getD] using hp
    | succ i =>
      have hrec := ih (idx / V.length) (acc ++ [V.getD (idx % V.length) 0]) i (by omega)
      simp only [List.length_append, List.length_singleton] at hrec
      rw [show acc.length + (i + 1) = acc.length + 1 + i by omega, hrec,
        Nat.div_div_eq_div_mul, ← pow_succ']

private theorem getD_eq_getElem_of_lt {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.getD i 0 = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

private theorem getD_eq_default_of_le {l : List ℕ} {i : ℕ} (hi : l.length ≤ i) :
    l.getD i 0 = 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]

private theorem foldl_mul_range_eq_prod (f : ℕ → ℕ) (m : ℕ) :
    (List.range m).foldl (fun acc w => acc * f w) 1 = ∏ w ∈ Finset.range m, f w := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
      Finset.prod_range_succ]

theorem memEdgeListU_encEdgesOfFin_iff {m : ℕ} (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
    (u v : Fin m) :
    memEdgeListU (encEdgesOfFin F) u.1 v.1 = true ↔ F.Adj u v := by
  simp only [memEdgeListU, Bool.and_eq_true, Bool.or_eq_true, List.any_eq_true,
    decide_eq_true_eq, Prod.exists, mem_encEdgesOfFin_iff]
  constructor
  · rintro ⟨_, (⟨a, b, ⟨ha, hb, _, hadj⟩, hEq⟩ | ⟨a, b, ⟨ha, hb, _, hadj⟩, hEq⟩)⟩
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact hadj
    · rcases Prod.mk.inj hEq with ⟨rfl, rfl⟩
      exact hadj.symm
  · intro huv
    refine ⟨Fin.val_ne_of_ne huv.ne, ?_⟩
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne huv.ne) with hlt | hgt
    · exact Or.inl ⟨u.1, v.1, ⟨u.2, v.2, hlt, huv⟩, rfl⟩
    · exact Or.inr ⟨v.1, u.1, ⟨v.2, u.2, hgt, huv.symm⟩, rfl⟩

/-- Exact correctness of `homCountVC`: on `encEdgesOfFin F` and any nodup vertex cover list `C` of
`F : SimpleGraph (Fin m)`, `homCountVC m (encEdgesOfFin F) C G = Nat.card (F →g G.induced)`. -/
theorem homCountVC_eq_card_hom {m : ℕ} (F : SimpleGraph (Fin m)) [DecidableRel F.Adj]
    (C : List ℕ) (hCnd : C.Nodup) (hClt : ∀ u ∈ C, u < m)
    (hCvc : ∀ u v : Fin m, F.Adj u v → u.1 ∈ C ∨ v.1 ∈ C) (G : Cslib.Complexity.Graph) :
    homCountVC m (encEdgesOfFin F) C G = Nat.card (F →g G.induced) := by
  classical
  unfold homCountVC
  by_cases hm : m = 0
  · subst hm
    simp only [↓reduceIte]
    have huniq : Unique (F →g G.induced) :=
      { default := ⟨fun x => Fin.elim0 x, fun {a} => Fin.elim0 a⟩
        uniq := fun φ => by ext x; exact Fin.elim0 x }
    simp
  · simp only [hm, ↓reduceIte]
    by_cases hn : G.distinctVertices.length = 0
    · simp only [hn, ↓reduceIte]
      have hemp : IsEmpty {v // v ∈ G.vertices} := by
        refine ⟨fun ⟨v, hv⟩ => ?_⟩
        have hmem : v ∈ G.distinctVertices := Cslib.Complexity.Graph.mem_distinctVertices.mpr hv
        have hnil : G.distinctVertices = [] := List.eq_nil_of_length_eq_zero hn
        rw [hnil] at hmem
        simp at hmem
      have hempHom : IsEmpty (F →g G.induced) :=
        ⟨fun φ => hemp.false (φ ⟨0, Nat.pos_of_ne_zero hm⟩)⟩
      simp
    · simp only [hn, ↓reduceIte]
      have hn_pos : 0 < G.distinctVertices.length := Nat.pos_of_ne_zero hn
      rw [IndexFold.run_accumulator]
      have hfold_sum (f : ℕ → ℕ) (N : ℕ) :
          (List.range N).foldl (fun acc i => acc + f i) 0 = ∑ i ∈ Finset.range N, f i := by
        induction N with
        | zero => simp
        | succ N ih =>
          rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ih,
            Finset.sum_range_succ]
      rw [hfold_sum]
      let Cset : Finset (Fin m) := Finset.univ.filter fun u : Fin m => u.1 ∈ C
      have hCset_vc : ∀ u v : Fin m, F.Adj u v → u ∈ Cset ∨ v ∈ Cset := fun u v huv => by
        simpa [Cset] using hCvc u v huv
      rw [card_hom_eq_sum_vertexCover F Cset hCset_vc G.induced]
      let eC : Fin C.length ≃ Cset :=
        { toFun := fun i => ⟨⟨C[i.1], hClt C[i.1] (List.getElem_mem i.2)⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, List.getElem_mem i.2⟩⟩
          invFun := fun u =>
            ⟨C.idxOf u.1.1, List.idxOf_lt_length_of_mem (Finset.mem_filter.mp u.2).2⟩
          left_inv := fun i => Fin.ext (List.Nodup.idxOf_getElem hCnd i.1 i.2)
          right_inv := fun u => Subtype.ext (Fin.ext (List.getElem_idxOf
            (List.idxOf_lt_length_of_mem (Finset.mem_filter.mp u.2).2))) }
      let n := G.distinctVertices.length
      let toTuple (idx : Fin (n ^ C.length)) : Fin C.length → Fin n :=
        fun i => ⟨(idx.1 / n ^ i.1) % n, Nat.mod_lt _ hn_pos⟩
      have hbij_tuple : Function.Bijective toTuple := by
        refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by
          simp [Fintype.card_fin]⟩
        intro a b hab
        apply Fin.ext
        have hdigits (k : ℕ) (x y : ℕ) (hx : x < n ^ k) (hy : y < n ^ k)
            (hdig : ∀ i < k, (x / n ^ i) % n = (y / n ^ i) % n) : x = y := by
          induction k generalizing x y with
          | zero => simp at hx hy; omega
          | succ k ih =>
            have h0 : x % n = y % n := by simpa using hdig 0 (Nat.succ_pos k)
            have hq : x / n = y / n := ih (x / n) (y / n)
              (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hx))
              (Nat.div_lt_of_lt_mul (by rwa [pow_succ'] at hy))
              fun i hi => by
                have := hdig (i + 1) (Nat.succ_lt_succ hi)
                rwa [pow_succ', ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul] at this
            have hx_eq := Nat.div_add_mod x n
            have hy_eq := Nat.div_add_mod y n
            rw [hq, h0] at hx_eq
            omega
        exact hdigits C.length a.1 b.1 a.2 b.2 fun i hi =>
          congrArg Fin.val (congrFun hab ⟨i, hi⟩)
      let eTuple : Fin (n ^ C.length) ≃ (Cset → {v // v ∈ G.vertices}) :=
        (Equiv.ofBijective toTuple hbij_tuple).trans (Equiv.arrowCongr eC G.vertexEquiv)
      have heTuple_val (idx : Fin (n ^ C.length)) (i : Fin C.length) :
          ((eTuple idx (eC i) : {v // v ∈ G.vertices}) : ℕ) =
            (decodeAssign G.distinctVertices C.length idx.1).getD i.1 0 := by
        simp only [eTuple, Equiv.trans_apply, Equiv.arrowCongr_apply, Function.comp_apply,
          Equiv.symm_apply_apply, Equiv.ofBijective_apply, toTuple]
        rw [Cslib.Complexity.Graph.vertexEquiv_apply]
        exact (decodeAssign_getD G.distinctVertices hn_pos C.length idx.1 i.1 i.2).symm
      rw [← Fin.sum_univ_eq_sum_range]
      have hzero :
          ∑ idx : Fin (n ^ C.length), homCountVCTerm m (encEdgesOfFin F) C G idx.1 =
          ∑ idx ∈ Finset.univ.filter (fun idx : Fin (n ^ C.length) =>
            isValidCoverAssign (encEdgesOfFin F) C G
              (decodeAssign G.distinctVertices C.length idx.1) = true),
            homCountVCTerm m (encEdgesOfFin F) C G idx.1 := by
        symm
        refine Finset.sum_subset (Finset.filter_subset _ _) fun idx _ hnot => ?_
        have hf : isValidCoverAssign (encEdgesOfFin F) C G
            (decodeAssign G.distinctVertices C.length idx.1) = false := by
          simpa using hnot
        simp [homCountVCTerm, hf]
      rw [hzero]
      have hvalid_iff (idx : Fin (n ^ C.length)) :
          isValidCoverAssign (encEdgesOfFin F) C G
            (decodeAssign G.distinctVertices C.length idx.1) = true ↔
          ∀ u v : Cset, F.Adj u.1 v.1 → G.induced.Adj (eTuple idx u) (eTuple idx v) := by
        simp only [isValidCoverAssign, List.all_eq_true, List.mem_range, Bool.or_eq_true,
          Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
        constructor
        · intro h u v huv
          let i := eC.symm u
          let j := eC.symm v
          have hi : eC i = u := eC.apply_symm_apply u
          have hj : eC j = v := eC.apply_symm_apply v
          have hC_i : C.getD i.1 0 = u.1.1 := by
            rw [getD_eq_getElem_of_lt i.2]
            exact congrArg (fun x : Cset => x.1.1) hi
          have hC_j : C.getD j.1 0 = v.1.1 := by
            rw [getD_eq_getElem_of_lt j.2]
            exact congrArg (fun x : Cset => x.1.1) hj
          rcases h i.1 i.2 j.1 j.2 with hno | hadj
          · refine (hno ?_).elim
            rw [hC_i, hC_j]
            exact (memEdgeListU_encEdgesOfFin_iff F u.1 v.1).mpr huv
          · rw [Cslib.Complexity.Graph.induced_adj, ← hi, ← hj, heTuple_val, heTuple_val]
            exact (Cslib.Complexity.Graph.adjBool_eq_true_iff _ _ _).mp hadj
        · intro h i hi j hj
          let u := eC ⟨i, hi⟩
          let v := eC ⟨j, hj⟩
          have hC_i : C.getD i 0 = u.1.1 := getD_eq_getElem_of_lt hi
          have hC_j : C.getD j 0 = v.1.1 := getD_eq_getElem_of_lt hj
          by_cases huv : F.Adj u.1 v.1
          · refine Or.inr ?_
            rw [← heTuple_val idx ⟨i, hi⟩, ← heTuple_val idx ⟨j, hj⟩]
            exact (Cslib.Complexity.Graph.adjBool_eq_true_iff _ _ _).mpr (h u v huv)
          · refine Or.inl fun hmem => huv ?_
            rw [hC_i, hC_j] at hmem
            exact (memEdgeListU_encEdgesOfFin_iff F u.1 v.1).mp hmem
      refine Finset.sum_bij (fun idx hidx => ⟨eTuple idx, (hvalid_iff idx).mp
          (Finset.mem_filter.mp hidx).2⟩) ?_ ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro a _ b _ hab
        exact eTuple.injective (congrArg Subtype.val hab)
      · intro α _
        refine ⟨eTuple.symm α.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (hvalid_iff (eTuple.symm α.1)).mpr (by simpa using α.2)⟩,
          Subtype.ext (eTuple.apply_symm_apply α.1)⟩
      · intro idx hidx
        have hval : isValidCoverAssign (encEdgesOfFin F) C G
            (decodeAssign G.distinctVertices C.length idx.1) = true :=
          (Finset.mem_filter.mp hidx).2
        simp only [homCountVCTerm, hval, ↓reduceIte]
        rw [foldl_mul_range_eq_prod, ← Fin.prod_univ_eq_prod_range]
        rw [← Finset.prod_filter_mul_prod_filter_not (s := (Finset.univ : Finset (Fin m)))
          (p := fun w : Fin m => w.1 ∈ C)]
        have hones : ∏ w ∈ Finset.univ.filter (fun w : Fin m => w.1 ∈ C),
            (if w.1 ∈ C then 1 else
              extCount (encEdgesOfFin F) C G
                (decodeAssign G.distinctVertices C.length idx.1) w.1) = 1 :=
          Finset.prod_eq_one fun w hw => by simp [(Finset.mem_filter.mp hw).2]
        rw [hones, one_mul]
        have hcompl : Finset.univ.filter (fun w : Fin m => w.1 ∉ C) = Csetᶜ := by
          ext w; simp [Cset]
        rw [hcompl]
        refine Finset.prod_congr rfl fun w hw => ?_
        have hwnot : w.1 ∉ C := by simpa [Cset] using hw
        simp only [hwnot, ↓reduceIte]
        unfold extCount
        have hnd : (G.distinctVertices.filter fun x =>
            (List.range C.length).all fun i =>
              !memEdgeListU (encEdgesOfFin F) w.1 (C.getD i 0) ||
                G.adjBool x ((decodeAssign G.distinctVertices C.length idx.1).getD i 0)).Nodup :=
          G.nodup_distinctVertices.filter _
        rw [← List.toFinset_card_of_nodup hnd, Nat.card_eq_fintype_card, Fintype.card_subtype]
        refine Finset.card_bij (fun x hx => ⟨x, Cslib.Complexity.Graph.mem_distinctVertices.mp
            (List.mem_filter.mp (List.mem_toFinset.mp hx)).1⟩) ?_ ?_ ?_
        · intro x hx
          have hfx := (List.mem_filter.mp (List.mem_toFinset.mp hx)).2
          simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
            Bool.eq_false_iff, ne_eq] at hfx
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun u hwu => ?_⟩
          let i := eC.symm u
          have hi : eC i = u := eC.apply_symm_apply u
          have hC_i : C.getD i.1 0 = u.1.1 := by
            rw [getD_eq_getElem_of_lt i.2]
            exact congrArg (fun z : Cset => z.1.1) hi
          rcases hfx i.1 i.2 with hno | hadj
          · exact (hno (by rw [hC_i]; exact (memEdgeListU_encEdgesOfFin_iff F w u.1).mpr hwu)).elim
          · rw [Cslib.Complexity.Graph.induced_adj, ← hi, heTuple_val]
            exact (Cslib.Complexity.Graph.adjBool_eq_true_iff _ _ _).mp hadj
        · intro a _ b _ hab
          exact congrArg Subtype.val hab
        · intro x hx
          have hcond := (Finset.mem_filter.mp hx).2
          refine ⟨x.1, List.mem_toFinset.mpr (List.mem_filter.mpr
            ⟨Cslib.Complexity.Graph.mem_distinctVertices.mpr x.2, ?_⟩), Subtype.ext rfl⟩
          simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
            Bool.eq_false_iff, ne_eq]
          intro i hi
          let u := eC ⟨i, hi⟩
          have hC_i : C.getD i 0 = u.1.1 := getD_eq_getElem_of_lt hi
          by_cases hwu : F.Adj w u.1
          · refine Or.inr ?_
            rw [← heTuple_val idx ⟨i, hi⟩]
            exact (Cslib.Complexity.Graph.adjBool_eq_true_iff _ _ _).mpr (hcond u hwu)
          · refine Or.inl fun hmem => hwu ?_
            rw [hC_i] at hmem
            exact (memEdgeListU_encEdgesOfFin_iff F w u.1).mp hmem

/-- `homCountVC` depends on the pattern edge list only through undirected adjacency `memEdgeListU`
on vertex pairs `< m`. -/
theorem homCountVC_congr_edges {m : ℕ} {es₁ es₂ : List (ℕ × ℕ)} {C : List ℕ}
    (hClt : ∀ u ∈ C, u < m)
    (heq : ∀ u < m, ∀ v < m, memEdgeListU es₁ u v = memEdgeListU es₂ u v)
    (G : Cslib.Complexity.Graph) :
    homCountVC m es₁ C G = homCountVC m es₂ C G := by
  have hvalid (assign : List ℕ) :
      isValidCoverAssign es₁ C G assign = isValidCoverAssign es₂ C G assign := by
    apply Bool.eq_iff_iff.mpr
    simp only [isValidCoverAssign, List.all_eq_true, List.mem_range, Bool.or_eq_true,
      Bool.not_eq_true', Bool.eq_false_iff, ne_eq]
    refine forall₂_congr fun i hi => forall₂_congr fun j hj => ?_
    rw [getD_eq_getElem_of_lt hi, getD_eq_getElem_of_lt hj,
      heq _ (hClt _ (List.getElem_mem hi)) _ (hClt _ (List.getElem_mem hj))]
  have hext (assign : List ℕ) (w : ℕ) (hw : w < m) :
      extCount es₁ C G assign w = extCount es₂ C G assign w := by
    unfold extCount
    congr 1
    refine List.filter_congr fun x _ => Bool.eq_iff_iff.mpr ?_
    simp only [List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true',
      Bool.eq_false_iff, ne_eq]
    refine forall₂_congr fun i hi => ?_
    rw [getD_eq_getElem_of_lt hi, heq w hw _ (hClt _ (List.getElem_mem hi))]
  have hterm (idx : ℕ) : homCountVCTerm m es₁ C G idx = homCountVCTerm m es₂ C G idx := by
    unfold homCountVCTerm
    dsimp only
    rw [hvalid]
    split_ifs
    · rw [foldl_mul_range_eq_prod, foldl_mul_range_eq_prod]
      refine Finset.prod_congr rfl fun w hw => ?_
      rw [hext _ w (Finset.mem_range.mp hw)]
    · rfl
  unfold homCountVC
  split_ifs
  · rfl
  · rfl
  · rw [IndexFold.run_accumulator, IndexFold.run_accumulator]
    congr 1
    funext acc i
    rw [hterm]

private theorem extCount_le (Fedges : List (ℕ × ℕ)) (C : List ℕ) (G : Cslib.Complexity.Graph)
    (assign : List ℕ) (w : ℕ) :
    extCount Fedges C G assign w ≤ G.distinctVertices.length :=
  List.length_filter_le _ _

private theorem homCountVCTerm_le (m : ℕ) (Fedges : List (ℕ × ℕ)) (C : List ℕ)
    (G : Cslib.Complexity.Graph) (idx : ℕ) :
    homCountVCTerm m Fedges C G idx ≤ (G.distinctVertices.length + 1) ^ m := by
  unfold homCountVCTerm
  dsimp only
  split_ifs
  · rw [foldl_mul_range_eq_prod]
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.prod_range_succ, pow_succ]
      refine Nat.mul_le_mul ih ?_
      split_ifs
      · omega
      · have := extCount_le Fedges C G (decodeAssign G.distinctVertices C.length idx) m
        omega
  · exact Nat.zero_le _

/-- Input tuple type for `homCountVC`. -/
abbrev HomVCIn : Type := ((ℕ × List (ℕ × ℕ)) × List ℕ) × Cslib.Complexity.Graph

/-- Binary encoding of `HomVCIn` with unary pattern indices and binary host graph. -/
def encHomVCIn : HomVCIn ↪ List Bool :=
  encPair
    (encPair (encPair encUnary (encList (encPair encUnary encUnary))) (encList encUnary))
    encGraph

theorem encHomVCIn_apply (p : HomVCIn) :
    encHomVCIn p =
      encPair
        (encPair (encPair encUnary (encList (encPair encUnary encUnary))) (encList encUnary))
        encGraph p := by
  rfl

private theorem encHomVCIn_toProd_polyTime :
    ComputableInPolyTime (fun p : HomVCIn => p) encHomVCIn
      (encPair
        (encPair (encPair encUnary (encList (encPair encUnary encUnary))) (encList encUnary))
        encGraph) := by
  obtain ⟨t, s, ht, hs, hm⟩ := ComputableInPolyTime.id' (encIn := encHomVCIn)
  exact ⟨t, s, ht, hs, hm⟩

private theorem computableInPolyTime_decodeAssignStep :
    ComputableInPolyTime
      (fun p : List ℕ × (ℕ × List ℕ) => decodeAssignStep p.1 p.2)
      (encPair (encList encNat) (encPair encNat (encList encNat)))
      (encPair encNat (encList encNat)) := by
  have hV : ComputableInPolyTime (fun p : List ℕ × (ℕ × List ℕ) => p.1)
      (encPair (encList encNat) (encPair encNat (encList encNat))) (encList encNat) :=
    ComputableInPolyTime.fst _ _
  have hq : ComputableInPolyTime (fun p : List ℕ × (ℕ × List ℕ) => p.2.1)
      (encPair (encList encNat) (encPair encNat (encList encNat))) encNat :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.snd _ _)
  have hacc : ComputableInPolyTime (fun p : List ℕ × (ℕ × List ℕ) => p.2.2)
      (encPair (encList encNat) (encPair encNat (encList encNat))) (encList encNat) :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.snd _ _)
  have hlenU : ComputableInPolyTime (fun p : List ℕ × (ℕ × List ℕ) => p.1.length)
      (encPair (encList encNat) (encPair encNat (encList encNat))) encUnary :=
    (ComputableInPolyTime.length_list encNat).comp hV
  have hlenB : ComputableInPolyTime (fun p : List ℕ × (ℕ × List ℕ) => p.1.length)
      (encPair (encList encNat) (encPair encNat (encList encNat))) encNat :=
    ComputableInPolyTime.unary_to_binary.comp hlenU
  have hmax : ComputableInPolyTime (fun p : List ℕ × (ℕ × List ℕ) => max p.1.length 1)
      (encPair (encList encNat) (encPair encNat (encList encNat))) encNat :=
    (ComputableInPolyTime.binary_lt' hlenB (.const 1)).ite (.const 1) hlenB |>.of_enc_eq fun p => by
      congr 1
      by_cases h : p.1.length < 1 <;> simp [h, max_def] <;> omega
  have hdiv : ComputableInPolyTime (fun p : List ℕ × (ℕ × List ℕ) => p.2.1 / max p.1.length 1)
      (encPair (encList encNat) (encPair encNat (encList encNat))) encNat :=
    ComputableInPolyTime.binary_div' hq hmax
  have hmod : ComputableInPolyTime (fun p : List ℕ × (ℕ × List ℕ) => p.2.1 % max p.1.length 1)
      (encPair (encList encNat) (encPair encNat (encList encNat))) encNat :=
    ComputableInPolyTime.binary_mod' hq hmax
  have hidxU : ComputableInPolyTime
      (fun p : List ℕ × (ℕ × List ℕ) => min p.1.length (p.2.1 % max p.1.length 1))
      (encPair (encList encNat) (encPair encNat (encList encNat))) encUnary :=
    ComputableInPolyTime.binary_min_unary' hlenU hmod
  have helem : ComputableInPolyTime
      (fun p : List ℕ × (ℕ × List ℕ) => p.1.getD (min p.1.length (p.2.1 % max p.1.length 1)) 0)
      (encPair (encList encNat) (encPair encNat (encList encNat))) encNat :=
    ComputableInPolyTime.listGetDWithInput hV hidxU 0
  have hsing : ComputableInPolyTime
      (fun p : List ℕ × (ℕ × List ℕ) => [p.1.getD (min p.1.length (p.2.1 % max p.1.length 1)) 0])
      (encPair (encList encNat) (encPair encNat (encList encNat))) (encList encNat) :=
    (ComputableInPolyTime.cons encNat).comp (helem.prod (.const []))
  have happ : ComputableInPolyTime
      (fun p : List ℕ × (ℕ × List ℕ) =>
        p.2.2 ++ [p.1.getD (min p.1.length (p.2.1 % max p.1.length 1)) 0])
      (encPair (encList encNat) (encPair encNat (encList encNat))) (encList encNat) :=
    (ComputableInPolyTime.listAppend encNat).comp (hacc.prod hsing)
  exact (hdiv.prod happ).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_decodeAssign :
    ComputableInPolyTime
      (fun p : (List ℕ × ℕ) × ℕ => decodeAssign p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) encUnary) encNat) (encList encNat) := by
  have hV : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.1)
      (encPair (encPair (encList encNat) encUnary) encNat) (encList encNat) :=
    (ComputableInPolyTime.fst _ _).comp (ComputableInPolyTime.fst _ _)
  have hc : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => p.1.2)
      (encPair (encPair (encList encNat) encUnary) encNat) encUnary :=
    (ComputableInPolyTime.snd _ _).comp (ComputableInPolyTime.fst _ _)
  have hinit : ComputableInPolyTime (fun p : (List ℕ × ℕ) × ℕ => (p.2, ([] : List ℕ)))
      (encPair (encPair (encList encNat) encUnary) encNat) (encPair encNat (encList encNat)) :=
    (ComputableInPolyTime.snd _ _).prod (.const [])
  have hiter := ComputableInPolyTime.iterateWith_of_bounded_growth
    (encPar := encList encNat) (encState := encPair encNat (encList encNat))
    hV hc hinit computableInPolyTime_decodeAssignStep
    (growth := fun p => 2 * (encList encNat p.1.1).length + 3)
    (PolyBounded.of_forall_le 3 1 fun p => by
      simp only [length_encPair, pow_one]; omega)
    (fun p st => by
      simp only [decodeAssignStep, length_encPair, encList_append, List.length_append,
        encList_cons, encList_nil, List.append_nil, length_frame]
      have hdiv_le : (encNat (st.1 / max p.1.1.length 1)).length ≤ (encNat st.1).length :=
        length_encNat_mono (Nat.div_le_self _ _)
      have hget_le : (encNat (p.1.1.getD (min p.1.1.length (st.1 % max p.1.1.length 1)) 0)).length ≤
          (encList encNat p.1.1).length := by
        by_cases hlt : min p.1.1.length (st.1 % max p.1.1.length 1) < p.1.1.length
        · rw [getD_eq_getElem_of_lt hlt]
          exact length_le_encList_of_mem encNat (List.getElem_mem hlt)
        · rw [getD_eq_default_of_le (Nat.le_of_not_lt hlt)]
          simp [encNat_apply]
      omega)
  exact ((ComputableInPolyTime.snd encNat (encList encNat)).comp hiter).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_isValidCoverAssign :
    ComputableInPolyTime
      (fun p : ((List (ℕ × ℕ) × List ℕ) × Cslib.Complexity.Graph) × List ℕ =>
        isValidCoverAssign p.1.1.1 p.1.1.2 p.1.2 p.2)
      (encPair (encPair (encPair (encList (encPair encUnary encUnary)) (encList encUnary)) encGraph)
        (encList encNat)) encBool := by
  have hinner : ComputableInPolyTime
      (fun q : ((((List (ℕ × ℕ) × List ℕ) × Cslib.Complexity.Graph) × List ℕ) × ℕ) × ℕ =>
        !memEdgeListU q.1.1.1.1.1 (q.1.1.1.1.2.getD q.1.2 0) (q.1.1.1.1.2.getD q.2 0) ||
          q.1.1.1.2.adjBool (q.1.1.2.getD q.1.2 0) (q.1.1.2.getD q.2 0))
      (encPair (encPair (encPair
        (encPair (encPair (encList (encPair encUnary encUnary)) (encList encUnary)) encGraph)
        (encList encNat)) encUnary) encUnary) encBool := by
    fun_prop
  have hrow : ComputableInPolyTime
      (fun q : (((List (ℕ × ℕ) × List ℕ) × Cslib.Complexity.Graph) × List ℕ) × ℕ =>
        (List.range q.1.1.1.2.length).all fun j =>
          !memEdgeListU q.1.1.1.1 (q.1.1.1.2.getD q.2 0) (q.1.1.1.2.getD j 0) ||
            q.1.1.2.adjBool (q.1.2.getD q.2 0) (q.1.2.getD j 0))
      (encPair (encPair
        (encPair (encPair (encList (encPair encUnary encUnary)) (encList encUnary)) encGraph)
        (encList encNat)) encUnary) encBool :=
    ComputableInPolyTime.allWith hinner .id' (by fun_prop)
  exact (ComputableInPolyTime.allWith hrow .id' (by fun_prop)).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_extCount :
    ComputableInPolyTime
      (fun p : (((List (ℕ × ℕ) × List ℕ) × Cslib.Complexity.Graph) × List ℕ) × ℕ =>
        extCount p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair (encPair
        (encPair (encPair (encList (encPair encUnary encUnary)) (encList encUnary)) encGraph)
        (encList encNat)) encUnary) encUnary := by
  have hbit : ComputableInPolyTime
      (fun r : (((((List (ℕ × ℕ) × List ℕ) × Cslib.Complexity.Graph) × List ℕ) × ℕ) × ℕ) × ℕ =>
        !memEdgeListU r.1.1.1.1.1.1 r.1.1.2 (r.1.1.1.1.1.2.getD r.2 0) ||
          r.1.1.1.1.2.adjBool r.1.2 (r.1.1.1.2.getD r.2 0))
      (encPair (encPair (encPair (encPair
        (encPair (encPair (encList (encPair encUnary encUnary)) (encList encUnary)) encGraph)
        (encList encNat)) encUnary) encNat) encUnary) encBool := by
    fun_prop
  have hpred : ComputableInPolyTime
      (fun q : ((((List (ℕ × ℕ) × List ℕ) × Cslib.Complexity.Graph) × List ℕ) × ℕ) × ℕ =>
        (List.range q.1.1.1.1.2.length).all fun i =>
          !memEdgeListU q.1.1.1.1.1 q.1.2 (q.1.1.1.1.2.getD i 0) ||
            q.1.1.1.2.adjBool q.2 (q.1.1.2.getD i 0))
      (encPair (encPair (encPair
        (encPair (encPair (encList (encPair encUnary encUnary)) (encList encUnary)) encGraph)
        (encList encNat)) encUnary) encNat) encBool :=
    ComputableInPolyTime.allWith hbit .id' (by fun_prop)
  have hdv : ComputableInPolyTime
      (fun p : (((List (ℕ × ℕ) × List ℕ) × Cslib.Complexity.Graph) × List ℕ) × ℕ =>
        p.1.1.2.distinctVertices)
      (encPair (encPair
        (encPair (encPair (encList (encPair encUnary encUnary)) (encList encUnary)) encGraph)
        (encList encNat)) encUnary) (encList encNat) := by
    fun_prop
  have hfilt := ComputableInPolyTime.filterWith hpred .id' hdv
  exact ((ComputableInPolyTime.length_list encNat).comp hfilt).of_enc_eq fun _ => rfl

private theorem computableInPolyTime_homCountVCTerm :
    ComputableInPolyTime
      (fun p : HomVCIn × ℕ => homCountVCTerm p.1.1.1.1 p.1.1.1.2 p.1.1.2 p.1.2 p.2)
      (encPair encHomVCIn encNat) encNat := by
  have hraw := encHomVCIn_toProd_polyTime.comp (ComputableInPolyTime.fst encHomVCIn encNat)
  have hG := (ComputableInPolyTime.snd _ _).comp hraw
  have hF := (ComputableInPolyTime.snd _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hraw))
  have hC := (ComputableInPolyTime.snd _ _).comp ((ComputableInPolyTime.fst _ _).comp hraw)
  have hm := (ComputableInPolyTime.fst _ _).comp
    ((ComputableInPolyTime.fst _ _).comp ((ComputableInPolyTime.fst _ _).comp hraw))
  have hdv := Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp hG
  have hclen := (ComputableInPolyTime.length_list encUnary).comp hC
  have hassign := computableInPolyTime_decodeAssign.comp
    ((hdv.prod hclen).prod (ComputableInPolyTime.snd encHomVCIn encNat))
  have hpack := ((hF.prod hC).prod hG).prod hassign
  have hvalid := computableInPolyTime_isValidCoverAssign.comp hpack
  have hmem := ComputableInPolyTime.decide_mem
    (hC.comp (ComputableInPolyTime.fst (encPair encHomVCIn encNat) encUnary))
    (ComputableInPolyTime.snd (encPair encHomVCIn encNat) encUnary)
  have hext := ComputableInPolyTime.intBin_natCast_unary.comp
    (computableInPolyTime_extCount.comp
      ((hpack.comp (ComputableInPolyTime.fst (encPair encHomVCIn encNat) encUnary)).prod
        (ComputableInPolyTime.snd (encPair encHomVCIn encNat) encUnary)))
  have hfactor := hmem.ite (.const (1 : ℤ)) hext
  have hprod := ComputableInPolyTime.intBin_toNat.comp
    (ComputableInPolyTime.intBin_prod_range hfactor hm)
  have hite := hvalid.ite hprod (.const 0)
  exact hite.of_enc_eq fun p => congrArg encNat (by
    unfold homCountVCTerm
    dsimp only [Function.comp_apply]
    split_ifs
    · rw [foldl_mul_range_eq_prod]
      apply Nat.cast_injective (R := ℤ)
      have hnn : 0 ≤ ∏ w ∈ Finset.range p.1.1.1.1,
          if decide (w ∈ p.1.1.2) then (1 : ℤ) else
            (extCount p.1.1.1.2 p.1.1.2 p.1.2
              (decodeAssign p.1.2.distinctVertices p.1.1.2.length p.2) w : ℤ) :=
        Finset.prod_nonneg fun w _ => by split_ifs <;> positivity
      rw [Int.toNat_of_nonneg hnn, Nat.cast_prod]
      refine Finset.prod_congr rfl fun w _ => ?_
      by_cases hw : w ∈ p.1.1.2 <;> simp [hw]
    · rfl)

private theorem computableInPolyTime_homVC_count :
    ComputableInPolyTime
      (fun p : HomVCIn => p.2.distinctVertices.length ^ p.1.2.length) encHomVCIn encNat := by
  have hbase := ComputableInPolyTime.intBin_natCast_unary.comp
    ((ComputableInPolyTime.length_list encNat).comp
      (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp
        ((ComputableInPolyTime.snd _ _).comp encHomVCIn_toProd_polyTime)))
  have hexp := (ComputableInPolyTime.length_list encUnary).comp
    ((ComputableInPolyTime.snd _ _).comp
      ((ComputableInPolyTime.fst _ _).comp encHomVCIn_toProd_polyTime))
  have hpow := ComputableInPolyTime.intBin_toNat.comp
    (ComputableInPolyTime.intBin_pow' hbase hexp)
  exact hpow.of_enc_eq fun p => congrArg encNat (by
    change p.2.distinctVertices.length ^ p.1.2.length =
      ((p.2.distinctVertices.length : ℤ) ^ p.1.2.length).toNat
    rw [← Nat.cast_pow, Int.toNat_natCast])

private theorem computableInPolyTime_homVC_body :
    ComputableInPolyTime
      (fun q : ℕ × (HomVCIn × ℕ) =>
        (q.2.1, q.2.2 + homCountVCTerm q.2.1.1.1.1 q.2.1.1.1.2 q.2.1.1.2 q.2.1.2 q.1))
      (encPair encNat (encPair encHomVCIn encNat)) (encPair encHomVCIn encNat) := by
  have hpin := (ComputableInPolyTime.fst encHomVCIn encNat).comp
    (ComputableInPolyTime.snd encNat (encPair encHomVCIn encNat))
  have hacc := (ComputableInPolyTime.snd encHomVCIn encNat).comp
    (ComputableInPolyTime.snd encNat (encPair encHomVCIn encNat))
  have hterm := computableInPolyTime_homCountVCTerm.comp
    (hpin.prod (ComputableInPolyTime.fst encNat (encPair encHomVCIn encNat)))
  have hbody := hpin.prod (ComputableInPolyTime.binary_add' hacc hterm)
  exact hbody.of_enc_eq fun _ => rfl

/-- **Native `MultiTapeTM` time and space bound for `homCountVC`**: there is a universal exponent
`dVC : ℕ` (independent of `m`, `F`, `C`, and `G`) such that `homCountVC` is computed on a native
multi-tape Turing machine in time `O((n + 1)^{|C|} · (|encHomVCIn| + 1)^{dVC})` and space
`O((|encHomVCIn| + 1)^{dVC})`. -/
theorem exists_computableInO_homCountVC :
    ∃ dVC : ℕ,
      ComputableInO (fun p : HomVCIn => homCountVC p.1.1.1 p.1.1.2 p.1.2 p.2)
        encHomVCIn encNat
        (fun p => (p.2.distinctVertices.length + 1) ^ p.1.2.length *
          ((encHomVCIn p).length + 1) ^ dVC)
        (fun p => ((encHomVCIn p).length + 1) ^ dVC) := by
  have hinit_pt : ComputableInPolyTime (fun p : HomVCIn => (p, 0))
      encHomVCIn (encPair encHomVCIn encNat) :=
    ComputableInPolyTime.id'.prod (.const 0)
  let cn := NativeCertificate.ofPolyTime computableInPolyTime_homVC_count
  let ci := NativeCertificate.ofPolyTime hinit_pt
  let cb := NativeCertificate.ofPolyTime computableInPolyTime_homVC_body
  obtain ⟨pn, hpn_poly, _, hpn_le⟩ := exists_mono_poly_cert computableInPolyTime_homVC_count
  obtain ⟨pi, hpi_poly, _, hpi_le⟩ := exists_mono_poly_cert hinit_pt
  obtain ⟨pb, hpb_poly, hpb_mono, hpb_le⟩ := exists_mono_poly_cert computableInPolyTime_homVC_body
  let body := fun q : ℕ × (HomVCIn × ℕ) =>
    (q.2.1, q.2.2 + homCountVCTerm q.2.1.1.1.1 q.2.1.1.1.2 q.2.1.1.2 q.2.1.2 q.1)
  have hrun_fst (p : HomVCIn) (j : ℕ) : (IndexFold.run body j (p, 0)).2.1 = p := by
    induction j with
    | zero => rfl
    | succ j ih => simp [IndexFold.run_succ, IndexFold.step, body, ih]
  have hrun_snd_le (p : HomVCIn) (j : ℕ) :
      (IndexFold.run body j (p, 0)).2.2 ≤ j * (p.2.distinctVertices.length + 1) ^ p.1.1.1 := by
    induction j with
    | zero => simp [IndexFold.run_zero]
    | succ j ih =>
      rw [IndexFold.run_succ]
      change (IndexFold.run body j (p, 0)).2.2 +
        homCountVCTerm (IndexFold.run body j (p, 0)).2.1.1.1.1
          (IndexFold.run body j (p, 0)).2.1.1.1.2
          (IndexFold.run body j (p, 0)).2.1.1.2
          (IndexFold.run body j (p, 0)).2.1.2 (IndexFold.run body j (p, 0)).1 ≤ _
      rw [hrun_fst]
      have hterm := homCountVCTerm_le p.1.1.1 p.1.1.2 p.1.2 p.2 (IndexFold.run body j (p, 0)).1
      have hmul : (j + 1) * (p.2.distinctVertices.length + 1) ^ p.1.1.1 =
          j * (p.2.distinctVertices.length + 1) ^ p.1.1.1 +
            (p.2.distinctVertices.length + 1) ^ p.1.1.1 := by ring
      omega
  have hlen_pow (a b : ℕ) : (encNat (a ^ b)).length ≤ b * ((encNat a).length + 1) + 1 := by
    induction b with
    | zero => simp [encNat_apply]
    | succ b ih =>
      rw [pow_succ]
      have hm := length_encNat_mul_le (a ^ b) a
      have : (b + 1) * ((encNat a).length + 1) + 1 =
          b * ((encNat a).length + 1) + 1 + ((encNat a).length + 1) := by ring
      omega
  have hm_le (p : HomVCIn) : p.1.1.1 ≤ (encHomVCIn p).length := by
    simp only [encHomVCIn, length_encPair, encUnary_apply, List.length_replicate]
    omega
  have hc_le (p : HomVCIn) : p.1.2.length ≤ (encHomVCIn p).length := by
    have h1 := length_le_length_encList encUnary p.1.2
    simp only [encHomVCIn, length_encPair]
    omega
  have hn_le (p : HomVCIn) : p.2.distinctVertices.length ≤ (encHomVCIn p).length := by
    have h1 := Cslib.Complexity.Graph.length_distinctVertices_le p.2
    simp only [encHomVCIn, length_encPair]
    omega
  have henc_n1_le (p : HomVCIn) : (encNat (p.2.distinctVertices.length + 1)).length ≤
      (encHomVCIn p).length + 1 := by
    have h1 := hn_le p
    have h2 : (encNat (p.2.distinctVertices.length + 1)).length ≤
        p.2.distinctVertices.length + 1 := by
      simpa [encNat_apply, Nat.size_eq_bits_len] using
        Nat.size_le_self (p.2.distinctVertices.length + 1)
    omega
  let L (p : HomVCIn) : ℕ := (encHomVCIn p).length
  let B (p : HomVCIn) : ℕ := 2 * L p + 1 + (2 * L p * (L p + 2) + 2)
  have hB (p : HomVCIn) (j : ℕ) (hj : j ≤ p.2.distinctVertices.length ^ p.1.2.length) :
      (encPair encHomVCIn encNat (IndexFold.run body j (p, 0)).2).length ≤ B p := by
    rw [length_encPair, hrun_fst]
    have hacc_le : (IndexFold.run body j (p, 0)).2.2 ≤
        (p.2.distinctVertices.length + 1) ^ (p.1.2.length + p.1.1.1) := by
      calc (IndexFold.run body j (p, 0)).2.2
          ≤ j * (p.2.distinctVertices.length + 1) ^ p.1.1.1 := hrun_snd_le p j
        _ ≤ p.2.distinctVertices.length ^ p.1.2.length *
              (p.2.distinctVertices.length + 1) ^ p.1.1.1 :=
            Nat.mul_le_mul_right _ hj
        _ ≤ (p.2.distinctVertices.length + 1) ^ p.1.2.length *
              (p.2.distinctVertices.length + 1) ^ p.1.1.1 :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
        _ = (p.2.distinctVertices.length + 1) ^ (p.1.2.length + p.1.1.1) := (pow_add _ _ _).symm
    have hlen_acc : (encNat (IndexFold.run body j (p, 0)).2.2).length ≤
        (p.1.2.length + p.1.1.1) * ((encNat (p.2.distinctVertices.length + 1)).length + 1) + 1 :=
      (length_encNat_mono hacc_le).trans (hlen_pow _ _)
    have h1 : p.1.2.length + p.1.1.1 ≤ 2 * L p := by
      have := hc_le p; have := hm_le p; dsimp only [L]; omega
    have h2 : (encNat (p.2.distinctVertices.length + 1)).length + 1 ≤ L p + 2 := by
      have := henc_n1_le p; dsimp only [L]; omega
    have h3 : (p.1.2.length + p.1.1.1) * ((encNat (p.2.distinctVertices.length + 1)).length + 1) ≤
        2 * L p * (L p + 2) := Nat.mul_le_mul h1 h2
    have hL : (encHomVCIn p).length = L p := rfl
    dsimp only [B]
    rw [hL]
    omega
  have hcnt_len (p : HomVCIn) :
      (encNat (p.2.distinctVertices.length ^ p.1.2.length)).length ≤ L p * (L p + 2) + 1 := by
    have h1 := hlen_pow p.2.distinctVertices.length p.1.2.length
    have h2 : (encNat p.2.distinctVertices.length).length + 1 ≤ L p + 2 := by
      have := length_encNat_mono (Nat.le_add_right p.2.distinctVertices.length 1)
      have := henc_n1_le p
      dsimp only [L]; omega
    have h3 : p.1.2.length * ((encNat p.2.distinctVertices.length).length + 1) ≤
        L p * (L p + 2) := Nat.mul_le_mul (hc_le p) h2
    omega
  let StBound (p : HomVCIn) : ℕ := 2 * (L p * (L p + 2) + 1) + 1 + B p
  have hfull_len (p : HomVCIn) (j : ℕ) (hj : j ≤ p.2.distinctVertices.length ^ p.1.2.length) :
      (encPair encNat (encPair encHomVCIn encNat) (IndexFold.run body j (p, 0))).length ≤
        StBound p := by
    have h1 := IndexFold.length_run_le body (p, 0) hj (hB p j hj)
    have h2 := hcnt_len p
    dsimp only [StBound]
    omega
  have hfold := IndexFold.computableInO cn ci cb
    (fun p => pb (StBound p)) (fun p => pb (StBound p)) B
    (fun p j hj => (hpb_le _).1.trans (hpb_mono (hfull_len p j hj)))
    (fun p j hj => (hpb_le _).2.trans (hpb_mono (hfull_len p j hj)))
    hB
  have hfold_val := (ComputableInO.snd encHomVCIn encNat).comp_linear
    ((ComputableInO.snd encNat (encPair encHomVCIn encNat)).comp_linear hfold)
  have hfold_eq (p : HomVCIn) :
      ((IndexFold.run body (p.2.distinctVertices.length ^ p.1.2.length) (p, 0)).2).2 =
        (IndexFold.run
          (fun q : ℕ × ℕ => q.2 + homCountVCTerm p.1.1.1 p.1.1.2 p.1.2 p.2 q.1)
          (p.2.distinctVertices.length ^ p.1.2.length) 0).2 := by
    suffices h : ∀ j,
        (IndexFold.run body j (p, 0)).2.2 =
          (IndexFold.run
            (fun q : ℕ × ℕ => q.2 + homCountVCTerm p.1.1.1 p.1.1.2 p.1.2 p.2 q.1) j 0).2 from
      h _
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [IndexFold.run_succ, IndexFold.step, IndexFold.run_index, body, hrun_fst, ih]
  have hpoly_all : PolyBounded L (fun p =>
      pn (L p) + (L p + pi (L p)) +
      (2 * (L p * (L p + 2) + 1) + 1 + B p +
        (L p * (L p + 2) + 2) ^ 2 + pb (StBound p)) +
      (2 * (L p * (L p + 2) + 1) + 1 + B p) +
      (L p * (L p + 2) + 2) ^ 2 + 1) := by
    have hL2 : PolyBounded L (fun p => L p * (L p + 2)) :=
      PolyBounded.self.mul (PolyBounded.self.add (.const 2))
    have h2L2 : PolyBounded L (fun p => 2 * L p * (L p + 2)) :=
      ((PolyBounded.const 2).mul PolyBounded.self).mul (PolyBounded.self.add (.const 2))
    have hB_poly : PolyBounded L B :=
      (((PolyBounded.const 2).mul PolyBounded.self).add (.const 1)).add
        (h2L2.add (.const 2))
    have hq1 : PolyBounded L (fun p => 2 * (L p * (L p + 2) + 1) + 1) :=
      ((PolyBounded.const 2).mul (hL2.add (.const 1))).add (.const 1)
    have hSt_poly : PolyBounded L StBound := hq1.add hB_poly
    have hpn' : PolyBounded L (fun p => pn (L p)) := PolyBounded.of_polynomiallyBounded _ hpn_poly
    have hpi' : PolyBounded L (fun p => pi (L p)) := PolyBounded.of_polynomiallyBounded _ hpi_poly
    have hpb' : PolyBounded L (fun p => pb (StBound p)) :=
      (PolyBounded.of_polynomiallyBounded _ hpb_poly).comp hSt_poly
    have hq2 : PolyBounded L (fun p => (L p * (L p + 2) + 2) ^ 2) :=
      (hL2.add (.const 2)).pow 2
    exact (((((hpn'.add (PolyBounded.self.add hpi')).add
      (((hq1.add hB_poly).add hq2).add hpb')).add
      (hq1.add hB_poly)).add hq2).add (.const 1))
  obtain ⟨cAll, dAll, hAll⟩ := hpoly_all.exists_le
  have hm0_pt : ComputableInPolyTime (fun p : HomVCIn => decide (p.1.1.1 = 0))
      encHomVCIn encBool :=
    (show ComputableInPolyTime (fun n : ℕ => decide (n = 0)) encUnary encBool by fun_prop).comp
      ((ComputableInPolyTime.fst _ _).comp
        ((ComputableInPolyTime.fst _ _).comp
          ((ComputableInPolyTime.fst _ _).comp encHomVCIn_toProd_polyTime)))
  have hn0_pt : ComputableInPolyTime
      (fun p : HomVCIn => decide (p.2.distinctVertices.length = 0)) encHomVCIn encBool :=
    (show ComputableInPolyTime (fun n : ℕ => decide (n = 0)) encUnary encBool by fun_prop).comp
      ((ComputableInPolyTime.length_list encNat).comp
        (Cslib.Complexity.Graph.computableInPolyTime_distinctVertices.comp
          ((ComputableInPolyTime.snd _ _).comp encHomVCIn_toProd_polyTime)))
  obtain ⟨dm, em, hdm⟩ := hm0_pt.exists_degree
  obtain ⟨dn, en, hdn⟩ := hn0_pt.exists_degree
  let dVC : ℕ := max 1 (max dAll (max (max dm em) (max dn en)))
  have hdAll_le : dAll ≤ dVC := (le_max_left _ _).trans (le_max_right _ _)
  have hfold_mono : ComputableInO
      (fun p : HomVCIn =>
        ((IndexFold.run body (p.2.distinctVertices.length ^ p.1.2.length) (p, 0)).2).2)
      encHomVCIn encNat
      (fun p => (p.2.distinctVertices.length + 1) ^ p.1.2.length * (L p + 1) ^ dVC)
      (fun p => (L p + 1) ^ dVC) := by
    refine hfold_val.mono (4 * cAll + 8) (fun p => ?_) (fun p => ?_)
    · have h1 := hAll p
      have hcnt1 : p.2.distinctVertices.length ^ p.1.2.length + 1 ≤
          2 * (p.2.distinctVertices.length + 1) ^ p.1.2.length := by
        have hpos : 1 ≤ (p.2.distinctVertices.length + 1) ^ p.1.2.length :=
          Nat.one_le_pow _ _ (Nat.succ_pos _)
        have hle : p.2.distinctVertices.length ^ p.1.2.length ≤
            (p.2.distinctVertices.length + 1) ^ p.1.2.length :=
          Nat.pow_le_pow_left (Nat.le_succ _) _
        omega
      have hpow_le : (L p + 1) ^ dAll ≤ (L p + 1) ^ dVC :=
        Nat.pow_le_pow_right (Nat.succ_pos _) hdAll_le
      have hcn : cn.time p ≤ pn (L p) := (hpn_le p).1
      have hci : ci.time p ≤ pi (L p) := (hpi_le p).1
      have hcl := hcnt_len p
      have hcl2 : ((encNat (p.2.distinctVertices.length ^ p.1.2.length)).length + 1) ^ 2 ≤
          (L p * (L p + 2) + 2) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h2 : cAll * (L p + 1) ^ dAll ≤ cAll * (L p + 1) ^ dVC :=
        Nat.mul_le_mul_left _ hpow_le
      have hinner :
          2 * (encNat (p.2.distinctVertices.length ^ p.1.2.length)).length + 1 + B p +
            ((encNat (p.2.distinctVertices.length ^ p.1.2.length)).length + 1) ^ 2 +
            pb (StBound p) +
          (2 * (encNat (p.2.distinctVertices.length ^ p.1.2.length)).length + 1 + B p) +
          ((encNat (p.2.distinctVertices.length ^ p.1.2.length)).length + 1) ^ 2 ≤
          cAll * (L p + 1) ^ dVC := by omega
      have hpre : cn.time p + (L p + ci.time p) ≤ cAll * (L p + 1) ^ dVC := by omega
      have hpos_c : 1 ≤ (p.2.distinctVertices.length + 1) ^ p.1.2.length :=
        Nat.one_le_pow _ _ (Nat.succ_pos _)
      have hmul : (p.2.distinctVertices.length ^ p.1.2.length + 1) *
          (2 * (encNat (p.2.distinctVertices.length ^ p.1.2.length)).length + 1 + B p +
            ((encNat (p.2.distinctVertices.length ^ p.1.2.length)).length + 1) ^ 2 +
            pb (StBound p) +
          (2 * (encNat (p.2.distinctVertices.length ^ p.1.2.length)).length + 1 + B p) +
          ((encNat (p.2.distinctVertices.length ^ p.1.2.length)).length + 1) ^ 2) ≤
          2 * cAll * ((p.2.distinctVertices.length + 1) ^ p.1.2.length * (L p + 1) ^ dVC) := by
        calc _ ≤ (2 * (p.2.distinctVertices.length + 1) ^ p.1.2.length) *
              (cAll * (L p + 1) ^ dVC) := Nat.mul_le_mul hcnt1 hinner
          _ = 2 * cAll * ((p.2.distinctVertices.length + 1) ^ p.1.2.length * (L p + 1) ^ dVC) := by
            ring
      have hpre2 : cAll * (L p + 1) ^ dVC ≤
          cAll * ((p.2.distinctVertices.length + 1) ^ p.1.2.length * (L p + 1) ^ dVC) := by
        calc cAll * (L p + 1) ^ dVC = cAll * (1 * (L p + 1) ^ dVC) := by ring
          _ ≤ cAll * ((p.2.distinctVertices.length + 1) ^ p.1.2.length * (L p + 1) ^ dVC) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hpos_c)
      nlinarith
    · have h1 := hAll p
      have hpow_le : (L p + 1) ^ dAll ≤ (L p + 1) ^ dVC :=
        Nat.pow_le_pow_right (Nat.succ_pos _) hdAll_le
      have hcn : cn.space p ≤ pn (L p) := (hpn_le p).2
      have hci : ci.space p ≤ pi (L p) := (hpi_le p).2
      have hcl := hcnt_len p
      have hcl1 : (encNat (p.2.distinctVertices.length ^ p.1.2.length)).length + 1 ≤
          (L p * (L p + 2) + 2) ^ 2 := by
        have hle : L p * (L p + 2) + 2 ≤ (L p * (L p + 2) + 2) ^ 2 :=
          Nat.le_self_pow two_ne_zero _
        omega
      have h2 : cAll * (L p + 1) ^ dAll ≤ cAll * (L p + 1) ^ dVC :=
        Nat.mul_le_mul_left _ hpow_le
      nlinarith
  have hite_n := hdn.inO.ite (ComputableInO.const (encIn := encHomVCIn) (encMid := encNat) 0)
    hfold_mono
  have hite_m := hdm.inO.ite (ComputableInO.const (encIn := encHomVCIn) (encMid := encNat) 1)
    hite_n
  refine ⟨dVC, (hite_m.mono 6 (fun p => ?_) (fun p => ?_)).of_enc_eq fun p => ?_⟩
  · have hpos_c : 1 ≤ (p.2.distinctVertices.length + 1) ^ p.1.2.length :=
      Nat.one_le_pow _ _ (Nat.succ_pos _)
    have hdm_le : (L p + 1) ^ dm ≤ (L p + 1) ^ dVC :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [dVC]; omega)
    have hdn_le : (L p + 1) ^ dn ≤ (L p + 1) ^ dVC :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [dVC]; omega)
    have hL_le : L p ≤ (L p + 1) ^ dVC :=
      (Nat.le_succ (L p)).trans (Nat.le_self_pow (by dsimp [dVC]; omega : dVC ≠ 0) _)
    split_ifs <;> dsimp only [L] at * <;> nlinarith
  · have hdm_le : (L p + 1) ^ dm ≤ (L p + 1) ^ dVC :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [dVC]; omega)
    have hdn_le : (L p + 1) ^ dn ≤ (L p + 1) ^ dVC :=
      Nat.pow_le_pow_right (Nat.succ_pos _) (by dsimp [dVC]; omega)
    have hL_le : L p ≤ (L p + 1) ^ dVC :=
      (Nat.le_succ (L p)).trans (Nat.le_self_pow (by dsimp [dVC]; omega : dVC ≠ 0) _)
    split_ifs <;> dsimp only [L] at * <;> nlinarith
  · simp only [homCountVC]
    by_cases hm : p.1.1.1 = 0
    · simp [hm]
    · simp only [hm, decide_false, Bool.false_eq_true, ↓reduceIte]
      by_cases hn : p.2.distinctVertices.length = 0
      · simp [hn]
      · simp only [hn, decide_false, Bool.false_eq_true, ↓reduceIte]
        rw [hfold_eq p]

/-- Linear-time identity conversion into the opaque `encHomVCIn` encoding. -/
theorem computableInO_toHomVCIn :
    ComputableInO (fun x : HomVCIn => x)
      (encPair (encPair (encPair encUnary (encList (encPair encUnary encUnary)))
        (encList encUnary)) encGraph)
      encHomVCIn
      (fun x => (encHomVCIn x).length) (fun x => (encHomVCIn x).length) :=
  ComputableInO.id' (encMid := encHomVCIn)

/-- Elementary upper bound on `homCountVC`: at most `(n + 1)^{|C| + m}`. -/
theorem homCountVC_le (m : ℕ) (es : List (ℕ × ℕ)) (C : List ℕ) (G : Cslib.Complexity.Graph) :
    homCountVC m es C G ≤ (G.distinctVertices.length + 1) ^ (C.length + m) := by
  unfold homCountVC
  split_ifs
  · exact Nat.one_le_pow _ _ (Nat.succ_pos _)
  · exact Nat.zero_le _
  · rw [IndexFold.run_accumulator]
    have hfold_le : ∀ N, (List.range N).foldl
        (fun acc i => acc + homCountVCTerm m es C G i) 0 ≤
          N * (G.distinctVertices.length + 1) ^ m := by
      intro N
      induction N with
      | zero => simp
      | succ N ih =>
        rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        have ht : homCountVCTerm m es C G N ≤ (G.distinctVertices.length + 1) ^ m := by
          unfold homCountVCTerm; dsimp only; split_ifs
          · have hfp : ∀ r, (List.range r).foldl (fun acc w => acc * if w ∈ C then 1 else
                extCount es C G (decodeAssign G.distinctVertices C.length N) w) 1 ≤
                (G.distinctVertices.length + 1) ^ r := by
              intro r
              induction r with
              | zero => simp
              | succ r ihr =>
                rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, pow_succ]
                refine Nat.mul_le_mul ihr ?_
                split_ifs
                · omega
                · unfold extCount
                  have := List.length_filter_le (l := G.distinctVertices)
                    (p := fun x => (List.range C.length).all fun i =>
                      !memEdgeListU es r (C.getD i 0) ||
                        G.adjBool x ((decodeAssign G.distinctVertices C.length N).getD i 0))
                  omega
            exact hfp m
          · exact Nat.zero_le _
        have hm : (N + 1) * (G.distinctVertices.length + 1) ^ m =
            N * (G.distinctVertices.length + 1) ^ m + (G.distinctVertices.length + 1) ^ m := by ring
        omega
    calc _ ≤ G.distinctVertices.length ^ C.length * (G.distinctVertices.length + 1) ^ m :=
          hfold_le _
      _ ≤ (G.distinctVertices.length + 1) ^ C.length * (G.distinctVertices.length + 1) ^ m :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
      _ = _ := (pow_add _ _ _).symm

end HomCountVC

end Papers.arxiv_2407_07051
