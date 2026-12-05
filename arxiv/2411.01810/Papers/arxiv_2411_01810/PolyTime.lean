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

public import Papers.arxiv_2411_01810.StepPolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Rat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Option
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Iteration
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length

/-!
# Multi-Tape Turing-Machine Polynomial-Time Certificates and Headline Theorems (`arxiv-2411.01810`)

This module certifies that for every fixed number of agents `n > 0`, both Algorithm 1
(`mainAlgorithmList n`) and the full Section 2.2 + Algorithm 1 solver (`generalAlgorithmList n`)
are computable in polynomial time on multi-tape Turing machines
(`Turing.MultiTapeTM.ComputableInPolyTime`), using the per-iteration certificates from
`StepPolyTime.lean`, the additive per-iteration rational bit-length bounds from
`BitComplexity.lean`, and the exact state correspondence from `ListCorrectness.lean` and
`GeneralList.lean`.

## Main results

* `Papers.«arxiv-2411.01810».mainAlgorithmList_polyTime`: multi-tape Turing-machine
  polynomial-time certificate for Algorithm 1 at every fixed `n`.
* `Papers.«arxiv-2411.01810».generalAlgorithmList_polyTime`: multi-tape Turing-machine
  polynomial-time certificate for the general solver (Section 2.2 + Algorithm 1) at every fixed `n`.
* `Papers.«arxiv-2411.01810».thm_termination_polyTime` (**Theorem 4.5**): polynomial-time
  computability and exact Algorithm 1 correctness + iteration bound on valid Hall instances.
* `Papers.«arxiv-2411.01810».thm_main` (**Theorem 1.1**): for every fixed `n > 0`, there is a
  polynomial-time algorithm computing a complete `EF1` and `fPO` allocation for every nonnegative
  `n × m` rational valuation matrix.
* `Papers.«arxiv-2411.01810».thm_nash` (**Theorem 1.2**): for every fixed `n > 0`, there is a
  polynomial-time algorithm computing a complete `EF1`, `fPO`, and `e^{1/e}`-NSW-approximate
  allocation for every nonnegative `n × m` rational valuation matrix.
* `Papers.«arxiv-2411.01810».example23_joint_witness`: concrete joint-hypothesis non-vacuity
  witness on the 3-agent, 5-good Example 2.3 instance (`main.tex:282-308`).
-/

public section

namespace Papers.arxiv_2411_01810

open Cslib.GameTheory.FairDivision.Indivisible
open Turing.MultiTapeTM
open Turing.MultiTapeTM.ComputableInPolyTime

attribute [local irreducible] encRat encUnary encBool

attribute [local fun_prop] listGetD_unary' listGetD_rat' optionSome_rat'
  optionGetD_rat' optionGetD_unary' unary_sub' unary_min'
  matNumGoods_polyTime matNumGoods_polyTime' matGet_polyTime
  ratListSum_polyTime ratListSum_polyTime' optMin_polyTime optMin_polyTime'
  optMax_polyTime optMax_polyTime' optMinFold_polyTime optMinFold_polyTime'
  optMaxFold_polyTime optMaxFold_polyTime'
  isValidMatrixB_polyTime isValidPrefixHallB_polyTime isValidHallMatrixB_polyTime

/-! ### Polynomial-time certificates for `mainAlgorithmList` and `generalAlgorithmList` -/

section MainAndGeneralPolyTime

private theorem stageBitBound_mono (k : ℕ) {m₁ m₂ L₁ L₂ : ℕ} (hm : m₁ ≤ m₂) (hL : L₁ ≤ L₂) :
    stageBitBound k m₁ L₁ ≤ stageBitBound k m₂ L₂ := by
  induction k with
  | zero => exact le_rfl
  | succ k ih =>
    rw [stageBitBound_succ, stageBitBound_succ, fuelUpper_eq_mul_pow, fuelUpper_eq_mul_pow,
      priceBitStep_eq, priceBitStep_eq]
    simp only [Nat.add_sub_cancel]
    have hpow : (m₁ + (k + 1)) ^ (k + 1) ≤ (m₂ + (k + 1)) ^ (k + 1) :=
      Nat.pow_le_pow_left (by omega) _
    have hfuel : k * (m₁ + (k + 1)) ^ (k + 1) ≤ k * (m₂ + (k + 1)) ^ (k + 1) :=
      Nat.mul_le_mul_left k hpow
    have hstep : (9 * (k + 1) + 9 * m₁ + 20) * (L₁ + 1) + 50 ≤
        (9 * (k + 1) + 9 * m₂ + 20) * (L₂ + 1) + 50 :=
      Nat.add_le_add_right (Nat.mul_le_mul (by omega) (by omega)) 50
    have hprod := Nat.mul_le_mul hfuel hstep
    omega

private theorem polyBounded_stageBitBound (k : ℕ) :
    PolyBounded (fun mat : List (List ℚ) => (encMat mat).length)
      (fun mat => stageBitBound k (encMat mat).length ((encMat mat).length + 6)) := by
  induction k with
  | zero => exact .const 6
  | succ k ih =>
    have h1 : PolyBounded (fun mat : List (List ℚ) => (encMat mat).length)
        (fun mat => stageBitBound k (encMat mat).length ((encMat mat).length + 6) +
          3 * ((encMat mat).length + 6) + 4 * (encMat mat).length + 20) :=
      ((ih.add ((PolyBounded.const 3).mul (PolyBounded.self.add (.const 6)))).add
        ((PolyBounded.const 4).mul PolyBounded.self)).add (.const 20)
    have hpow : ∀ d : ℕ, PolyBounded (fun mat : List (List ℚ) => (encMat mat).length)
        (fun mat => ((encMat mat).length + (k + 1)) ^ d) := by
      intro d
      induction d with
      | zero => exact .const 1
      | succ d ihd =>
        simpa only [pow_succ] using ihd.mul (PolyBounded.self.add (.const (k + 1)))
    have hfuel : PolyBounded (fun mat : List (List ℚ) => (encMat mat).length)
        (fun mat => fuelUpper (k + 1) (encMat mat).length) := by
      simpa only [fuelUpper_eq_mul_pow, Nat.add_sub_cancel] using
        (PolyBounded.const k).mul (hpow (k + 1))
    have hstep : PolyBounded (fun mat : List (List ℚ) => (encMat mat).length)
        (fun mat => priceBitStep (k + 1) (encMat mat).length ((encMat mat).length + 6)) := by
      have hlin : PolyBounded (fun mat : List (List ℚ) => (encMat mat).length)
          (fun mat => 9 * (k + 1) + 9 * (encMat mat).length + 20) :=
        ((PolyBounded.const (9 * (k + 1))).add
          ((PolyBounded.const 9).mul PolyBounded.self)).add (.const 20)
      exact (hlin.mul ((PolyBounded.self.add (.const 6)).add (.const 1))).add (.const 50)
    exact h1.add (hfuel.mul hstep)

private theorem matNumGoods_le_encMat (mat : List (List ℚ)) :
    matNumGoods mat ≤ (encMat mat).length := by
  cases mat with
  | nil => simp [matNumGoods_nil]
  | cons r rs =>
    have h1 : r.length ≤ (encList encRat r).length := length_le_encList encRat r
    have h2 : (encList encRat r).length ≤ (encMat (r :: rs)).length :=
      elem_enc_le_encList (encList encRat) List.mem_cons_self
    exact h1.trans h2

private theorem encState_length_of_stateRel {k m : ℕ} {A : BundleAllocation k m} {p : Fin m → ℚ}
    {st : List ℕ × List ℚ} (hrel : StateRel A p st) {B : ℕ}
    (hB : ∀ g : Fin m, (encRat (p g)).length ≤ B) :
    (encState st).length ≤ 2 * (m * (2 * k + 1)) + m * (2 * B + 1) + 2 := by
  have h1 : (encList encUnary st.1).length ≤ m * (2 * k + 1) := by
    rw [← hrel.owner_len]
    exact length_encList_bound encUnary st.1 fun x hx => by
      simpa [encUnary_apply] using hrel.owner_le hx
  have h2 : (encList encRat st.2).length ≤ m * (2 * B + 1) := by
    rw [← hrel.price_len]
    refine length_encList_bound encRat st.2 fun q hq => ?_
    obtain ⟨g, hg, rfl⟩ := List.getElem_of_mem hq
    have hgm : g < m := hrel.price_len ▸ hg
    have hget : st.2.getD g 0 = st.2[g] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hg]
    rw [← hget, hrel.price_spec ⟨g, hgm⟩]
    exact hB ⟨g, hgm⟩
  rw [length_encState]
  omega

private theorem addAgentOwnerList_polyTime (k : ℕ) :
    ComputableInPolyTime (fun p : List (List ℚ) × List ℕ => addAgentOwnerList k p.1 p.2)
      (encPair encMat (encList encUnary)) (encList encUnary) := by
  simp only [addAgentOwnerList_eq_map]
  fun_prop

private theorem initPriceForNewList_polyTime (k : ℕ) :
    ComputableInPolyTime (fun p : StepIn => initPriceForNewList k p.1 p.2.1 p.2.2)
      encStepIn (encList encRat) := by
  simp only [initPriceForNewList_eq_map]
  have hminP : ComputableInPolyTime
      (fun p : StepIn => (optMinFold ((List.range (matNumGoods p.1)).map fun g =>
        if decide (p.2.1.getD g k < k) then some (p.2.2.getD g 0) else none)).getD 1)
      encStepIn encRat := by fun_prop
  have hmaxV : ComputableInPolyTime
      (fun p : StepIn => (optMaxFold ((List.range (matNumGoods p.1)).map fun g =>
        some (matGet p.1 k g))).getD 1)
      encStepIn encRat := by fun_prop
  have hm_rat : ComputableInPolyTime (fun p : StepIn => ((matNumGoods p.1 : ℕ) : ℚ))
      encStepIn encRat :=
    rat_natCast.comp (unary_to_binary.comp (matNumGoods_polyTime.comp (fst encMat encState)))
  refine mapWithInput (by fun_prop) ?_
  have hcond : ComputableInPolyTime
      (fun w : StepIn × ℕ =>
        !decide (w.1.2.1.getD w.2 k < k) && decide (0 < matGet w.1.1 k w.2))
      (encPair encStepIn encUnary) encBool := by fun_prop
  have hthen : ComputableInPolyTime
      (fun w : StepIn × ℕ =>
        matGet w.1.1 k w.2 *
          ((optMinFold ((List.range (matNumGoods w.1.1)).map fun g =>
            if decide (w.1.2.1.getD g k < k) then some (w.1.2.2.getD g 0) else none)).getD 1) /
          (((matNumGoods w.1.1 : ℕ) : ℚ) *
            ((optMaxFold ((List.range (matNumGoods w.1.1)).map fun g =>
              some (matGet w.1.1 k g))).getD 1)))
      (encPair encStepIn encUnary) encRat :=
    rat_div' (rat_mul' (by fun_prop) (hminP.comp (fst _ _)))
      (rat_mul' (hm_rat.comp (fst _ _)) (hmaxV.comp (fst _ _)))
  exact ite' hcond hthen (by fun_prop)

private theorem isValidPrefixHallB_take_eq {k j : ℕ} (hjk : j ≤ k) {mat : List (List ℚ)}
    (h : isValidPrefixHallB k mat = true) :
    isValidPrefixHallB j mat = true ∧ isValidPrefixHallB j (mat.take k) = true := by
  have hm_take : k = 0 ∨ matNumGoods (mat.take k) = matNumGoods mat := by
    cases k with
    | zero => exact Or.inl rfl
    | succ k' =>
      right
      cases mat with
      | nil => rfl
      | cons r rs => simp [matNumGoods_cons]
  have hsub_range : ∀ S ∈ (List.range j).sublists, S ∈ (List.range k).sublists := fun S hS =>
    List.mem_sublists.2 ((List.mem_sublists.1 hS).trans (List.range_sublist.2 hjk))
  simp only [isValidPrefixHallB_eq_and, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    beq_iff_eq] at h ⊢
  refine ⟨⟨⟨by omega, h.1.2⟩, fun S hS => h.2 S (hsub_range S hS)⟩, ?_⟩
  rcases hm_take with rfl | hmt
  · have hj0 : j = 0 := by omega
    subst hj0
    simp
  · rw [hmt]
    refine ⟨⟨by simp; omega, fun row hrow => h.1.2 row (List.mem_of_mem_take hrow)⟩,
      fun S hS => ?_⟩
    have hhallS := h.2 S (hsub_range S hS)
    have hcongr : ((List.range (matNumGoods mat)).countP fun g =>
        S.any fun i => decide (0 < matGet (mat.take k) i g)) =
        ((List.range (matNumGoods mat)).countP fun g =>
          S.any fun i => decide (0 < matGet mat i g)) := by
      refine List.countP_congr fun g _ => ?_
      simp only [List.any_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨i, hiS, hpos⟩
        have hik : i < k := List.mem_range.1 ((List.mem_sublists.1 (hsub_range S hS)).subset hiS)
        have hget : matGet (mat.take k) i g = matGet mat i g := by
          simp [matGet_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hik]
        exact ⟨i, hiS, hget ▸ hpos⟩
      · rintro ⟨i, hiS, hpos⟩
        have hik : i < k := List.mem_range.1 ((List.mem_sublists.1 (hsub_range S hS)).subset hiS)
        have hget : matGet (mat.take k) i g = matGet mat i g := by
          simp [matGet_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hik]
        exact ⟨i, hiS, hget.symm ▸ hpos⟩
    rwa [hcongr]

private theorem list_any_congr_mem {α : Type*} {l : List α} {p q : α → Bool}
    (h : ∀ x ∈ l, p x = q x) : l.any p = l.any q :=
  Bool.eq_iff_iff.2 <| by
    simp only [List.any_eq_true]
    exact ⟨fun ⟨x, hx, hp⟩ => ⟨x, hx, h x hx ▸ hp⟩, fun ⟨x, hx, hq⟩ => ⟨x, hx, (h x hx).symm ▸ hq⟩⟩

private theorem mainAlgorithmListAux_take_eq {k : ℕ} (hk : 0 < k) {mat : List (List ℚ)}
    (h : isValidPrefixHallB k mat = true) :
    ∀ j ≤ k, mainAlgorithmListAux j mat = mainAlgorithmListAux j (mat.take k) := by
  have hm_take : matNumGoods (mat.take k) = matNumGoods mat := by
    cases k with
    | zero => omega
    | succ k' =>
      cases mat with
      | nil => rfl
      | cons r rs => simp [matNumGoods_cons]
  have hget_eq : ∀ i < k, ∀ g, matGet (mat.take k) i g = matGet mat i g := fun i hi g => by
    simp [matGet_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt hi]
  -- Congruence for `findSolutionStepList j` when `j ≤ k` and `mat` agrees on rows `< k`.
  have hstep_eq : ∀ j ≤ k, ∀ st : List ℕ × List ℚ,
      findSolutionStepList j mat st = findSolutionStepList j (mat.take k) st := by
    intro j hj st
    have hmbb : ∀ (owner : List ℕ) (prices : List ℚ) (i : ℕ), i < j →
        mbbRatioList j (matNumGoods mat) mat owner prices i =
          mbbRatioList j (matNumGoods mat) (mat.take k) owner prices i :=
        fun owner prices i hi => by
      rw [mbbRatioList_eq_getD, mbbRatioList_eq_getD]
      congr 2
      refine List.map_congr_left fun g _ => ?_
      rw [hget_eq i (by omega) g]
    have hinMbb : ∀ (owner : List ℕ) (prices : List ℚ) (i g : ℕ), i < j →
        inMbbSetList j (matNumGoods mat) mat owner prices i g =
          inMbbSetList j (matNumGoods mat) (mat.take k) owner prices i g := fun o pr i g hi => by
      rw [inMbbSetList_eq_and, inMbbSetList_eq_and]
      rw [hget_eq i (by omega) g, hmbb o pr i hi]
    have haug : ∀ (owner : List ℕ) (prices : List ℚ) (u v : ℕ), u < j →
        augStepList j (matNumGoods mat) mat owner prices u v =
          augStepList j (matNumGoods mat) (mat.take k) owner prices u v := fun o pr u v hu => by
      rw [augStepList_eq_any, augStepList_eq_any]
      refine list_any_congr_mem fun g _ => ?_
      rw [hinMbb o pr u g hu]
    have hdist_step : ∀ (owner : List ℕ) (prices : List ℚ) (d : List ℕ),
        augDistStepList j (matNumGoods mat) mat owner prices d =
          augDistStepList j (matNumGoods mat) (mat.take k) owner prices d := fun o pr d => by
      rw [augDistStepList_eq_map, augDistStepList_eq_map]
      refine List.map_congr_left fun v _ => ?_
      have hfl : ∀ (l : List ℕ) (acc : ℕ), (∀ u ∈ l, u < j) →
          l.foldl (fun a u => if augStepList j (matNumGoods mat) mat o pr u v then
            min a (min j (d.getD u j + 1)) else a) acc =
          l.foldl (fun a u => if augStepList j (matNumGoods mat) (mat.take k) o pr u v then
            min a (min j (d.getD u j + 1)) else a) acc := by
        intro l
        induction l with
        | nil => intro _ _; rfl
        | cons u us ih =>
          intro acc hlt
          simp only [List.foldl_cons, haug o pr u v (hlt u List.mem_cons_self)]
          exact ih _ fun x hx => hlt x (List.mem_cons_of_mem u hx)
      exact hfl (List.range j) _ fun u hu => List.mem_range.1 hu
    have hdist : ∀ (owner : List ℕ) (prices : List ℚ),
        augDistList j (matNumGoods mat) mat owner prices =
          augDistList j (matNumGoods mat) (mat.take k) owner prices := fun o pr => by
      rw [augDistList_eq_iterate, augDistList_eq_iterate]
      have hiter : ∀ t : ℕ,
          (augDistStepList j (matNumGoods mat) mat o pr)^[t]
            (augDistInitList j (matNumGoods mat) o pr) =
          (augDistStepList j (matNumGoods mat) (mat.take k) o pr)^[t]
            (augDistInitList j (matNumGoods mat) o pr) := fun t => by
        induction t with
        | zero => rfl
        | succ t ih =>
          rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hdist_step]
      exact hiter j
    have hrec : ∀ (o : List ℕ) (pr : List ℚ) (d : List ℕ) (fuel r t : ℕ),
        reconstructPathBounded j (matNumGoods mat) mat o pr d fuel r t =
          reconstructPathBounded j (matNumGoods mat) (mat.take k) o pr d fuel r t := by
      intro o pr d fuel
      induction fuel with
      | zero => intro _ _; rfl
      | succ fuel ih =>
        intro r t
        rw [reconstructPathBounded_succ, reconstructPathBounded_succ]
        split_ifs with h0
        · rfl
        · have hu : ((List.range j).find? fun u =>
              (d.getD u j == r - 1) && augStepList j (matNumGoods mat) mat o pr u t) =
              ((List.range j).find? fun u =>
                (d.getD u j == r - 1) && augStepList j (matNumGoods mat) (mat.take k) o pr u t) :=
            List.find?_congr fun u hu => by rw [haug o pr u t (List.mem_range.1 hu)]
          rw [hu]
          cases hfu : ((List.range j).find? fun u =>
              (d.getD u j == r - 1) &&
                augStepList j (matNumGoods mat) (mat.take k) o pr u t) with
          | none =>
            simp only [Option.getD_none]
            by_cases hj0 : 0 < j
            · have hg : ((List.range (matNumGoods mat)).find? fun g =>
                  inMbbSetList j (matNumGoods mat) mat o pr 0 g && (o.getD g j == t)) =
                  ((List.range (matNumGoods mat)).find? fun g =>
                    inMbbSetList j (matNumGoods mat) (mat.take k) o pr 0 g && (o.getD g j == t)) :=
                List.find?_congr fun g _ => by rw [hinMbb o pr 0 g hj0]
              rw [hg, ih]
            · have hjz : j = 0 := by omega
              subst hjz
              have hg0 : ∀ g, inMbbSetList 0 (matNumGoods mat) mat o pr 0 g =
                  inMbbSetList 0 (matNumGoods mat) (mat.take k) o pr 0 g := fun g => by
                simp [inMbbSetList_eq_and]
              have hg : ((List.range (matNumGoods mat)).find? fun g =>
                  inMbbSetList 0 (matNumGoods mat) mat o pr 0 g && (o.getD g 0 == t)) =
                  ((List.range (matNumGoods mat)).find? fun g =>
                    inMbbSetList 0 (matNumGoods mat) (mat.take k) o pr 0 g && (o.getD g 0 == t)) :=
                List.find?_congr fun g _ => by rw [hg0 g]
              rw [hg, ih]
          | some u =>
            have huj : u < j := List.mem_range.1 (List.mem_of_find?_eq_some hfu)
            simp only [Option.getD_some]
            have hg : ((List.range (matNumGoods mat)).find? fun g =>
                inMbbSetList j (matNumGoods mat) mat o pr u g && (o.getD g j == t)) =
                ((List.range (matNumGoods mat)).find? fun g =>
                  inMbbSetList j (matNumGoods mat) (mat.take k) o pr u g && (o.getD g j == t)) :=
              List.find?_congr fun g _ => by rw [hinMbb o pr u g huj]
            rw [hg, ih]
    have hreach : hasReachableViolatorList j (matNumGoods mat) mat st.1 st.2 =
        hasReachableViolatorList j (matNumGoods mat) (mat.take k) st.1 st.2 := by
      rw [hasReachableViolatorList_eq_any, hasReachableViolatorList_eq_any]; dsimp only; rw [hdist]
    rw [findSolutionStepList_eq_ite, findSolutionStepList_eq_ite]
    dsimp only
    rw [hm_take, hreach]
    split_ifs with h0 h1 h2
    · rfl
    · rfl
    · congr 1
      rw [transferStepList_eq_ite, transferStepList_eq_ite]
      dsimp only
      rw [hdist, hrec]
    · congr 1
      rw [priceIncreaseStepList_eq_map, priceIncreaseStepList_eq_map]
      dsimp only
      rw [hdist]
      have hb1 : beta1List j (matNumGoods mat) mat st.1 st.2
          (augDistList j (matNumGoods mat) (mat.take k) st.1 st.2) =
          beta1List j (matNumGoods mat) (mat.take k) st.1 st.2
            (augDistList j (matNumGoods mat) (mat.take k) st.1 st.2) := by
        rw [beta1List_eq_fold, beta1List_eq_fold]
        congr 1
        refine List.map_congr_left fun u hu => ?_
        have huj : u < j := List.mem_range.1 hu
        split_ifs with hlt
        · dsimp only
          congr 1
          refine List.map_congr_left fun g _ => ?_
          have hany : ((List.range j).any fun i =>
              decide ((augDistList j (matNumGoods mat) (mat.take k) st.1 st.2).getD i j < j) &&
                inMbbSetList j (matNumGoods mat) mat st.1 st.2 i g) =
              ((List.range j).any fun i =>
                decide ((augDistList j (matNumGoods mat) (mat.take k) st.1 st.2).getD i j < j) &&
                  inMbbSetList j (matNumGoods mat) (mat.take k) st.1 st.2 i g) :=
            list_any_congr_mem fun i hi => by rw [hinMbb st.1 st.2 i g (List.mem_range.1 hi)]
          simp only [hany, hget_eq u (by omega) g, hmbb st.1 st.2 u huj]
        · rfl
      rw [hb1]
      refine List.map_congr_left fun g _ => ?_
      have hany : ((List.range j).any fun i =>
          decide ((augDistList j (matNumGoods mat) (mat.take k) st.1 st.2).getD i j < j) &&
            inMbbSetList j (matNumGoods mat) mat st.1 st.2 i g) =
          ((List.range j).any fun i =>
            decide ((augDistList j (matNumGoods mat) (mat.take k) st.1 st.2).getD i j < j) &&
              inMbbSetList j (matNumGoods mat) (mat.take k) st.1 st.2 i g) :=
        list_any_congr_mem fun i hi => by rw [hinMbb st.1 st.2 i g (List.mem_range.1 hi)]
      simp only [hany]
  intro j
  induction j with
  | zero => intro _; simp [mainAlgorithmListAux_zero, hm_take]
  | succ j ih =>
    intro hjk
    rw [mainAlgorithmListAux_succ, mainAlgorithmListAux_succ]
    dsimp only
    rw [ih (by omega)]
    have hadd : addAgentOwnerList j mat (mainAlgorithmListAux j (mat.take k)).1 =
        addAgentOwnerList j (mat.take k) (mainAlgorithmListAux j (mat.take k)).1 := by
      rw [addAgentOwnerList_eq_map, addAgentOwnerList_eq_map, hm_take]
      refine List.map_congr_left fun g _ => ?_
      rw [hget_eq j (by omega) g]
    have hinit : initPriceForNewList j mat (mainAlgorithmListAux j (mat.take k)).1
          (mainAlgorithmListAux j (mat.take k)).2 =
        initPriceForNewList j (mat.take k) (mainAlgorithmListAux j (mat.take k)).1
          (mainAlgorithmListAux j (mat.take k)).2 := by
      rw [initPriceForNewList_eq_map, initPriceForNewList_eq_map]
      dsimp only
      rw [hm_take]
      have hmax : (List.range (matNumGoods mat)).map (fun g => some (matGet mat j g)) =
          (List.range (matNumGoods mat)).map (fun g => some (matGet (mat.take k) j g)) :=
        List.map_congr_left fun g _ => by rw [hget_eq j (by omega) g]
      rw [hmax]
      refine List.map_congr_left fun g _ => ?_
      rw [hget_eq j (by omega) g]
    rw [hadd, hinit]
    rw [findSolutionList_eq_iterate, findSolutionList_eq_iterate]
    have ⟨hp1, hp2⟩ := isValidPrefixHallB_take_eq hjk h
    rw [hp1, hp2, hm_take]
    set steps := fuelUpper (j + 1) (matNumGoods mat)
    have hiter : ∀ t : ℕ, ∀ st : List ℕ × List ℚ,
        (findSolutionStepList (j + 1) mat)^[t] st =
          (findSolutionStepList (j + 1) (mat.take k))^[t] st := fun t => by
      induction t with
      | zero => intro _; rfl
      | succ t iht =>
        intro st
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', iht, hstep_eq (j + 1) hjk]
    exact hiter steps _

private theorem stateRel_addAgentInit_list {k : ℕ} {mat : List (List ℚ)}
    (hmat : IsValidMatrix (k + 1) (matNumGoods mat) (mat.take (k + 1)))
    (hhall : SatisfiesHallCondition (matrixToValuation (mat.take (k + 1)) hmat))
    (hmt : matNumGoods (mat.take (k + 1)) = matNumGoods mat)
    (hrel_prev : StateRel
      (mainAlgorithmAux (matrixToValuation (mat.take (k + 1)) hmat) k (Nat.le_succ k)).1
      (mainAlgorithmAux (matrixToValuation (mat.take (k + 1)) hmat) k (Nat.le_succ k)).2
      (mainAlgorithmListAux k mat)) :
    let W := matrixToValuation (mat.take (k + 1)) hmat
    let prevM := mainAlgorithmAux W k (Nat.le_succ k)
    let prevL := mainAlgorithmListAux k mat
    StateRel (addAgentBundleSafe W (Nat.lt_succ_self k) prevM.1)
      (initPriceForNew W (Nat.lt_succ_self k) prevM.2)
      (addAgentOwnerList k mat prevL.1, initPriceForNewList k mat prevL.1 prevL.2) := by
  dsimp only
  set W := matrixToValuation (mat.take (k + 1)) hmat
  set prevM := mainAlgorithmAux W k (Nat.le_succ k)
  set prevL := mainAlgorithmListAux k mat
  obtain ⟨halloc_prev, _, _, _⟩ := mainAlgorithmAux_spec hhall k (Nat.le_succ k)
  have hget_eq : ∀ g, matGet (mat.take (k + 1)) k g = matGet mat k g := fun g => by
    simp [matGet_eq_getD, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt (Nat.lt_succ_self k)]
  have hinit_eq : (addAgentOwnerList k mat prevL.1, initPriceForNewList k mat prevL.1 prevL.2) =
      (addAgentOwnerList k (mat.take (k + 1)) prevL.1,
        initPriceForNewList k (mat.take (k + 1)) prevL.1 prevL.2) := by
    apply Prod.ext
    · rw [addAgentOwnerList_eq_map, addAgentOwnerList_eq_map, hmt]
      exact List.map_congr_left fun g _ => by rw [hget_eq g]
    · rw [initPriceForNewList_eq_map, initPriceForNewList_eq_map]
      dsimp only
      rw [hmt]
      have hmax : (List.range (matNumGoods mat)).map (fun g => some (matGet mat k g)) =
          (List.range (matNumGoods mat)).map
            (fun g => some (matGet (mat.take (k + 1)) k g)) :=
        List.map_congr_left fun g _ => by rw [hget_eq g]
      rw [hmax]
      exact List.map_congr_left fun g _ => by rw [hget_eq g]
  rw [hinit_eq]
  have hsafe : addAgentBundleSafe W (Nat.lt_succ_self k) prevM.1 =
      addAgentBundle W (Nat.lt_succ_self k) prevM.1 halloc_prev :=
    addAgentBundleSafe_of_eq W (Nat.lt_succ_self k) halloc_prev
  rw [hsafe]
  refine ⟨by simp [addAgentOwnerList_eq_map, hmt], by simp [initPriceForNewList_eq_map, hmt],
    fun i g => ?_, fun g hg => ?_, fun g => ?_⟩
  · rw [List.getD_eq_getElem?_getD]
    simp only [addAgentOwnerList_eq_map, hmt, List.getElem?_map,
      List.getElem?_range g.isLt, Option.map_some, Option.getD_some]
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · simp only [addAgentBundle_bundle, Fin.snoc_last, Fin.val_last,
        mem_newGoods_iff (Nat.lt_succ_self k)]
      by_cases hact : g ∈ activeGoods W (Nat.le_succ k)
      · have hlt : prevL.1.getD g.val k < k :=
          (hrel_prev.owner_lt_iff g).2 (halloc_prev.symm ▸ hact)
        simp only [hact, not_true_eq_false, false_and, hlt, decide_true, ↓reduceIte,
          false_iff]
        exact Nat.ne_of_lt hlt
      · have hnot : ¬ prevL.1.getD g.val k < k := fun hlt =>
          hact (halloc_prev ▸ (hrel_prev.owner_lt_iff g).1 hlt)
        simp only [hact, not_false_eq_true, true_and, hnot, decide_false,
          Bool.false_eq_true, ↓reduceIte]
        by_cases hpos : 0 < matGet (mat.take (k + 1)) k g.val
        · simp only [hpos, decide_true, ↓reduceIte, iff_true]; exact hpos
        · simp only [hpos, decide_false, Bool.false_eq_true, ↓reduceIte]
          exact ⟨fun h => (hpos h).elim, fun h => by omega⟩
    · simp only [addAgentBundle_bundle, Fin.snoc_castSucc, Fin.val_castSucc]
      by_cases hact : g ∈ activeGoods W (Nat.le_succ k)
      · have hlt : prevL.1.getD g.val k < k :=
          (hrel_prev.owner_lt_iff g).2 (halloc_prev.symm ▸ hact)
        simp only [hlt, decide_true, ↓reduceIte]
        exact hrel_prev.owner_spec i' g
      · have hnot : ¬ prevL.1.getD g.val k < k := fun hlt =>
          hact (halloc_prev ▸ (hrel_prev.owner_lt_iff g).1 hlt)
        have hg_not : g ∉ prevM.1.bundle i' := fun hmem =>
          hact (halloc_prev ▸ BundleAllocation.mem_allocatedGoods.2 ⟨i', hmem⟩)
        simp only [hg_not, false_iff, hnot, decide_false, Bool.false_eq_true, ↓reduceIte]
        split_ifs <;> omega
  · rw [allocatedGoods_addAgentBundle, activeGoods_succ W (Nat.lt_succ_self k),
      Finset.mem_union, not_or] at hg
    rw [List.getD_eq_getElem?_getD]
    simp only [addAgentOwnerList_eq_map, hmt, List.getElem?_map,
      List.getElem?_range g.isLt, Option.map_some, Option.getD_some]
    have hnot1 : ¬ prevL.1.getD g.val k < k := fun hlt =>
      hg.1 (halloc_prev ▸ (hrel_prev.owner_lt_iff g).1 hlt)
    have hnot2 : ¬ 0 < matGet (mat.take (k + 1)) k g.val := fun hpos =>
      hg.2 ((mem_newGoods_iff (Nat.lt_succ_self k)).2 ⟨hg.1, hpos⟩)
    simp only [hnot1, hnot2, decide_false, Bool.false_eq_true, ↓reduceIte]
  · rw [initPriceForNewList_eq_map, initPriceForNew_eq_ite]
    dsimp only
    rw [List.getD_eq_getElem?_getD]
    simp only [hmt, List.getElem?_map, List.getElem?_range g.isLt,
      Option.map_some, Option.getD_some]
    have hminP : (optMinFold ((List.range (matNumGoods mat)).map fun h =>
        if decide (prevL.1.getD h k < k) then some (prevL.2.getD h 0) else none)).getD 1 =
        if hne : (activeGoods W (Nat.le_succ k)).Nonempty then
          ((activeGoods W (Nat.le_succ k)).image prevM.2).min' (hne.image _)
        else 1 := by
      by_cases hne : (activeGoods W (Nat.le_succ k)).Nonempty
      · rw [dite_eq_left hne]
        set mn := ((activeGoods W (Nat.le_succ k)).image prevM.2).min' (hne.image _)
        have hfold : optMinFold ((List.range (matNumGoods mat)).map fun h =>
            if decide (prevL.1.getD h k < k) then some (prevL.2.getD h 0) else none) =
            some mn := by
          rw [optMinFold_eq_some_iff]
          obtain ⟨h₀, hh₀, hp₀⟩ := Finset.mem_image.1
            (Finset.min'_mem ((activeGoods W (Nat.le_succ k)).image prevM.2) (hne.image _))
          refine ⟨List.mem_map.2 ⟨h₀.val, List.mem_range.2 h₀.isLt, ?_⟩, ?_⟩
          · have hlt : prevL.1.getD h₀.val k < k :=
              (hrel_prev.owner_lt_iff h₀).2 (halloc_prev.symm ▸ hh₀)
            simp only [hlt, decide_true, ↓reduceIte, hrel_prev.price_spec h₀, hp₀]
            rfl
          · intro a ha
            obtain ⟨h, hh, hcond⟩ := List.mem_map.1 ha
            have hhm : h < matNumGoods mat := List.mem_range.1 hh
            split_ifs at hcond with hlt
            · have hh_act : (⟨h, hhm⟩ : Fin (matNumGoods mat)) ∈
                  activeGoods W (Nat.le_succ k) :=
                halloc_prev ▸ (hrel_prev.owner_lt_iff ⟨h, hhm⟩).1 (of_decide_eq_true hlt)
              have ha_eq : prevM.2 ⟨h, hhm⟩ = a := by
                have := Option.some.inj hcond
                rwa [hrel_prev.price_spec ⟨h, hhm⟩] at this
              rw [← ha_eq]
              exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hh_act)
        rw [hfold]; rfl
      · rw [dite_eq_right hne]
        have hnone : optMinFold ((List.range (matNumGoods mat)).map fun h =>
            if decide (prevL.1.getD h k < k) then some (prevL.2.getD h 0) else none) =
            none := by
          have hinf := optToWithTop_optMinFold_eq_finset_inf (List.range (matNumGoods mat))
            (fun h => if decide (prevL.1.getD h k < k) then some (prevL.2.getD h 0)
              else none)
          have htop : (List.range (matNumGoods mat)).toFinset.inf (fun h => optToWithTop
              (if decide (prevL.1.getD h k < k) then some (prevL.2.getD h 0) else none)) =
              ⊤ := by
            rw [Finset.inf_eq_top_iff]
            intro h hh
            have hhm : h < matNumGoods mat := List.mem_range.1 (List.mem_toFinset.1 hh)
            have hnot : ¬ prevL.1.getD h k < k := fun hlt =>
              hne ⟨⟨h, hhm⟩, halloc_prev ▸ (hrel_prev.owner_lt_iff ⟨h, hhm⟩).1 hlt⟩
            simp only [hnot, decide_false, Bool.false_eq_true, ↓reduceIte, optToWithTop_none]
          rw [htop] at hinf
          cases hres : optMinFold ((List.range (matNumGoods mat)).map fun h =>
              if decide (prevL.1.getD h k < k) then some (prevL.2.getD h 0) else none) with
          | none => rfl
          | some r => rw [hres] at hinf; exact (WithTop.coe_ne_top hinf).elim
        rw [hnone]; rfl
    have hmaxV : (optMaxFold ((List.range (matNumGoods mat)).map fun h =>
          some (matGet (mat.take (k + 1)) k h))).getD 1 =
        if hne : (Finset.univ : Finset (Fin (matNumGoods mat))).Nonempty then
          (Finset.univ.image (W.weight ⟨k, Nat.lt_succ_self k⟩)).max' (hne.image _)
        else 1 := by
      by_cases hne : (Finset.univ : Finset (Fin (matNumGoods mat))).Nonempty
      · rw [dite_eq_left hne]
        set mx := (Finset.univ.image (W.weight ⟨k, Nat.lt_succ_self k⟩)).max' (hne.image _)
        have hfold : optMaxFold ((List.range (matNumGoods mat)).map fun h =>
            some (matGet (mat.take (k + 1)) k h)) = some mx := by
          rw [optMaxFold_eq_some_iff]
          obtain ⟨h₀, _, hv₀⟩ := Finset.mem_image.1
            (Finset.max'_mem (Finset.univ.image (W.weight ⟨k, Nat.lt_succ_self k⟩))
              (hne.image _))
          refine ⟨List.mem_map.2 ⟨h₀.val, List.mem_range.2 h₀.isLt, congrArg some hv₀⟩, ?_⟩
          intro a ha
          obtain ⟨h, hh, heq⟩ := List.mem_map.1 ha
          have hhm : h < matNumGoods mat := List.mem_range.1 hh
          have hv : W.weight ⟨k, Nat.lt_succ_self k⟩ ⟨h, hhm⟩ = a := Option.some.inj heq
          rw [← hv]
          exact Finset.le_max' _ _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        rw [hfold]; rfl
      · rw [dite_eq_right hne]
        have hm0 : matNumGoods mat = 0 := by
          by_contra hpos
          exact hne ⟨⟨0, Nat.pos_of_ne_zero hpos⟩, Finset.mem_univ _⟩
        simp [hm0, optMaxFold_nil]
    rw [hminP, hmaxV]
    have hg_new : (!decide (prevL.1.getD g.val k < k) &&
          decide (0 < matGet (mat.take (k + 1)) k g.val)) =
        decide (g ∈ newGoods W (Nat.lt_succ_self k)) := by
      apply Bool.eq_iff_iff.2
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        decide_eq_true_eq, mem_newGoods_iff (Nat.lt_succ_self k),
        hrel_prev.owner_lt_iff g]
      rw [show prevM.1.allocatedGoods = activeGoods W (Nat.le_succ k) from halloc_prev]
      rfl
    rw [hg_new, hrel_prev.price_spec g]
    by_cases hng : g ∈ newGoods W (Nat.lt_succ_self k)
    · simp only [hng, decide_true, ↓reduceIte]; rfl
    · simp only [hng, decide_false, Bool.false_eq_true, ↓reduceIte]

attribute [local irreducible] findSolutionStepList addAgentOwnerList initPriceForNewList
  isValidPrefixHallB

/-- **Polynomial-time certificate for `mainAlgorithmListAux k`** (fixed `k : ℕ`). -/
theorem mainAlgorithmListAux_polyTime :
    ∀ k : ℕ, ComputableInPolyTime (mainAlgorithmListAux k) encMat encState
  | 0 => by
    have h0 : mainAlgorithmListAux 0 = fun mat =>
        (List.replicate (matNumGoods mat) 0, List.replicate (matNumGoods mat) 1) := rfl
    rw [h0]
    fun_prop
  | k + 1 => by
    have hprev := mainAlgorithmListAux_polyTime k
    let initFn : List (List ℚ) → List ℕ × List ℚ := fun mat =>
      let prev := mainAlgorithmListAux k mat
      (addAgentOwnerList k mat prev.1, initPriceForNewList k mat prev.1 prev.2)
    have hinit : ComputableInPolyTime initFn encMat encState :=
      ((addAgentOwnerList_polyTime k).comp (id'.prod hprev.fst')).prod
        ((initPriceForNewList_polyTime k).comp (id'.prod hprev))
    let countFn : List (List ℚ) → ℕ := fun mat =>
      if isValidPrefixHallB (k + 1) mat then fuelUpper (k + 1) (matNumGoods mat) else 0
    have hcount : ComputableInPolyTime countFn encMat encUnary := by
      have hfuel : ComputableInPolyTime
          (fun mat : List (List ℚ) => fuelUpper (k + 1) (matNumGoods mat)) encMat encUnary := by
        simp only [fuelUpper_eq_mul_pow]
        have hpow : ComputableInPolyTime
            (fun mat : List (List ℚ) => (matNumGoods mat + (k + 1)) ^ (k + 1)) encMat encUnary :=
          (unary_pow (k + 1)).comp (by fun_prop)
        exact unary_mul' (const k) hpow
      exact ite' (isValidPrefixHallB_polyTime (k + 1)) hfuel (const 0)
    -- Reachable-state invariant for `iterateWith_spec`:
    -- If `isValidPrefixHallB (k + 1) mat = false`, `i = 0 ∧ st = initFn mat`.
    -- If `isValidPrefixHallB (k + 1) mat = true`, `st` corresponds via `StateRel` to the `i`-th
    -- iterate of `findSolutionStep` on `mat.take (k + 1)` with all price bit-lengths bounded by
    -- `stageBitBound (k + 1) m (|encMat mat| + 6)`.
    let inv : List (List ℚ) → ℕ → (List ℕ × List ℚ) → Prop := fun mat i st =>
      (isValidPrefixHallB (k + 1) mat = false → i = 0 ∧ st = initFn mat) ∧
      (isValidPrefixHallB (k + 1) mat = true →
        ∃ (hmat : IsValidMatrix (k + 1) (matNumGoods mat) (mat.take (k + 1))),
          let W := matrixToValuation (mat.take (k + 1)) hmat
          let prevM := mainAlgorithmAux W k (Nat.le_succ k)
          let st0 := (addAgentBundleSafe W (Nat.lt_succ_self k) prevM.1,
            initPriceForNew W (Nat.lt_succ_self k) prevM.2)
          let st_i := (findSolutionStep (prefixValuation W le_rfl) (Nat.succ_pos k)
            (activeGoods W le_rfl))^[i] st0
          StateRel st_i.1 st_i.2 st ∧
          (∀ g : Fin (matNumGoods mat),
            (encRat (st_i.2 g)).length ≤
              (stageBitBound k (matNumGoods mat) ((encMat mat).length + 6) +
                3 * ((encMat mat).length + 6) + 4 * matNumGoods mat + 20) +
                i * priceBitStep (k + 1) (matNumGoods mat) ((encMat mat).length + 6)))
    have hL_bound : ∀ (mat : List (List ℚ))
        (hmat : IsValidMatrix (k + 1) (matNumGoods mat) (mat.take (k + 1)))
        (i : Fin (k + 1)) (g : Fin (matNumGoods mat)),
        (encRat ((matrixToValuation (mat.take (k + 1)) hmat).weight i g)).length ≤
          (encMat mat).length + 6 := fun mat hmat i g => by
      obtain ⟨row, hrow, hq⟩ := matGet_mem_row_of_isValidMatrix hmat i g
      have h1 : (encRat (matGet (mat.take (k + 1)) i.val g.val)).length ≤
          (encList encRat row).length := elem_enc_le_encList encRat hq
      have h2 : (encList encRat row).length ≤ (encMat mat).length :=
        elem_enc_le_encList (encList encRat) (List.mem_of_mem_take hrow)
      change (encRat (matGet (mat.take (k + 1)) i.val g.val)).length ≤ _
      omega
    have hbase : ∀ mat, inv mat 0 (initFn mat) := fun mat => by
      constructor
      · intro _; exact ⟨rfl, rfl⟩
      · intro hpref
        obtain ⟨hmat, hhall⟩ := isValidPrefixHallB_to_prefix hpref rfl
        have hmt : matNumGoods (mat.take (k + 1)) = matNumGoods mat := by
          cases mat with
          | nil =>
            have hlen := hmat.1
            simp at hlen
          | cons r rs => simp [matNumGoods_cons]
        have hprev_eq := mainAlgorithmListAux_take_eq (Nat.succ_pos k) hpref k (Nat.le_succ k)
        have hspec_prev := mainAlgorithmListAux_spec hmat (Nat.succ_pos k) hhall
          (hL_bound mat hmat) k (Nat.le_succ k)
        obtain ⟨hrel_prev, hB_prev⟩ := hspec_prev
        rw [← hprev_eq] at hrel_prev
        set W := matrixToValuation (mat.take (k + 1)) hmat
        have hrel0 := stateRel_addAgentInit_list hmat hhall hmt hrel_prev
        refine ⟨hmat, hrel0, fun g => ?_⟩
        simp only [Function.iterate_zero, id_eq, Nat.zero_mul, Nat.add_zero]
        by_cases hg : g ∈ activeGoods W le_rfl
        · exact length_encRat_initPriceForNew_le (Nat.lt_succ_self k) (hL_bound mat hmat)
            (fun g' _ => hB_prev g') (six_le_stageBitBound k _ _) hg
        · have hnot_new : g ∉ newGoods W (Nat.lt_succ_self k) := fun hnew =>
            hg ((activeGoods_succ W (Nat.lt_succ_self k)).symm ▸ Finset.mem_union_right _ hnew)
          rw [initPriceForNew_eq_ite]
          dsimp only
          rw [ite_eq_right hnot_new]
          exact (hB_prev g).trans (by omega)
    have hpreserve : ∀ mat i st, i < countFn mat → inv mat i st →
        inv mat (i + 1) (findSolutionStepList (k + 1) mat st) := by
      intro mat i st hi hinv_i
      constructor
      · intro hfalse
        dsimp only [countFn] at hi
        rw [hfalse, ite_eq_right Bool.false_ne_true] at hi
        omega
      · intro hpref
        obtain ⟨hmat, hrel_i, hB_i⟩ := hinv_i.2 hpref
        obtain ⟨hmat', hhall'⟩ := isValidPrefixHallB_to_prefix hpref rfl
        have hhall : SatisfiesHallCondition (matrixToValuation (mat.take (k + 1)) hmat) := hhall'
        set W := matrixToValuation (mat.take (k + 1)) hmat
        set prevM := mainAlgorithmAux W k (Nat.le_succ k)
        obtain ⟨halloc_prev, hppos_prev, hmbb_prev, hpef1_prev⟩ :=
          mainAlgorithmAux_spec hhall k (Nat.le_succ k)
        have hinv_init : StepInv (prefixValuation W le_rfl) (Nat.succ_pos k)
            (activeGoods W le_rfl)
            (addAgentBundleSafe W (Nat.lt_succ_self k) prevM.1)
            (initPriceForNew W (Nat.lt_succ_self k) prevM.2) :=
          (stepInv_addAgentInit hhall (Nat.lt_succ_self k) halloc_prev hppos_prev
            hmbb_prev hpef1_prev).1
        have hhall_pref : ∀ S : Finset (Fin (k + 1)),
            S.card ≤ (valNeighborsOn (prefixValuation W le_rfl) (activeGoods W le_rfl) S).card :=
          (ob_hall_prefix hhall le_rfl).2
        have hinv_t := (stepInv_findSolutionStep_iter
          (st := (addAgentBundleSafe W (Nat.lt_succ_self k) prevM.1,
            initPriceForNew W (Nat.lt_succ_self k) prevM.2)) hinv_init hhall_pref i).1
        have hW_pref : ∀ (j : Fin (k + 1)) (g : Fin (matNumGoods mat)),
            matGet mat j.val g.val = (prefixValuation W le_rfl).weight j g := fun j g => by
          simp [W, prefixValuation_weight, matrixToValuation_weight, matGet_eq_getD,
            List.getD_eq_getElem?_getD, List.getElem?_take_of_lt j.isLt]
        refine ⟨hmat, ?_, fun g => ?_⟩
        · rw [Function.iterate_succ_apply']
          exact stateRel_findSolutionStepList (Nat.succ_pos k) rfl hW_pref hinv_t.alloc_eq hrel_i
        · rw [Function.iterate_succ_apply']
          set stt := (findSolutionStep (prefixValuation W le_rfl) (Nat.succ_pos k)
            (activeGoods W le_rfl))^[i]
            (addAgentBundleSafe W (Nat.lt_succ_self k) prevM.1,
              initPriceForNew W (Nat.lt_succ_self k) prevM.2)
          rw [findSolutionStep_eq_ite]
          split_ifs with h1 h2
          · exact (hB_i g).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ i)) _)
          · exact (hB_i g).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ i)) _)
          · by_cases hg : g ∈ activeGoods W le_rfl
            · have hstep := length_encRat_priceIncreaseStep_le hinv_t hhall_pref h1 h2
                (fun j g' => hL_bound mat hmat j g') (fun g' _ => hB_i g') hg
              simpa only [Nat.succ_mul, Nat.add_assoc] using hstep
            · dsimp only
              rw [priceIncreaseStep_eq_ite]
              have hnotRM : g ∉ reachableGoods (prefixValuation W le_rfl) (activeGoods W le_rfl)
                  stt.1 stt.2 (minSpenderSet (Nat.succ_pos k) stt.1 stt.2) :=
                fun hRM => hg (mem_reachableGoods_iff.1 hRM).1
              rw [ite_eq_right hnotRM]
              exact (hB_i g).trans
                (Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ i)) _)
    let sizeFn : List (List ℚ) → ℕ := fun mat =>
      (encState (initFn mat)).length +
        2 * ((encMat mat).length * (2 * (k + 1) + 1)) +
        (encMat mat).length *
          (2 * stageBitBound (k + 1) (encMat mat).length ((encMat mat).length + 6) + 1) + 2
    have hsize : PolyBounded (fun mat : List (List ℚ) => (encMat mat).length) sizeFn :=
      (((hinit.polyBounded_length.add
        ((PolyBounded.const 2).mul (PolyBounded.self.mul (.const (2 * (k + 1) + 1))))).add
        (PolyBounded.self.mul
          (((PolyBounded.const 2).mul (polyBounded_stageBitBound (k + 1))).add (.const 1)))).add
        (.const 2))
    have hbound : ∀ mat i st, i ≤ countFn mat → inv mat i st →
        (encState st).length ≤ sizeFn mat := by
      intro mat i st hi hinv_i
      cases hpref : isValidPrefixHallB (k + 1) mat with
      | false =>
        obtain ⟨_, rfl⟩ := hinv_i.1 hpref
        dsimp only [sizeFn]; omega
      | true =>
        obtain ⟨hmat, hrel_i, hB_i⟩ := hinv_i.2 hpref
        have hi_le : i ≤ fuelUpper (k + 1) (matNumGoods mat) := by
          dsimp only [countFn] at hi; rwa [hpref, ite_eq_left rfl] at hi
        set W := matrixToValuation (mat.take (k + 1)) hmat
        set prevM := mainAlgorithmAux W k (Nat.le_succ k)
        set st0 := (addAgentBundleSafe W (Nat.lt_succ_self k) prevM.1,
          initPriceForNew W (Nat.lt_succ_self k) prevM.2)
        set st_i := (findSolutionStep (prefixValuation W le_rfl) (Nat.succ_pos k)
          (activeGoods W le_rfl))^[i] st0
        have hB_stage : ∀ g : Fin (matNumGoods mat),
            (encRat (st_i.2 g)).length ≤
              stageBitBound (k + 1) (encMat mat).length ((encMat mat).length + 6) := by
          intro g
          have h1 := hB_i g
          have h2 : i * priceBitStep (k + 1) (matNumGoods mat) ((encMat mat).length + 6) ≤
              fuelUpper (k + 1) (matNumGoods mat) *
                priceBitStep (k + 1) (matNumGoods mat) ((encMat mat).length + 6) :=
            Nat.mul_le_mul_right _ hi_le
          have h3 : stageBitBound (k + 1) (matNumGoods mat) ((encMat mat).length + 6) ≤
              stageBitBound (k + 1) (encMat mat).length ((encMat mat).length + 6) :=
            stageBitBound_mono (k + 1) (matNumGoods_le_encMat mat) le_rfl
          have hstep_le : (encRat (st_i.2 g)).length ≤
              stageBitBound (k + 1) (matNumGoods mat) ((encMat mat).length + 6) := by
            rw [stageBitBound_succ]
            omega
          exact hstep_le.trans h3
        have hst_len := encState_length_of_stateRel hrel_i hB_stage
        have hm_le := matNumGoods_le_encMat mat
        have hterm1 : matNumGoods mat * (2 * (k + 1) + 1) ≤
            (encMat mat).length * (2 * (k + 1) + 1) :=
          Nat.mul_le_mul_right _ hm_le
        have hterm2 : matNumGoods mat *
              (2 * stageBitBound (k + 1) (encMat mat).length ((encMat mat).length + 6) + 1) ≤
            (encMat mat).length *
              (2 * stageBitBound (k + 1) (encMat mat).length ((encMat mat).length + 6) + 1) :=
          Nat.mul_le_mul_right _ hm_le
        dsimp only [sizeFn]
        omega
    have hres := (iterateWith_spec id' hcount hinit (findSolutionStepList_polyTime (k + 1))
      inv hbase hpreserve hsize hbound).1
    exact hres.of_enc_eq fun _ => rfl

/-- **Polynomial-time certificate for Algorithm 1 (`mainAlgorithmList n`)** for every fixed `n`.
-/
theorem mainAlgorithmList_polyTime (n : ℕ) :
    ComputableInPolyTime (mainAlgorithmList n) encMat (encList encUnary) := by
  change ComputableInPolyTime (fun mat => mainAlgorithmList n mat) encMat (encList encUnary)
  simp only [mainAlgorithmList_eq_ite]
  exact ite' (isValidHallMatrixB_polyTime n) (mainAlgorithmListAux_polyTime n).fst' (const [])

private theorem bestInjAux_polyTime (cands : List (List ℕ)) :
    ComputableInPolyTime (fun p : List (List ℚ) × List ℕ => bestInjAux p.1 p.2 cands)
      (encPair encMat (encList encUnary)) (encPair encRat (encList encUnary)) := by
  induction cands with
  | nil => exact const (0, [])
  | cons seq rest ih =>
    simp only [bestInjAux_cons]
    have hok : ComputableInPolyTime
        (fun p : List (List ℚ) × List ℕ =>
          (seq.length == p.2.length) &&
            seq.zipIdx.all fun q => decide (0 < matGet p.1 q.1 (p.2.getD q.2 0)))
        (encPair encMat (encList encUnary)) encBool := by
      have hall : ComputableInPolyTime
          (fun p : List (List ℚ) × List ℕ =>
            seq.zipIdx.all fun q => decide (0 < matGet p.1 q.1 (p.2.getD q.2 0)))
          (encPair encMat (encList encUnary)) encBool :=
        allConst_poly seq.zipIdx fun q _ => by fun_prop
      fun_prop
    have hprod : ComputableInPolyTime
        (fun p : List (List ℚ) × List ℕ =>
          seq.zipIdx.foldl (fun acc q => acc * matGet p.1 q.1 (p.2.getD q.2 0)) 1)
        (encPair encMat (encList encUnary)) encRat :=
      foldlConst seq.zipIdx (const 1) fun q _ => by fun_prop
    exact ite' (by fun_prop) (hprod.prod (const seq)) ih

private theorem solveForAstar_polyTime (n : ℕ) (Astar : List ℕ) :
    ComputableInPolyTime (solveForAstar n Astar) encMat (encList encUnary) := by
  change ComputableInPolyTime (fun mat => solveForAstar n Astar mat) encMat (encList encUnary)
  simp only [solveForAstar_eq_map]
  let Nrem := (List.range n).filter fun i => !Astar.contains i
  have hGstar : ComputableInPolyTime
      (fun mat : List (List ℚ) => (List.range (matNumGoods mat)).filter fun g =>
        Astar.any fun i => decide (0 < matGet mat i g)) encMat (encList encUnary) :=
    filterWithInput (by fun_prop) (anyConst Astar fun i _ => by fun_prop)
  have hMrem : ComputableInPolyTime
      (fun mat : List (List ℚ) => (List.range (matNumGoods mat)).filter fun g =>
        (Nrem.any fun i => decide (0 < matGet mat i g)) &&
          !(Astar.any fun i => decide (0 < matGet mat i g))) encMat (encList encUnary) := by
    refine filterWithInput (by fun_prop) ?_
    have h1 := anyConst Nrem (encIn := encPair encMat encUnary)
      (test := fun p i => decide (0 < matGet p.1 i p.2)) fun i _ => by fun_prop
    have h2 := anyConst Astar (encIn := encPair encMat encUnary)
      (test := fun p i => decide (0 < matGet p.1 i p.2)) fun i _ => by fun_prop
    fun_prop
  have hbestSeq : ComputableInPolyTime
      (fun mat : List (List ℚ) =>
        (bestInjAux mat ((List.range (matNumGoods mat)).filter fun g =>
          Astar.any fun i => decide (0 < matGet mat i g)) (injLists Astar)).2)
      encMat (encList encUnary) :=
    ((bestInjAux_polyTime (injLists Astar)).comp (id'.prod hGstar)).snd'
  have hsubMat : ComputableInPolyTime
      (fun mat : List (List ℚ) => Nrem.map fun i =>
        ((List.range (matNumGoods mat)).filter fun g =>
          (Nrem.any fun i => decide (0 < matGet mat i g)) &&
            !(Astar.any fun i => decide (0 < matGet mat i g))).map fun g => matGet mat i g)
      encMat encMat :=
    mapConst Nrem fun i _ => mapWithInput hMrem (by fun_prop)
  have hremOwner : ComputableInPolyTime
      (fun mat : List (List ℚ) =>
        (mainAlgorithmListAux Nrem.length
          (Nrem.map fun i =>
            ((List.range (matNumGoods mat)).filter fun g =>
              (Nrem.any fun i => decide (0 < matGet mat i g)) &&
                !(Astar.any fun i => decide (0 < matGet mat i g))).map fun g =>
              matGet mat i g)).1)
      encMat (encList encUnary) :=
    ((mainAlgorithmListAux_polyTime Nrem.length).comp hsubMat).fst'
  refine mapWithInput (by fun_prop) ?_
  have hc1 : ComputableInPolyTime
      (fun p : List (List ℚ) × ℕ => Astar.any fun i => decide (0 < matGet p.1 i p.2))
      (encPair encMat encUnary) encBool := anyConst Astar fun i _ => by fun_prop
  have hc2 : ComputableInPolyTime
      (fun p : List (List ℚ) × ℕ => Nrem.any fun i => decide (0 < matGet p.1 i p.2))
      (encPair encMat encUnary) encBool := anyConst Nrem fun i _ => by fun_prop
  have hb1 : ComputableInPolyTime
      (fun p : List (List ℚ) × ℕ =>
        (bestInjAux p.1 ((List.range (matNumGoods p.1)).filter fun g =>
          Astar.any fun i => decide (0 < matGet p.1 i g)) (injLists Astar)).2.getD
          (((List.range (matNumGoods p.1)).filter fun g =>
            Astar.any fun i => decide (0 < matGet p.1 i g)).idxOf p.2) 0)
      (encPair encMat encUnary) encUnary :=
    listGetDWithInput (hbestSeq.comp (fst _ _))
      ((idxOf encUnary).comp ((hGstar.comp (fst _ _)).prod (snd _ _))) 0
  have hb2 : ComputableInPolyTime
      (fun p : List (List ℚ) × ℕ =>
        Nrem.getD
          ((mainAlgorithmListAux Nrem.length
            (Nrem.map fun i =>
              ((List.range (matNumGoods p.1)).filter fun g =>
                (Nrem.any fun i => decide (0 < matGet p.1 i g)) &&
                  !(Astar.any fun i => decide (0 < matGet p.1 i g))).map fun g =>
                matGet p.1 i g)).1.getD
            (((List.range (matNumGoods p.1)).filter fun g =>
              (Nrem.any fun i => decide (0 < matGet p.1 i g)) &&
                !(Astar.any fun i => decide (0 < matGet p.1 i g))).idxOf p.2) 0) 0)
      (encPair encMat encUnary) encUnary :=
    listGetDWithInput (const Nrem)
      (listGetDWithInput (hremOwner.comp (fst _ _))
        ((idxOf encUnary).comp ((hMrem.comp (fst _ _)).prod (snd _ _))) 0) 0
  exact ite' hc1 hb1 (ite' hc2 hb2 (const 0))

private theorem chooseBestAstarAux_polyTime (n : ℕ) (cands : List (List ℕ)) :
    ComputableInPolyTime (fun mat => chooseBestAstarAux n mat cands)
      encMat (encPair encUnary (encPair encUnary (encList encUnary))) := by
  induction cands with
  | nil =>
    simp only [chooseBestAstarAux_nil]
    exact (const 0).prod ((const 0).prod (solveForAstar_polyTime n []))
  | cons Astar rest ih =>
    simp only [chooseBestAstarAux_cons]
    have hcurG : ComputableInPolyTime
        (fun mat : List (List ℚ) => (List.range (matNumGoods mat)).countP fun g =>
          Astar.any fun i => decide (0 < matGet mat i g)) encMat encUnary :=
      countPWithInput (by fun_prop) (anyConst Astar fun i _ => by fun_prop)
    have hcond : ComputableInPolyTime
        (fun mat : List (List ℚ) =>
          decide ((chooseBestAstarAux n mat rest).1 +
            ((List.range (matNumGoods mat)).countP fun g =>
              Astar.any fun i => decide (0 < matGet mat i g)) <
            Astar.length + (chooseBestAstarAux n mat rest).2.1))
        encMat encBool :=
      unary_lt' (unary_add' ih.fst' hcurG) (unary_add' (const Astar.length) ih.snd'.fst')
    exact ite' hcond ((const Astar.length).prod (hcurG.prod (solveForAstar_polyTime n Astar))) ih

/-- **Polynomial-time certificate for the general solver (`generalAlgorithmList n`)** for every
fixed `n`. -/
theorem generalAlgorithmList_polyTime (n : ℕ) :
    ComputableInPolyTime (generalAlgorithmList n) encMat (encList encUnary) := by
  change ComputableInPolyTime (fun mat => generalAlgorithmList n mat) encMat (encList encUnary)
  simp only [generalAlgorithmList_eq_ite]
  exact ite' (isValidMatrixB_polyTime n)
    (chooseBestAstarAux_polyTime n (List.range n).sublists).snd'.snd' (const [])

end MainAndGeneralPolyTime

/-! ### Headline Theorems (Theorem 4.5, Theorem 1.1, Theorem 1.2) and Non-Vacuity Witness -/

section HeadlineTheorems

/-- **Theorem 4.5 (`thm:termination`, `main.tex:685-692`)**: for every fixed number of agents
`n > 0`, Algorithm 1 (`mainAlgorithmList n`) runs in polynomial time on a multi-tape Turing machine
(`ComputableInPolyTime`), and on every valid `n × m` nonnegative rational matrix satisfying
`IsValidInstance` and `SatisfiesHallCondition`, it reproduces the exact allocation of
`mainAlgorithm`, which is complete, `EF1`, and `fPO` over `ℝ`, with total `FindSolution` iterations
bounded by `n * (n - 1) * C(m + n, n) ≤ n * (n - 1) * ((m + n) / n * e) ^ n`. -/
theorem thm_termination_polyTime (n : ℕ) (hn : 0 < n) :
    ComputableInPolyTime (mainAlgorithmList n) (encList (encList encRat)) (encList encUnary) ∧
    ∀ (m : ℕ) (mat : List (List ℚ)) (hmat : IsValidMatrix n m mat),
      let Wq := matrixToValuation mat hmat
      IsValidInstance Wq → SatisfiesHallCondition Wq →
        let out := mainAlgorithmList n mat
        out.length = m ∧
        (∀ (i : Fin n) (g : Fin m), g ∈ (mainAlgorithm Wq).1.bundle i ↔ out.getD g.val n = i.val) ∧
        (mainAlgorithm Wq).1.IsComplete ∧
        (valuationToReal Wq).toMonotoneValuation.IsEF1 (mainAlgorithm Wq).1 ∧
        IsFractionalParetoOptimal (valuationToReal Wq) (mainAlgorithm Wq).1 ∧
        totalFindSolutionSteps n m ≤ n * (n - 1) * Nat.choose (m + n) n ∧
        (totalFindSolutionSteps n m : ℝ) ≤
          (n : ℝ) * ((n - 1 : ℕ) : ℝ) * (((m + n : ℝ) / (n : ℝ)) * Real.exp 1) ^ n := by
  refine ⟨mainAlgorithmList_polyTime n, fun m mat hmat hvalid hhall => ?_⟩
  set Wq := matrixToValuation mat hmat
  have hm : matNumGoods mat = m := matNumGoods_eq_of_isValidMatrix hn hmat
  have hvalidB : isValidHallMatrixB n mat = true := by
    rw [isValidHallMatrixB_eq_true_iff mat]
    refine ⟨hm.symm ▸ hmat, ?_, ?_⟩
    · subst hm; exact hvalid
    · subst hm; exact hhall
  have hout_eq : mainAlgorithmList n mat = (mainAlgorithmListAux n mat).1 := by
    simp [mainAlgorithmList_eq_ite, hvalidB]
  obtain ⟨hrel, _⟩ := mainAlgorithmListAux_spec hmat hn hhall
    (L := (encMat mat).length + 6)
    (fun i g => by
      obtain ⟨row, hrow, hq⟩ := matGet_mem_row_of_isValidMatrix hmat i g
      have h1 := elem_enc_le_encList encRat hq
      have h2 : (encList encRat row).length ≤ (encMat mat).length :=
        elem_enc_le_encList (encList encRat) hrow
      change (encRat (matGet mat i.val g.val)).length ≤ _
      omega) n le_rfl
  obtain ⟨hcomp, hppos, hpef1, hmbb⟩ := thm_correctness_field hn hvalid hhall
  obtain ⟨hef1, hfpo, _⟩ := isEF1_fPO_nsw_of_rat_pEF1_mbb hn hvalid hcomp hppos hpef1 hmbb
  obtain ⟨hiter_nat, hiter_real⟩ := thm_termination_iteration_bound (m := m) hn
  refine ⟨by rw [hout_eq]; exact hrel.owner_len,
    fun i g => by rw [hout_eq]; exact hrel.owner_spec i g,
    hcomp, hef1, hfpo, hiter_nat, hiter_real⟩

/-- **Theorem 1.1 (`thm:main`, `main.tex:137-141`)**: for every fixed number of agents `n > 0`,
there exists a polynomial-time algorithm (`ComputableInPolyTime`) that, given any valid nonnegative
`n × m` rational additive valuation matrix, computes a complete allocation that is both `EF1` and
`fPO` (over `ℝ`). -/
theorem thm_main (n : ℕ) (hn : 0 < n) :
    ∃ alg : List (List ℚ) → List ℕ,
      ComputableInPolyTime alg (encList (encList encRat)) (encList encUnary) ∧
      ∀ (m : ℕ) (mat : List (List ℚ)) (hmat : IsValidMatrix n m mat),
        (alg mat).length = m ∧
        ∃ hlt : ∀ g : Fin m, (alg mat).getD g.val 0 < n,
          let W := valuationToReal (matrixToValuation mat hmat)
          let A := BundleAllocation.ofAssignment fun g : Fin m => ⟨(alg mat).getD g.val 0, hlt g⟩
          A.IsComplete ∧ W.toMonotoneValuation.IsEF1 A ∧ IsFractionalParetoOptimal W A := by
  refine ⟨generalAlgorithmList n, generalAlgorithmList_polyTime n, fun m mat hmat => ?_⟩
  obtain ⟨hlen, hlt, hspec⟩ := generalAlgorithmList_spec hn hmat
  obtain ⟨hcomp, hef1, hfpo, _⟩ := hspec hlt
  exact ⟨hlen, hlt, hcomp, hef1, hfpo⟩

/-- **Theorem 1.2 (`thm:nash`, `main.tex:143-147`)**: for every fixed number of agents `n > 0`,
there exists a polynomial-time algorithm (`ComputableInPolyTime`) that, given any valid nonnegative
`n × m` rational additive valuation matrix, computes a complete allocation that is `EF1`, `fPO`,
and an `e^{1/e}`-approximation to maximum Nash social welfare (over `ℝ`). -/
theorem thm_nash (n : ℕ) (hn : 0 < n) :
    ∃ alg : List (List ℚ) → List ℕ,
      ComputableInPolyTime alg (encList (encList encRat)) (encList encUnary) ∧
      ∀ (m : ℕ) (mat : List (List ℚ)) (hmat : IsValidMatrix n m mat),
        (alg mat).length = m ∧
        ∃ hlt : ∀ g : Fin m, (alg mat).getD g.val 0 < n,
          let W := valuationToReal (matrixToValuation mat hmat)
          let A := BundleAllocation.ofAssignment fun g : Fin m => ⟨(alg mat).getD g.val 0, hlt g⟩
          A.IsComplete ∧ W.toMonotoneValuation.IsEF1 A ∧ IsFractionalParetoOptimal W A ∧
            ∀ B : BundleAllocation n m, B.IsComplete →
              nashSocialWelfare W B ≤ Real.exp (Real.exp (-1)) * nashSocialWelfare W A := by
  refine ⟨generalAlgorithmList n, generalAlgorithmList_polyTime n, fun m mat hmat => ?_⟩
  obtain ⟨hlen, hlt, hspec⟩ := generalAlgorithmList_spec hn hmat
  exact ⟨hlen, hlt, hspec hlt⟩

/-- Concrete 3-agent, 5-good rational valuation matrix of Example 2.3 (Table 1, `main.tex:282-308`),
matching `exampleVal` in `Defs.lean`. -/
@[expose] def example23Matrix : List (List ℚ) :=
  [[6, 5, 0, 0, 0], [0, 1, 7, 3, 0], [2, 3, 6, 3, 4]]

/-- **Joint-hypothesis non-vacuity witness**: Example 2.3 (`n = 3`, `m = 5`, Table 1 of
`main.tex`) jointly satisfies `IsValidMatrix 3 5`, `IsValidInstance`, and `SatisfiesHallCondition`,
and instantiates `thm_termination_polyTime`, `thm_main`, and `thm_nash`. -/
theorem example23_joint_witness :
    ∃ (hmat : IsValidMatrix 3 5 example23Matrix),
      IsValidInstance (matrixToValuation example23Matrix hmat) ∧
      SatisfiesHallCondition (matrixToValuation example23Matrix hmat) ∧
      (generalAlgorithmList 3 example23Matrix).length = 5 ∧
      ∃ hlt : ∀ g : Fin 5, (generalAlgorithmList 3 example23Matrix).getD g.val 0 < 3,
        let W := valuationToReal (matrixToValuation example23Matrix hmat)
        let A := BundleAllocation.ofAssignment fun g : Fin 5 =>
          ⟨(generalAlgorithmList 3 example23Matrix).getD g.val 0, hlt g⟩
        A.IsComplete ∧ W.toMonotoneValuation.IsEF1 A ∧ IsFractionalParetoOptimal W A ∧
          ∀ B : BundleAllocation 3 5, B.IsComplete →
            nashSocialWelfare W B ≤ Real.exp (Real.exp (-1)) * nashSocialWelfare W A := by
  have hmat : IsValidMatrix 3 5 example23Matrix := by
    refine ⟨rfl, fun row hrow => ?_⟩
    simp only [example23Matrix, List.mem_cons, List.not_mem_nil, or_false] at hrow
    rcases hrow with rfl | rfl | rfl <;>
      refine ⟨rfl, fun q hq => ?_⟩ <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq <;>
      rcases hq with rfl | rfl | rfl | rfl | rfl <;> norm_num
  have hvalid : IsValidInstance (matrixToValuation example23Matrix hmat) := by
    refine ⟨fun g => ?_, fun i => ?_⟩
    · fin_cases g
      · exact ⟨0, by simp [matrixToValuation_weight, matGet_eq_getD, example23Matrix]⟩
      · exact ⟨0, by simp [matrixToValuation_weight, matGet_eq_getD, example23Matrix]⟩
      · exact ⟨1, by simp [matrixToValuation_weight, matGet_eq_getD, example23Matrix]⟩
      · exact ⟨1, by simp [matrixToValuation_weight, matGet_eq_getD, example23Matrix]⟩
      · exact ⟨2, by simp [matrixToValuation_weight, matGet_eq_getD, example23Matrix]⟩
    · fin_cases i
      · exact ⟨0, by simp [matrixToValuation_weight, matGet_eq_getD, example23Matrix]⟩
      · exact ⟨2, by simp [matrixToValuation_weight, matGet_eq_getD, example23Matrix]⟩
      · exact ⟨4, by simp [matrixToValuation_weight, matGet_eq_getD, example23Matrix]⟩
  have hhall : SatisfiesHallCondition (matrixToValuation example23Matrix hmat) := by
    intro S
    let f : Fin 3 → Fin 5 := fun i => match i with | 0 => 0 | 1 => 2 | 2 => 4
    have hinj : Function.Injective f := by
      intro a b h; fin_cases a <;> fin_cases b <;> simp_all [f]
    have hsub : S.image f ⊆ valNeighbors (matrixToValuation example23Matrix hmat) S := by
      intro g hg
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hg
      rw [mem_valNeighbors]
      refine ⟨i, hi, ?_⟩
      fin_cases i <;> simp [f, matrixToValuation_weight, matGet_eq_getD, example23Matrix]
    calc
      S.card = (S.image f).card := (Finset.card_image_of_injective S hinj).symm
      _ ≤ (valNeighbors (matrixToValuation example23Matrix hmat) S).card :=
        Finset.card_le_card hsub
  obtain ⟨hlen, hlt, hspec⟩ := generalAlgorithmList_spec (by decide : 0 < 3) hmat
  exact ⟨hmat, hvalid, hhall, hlen, hlt, hspec hlt⟩

end HeadlineTheorems

end Papers.arxiv_2411_01810
