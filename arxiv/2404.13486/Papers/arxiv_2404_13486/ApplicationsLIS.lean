module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaehyun Koo, "An Optimal MPC Algorithm for
   Subunit-Monge Matrix Multiplication, with Applications to LIS", arXiv:2404.13486,
   https://arxiv.org/abs/2404.13486, DOI: https://doi.org/10.1145/3626183.3659974. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_13486.LISTreeStep
public import Papers.arxiv_2404_13486.ApplicationsExt

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Papers.arxiv_2404_13486.UnitMongeStepEnumCols

/-!
# Longest Increasing Subsequence and Semi-Local LIS in `O(log n)` MPC Rounds

This module builds the deterministic `O_δ(log n)`-round fully-scalable MPC protocols for semi-local
and global Longest Increasing Subsequence (`\label{cor:main_semilocal_lis}`,
`\label{thm:main_lis}`, `main.tex:231-234, 247-250, 676-681`) of Jaehyun Koo, *An Optimal MPC
Algorithm for Subunit-Monge Matrix Multiplication, with Applications to LIS* (`arXiv:2404.13486`):

1. **Tie-breaking initialization (`tieBreakInitProto`)**: sorts `wvec3 (a i) (n - 1 - i) i` in
   `O_δ(1)` rounds to initialize `distArray b (lisLevelState (tieBreakRank a) 0 w)`.
2. **Binary merge-tree iteration (`iterateProto`, `lisTreeCoreProto`)**: iterates `lisTreeStepProto`
   for `K` levels (`n ≤ 2 ^ K`) to compute `intervalLISMat (tieBreakRank a) 0 n _` in
   `O_δ(K)` rounds.
3. **Output extraction (`extractSemilocalLISProto`, `extractGlobalLISProto`)**: extracts either the
   implicit subunit-Monge semi-local LIS matrix `subPermDistWords b w M` or the broadcast global
   length `[encodeNatWord w (lisLength (List.ofFn a))]`.

## Main definitions

- `iterateProto`, `tieBreakInitProto`, `lisTreeCoreProto`
- `extractSemilocalLISProto`, `extractGlobalLISProto`
- `lisConstRounds`, `lisConstSpace`, `lisWordCoeff`

## Main results

- `iterateProto_run_and_space`, `tieBreakInit_correct_and_space`, `lisTreeCore_correct_and_space`
- `extractSemilocalLIS_correct_and_space`, `extractGlobalLIS_correct_and_space`
- `cor_main_semilocal_lis`: formalization of `\label{cor:main_semilocal_lis}` (`main.tex:247-250`).
- `thm_main_lis`: formalization of `\label{thm:main_lis}` (`main.tex:231-234, 676-681`).
-/

public section

namespace Papers.arxiv_2404_13486

section IterateProtocol

/-- Iterate a deterministic `rStep`-round MPC protocol `step` exactly `K` times (`K * rStep`
rounds total). At `K = 0`, returns `step` executed for `0` rounds (identity). -/
def iterateProto {m : ℕ} {W : Type*} (step : MPCProtocol m W) (rStep : ℕ) :
    ℕ → MPCProtocol m W
  | 0 => step
  | K + 1 => step.seq rStep (iterateProto step rStep K)

/-- Exact correctness and space preservation for `iterateProto step rStep K`. -/
theorem iterateProto_run_and_space {m : ℕ} {W : Type*} (step : MPCProtocol m W)
    (rStep S : ℕ) (K : ℕ) (st : ℕ → Fin m → List W)
    (hinit : ∀ u : Fin m, (st 0 u).length ≤ S)
    (hstep : ∀ d < K,
      (∀ u : Fin m, step.run (st d) rStep u = st (d + 1) u) ∧
      step.RespectsSpace (st d) rStep S) :
    (∀ u : Fin m, (iterateProto step rStep K).run (st 0) (K * rStep) u = st K u) ∧
    (iterateProto step rStep K).RespectsSpace (st 0) (K * rStep) S := by
  induction K generalizing st with
  | zero =>
    rw [Nat.zero_mul, iterateProto]
    refine ⟨fun _ ↦ by rw [MPCProtocol.run_zero], ?_⟩
    rw [MPCProtocol.respectsSpace_iff]
    refine ⟨hinit, fun r hr ↦ by omega, fun r hr u ↦ ?_⟩
    have hr0 : r = 0 := by omega
    subst hr0; simpa using hinit u
  | succ K ih =>
    have h0 := hstep 0 (Nat.zero_lt_succ K)
    have hrun0 : step.run (st 0) rStep = st 1 := funext h0.1
    have htail := ih (fun d ↦ st (d + 1))
      (fun u ↦ by
        rw [← h0.1 u]
        exact ((MPCProtocol.respectsSpace_iff _ _ _ _).mp h0.2).2.2 rStep le_rfl u)
      (fun d hd ↦ hstep (d + 1) (Nat.succ_lt_succ hd))
    have hmul : (K + 1) * rStep = rStep + K * rStep := by ring
    rw [hmul, iterateProto]
    refine ⟨fun u ↦ ?_, ?_⟩
    · rw [MPCProtocol.run_seq, hrun0]; exact htail.1 u
    · refine MPCProtocol.respectsSpace_seq h0.2 ?_
      rw [hrun0]; exact htail.2

end IterateProtocol

section TieBreakInit

/-- Round count of `tieBreakInitProto` for fanout schedule length `d`. -/
@[expose] def tieBreakInitRounds (d : ℕ) : ℕ :=
  colSortRounds d + 8

/-- Equational formula for `tieBreakInitRounds`. -/
theorem tieBreakInitRounds_eq (d : ℕ) : tieBreakInitRounds d = colSortRounds d + 8 := by rfl

/-- Local space bound of `tieBreakInitProto` for block size `b`. -/
@[expose] def tieBreakInitSpace (b : ℕ) : ℕ :=
  16 * b

/-- `(colSortRounds cs.length + 8)`-round deterministic MPC protocol mapping a distributed sequence
`distArray b a` (`a : Fin n → Fin (2 ^ w)`) to the level-`0` LIS tree state
`distArray b (lisLevelState (tieBreakRank a) 0 w)`. -/
def tieBreakInitProto (n b w : ℕ) (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c) :
    MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let m := cs.prod
  let z := encodeNatWord w 0
  let p0 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    (mem.zipIdx.map fun p ↦
      let i := u.val * b + p.2
      wvec3 p.1 (encodeNatWord w (n - 1 - i)) (encodeNatWord w i)).flatMap WVec.toList
  let p1 : MPCProtocol m (Fin (2 ^ w)) := fwSortWVec 3 (2 * b) w (by decide) cs hcs1
  let p2 : MPCProtocol m (Fin (2 ^ w)) := route2bToBPartialProto 3 m b w (by decide)
  let p3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let vs := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    (vs.zipIdx.map fun p ↦
      let x := u.val * b + p.2
      wvec3 (p.1.toList.getD 2 z) (encodeNatWord w x) (encodeNatWord w n)).flatMap WVec.toList
  p0.seq 1 (p1.seq (colSortRounds cs.length + 4) (p2.seq 2 p3))

private lemma perm_eq_refl_of_strictMono {n : ℕ} (σ : Equiv.Perm (Fin n))
    (hmono : ∀ x y : Fin n, x < y → σ x < σ y) : ∀ x : Fin n, σ x = x := by
  have hge : ∀ k : ℕ, ∀ (hk : k < n), k ≤ (σ ⟨k, hk⟩).val := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have h2 : (σ ⟨k, by omega⟩).val < (σ ⟨k + 1, hk⟩).val :=
        hmono ⟨k, by omega⟩ ⟨k + 1, hk⟩ (Nat.lt_succ_self k)
      omega
  have hinv_mono : ∀ x y : Fin n, x < y → σ.symm x < σ.symm y := fun x y hxy ↦ by
    by_contra hnot
    have hle : σ.symm y ≤ σ.symm x := not_lt.mp hnot
    rcases eq_or_lt_of_le hle with hEq | hlt
    · have := congrArg σ hEq; simp only [Equiv.apply_symm_apply] at this
      rw [this] at hxy; exact lt_irrefl _ hxy
    · have := hmono _ _ hlt; simp only [Equiv.apply_symm_apply] at this
      exact lt_irrefl _ (lt_trans hxy this)
  have hle : ∀ x : Fin n, (σ x).val ≤ x.val := fun x ↦ by
    have := hge (σ x).val (σ x).isLt
    have hEq : (⟨(σ x).val, (σ x).isLt⟩ : Fin n) = σ x := Fin.ext rfl
    have hge_inv : ∀ k : ℕ, ∀ (hk : k < n), k ≤ (σ.symm ⟨k, hk⟩).val := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have h1 := ih (by omega)
        have h2 : (σ.symm ⟨k, by omega⟩).val < (σ.symm ⟨k + 1, hk⟩).val :=
          hinv_mono ⟨k, by omega⟩ ⟨k + 1, hk⟩ (Nat.lt_succ_self k)
        omega
    have h1 := hge_inv (σ x).val (σ x).isLt
    rw [hEq, Equiv.symm_apply_apply] at h1; exact h1
  intro x
  exact Fin.ext (le_antisymm (hle x) (hge x.val x.isLt))

private lemma lisLevelPos_zero {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    lisLevelPos π 0 x = π.symm x := by
  let σ : Equiv.Perm (Fin n) := (lisLevelPos π 0).trans π
  have hmono : ∀ a b : Fin n, a < b → σ a < σ b := fun a b hab ↦ by
    have hkey := lisLevelPos_strictMono_key π 0 hab
    simp only [pow_zero, Nat.div_one] at hkey
    rcases hkey with hlt | ⟨hEq, _⟩
    · exact hlt
    · exfalso
      have h1 : lisLevelPos π 0 a = lisLevelPos π 0 b := π.injective (Fin.ext hEq)
      exact ne_of_lt hab ((lisLevelPos π 0).injective h1)
  have hfix : π (lisLevelPos π 0 x) = x := perm_eq_refl_of_strictMono σ hmono x
  exact (Equiv.eq_symm_apply π).mpr hfix

private lemma lisLevelState_zero_eq {n w : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin n) :
    lisLevelState π 0 w x =
      wvec3 (encodeNatWord w (π.symm x).val) (encodeNatWord w x.val) (encodeNatWord w n) := by
  rw [lisLevelState_eq, lisLevelPos_zero]
  simp only [Equiv.apply_symm_apply, pow_zero, Nat.div_one]
  congr 1
  have hx := ((lisLevelPart π 0).blockOf_spec x).2.2
  conv_lhs => rw [← hx, blockSubPermCol_globalIdx]
  have hblk : (lisLevelPart π 0).blockOf x =
      ⟨x.val, by
        rw [lisLevelPart_sizes_length, lisBucketCount_eq]
        have hxlt := x.isLt
        have hne : n ≠ 0 := by omega
        simp [hne]; omega⟩ := by
    have hval := lisLevelPos_bucket_eq π 0 x
    rw [lisLevelPos_zero, Equiv.apply_symm_apply, pow_zero, Nat.div_one] at hval
    exact Fin.ext hval.symm
  have hnone : lisLevelBlockMat π 0 ((lisLevelPart π 0).blockOf x)
      ((lisLevelPart π 0).localIdx x) = none := by
    rw [lisLevelBlockMat_eq, pequivCast_apply]
    have hlt : ((lisLevelPart π 0).blockOf x).val < n := by rw [hblk]; exact x.isLt
    have h0 := (lisLevelMat_zero π ⟨((lisLevelPart π 0).blockOf x).val, hlt⟩).2
    rw [h0]; rfl
  rw [hnone]; rfl

private lemma wvec3_tieBreak_lt_iff {n w : ℕ} (hn_w : n < 2 ^ w)
    (a : Fin n → Fin (2 ^ w)) (i j : Fin n) :
    wvec3 (a i) (encodeNatWord w (n - 1 - i.val)) (encodeNatWord w i.val) <
      wvec3 (a j) (encodeNatWord w (n - 1 - j.val)) (encodeNatWord w j.val) ↔
      tieBreakRank a i < tieBreakRank a j := by
  rw [wvec3_lt_iff, Prod.Lex.lt_iff, Prod.Lex.lt_iff, tieBreakRank_lt_iff]
  have hi1 : n - 1 - i.val < 2 ^ w := by have := i.isLt; omega
  have hj1 : n - 1 - j.val < 2 ^ w := by have := j.isLt; omega
  have hi2 : i.val < 2 ^ w := lt_trans i.isLt hn_w
  have hj2 : j.val < 2 ^ w := lt_trans j.isLt hn_w
  rw [encodeNatWord_val hi1, encodeNatWord_val hj1, encodeNatWord_val hi2, encodeNatWord_val hj2]
  simp only [ofLex_toLex]
  have hi := i.isLt; have hj := j.isLt
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [tieBreakKey_lt_iff_of_lt a hij]
    have hij' : i.val < j.val := hij
    constructor
    · rintro (h | ⟨_, h | ⟨_, _⟩⟩)
      · exact h
      · omega
      · omega
    · intro h; exact Or.inl h
  · simp
  · have hji' : j.val < i.val := hji
    have hkey : tieBreakKey a i < tieBreakKey a j ↔ ¬ a j < a i := by
      rw [← tieBreakKey_lt_iff_of_lt a hji]
      constructor
      · intro h1 h2; exact lt_irrefl _ (lt_trans h1 h2)
      · intro hnot
        rcases lt_trichotomy (tieBreakKey a i) (tieBreakKey a j) with hlt | hEq | hgt
        · exact hlt
        · exact absurd (tieBreakKey_injective a hEq) (ne_of_gt hji)
        · exact absurd hgt hnot
    rw [hkey]
    constructor
    · rintro (h | ⟨hEq, _⟩)
      · intro hgt; exact lt_irrefl _ (lt_trans h hgt)
      · intro hgt; change (a j).val < (a i).val at hgt; omega
    · intro hnot
      have hle : (a i).val ≤ (a j).val := by
        by_contra hlt; exact hnot (show (a j).val < (a i).val by omega)
      rcases eq_or_lt_of_le hle with hEq | hlt
      · exact Or.inr ⟨hEq, Or.inl (by omega)⟩
      · exact Or.inl hlt

/-- Exact correctness and local space bound for `tieBreakInitProto`. -/
theorem tieBreakInit_correct_and_space {n b w : ℕ} (hb : 0 < b)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b)
    (hn : n ≤ cs.prod * b) (h1 : 1 < 2 ^ w) (h2b_w : 2 * b < 2 ^ w) (hn_w : n + 1 < 2 ^ w)
    (a : Fin n → Fin (2 ^ w)) :
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let init : Fin cs.prod → List (Fin (2 ^ w)) := distArray b a
    (∀ u : Fin cs.prod,
      (tieBreakInitProto n b w cs hcs1).run init (tieBreakInitRounds cs.length) u =
        (distArray b (lisLevelState (tieBreakRank a) 0 w) u).flatMap WVec.toList) ∧
    (tieBreakInitProto n b w cs hcs1).RespectsSpace init
      (tieBreakInitRounds cs.length) (tieBreakInitSpace b) := by
  intro hcs1 init
  let m := cs.prod
  let z := encodeNatWord w 0
  let π := tieBreakRank a
  let S := tieBreakInitSpace b
  have h2b_pos : 0 < 2 * b := by omega
  have h2b_even : 2 ∣ 2 * b := ⟨b, rfl⟩
  have hb_w : b < 2 ^ w := by omega
  let keyF : Fin n → WVec w 3 := fun i ↦
    wvec3 (a i) (encodeNatWord w (n - 1 - i.val)) (encodeNatWord w i.val)
  let sortedF : Fin n → WVec w 3 := fun x ↦ keyF (π.symm x)
  let p0 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    (mem.zipIdx.map fun p ↦
      let i := u.val * b + p.2
      wvec3 p.1 (encodeNatWord w (n - 1 - i)) (encodeNatWord w i)).flatMap WVec.toList
  let p1 : MPCProtocol m (Fin (2 ^ w)) := fwSortWVec 3 (2 * b) w (by decide) cs hcs1
  let p2 : MPCProtocol m (Fin (2 ^ w)) := route2bToBPartialProto 3 m b w (by decide)
  let p3 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun u mem ↦
    let vs := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    (vs.zipIdx.map fun p ↦
      let x := u.val * b + p.2
      wvec3 (p.1.toList.getD 2 z) (encodeNatWord w x) (encodeNatWord w n)).flatMap WVec.toList
  let st1 : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b keyF u).flatMap WVec.toList
  let st2 : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray (2 * b) sortedF u).flatMap WVec.toList
  let st3 : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray b sortedF u).flatMap WVec.toList
  let st4 : Fin m → List (Fin (2 ^ w)) := fun u ↦
    (distArray b (lisLevelState π 0 w) u).flatMap WVec.toList
  have hp0_run : p0.run init 1 = st1 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [init, st1]; congr 1
    refine List.ext_getElem (by
        rw [List.length_map, List.length_zipIdx, distArray_length_min hb, distArray_length_min hb])
      fun i h1' h2' ↦ ?_
    simp only [List.getElem_map, List.getElem_zipIdx, zero_add, distArray_eq_drop_take hb,
      List.getElem_take, List.getElem_drop, List.getElem_ofFn, keyF]
  have hp0_sp : p0.RespectsSpace init 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [init, S, tieBreakInitSpace]; have := distArray_length_le hb a u; omega)
      (fun u ↦ by
        have h' := congrFun hp0_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st1, S, tieBreakInitSpace]; rw [length_flatMap_wvec]
        have := distArray_length_le hb keyF u; omega)
  have hsort := fwSortWVec_correct_and_space (k := 3) (b_sort := 2 * b) (w := w) (by decide)
    h2b_pos h2b_even h1 h2b_w cs hcs (distArray b keyF)
    (fun u ↦ le_trans (distArray_length_le hb keyF u) (by omega))
  have hperm : ((List.finRange m).flatMap (distArray b keyF)).Perm (List.ofFn sortedF) := by
    rw [distArray_flatMap_eq hb hn, List.ofFn_eq_map, List.ofFn_eq_map]
    have hfr_perm : (List.finRange n).Perm ((List.finRange n).map π.symm) := by
      refine (List.perm_ext_iff_of_nodup (List.nodup_finRange n)
        ((List.nodup_finRange n).map π.symm.injective)).mpr fun i ↦ ?_
      simp only [List.mem_finRange, List.mem_map, true_iff]
      exact ⟨π i, trivial, by simp⟩
    have hmap : ((List.finRange n).map π.symm).map keyF = (List.finRange n).map sortedF := by
      rw [List.map_map]; rfl
    rw [← hmap]; exact hfr_perm.map keyF
  have hpw : (List.ofFn sortedF).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simp only [List.getElem_ofFn, sortedF, keyF]
    refine le_of_lt ((wvec3_tieBreak_lt_iff (by omega) a _ _).mpr ?_)
    simp only [π, Equiv.apply_symm_apply]; exact hij
  have hms := mergeSort_perm_eq_of_pairwise_le hperm hpw
  have hp1_run : p1.run st1 (colSortRounds cs.length + 4) = st2 := funext fun u ↦ by
    rw [hsort.1 u]; dsimp only [st2]; congr 1
    have hlen_eq : (((List.finRange m).flatMap (distArray b keyF)).mergeSort
        (fun x y ↦ decide (x ≤ y))).length = n := by rw [hms, List.length_ofFn]
    rw [distArray_eq_drop_take h2b_pos, distArray_eq_drop_take h2b_pos]
    congr 2
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn]; exact hlen_eq)
      fun i h1' h2' ↦ ?_
    simp only [List.getElem_ofFn]
    have hget : (((List.finRange m).flatMap (distArray b keyF)).mergeSort
        (fun x y ↦ decide (x ≤ y)))[i]'(by simpa using h1') =
      (List.ofFn sortedF)[i]'(by simpa using h2') := by congr 1
    rw [hget, List.getElem_ofFn]
  have hp1_sp : p1.RespectsSpace st1 (colSortRounds cs.length + 4) S :=
    MPCProtocol.respectsSpace_mono hsort.2 (by dsimp only [S, tieBreakInitSpace]; omega)
  have hr2 := route2bToBPartial_correct_and_space (k := 3) (m := m) (b := b) (w := w) (len := n)
    (by decide) hb hb_w hn sortedF
  have hp2_run : p2.run st2 2 = st3 := funext hr2.1
  have hp2_sp : p2.RespectsSpace st2 2 S :=
    MPCProtocol.respectsSpace_mono hr2.2 (by dsimp only [S, tieBreakInitSpace]; omega)
  have hp3_run : p3.run st3 1 = st4 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st3, st4]
    rw [decodeStream_wvec (by decide)]; congr 1
    refine List.ext_getElem (by
        rw [List.length_map, List.length_zipIdx, distArray_length_min hb, distArray_length_min hb])
      fun i h1' h2' ↦ ?_
    simp only [List.getElem_map, List.getElem_zipIdx, zero_add, distArray_eq_drop_take hb,
      List.getElem_take, List.getElem_drop, List.getElem_ofFn, sortedF, keyF, wvec3_getD_2,
      lisLevelState_zero_eq]
  have hp3_sp : p3.RespectsSpace st3 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [st3, S, tieBreakInitSpace]; rw [length_flatMap_wvec]
        have := distArray_length_le hb sortedF u; omega)
      (fun u ↦ by
        have h' := congrFun hp3_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st4, S, tieBreakInitSpace]; rw [length_flatMap_wvec]
        have := distArray_length_le hb (lisLevelState π 0 w) u; omega)
  have hR_eq : tieBreakInitRounds cs.length = 1 + ((colSortRounds cs.length + 4) + (2 + 1)) := by
    dsimp only [tieBreakInitRounds]; omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hR_eq]; unfold tieBreakInitProto
    change (p0.seq 1 (p1.seq (colSortRounds cs.length + 4) (p2.seq 2 p3))).run init _ u = _
    rw [MPCProtocol.run_seq, hp0_run, MPCProtocol.run_seq, hp1_run, MPCProtocol.run_seq, hp2_run,
      hp3_run]
  · rw [hR_eq]; unfold tieBreakInitProto
    change (p0.seq 1 (p1.seq (colSortRounds cs.length + 4) (p2.seq 2 p3))).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hp0_sp ?_; rw [hp0_run]
    refine MPCProtocol.respectsSpace_seq hp1_sp ?_; rw [hp1_run]
    refine MPCProtocol.respectsSpace_seq hp2_sp ?_; rw [hp2_run]
    exact hp3_sp

end TieBreakInit

section LISTreeCoreAndExtract

/-- Round count of `lisTreeCoreProto` for `K` merge levels. -/
@[expose] def lisTreeCoreRounds (L T d K : ℕ) : ℕ :=
  tieBreakInitRounds d + K * lisTreeStepRounds L T d

/-- Equational formula for `lisTreeCoreRounds`. -/
theorem lisTreeCoreRounds_eq (L T d K : ℕ) :
    lisTreeCoreRounds L T d K = tieBreakInitRounds d + K * lisTreeStepRounds L T d := by rfl

/-- Local space bound of `lisTreeCoreProto`. -/
@[expose] def lisTreeCoreSpace (B L b d : ℕ) : ℕ :=
  lisTreeStepSpace B L b d

/-- Equational formula for `lisTreeCoreSpace`. -/
theorem lisTreeCoreSpace_eq (B L b d : ℕ) :
    lisTreeCoreSpace B L b d = lisTreeStepSpace B L b d := by rfl

/-- Deterministic MPC protocol running `tieBreakInitProto` followed by `K` iterations of
`lisTreeStepProto`, outputting `distArray b` of `wvec3 x 0 (Option.elim (M x) n Fin.val)` for
`M = intervalLISMat (tieBreakRank a) 0 n _` whenever `n ≤ 2 ^ K`. -/
noncomputable def lisTreeCoreProto (n H G qG b T B L w K : ℕ) (cs : List ℕ)
    (hcs2 : ∀ c ∈ cs, 2 ≤ c) : MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs2 c hc)
  let rInit := tieBreakInitRounds cs.length
  let rStep := lisTreeStepRounds L T cs.length
  (tieBreakInitProto n b w cs hcs1).seq rInit
    (iterateProto (lisTreeStepProto n H G qG b T B L w cs hcs2) rStep K)

/-- Canonical top-level `WVec w 3` encoding of a sub-permutation `M : Fin n ≃. Fin n`: row `x`
stores `(x, 0, col(x))` with sentinel `n` for empty rows. -/
def topLISVec {n : ℕ} (w : ℕ) (M : Fin n ≃. Fin n) (x : Fin n) : WVec w 3 :=
  wvec3 (encodeNatWord w x.val) (encodeNatWord w 0)
    (encodeNatWord w (Option.elim (M x) n Fin.val))

/-- Equational lemma for `topLISVec`. -/
theorem topLISVec_eq {n : ℕ} (w : ℕ) (M : Fin n ≃. Fin n) (x : Fin n) :
    topLISVec w M x = wvec3 (encodeNatWord w x.val) (encodeNatWord w 0)
      (encodeNatWord w (Option.elim (M x) n Fin.val)) := by
  unfold topLISVec; rfl

private lemma lisLevelState_top_eq {n K w : ℕ} (hK : n ≤ 2 ^ K)
    (π : Equiv.Perm (Fin n)) (x : Fin n) :
    lisLevelState π K w x = topLISVec w (intervalLISMat π 0 n (by omega)) x := by
  have hn : 1 ≤ n := Nat.succ_le_of_lt (Nat.pos_of_ne_zero fun h0 ↦ by subst h0; exact Fin.elim0 x)
  rcases lisLevelMat_top hn hK π with ⟨hbc, hpos, hmat⟩
  have hdiv_all : ∀ y : Fin n, (π y).val / 2 ^ K = 0 := fun y ↦
    Nat.div_eq_of_lt (lt_of_lt_of_le (π y).isLt hK)
  have hpos_x : lisLevelPos π K x = x := by
    refine perm_eq_refl_of_strictMono (lisLevelPos π K) (fun a b hab ↦ ?_) x
    have hkey := lisLevelPos_strictMono_key π K hab
    rw [hdiv_all, hdiv_all] at hkey
    rcases hkey with hlt | ⟨_, hlt⟩
    · exact absurd hlt (lt_irrefl 0)
    · exact hlt
  have hdiv0 : (π x).val / 2 ^ K = 0 := hdiv_all x
  rw [lisLevelState_eq, topLISVec_eq, hpos_x, hdiv0]
  congr 1
  let P := lisLevelPart π K
  have hx := (P.blockOf_spec x).2.2
  conv_lhs => rw [← hx, blockSubPermCol_globalIdx]
  have hblk0 : (P.blockOf x).val = 0 := by
    have h := lisLevelPos_bucket_eq π K x
    rw [hpos_x, hdiv0] at h; exact h.symm
  have hst0 : P.blockStart (P.blockOf x) = 0 := by
    rw [blockPartition_blockStart_eq_sum_take P (lisLevelPart_sizes_pos π K), hblk0]; simp
  have hloc : (P.localIdx x).val = x.val := by
    have hv := congrArg Fin.val hx
    rw [P.globalIdx_val, hst0, zero_add] at hv; exact hv
  have hlen0 : (lisLevelPosList π K 0).length = n := by rw [hpos, List.length_finRange]
  have hsz_eq : (lisLevelPosList π K (P.blockOf x).val).length = n := by
    rw [hblk0]; exact hlen0
  have hcast_eq : lisLevelBlockMat π K (P.blockOf x) (P.localIdx x) =
      (lisLevelMat π K 0 ⟨x.val, by omega⟩).map
        fun c ↦ ⟨c.val, by
          have hc : c.val < n := by have := c.isLt; omega
          rw [lisLevelPart_sizes_getElem, hblk0]; omega⟩ := by
    rw [lisLevelBlockMat_eq, pequivCast_apply]
    have harg : (lisLevelMat π K (P.blockOf x).val)
          ⟨(P.localIdx x).val, by rw [← lisLevelPart_sizes_getElem]; exact (P.localIdx x).isLt⟩ =
        (lisLevelMat π K 0 ⟨x.val, by omega⟩).map
          fun c ↦ ⟨c.val, by have := c.isLt; omega⟩ := by
      have hcongr : ∀ {t₁ t₂ : ℕ} (ht : t₁ = t₂)
          (r₁ : Fin (lisLevelPosList π K t₁).length) (r₂ : Fin (lisLevelPosList π K t₂).length),
          r₁.val = r₂.val →
          lisLevelMat π K t₁ r₁ =
            (lisLevelMat π K t₂ r₂).map fun c ↦ ⟨c.val, by subst ht; exact c.isLt⟩ := by
        intro t₁ t₂ ht r₁ r₂ hr; subst ht
        have : r₁ = r₂ := Fin.ext hr
        subst this; simp
      exact hcongr hblk0 _ _ hloc
    rw [harg, Option.map_map]
    refine Option.map_congr fun c _ ↦ Fin.ext rfl
  rw [hcast_eq]
  cases hM : intervalLISMat π 0 n (by omega) x with
  | none =>
    cases hL : lisLevelMat π K 0 ⟨x.val, by omega⟩ with
    | none => rfl
    | some c =>
      have hc_lt : c.val < n := by have := c.isLt; omega
      have hsome := (hmat x ⟨c.val, hc_lt⟩).mpr hL
      rw [hM] at hsome; cases hsome
  | some c =>
    have hL := (hmat x c).mp hM
    rw [hL]
    simp only [Option.map_some, Option.elim_some]
    congr 1
    change (P.globalIdx (P.blockOf x) _).val = c.val
    rw [P.globalIdx_val, hst0, zero_add]

/-- Exact correctness and local space bound for `lisTreeCoreProto` (`n ≤ 2 ^ K`). -/
theorem lisTreeCore_correct_and_space {n H G qG b T B L w K : ℕ}
    (hH4 : 4 ≤ H) (hG_eq : G = H ^ 10) (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ c ≤ H)
    (hgrid : cs ≠ [] → b = qG * G ∧ 1 ≤ qG ∧ qG ≤ 1024 ∧ 1024 ≤ H ^ 5)
    (hn : n ≤ cs.prod * b) (hmL : cs.prod ≤ B ^ L) (hK : n ≤ 2 ^ K)
    (hnT : cs ≠ [] → cs.prod * b < H ^ T)
    (h10 : 10 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w) (hHT_w : H ^ T < 2 ^ w)
    (h25n_w : 25 * (cs.prod * b) + 2 < 2 ^ w)
    (hS_w : lisTreeCoreSpace B L b cs.length < 2 ^ w)
    (a : Fin n → Fin (2 ^ w)) :
    let hcs2 : ∀ c ∈ cs, 2 ≤ c := fun c hc ↦ (hcs c hc).1
    let init : Fin cs.prod → List (Fin (2 ^ w)) := distArray b a
    let Q := lisTreeCoreProto n H G qG b T B L w K cs hcs2
    let R := lisTreeCoreRounds L T cs.length K
    let S := lisTreeCoreSpace B L b cs.length
    let M := intervalLISMat (tieBreakRank a) 0 n (by omega)
    (∀ u : Fin cs.prod, Q.run init R u = (distArray b (topLISVec w M) u).flatMap WVec.toList) ∧
    Q.RespectsSpace init R S := by
  intro hcs2 init Q R S M
  let m := cs.prod
  let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs2 c hc)
  have hm_pos : 0 < m := prod_pos_of_ge_one cs hcs1
  have h1 : 1 < 2 ^ w := by omega
  have h2b_w : 2 * b < 2 ^ w := by
    have : 2 * b ≤ 2 * (m * b) := Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left b hm_pos)
    dsimp only [m] at this ⊢; omega
  have hn_w : n + 1 < 2 ^ w := by omega
  have hcs2b : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b := fun c hc ↦ by
    have hne : cs ≠ [] := fun hnil ↦ by subst hnil; cases hc
    rcases hgrid hne with ⟨hbEq, hqG, _, _⟩
    rcases hcs c hc with ⟨hc2, hcH⟩
    refine ⟨hc2, ?_⟩
    have hc2_le : c ^ 2 ≤ G := by
      rw [hG_eq]
      calc c ^ 2 ≤ H ^ 2 := Nat.pow_le_pow_left hcH 2
        _ ≤ H ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
    have hG_le : G ≤ b := by rw [hbEq]; exact Nat.le_mul_of_pos_left G hqG
    omega
  let st : ℕ → Fin m → List (Fin (2 ^ w)) := fun d u ↦
    (distArray b (lisLevelState (tieBreakRank a) d w) u).flatMap WVec.toList
  have hinit := tieBreakInit_correct_and_space hb cs hcs2b hn h1 h2b_w hn_w a
  have hinit_run : (tieBreakInitProto n b w cs hcs1).run init (tieBreakInitRounds cs.length) =
      st 0 := funext hinit.1
  have hinit_sp : (tieBreakInitProto n b w cs hcs1).RespectsSpace init
      (tieBreakInitRounds cs.length) S :=
    MPCProtocol.respectsSpace_mono hinit.2 (by
      dsimp only [S, lisTreeCoreSpace, tieBreakInitSpace]
      rw [lisTreeStepSpace_eq, lisTreeRelabelSpace_eq]; omega)
  have hiter := iterateProto_run_and_space (lisTreeStepProto n H G qG b T B L w cs hcs2)
    (lisTreeStepRounds L T cs.length) S K st
    (fun u ↦ by
      dsimp only [st, S, lisTreeCoreSpace]; rw [lisTreeStepSpace_eq, lisTreeRelabelSpace_eq]
      rw [length_flatMap_wvec]
      have := distArray_length_le hb (lisLevelState (tieBreakRank a) 0 w) u; omega)
    (fun d _ ↦ lisTreeStep_correct_and_space hH4 hG_eq hb hB hL cs hcs hgrid hn hmL hnT
      h10 hL_w hB_w hHT_w h25n_w hS_w (tieBreakRank a) d)
  have htop_eq : st K = fun u ↦ (distArray b (topLISVec w M) u).flatMap WVec.toList :=
    funext fun u ↦ by
      dsimp only [st]; congr 1
      have hfn : lisLevelState (tieBreakRank a) K w = topLISVec w M :=
        funext fun x ↦ lisLevelState_top_eq hK (tieBreakRank a) x
      rw [hfn]
  refine ⟨fun u ↦ ?_, ?_⟩
  · dsimp only [Q, R, lisTreeCoreRounds]; unfold lisTreeCoreProto
    rw [MPCProtocol.run_seq, hinit_run, hiter.1 u, htop_eq]
  · dsimp only [Q, R, lisTreeCoreRounds]; unfold lisTreeCoreProto
    refine MPCProtocol.respectsSpace_seq hinit_sp ?_
    rw [hinit_run]; exact hiter.2

/-- Round count of `extractSemilocalLISProto` for fanout schedule length `d`. -/
@[expose] def extractSemilocalLISRounds (d : ℕ) : ℕ :=
  colSortRounds d + 7

/-- Equational formula for `extractSemilocalLISRounds`. -/
theorem extractSemilocalLISRounds_eq (d : ℕ) :
    extractSemilocalLISRounds d = colSortRounds d + 7 := by rfl

/-- Local space bound of `extractSemilocalLISProto` for block size `b`. -/
@[expose] def extractSemilocalLISSpace (b : ℕ) : ℕ :=
  12 * b

/-- `(colSortRounds cs.length + 7)`-round deterministic MPC protocol extracting canonical
`subPermDistWords b w M` from `distArray b (topLISVec w M)`. -/
def extractSemilocalLISProto (n b w : ℕ) (cs : List ℕ) (hcs1 : ∀ c ∈ cs, 1 ≤ c) :
    MPCProtocol cs.prod (Fin (2 ^ w)) :=
  let m := cs.prod
  let z := encodeNatWord w 0
  let e0 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let vs := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    (vs.filterMap fun v ↦
      if (v.toList.getD 2 z).val < n then
        some (wvec2 (v.toList.getD 0 z) (v.toList.getD 2 z))
      else none).flatMap WVec.toList
  let e1 : MPCProtocol m (Fin (2 ^ w)) := fwSortWVec 2 (2 * b) w (by decide) cs hcs1
  let e2 : MPCProtocol m (Fin (2 ^ w)) := route2bToBPartialProto 2 m b w (by decide)
  e0.seq 1 (e1.seq (colSortRounds cs.length + 4) e2)

/-- Exact correctness and local space bound for `extractSemilocalLISProto`. -/
theorem extractSemilocalLIS_correct_and_space {n b w : ℕ} (hb : 0 < b)
    (cs : List ℕ) (hcs : ∀ c ∈ cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * b)
    (hn : n ≤ cs.prod * b) (h1 : 1 < 2 ^ w) (h2b_w : 2 * b < 2 ^ w) (hn_w : n + 1 < 2 ^ w)
    (M : Fin n ≃. Fin n) :
    let hcs1 : ∀ c ∈ cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs c hc).1
    let init : Fin cs.prod → List (Fin (2 ^ w)) := fun u ↦
      (distArray b (topLISVec w M) u).flatMap WVec.toList
    (∀ u : Fin cs.prod,
      (extractSemilocalLISProto n b w cs hcs1).run init (extractSemilocalLISRounds cs.length) u =
        subPermDistWords b w M u) ∧
    (extractSemilocalLISProto n b w cs hcs1).RespectsSpace init
      (extractSemilocalLISRounds cs.length) (extractSemilocalLISSpace b) := by
  intro hcs1 init
  let m := cs.prod
  let z := encodeNatWord w 0
  let S := extractSemilocalLISSpace b
  have h2b_pos : 0 < 2 * b := by omega
  have h2b_even : 2 ∣ 2 * b := ⟨b, rfl⟩
  have hb_w : b < 2 ^ w := by omega
  let e0 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let vs := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    (vs.filterMap fun v ↦
      if (v.toList.getD 2 z).val < n then
        some (wvec2 (v.toList.getD 0 z) (v.toList.getD 2 z))
      else none).flatMap WVec.toList
  let e1 : MPCProtocol m (Fin (2 ^ w)) := fwSortWVec 2 (2 * b) w (by decide) cs hcs1
  let e2 : MPCProtocol m (Fin (2 ^ w)) := route2bToBPartialProto 2 m b w (by decide)
  let filtF : WVec w 3 → Option (WVec w 2) := fun v ↦
    if (v.toList.getD 2 z).val < n then
      some (wvec2 (v.toList.getD 0 z) (v.toList.getD 2 z))
    else none
  let xs : Fin m → List (WVec w 2) := fun u ↦ (distArray b (topLISVec w M) u).filterMap filtF
  let nz := subPermNonzeros M
  let sortedM : Fin nz.length → WVec w 2 := fun i ↦
    wvec2 (encodeNatWord w (nz[i.val]).1.val) (encodeNatWord w (nz[i.val]).2.val)
  let st1 : Fin m → List (Fin (2 ^ w)) := fun u ↦ (xs u).flatMap WVec.toList
  let st2 : Fin m → List (Fin (2 ^ w)) := fun u ↦ (distArray (2 * b) sortedM u).flatMap WVec.toList
  have hxs_len : ∀ u, (xs u).length ≤ b := fun u ↦
    le_trans (List.length_filterMap_le filtF _) (distArray_length_le hb _ u)
  have he0_run : e0.run init 1 = st1 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [init, st1, xs, filtF]
    rw [decodeStream_wvec (by decide)]
  have he0_sp : e0.RespectsSpace init 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [init, S, extractSemilocalLISSpace]; rw [length_flatMap_wvec]
        have := distArray_length_le hb (topLISVec w M) u; omega)
      (fun u ↦ by
        have h' := congrFun he0_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st1, S, extractSemilocalLISSpace]; rw [length_flatMap_wvec]
        have := hxs_len u; omega)
  have hflat : (List.finRange m).flatMap xs =
      (nz.map fun p ↦ wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)) := by
    dsimp only [xs]
    rw [← List.filterMap_flatMap, distArray_flatMap_eq hb hn, List.ofFn_eq_map,
      List.filterMap_map]
    have hstep : ((List.finRange n).filterMap (filtF ∘ topLISVec w M)) =
        (List.finRange n).filterMap fun x ↦
          (M x).map fun c ↦ wvec2 (encodeNatWord w x.val) (encodeNatWord w c.val) := by
      refine List.filterMap_congr fun x _ ↦ ?_
      dsimp only [Function.comp_apply, filtF]
      rw [topLISVec_eq, wvec3_getD_0, wvec3_getD_2]
      cases hMx : M x with
      | none =>
        have hn_lt : n < 2 ^ w := by omega
        simp [encodeNatWord_val hn_lt]
      | some c =>
        have hc_lt : c.val < 2 ^ w := lt_trans c.isLt (by omega)
        simp [encodeNatWord_val hc_lt, c.isLt]
    rw [hstep]
    have hn_lt : n < 2 ^ w := by omega
    have hnd1 : ((List.finRange n).filterMap fun x ↦
        (M x).map fun c ↦ wvec2 (encodeNatWord w x.val) (encodeNatWord w c.val)).Nodup := by
      refine List.Nodup.filterMap ?_ (List.nodup_finRange n)
      intro x y v hx hy
      simp only [Option.mem_def, Option.map_eq_some_iff] at hx hy
      rcases hx with ⟨cx, _, hxv⟩; rcases hy with ⟨cy, _, hyv⟩
      have h0 := congrArg (fun a : WVec w 2 ↦ (a.toList.getD 0 z).val) (hxv.trans hyv.symm)
      rw [wvec2_getD_0, wvec2_getD_0, encodeNatWord_val (lt_trans x.isLt hn_lt),
        encodeNatWord_val (lt_trans y.isLt hn_lt)] at h0
      exact Fin.ext h0
    have hnd2 : (nz.map fun p ↦
        wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)).Nodup := by
      rw [List.nodup_map_iff_inj_on (subPermNonzeros_spec M).2.2.1]
      intro p _ q _ hEq
      have h0 := congrArg (fun a : WVec w 2 ↦ (a.toList.getD 0 z).val) hEq
      have h1' := congrArg (fun a : WVec w 2 ↦ (a.toList.getD 1 z).val) hEq
      rw [wvec2_getD_0, wvec2_getD_0, encodeNatWord_val (lt_trans p.1.isLt hn_lt),
        encodeNatWord_val (lt_trans q.1.isLt hn_lt)] at h0
      rw [wvec2_getD_1, wvec2_getD_1, encodeNatWord_val (lt_trans p.2.isLt hn_lt),
        encodeNatWord_val (lt_trans q.2.isLt hn_lt)] at h1'
      exact Prod.ext (Fin.ext h0) (Fin.ext h1')
    have hpw1 : ((List.finRange n).filterMap fun x ↦
        (M x).map fun c ↦ wvec2 (encodeNatWord w x.val) (encodeNatWord w c.val)).Pairwise
          (· < ·) := by
      have hpw_fr : (List.finRange n).Pairwise (· < ·) :=
        List.pairwise_iff_getElem.mpr fun i j _ _ hij ↦ by simpa using hij
      refine List.Pairwise.filterMap (f := fun x : Fin n ↦
          (M x).map fun c ↦ wvec2 (encodeNatWord w x.val) (encodeNatWord w c.val)) ?_ hpw_fr
      intro x y hxy v₁ h1' v₂ h2'
      rw [Option.map_eq_some_iff] at h1' h2'
      rcases h1' with ⟨c₁, _, rfl⟩; rcases h2' with ⟨c₂, _, rfl⟩
      rw [wvec2_lt_iff, Prod.Lex.lt_iff]
      left
      simp only [ofLex_toLex, encodeNatWord_val (lt_trans x.isLt hn_lt),
        encodeNatWord_val (lt_trans y.isLt hn_lt)]
      exact hxy
    have hpw2 : (nz.map fun p ↦
        wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)).Pairwise (· < ·) := by
      rw [List.pairwise_map]
      exact (subPermNonzeros_spec M).2.1.imp fun {p q} hpq ↦ by
        rw [wvec2_lt_iff, Prod.Lex.lt_iff]; left
        simp only [ofLex_toLex, encodeNatWord_val (lt_trans p.1.isLt hn_lt),
          encodeNatWord_val (lt_trans q.1.isLt hn_lt)]
        exact hpq
    have hperm : ((List.finRange n).filterMap fun x ↦
        (M x).map fun c ↦ wvec2 (encodeNatWord w x.val) (encodeNatWord w c.val)).Perm
        (nz.map fun p ↦ wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)) := by
      refine (List.perm_ext_iff_of_nodup hnd1 hnd2).mpr fun v ↦ ?_
      rw [List.mem_filterMap, List.mem_map]
      constructor
      · rintro ⟨x, _, hv⟩
        rw [Option.map_eq_some_iff] at hv
        rcases hv with ⟨c, hMc, rfl⟩
        exact ⟨(x, c), (subPermNonzeros_spec M).1 _ |>.mpr hMc, rfl⟩
      · rintro ⟨⟨x, c⟩, hmem, rfl⟩
        exact ⟨x, List.mem_finRange _, Option.map_eq_some_iff.mpr
          ⟨c, (subPermNonzeros_spec M).1 _ |>.mp hmem, rfl⟩⟩
    exact hperm.eq_of_pairwise (fun _ _ _ _ h1' h2' ↦ absurd (lt_trans h1' h2') (lt_irrefl _))
      hpw1 hpw2
  have hsort := fwSortWVec_correct_and_space (k := 2) (b_sort := 2 * b) (w := w) (by decide)
    h2b_pos h2b_even h1 h2b_w cs hcs xs (fun u ↦ le_trans (hxs_len u) (by omega))
  have hperm_flat : ((List.finRange m).flatMap xs).Perm
      (nz.map fun p ↦ wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val)) := by
    rw [hflat]
  have hms := mergeSort_perm_eq_of_pairwise_le hperm_flat
    (subPermNonzeros_wvec2_pairwise_le (by omega) M)
  have he1_run : e1.run st1 (colSortRounds cs.length + 4) = st2 := funext fun u ↦ by
    rw [hsort.1 u]; dsimp only [st2]; congr 1
    have hlen_eq : (((List.finRange m).flatMap xs).mergeSort
        (fun x y ↦ decide (x ≤ y))).length = nz.length := by rw [hms, List.length_map]
    rw [distArray_eq_drop_take h2b_pos, distArray_eq_drop_take h2b_pos]
    congr 2
    refine List.ext_getElem (by rw [List.length_ofFn, List.length_ofFn]; exact hlen_eq)
      fun i h1' h2' ↦ ?_
    simp only [List.getElem_ofFn]
    have hget : (((List.finRange m).flatMap xs).mergeSort
        (fun x y ↦ decide (x ≤ y)))[i]'(by simpa using h1') =
      (nz.map fun p ↦ wvec2 (encodeNatWord w p.1.val) (encodeNatWord w p.2.val))[i]'(by
        simpa using h2') := by congr 1
    rw [hget, List.getElem_map]
  have he1_sp : e1.RespectsSpace st1 (colSortRounds cs.length + 4) S :=
    MPCProtocol.respectsSpace_mono hsort.2 (by dsimp only [S, extractSemilocalLISSpace]; omega)
  have hnz_le : nz.length ≤ m * b :=
    le_trans (le_trans (subPermNonzeros_spec M).2.2.2 (min_le_left ..)) hn
  have hr2 := route2bToBPartial_correct_and_space (k := 2) (m := m) (b := b) (w := w)
    (len := nz.length) (by decide) hb hb_w hnz_le sortedM
  have he2_run : e2.run st2 2 = subPermDistWords b w M := funext fun u ↦ by
    rw [hr2.1 u, subPermDistWords_eq_flatMap]
  have he2_sp : e2.RespectsSpace st2 2 S :=
    MPCProtocol.respectsSpace_mono hr2.2 (by dsimp only [S, extractSemilocalLISSpace]; omega)
  have hR_eq : extractSemilocalLISRounds cs.length = 1 + ((colSortRounds cs.length + 4) + 2) := by
    dsimp only [extractSemilocalLISRounds]; omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hR_eq]; unfold extractSemilocalLISProto
    change (e0.seq 1 (e1.seq (colSortRounds cs.length + 4) e2)).run init _ u = _
    rw [MPCProtocol.run_seq, he0_run, MPCProtocol.run_seq, he1_run, he2_run]
  · rw [hR_eq]; unfold extractSemilocalLISProto
    change (e0.seq 1 (e1.seq (colSortRounds cs.length + 4) e2)).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq he0_sp ?_; rw [he0_run]
    refine MPCProtocol.respectsSpace_seq he1_sp ?_; rw [he1_run]
    exact he2_sp

/-- Round count of `extractGlobalLISProto` for tree depth `L`. -/
@[expose] def extractGlobalLISRounds (L : ℕ) : ℕ :=
  4 * L + 13

/-- Local space bound of `extractGlobalLISProto`. -/
@[expose] def extractGlobalLISSpace (B L b : ℕ) : ℕ :=
  7 * ((L + 1) * B + 2) + 4 * b

/-- `(4 * L + 13)`-round deterministic MPC protocol computing `[encodeNatWord w (n - nnz(M))]` on
every machine from `distArray b (topLISVec w M)`. -/
def extractGlobalLISProto (n m B L w : ℕ) (hm : 0 < m) : MPCProtocol m (Fin (2 ^ w)) :=
  let z := encodeNatWord w 0
  let g0 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let vs := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    let cnt := (vs.filter fun v ↦ decide ((v.toList.getD 2 z).val < n)).length
    [encodeNatWord w cnt]
  let g1 : MPCProtocol m (Fin (2 ^ w)) := fwBroadcastTotalProto m B L w hm
  let g2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    [encodeNatWord w (n - (mem.getD 0 z).val)]
  g0.seq 1 (g1.seq (4 * L + 11) g2)

/-- Exact correctness and local space bound for `extractGlobalLISProto`. -/
theorem extractGlobalLIS_correct_and_space {n m b B L w : ℕ}
    (hm : 0 < m) (hb : 0 < b) (hB : 0 < B) (hL : 1 ≤ L) (hmL : m ≤ B ^ L) (hn : n ≤ m * b)
    (h2 : 2 < 2 ^ w) (hL_w : L < 2 ^ w) (hB_w : B < 2 ^ w) (hn_w : n + 1 < 2 ^ w)
    (M : Fin n ≃. Fin n) :
    let init : Fin m → List (Fin (2 ^ w)) := fun u ↦
      (distArray b (topLISVec w M) u).flatMap WVec.toList
    let nnz := (Finset.univ.filter fun r : Fin n ↦ (M r).isSome).card
    (∀ u : Fin m,
      (extractGlobalLISProto n m B L w hm).run init (extractGlobalLISRounds L) u =
        [encodeNatWord w (n - nnz)]) ∧
    (extractGlobalLISProto n m B L w hm).RespectsSpace init
      (extractGlobalLISRounds L) (extractGlobalLISSpace B L b) := by
  intro init nnz
  let z := encodeNatWord w 0
  let S := extractGlobalLISSpace B L b
  let g0 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    let vs := decodeStream 3 (by decide) (WVec.ofList? 3) mem
    let cnt := (vs.filter fun v ↦ decide ((v.toList.getD 2 z).val < n)).length
    [encodeNatWord w cnt]
  let g1 : MPCProtocol m (Fin (2 ^ w)) := fwBroadcastTotalProto m B L w hm
  let g2 : MPCProtocol m (Fin (2 ^ w)) := MPCProtocol.localStep fun _ mem ↦
    [encodeNatWord w (n - (mem.getD 0 z).val)]
  let cntF : Fin m → ℕ := fun u ↦
    ((distArray b (topLISVec w M) u).filter fun v ↦ decide ((v.toList.getD 2 z).val < n)).length
  let st1 : Fin m → List (Fin (2 ^ w)) := fun u ↦ [encodeNatWord w (cntF u)]
  have hg0_run : g0.run init 1 = st1 := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [init, st1, cntF]
    rw [decodeStream_wvec (by decide)]
  have hg0_sp : g0.RespectsSpace init 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by
        dsimp only [init, S, extractGlobalLISSpace]; rw [length_flatMap_wvec]
        have := distArray_length_le hb (topLISVec w M) u; omega)
      (fun u ↦ by
        have h' := congrFun hg0_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [st1, S, extractGlobalLISSpace]; simp; omega)
  have htot : ((List.finRange m).map cntF).sum = nnz := by
    have hfl : ((List.finRange m).map cntF).sum =
        (((List.finRange m).flatMap (distArray b (topLISVec w M))).filter
          fun v ↦ decide ((v.toList.getD 2 z).val < n)).length := by
      dsimp only [cntF]
      rw [List.filter_flatMap, List.length_flatMap]
    rw [hfl, distArray_flatMap_eq hb hn, List.ofFn_eq_map, List.filter_map, List.length_map]
    have hpred : ((fun v : WVec w 3 ↦ decide ((v.toList.getD 2 z).val < n)) ∘ topLISVec w M) =
        fun x : Fin n ↦ (M x).isSome := funext fun x ↦ by
      dsimp only [Function.comp_apply]
      rw [topLISVec_eq, wvec3_getD_2]
      cases hMx : M x with
      | none => simp [encodeNatWord_val (by omega : n < 2 ^ w)]
      | some c =>
        have hc_w : c.val < 2 ^ w := lt_trans c.isLt (by omega)
        simp [encodeNatWord_val hc_w]
    rw [hpred]
    have hcard : ((List.finRange n).filter fun x : Fin n ↦ (M x).isSome).length =
        (Finset.univ.filter fun x : Fin n ↦ (M x).isSome).card := by
      have hnd : ((List.finRange n).filter fun x : Fin n ↦ (M x).isSome).Nodup :=
        (List.nodup_finRange n).filter _
      rw [← List.toFinset_card_of_nodup hnd]
      congr 1; ext x; simp
    exact hcard
  have hnnz_lt : ((List.finRange m).map cntF).sum < 2 ^ w := by
    rw [htot]
    have hle : nnz ≤ n := by
      calc nnz ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le ..
        _ = n := Fintype.card_fin n
    omega
  have hbcast := fwBroadcastTotal_correct_and_space hm hB hL hmL h2 hL_w hB_w cntF hnnz_lt
  let st2 : Fin m → List (Fin (2 ^ w)) := fun _ ↦ [encodeNatWord w nnz]
  have hg1_run : g1.run st1 (4 * L + 11) = st2 := funext fun u ↦ by
    rw [hbcast.1 u, htot]
  have hg1_sp : g1.RespectsSpace st1 (4 * L + 11) S :=
    MPCProtocol.respectsSpace_mono hbcast.2 (by dsimp only [S, extractGlobalLISSpace]; omega)
  have hg2_run : g2.run st2 1 = fun _ ↦ [encodeNatWord w (n - nnz)] := funext fun u ↦ by
    rw [MPCProtocol.run_localStep]; dsimp only [st2]
    have hnnz_w : nnz < 2 ^ w := by rwa [htot] at hnnz_lt
    simp [encodeNatWord_val hnnz_w]
  have hg2_sp : g2.RespectsSpace st2 1 S :=
    MPCProtocol.respectsSpace_localStep _ _ _
      (fun u ↦ by dsimp only [st2, S, extractGlobalLISSpace]; simp; omega)
      (fun u ↦ by
        have h' := congrFun hg2_run u; rw [MPCProtocol.run_localStep] at h'; rw [h']
        dsimp only [S, extractGlobalLISSpace]; simp; omega)
  have hR_eq : extractGlobalLISRounds L = 1 + ((4 * L + 11) + 1) := by
    dsimp only [extractGlobalLISRounds]; omega
  refine ⟨fun u ↦ ?_, ?_⟩
  · rw [hR_eq]; unfold extractGlobalLISProto
    change (g0.seq 1 (g1.seq (4 * L + 11) g2)).run init _ u = _
    rw [MPCProtocol.run_seq, hg0_run, MPCProtocol.run_seq, hg1_run, hg2_run]
  · rw [hR_eq]; unfold extractGlobalLISProto
    change (g0.seq 1 (g1.seq (4 * L + 11) g2)).RespectsSpace init _ S
    refine MPCProtocol.respectsSpace_seq hg0_sp ?_; rw [hg0_run]
    refine MPCProtocol.respectsSpace_seq hg1_sp ?_; rw [hg1_run]
    exact hg2_sp

end LISTreeCoreAndExtract

section MainLISTheorems

/-- `O_δ(1)` round multiplier for `cor_main_semilocal_lis` and `thm_main_lis`. -/
noncomputable def lisConstRounds (δ : ℝ) : ℕ :=
  let D := scaleDepthBound δ
  tieBreakInitRounds D + lisTreeStepRounds (D + 1) (D + 16) D +
    max (extractSemilocalLISRounds D) (extractGlobalLISRounds (D + 1))

/-- Equational unfolding lemma for `lisConstRounds`. -/
theorem lisConstRounds_eq (δ : ℝ) :
    lisConstRounds δ =
      let D := scaleDepthBound δ
      tieBreakInitRounds D + lisTreeStepRounds (D + 1) (D + 16) D +
        max (extractSemilocalLISRounds D) (extractGlobalLISRounds (D + 1)) := by rfl

/-- `O_δ(1)` local-space coefficient for `cor_main_semilocal_lis` and `thm_main_lis`. -/
noncomputable def lisConstSpace (δ : ℝ) : ℕ :=
  let D := scaleDepthBound δ
  let N0 := scaleSmallBound δ
  4 * unitMongeConstSpace δ + (1200 * (D + 2) + 1500) * max 2 N0

/-- `O_δ(1)` word-width coefficient for `cor_main_semilocal_lis` and `thm_main_lis`. -/
noncomputable def lisWordCoeff (δ : ℝ) : ℕ :=
  2 * unitMongeWordCoeff δ + 16

/-- Equational unfolding lemma for `lisWordCoeff`. -/
theorem lisWordCoeff_eq (δ : ℝ) : lisWordCoeff δ = 2 * unitMongeWordCoeff δ + 16 := by rfl

/-- Shared schedule and word-capacity bundle for `lisTreeCoreProto` at scale `N ≥ 1` (`n ≤ N`). -/
theorem lisTreeSchedule_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1) {N : ℕ} (hN : 1 ≤ N) :
    let sch := chooseScaleSchedule δ hδ0 hδ1 N hN
    let D := scaleDepthBound δ
    let L := D + 1
    let l := Nat.log 2 (N + 2) + 1
    let w := lisWordCoeff δ * l
    lisTreeCoreSpace sch.H L sch.b sch.cs.length ≤ lisConstSpace δ * ⌈(N : ℝ) ^ (1 - δ)⌉₊ ∧
    extractGlobalLISSpace sch.H L sch.b ≤ lisTreeCoreSpace sch.H L sch.b sch.cs.length ∧
    extractSemilocalLISSpace sch.b ≤ lisTreeCoreSpace sch.H L sch.b sch.cs.length ∧
    lisTreeCoreSpace sch.H L sch.b sch.cs.length < 2 ^ w ∧
    10 * lisTreeCoreSpace sch.H L sch.b sch.cs.length + 100 * sch.b < 2 ^ w := by
  intro sch D L l w
  have hspec := chooseScaleSchedule_spec hδ0 hδ1 hN
  let N0 := scaleSmallBound δ
  have hl_ge : 2 ≤ l := by
    have h1 : 2 ^ 1 ≤ N + 2 := by omega
    have h2 := Nat.log_mono_right (b := 2) h1
    rw [Nat.log_pow (show 1 < 2 by decide)] at h2
    dsimp only [l]; omega
  have hcap0 := unitMongeSchedule_word_capacity hδ0 hδ1 hN
    (le_refl (unitMongeWordCoeff δ * l))
  have hlen_le : sch.cs.length ≤ D := hspec.1
  have hH_le_5b : sch.H ≤ 5 * sch.b := by
    have := hspec.2.2.2.1; have := sch.hb; dsimp only [sch] at *; omega
  have hLH_le : (L + 1) * sch.H ≤ 5 * (D + 2) * sch.b := by
    calc (L + 1) * sch.H ≤ (D + 2) * (5 * sch.b) :=
          Nat.mul_le_mul (by dsimp only [L]; omega) hH_le_5b
      _ = 5 * (D + 2) * sch.b := by ring
  have hceil_pos : 1 ≤ ⌈(N : ℝ) ^ (1 - δ)⌉₊ :=
    Nat.ceil_pos.mpr (Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < N by omega)) _)
  have hstep_le : lisTreeCoreSpace sch.H L sch.b sch.cs.length ≤
      lisConstSpace δ * ⌈(N : ℝ) ^ (1 - δ)⌉₊ := by
    have hb_le : sch.b ≤ max 2 N0 * ⌈(N : ℝ) ^ (1 - δ)⌉₊ := hspec.2.2.1
    have hunit_le : unitMongeRecSpace sch.H L sch.b sch.cs.length ≤
        unitMongeConstSpace δ * ⌈(N : ℝ) ^ (1 - δ)⌉₊ := hcap0.2.2.2.2.2.2.2
    have hrem : 228 * ((L + 1) * sch.H) + 620 * sch.b + 836 ≤
        (1200 * (D + 2) + 1500) * sch.b := by
      have h1 : 228 * ((L + 1) * sch.H) ≤ 1140 * (D + 2) * sch.b := by
        calc 228 * ((L + 1) * sch.H) ≤ 228 * (5 * (D + 2) * sch.b) :=
              Nat.mul_le_mul_left 228 hLH_le
          _ = 1140 * (D + 2) * sch.b := by ring
      have h2 : (1200 * (D + 2) + 1500) * sch.b =
          1200 * (D + 2) * sch.b + 1500 * sch.b := by ring
      have := sch.hb
      have : 1140 * (D + 2) * sch.b ≤ 1200 * (D + 2) * sch.b := by
        exact Nat.mul_le_mul_right sch.b (Nat.mul_le_mul_right (D + 2) (by omega))
      omega
    have hrem2 : (1200 * (D + 2) + 1500) * sch.b ≤
        (1200 * (D + 2) + 1500) * max 2 N0 * ⌈(N : ℝ) ^ (1 - δ)⌉₊ := by
      calc (1200 * (D + 2) + 1500) * sch.b
          ≤ (1200 * (D + 2) + 1500) * (max 2 N0 * ⌈(N : ℝ) ^ (1 - δ)⌉₊) :=
              Nat.mul_le_mul_left _ hb_le
        _ = (1200 * (D + 2) + 1500) * max 2 N0 * ⌈(N : ℝ) ^ (1 - δ)⌉₊ := by ring
    have hExpand : lisConstSpace δ * ⌈(N : ℝ) ^ (1 - δ)⌉₊ =
        4 * (unitMongeConstSpace δ * ⌈(N : ℝ) ^ (1 - δ)⌉₊) +
        (1200 * (D + 2) + 1500) * max 2 N0 * ⌈(N : ℝ) ^ (1 - δ)⌉₊ := by
      dsimp only [lisConstSpace, D, N0]; ring
    dsimp only [lisTreeCoreSpace] at *
    simp only [lisTreeStepSpace_eq, batchedBlockBoxdotSpace_eq, batchedExtSpace_eq,
      segBitScanSpace_eq, blockBoundsSpace_eq, lisTreeRelabelSpace_eq] at *
    dsimp only [sch, D, L] at hunit_le hrem hrem2 hExpand ⊢
    omega
  have h10S_lt : 10 * lisTreeCoreSpace sch.H L sch.b sch.cs.length + 100 * sch.b < 2 ^ w := by
    let wU := unitMongeWordCoeff δ * l
    have h2wU_pos : 1 ≤ 2 ^ wU := Nat.one_le_two_pow
    have h2w_ge : 2 ^ 32 * (2 ^ wU * 2 ^ wU) ≤ 2 ^ w := by
      have hw_gap : 32 + (wU + wU) ≤ w := by
        have hdef : lisWordCoeff δ * l = 2 * (unitMongeWordCoeff δ * l) + 16 * l := by
          dsimp only [lisWordCoeff]; ring
        dsimp only [w, wU]; omega
      calc 2 ^ 32 * (2 ^ wU * 2 ^ wU) = 2 ^ (32 + (wU + wU)) := by
            rw [← pow_add, ← pow_add]
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by omega) hw_gap
    have hunit_lt : unitMongeRecSpace sch.H L sch.b sch.cs.length < 2 ^ wU := hcap0.2.2.2.2.2.1
    have hL_lt : L < 2 ^ wU := hcap0.2.1
    have hH_lt : sch.H < 2 ^ wU := hcap0.2.2.1
    have hb_lt : sch.b < 2 ^ wU := by
      have : sch.b ≤ sch.cs.prod * sch.b := Nat.le_mul_of_pos_left sch.b sch.prod_pos
      have := hcap0.2.2.2.2.1; dsimp only [sch, wU] at *; omega
    have hLH_lt : (L + 1) * sch.H ≤ 2 * (2 ^ wU * 2 ^ wU) := by
      have h1 : L + 1 ≤ 2 * 2 ^ wU := by omega
      calc (L + 1) * sch.H ≤ (2 * 2 ^ wU) * (2 ^ wU) := Nat.mul_le_mul h1 (le_of_lt hH_lt)
        _ = 2 * (2 ^ wU * 2 ^ wU) := by ring
    have h1_le_sq : 1 ≤ 2 ^ wU * 2 ^ wU := Nat.mul_pos h2wU_pos h2wU_pos
    have h2wU_le_sq : 2 ^ wU ≤ 2 ^ wU * 2 ^ wU := Nat.le_mul_of_pos_right _ h2wU_pos
    have hbound : 10 * lisTreeCoreSpace sch.H L sch.b sch.cs.length + 100 * sch.b ≤
        20000 * (2 ^ wU * 2 ^ wU) := by
      dsimp only [lisTreeCoreSpace]
      simp only [lisTreeStepSpace_eq, batchedBlockBoxdotSpace_eq, batchedExtSpace_eq,
        segBitScanSpace_eq, blockBoundsSpace_eq, lisTreeRelabelSpace_eq]
      omega
    have h20k : 20000 * (2 ^ wU * 2 ^ wU) < 2 ^ 32 * (2 ^ wU * 2 ^ wU) :=
      Nat.mul_lt_mul_of_pos_right (by decide) h1_le_sq
    exact lt_of_le_of_lt hbound (lt_of_lt_of_le h20k h2w_ge)
  refine ⟨hstep_le, ?_, ?_, by omega, h10S_lt⟩
  · dsimp only [extractGlobalLISSpace, lisTreeCoreSpace]
    simp only [lisTreeStepSpace_eq, batchedBlockBoxdotSpace_eq, batchedExtSpace_eq,
      segBitScanSpace_eq, blockBoundsSpace_eq, lisTreeRelabelSpace_eq]
    omega
  · dsimp only [extractSemilocalLISSpace, lisTreeCoreSpace]
    simp only [lisTreeStepSpace_eq, batchedBlockBoxdotSpace_eq, batchedExtSpace_eq,
      segBitScanSpace_eq, blockBoundsSpace_eq, lisTreeRelabelSpace_eq]
    omega

/-- **Semi-Local Longest Increasing Subsequence in `O(log n)` MPC Rounds**
(`\label{cor:main_semilocal_lis}`, `main.tex:247-250`):
for every constant `0 < δ < 1`, there exist constants `C_r, C_m, C_s, C_w` (`1 ≤ C_w`) such that
for every sequence length `n` (setting `N = max 1 n`) and every word bit-width
`w ≥ C_w * (Nat.log 2 (N + 2) + 1)` (in particular `w = Θ_δ(log N)` bits, guaranteeing
`N + 2 < 2 ^ w`), there is a deterministic `R`-round MPC protocol on `m ≤ C_m * ⌈N ^ δ⌉₊`
machines, `s ≤ C_s * ⌈N ^ (1 - δ)⌉₊` local space (`O_δ(N)` total space), and
`R ≤ C_r * (Nat.log 2 (N + 2) + 1)` rounds computing the implicit subunit-Monge semi-local LIS
matrix `M = intervalLISMat (tieBreakRank a) 0 n _` (`subPermDistWords b w M`) from any
distributed sequence `distArray b a` (`a : Fin n → Fin (2 ^ w)`), whose distribution matrix
determines `lisLength` on every subsegment `[l, r)` simultaneously. -/
theorem cor_main_semilocal_lis (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C_r C_m C_s C_w : ℕ, 1 ≤ C_w ∧ ∀ (n : ℕ),
      let N := max 1 n
      ∀ (w : ℕ), C_w * (Nat.log 2 (N + 2) + 1) ≤ w →
        ∃ (m b s R : ℕ) (P : MPCProtocol m (Fin (2 ^ w))),
          0 < m ∧ 0 < b ∧ N ≤ m * b ∧
          R ≤ C_r * (Nat.log 2 (N + 2) + 1) ∧
          m ≤ C_m * ⌈(N : ℝ) ^ δ⌉₊ ∧
          s ≤ C_s * ⌈(N : ℝ) ^ (1 - δ)⌉₊ ∧
          ∀ (a : Fin n → Fin (2 ^ w)),
            let init : Fin m → List (Fin (2 ^ w)) := distArray b a
            let M := intervalLISMat (tieBreakRank a) 0 n (by omega)
            (∀ u : Fin m, P.run init R u = subPermDistWords b w M u) ∧
            P.RespectsSpace init R s ∧
            (∀ l r : Fin (n + 1), l ≤ r →
              distMatrix (M.toMatrix : Matrix (Fin n) (Fin n) ℕ) l r +
                lisLength (((List.ofFn a).drop l.val).take (r.val - l.val)) = r.val - l.val) := by
  refine ⟨lisConstRounds δ, 2, lisConstSpace δ, lisWordCoeff δ,
    by dsimp only [lisWordCoeff]; omega, fun n ↦ ?_⟩
  intro N w hw
  have hN : 1 ≤ N := le_max_left 1 n
  have hnN : n ≤ N := le_max_right 1 n
  let sch := chooseScaleSchedule δ hδ0 hδ1 N hN
  have hspec := chooseScaleSchedule_spec hδ0 hδ1 hN
  let D := scaleDepthBound δ
  let L := D + 1
  let T := sch.cs.length + 16
  let K := Nat.log 2 (N + 2) + 1
  have hK_ge : 1 ≤ K := by dsimp only [K]; omega
  have hK_pow : n ≤ 2 ^ K := le_trans (by omega : n ≤ N + 2)
    (le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N + 2)))
  have hw_unit : unitMongeWordCoeff δ * K ≤ w :=
    le_trans (Nat.mul_le_mul_right K (by dsimp only [lisWordCoeff]; omega)) hw
  have h2w_mono : 2 ^ (lisWordCoeff δ * K) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hcap := unitMongeSchedule_word_capacity hδ0 hδ1 hN hw_unit
  have hsb := lisTreeSchedule_bounds hδ0 hδ1 hN
  have hlen_le : sch.cs.length ≤ D := hspec.1
  let hcs2 : ∀ c ∈ sch.cs, 2 ≤ c := fun c hc ↦ (sch.hcs c hc).1
  let hcs1 : ∀ c ∈ sch.cs, 1 ≤ c := fun c hc ↦ le_trans (by omega) (hcs2 c hc)
  have hcs2b : ∀ c ∈ sch.cs, 2 ≤ c ∧ 2 * c ^ 2 ≤ 2 * sch.b := fun c hc ↦ by
    have hne : sch.cs ≠ [] := fun hnil ↦ by rw [hnil] at hc; cases hc
    rcases sch.hgrid hne with ⟨hbEq, hqG, _⟩
    rcases sch.hcs c hc with ⟨hc2, hcH⟩
    refine ⟨hc2, ?_⟩
    have hc2_le : c ^ 2 ≤ sch.G := by
      rw [sch.hG]
      calc c ^ 2 ≤ sch.H ^ 2 := Nat.pow_le_pow_left hcH 2
        _ ≤ sch.H ^ 10 := Nat.pow_le_pow_right (by have := sch.hH; omega) (by omega)
    have hG_le : sch.G ≤ sch.b := by rw [hbEq]; exact Nat.le_mul_of_pos_left sch.G hqG
    omega
  let rCore := lisTreeCoreRounds L T sch.cs.length K
  let rExt := extractSemilocalLISRounds sch.cs.length
  let P := (lisTreeCoreProto n sch.H sch.G sch.qG sch.b T sch.H L w K sch.cs hcs2).seq rCore
    (extractSemilocalLISProto n sch.b w sch.cs hcs1)
  have hR_le : rCore + rExt ≤ lisConstRounds δ * K := by
    have h1 := colSortRounds_mono hlen_le
    have h2 := unitMongeRecRounds_mono (L₁ := L) (L₂ := L) (T₁ := T) (T₂ := D + 16)
      le_rfl (by dsimp only [T]; omega) hlen_le
    have hstep_le : lisTreeStepRounds L T sch.cs.length ≤ lisTreeStepRounds L (D + 16) D := by
      simp only [lisTreeStepRounds_eq, lisTreeRelabelRounds_eq, batchedBlockBoxdotRounds_eq]
      omega
    have hmul : K * lisTreeStepRounds L T sch.cs.length ≤
        K * lisTreeStepRounds L (D + 16) D := Nat.mul_le_mul_left K hstep_le
    have hinit_le : tieBreakInitRounds sch.cs.length ≤ tieBreakInitRounds D := by
      dsimp only [tieBreakInitRounds]; omega
    have hext_le : rExt ≤ max (extractSemilocalLISRounds D) (extractGlobalLISRounds L) := by
      refine le_trans ?_ (le_max_left ..)
      dsimp only [rExt, extractSemilocalLISRounds]; omega
    have hdist : lisConstRounds δ * K =
        tieBreakInitRounds D * K + lisTreeStepRounds L (D + 16) D * K +
          max (extractSemilocalLISRounds D) (extractGlobalLISRounds L) * K := by
      dsimp only [lisConstRounds, D, L]; ring
    have h1' : tieBreakInitRounds D ≤ tieBreakInitRounds D * K := Nat.le_mul_of_pos_right _ hK_ge
    have h2' : max (extractSemilocalLISRounds D) (extractGlobalLISRounds L) ≤
        max (extractSemilocalLISRounds D) (extractGlobalLISRounds L) * K :=
      Nat.le_mul_of_pos_right _ hK_ge
    have hcomm : K * lisTreeStepRounds L (D + 16) D =
        lisTreeStepRounds L (D + 16) D * K := mul_comm ..
    dsimp only [rCore, lisTreeCoreRounds]; omega
  refine ⟨sch.cs.prod, sch.b, lisConstSpace δ * ⌈(N : ℝ) ^ (1 - δ)⌉₊, rCore + rExt, P,
    sch.prod_pos, sch.hb, sch.hnm, hR_le, hspec.2.1, le_rfl, fun a ↦ ?_⟩
  intro init M
  have hcore := lisTreeCore_correct_and_space sch.hH sch.hG sch.hb
    (by have := sch.hH; omega) (by omega) sch.cs sch.hcs
    (fun hne ↦ by
      rcases sch.hgrid hne with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, h3, hspec.2.2.2.2.2 hne⟩)
    (le_trans hnN sch.hnm)
    (le_trans sch.prod_le_H_pow (Nat.pow_le_pow_right (by have := sch.hH; omega)
      (le_trans hlen_le (Nat.le_succ _))))
    hK_pow hcap.2.2.2.2.2.2.1 hcap.1 hcap.2.1 hcap.2.2.1 hcap.2.2.2.1 hcap.2.2.2.2.1
    (lt_of_lt_of_le hsb.2.2.2.1 h2w_mono) a
  have h2b_w : 2 * sch.b < 2 ^ w := by
    have : 2 * sch.b ≤ 2 * (sch.cs.prod * sch.b) :=
      Nat.mul_le_mul_left 2 (Nat.le_mul_of_pos_left sch.b sch.prod_pos)
    have hcap_mb := hcap.2.2.2.2.1
    dsimp only [sch, K] at this hcap_mb ⊢; omega
  have hn_w : n + 1 < 2 ^ w := by
    have hnm := sch.hnm; have hcap_mb := hcap.2.2.2.2.1
    dsimp only [sch, K] at hnm hcap_mb ⊢; omega
  have hext := extractSemilocalLIS_correct_and_space sch.hb sch.cs hcs2b
    (le_trans hnN sch.hnm) (by have := hcap.1; omega) h2b_w hn_w M
  refine ⟨fun u ↦ ?_, ?_, fun l r hlr ↦ ?_⟩
  · dsimp only [P]
    rw [MPCProtocol.run_seq, funext hcore.1]
    exact hext.1 u
  · dsimp only [P]
    refine MPCProtocol.respectsSpace_seq (MPCProtocol.respectsSpace_mono hcore.2 hsb.1) ?_
    rw [funext hcore.1]
    exact MPCProtocol.respectsSpace_mono hext.2 (le_trans hsb.2.2.1 hsb.1)
  · rw [lisLength_subseg_tieBreakRank a l.val r.val]
    exact semilocal_lis_identity (tieBreakRank a) l r hlr

/-- **Longest Increasing Subsequence in `O(log n)` MPC Rounds**
(`\label{thm:main_lis}`, `main.tex:231-234, 676-681`):
for every constant `0 < δ < 1`, there exist constants `C_r, C_m, C_s, C_w` (`1 ≤ C_w`) such that
for every sequence length `n` (setting `N = max 1 n`) and every word bit-width
`w ≥ C_w * (Nat.log 2 (N + 2) + 1)` (in particular `w = Θ_δ(log N)` bits, guaranteeing
`N + 2 < 2 ^ w`), there is a deterministic `R`-round MPC protocol on `m ≤ C_m * ⌈N ^ δ⌉₊`
machines, `s ≤ C_s * ⌈N ^ (1 - δ)⌉₊` local space (`O_δ(N)` total space), and
`R ≤ C_r * (Nat.log 2 (N + 2) + 1)` rounds computing the exact length `lisLength (List.ofFn a)`
(broadcast to every machine) from any distributed sequence `distArray b a`
(`a : Fin n → Fin (2 ^ w)`). -/
theorem thm_main_lis (δ : ℝ) (hδ0 : 0 < δ) (hδ1 : δ < 1) :
    ∃ C_r C_m C_s C_w : ℕ, 1 ≤ C_w ∧ ∀ (n : ℕ),
      let N := max 1 n
      ∀ (w : ℕ), C_w * (Nat.log 2 (N + 2) + 1) ≤ w →
        ∃ (m b s R : ℕ) (P : MPCProtocol m (Fin (2 ^ w))),
          0 < m ∧ 0 < b ∧ N ≤ m * b ∧
          R ≤ C_r * (Nat.log 2 (N + 2) + 1) ∧
          m ≤ C_m * ⌈(N : ℝ) ^ δ⌉₊ ∧
          s ≤ C_s * ⌈(N : ℝ) ^ (1 - δ)⌉₊ ∧
          ∀ (a : Fin n → Fin (2 ^ w)),
            let init : Fin m → List (Fin (2 ^ w)) := distArray b a
            (∀ u : Fin m, P.run init R u = [encodeNatWord w (lisLength (List.ofFn a))]) ∧
            P.RespectsSpace init R s := by
  refine ⟨lisConstRounds δ, 2, lisConstSpace δ, lisWordCoeff δ,
    by dsimp only [lisWordCoeff]; omega, fun n ↦ ?_⟩
  intro N w hw
  have hN : 1 ≤ N := le_max_left 1 n
  have hnN : n ≤ N := le_max_right 1 n
  let sch := chooseScaleSchedule δ hδ0 hδ1 N hN
  have hspec := chooseScaleSchedule_spec hδ0 hδ1 hN
  let D := scaleDepthBound δ
  let L := D + 1
  let T := sch.cs.length + 16
  let K := Nat.log 2 (N + 2) + 1
  have hK_ge : 1 ≤ K := by dsimp only [K]; omega
  have hK_pow : n ≤ 2 ^ K := le_trans (by omega : n ≤ N + 2)
    (le_of_lt (Nat.lt_pow_succ_log_self (by decide : 1 < 2) (N + 2)))
  have hw_unit : unitMongeWordCoeff δ * K ≤ w :=
    le_trans (Nat.mul_le_mul_right K (by dsimp only [lisWordCoeff]; omega)) hw
  have h2w_mono : 2 ^ (lisWordCoeff δ * K) ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) hw
  have hcap := unitMongeSchedule_word_capacity hδ0 hδ1 hN hw_unit
  have hsb := lisTreeSchedule_bounds hδ0 hδ1 hN
  have hlen_le : sch.cs.length ≤ D := hspec.1
  let hcs2 : ∀ c ∈ sch.cs, 2 ≤ c := fun c hc ↦ (sch.hcs c hc).1
  let rCore := lisTreeCoreRounds L T sch.cs.length K
  let rExt := extractGlobalLISRounds L
  let P := (lisTreeCoreProto n sch.H sch.G sch.qG sch.b T sch.H L w K sch.cs hcs2).seq rCore
    (extractGlobalLISProto n sch.cs.prod sch.H L w sch.prod_pos)
  have hR_le : rCore + rExt ≤ lisConstRounds δ * K := by
    have h1 := colSortRounds_mono hlen_le
    have h2 := unitMongeRecRounds_mono (L₁ := L) (L₂ := L) (T₁ := T) (T₂ := D + 16)
      le_rfl (by dsimp only [T]; omega) hlen_le
    have hstep_le : lisTreeStepRounds L T sch.cs.length ≤ lisTreeStepRounds L (D + 16) D := by
      simp only [lisTreeStepRounds_eq, lisTreeRelabelRounds_eq, batchedBlockBoxdotRounds_eq]
      omega
    have hmul : K * lisTreeStepRounds L T sch.cs.length ≤
        K * lisTreeStepRounds L (D + 16) D := Nat.mul_le_mul_left K hstep_le
    have hinit_le : tieBreakInitRounds sch.cs.length ≤ tieBreakInitRounds D := by
      dsimp only [tieBreakInitRounds]; omega
    have hext_le : rExt ≤ max (extractSemilocalLISRounds D) (extractGlobalLISRounds L) :=
      le_max_right ..
    have hdist : lisConstRounds δ * K =
        tieBreakInitRounds D * K + lisTreeStepRounds L (D + 16) D * K +
          max (extractSemilocalLISRounds D) (extractGlobalLISRounds L) * K := by
      dsimp only [lisConstRounds, D, L]; ring
    have h1' : tieBreakInitRounds D ≤ tieBreakInitRounds D * K := Nat.le_mul_of_pos_right _ hK_ge
    have h2' : max (extractSemilocalLISRounds D) (extractGlobalLISRounds L) ≤
        max (extractSemilocalLISRounds D) (extractGlobalLISRounds L) * K :=
      Nat.le_mul_of_pos_right _ hK_ge
    have hcomm : K * lisTreeStepRounds L (D + 16) D =
        lisTreeStepRounds L (D + 16) D * K := mul_comm ..
    dsimp only [rCore, lisTreeCoreRounds]; omega
  refine ⟨sch.cs.prod, sch.b, lisConstSpace δ * ⌈(N : ℝ) ^ (1 - δ)⌉₊, rCore + rExt, P,
    sch.prod_pos, sch.hb, sch.hnm, hR_le, hspec.2.1, le_rfl, fun a ↦ ?_⟩
  intro init
  have hcore := lisTreeCore_correct_and_space sch.hH sch.hG sch.hb
    (by have := sch.hH; omega) (by omega) sch.cs sch.hcs
    (fun hne ↦ by
      rcases sch.hgrid hne with ⟨h1, h2, h3⟩
      exact ⟨h1, h2, h3, hspec.2.2.2.2.2 hne⟩)
    (le_trans hnN sch.hnm)
    (le_trans sch.prod_le_H_pow (Nat.pow_le_pow_right (by have := sch.hH; omega)
      (le_trans hlen_le (Nat.le_succ _))))
    hK_pow hcap.2.2.2.2.2.2.1 hcap.1 hcap.2.1 hcap.2.2.1 hcap.2.2.2.1 hcap.2.2.2.2.1
    (lt_of_lt_of_le hsb.2.2.2.1 h2w_mono) a
  have hn_w : n + 1 < 2 ^ w := by
    have hnm := sch.hnm; have hcap_mb := hcap.2.2.2.2.1
    dsimp only [sch, K] at hnm hcap_mb ⊢; omega
  have hext := extractGlobalLIS_correct_and_space sch.prod_pos sch.hb
    (by have := sch.hH; omega) (by omega)
    (le_trans sch.prod_le_H_pow (Nat.pow_le_pow_right (by have := sch.hH; omega)
      (le_trans hlen_le (Nat.le_succ _))))
    (le_trans hnN sch.hnm) (by have := hcap.1; omega) hcap.2.1 hcap.2.2.1 hn_w
    (intervalLISMat (tieBreakRank a) 0 n (by omega))
  have hlis_eq : lisLength (List.ofFn a) =
      n - (Finset.univ.filter fun r : Fin n ↦
        (intervalLISMat (tieBreakRank a) 0 n (by omega) r).isSome).card := by
    have htb := lisLength_subseg_tieBreakRank a 0 n
    simp only [Nat.sub_zero, List.drop_zero,
      List.take_of_length_le (by simp : (List.ofFn a).length ≤ n),
      List.take_of_length_le (by simp : (List.ofFn (tieBreakRank a)).length ≤ n)] at htb
    rw [htb]
    exact global_lis_eq_sub_card (tieBreakRank a)
  refine ⟨fun u ↦ ?_, ?_⟩
  · dsimp only [P]
    rw [MPCProtocol.run_seq, funext hcore.1, hext.1 u, ← hlis_eq]
  · dsimp only [P]
    refine MPCProtocol.respectsSpace_seq (MPCProtocol.respectsSpace_mono hcore.2 hsb.1) ?_
    rw [funext hcore.1]
    exact MPCProtocol.respectsSpace_mono hext.2 (le_trans hsb.2.1 hsb.1)

end MainLISTheorems

end Papers.arxiv_2404_13486
