module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shida Shamsazad, "Quantum Resistant
   Ciphertext-Policy Attribute-Based Encryption Scheme with Flexible Access Structure",
   arXiv:2401.14076, https://arxiv.org/abs/2401.14076. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import CslibFrontier.Computability.Probabilistic.Oracle.Parameter
public import CslibFrontier.Probability.StatisticalDistance.CloseTo
public import Papers.arxiv_2401_14076.NativeReductions
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength
import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Crypto.Game.CloseTo.UniformNat
import CslibFrontier.Languages.Probabilistic.Oracle.Interaction
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.Oracle.Substitution.RunWith
import CslibFrontier.Languages.Probabilistic.Vector
import CslibFrontier.Probability.IID
import CslibFrontier.Probability.StatisticalDistance.Product

/-!
# Word-to-Ideal Statistical Bridge and Key-Hop Equivalence

Provides the algebraic, access-tree, modular-sampling closeness, and oracle-simulation lemmas
connecting the native Turing-machine reductions (`Papers.arxiv_2401_14076.NativeReductions`) to
the idealized Ring-LWE reductions (`Papers.arxiv_2401_14076.Security`), and proves the
distributional and statistical-closeness bridge for `nativeKeyHopReduction`.
-/

public section

namespace Papers.arxiv_2401_14076

open Cslib Cslib.Crypto Cslib.Probability Turing.MultiTapeTM
open scoped NNReal ENNReal Cslib.Probability.PMF

local instance instNeZeroParamsQBridge (P : ℕ → CPABEParams) (κ : ℕ) : NeZero (P κ).q :=
  (P κ).neZero_q

private theorem pmf_map_eq_bind {α β : Type*} (p : PMF α) (f : α → β) :
    p.map f = p.bind (fun a => PMF.pure (f a)) := rfl

/-! ### Algebraic, Encoding, and Access-Tree Bridge Lemmas -/

/-- Decoding `polyResidues f` via `coeffsVecOfList` recovers `f`. -/
theorem coeffsVecOfList_polyResidues {n q : ℕ} [NeZero q] (f : Fin n → ZMod q) :
    coeffsVecOfList n q (polyResidues f) = f := by
  funext i
  simp [coeffsVecOfList_eq, polyResidues]

private theorem polyResidues_coeffsVecOfList {n q : ℕ} (hq : 0 < q) (l : List ℕ)
    (hlen : l.length = n) (hlt : ∀ z ∈ l, z < q) :
    polyResidues (coeffsVecOfList n q l) = l := by
  have : NeZero q := ⟨hq.ne'⟩
  apply List.ext_getElem
  · simp [polyResidues, hlen]
  · intro i hi1 _
    have hi : i < n := by simpa [polyResidues] using hi1
    have hil : i < l.length := by omega
    simp only [polyResidues, coeffsVecOfList_eq, List.getElem_ofFn,
      List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hil, Option.getD_some]
    exact ZMod.val_natCast_of_lt (hlt _ (List.getElem_mem hil))

/-- Malformed pre-order trees decode to `.node 0 []`. -/
theorem decodeTreeFromPreOrder_invalid {q U : ℕ} (hU : 0 < U) (ops : List TreeOp)
    (h : ¬ (isWellFormedPreOrder q U ops = true ∧ hasDistinctLeavesPreOrder ops = true)) :
    decodeTreeFromPreOrder q U hU ops = .node 0 [] := by
  simp [decodeTreeFromPreOrder_eq, h]

/-- `isTreeValid` on `decodeTreeFromPreOrder` matches pre-order well-formedness and distinctness. -/
theorem isTreeValid_decodeTree_eq {params : CPABEParams} (ops : List TreeOp) :
    isTreeValid params (decodeTreeFromPreOrder params.q params.numAttrs params.hU ops) =
      (isWellFormedPreOrder params.q params.numAttrs ops && hasDistinctLeavesPreOrder ops) := by
  by_cases h : isWellFormedPreOrder params.q params.numAttrs ops = true ∧
      hasDistinctLeavesPreOrder ops = true
  · have htrue : (isWellFormedPreOrder params.q params.numAttrs ops &&
        hasDistinctLeavesPreOrder ops) = true := Bool.and_eq_true_iff.mpr h
    rw [htrue, isTreeValid_eq_true_iff]
    let T := Classical.choose ((isValidPreOrder_eq_true_iff ops).mp
      (isValidPreOrder_of_isWellFormedPreOrder h.1))
    have hT : ops = preOrderOfTree T := Classical.choose_spec
      ((isValidPreOrder_eq_true_iff ops).mp (isValidPreOrder_of_isWellFormedPreOrder h.1))
    have hwT := (isWellFormedPreOrder_iff params.q params.numAttrs params.hU T).mp (hT ▸ h.1)
    have hdT := (hasDistinctLeavesPreOrder_iff T).mp (hT ▸ h.2)
    have hdT' : T.leafList.Nodup := (AccessTree.hasDistinctLeaves_iff T).mp hdT
    have htree : decodeTreeFromPreOrder params.q params.numAttrs params.hU ops =
        toFinTree params.numAttrs params.hU T := by
      simp [decodeTreeFromPreOrder_eq, h, T]
    rw [htree]
    refine ⟨(isWellFormed_toFinTree params.q params.numAttrs params.hU T).mpr hwT.1, ?_⟩
    rw [AccessTree.hasDistinctLeaves_iff]
    have hmap : (toFinTree params.numAttrs params.hU T).leafList.map Fin.val = T.leafList :=
      leafList_toFinTree params.hU T hwT.2
    have hnodup : ((toFinTree params.numAttrs params.hU T).leafList.map Fin.val).Nodup := by
      rw [hmap]; exact hdT'
    exact hnodup.of_map Fin.val
  · have hfalse : (isWellFormedPreOrder params.q params.numAttrs ops &&
        hasDistinctLeavesPreOrder ops) = false := by
      rw [Bool.and_eq_false_iff]
      simpa only [Bool.not_eq_true] using not_and_or.mp h
    rw [hfalse, decodeTreeFromPreOrder_invalid params.hU ops h]
    exact Bool.eq_false_iff.mpr fun ht => by
      have ⟨hwf, _⟩ := (isTreeValid_eq_true_iff params (.node 0 [])).mp ht
      exact absurd ((AccessTree.isWellFormed_node params.q 0 []).mp hwf).1 (by omega)

/-- Re-serializing `toFinTree U hU T` recovers `preOrderOfTree T` when all leaves are `< U`. -/
theorem preOrderOfFinTree_toFinTree {U : ℕ} (hU : 0 < U) (T : AccessTree ℕ)
    (hlt : ∀ a ∈ T.leafList, a < U) :
    preOrderOfFinTree (toFinTree U hU T) = preOrderOfTree T := by
  induction T using AccessTree.recOn' with
  | leaf a =>
    have ha : a < U := hlt a (by simp [AccessTree.leafList_leaf])
    simp [toFinTree_leaf, ha, preOrderOfFinTree_leaf, preOrderOfTree_leaf]
  | node k cs ih =>
    rw [toFinTree_node, preOrderOfFinTree_node, preOrderOfTree_node]
    simp only [List.length_map, List.flatMap_map, List.cons.injEq, true_and]
    have hlt' : ∀ c ∈ cs, ∀ a ∈ c.leafList, a < U := fun c hc a ha =>
      hlt a (by rw [AccessTree.leafList_node]; exact List.mem_flatMap.mpr ⟨c, hc, ha⟩)
    clear hlt
    induction cs with
    | nil => rfl
    | cons c rest ihRest =>
      simp only [List.flatMap_cons, ih c (by simp) (hlt' c (by simp)),
        ihRest (fun c' hc' => ih c' (by simp [hc'])) (fun c' hc' => hlt' c' (by simp [hc']))]

/-- Sampling tree randomness for `T : AccessTree ℕ` induces the same `shareMap` law on `Fin U` as
sampling for `toFinTree U hU T`. -/
theorem eval_shareMap_toFinTree {U n q : ℕ} [NeZero q] (hU : 0 < U)
    (T : AccessTree ℕ) (hlt : ∀ a ∈ T.leafList, a < U) :
    ∀ r : Rq n q,
      (ProbComp.eval (sampleTreeRandomness (n := n) (q := q) T)).map
          (fun rand (x : Fin U) => shareMap T r rand x.val) =
        (ProbComp.eval (sampleTreeRandomness (n := n) (q := q) (toFinTree U hU T))).map
          (fun rand x => shareMap (toFinTree U hU T) r rand x) := by
  induction T using AccessTree.recOn' with
  | leaf a =>
    intro r
    have ha : a < U := hlt a (by simp)
    have hfin : toFinTree U hU (.leaf a) = .leaf ⟨a, ha⟩ := by simp [ha]
    rw [hfin, sampleTreeRandomness_leaf, sampleTreeRandomness_leaf]
    simp only [ProbComp.eval_pure, PMF.pure_map]
    congr 1; funext x
    have hx : x.val = a ↔ x = ⟨a, ha⟩ := by
      constructor
      · intro h; exact Fin.ext h
      · intro h; simp [h]
    simp [shareMap_leaf, hx]
  | node k cs ih =>
    intro r
    rw [sampleTreeRandomness_node, toFinTree_node, sampleTreeRandomness_node]
    simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure,
      pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun tail => ?_)
    have hch : ∀ (cs' : List (AccessTree ℕ))
        (ih' : ∀ c ∈ cs', (∀ a ∈ c.leafList, a < U) → ∀ r' : Rq n q,
          (ProbComp.eval (sampleTreeRandomness (n := n) (q := q) c)).map
              (fun rand (x : Fin U) => shareMap c r' rand x.val) =
            (ProbComp.eval (sampleTreeRandomness (n := n) (q := q) (toFinTree U hU c))).map
              (fun rand x => shareMap (toFinTree U hU c) r' rand x))
        (hlt' : ∀ c ∈ cs', ∀ a ∈ c.leafList, a < U)
        (sec : Fin cs'.length → Rq n q),
        (ProbComp.eval (sampleTreeChildren (n := n) (q := q) cs')).map
            (fun ch i (x : Fin U) => shareMap (cs'.get i) (sec i) (ch i) x.val) =
          (ProbComp.eval (sampleTreeChildren (n := n) (q := q) (cs'.map (toFinTree U hU)))).map
            (fun ch (i : Fin cs'.length) (x : Fin U) =>
              shareMap ((cs'.map (toFinTree U hU)).get ⟨i.val, by simp⟩)
                (sec i) (ch ⟨i.val, by simp⟩) x) := by
      intro cs'
      induction cs' with
      | nil =>
        intro _ _ _
        have hsc1 : sampleTreeChildren (n := n) (q := q) ([] : List (AccessTree ℕ)) =
            pure (fun i => i.elim0) := sampleChildren_nil
        have hsc2 : sampleTreeChildren (n := n) (q := q)
            ([].map (toFinTree U hU)) = pure (fun i => i.elim0) := sampleChildren_nil
        rw [hsc1, hsc2, ProbComp.eval_pure, ProbComp.eval_pure, PMF.pure_map, PMF.pure_map]
        congr 1; funext i; exact Fin.elim0 i
      | cons c rest ihRest =>
        intro ih' hlt' sec
        simp only [sampleChildren_cons, ProbComp.eval_bind, ProbComp.eval_pure,
          pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]
        have hc := ih' c (by simp) (hlt' c (by simp)) (sec 0)
        have hrest := ihRest (fun c' hc' => ih' c' (by simp [hc']))
          (fun c' hc' => hlt' c' (by simp [hc'])) (fun j => sec j.succ)
        simp only [pmf_map_eq_bind] at hc hrest
        have hlhs :
            ((ProbComp.eval (sampleTreeRandomness (n := n) (q := q) c)).bind fun rH =>
              (ProbComp.eval (sampleTreeChildren (n := n) (q := q) rest)).bind fun rT =>
                PMF.pure fun (i : Fin (c :: rest).length) (x : Fin U) =>
                  shareMap ((c :: rest).get i) (sec i) (Fin.cases rH rT i) x.val) =
            ((ProbComp.eval (sampleTreeRandomness (n := n) (q := q) c)).bind fun rH =>
              PMF.pure fun x : Fin U => shareMap c (sec 0) rH x.val).bind fun fH =>
                ((ProbComp.eval (sampleTreeChildren (n := n) (q := q) rest)).bind fun rT =>
                  PMF.pure fun j (x : Fin U) =>
                    shareMap (rest.get j) (sec j.succ) (rT j) x.val).bind fun fT =>
                      PMF.pure (Fin.cases fH fT) := by
          simp only [PMF.bind_bind, PMF.pure_bind]
          refine congrArg _ (funext fun rH => congrArg _ (funext fun rT => ?_))
          congr 1; funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl
        have hrhs :
            ((ProbComp.eval (sampleTreeRandomness (n := n) (q := q)
                (toFinTree U hU c))).bind fun rH =>
              PMF.pure fun x : Fin U =>
                shareMap (toFinTree U hU c) (sec 0) rH x).bind (fun fH =>
                ((ProbComp.eval (sampleTreeChildren (n := n) (q := q)
                  (rest.map (toFinTree U hU)))).bind fun rT =>
                  PMF.pure fun (j : Fin rest.length) (x : Fin U) =>
                    shareMap ((List.map (toFinTree U hU) rest).get
                      ⟨j.val, by simp⟩)
                      (sec j.succ) (rT ⟨j.val, by simp⟩) x).bind fun fT =>
                      PMF.pure (Fin.cases fH fT)) =
            (ProbComp.eval (sampleTreeChildren (n := n) (q := q)
                ((c :: rest).map (toFinTree U hU)))).bind fun ch =>
              PMF.pure fun (i : Fin (c :: rest).length) (x : Fin U) =>
                shareMap ((List.map (toFinTree U hU) (c :: rest)).get
                  ⟨i.val, by rw [List.length_map]; exact i.isLt⟩)
                  (sec i) (ch ⟨i.val, by rw [List.length_map]; exact i.isLt⟩) x := by
          symm
          change (ProbComp.eval (sampleTreeChildren (n := n) (q := q)
            (toFinTree U hU c :: List.map (toFinTree U hU) rest))).bind _ = _
          rw [sampleChildren_cons]
          simp only [ProbComp.eval_bind, ProbComp.eval_pure, PMF.bind_bind, PMF.pure_bind]
          refine congrArg _ (funext fun rH => congrArg _ (funext fun rT => ?_))
          congr 1; funext i
          cases i using Fin.cases with
          | zero => rfl
          | succ j => rfl
        exact hlhs.trans (by rw [hc, hrest]; exact hrhs)
    have hchApplied := hch cs
      (fun c hc => ih c hc)
      (fun c hc a ha => hlt a (by
        rw [AccessTree.leafList_node]; exact List.mem_flatMap.mpr ⟨c, hc, ha⟩))
      (fun i => evalSharePoly r tail ((i.val + 1 : ℕ) : ZMod q))
    rw [pmf_map_eq_bind, pmf_map_eq_bind] at hchApplied
    have hres := congrArg (·.bind fun f => PMF.pure fun (x : Fin U) => ∑ i : Fin cs.length, f i x)
      hchApplied
    simp only [PMF.bind_bind, PMF.pure_bind] at hres
    have hlhs_sum :
        ((ProbComp.eval (sampleTreeChildren (n := n) (q := q) cs)).bind fun a =>
          PMF.pure fun (x : Fin U) =>
            shareMap (.node k cs) r (.node tail a) x.val) =
        ((ProbComp.eval (sampleTreeChildren (n := n) (q := q) cs)).bind fun a =>
          PMF.pure fun (x : Fin U) =>
            ∑ i : Fin cs.length,
              shareMap (cs.get i) (evalSharePoly r tail ((i.val + 1 : ℕ) : ZMod q))
                (a i) x.val) :=
      congrArg _ (funext fun ch => congrArg PMF.pure (funext fun x => shareMap_node _ _ _ _ _))
    have hrhs_sum :
        ((ProbComp.eval (sampleTreeChildren (n := n) (q := q)
            (cs.map (toFinTree U hU)))).bind fun a =>
          PMF.pure fun (x : Fin U) =>
            shareMap (.node k (cs.map (toFinTree U hU))) r (.node tail a) x) =
        ((ProbComp.eval (sampleTreeChildren (n := n) (q := q)
            (cs.map (toFinTree U hU)))).bind fun a =>
          PMF.pure fun (x : Fin U) =>
            ∑ i : Fin (cs.map (toFinTree U hU)).length,
              shareMap ((cs.map (toFinTree U hU)).get i)
                (evalSharePoly r tail ((i.val + 1 : ℕ) : ZMod q)) (a i) x) :=
      congrArg _ (funext fun ch => congrArg PMF.pure (funext fun x => shareMap_node _ _ _ _ _))
    refine hlhs_sum.trans (hres.trans (Eq.trans ?_ hrhs_sum.symm))
    refine congrArg _ (funext fun ch => ?_)
    congr 1; funext x
    exact Fintype.sum_equiv (finCongr (List.length_map _)).symm _ _ fun i => rfl

private theorem tailCountPreOrder_le_encTreeOp (ops : List TreeOp) :
    tailCountPreOrder ops ≤ (encList encTreeOp ops).length := by
  rw [tailCountPreOrder_eq]
  induction ops with
  | nil => simp
  | cons op rest ih =>
    rw [List.map_cons, List.sum_cons, encList_cons, List.length_append, length_frame,
      length_encTreeOp op]
    have hle : (if op.1 = true then op.2.1 - 1 else 0) ≤ op.2.1 := by split_ifs <;> omega
    omega

private theorem negacyclicMulResidues_coeffs {n q : ℕ} [NeZero q] (a b : Rq n q) :
    Cslib.negacyclicMulResidues n q (polyResidues a.coeffs) (polyResidues b.coeffs) =
      polyResidues (a * b).coeffs := by
  rw [Negacyclic.coeffs_mul]
  exact negacyclicMulResidues_ofFn (NeZero.pos q) a.coeffs b.coeffs

/-- Adding a residue list to an arbitrary RHS list matches `addResiduesPad` in `Rq n q`. -/
theorem addResiduesPad_coeffs_of_arbitrary_rhs {n q : ℕ} [NeZero q]
    (a : Rq n q) (rhs : List ℕ) :
    addResiduesPad n q (polyResidues a.coeffs) rhs =
      polyResidues (a + coeffsOfResidues n q rhs).coeffs := by
  rw [addResiduesPad_eq]
  apply List.ext_getElem
  · simp [polyResidues]
  · intro i hi1 _
    have hi : i < n := by simpa using hi1
    simp only [polyResidues, coeffsOfResidues_eq, coeffsVecOfList_eq, List.getElem_map,
      List.getElem_range, List.getElem_ofFn, Negacyclic.coeffs_add, Pi.add_apply,
      List.getD_eq_getElem?_getD]
    have h1 :
        (List.ofFn fun j : Fin n => (a.coeffs j).val)[i]?.getD 0 = (a.coeffs ⟨i, hi⟩).val := by
      simp [hi]
    rw [h1, ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]

private theorem addResiduesPad_coeffs {n q : ℕ} [NeZero q] (a b : Rq n q) :
    addResiduesPad n q (polyResidues a.coeffs) (polyResidues b.coeffs) =
      polyResidues (a + b).coeffs := by
  rw [addResiduesPad_coeffs_of_arbitrary_rhs, coeffsOfResidues_eq, coeffsVecOfList_polyResidues,
    Negacyclic.ofCoeffs_coeffs]

private theorem smulResidues_coeffsVecOfList {n q p : ℕ} (hq : 0 < q) (l : List ℕ) :
    smulResidues n q p l =
      polyResidues (((p : ℕ) : ZMod q) • coeffsOfResidues n q l).coeffs := by
  have : NeZero q := ⟨hq.ne'⟩
  rw [smulResidues_eq]
  apply List.ext_getElem
  · simp [polyResidues]
  · intro i hi1 _
    have hi : i < n := by simpa using hi1
    simp only [polyResidues, coeffsOfResidues_eq, coeffsVecOfList_eq, List.getElem_map,
      List.getElem_range, List.getElem_ofFn, Negacyclic.coeffs_smul, Pi.smul_apply, smul_eq_mul]
    simp only [ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, Nat.mul_mod_mod]

private theorem length_encList_nat_lt_bound (l : List ℕ) (n q : ℕ)
    (hlen : l.length ≤ n) (hlt : ∀ z ∈ l, z < q) :
    (encList encNat l).length ≤ n * (2 * (encNat q).length + 1) := by
  have h1 : ∀ a ∈ l, (encNat a).length ≤ (encNat q).length := by
    intro a ha
    simpa only [encNat_apply, ← Nat.size_eq_bits_len] using Nat.size_le_size (hlt a ha).le
  exact (length_encList_le encNat l h1).trans (Nat.mul_le_mul_right _ hlen)

/-- Decoding `ModuleLWE.encodeSample (A, b)` via `ModuleLWE.sampleDecoder` recovers `(A, b)`. -/
theorem decode_encodeSample {m d n q : ℕ}
    (A : Matrix (Fin m) (Fin d) (Fin n → ZMod q))
    (b : Fin m → Fin n → ZMod q) :
    ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (A, b)) =
      (ModuleSIS.encodeMatrix A,
        List.ofFn fun c : Fin (m * n) => (flattenPolyVec b c).val) := by
  rw [ModuleLWE.encodeSample]
  exact ModuleLWE.sampleDecoder.decode_enc _

/-- Decoding column 0 of `ModuleSIS.encodeMatrix A` via `decodeMatrixCol` yields `polyResidues`. -/
theorem decodeMatrixCol_encodeMatrix {m n q : ℕ}
    (A : Matrix (Fin m) (Fin 1) (Fin n → ZMod q)) :
    decodeMatrixCol m n (ModuleSIS.encodeMatrix A) =
      List.ofFn fun i : Fin m => polyResidues (A i 0) := by
  rw [decodeMatrixCol_eq, ModuleLWE.entryResidues_encodeMatrix, List.map_ofFn]
  congr 1

private theorem decodeVecChunk_flattenPolyVec {m n q : ℕ}
    (b : Fin m → Fin n → ZMod q) :
    decodeVecChunk m n (List.ofFn fun c : Fin (m * n) => (flattenPolyVec b c).val) =
      List.ofFn fun i : Fin m => polyResidues (b i) := by
  rw [decodeVecChunk_eq, ModuleLWE.chunkResidues_flattenPolyVec]
  rfl

/-- `((List.ofFn f).drop a).take b` restricts `f` to `Fin b` shifted by `a`. -/
theorem list_drop_take_ofFn {α : Type*} {k a b : ℕ} (hk : a + b ≤ k) (f : Fin k → α) :
    ((List.ofFn f).drop a).take b = List.ofFn fun i : Fin b => f ⟨a + i.val, by omega⟩ := by
  apply List.ext_getElem
  · simp [List.length_take, List.length_drop, Nat.min_def]; omega
  · intro i hi1 _
    simp

/-- `(List.ofFn f).drop a` restricts `f : Fin (a + b) → α` to the upper `b` coordinates. -/
theorem list_drop_ofFn_add {α : Type*} {a b : ℕ} (f : Fin (a + b) → α) :
    (List.ofFn f).drop a = List.ofFn fun i : Fin b => f ⟨a + i.val, by omega⟩ := by
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    simp

/-- Scaling the decoded flattened vector `b` yields the `p`-scaled `polyResidues` list. -/
theorem smul_decodeVecChunk_encodeSample {m n q p : ℕ} [NeZero q]
    (b : Fin m → Fin n → ZMod q) :
    (decodeVecChunk m n
      (List.ofFn fun c : Fin (m * n) => (flattenPolyVec b c).val)).map
        (smulResidues n q p) =
      List.ofFn fun j : Fin m =>
        polyResidues (Negacyclic.ofCoeffs (((p : ℕ) : ZMod q) • b j)).coeffs := by
  rw [decodeVecChunk_flattenPolyVec, List.map_ofFn]
  congr 1; funext j
  dsimp only [Function.comp_apply]
  rw [show polyResidues (b j) = polyResidues (Negacyclic.ofCoeffs (b j)).coeffs by rfl]
  rw [smulResidues_coeffsVecOfList (NeZero.pos q), coeffsOfResidues_eq,
    coeffsVecOfList_polyResidues, Negacyclic.ofCoeffs_coeffs]
  congr 1

/-! ### Statistical Closeness of `samplePolyMod` and `samplePolyListMod` -/

private theorem eval_replicate_mapM {α : Type} (p : ProbComp α) :
    ∀ k : ℕ, ProbComp.eval ((List.replicate k ()).mapM fun _ => p) =
      (PMF.piFin fun _ : Fin k => ProbComp.eval p).map List.ofFn
  | 0 => by
    simp only [List.replicate_zero, List.mapM_nil, ProbComp.eval_pure, PMF.piFin, PMF.pure_map,
      List.ofFn_zero]
  | k + 1 => by
    rw [List.replicate_succ, List.mapM_cons, ProbComp.eval_bind, PMF.piFin]
    simp only [ProbComp.eval_bind, ProbComp.eval_pure, eval_replicate_mapM p k,
      pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun h => congrArg _ (funext fun f => ?_))
    congr 1
    simp [List.ofFn_succ]

private theorem eval_sampleModNat_cast_val (width q : ℕ) :
    ((ProbComp.eval (ProbComp.sampleModNat width q)).map (Nat.cast : ℕ → ZMod q)).map
        ZMod.val =
      ProbComp.eval (ProbComp.sampleModNat width q) := by
  rw [ProbComp.eval_sampleModNat, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun x => ?_)
  simp [ZMod.val_natCast]

/-- Sampling a single polynomial modulo `q` at bit width `(encNat q).length + κ` is within
`n / 2^κ` of uniform `Rq n q` in statistical distance. -/
theorem closeTo_samplePolyMod (n q κ : ℕ) [NeZero q] :
    CloseTo
      ((PMF.uniformOfFintype (Rq n q)).map (fun p => polyResidues p.coeffs))
      (ProbComp.eval (samplePolyMod (sampleBitWidth q κ) n q))
      ((n : ℝ≥0∞) / 2 ^ κ) := by
  have hcoord := closeTo_uniform_sampleModNat (sampleBitWidth q κ) q
  have hpi := CloseTo.piFin (k := n) (fun _ : Fin n => hcoord)
  have hmap := hpi.map (fun f : Fin n → ZMod q => polyResidues f)
  have hlhs :
      (PMF.piFin fun _ : Fin n => PMF.uniformOfFintype (ZMod q)).map
          (fun f : Fin n → ZMod q => polyResidues f) =
        (PMF.uniformOfFintype (Rq n q)).map (fun p => polyResidues p.coeffs) := by
    rw [PMF.piFin_const, PMF.iid_uniformOfFintype]
    have hbij := PMF.uniformOfFintype_map_equiv (Negacyclic.coeffsEquiv (R := ZMod q) (n := n))
    rw [← hbij, PMF.map_comp]
    rfl
  have hrhs :
      (PMF.piFin fun _ : Fin n =>
          (ProbComp.eval (ProbComp.sampleModNat (sampleBitWidth q κ) q)).map
            (Nat.cast : ℕ → ZMod q)).map (fun f : Fin n → ZMod q => polyResidues f) =
        ProbComp.eval (samplePolyMod (sampleBitWidth q κ) n q) := by
    rw [samplePolyMod_eq, eval_replicate_mapM]
    calc
      (PMF.piFin fun _ : Fin n =>
          (ProbComp.eval (ProbComp.sampleModNat (sampleBitWidth q κ) q)).map
            (Nat.cast : ℕ → ZMod q)).map (fun f : Fin n → ZMod q => polyResidues f)
          = ((PMF.piFin fun _ : Fin n =>
              (ProbComp.eval (ProbComp.sampleModNat (sampleBitWidth q κ) q)).map
                (Nat.cast : ℕ → ZMod q)).map (fun v j => (v j).val)).map List.ofFn := by
              rw [PMF.map_comp]; rfl
      _ = (PMF.piFin fun _ : Fin n =>
            ((ProbComp.eval (ProbComp.sampleModNat (sampleBitWidth q κ) q)).map
              (Nat.cast : ℕ → ZMod q)).map ZMod.val).map List.ofFn := by
            congr 1
            exact (PMF.piFin_map _ _).symm
      _ = (PMF.piFin fun _ : Fin n =>
            ProbComp.eval (ProbComp.sampleModNat (sampleBitWidth q κ) q)).map List.ofFn := by
            simp_rw [eval_sampleModNat_cast_val]
  rw [hlhs, hrhs] at hmap
  refine hmap.mono ?_
  have hq_lt : q < 2 ^ (encNat q).length := by
    simpa only [encNat_apply, ← Nat.size_eq_bits_len] using Nat.lt_size_self q
  have hq_le : (q : ℝ≥0∞) ≤ 2 ^ (encNat q).length := by exact_mod_cast hq_lt.le
  rw [sampleBitWidth_eq, pow_add]
  have hdiv : (q : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ (encNat q).length * 2 ^ κ) ≤ 1 / 2 ^ κ := by
    calc
      (q : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ (encNat q).length * 2 ^ κ)
          ≤ (2 : ℝ≥0∞) ^ (encNat q).length / ((2 : ℝ≥0∞) ^ (encNat q).length * 2 ^ κ) := by
            gcongr
      _ = 1 / 2 ^ κ := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl (by positivity))
              (Or.inl (ENNReal.pow_ne_top (by simp))), mul_right_comm,
              ENNReal.inv_mul_cancel (by positivity) (ENNReal.pow_ne_top (by simp)),
              one_mul, one_div]
  calc
    (n : ℝ≥0∞) * ((q : ℝ≥0∞) / ((2 : ℝ≥0∞) ^ (encNat q).length * 2 ^ κ))
        ≤ (n : ℝ≥0∞) * (1 / 2 ^ κ) := by gcongr
    _ = (n : ℝ≥0∞) / 2 ^ κ := by rw [mul_one_div]

/-- Sampling `k` independent polynomials modulo `q` at bit width `(encNat q).length + κ` is
within `(k * n) / 2^κ` of uniform `Fin k → Rq n q`. -/
theorem closeTo_samplePolyListMod (n q κ k : ℕ) [NeZero q] :
    CloseTo
      ((PMF.uniformOfFintype (Fin k → Rq n q)).map
        (fun v => List.ofFn fun i => polyResidues (v i).coeffs))
      (ProbComp.eval (samplePolyListMod (sampleBitWidth q κ) n q k))
      (((k * n : ℕ) : ℝ≥0∞) / 2 ^ κ) := by
  have hpi := CloseTo.piFin (k := k) (fun _ : Fin k => closeTo_samplePolyMod n q κ)
  have hmap := hpi.map (List.ofFn : (Fin k → List ℕ) → List (List ℕ))
  have hlhs :
      (PMF.piFin fun _ : Fin k =>
          (PMF.uniformOfFintype (Rq n q)).map (fun p => polyResidues p.coeffs)).map List.ofFn =
        (PMF.uniformOfFintype (Fin k → Rq n q)).map
          (fun v => List.ofFn fun i => polyResidues (v i).coeffs) := by
    rw [PMF.piFin_map, PMF.piFin_const, PMF.iid_uniformOfFintype, PMF.map_comp]
    rfl
  have hrhs :
      (PMF.piFin fun _ : Fin k =>
          ProbComp.eval (samplePolyMod (sampleBitWidth q κ) n q)).map List.ofFn =
        ProbComp.eval (samplePolyListMod (sampleBitWidth q κ) n q k) := by
    rw [samplePolyListMod_eq, eval_replicate_mapM]
  rw [hlhs, hrhs] at hmap
  refine hmap.mono ?_
  rw [Nat.cast_mul, mul_div_assoc']

/-! ### Polynomial Bounds on Parameters and Phase-1 Output Length -/

/-- A unary polynomial-time function is polynomially bounded. -/
theorem polynomiallyBounded_of_computableUnary {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encUnary) :
    PolynomiallyBounded f := by
  obtain ⟨t, _, ht, _, hcomp⟩ := hf
  exact PolynomiallyBounded.mono_of_le ht fun κ => by
    simpa only [encUnary_apply, List.length_replicate] using hcomp.length_le κ

private theorem polynomiallyBounded_encNat_length_of_computable {f : ℕ → ℕ}
    (hf : ComputableInPolyTime f encUnary encNat) :
    PolynomiallyBounded (fun κ => (encNat (f κ)).length) := by
  obtain ⟨t, _, ht, _, hcomp⟩ := hf
  exact PolynomiallyBounded.mono_of_le ht fun κ => by
    simpa only [encUnary_apply, List.length_replicate] using hcomp.length_le κ

private theorem length_encWordPublicKey_le
    (a' pk0 : List ℕ) (pkAttr : List (List ℕ)) (n q U : ℕ)
    (ha' : a'.length = n ∧ ∀ z ∈ a', z < q)
    (hpk0 : pk0.length = n ∧ ∀ z ∈ pk0, z < q)
    (hpkAttr : pkAttr.length = U ∧ ∀ l ∈ pkAttr, l.length = n ∧ ∀ z ∈ l, z < q) :
    (encWordPublicKey (a', pk0, pkAttr)).length ≤
      2 * (n * (2 * (encNat q).length + 1)) + 2 +
        (2 * (n * (2 * (encNat q).length + 1)) + 2 +
          (U * (2 * (n * (2 * (encNat q).length + 1)) + 1) + 2)) := by
  have hla' : (encList encNat a').length ≤ n * (2 * (encNat q).length + 1) :=
    length_encList_nat_lt_bound a' n q ha'.1.le ha'.2
  have hlpk0 : (encList encNat pk0).length ≤ n * (2 * (encNat q).length + 1) :=
    length_encList_nat_lt_bound pk0 n q hpk0.1.le hpk0.2
  have hlpkAttr : (encList (encList encNat) pkAttr).length ≤
      U * (2 * (n * (2 * (encNat q).length + 1)) + 1) := by
    have h1 : ∀ l ∈ pkAttr, (encList encNat l).length ≤ n * (2 * (encNat q).length + 1) :=
      fun l hl => length_encList_nat_lt_bound l n q (hpkAttr.2 l hl).1.le (hpkAttr.2 l hl).2
    exact (length_encList_le (encList encNat) pkAttr h1).trans (Nat.mul_le_mul_right _ hpkAttr.1.le)
  rw [encWordPublicKey_eq, encPair_apply, List.length_append, length_frame,
    encPair_apply, List.length_append, length_frame]
  dsimp only
  omega

/-- Every `polyResidues f` has length `n` and entries strictly less than `q`. -/
theorem mem_polyResidues_lt {n q : ℕ} (hq : 0 < q) (f : Fin n → ZMod q) :
    (polyResidues f).length = n ∧ ∀ z ∈ polyResidues f, z < q := by
  have : NeZero q := ⟨hq.ne'⟩
  refine ⟨by simp [polyResidues], fun z hz => ?_⟩
  simp only [polyResidues, List.mem_ofFn] at hz
  obtain ⟨i, rfl⟩ := hz
  exact ZMod.val_lt (f i)

/-- Every supported Phase-1 challenge tree from `adv.IsPPT` has polynomially bounded
`tailCountPreOrder`, independently of all oracle replies. -/
theorem tailCountPreOrder_phase1_bound
    (P : ℕ → CPABEParams)
    (hn : ComputableInPolyTime (fun κ => (P κ).n) encUnary encUnary)
    (hU : ComputableInPolyTime (fun κ => (P κ).numAttrs) encUnary encUnary)
    (hq : ComputableInPolyTime (fun κ => (P κ).q) encUnary encNat)
    (adv : WordCPABEAdversary) (hAdv : adv.IsPPT) :
    ∃ tailBound : ℕ → ℕ, PolynomiallyBounded tailBound ∧
      ∀ (κ : ℕ) (oracle : Unit × List Bool → StateT (List (ℕ × ℕ)) ProbComp (List Bool))
        (a' pk0 : List ℕ) (pkAttr : List (List ℕ)) (chWord : WordChallenge) (st : List Bool)
        (log₁ : List (ℕ × ℕ)),
        (a'.length = (P κ).n ∧ ∀ z ∈ a', z < (P κ).q) →
        (pk0.length = (P κ).n ∧ ∀ z ∈ pk0, z < (P κ).q) →
        (pkAttr.length = (P κ).numAttrs ∧
          ∀ l ∈ pkAttr, l.length = (P κ).n ∧ ∀ z ∈ l, z < (P κ).q) →
        ((chWord, st), log₁) ∈
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) oracle)
            (adv.phase1 κ (encWordPublicKey (a', pk0, pkAttr)))).run [])).support →
        tailCountPreOrder chWord.1 ≤ tailBound κ := by
  obtain ⟨c, d, hlen⟩ := hAdv.phase1.on.length_le
  have hn_pb := polynomiallyBounded_of_computableUnary hn
  have hU_pb := polynomiallyBounded_of_computableUnary hU
  have hq_pb := polynomiallyBounded_encNat_length_of_computable hq
  let wBound : ℕ → ℕ := fun κ =>
    let n := (P κ).n
    let U := (P κ).numAttrs
    let qlen := (encNat (P κ).q).length
    2 * (n * (2 * qlen + 1)) + 2 +
      (2 * (n * (2 * qlen + 1)) + 2 + (U * (2 * (n * (2 * qlen + 1)) + 1) + 2))
  let tailBound : ℕ → ℕ := fun κ => c * ((2 * κ + 4 + wBound κ) + 1) ^ d
  have hw_pb : PolynomiallyBounded wBound := by
    have : wBound = fun κ =>
        2 * ((P κ).n * (2 * (encNat (P κ).q).length + 1)) + 2 +
          (2 * ((P κ).n * (2 * (encNat (P κ).q).length + 1)) + 2 +
            ((P κ).numAttrs * (2 * ((P κ).n * (2 * (encNat (P κ).q).length + 1)) + 1) + 2)) := rfl
    rw [this]
    fun_prop
  have ht_pb : PolynomiallyBounded tailBound := by
    have : tailBound = fun κ => c * ((2 * κ + 4 + wBound κ) + 1) ^ d := rfl
    rw [this]
    fun_prop
  refine ⟨tailBound, ht_pb, fun κ oracle a' pk0 pkAttr chWord st log₁ ha' hpk0 hpkAttr hsupp => ?_⟩
  rw [ProbOracleComp.eval_run_interpret_eq_runWith] at hsupp
  have hlenOut := hlen (κ, encWordPublicKey (a', pk0, pkAttr)) (List (ℕ × ℕ))
    (fun q s => ProbComp.eval (oracle q s)) [] log₁ (chWord, st) hsupp
  have hw := length_encWordPublicKey_le a' pk0 pkAttr (P κ).n (P κ).q (P κ).numAttrs
    ha' hpk0 hpkAttr
  have hin : (encPair encUnary encBits (κ, encWordPublicKey (a', pk0, pkAttr))).length ≤
      2 * κ + 4 + wBound κ := by
    calc
      (encPair encUnary encBits (κ, encWordPublicKey (a', pk0, pkAttr))).length
          = 2 * κ + 1 + (encWordPublicKey (a', pk0, pkAttr)).length := by
            simp only [encPair_apply, encBits_apply, encUnary_apply, List.length_append,
              length_frame, List.length_replicate]
      _ ≤ 2 * κ + 1 + wBound κ := Nat.add_le_add_left hw (2 * κ + 1)
      _ ≤ 2 * κ + 4 + wBound κ := by omega
  have h1 : tailCountPreOrder chWord.1 ≤ (encList encTreeOp chWord.1).length :=
    tailCountPreOrder_le_encTreeOp chWord.1
  have h2 : (encList encTreeOp chWord.1).length ≤
      (encPair encWordChallenge encBits (chWord, st)).length := by
    rw [encPair_apply, List.length_append, length_frame, encWordChallenge_eq, encPair_apply,
      List.length_append, length_frame]
    dsimp only
    omega
  have hpow : ((encPair encUnary encBits (κ, encWordPublicKey (a', pk0, pkAttr))).length + 1) ^ d ≤
      ((2 * κ + 4 + wBound κ) + 1) ^ d := Nat.pow_le_pow_left (by omega) d
  exact h1.trans (h2.trans (hlenOut.trans (Nat.mul_le_mul_left c hpow)))

/-! ### Word-Oracle Simulation and Ciphertext-Leaf Equivalence -/

/-- Convert a list-based word query log `List (ℕ × ℕ)` into an `OracleLog Q U`. -/
def wordLogToOracleLog {Q U : ℕ} (log : List (ℕ × ℕ)) : OracleLog Q U := fun id =>
  (log.filterMap fun p =>
    if h : p.1 = id.val ∧ p.2 < U then some ⟨p.2, h.2⟩ else none).toFinset

/-- Equation lemma for `wordLogToOracleLog` on the empty list. -/
theorem wordLogToOracleLog_nil {Q U : ℕ} :
    wordLogToOracleLog (Q := Q) (U := U) [] = fun _ => ∅ := by
  unfold wordLogToOracleLog; rfl

private theorem wordLogToOracleLog_cons {Q U : ℕ} (d : ℕ × ℕ) (hd : d.1 < Q ∧ d.2 < U)
    (log : List (ℕ × ℕ)) :
    wordLogToOracleLog (Q := Q) (U := U) (d :: log) =
      Function.update (wordLogToOracleLog (Q := Q) (U := U) log) ⟨d.1, hd.1⟩
        (insert ⟨d.2, hd.2⟩ (wordLogToOracleLog (Q := Q) (U := U) log ⟨d.1, hd.1⟩)) := by
  funext id
  by_cases hid : id = ⟨d.1, hd.1⟩
  · subst hid
    simp only [wordLogToOracleLog, Function.update_self, List.filterMap_cons]
    have hc : d.1 = d.1 ∧ d.2 < U := ⟨rfl, hd.2⟩
    simp [hc, List.toFinset_cons]
  · have hne : d.1 ≠ id.val := fun h => hid (Fin.ext h.symm)
    simp only [wordLogToOracleLog, Function.update_of_ne hid, List.filterMap_cons]
    have hc : ¬ (d.1 = id.val ∧ d.2 < U) := fun h => hne h.1
    simp [hc]

private theorem mem_wordLogToOracleLog_iff {Q U : ℕ} (log : List (ℕ × ℕ))
    (id : Fin Q) (x : Fin U) :
    x ∈ wordLogToOracleLog (Q := Q) (U := U) log id ↔ (id.val, x.val) ∈ log := by
  simp only [wordLogToOracleLog, List.mem_toFinset, List.mem_filterMap]
  constructor
  · rintro ⟨⟨a, b⟩, hmem, hsome⟩
    by_cases hc : a = id.val ∧ b < U
    · simp only [hc] at hsome
      have ha : a = id.val := hc.1
      have hb : b = x.val := congrArg Fin.val (Option.some.inj hsome)
      simpa only [ha, hb] using hmem
    · simp [hc] at hsome
  · intro hmem
    refine ⟨(id.val, x.val), hmem, ?_⟩
    have hc : id.val = id.val ∧ x.val < U := ⟨rfl, x.isLt⟩
    simp [hc]

/-- Admissibility on pre-order trees and list logs agrees with `isLogAdmissible`. -/
theorem isLogAdmissibleWords_preOrderOfTree_eq {params : CPABEParams} {Q : ℕ}
    (T : AccessTree ℕ) (hlt : ∀ a ∈ T.leafList, a < params.numAttrs) (log : List (ℕ × ℕ)) :
    isLogAdmissibleWords Q (preOrderOfTree T) log =
      isLogAdmissible params (toFinTree params.numAttrs params.hU T)
        (wordLogToOracleLog (Q := Q) (U := params.numAttrs) log) := by
  rw [isLogAdmissibleWords_eq, isLogAdmissible_eq]
  refine Bool.eq_iff_iff.mpr ?_
  simp only [List.all_eq_true, List.mem_range, List.mem_finRange, Bool.not_eq_eq_eq_not,
    Bool.not_true, forall_true_left]
  have heval : ∀ id : Fin Q,
      evalSatPreOrder (preOrderOfTree T) ((log.filter fun p => p.1 == id.val).map Prod.snd) =
        (toFinTree params.numAttrs params.hU T).evalSat
          (wordLogToOracleLog (Q := Q) (U := params.numAttrs) log id) := by
    intro id
    rw [evalSatPreOrder_eq params.numAttrs params.hU _ T hlt]
    congr 1
    ext x
    rw [mem_wordLogToOracleLog_iff]
    simp only [List.mem_toFinset, List.mem_pmap, List.mem_filter, List.mem_map,
      decide_eq_true_eq, beq_iff_eq]
    constructor
    · rintro ⟨a, ⟨⟨⟨u, b⟩, ⟨hmem, hu⟩, rfl⟩, ha⟩, hax⟩
      dsimp only at hu
      have hb' : b = x.val := congrArg Fin.val hax
      rw [← hu, ← hb']
      exact hmem
    · intro hmem
      exact ⟨x.val, ⟨⟨(id.val, x.val), ⟨hmem, rfl⟩, rfl⟩, x.isLt⟩, Fin.ext rfl⟩
  constructor
  · intro h id
    exact (heval id).symm.trans (h id.val id.isLt)
  · intro h id hid
    exact (heval ⟨id, hid⟩).trans (h ⟨id, hid⟩)

/-- Stateful execution of `keyGenWordOracle` simulates `keyGenOracle` under `wordLogToOracleLog`. -/
theorem run_keyGenWordOracle_eq
    (params : CPABEParams) (Q κ : ℕ) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (aAttr : Fin params.numAttrs → Rq params.n params.q)
    (uVec skUVec : Fin Q → Rq params.n params.q)
    {α : Type} (prog : WordOracleComp Unit α) (log : List (ℕ × ℕ)) :
    (ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (keyGenWordOracle params.n params.q params.p params.numAttrs Q κ noiseWordSampler
          (computeInvAttrVec params.p params.n params.numAttrs
            (List.ofFn fun i => polyResidues (aAttr i).coeffs))
          (List.ofFn fun u => polyResidues (uVec u).coeffs)
          (List.ofFn fun u => polyResidues (skUVec u).coeffs)))
      prog).run log)).map (Prod.map id (wordLogToOracleLog (Q := Q) (U := params.numAttrs))) =
      ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (keyGenOracle params ((noiseWordSampler κ).map (coeffsVecOfList params.n params.q))
            aAttr uVec skUVec))
        (ProbOracleComp.simulate (fun req =>
          let decoded := (Decoder.pair Decoder.unary Decoder.unary).decode req.2
          if h : decoded.1 < Q ∧ decoded.2 < params.numAttrs then do
            let reply ← ProbOracleComp.query (⟨decoded.1, h.1⟩, ⟨decoded.2, h.2⟩)
            return encPair (encList encNat) (encList encNat)
              (polyResidues reply.1.coeffs, polyResidues reply.2.coeffs)
          else
            return []) prog)).run
          (wordLogToOracleLog (Q := Q) (U := params.numAttrs) log)) := by
  have hpFact : Fact params.p.Prime := ⟨params.hp⟩
  rw [ProbOracleComp.eval_run_interpret_eq_runWith, ProbOracleComp.eval_run_interpret_eq_runWith,
    ProbOracleComp.runWith_simulate]
  refine ProbOracleComp.runWith_map_state _ _
    (wordLogToOracleLog (Q := Q) (U := params.numAttrs)) ?_ prog log
  intro req s
  rw [keyGenWordOracle_eq]
  dsimp only
  set decoded := (Decoder.pair Decoder.unary Decoder.unary).decode req.2
  split_ifs with h
  · simp only [ProbComp.eval_bind, ProbComp.eval_pure]
    rw [ProbOracleComp.runWith_bind]
    simp only [pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind,
      ProbOracleComp.runWith_query, ProbOracleComp.runWith_pure]
    simp_rw [keyGenOracle_eq]
    simp only [ProbComp.eval_bind, ProbComp.eval_freeMMap, ProbComp.eval_pure,
      pmf_map_eq_bind, PMF.bind_bind, PMF.pure_bind]
    refine congrArg _ (funext fun e => ?_)
    have : NeZero params.q := params.neZero_q
    have hlog := wordLogToOracleLog_cons decoded h s
    have hskU : (List.ofFn fun u : Fin Q => polyResidues (skUVec u).coeffs).getD decoded.1
        (zerosList params.n) = polyResidues (skUVec ⟨decoded.1, h.1⟩).coeffs := by
      simp [List.getD_eq_getElem?_getD, h.1]
    have hu : (List.ofFn fun u : Fin Q => polyResidues (uVec u).coeffs).getD decoded.1
        (zerosList params.n) = polyResidues (uVec ⟨decoded.1, h.1⟩).coeffs := by
      simp [List.getD_eq_getElem?_getD, h.1]
    have hinv : (computeInvAttrVec params.p params.n params.numAttrs
        (List.ofFn fun i : Fin params.numAttrs => polyResidues (aAttr i).coeffs)).getD decoded.2
        (zerosList params.n) =
        polyResidues (invModP (p := params.p) (aAttr ⟨decoded.2, h.2⟩)).coeffs := by
      rw [computeInvAttrVec_eq, List.getD_eq_getElem?_getD, List.getElem?_map,
        List.getElem?_range h.2]
      simp only [Option.map_some, Option.getD_some, List.getD_eq_getElem?_getD,
        List.getElem?_ofFn, h.2, ↓reduceDIte]
      exact @invModPList_eq_polyResidues params.p params.q params.n hpFact _
        params.hp_gt_two params.hp_lt_q params.hn (aAttr ⟨decoded.2, h.2⟩)
    have hreply : keyGenWordReply params.n params.q params.p params.numAttrs Q
        (computeInvAttrVec params.p params.n params.numAttrs
          (List.ofFn fun i => polyResidues (aAttr i).coeffs))
        (List.ofFn fun u => polyResidues (uVec u).coeffs)
        (List.ofFn fun u => polyResidues (skUVec u).coeffs) req.2 e =
        encPair (encList encNat) (encList encNat)
          (polyResidues (skUVec ⟨decoded.1, h.1⟩).coeffs,
           polyResidues ((invModP (p := params.p) (aAttr ⟨decoded.2, h.2⟩) *
             uVec ⟨decoded.1, h.1⟩) +
             ((params.p : ℕ) : ZMod params.q) •
               Negacyclic.ofCoeffs (coeffsVecOfList params.n params.q e)).coeffs) := by
      dsimp only [decoded] at h hskU hinv hu
      rw [keyGenWordReply_eq]
      simp only [h, and_self, ↓reduceIte]
      rw [hskU, hinv, hu, negacyclicMulResidues_coeffs,
        smulResidues_coeffsVecOfList params.hq.pos e, addResiduesPad_coeffs,
        coeffsOfResidues_eq]
    rw [hreply, hlog]
  · simp only [ProbComp.eval_pure, PMF.pure_map, ProbOracleComp.runWith_pure]

/-- `computeLeafCiphertexts` recovers the `polyResidues` list of `pkAttr i * shareMap + addTerms i`
on distinct-leaf trees. -/
theorem computeLeafCiphertexts_eq_polyResidues
    {n q U : ℕ} [NeZero q] (hU : 0 < U)
    (pkAttr : Fin U → Rq n q) (T : AccessTree ℕ) (hlt : ∀ a ∈ T.leafList, a < U)
    (hdist : T.HasDistinctLeaves)
    (r : Rq n q) (tape : List (List ℕ))
    (hlen : tailCountPreOrder (preOrderOfTree T) ≤ tape.length)
    (htape : ∀ l ∈ tape, l.length = n ∧ ∀ x ∈ l, x < q)
    (addTerms : Fin U → Rq n q) :
    computeLeafCiphertexts n q U
        (List.ofFn fun i : Fin U => polyResidues (pkAttr i).coeffs)
        (preOrderOfTree T) (polyResidues r.coeffs) tape
        (List.ofFn fun i : Fin U => polyResidues (addTerms i).coeffs) =
      List.ofFn fun i : Fin U => polyResidues
        (if i ∈ (toFinTree U hU T).leafAttrs then
          pkAttr i * shareMap T r (buildTreeRand T tape) i.val + addTerms i
        else 0).coeffs := by
  rw [computeLeafCiphertexts_eq, sharePreOrderDet_preOrderOfTree T r tape hlen htape,
    preOrderLeaves_preOrderOfTree]
  apply List.ext_getElem
  · simp
  · intro i hi1 _
    have hi : i < U := by simpa using hi1
    simp only [List.getElem_map, List.getElem_range, List.getElem_ofFn]
    have hmem : i ∈ T.leafList ↔ (⟨i, hi⟩ : Fin U) ∈ (toFinTree U hU T).leafAttrs := by
      rw [AccessTree.mem_leafAttrs_iff, ← leafList_toFinTree hU T hlt]
      simp only [List.mem_map]
      exact ⟨fun ⟨x, hx, hxv⟩ => by convert hx using 1; exact Fin.ext hxv.symm,
        fun h => ⟨⟨i, hi⟩, h, rfl⟩⟩
    by_cases hmemL : i ∈ T.leafList
    · have hmemF : (⟨i, hi⟩ : Fin U) ∈ (toFinTree U hU T).leafAttrs := hmem.mp hmemL
      simp only [hmemL, hmemF, ite_true]
      rw [lookupLeafShare_shareList T hdist r (buildTreeRand T tape) i, ite_eq_left hmemL]
      have hpk : (List.ofFn fun j : Fin U => polyResidues (pkAttr j).coeffs).getD i [] =
          polyResidues (pkAttr ⟨i, hi⟩).coeffs := by
        simp [List.getD_eq_getElem?_getD, hi]
      have hadd : (List.ofFn fun j : Fin U => polyResidues (addTerms j).coeffs).getD i [] =
          polyResidues (addTerms ⟨i, hi⟩).coeffs := by
        simp [List.getD_eq_getElem?_getD, hi]
      rw [hpk, hadd, negacyclicMulResidues_coeffs, addResiduesPad_coeffs]
    · have hmemF : ¬ ((⟨i, hi⟩ : Fin U) ∈ (toFinTree U hU T).leafAttrs) := fun hf =>
        hmemL (hmem.mpr hf)
      simp only [hmemL, hmemF, ite_false]
      apply List.ext_getElem
      · rw [zerosList_eq]; simp [polyResidues]
      · intro j hj _
        simp only [zerosList_eq, polyResidues, List.getElem_replicate, List.getElem_ofFn,
          Negacyclic.coeffs_zero, Pi.zero_apply, ZMod.val_zero]

/-! ### Ideal Key-Hop Word Game and Bridge to `unscaledKeyHopReduction` -/

/-- Ideal word-level key-hop game matching `nativeKeyHopWordReduction` with exact uniform draws
from `Rq n q` in place of `samplePolyMod` / `samplePolyListMod`. -/
noncomputable def idealKeyHopWordGame
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary) (κ : ℕ)
    (A : Matrix (Fin (1 + (P κ).numAttrs + Q κ)) (Fin 1) (Fin (P κ).n → ZMod (P κ).q))
    (b : Fin (1 + (P κ).numAttrs + Q κ) → Fin (P κ).n → ZMod (P κ).q) : Game := do
  let n := (P κ).n
  let q := (P κ).q
  let p := (P κ).p
  let U := (P κ).numAttrs
  let qCnt := Q κ
  let pair := ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (A, b))
  let aUnpack := decodeMatrixCol (1 + U + qCnt) n pair.1
  let bRaw := decodeVecChunk (1 + U + qCnt) n pair.2
  let bScaled := bRaw.map (smulResidues n q p)
  let aAttr := (aUnpack.drop 1).take U
  let uVec := aUnpack.drop (1 + U)
  let pk0 := bScaled.getD 0 (zerosList n)
  let pkAttr := (bScaled.drop 1).take U
  let skUVec := bScaled.drop (1 + U)
  let invAttrVec := computeInvAttrVec p n U aAttr
  let a' ← (PMF.uniformOfFintype (Rq n q)).map (fun f => polyResidues f.coeffs)
  let pkWords := encWordPublicKey (a', pk0, pkAttr)
  let p1Out ← ProbComp.eval ((OracleComp.interpret
    (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
      (keyGenWordOracle n q p U qCnt κ noiseWordSampler invAttrVec uVec skUVec))
    (adv.phase1 κ pkWords)).run [])
  let chWord := p1Out.1.1
  let st := p1Out.1.2
  let log₁ := p1Out.2
  if isWellFormedPreOrder q U chWord.1 && hasDistinctLeavesPreOrder chWord.1 &&
      isLogAdmissibleWords qCnt chWord.1 log₁ then
    let bit ← ProbComp.eval (ProbComp.uniform Bool)
    let r ← (PMF.uniformOfFintype (Rq n q)).map (fun f => polyResidues f.coeffs)
    let tailTape ← (PMF.uniformOfFintype (Fin (tailCountPreOrder chWord.1) → Rq n q)).map
      (fun v => List.ofFn fun i => polyResidues (v i).coeffs)
    let e'' ← ProbComp.eval (noiseWordSampler κ)
    let e''' ← ProbComp.eval (noiseWordSampler κ)
    let eLeaf ← ProbComp.eval (sampleNoiseList noiseWordSampler κ U)
    let msg := if bit then chWord.2.2 else chWord.2.1
    let cLeaf := computeLeafCiphertexts n q U pkAttr chWord.1 r tailTape
      (eLeaf.map (smulResidues n q p))
    let cPrime := addResiduesPad n q (Cslib.negacyclicMulResidues n q a' r)
      (smulResidues n q p e'')
    let cMain := addResiduesPad n q
      (addResiduesPad n q (Cslib.negacyclicMulResidues n q pk0 r) (smulResidues n q p e''')) msg
    let ctWords := encWordCiphertext (chWord.1, cLeaf, cPrime, cMain)
    let p2Out ← ProbComp.eval ((OracleComp.interpret
      (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
        (keyGenWordOracle n q p U qCnt κ noiseWordSampler invAttrVec uVec skUVec))
      (adv.phase2 κ st ctWords)).run log₁)
    if isLogAdmissibleWords qCnt chWord.1 p2Out.2 then
      PMF.pure (p2Out.1 == bit)
    else
      PMF.pure false
  else
    PMF.pure false

private theorem mem_support_samplePolyMod {width n q : ℕ} (hq : 0 < q) {l : List ℕ}
    (hl : l ∈ (ProbComp.eval (samplePolyMod width n q)).support) :
    l.length = n ∧ ∀ z ∈ l, z < q := by
  rw [samplePolyMod_eq, eval_replicate_mapM, PMF.mem_support_map_iff] at hl
  obtain ⟨f, hf, rfl⟩ := hl
  rw [PMF.mem_support_piFin_iff] at hf
  refine ⟨List.length_ofFn, fun z hz => ?_⟩
  simp only [List.mem_ofFn] at hz
  obtain ⟨i, rfl⟩ := hz
  have hi := hf i
  rw [ProbComp.eval_sampleModNat, PMF.mem_support_map_iff] at hi
  obtain ⟨w, _, hw⟩ := hi
  rw [← hw]
  exact Nat.mod_lt _ hq

/-- Statistical closeness between `idealKeyHopWordGame` and `nativeKeyHopReduction`. -/
theorem closeTo_nativeKeyHopReduction
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary)
    {tailBound : ℕ → ℕ}
    (htail : ∀ (κ : ℕ) (oracle : Unit × List Bool → StateT (List (ℕ × ℕ)) ProbComp (List Bool))
      (a' pk0 : List ℕ) (pkAttr : List (List ℕ)) (chWord : WordChallenge) (st : List Bool)
      (log₁ : List (ℕ × ℕ)),
      (a'.length = (P κ).n ∧ ∀ z ∈ a', z < (P κ).q) →
      (pk0.length = (P κ).n ∧ ∀ z ∈ pk0, z < (P κ).q) →
      (pkAttr.length = (P κ).numAttrs ∧
        ∀ l ∈ pkAttr, l.length = (P κ).n ∧ ∀ z ∈ l, z < (P κ).q) →
      ((chWord, st), log₁) ∈
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m)) oracle)
          (adv.phase1 κ (encWordPublicKey (a', pk0, pkAttr)))).run [])).support →
      tailCountPreOrder chWord.1 ≤ tailBound κ)
    (κ : ℕ)
    (A : Matrix (Fin (1 + (P κ).numAttrs + Q κ)) (Fin 1) (Fin (P κ).n → ZMod (P κ).q))
    (b : Fin (1 + (P κ).numAttrs + Q κ) → Fin (P κ).n → ZMod (P κ).q) :
    CloseTo
      (idealKeyHopWordGame P noiseWordSampler Q adv κ A b)
      (ProbComp.eval (nativeKeyHopReduction P noiseWordSampler Q adv κ A b))
      ((((2 + tailBound κ) * (P κ).n : ℕ) : ℝ≥0∞) / 2 ^ κ) := by
  rw [nativeKeyHopReduction_eq, nativeKeyHopWordReduction_eq]
  simp only [ProbComp.eval_bind]
  unfold idealKeyHopWordGame
  dsimp only
  let n := (P κ).n
  let q := (P κ).q
  let p := (P κ).p
  let U := (P κ).numAttrs
  let qCnt := Q κ
  let pair := ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (A, b))
  let aUnpack := decodeMatrixCol (1 + U + qCnt) n pair.1
  let bRaw := decodeVecChunk (1 + U + qCnt) n pair.2
  let bScaled := bRaw.map (smulResidues n q p)
  let aAttr := (aUnpack.drop 1).take U
  let uVec := aUnpack.drop (1 + U)
  let pk0 := bScaled.getD 0 (zerosList n)
  let pkAttr := (bScaled.drop 1).take U
  let skUVec := bScaled.drop (1 + U)
  let invAttrVec := computeInvAttrVec p n U aAttr
  have hbDec : bScaled =
      List.ofFn fun j : Fin (1 + U + qCnt) =>
        polyResidues (Negacyclic.ofCoeffs (((p : ℕ) : ZMod q) • b j)).coeffs := by
    simp only [bScaled, bRaw, pair, decode_encodeSample]
    exact smul_decodeVecChunk_encodeSample b
  have hpk0_lt : pk0.length = n ∧ ∀ z ∈ pk0, z < q := by
    change (bScaled.getD 0 (zerosList n)).length = n ∧ ∀ z ∈ bScaled.getD 0 (zerosList n), z < q
    rw [hbDec]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, show 0 < 1 + U + qCnt by omega,
      ↓reduceDIte, Option.getD_some]
    exact mem_polyResidues_lt (P κ).hq.pos _
  have hpkAttr_lt : pkAttr.length = U ∧ ∀ l ∈ pkAttr, l.length = n ∧ ∀ z ∈ l, z < q := by
    change ((bScaled.drop 1).take U).length = U ∧
      ∀ l ∈ (bScaled.drop 1).take U, l.length = n ∧ ∀ z ∈ l, z < q
    rw [hbDec, list_drop_take_ofFn (by omega)]
    refine ⟨by simp, fun l hl => ?_⟩
    simp only [List.mem_ofFn] at hl
    obtain ⟨i, rfl⟩ := hl
    exact mem_polyResidues_lt (P κ).hq.pos _
  have ha'Step := closeTo_samplePolyMod n q κ
  refine CloseTo.mono
    (ε := (n : ℝ≥0∞) / 2 ^ κ +
      ((n : ℝ≥0∞) / 2 ^ κ + (((tailBound κ * n : ℕ) : ℝ≥0∞) / 2 ^ κ + 0))) ?_ ?_
  · refine CloseTo.bind ha'Step fun a' ha'supp => ?_
    have ha'_lt : a'.length = n ∧ ∀ z ∈ a', z < q :=
      mem_support_samplePolyMod (P κ).hq.pos ha'supp
    refine CloseTo.bind_right _ fun ⟨⟨chWord, st⟩, log₁⟩ hp1supp => ?_
    split_ifs with hadm
    · simp only [ProbComp.eval_bind, ProbComp.eval_uniform]
      refine CloseTo.bind_right _ fun bit _ => ?_
      have htailStep : CloseTo
          ((PMF.uniformOfFintype (Rq n q)).map (fun f => polyResidues f.coeffs))
          (ProbComp.eval (samplePolyMod (sampleBitWidth q κ) n q))
          ((n : ℝ≥0∞) / 2 ^ κ) := closeTo_samplePolyMod n q κ
      refine CloseTo.bind htailStep fun r _ => ?_
      change ((chWord, st), log₁) ∈
        (ProbComp.eval ((OracleComp.interpret
          (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
            (keyGenWordOracle n q p U qCnt κ noiseWordSampler invAttrVec uVec skUVec))
          (adv.phase1 κ (encWordPublicKey (a', pk0, pkAttr)))).run [])).support at hp1supp
      have htb := htail κ _ a' pk0 pkAttr chWord st log₁ ha'_lt hpk0_lt hpkAttr_lt hp1supp
      have hlistStep : CloseTo
          ((PMF.uniformOfFintype (Fin (tailCountPreOrder chWord.1) → Rq n q)).map
            (fun v => List.ofFn fun i => polyResidues (v i).coeffs))
          (ProbComp.eval (samplePolyListMod (sampleBitWidth q κ) n q
            (tailCountPreOrder chWord.1)))
          (((tailBound κ * n : ℕ) : ℝ≥0∞) / 2 ^ κ) := by
        refine (closeTo_samplePolyListMod n q κ (tailCountPreOrder chWord.1)).mono ?_
        gcongr
      refine CloseTo.bind hlistStep fun tailTape _ => ?_
      refine CloseTo.bind_right _ fun e2 _ => ?_
      refine CloseTo.bind_right _ fun e3 _ => ?_
      refine CloseTo.bind_right _ fun eLeaf _ => ?_
      refine CloseTo.bind_right _ fun p2Out _ => ?_
      split_ifs
      · simp only [ProbComp.eval_pure]; exact CloseTo.refl _
      · simp only [ProbComp.eval_pure]; exact CloseTo.refl _
    · simp only [ProbComp.eval_pure]
      exact (CloseTo.refl _).mono zero_le
  · simp only [add_zero, ← ENNReal.add_div, ← Nat.cast_add]
    gcongr
    dsimp only [n]
    rw [add_mul]
    omega

/-- `idealKeyHopWordGame` equals the unscaled ideal reduction `unscaledKeyHopReduction` on
`adv.toAdaptiveAdversary`. -/
theorem idealKeyHopWordGame_eq_unscaled
    (P : ℕ → CPABEParams) (noiseWordSampler : ℕ → ProbComp (List ℕ))
    (Q : ℕ → ℕ) (adv : WordCPABEAdversary) (κ : ℕ)
    (A : Matrix (Fin (1 + (P κ).numAttrs + Q κ)) (Fin 1) (Fin (P κ).n → ZMod (P κ).q))
    (b : Fin (1 + (P κ).numAttrs + Q κ) → Fin (P κ).n → ZMod (P κ).q) :
    idealKeyHopWordGame P noiseWordSampler Q adv κ A b =
      ProbComp.eval (unscaledKeyHopReduction (P κ)
        ((noiseWordSampler κ).map (coeffsVecOfList (P κ).n (P κ).q)) (Q κ)
        (isLogAdmissible (P κ)) (adv.toAdaptiveAdversary (P κ) (Q κ) κ) A b) := by
  unfold idealKeyHopWordGame
  simp only [unscaledKeyHopReduction_eq, keyHopReduction_eq, playAfterSetup_eq]
  simp only [ProbComp.eval_bind, ProbComp.eval_uniform, PMF.bind_map,
    PMF.monad_bind_eq_bind]
  let aUnpack := unpackKeyVec (fun j => Negacyclic.ofCoeffs (A j 0))
  let bUnpack := unpackKeyVec
    (fun j => Negacyclic.ofCoeffs ((((P κ).p : ℕ) : ZMod (P κ).q) • b j))
  have haDec : decodeMatrixCol (1 + (P κ).numAttrs + Q κ) (P κ).n
      (ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (A, b))).1 =
      List.ofFn fun j : Fin (1 + (P κ).numAttrs + Q κ) => polyResidues (A j 0) := by
    rw [decode_encodeSample]
    exact decodeMatrixCol_encodeMatrix A
  have hbDec : (decodeVecChunk (1 + (P κ).numAttrs + Q κ) (P κ).n
      (ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (A, b))).2).map
        (smulResidues (P κ).n (P κ).q (P κ).p) =
      List.ofFn fun j : Fin (1 + (P κ).numAttrs + Q κ) =>
        polyResidues (Negacyclic.ofCoeffs ((((P κ).p : ℕ) : ZMod (P κ).q) • b j)).coeffs := by
    rw [decode_encodeSample]
    exact smul_decodeVecChunk_encodeSample b
  have haAttrEq : (decodeMatrixCol (1 + (P κ).numAttrs + Q κ) (P κ).n
      (ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (A, b))).1 |>.drop 1).take
        (P κ).numAttrs =
      List.ofFn fun i : Fin (P κ).numAttrs => polyResidues (aUnpack.2.1 i).coeffs := by
    rw [haDec, list_drop_take_ofFn (by omega)]
    congr 1; funext i
    change _ = polyResidues ((unpackKeyVec fun j => Negacyclic.ofCoeffs (A j 0)).2.1 i).coeffs
    rw [unpackKeyVec_eq]
    dsimp only
    have hidx : keySlotEquiv (P κ).numAttrs (Q κ) (Sum.inl (Sum.inr i)) =
        ⟨1 + i.val, by omega⟩ :=
      Fin.ext (keySlotEquiv_inl_inr_val (P κ).numAttrs (Q κ) i)
    rw [hidx]
  have huEq : (decodeMatrixCol (1 + (P κ).numAttrs + Q κ) (P κ).n
      (ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (A, b))).1).drop
        (1 + (P κ).numAttrs) =
      List.ofFn fun u : Fin (Q κ) => polyResidues (aUnpack.2.2 u).coeffs := by
    rw [haDec, list_drop_ofFn_add]
    congr 1; funext u
    change _ = polyResidues ((unpackKeyVec fun j => Negacyclic.ofCoeffs (A j 0)).2.2 u).coeffs
    rw [unpackKeyVec_eq]
    dsimp only
    have hidx : keySlotEquiv (P κ).numAttrs (Q κ) (Sum.inr u) =
        ⟨1 + (P κ).numAttrs + u.val, by omega⟩ :=
      Fin.ext (keySlotEquiv_inr_val (P κ).numAttrs (Q κ) u)
    rw [hidx]
  have hpk0Eq : ((decodeVecChunk (1 + (P κ).numAttrs + Q κ) (P κ).n
      (ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (A, b))).2).map
        (smulResidues (P κ).n (P κ).q (P κ).p)).getD 0 (zerosList (P κ).n) =
      polyResidues bUnpack.1.coeffs := by
    rw [hbDec]
    simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,
      show 0 < 1 + (P κ).numAttrs + Q κ by omega, ↓reduceDIte, Option.getD_some]
    change _ = polyResidues ((unpackKeyVec fun j =>
      Negacyclic.ofCoeffs ((((P κ).p : ℕ) : ZMod (P κ).q) • b j)).1).coeffs
    rw [unpackKeyVec_eq]
    have hidx : keySlotEquiv (P κ).numAttrs (Q κ) (Sum.inl (Sum.inl ())) = ⟨0, by omega⟩ :=
      Fin.ext (keySlotEquiv_inl_inl_val (P κ).numAttrs (Q κ))
    rw [hidx]
  have hpkAttrEq : (((decodeVecChunk (1 + (P κ).numAttrs + Q κ) (P κ).n
      (ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (A, b))).2).map
        (smulResidues (P κ).n (P κ).q (P κ).p)).drop 1).take (P κ).numAttrs =
      List.ofFn fun i : Fin (P κ).numAttrs => polyResidues (bUnpack.2.1 i).coeffs := by
    rw [hbDec, list_drop_take_ofFn (by omega)]
    congr 1; funext i
    change _ = polyResidues ((unpackKeyVec fun j =>
      Negacyclic.ofCoeffs ((((P κ).p : ℕ) : ZMod (P κ).q) • b j)).2.1 i).coeffs
    rw [unpackKeyVec_eq]
    dsimp only
    have hidx : keySlotEquiv (P κ).numAttrs (Q κ) (Sum.inl (Sum.inr i)) =
        ⟨1 + i.val, by omega⟩ :=
      Fin.ext (keySlotEquiv_inl_inr_val (P κ).numAttrs (Q κ) i)
    rw [hidx]
  have hskUEq : ((decodeVecChunk (1 + (P κ).numAttrs + Q κ) (P κ).n
      (ModuleLWE.sampleDecoder.decode (ModuleLWE.encodeSample (A, b))).2).map
        (smulResidues (P κ).n (P κ).q (P κ).p)).drop (1 + (P κ).numAttrs) =
      List.ofFn fun u : Fin (Q κ) => polyResidues (bUnpack.2.2 u).coeffs := by
    rw [hbDec, list_drop_ofFn_add]
    congr 1; funext u
    change _ = polyResidues ((unpackKeyVec fun j =>
      Negacyclic.ofCoeffs ((((P κ).p : ℕ) : ZMod (P κ).q) • b j)).2.2 u).coeffs
    rw [unpackKeyVec_eq]
    dsimp only
    have hidx : keySlotEquiv (P κ).numAttrs (Q κ) (Sum.inr u) =
        ⟨1 + (P κ).numAttrs + u.val, by omega⟩ :=
      Fin.ext (keySlotEquiv_inr_val (P κ).numAttrs (Q κ) u)
    rw [hidx]
  rw [haAttrEq, huEq, hpk0Eq, hpkAttrEq, hskUEq]
  refine congrArg _ (funext fun a' => ?_)
  dsimp only [Function.comp_apply]
  let pk : PublicKey (P κ).n (P κ).q (P κ).numAttrs :=
    { a' := a', pk0 := bUnpack.1, pkAttr := bUnpack.2.1 }
  have hpkWord : encWordPublicKey (polyResidues a'.coeffs, polyResidues bUnpack.1.coeffs,
      List.ofFn fun i : Fin (P κ).numAttrs => polyResidues (bUnpack.2.1 i).coeffs) =
      encodePublicKey pk := by
    rw [encodePublicKey_eq]
  rw [hpkWord]
  have hp1 := run_keyGenWordOracle_eq (P κ) (Q κ) κ noiseWordSampler aUnpack.2.1 aUnpack.2.2
    bUnpack.2.2 (adv.phase1 κ (encodePublicKey pk)) []
  have hp1_rhs : ProbComp.eval (runWithKeyGen (P κ)
      ((noiseWordSampler κ).map (coeffsVecOfList (P κ).n (P κ).q)) aUnpack.2.1 aUnpack.2.2
      bUnpack.2.2 (fun _ => ∅) ((adv.toAdaptiveAdversary (P κ) (Q κ) κ).phase1 pk)) =
      (ProbComp.eval ((OracleComp.interpret
        (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
          (keyGenWordOracle (P κ).n (P κ).q (P κ).p (P κ).numAttrs (Q κ) κ noiseWordSampler
            (computeInvAttrVec (P κ).p (P κ).n (P κ).numAttrs
              (List.ofFn fun i => polyResidues (aUnpack.2.1 i).coeffs))
            (List.ofFn fun u => polyResidues (aUnpack.2.2 u).coeffs)
            (List.ofFn fun u => polyResidues (bUnpack.2.2 u).coeffs)))
        (adv.phase1 κ (encodePublicKey pk))).run [])).map
        (fun p1 => (({
          tree := decodeTreeFromPreOrder (P κ).q (P κ).numAttrs (P κ).hU p1.1.1.1
          msg₀ := coeffsOfResidues (P κ).n (P κ).q p1.1.1.2.1
          msg₁ := coeffsOfResidues (P κ).n (P κ).q p1.1.1.2.2 }, p1.1.2),
          wordLogToOracleLog (Q := Q κ) (U := (P κ).numAttrs) p1.2)) := by
    rw [toAdaptiveAdversary_phase1, runWithKeyGen_eq]
    simp only [OracleComp.interpret_bind, OracleComp.interpret_pure,
      StateT.run_bind, StateT.run_pure, ProbComp.eval_bind, ProbComp.eval_pure]
    rw [← wordLogToOracleLog_nil (Q := Q κ) (U := (P κ).numAttrs)]
    exact (congrArg (PMF.map (fun p1 => ((({
      tree := decodeTreeFromPreOrder (P κ).q (P κ).numAttrs (P κ).hU p1.1.1.1
      msg₀ := coeffsOfResidues (P κ).n (P κ).q p1.1.1.2.1
      msg₁ := coeffsOfResidues (P κ).n (P κ).q p1.1.1.2.2 } :
        Challenge (P κ).n (P κ).q (P κ).numAttrs), p1.1.2), p1.2)))
      hp1.symm).trans (PMF.map_comp _ _ _)
  change _ = (ProbComp.eval (runWithKeyGen (P κ)
      ((noiseWordSampler κ).map (coeffsVecOfList (P κ).n (P κ).q)) aUnpack.2.1 aUnpack.2.2
      bUnpack.2.2 (fun _ => ∅) ((adv.toAdaptiveAdversary (P κ) (Q κ) κ).phase1 pk))).bind
    fun a => ProbComp.eval (if isTreeValid (P κ) a.1.1.tree &&
      isLogAdmissible (P κ) a.1.1.tree a.2 then do
        let bit ← ProbComp.uniform Bool
        let ct ← encryptSample (P κ)
          ((noiseWordSampler κ).map (coeffsVecOfList (P κ).n (P κ).q)) pk a.1.1.tree
          (if bit then a.1.1.msg₁ else a.1.1.msg₀)
        let (guess, log₂) ← runWithKeyGen (P κ)
          ((noiseWordSampler κ).map (coeffsVecOfList (P κ).n (P κ).q)) aUnpack.2.1
          aUnpack.2.2 bUnpack.2.2 a.2
          ((adv.toAdaptiveAdversary (P κ) (Q κ) κ).phase2 a.1.2 ct)
        if isLogAdmissible (P κ) a.1.1.tree log₂ then return guess == bit else return false
      else return false)
  rw [hp1_rhs, PMF.bind_map]
  refine congrArg _ (funext fun ⟨⟨chWord, st⟩, log₁⟩ => ?_)
  dsimp only [Function.comp_apply]
  rw [isTreeValid_decodeTree_eq chWord.1]
  by_cases htree : isWellFormedPreOrder (P κ).q (P κ).numAttrs chWord.1 = true ∧
      hasDistinctLeavesPreOrder chWord.1 = true
  · let T := Classical.choose ((isValidPreOrder_eq_true_iff chWord.1).mp
      (isValidPreOrder_of_isWellFormedPreOrder htree.1))
    have hT : chWord.1 = preOrderOfTree T := Classical.choose_spec
      ((isValidPreOrder_eq_true_iff chWord.1).mp
        (isValidPreOrder_of_isWellFormedPreOrder htree.1))
    have hwT := (isWellFormedPreOrder_iff (P κ).q (P κ).numAttrs (P κ).hU T).mp
      (hT ▸ htree.1)
    have hltT := hwT.2
    have hdT : T.HasDistinctLeaves := (hasDistinctLeavesPreOrder_iff T).mp (hT ▸ htree.2)
    have htreeEq : decodeTreeFromPreOrder (P κ).q (P κ).numAttrs (P κ).hU chWord.1 =
        toFinTree (P κ).numAttrs (P κ).hU T := by
      simp [decodeTreeFromPreOrder_eq, htree, T]
    have hadm₁ : isLogAdmissibleWords (Q κ) chWord.1 log₁ =
        isLogAdmissible (P κ) (decodeTreeFromPreOrder (P κ).q (P κ).numAttrs (P κ).hU chWord.1)
          (wordLogToOracleLog (Q := Q κ) (U := (P κ).numAttrs) log₁) := by
      rw [htreeEq, hT]
      exact isLogAdmissibleWords_preOrderOfTree_eq T hltT log₁
    have htf : (isWellFormedPreOrder (P κ).q (P κ).numAttrs chWord.1 &&
        hasDistinctLeavesPreOrder chWord.1) = true := by simp [htree]
    rw [htf, Bool.true_and, hadm₁]
    by_cases hadm1 : isLogAdmissible (P κ)
        (decodeTreeFromPreOrder (P κ).q (P κ).numAttrs (P κ).hU chWord.1)
        (wordLogToOracleLog (Q := Q κ) (U := (P κ).numAttrs) log₁) = true
    · simp only [hadm1, Bool.and_true, ↓reduceIte, ProbComp.eval_bind, ProbComp.eval_uniform]
      refine congrArg _ (funext fun bit => ?_)
      rw [encryptSample_eq]
      simp only [ProbComp.eval_bind, ProbComp.eval_uniform, ProbComp.eval_pure, PMF.bind_bind]
      refine congrArg _ (funext fun r => ?_)
      dsimp only [Function.comp_def]
      have hrand_lhs :
          (PMF.uniformOfFintype (Fin (tailCountPreOrder chWord.1) → Rq (P κ).n (P κ).q)).bind
            (fun v =>
              (ProbComp.eval (noiseWordSampler κ)).bind fun e2 =>
              (ProbComp.eval (noiseWordSampler κ)).bind fun e3 =>
              (ProbComp.eval (sampleNoiseList noiseWordSampler κ (P κ).numAttrs)).bind fun eLeaf =>
                let tailTape := List.ofFn fun i => polyResidues (v i).coeffs
                let msg := if bit then chWord.2.2 else chWord.2.1
                let cLeaf := computeLeafCiphertexts (P κ).n (P κ).q (P κ).numAttrs
                  (List.ofFn fun i : Fin (P κ).numAttrs => polyResidues (bUnpack.2.1 i).coeffs)
                  chWord.1 (polyResidues r.coeffs) tailTape
                  (eLeaf.map (smulResidues (P κ).n (P κ).q (P κ).p))
                let cPrime := addResiduesPad (P κ).n (P κ).q
                  (Cslib.negacyclicMulResidues (P κ).n (P κ).q
                    (polyResidues a'.coeffs) (polyResidues r.coeffs))
                  (smulResidues (P κ).n (P κ).q (P κ).p e2)
                let cMain := addResiduesPad (P κ).n (P κ).q
                  (addResiduesPad (P κ).n (P κ).q
                    (Cslib.negacyclicMulResidues (P κ).n (P κ).q
                      (polyResidues bUnpack.1.coeffs) (polyResidues r.coeffs))
                    (smulResidues (P κ).n (P κ).q (P κ).p e3)) msg
                let ctWords := encWordCiphertext (chWord.1, cLeaf, cPrime, cMain)
                (ProbComp.eval ((OracleComp.interpret
                  (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                    (keyGenWordOracle (P κ).n (P κ).q (P κ).p (P κ).numAttrs (Q κ) κ
                      noiseWordSampler
                      (computeInvAttrVec (P κ).p (P κ).n (P κ).numAttrs
                        (List.ofFn fun i => polyResidues (aUnpack.2.1 i).coeffs))
                      (List.ofFn fun u => polyResidues (aUnpack.2.2 u).coeffs)
                      (List.ofFn fun u => polyResidues (bUnpack.2.2 u).coeffs)))
                  (adv.phase2 κ st ctWords)).run log₁)).bind fun p2Out =>
                  if isLogAdmissibleWords (Q κ) chWord.1 p2Out.2 then PMF.pure (p2Out.1 == bit)
                  else PMF.pure false) =
          ((ProbComp.eval (sampleTreeRandomness (n := (P κ).n) (q := (P κ).q) T)).map
              (fun rand (i : Fin (P κ).numAttrs) => shareMap T r rand i.val)).bind
            (fun sharesFin =>
              (ProbComp.eval (noiseWordSampler κ)).bind fun e2 =>
              (ProbComp.eval (noiseWordSampler κ)).bind fun e3 =>
              (PMF.piFin fun _ : Fin (P κ).numAttrs =>
                  ProbComp.eval (noiseWordSampler κ)).bind fun eLeafFn =>
                let msg := if bit then chWord.2.2 else chWord.2.1
                let cLeaf := List.ofFn fun i : Fin (P κ).numAttrs => polyResidues
                  (if i ∈ (toFinTree (P κ).numAttrs (P κ).hU T).leafAttrs then
                    bUnpack.2.1 i * sharesFin i +
                      (((P κ).p : ℕ) : ZMod (P κ).q) •
                        Negacyclic.ofCoeffs (coeffsVecOfList (P κ).n (P κ).q (eLeafFn i))
                  else 0).coeffs
                let cPrime := polyResidues
                  (a' * r + (((P κ).p : ℕ) : ZMod (P κ).q) •
                    Negacyclic.ofCoeffs (coeffsVecOfList (P κ).n (P κ).q e2)).coeffs
                let cMain := polyResidues
                  (bUnpack.1 * r + (((P κ).p : ℕ) : ZMod (P κ).q) •
                    Negacyclic.ofCoeffs (coeffsVecOfList (P κ).n (P κ).q e3) +
                    coeffsOfResidues (P κ).n (P κ).q msg).coeffs
                let ctWords := encWordCiphertext (chWord.1, cLeaf, cPrime, cMain)
                (ProbComp.eval ((OracleComp.interpret
                  (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
                    (keyGenWordOracle (P κ).n (P κ).q (P κ).p (P κ).numAttrs (Q κ) κ
                      noiseWordSampler
                      (computeInvAttrVec (P κ).p (P κ).n (P κ).numAttrs
                        (List.ofFn fun i => polyResidues (aUnpack.2.1 i).coeffs))
                      (List.ofFn fun u => polyResidues (aUnpack.2.2 u).coeffs)
                      (List.ofFn fun u => polyResidues (bUnpack.2.2 u).coeffs)))
                  (adv.phase2 κ st ctWords)).run log₁)).bind fun p2Out =>
                  if isLogAdmissibleWords (Q κ) chWord.1 p2Out.2 then PMF.pure (p2Out.1 == bit)
                  else PMF.pure false) := by
        have hlenEq : ∀ v : Fin (tailCountPreOrder chWord.1) → Rq (P κ).n (P κ).q,
            tailCountPreOrder (preOrderOfTree T) ≤
              (List.ofFn fun i => polyResidues (v i).coeffs).length := by
          intro v; rw [List.length_ofFn, ← hT]
        have htapeEq : ∀ v : Fin (tailCountPreOrder chWord.1) → Rq (P κ).n (P κ).q,
            ∀ l ∈ (List.ofFn fun i => polyResidues (v i).coeffs),
              l.length = (P κ).n ∧ ∀ x ∈ l, x < (P κ).q := by
          intro v l hl
          simp only [List.mem_ofFn] at hl
          obtain ⟨i, rfl⟩ := hl
          exact mem_polyResidues_lt (P κ).hq.pos _
        have hevalLeaf : ProbComp.eval (sampleNoiseList noiseWordSampler κ (P κ).numAttrs) =
            (PMF.piFin fun _ : Fin (P κ).numAttrs =>
              ProbComp.eval (noiseWordSampler κ)).map List.ofFn := by
          rw [sampleNoiseList_eq, eval_replicate_mapM]
        rw [← sampleTreeRandomness_eq_buildTreeRand T, PMF.map_comp, PMF.bind_map]
        generalize chWord.1 = w at hT hlenEq htapeEq ⊢
        subst hT
        refine congrArg _ (funext fun v => ?_)
        refine congrArg _ (funext fun e2 => ?_)
        refine congrArg _ (funext fun e3 => ?_)
        rw [hevalLeaf, PMF.bind_map]
        refine congrArg _ (funext fun eLeafFn => ?_)
        dsimp only [Function.comp_apply]
        have hcLeaf : computeLeafCiphertexts (P κ).n (P κ).q (P κ).numAttrs
            (List.ofFn fun i : Fin (P κ).numAttrs => polyResidues (bUnpack.2.1 i).coeffs)
            (preOrderOfTree T) (polyResidues r.coeffs)
            (List.ofFn fun i => polyResidues (v i).coeffs)
            ((List.ofFn eLeafFn).map (smulResidues (P κ).n (P κ).q (P κ).p)) =
            List.ofFn fun i : Fin (P κ).numAttrs => polyResidues
              (if i ∈ (toFinTree (P κ).numAttrs (P κ).hU T).leafAttrs then
                bUnpack.2.1 i * shareMap T r (buildTreeRand T
                  (List.ofFn fun i => polyResidues (v i).coeffs)) i.val +
                  (((P κ).p : ℕ) : ZMod (P κ).q) •
                    Negacyclic.ofCoeffs (coeffsVecOfList (P κ).n (P κ).q (eLeafFn i))
              else 0).coeffs := by
          have hm : (List.ofFn eLeafFn).map (smulResidues (P κ).n (P κ).q (P κ).p) =
              List.ofFn fun i : Fin (P κ).numAttrs => polyResidues
                ((((P κ).p : ℕ) : ZMod (P κ).q) •
                  Negacyclic.ofCoeffs (coeffsVecOfList (P κ).n (P κ).q (eLeafFn i))).coeffs := by
            rw [List.map_ofFn]
            congr 1; funext i
            dsimp only [Function.comp_apply]
            rw [smulResidues_coeffsVecOfList (P κ).hq.pos, coeffsOfResidues_eq]
          rw [hm]
          exact computeLeafCiphertexts_eq_polyResidues (P κ).hU bUnpack.2.1 T hltT hdT r
            (List.ofFn fun i => polyResidues (v i).coeffs) (hlenEq v) (htapeEq v) _
        have hcPrime : addResiduesPad (P κ).n (P κ).q
            (Cslib.negacyclicMulResidues (P κ).n (P κ).q
              (polyResidues a'.coeffs) (polyResidues r.coeffs))
            (smulResidues (P κ).n (P κ).q (P κ).p e2) =
            polyResidues (a' * r + (((P κ).p : ℕ) : ZMod (P κ).q) •
              Negacyclic.ofCoeffs (coeffsVecOfList (P κ).n (P κ).q e2)).coeffs := by
          rw [negacyclicMulResidues_coeffs, smulResidues_coeffsVecOfList (P κ).hq.pos e2,
            addResiduesPad_coeffs, coeffsOfResidues_eq]
        have hcMain : addResiduesPad (P κ).n (P κ).q
            (addResiduesPad (P κ).n (P κ).q
              (Cslib.negacyclicMulResidues (P κ).n (P κ).q (polyResidues bUnpack.1.coeffs)
                (polyResidues r.coeffs))
              (smulResidues (P κ).n (P κ).q (P κ).p e3))
            (if bit then chWord.2.2 else chWord.2.1) =
            polyResidues (bUnpack.1 * r + (((P κ).p : ℕ) : ZMod (P κ).q) •
              Negacyclic.ofCoeffs (coeffsVecOfList (P κ).n (P κ).q e3) +
              coeffsOfResidues (P κ).n (P κ).q
                (if bit then chWord.2.2 else chWord.2.1)).coeffs := by
          rw [negacyclicMulResidues_coeffs, smulResidues_coeffsVecOfList (P κ).hq.pos e3,
            addResiduesPad_coeffs, addResiduesPad_coeffs_of_arbitrary_rhs, coeffsOfResidues_eq]
        rw [hcLeaf, hcPrime, hcMain]
      rw [hrand_lhs, eval_shareMap_toFinTree (P κ).hU T hltT r, ← htreeEq, PMF.bind_map]
      refine congrArg _ (funext fun rand => ?_)
      dsimp only [Function.comp_apply]
      rw [ProbComp.eval_freeMMap, PMF.bind_map]
      refine congrArg _ (funext fun e2 => ?_)
      dsimp only [Function.comp_apply]
      rw [PMF.bind_map]
      refine congrArg _ (funext fun e3 => ?_)
      dsimp only [Function.comp_apply]
      have hrepLeaf : ProbComp.eval (OracleComp.replicateFin (P κ).numAttrs
          ((noiseWordSampler κ).map (coeffsVecOfList (P κ).n (P κ).q))) =
          (PMF.piFin fun _ : Fin (P κ).numAttrs => ProbComp.eval (noiseWordSampler κ)).map
            (fun f i => coeffsVecOfList (P κ).n (P κ).q (f i)) := by
        rw [ProbComp.eval_replicateFin, ← PMF.iid_eq_pi, ← PMF.piFin_const,
          ← PMF.piFin_map]
        simp only [ProbComp.eval_freeMMap]
      rw [hrepLeaf, PMF.bind_map]
      refine congrArg _ (funext fun eLeafFn => ?_)
      dsimp only [Function.comp_apply]
      rw [PMF.pure_bind]
      set ct := encryptWithCoins (P κ).p pk
        (decodeTreeFromPreOrder (P κ).q (P κ).numAttrs (P κ).hU chWord.1)
        (if bit then coeffsOfResidues (P κ).n (P κ).q chWord.2.2
          else coeffsOfResidues (P κ).n (P κ).q chWord.2.1)
        r rand
        (fun i => Negacyclic.ofCoeffs (coeffsVecOfList (P κ).n (P κ).q (eLeafFn i)))
        (Negacyclic.ofCoeffs (coeffsVecOfList (P κ).n (P κ).q e2))
        (Negacyclic.ofCoeffs (coeffsVecOfList (P κ).n (P κ).q e3))
      have hctWord : encWordCiphertext (chWord.1,
          List.ofFn fun i : Fin (P κ).numAttrs => polyResidues
            (if i ∈ (decodeTreeFromPreOrder (P κ).q (P κ).numAttrs (P κ).hU chWord.1).leafAttrs then
              bUnpack.2.1 i * shareMap
                (decodeTreeFromPreOrder (P κ).q (P κ).numAttrs (P κ).hU chWord.1) r rand i +
                (((P κ).p : ℕ) : ZMod (P κ).q) •
                  Negacyclic.ofCoeffs (coeffsVecOfList (P κ).n (P κ).q (eLeafFn i))
            else 0).coeffs,
          polyResidues (a' * r + (((P κ).p : ℕ) : ZMod (P κ).q) •
            Negacyclic.ofCoeffs (coeffsVecOfList (P κ).n (P κ).q e2)).coeffs,
          polyResidues (bUnpack.1 * r + (((P κ).p : ℕ) : ZMod (P κ).q) •
            Negacyclic.ofCoeffs (coeffsVecOfList (P κ).n (P κ).q e3) +
            coeffsOfResidues (P κ).n (P κ).q (if bit then chWord.2.2 else chWord.2.1)).coeffs) =
          encodeCiphertext ct := by
        rw [encodeCiphertext_eq]
        congr 1
        simp only [Prod.mk.injEq]
        refine ⟨?_, ?_, ?_, ?_⟩
        · change chWord.1 =
              preOrderOfFinTree (decodeTreeFromPreOrder (P κ).q (P κ).numAttrs (P κ).hU chWord.1)
          rw [htreeEq, preOrderOfFinTree_toFinTree (P κ).hU T hltT, ← hT]
        · congr 1; funext i
          simp only [ct, encryptWithCoins_cLeaf, pk]
          split_ifs
          · rw [mul_comm]
          · rfl
        · simp only [ct, encryptWithCoins_cPrime, pk, mul_comm r a']
        · simp only [ct, encryptWithCoins_cMain, pk, mul_comm r bUnpack.1]
          cases bit <;> rfl
      rw [hctWord]
      have hp2 := run_keyGenWordOracle_eq (P κ) (Q κ) κ noiseWordSampler aUnpack.2.1 aUnpack.2.2
        bUnpack.2.2 (adv.phase2 κ st (encodeCiphertext ct)) log₁
      have hp2_rhs : ProbComp.eval (runWithKeyGen (P κ)
          ((noiseWordSampler κ).map (coeffsVecOfList (P κ).n (P κ).q)) aUnpack.2.1 aUnpack.2.2
          bUnpack.2.2 (wordLogToOracleLog (Q := Q κ) (U := (P κ).numAttrs) log₁)
          ((adv.toAdaptiveAdversary (P κ) (Q κ) κ).phase2 st ct)) =
          (ProbComp.eval ((OracleComp.interpret
            (OracleComp.sumHandler (fun m => StateT.lift (ProbComp.unifFin m))
              (keyGenWordOracle (P κ).n (P κ).q (P κ).p (P κ).numAttrs (Q κ) κ noiseWordSampler
                (computeInvAttrVec (P κ).p (P κ).n (P κ).numAttrs
                  (List.ofFn fun i => polyResidues (aUnpack.2.1 i).coeffs))
                (List.ofFn fun u => polyResidues (aUnpack.2.2 u).coeffs)
                (List.ofFn fun u => polyResidues (bUnpack.2.2 u).coeffs)))
            (adv.phase2 κ st (encodeCiphertext ct))).run log₁)).map
            (Prod.map id (wordLogToOracleLog (Q := Q κ) (U := (P κ).numAttrs))) := by
        rw [toAdaptiveAdversary_phase2, runWithKeyGen_eq]
        exact hp2.symm
      rw [hp2_rhs, PMF.bind_map]
      refine congrArg _ (funext fun p2Out => ?_)
      dsimp only [Function.comp_apply]
      have hadm₂ : isLogAdmissibleWords (Q κ) chWord.1 p2Out.2 =
          isLogAdmissible (P κ)
            (decodeTreeFromPreOrder (P κ).q (P κ).numAttrs (P κ).hU chWord.1)
            (wordLogToOracleLog (Q := Q κ) (U := (P κ).numAttrs) p2Out.2) := by
        rw [htreeEq, hT]
        exact isLogAdmissibleWords_preOrderOfTree_eq T hltT p2Out.2
      rw [hadm₂]
      simp only [Prod.map, id_eq]
      split_ifs <;> simp only [ProbComp.eval_pure]
    · have hf := Bool.eq_false_iff.mpr hadm1
      simp only [hf, Bool.and_false, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]
  · have htf : (isWellFormedPreOrder (P κ).q (P κ).numAttrs chWord.1 &&
        hasDistinctLeavesPreOrder chWord.1) = false := by
      rw [Bool.and_eq_false_iff]
      simpa only [Bool.not_eq_true] using not_and_or.mp htree
    simp only [htf, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ProbComp.eval_pure]

end Papers.arxiv_2401_14076
