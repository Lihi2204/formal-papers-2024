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

public import Papers.arxiv_2401_14076.NativeTree
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Bounds
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.PowMod
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Plain
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.List.Size
import CslibFrontier.Tactic.PolyTime

/-!
# Polynomial-Time Certificates for Pre-Order Access Tree Operations

Certifies that `isValidPreOrder`, `isWellFormedPreOrder`, `preOrderLeaves`,
`hasDistinctLeavesPreOrder`, `evalSatPreOrder`, `tailCountPreOrder`, `zerosList`, `smulResidues`,
`evalSharePolyList`, `sharePreOrderDet`, and `lookupLeafShare` run in uniform deterministic
polynomial time (`ComputableInPolyTime`).
-/

public section

namespace Papers.arxiv_2401_14076

open Turing.MultiTapeTM

private lemma length_encTreeOp_le (op : TreeOp) :
    (encTreeOp op).length = 4 + 2 * op.2.1 + op.2.2 :=
  length_encTreeOp op

/-- Uniform polynomial-time validation of pre-order access tree instructions. -/
@[fun_prop]
theorem computableInPolyTime_isValidPreOrder :
    ComputableInPolyTime isValidPreOrder (encList encTreeOp) encBool := by
  have hinit : ComputableInPolyTime (fun _ : List TreeOp => (true, 1))
      (encList encTreeOp) (encPair encBool encUnary) := by
    polytime
  have hstep : ComputableInPolyTime
      (fun p : (Bool × ℕ) × TreeOp => preOrderValidStep p.1 p.2)
      (encPair (encPair encBool encUnary) encTreeOp) (encPair encBool encUnary) := by
    have heqStep :
        (fun p : (Bool × ℕ) × TreeOp => preOrderValidStep p.1 p.2) =
        (fun p : (Bool × ℕ) × TreeOp =>
          if !p.1.1 || p.1.2 == 0 then (false, 0)
          else if p.2.1 then (true, p.1.2 - 1 + p.2.2.2)
          else if p.2.2.2 == 0 then (true, p.1.2 - 1)
          else (false, 0)) := by
      funext p; rw [preOrderValidStep_eq]
    rw [heqStep]
    polytime
  have hspec := ComputableInPolyTime.foldl_spec ComputableInPolyTime.id' hinit hstep
    (fun _ consumed st => st.2 ≤ 1 + (consumed.map fun op => op.2.2).sum)
    (fun _ => by simp)
    (fun _ consumed st op _ hle => by
      rw [preOrderValidStep_eq]
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      split_ifs <;> omega)
    (size := fun ops => 4 + 2 * (encList encTreeOp ops).length)
    ((PolyBounded.const 4).add ((PolyBounded.const 2).mul PolyBounded.self))
    (fun ops consumed st hpref hle => by
      have hsum : (consumed.map fun op => op.2.2).sum ≤ (encList encTreeOp ops).length := by
        have h1 : (consumed.map fun op => op.2.2).sum ≤
            (consumed.map fun op => (encTreeOp op).length).sum := by
          apply List.sum_le_sum
          intro op _
          rw [length_encTreeOp_le]
          omega
        have h2 := sum_length_le_length_encList encTreeOp consumed
        have h3 := length_encList_sublist encTreeOp hpref.sublist
        omega
      rw [length_encPair]
      simp only [encBool_apply, List.length_singleton, encUnary_apply, List.length_replicate]
      omega)
  have hfold := hspec.1
  have h1 := (ComputableInPolyTime.fst encBool encUnary).comp hfold
  have h2 : ComputableInPolyTime
      (fun ops => (ops.foldl preOrderValidStep (true, 1)).2 == 0)
      (encList encTreeOp) encBool :=
    ComputableInPolyTime.unary_beq ((ComputableInPolyTime.snd encBool encUnary).comp hfold)
      (by polytime)
  exact ComputableInPolyTime.bool_and' h1 h2

/-- Uniform polynomial-time well-formedness check on pre-order access trees. -/
@[fun_prop]
theorem computableInPolyTime_isWellFormedPreOrder :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × List TreeOp => isWellFormedPreOrder x.1.1 x.1.2 x.2)
      (encPair (encPair encNat encUnary) (encList encTreeOp)) encBool := by
  have hv : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × List TreeOp => isValidPreOrder x.2)
      (encPair (encPair encNat encUnary) (encList encTreeOp)) encBool :=
    computableInPolyTime_isValidPreOrder.comp
      (ComputableInPolyTime.snd (encPair encNat encUnary) (encList encTreeOp))
  have htest : ComputableInPolyTime
      (fun p : (ℕ × ℕ) × TreeOp =>
        if p.2.1 then decide (1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ p.2.2.2 ∧ p.2.2.2 < p.1.1)
        else decide (p.2.2.1 < p.1.2))
      (encPair (encPair encNat encUnary) encTreeOp) encBool := by
    have hq : ComputableInPolyTime (fun p : (ℕ × ℕ) × TreeOp => p.1.1)
        (encPair (encPair encNat encUnary) encTreeOp) encNat := by
      polytime
    have harityBin : ComputableInPolyTime (fun p : (ℕ × ℕ) × TreeOp => p.2.2.2)
        (encPair (encPair encNat encUnary) encTreeOp) encNat :=
      ComputableInPolyTime.unary_to_binary.comp (by polytime)
    have hltq : ComputableInPolyTime (fun p : (ℕ × ℕ) × TreeOp => decide (p.2.2.2 < p.1.1))
        (encPair (encPair encNat encUnary) encTreeOp) encBool :=
      ComputableInPolyTime.binary_lt' harityBin hq
    have hnode : ComputableInPolyTime
        (fun p : (ℕ × ℕ) × TreeOp =>
          decide (1 ≤ p.2.2.1) && decide (p.2.2.1 ≤ p.2.2.2) && decide (p.2.2.2 < p.1.1))
        (encPair (encPair encNat encUnary) encTreeOp) encBool := by
      have c1 : ComputableInPolyTime (fun p : (ℕ × ℕ) × TreeOp => decide (1 ≤ p.2.2.1))
          (encPair (encPair encNat encUnary) encTreeOp) encBool := by
        polytime
      have c2 : ComputableInPolyTime (fun p : (ℕ × ℕ) × TreeOp => decide (p.2.2.1 ≤ p.2.2.2))
          (encPair (encPair encNat encUnary) encTreeOp) encBool := by
        polytime
      exact ComputableInPolyTime.bool_and' (ComputableInPolyTime.bool_and' c1 c2) hltq
    have hleaf : ComputableInPolyTime (fun p : (ℕ × ℕ) × TreeOp => decide (p.2.2.1 < p.1.2))
        (encPair (encPair encNat encUnary) encTreeOp) encBool := by
      polytime
    have hif := ComputableInPolyTime.ite
      (show ComputableInPolyTime (fun p : (ℕ × ℕ) × TreeOp => p.2.1)
        (encPair (encPair encNat encUnary) encTreeOp) encBool by polytime)
      hnode hleaf
    have heq :
        (fun p : (ℕ × ℕ) × TreeOp =>
          if p.2.1 then decide (1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ p.2.2.2 ∧ p.2.2.2 < p.1.1)
          else decide (p.2.2.1 < p.1.2)) =
        (fun p : (ℕ × ℕ) × TreeOp =>
          if p.2.1 then
            decide (1 ≤ p.2.2.1) && decide (p.2.2.1 ≤ p.2.2.2) && decide (p.2.2.2 < p.1.1)
          else decide (p.2.2.1 < p.1.2)) := by
      funext p
      cases p.2.1 <;> simp [Bool.and_assoc]
    exact heq ▸ hif
  have hall := ComputableInPolyTime.allWith htest
    (ComputableInPolyTime.fst (encPair encNat encUnary) (encList encTreeOp))
    (ComputableInPolyTime.snd (encPair encNat encUnary) (encList encTreeOp))
  exact ComputableInPolyTime.bool_and' hv hall

/-- Uniform polynomial-time extraction of leaf attribute labels from pre-order trees. -/
@[fun_prop]
theorem computableInPolyTime_preOrderLeaves :
    ComputableInPolyTime preOrderLeaves (encList encTreeOp) (encList encUnary) := by
  have heq : preOrderLeaves = fun ops : List TreeOp =>
      ops.flatMap fun op => if op.1 then [] else [op.2.1] :=
    funext preOrderLeaves_eq
  rw [heq]
  refine ComputableInPolyTime.flatMapWithInput ComputableInPolyTime.id' ?_
  have hcond : ComputableInPolyTime (fun p : List TreeOp × TreeOp => p.2.1)
      (encPair (encList encTreeOp) encTreeOp) encBool := by
    polytime
  have hthen : ComputableInPolyTime (fun _ : List TreeOp × TreeOp => ([] : List ℕ))
      (encPair (encList encTreeOp) encTreeOp) (encList encUnary) := by
    polytime
  have helse : ComputableInPolyTime (fun p : List TreeOp × TreeOp => [p.2.2.1])
      (encPair (encList encTreeOp) encTreeOp) (encList encUnary) := by
    polytime
  exact ComputableInPolyTime.ite hcond hthen helse

/-- Uniform polynomial-time distinct-leaves check on pre-order trees. -/
@[fun_prop]
theorem computableInPolyTime_hasDistinctLeavesPreOrder :
    ComputableInPolyTime hasDistinctLeavesPreOrder (encList encTreeOp) encBool := by
  have hleaves := computableInPolyTime_preOrderLeaves
  have htest : ComputableInPolyTime (fun p : List ℕ × ℕ => List.count p.2 p.1 == 1)
      (encPair (encList encUnary) encUnary) encBool := by
    have hc : ComputableInPolyTime (fun p : List ℕ × ℕ => p.1.count p.2)
        (encPair (encList encUnary) encUnary) encUnary :=
      ComputableInPolyTime.countWithInput
        (ComputableInPolyTime.fst (encList encUnary) encUnary)
        (ComputableInPolyTime.snd (encList encUnary) encUnary)
    exact ComputableInPolyTime.unary_beq hc (by polytime)
  exact ComputableInPolyTime.allWith (encP := encList encUnary) htest hleaves hleaves

/-- Uniform polynomial-time evaluation of access-tree satisfaction on pre-order instructions. -/
@[fun_prop]
theorem computableInPolyTime_evalSatPreOrder :
    ComputableInPolyTime (fun x : List TreeOp × List ℕ => evalSatPreOrder x.1 x.2)
      (encPair (encList encTreeOp) (encList encNat)) encBool := by
  have hlist : ComputableInPolyTime (fun x : List TreeOp × List ℕ => x.1.reverse)
      (encPair (encList encTreeOp) (encList encNat)) (encList encTreeOp) :=
    (ComputableInPolyTime.listReverse encTreeOp).comp
      (ComputableInPolyTime.fst (encList encTreeOp) (encList encNat))
  have hinit : ComputableInPolyTime (fun _ : List TreeOp × List ℕ => ([] : List Bool))
      (encPair (encList encTreeOp) (encList encNat)) (encList encBool) := by
    polytime
  have hpar : ComputableInPolyTime (fun x : List TreeOp × List ℕ => x.2)
      (encPair (encList encTreeOp) (encList encNat)) (encList encNat) :=
    ComputableInPolyTime.snd (encList encTreeOp) (encList encNat)
  have hstep : ComputableInPolyTime
      (fun p : (List ℕ × List Bool) × TreeOp => evalSatPreOrderStep p.1.1 p.1.2 p.2)
      (encPair (encPair (encList encNat) (encList encBool)) encTreeOp) (encList encBool) := by
    have hcond : ComputableInPolyTime (fun p : (List ℕ × List Bool) × TreeOp => p.2.1)
        (encPair (encPair (encList encNat) (encList encBool)) encTreeOp) encBool := by
      polytime
    have hnode : ComputableInPolyTime
        (fun p : (List ℕ × List Bool) × TreeOp =>
          decide (p.2.2.1 ≤ (p.1.2.take p.2.2.2).count true) :: p.1.2.drop p.2.2.2)
        (encPair (encPair (encList encNat) (encList encBool)) encTreeOp) (encList encBool) := by
      polytime
    have hmem : ComputableInPolyTime
        (fun p : (List ℕ × List Bool) × TreeOp => decide (p.2.2.1 ∈ p.1.1))
        (encPair (encPair (encList encNat) (encList encBool)) encTreeOp) encBool := by
      have ha : ComputableInPolyTime (fun p : (List ℕ × List Bool) × TreeOp => p.2.2.1)
          (encPair (encPair (encList encNat) (encList encBool)) encTreeOp) encNat :=
        ComputableInPolyTime.unary_to_binary.comp (by polytime)
      have hl : ComputableInPolyTime (fun p : (List ℕ × List Bool) × TreeOp => p.1.1)
          (encPair (encPair (encList encNat) (encList encBool)) encTreeOp) (encList encNat) := by
        polytime
      have hany := ComputableInPolyTime.anyWith
        (show ComputableInPolyTime (fun z : ℕ × ℕ => z.1 == z.2)
          (encPair encNat encNat) encBool by polytime)
        ha hl
      have heq :
          (fun p : (List ℕ × List Bool) × TreeOp => decide (p.2.2.1 ∈ p.1.1)) =
          (fun p : (List ℕ × List Bool) × TreeOp => p.1.1.any fun a => p.2.2.1 == a) := by
        funext p
        apply Bool.eq_iff_iff.mpr
        simp only [decide_eq_true_eq, List.any_eq_true, beq_iff_eq]
        exact ⟨fun h => ⟨p.2.2.1, h, rfl⟩, fun ⟨a, ha, he⟩ => he ▸ ha⟩
      exact heq ▸ hany
    have hleaf : ComputableInPolyTime
        (fun p : (List ℕ × List Bool) × TreeOp => decide (p.2.2.1 ∈ p.1.1) :: p.1.2)
        (encPair (encPair (encList encNat) (encList encBool)) encTreeOp) (encList encBool) :=
      (ComputableInPolyTime.cons encBool).comp (hmem.prod (by polytime))
    exact ComputableInPolyTime.ite hcond hnode hleaf
  have hspec := ComputableInPolyTime.foldlWith_spec hpar hlist hinit hstep
    (fun _ consumed st => st.length ≤ consumed.length)
    (fun _ => le_rfl)
    (fun _ consumed st op _ hle => by
      rw [evalSatPreOrderStep_eq]
      split_ifs <;> simp [List.length_drop] <;> omega)
    (size := fun x : List TreeOp × List ℕ => 3 * (encList encTreeOp x.1).length)
    ((PolyBounded.const 3).mul
      ((ComputableInPolyTime.fst (encList encTreeOp) (encList encNat)).polyBounded_length))
    (fun x consumed st hpref hle => by
      have hc : consumed.length ≤ x.1.length := by
        have := hpref.length_le; simpa using this
      have hx : x.1.length ≤ (encList encTreeOp x.1).length :=
        length_le_length_encList encTreeOp x.1
      have hlen : (encList encBool st).length ≤ st.length * (2 * 1 + 1) :=
        length_encList_le encBool st (fun b _ => by simp)
      omega)
  exact ComputableInPolyTime.listHeadDWithInput hspec.1
    (show ComputableInPolyTime (fun _ : List TreeOp × List ℕ => false)
      (encPair (encList encTreeOp) (encList encNat)) encBool by polytime)

/-- Uniform polynomial-time computation of `tailCountPreOrder`. -/
@[fun_prop]
theorem computableInPolyTime_tailCountPreOrder :
    ComputableInPolyTime tailCountPreOrder (encList encTreeOp) encUnary := by
  have hinit : ComputableInPolyTime (fun _ : List TreeOp => 0) (encList encTreeOp) encUnary := by
    polytime
  have hstep : ComputableInPolyTime
      (fun p : ℕ × TreeOp => p.1 + if p.2.1 then p.2.2.1 - 1 else 0)
      (encPair encUnary encTreeOp) encUnary := by
    polytime
  have hfold := ComputableInPolyTime.foldl_spec
    (step := fun acc op => acc + if op.1 then op.2.1 - 1 else 0)
    ComputableInPolyTime.id' hinit hstep
    (fun _ consumed acc => acc ≤ (consumed.map fun op => (encTreeOp op).length).sum)
    (fun _ => by simp)
    (fun _ consumed acc op _ hle => by
      simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
      have hl := length_encTreeOp_le op
      have hsub : op.2.1 - 1 ≤ op.2.1 := Nat.sub_le _ _
      split_ifs <;> omega)
    (size := fun ops => (encList encTreeOp ops).length)
    PolyBounded.self
    (fun ops consumed acc hpref hle => by
      have h1 := sum_length_le_length_encList encTreeOp consumed
      have h2 := length_encList_sublist encTreeOp hpref.sublist
      simp only [encUnary_apply, List.length_replicate]
      omega)
  have heq : ∀ ops : List TreeOp, tailCountPreOrder ops =
      ops.foldl (fun acc op => acc + if op.1 then op.2.1 - 1 else 0) 0 := by
    intro ops
    have : ∀ init : ℕ, ops.foldl (fun acc op => acc + if op.1 then op.2.1 - 1 else 0) init =
        init + tailCountPreOrder ops := by
      induction ops with
      | nil => intro init; simp [tailCountPreOrder_eq]
      | cons op rest ih =>
        intro init
        simp only [List.foldl_cons, tailCountPreOrder_eq, List.map_cons, List.sum_cons, ih]
        omega
    simpa using (this 0).symm
  have hfun : tailCountPreOrder =
      fun ops => ops.foldl (fun acc op => acc + if op.1 then op.2.1 - 1 else 0) 0 :=
    funext heq
  exact hfun ▸ hfold.1

private lemma length_encList_nat_le (l : List ℕ) (p k : ℕ)
    (hlen : l.length ≤ k) (hle : ∀ x ∈ l, x ≤ p) :
    (encList encNat l).length ≤ k * (2 * (encNat p).length + 1) := by
  have h1 : ∀ a ∈ l, (encNat a).length ≤ (encNat p).length := by
    intro a ha
    simpa only [encNat_apply, ← Nat.size_eq_bits_len] using Nat.size_le_size (hle a ha)
  exact (length_encList_le encNat l h1).trans (Nat.mul_le_mul_right _ hlen)

private lemma zerosList_bound (n q : ℕ) :
    (encList encNat (zerosList n)).length ≤ n * (2 * (encNat q).length + 1) :=
  length_encList_nat_le (zerosList n) q n (by simp [zerosList_eq])
    (fun x hx => by
      rw [zerosList_eq] at hx
      rcases List.mem_replicate.mp hx with ⟨_, rfl⟩
      exact Nat.zero_le q)

/-- Uniform polynomial-time construction of `zerosList`. -/
@[fun_prop]
theorem computableInPolyTime_zerosList :
    ComputableInPolyTime zerosList encUnary (encList encNat) := by
  have heq : zerosList = fun n => List.replicate n 0 := funext zerosList_eq
  rw [heq]
  polytime

/-- Uniform polynomial-time scalar multiplication of residue lists modulo `q`. -/
@[fun_prop]
theorem computableInPolyTime_smulResidues :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (ℕ × List ℕ) => smulResidues x.1.1 x.1.2 x.2.1 x.2.2)
      (encPair (encPair encUnary encNat) (encPair encNat (encList encNat))) (encList encNat) := by
  have heq :
      (fun x : (ℕ × ℕ) × (ℕ × List ℕ) => smulResidues x.1.1 x.1.2 x.2.1 x.2.2) =
      (fun x : (ℕ × ℕ) × (ℕ × List ℕ) =>
        (List.range x.1.1).map fun i => (x.2.1 * x.2.2.getD i 0) % x.1.2) := by
    funext x; exact smulResidues_eq x.1.1 x.1.2 x.2.1 x.2.2
  rw [heq]
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (by polytime) ?_
  exact ComputableInPolyTime.binary_mod' (by polytime) (by polytime)

/-- Uniform polynomial-time padded addition of residue lists modulo `q`. -/
@[fun_prop]
theorem computableInPolyTime_addResiduesPad :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) => addResiduesPad x.1.1 x.1.2 x.2.1 x.2.2)
      (encPair (encPair encUnary encNat) (encPair (encList encNat) (encList encNat)))
      (encList encNat) := by
  have heq :
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) => addResiduesPad x.1.1 x.1.2 x.2.1 x.2.2) =
      (fun x : (ℕ × ℕ) × (List ℕ × List ℕ) =>
        (List.range x.1.1).map fun i => (x.2.1.getD i 0 + x.2.2.getD i 0) % x.1.2) := by
    funext x; exact addResiduesPad_eq x.1.1 x.1.2 x.2.1 x.2.2
  rw [heq]
  refine ComputableInPolyTime.mapWithInput (encA := encUnary) (by polytime) ?_
  exact ComputableInPolyTime.binary_mod' (by polytime) (by polytime)

/-- Uniform polynomial-time evaluation of sharing polynomials `evalSharePolyList`. -/
@[fun_prop]
theorem computableInPolyTime_evalSharePolyList :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List (List ℕ) × ℕ) =>
        evalSharePolyList x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
      (encPair (encPair encUnary encNat)
        (encPair (encList encNat) (encPair (encList (encList encNat)) encUnary)))
      (encList encNat) := by
  let encP := encPair encUnary encNat
  let encR := encPair (encList encNat) (encPair (encList (encList encNat)) encUnary)
  let encIn := encPair encP encR
  let powersFn := fun x : (ℕ × ℕ) × (List ℕ × List (List ℕ) × ℕ) =>
    x.2.2.1.zipIdx.map fun p => smulResidues x.1.1 x.1.2 (powMod x.1.2 x.2.2.2 (p.2 + 1)) p.1
  have hTail : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List (List ℕ) × ℕ) => x.2.2.1)
      encIn (encList (encList encNat)) :=
    (ComputableInPolyTime.fst (encList (encList encNat)) encUnary).comp
      ((ComputableInPolyTime.snd (encList encNat)
        (encPair (encList (encList encNat)) encUnary)).comp
        (ComputableInPolyTime.snd encP encR))
  have hzipIdx : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List (List ℕ) × ℕ) => x.2.2.1.zipIdx)
      encIn (encList (encPair (encList encNat) encUnary)) :=
    (ComputableInPolyTime.zipIdx (encList encNat)).comp hTail
  have hpow : ComputableInPolyTime powersFn encIn (encList (encList encNat)) := by
    refine ComputableInPolyTime.mapWithInput (encA := encPair (encList encNat) encUnary)
      hzipIdx ?_
    have hz1 := ComputableInPolyTime.fst encIn (encPair (encList encNat) encUnary)
    have hz2 := ComputableInPolyTime.snd encIn (encPair (encList encNat) encUnary)
    have hp : ComputableInPolyTime (fun z : _ × (List ℕ × ℕ) => (z.1.1.1, z.1.1.2))
        (encPair encIn (encPair (encList encNat) encUnary)) encP :=
      (ComputableInPolyTime.fst encP encR).comp hz1
    have hq : ComputableInPolyTime (fun z : _ × (List ℕ × ℕ) => z.1.1.2)
        (encPair encIn (encPair (encList encNat) encUnary)) encNat :=
      (ComputableInPolyTime.snd encUnary encNat).comp hp
    have hxU : ComputableInPolyTime (fun z : _ × (List ℕ × ℕ) => z.1.2.2.2)
        (encPair encIn (encPair (encList encNat) encUnary)) encUnary :=
      (ComputableInPolyTime.snd (encList (encList encNat)) encUnary).comp
        ((ComputableInPolyTime.snd (encList encNat)
          (encPair (encList (encList encNat)) encUnary)).comp
          ((ComputableInPolyTime.snd encP encR).comp hz1))
    have hx : ComputableInPolyTime (fun z : _ × (List ℕ × ℕ) => z.1.2.2.2)
        (encPair encIn (encPair (encList encNat) encUnary)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp hxU
    have hj : ComputableInPolyTime (fun z : _ × (List ℕ × ℕ) => z.2.2 + 1)
        (encPair encIn (encPair (encList encNat) encUnary)) encUnary :=
      ComputableInPolyTime.unary_add'
        ((ComputableInPolyTime.snd (encList encNat) encUnary).comp hz2)
        (ComputableInPolyTime.const 1)
    have he : ComputableInPolyTime (fun z : _ × (List ℕ × ℕ) => z.2.2 + 1)
        (encPair encIn (encPair (encList encNat) encUnary)) encNat :=
      ComputableInPolyTime.unary_to_binary.comp hj
    have hpm := computableInPolyTime_powMod hq hx he
    have htj : ComputableInPolyTime (fun z : _ × (List ℕ × ℕ) => z.2.1)
        (encPair encIn (encPair (encList encNat) encUnary)) (encList encNat) :=
      (ComputableInPolyTime.fst (encList encNat) encUnary).comp hz2
    exact computableInPolyTime_smulResidues.comp (hp.prod (hpm.prod htj))
  have hn : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List (List ℕ) × ℕ) => x.1.1) encIn encUnary :=
    (ComputableInPolyTime.fst encUnary encNat).comp (ComputableInPolyTime.fst encP encR)
  have hq0 : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List (List ℕ) × ℕ) => x.1.2) encIn encNat :=
    (ComputableInPolyTime.snd encUnary encNat).comp (ComputableInPolyTime.fst encP encR)
  have hrList : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List (List ℕ) × ℕ) => x.2.1) encIn (encList encNat) :=
    (ComputableInPolyTime.fst (encList encNat)
      (encPair (encList (encList encNat)) encUnary)).comp (ComputableInPolyTime.snd encP encR)
  have hmain : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List (List ℕ) × ℕ) =>
        (List.range x.1.1).map fun i =>
          (x.2.1.getD i 0 + ((powersFn x).map fun t => t.getD i 0).sum) % x.1.2)
      encIn (encList encNat) := by
    refine ComputableInPolyTime.mapWithInput (encA := encUnary)
      (ComputableInPolyTime.range.comp hn) ?_
    have hz1 := ComputableInPolyTime.fst encIn encUnary
    have hz2 := ComputableInPolyTime.snd encIn encUnary
    have hcols : ComputableInPolyTime
        (fun z : _ × ℕ => (powersFn z.1).map fun t => t.getD z.2 0)
        (encPair encIn encUnary) (encList encNat) :=
      ComputableInPolyTime.mapWithInput (hpow.comp hz1)
        (ComputableInPolyTime.listGetDWithInput
          (ComputableInPolyTime.snd (encPair encIn encUnary) (encList encNat))
          (hz2.comp (ComputableInPolyTime.fst (encPair encIn encUnary) (encList encNat))) 0)
    have hr_i : ComputableInPolyTime (fun z : _ × ℕ => z.1.2.1.getD z.2 0)
        (encPair encIn encUnary) encNat :=
      ComputableInPolyTime.listGetDWithInput (hrList.comp hz1) hz2 0
    have hsum : ComputableInPolyTime
        (fun z : _ × ℕ =>
          z.1.2.1.getD z.2 0 + ((powersFn z.1).map fun t => t.getD z.2 0).sum)
        (encPair encIn encUnary) encNat :=
      ComputableInPolyTime.binary_add' hr_i (ComputableInPolyTime.binary_sum.comp hcols)
    exact ComputableInPolyTime.binary_mod' hsum (hq0.comp hz1)
  have hcond : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List (List ℕ) × ℕ) => x.1.2 == 0)
      encIn encBool :=
    ComputableInPolyTime.beq hq0 (ComputableInPolyTime.const 0)
  have hite := ComputableInPolyTime.ite hcond
    (computableInPolyTime_zerosList.comp hn) hmain
  have heq :
      (fun x : (ℕ × ℕ) × (List ℕ × List (List ℕ) × ℕ) =>
        evalSharePolyList x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) =
      (fun x : (ℕ × ℕ) × (List ℕ × List (List ℕ) × ℕ) =>
        if x.1.2 == 0 then zerosList x.1.1
        else (List.range x.1.1).map fun i =>
          (x.2.1.getD i 0 + ((powersFn x).map fun t => t.getD i 0).sum) % x.1.2) := by
    funext x
    by_cases hq : x.1.2 = 0
    · simp [evalSharePolyList_eq, hq]
    · simp [evalSharePolyList_eq, hq, powersFn, powMod_of_ne_zero hq]
  exact heq ▸ hite

private lemma evalSharePolyList_bound (n q : ℕ) (r : List ℕ) (tail : List (List ℕ)) (x : ℕ) :
    (encList encNat (evalSharePolyList n q r tail x)).length ≤
      n * (2 * (encNat q).length + 1) := by
  by_cases hq : q = 0
  · subst hq
    simpa only [evalSharePolyList_eq, ite_true] using zerosList_bound n 0
  · refine length_encList_nat_le _ q n (by simp [evalSharePolyList_eq, hq]) (fun y hy => ?_)
    simp only [evalSharePolyList_eq, hq, ite_false, List.mem_map, List.mem_range] at hy
    rcases hy with ⟨i, _, rfl⟩
    exact (Nat.mod_lt _ (Nat.pos_of_ne_zero hq)).le

private abbrev TreeShareState : Type :=
  List (List ℕ) × List (List ℕ) × List (ℕ × List ℕ)

private abbrev TreeShareStepIn : Type :=
  ((ℕ × ℕ) × TreeShareState) × TreeOp

private abbrev encTreeShareLeaf : (ℕ × List ℕ) ↪ List Bool :=
  encPair encUnary (encList encNat)

private abbrev encTreeShareState : TreeShareState ↪ List Bool :=
  encPair (encList (encList encNat))
    (encPair (encList (encList encNat)) (encList encTreeShareLeaf))

private abbrev encTreeShareStepIn : TreeShareStepIn ↪ List Bool :=
  encPair (encPair (encPair encUnary encNat) encTreeShareState) encTreeOp

private theorem computableInPolyTime_sharePreOrderStep_children :
    ComputableInPolyTime
      (fun p : TreeShareStepIn =>
        (List.range p.2.2.2).map fun i =>
          evalSharePolyList p.1.1.1 p.1.1.2 (p.1.2.1.headD (zerosList p.1.1.1))
            (p.1.2.2.1.take (p.2.2.1 - 1)) (i + 1))
      encTreeShareStepIn (encList (encList encNat)) := by
  have hid := (ComputableInPolyTime.id' :
    ComputableInPolyTime id encTreeShareStepIn encTreeShareStepIn)
  have hpar0 := hid.fst'.fst'
  have hn0 := hpar0.fst'
  have hst0 := hid.fst'.snd'
  have hstack0 := hst0.fst'
  have hremAll := hst0.snd'.fst'
  have hop2 := hid.snd'.snd'
  have hk0 := hop2.fst'
  have harity0 := hop2.snd'
  have hs := ComputableInPolyTime.listHeadDWithInput hstack0
    (computableInPolyTime_zerosList.comp hn0)
  have hkMinus1 := ComputableInPolyTime.unary_sub' hk0 (ComputableInPolyTime.const 1)
  refine ComputableInPolyTime.mapWithInput (encA := encUnary)
    (ComputableInPolyTime.range.comp harity0) ?_
  have hz := (ComputableInPolyTime.id' :
    ComputableInPolyTime id (encPair encTreeShareStepIn encUnary)
      (encPair encTreeShareStepIn encUnary))
  have hz1 := hz.fst'
  have hz2 := hz.snd'
  have htail := ComputableInPolyTime.listTakeWithInput (hremAll.comp hz1) (hkMinus1.comp hz1)
  have hx := ComputableInPolyTime.unary_add' hz2 (ComputableInPolyTime.const 1)
  exact computableInPolyTime_evalSharePolyList.comp
    ((hpar0.comp hz1).prod ((hs.comp hz1).prod (htail.prod hx)))

private theorem computableInPolyTime_sharePreOrderStep_then :
    ComputableInPolyTime
      (fun p : TreeShareStepIn =>
        let cs := (List.range p.2.2.2).map fun i =>
          evalSharePolyList p.1.1.1 p.1.1.2 (p.1.2.1.headD (zerosList p.1.1.1))
            (p.1.2.2.1.take (p.2.2.1 - 1)) (i + 1)
        (cs ++ p.1.2.1.tail, p.1.2.2.1.drop (p.2.2.1 - 1), p.1.2.2.2))
      encTreeShareStepIn encTreeShareState := by
  have hid := (ComputableInPolyTime.id' :
    ComputableInPolyTime id encTreeShareStepIn encTreeShareStepIn)
  have hst0 := hid.fst'.snd'
  have hstack0 := hst0.fst'
  have hremAll := hst0.snd'.fst'
  have hleavesAcc := hst0.snd'.snd'
  have hk0 := hid.snd'.snd'.fst'
  have hkMinus1 := ComputableInPolyTime.unary_sub' hk0 (ComputableInPolyTime.const 1)
  have hrestStack := (ComputableInPolyTime.listTail (encList encNat)).comp hstack0
  have hremTail := ComputableInPolyTime.listDropWithInput hremAll hkMinus1
  have hfst := ComputableInPolyTime.listAppend'
    computableInPolyTime_sharePreOrderStep_children hrestStack
  exact hfst.prod (hremTail.prod hleavesAcc)

private theorem computableInPolyTime_sharePreOrderStep_else :
    ComputableInPolyTime
      (fun p : TreeShareStepIn =>
        (p.1.2.1.tail, p.1.2.2.1, p.1.2.2.2 ++ [(p.2.2.1, p.1.2.1.headD (zerosList p.1.1.1))]))
      encTreeShareStepIn encTreeShareState := by
  have hid := (ComputableInPolyTime.id' :
    ComputableInPolyTime id encTreeShareStepIn encTreeShareStepIn)
  have hn0 := hid.fst'.fst'.fst'
  have hst0 := hid.fst'.snd'
  have hstack0 := hst0.fst'
  have hremAll := hst0.snd'.fst'
  have hleavesAcc := hst0.snd'.snd'
  have hk0 := hid.snd'.snd'.fst'
  have hs := ComputableInPolyTime.listHeadDWithInput hstack0
    (computableInPolyTime_zerosList.comp hn0)
  have hrestStack := (ComputableInPolyTime.listTail (encList encNat)).comp hstack0
  have hnil : ComputableInPolyTime (fun _ : TreeShareStepIn => ([] : List (ℕ × List ℕ)))
      encTreeShareStepIn (encList encTreeShareLeaf) :=
    ComputableInPolyTime.const []
  have hpair := ComputableInPolyTime.cons' (hk0.prod hs) hnil
  exact hrestStack.prod (hremAll.prod (ComputableInPolyTime.listAppend' hleavesAcc hpair))

private theorem computableInPolyTime_sharePreOrderStep :
    ComputableInPolyTime
      (fun p : TreeShareStepIn => sharePreOrderStep p.1.1.1 p.1.1.2 p.1.2 p.2)
      encTreeShareStepIn encTreeShareState := by
  have hop1 := (ComputableInPolyTime.id' :
    ComputableInPolyTime id encTreeShareStepIn encTreeShareStepIn).snd'.fst'
  have hite := ComputableInPolyTime.ite hop1
    computableInPolyTime_sharePreOrderStep_then
    computableInPolyTime_sharePreOrderStep_else
  have heq :
      (fun p : TreeShareStepIn => sharePreOrderStep p.1.1.1 p.1.1.2 p.1.2 p.2) =
      (fun p : TreeShareStepIn =>
        if p.2.1 then
          let cs := (List.range p.2.2.2).map fun i =>
            evalSharePolyList p.1.1.1 p.1.1.2 (p.1.2.1.headD (zerosList p.1.1.1))
              (p.1.2.2.1.take (p.2.2.1 - 1)) (i + 1)
          (cs ++ p.1.2.1.tail, p.1.2.2.1.drop (p.2.2.1 - 1), p.1.2.2.2)
        else
          (p.1.2.1.tail, p.1.2.2.1,
            p.1.2.2.2 ++ [(p.2.2.1, p.1.2.1.headD (zerosList p.1.1.1))])) := by
    funext p
    cases h : p.2.1 <;> simp [sharePreOrderStep_eq, h]
  exact heq ▸ hite

private def sharePreOrderStepUnc (par : ℕ × ℕ) (st : TreeShareState) (op : TreeOp) :
    TreeShareState :=
  sharePreOrderStep par.1 par.2 st op

private lemma foldl_sharePreOrderStepUnc (n q : ℕ) (ops : List TreeOp) (st : TreeShareState) :
    ops.foldl (sharePreOrderStepUnc (n, q)) st = ops.foldl (sharePreOrderStep n q) st := by
  induction ops generalizing st with
  | nil => rfl
  | cons op rest ih => simp only [List.foldl_cons, sharePreOrderStepUnc, ih]

/-- Uniform polynomial-time deterministic pre-order polynomial secret sharing. -/
@[fun_prop]
theorem computableInPolyTime_sharePreOrderDet :
    ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List TreeOp × List (List ℕ)) =>
        sharePreOrderDet x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2)
      (encPair (encPair encUnary encNat)
        (encPair (encList encNat) (encPair (encList encTreeOp) (encList (encList encNat)))))
      (encList (encPair encUnary (encList encNat))) := by
  let encP := encPair encUnary encNat
  let encL := encTreeShareLeaf
  let encSt := encTreeShareState
  let encIn := encPair encP
    (encPair (encList encNat) (encPair (encList encTreeOp) (encList (encList encNat))))
  have hid := (ComputableInPolyTime.id' : ComputableInPolyTime id encIn encIn)
  have hpar := hid.fst'
  have hrIn := hid.snd'.fst'
  have hlistOps := hid.snd'.snd'.fst'
  have hallTailIn := hid.snd'.snd'.snd'
  let Bpoly (x : (ℕ × ℕ) × (List ℕ × List TreeOp × List (List ℕ))) : ℕ :=
    (encList encNat x.2.1).length + x.1.1 * (2 * (encNat x.1.2).length + 1)
  have hBpoly : PolyBounded (fun x => (encIn x).length) Bpoly :=
    hrIn.polyBounded_length.add
      (hpar.fst'.polyBounded.mul (((PolyBounded.const 2).mul hpar.snd'.polyBounded_length).add
        (.const 1)))
  let inv (x : (ℕ × ℕ) × (List ℕ × List TreeOp × List (List ℕ))) (consumed : List TreeOp)
      (st : TreeShareState) : Prop :=
    st.1.length ≤ 1 + (consumed.map fun op => op.2.2).sum ∧
    (∀ p ∈ st.1, (encList encNat p).length ≤ Bpoly x) ∧
    (∃ d, st.2.1 = x.2.2.2.drop d) ∧
    st.2.2.length ≤ consumed.length ∧
    ∀ kv ∈ st.2.2, (∃ op ∈ consumed, kv.1 = op.2.1) ∧ (encList encNat kv.2).length ≤ Bpoly x
  let sizeFn (x : (ℕ × ℕ) × (List ℕ × List TreeOp × List (List ℕ))) : ℕ :=
    2 * ((1 + (encIn x).length) * (2 * Bpoly x + 1)) + 1 +
      (2 * (encIn x).length + 1 +
        (encIn x).length * (2 * (2 * (encIn x).length + 1 + Bpoly x) + 1))
  have hsize : PolyBounded (fun x => (encIn x).length) sizeFn := by
    have hs : PolyBounded (fun x => (encIn x).length) (fun x => (encIn x).length) :=
      PolyBounded.self
    exact ((PolyBounded.const 2).mul (((PolyBounded.const 1).add hs).mul
      (((PolyBounded.const 2).mul hBpoly).add (.const 1))) |>.add (.const 1)).add
      (((PolyBounded.const 2).mul hs |>.add (.const 1)).add
        (hs.mul (((PolyBounded.const 2).mul
          ((((PolyBounded.const 2).mul hs).add (.const 1)).add hBpoly)).add (.const 1))))
  have hnilR : ComputableInPolyTime
      (fun _ : (ℕ × ℕ) × (List ℕ × List TreeOp × List (List ℕ)) => ([] : List (List ℕ)))
      encIn (encList (encList encNat)) :=
    ComputableInPolyTime.const []
  have hnilL : ComputableInPolyTime
      (fun _ : (ℕ × ℕ) × (List ℕ × List TreeOp × List (List ℕ)) => ([] : List (ℕ × List ℕ)))
      encIn (encList encL) :=
    ComputableInPolyTime.const []
  have hinitSt : ComputableInPolyTime
      (fun x : (ℕ × ℕ) × (List ℕ × List TreeOp × List (List ℕ)) =>
        ([x.2.1], x.2.2.2, ([] : List (ℕ × List ℕ))))
      encIn encSt :=
    (ComputableInPolyTime.cons' hrIn hnilR).prod (hallTailIn.prod hnilL)
  have hstep : ComputableInPolyTime
      (fun p : TreeShareStepIn => sharePreOrderStepUnc p.1.1 p.1.2 p.2)
      encTreeShareStepIn encTreeShareState := by
    have heq :
        (fun p : TreeShareStepIn => sharePreOrderStep p.1.1.1 p.1.1.2 p.1.2 p.2) =
        (fun p : TreeShareStepIn => sharePreOrderStepUnc p.1.1 p.1.2 p.2) := rfl
    exact heq ▸ computableInPolyTime_sharePreOrderStep
  have hspec := ComputableInPolyTime.foldlWith_spec
    (step := sharePreOrderStepUnc)
    hpar hlistOps hinitSt
    hstep inv
    (fun x => ⟨by simp, fun p hp => by simp only [List.mem_singleton] at hp; subst hp; simp [Bpoly],
      ⟨0, by simp⟩, by simp, by simp⟩)
    (fun x consumed st op hpref hinv => by
      rcases hinv with ⟨hst1, hp, ⟨d, hd⟩, hst2, hkv⟩
      have hs : (encList encNat (st.1.headD (zerosList x.1.1))).length ≤ Bpoly x := by
        cases hst : st.1 with
        | nil => simpa [Bpoly] using le_add_of_le_right (zerosList_bound x.1.1 x.1.2)
        | cons h t => exact hp h (by simp [hst])
      have htail : ∀ p ∈ st.1.tail, (encList encNat p).length ≤ Bpoly x := by
        intro p hpm
        cases hst : st.1 with
        | nil => simp [hst] at hpm
        | cons h t =>
          rw [hst] at hp hpm
          exact hp p (List.mem_cons.mpr (Or.inr hpm))
      dsimp only [sharePreOrderStepUnc]
      rw [sharePreOrderStep_eq]
      split_ifs with hop
      · refine ⟨?_, ?_, ⟨d + (op.2.1 - 1), ?_⟩, ?_, ?_⟩
        · have htl : st.1.tail.length ≤ st.1.length := by simp
          simp only [List.length_append, List.length_map, List.length_range, List.map_append,
            List.sum_append, List.map_singleton, List.sum_singleton]
          omega
        · intro p hpm
          simp only [List.mem_append, List.mem_map, List.mem_range] at hpm
          rcases hpm with ⟨i, _, rfl⟩ | hpm
          · simpa [Bpoly] using le_add_of_le_right (evalSharePolyList_bound x.1.1 x.1.2 _ _ _)
          · exact htail p hpm
        · simp [hd, List.drop_drop]
        · simpa using Nat.le_succ_of_le hst2
        · intro kv hkvm
          rcases hkv kv hkvm with ⟨⟨op', hop', heq⟩, hlen⟩
          exact ⟨⟨op', List.mem_append_left _ hop', heq⟩, hlen⟩
      · refine ⟨?_, htail, ⟨d, hd⟩, ?_, ?_⟩
        · have htl : st.1.tail.length ≤ st.1.length := by simp
          simp only [List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]
          omega
        · simp only [List.length_append, List.length_cons]
          omega
        · intro kv hkvm
          simp only [List.mem_append, List.mem_singleton] at hkvm
          rcases hkvm with hkvm | rfl
          · rcases hkv kv hkvm with ⟨⟨op', hop', heq⟩, hlen⟩
            exact ⟨⟨op', List.mem_append_left _ hop', heq⟩, hlen⟩
          · exact ⟨⟨op, List.mem_append_right _ (List.mem_singleton_self op), rfl⟩, hs⟩)
    (size := sizeFn) hsize
    (fun x consumed st hpref hinv => by
      rcases hinv with ⟨hst1, hp, ⟨d, hd⟩, hst2, hkv⟩
      have hops_le : (encList encTreeOp x.2.2.1).length ≤ (encIn x).length :=
        (length_le_encPair_left (encList encTreeOp) (encList (encList encNat)) x.2.2).trans
          ((length_le_encPair_right (encList encNat) _ x.2).trans
            (length_le_encPair_right encP _ x))
      have hallTail_le : (encList (encList encNat) x.2.2.2).length ≤ (encIn x).length :=
        (length_le_encPair_right (encList encTreeOp) (encList (encList encNat)) x.2.2).trans
          ((length_le_encPair_right (encList encNat) _ x.2).trans
            (length_le_encPair_right encP _ x))
      have hcons_le : (encList encTreeOp consumed).length ≤ (encList encTreeOp x.2.2.1).length :=
        length_encList_sublist encTreeOp hpref.sublist
      have hsum_le : (consumed.map fun op => op.2.2).sum ≤ (encIn x).length := by
        have h1 : (consumed.map fun op => op.2.2).sum ≤
            (consumed.map fun op => (encTreeOp op).length).sum := by
          apply List.sum_le_sum
          intro op _
          rw [length_encTreeOp_le]
          omega
        have h2 := sum_length_le_length_encList encTreeOp consumed
        omega
      have hlen1 : (encList (encList encNat) st.1).length ≤
          (1 + (encIn x).length) * (2 * Bpoly x + 1) :=
        (length_encList_le (encList encNat) st.1 hp).trans
          (Nat.mul_le_mul_right _ (hst1.trans (Nat.add_le_add_left hsum_le 1)))
      have hlen2 : (encList (encList encNat) st.2.1).length ≤ (encIn x).length := by
        rw [hd]
        exact (SizedListEncoding.length_drop_le (encA := encList encNat) x.2.2.2 d).trans
          hallTail_le
      have hcl : consumed.length ≤ (encIn x).length :=
        (length_le_length_encList encTreeOp consumed).trans (hcons_le.trans hops_le)
      have hkv_elem : ∀ kv ∈ st.2.2, (encL kv).length ≤ 2 * (encIn x).length + 1 + Bpoly x := by
        intro kv hkvm
        rcases hkv kv hkvm with ⟨⟨op, hop, heq⟩, hlen⟩
        have hop_len : kv.1 ≤ (encTreeOp op).length := by
          rw [heq, length_encTreeOp_le]
          omega
        have hop_mem : (encTreeOp op).length ≤ (encList encTreeOp consumed).length :=
          SizedListEncoding.length_elem_le (encA := encTreeOp) consumed op hop
        rw [length_encPair]
        simp only [encUnary_apply, List.length_replicate]
        omega
      have hlen3 : (encList encTreeShareLeaf st.2.2).length ≤
          (encIn x).length * (2 * (2 * (encIn x).length + 1 + Bpoly x) + 1) :=
        (length_encList_le encL st.2.2 hkv_elem).trans
          (Nat.mul_le_mul_right _ (hst2.trans hcl))
      change (encSt st).length ≤ sizeFn x
      rw [length_encPair, length_encPair]
      dsimp only [encTreeShareState, sizeFn] at hlen1 hlen2 hlen3 ⊢
      omega)
  have heq :
      (fun x : (ℕ × ℕ) × (List ℕ × List TreeOp × List (List ℕ)) =>
        (x.2.2.1.foldl (sharePreOrderStepUnc x.1) ([x.2.1], x.2.2.2, [])).2.2) =
      (fun x : (ℕ × ℕ) × (List ℕ × List TreeOp × List (List ℕ)) =>
        sharePreOrderDet x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) := by
    funext x
    rw [sharePreOrderDet_eq, ← foldl_sharePreOrderStepUnc]
  exact heq ▸ hspec.1.snd'.snd'

/-- Uniform polynomial-time attribute leaf-share lookup. -/
@[fun_prop]
theorem computableInPolyTime_lookupLeafShare :
    ComputableInPolyTime
      (fun x : (ℕ × List (ℕ × List ℕ)) × ℕ => lookupLeafShare x.1.1 x.1.2 x.2)
      (encPair (encPair encUnary (encList (encPair encUnary (encList encNat)))) encUnary)
      (encList encNat) := by
  let encL := encPair encUnary (encList encNat)
  let encIn := encPair (encPair encUnary (encList encL)) encUnary
  have hstep : ComputableInPolyTime
      (fun p : (ℕ × List ℕ) × (ℕ × List ℕ) =>
        if p.2.1 == p.1.1 then p.2.2 else p.1.2)
      (encPair (encPair encUnary (encList encNat)) encL) (encList encNat) := by
    have hcond : ComputableInPolyTime
        (fun p : (ℕ × List ℕ) × (ℕ × List ℕ) => p.2.1 == p.1.1)
        (encPair (encPair encUnary (encList encNat)) encL) encBool :=
      ComputableInPolyTime.unary_beq
        ((ComputableInPolyTime.fst encUnary (encList encNat)).comp
          (ComputableInPolyTime.snd (encPair encUnary (encList encNat)) encL))
        ((ComputableInPolyTime.fst encUnary (encList encNat)).comp
          (ComputableInPolyTime.fst (encPair encUnary (encList encNat)) encL))
    exact ComputableInPolyTime.ite hcond
      ((ComputableInPolyTime.snd encUnary (encList encNat)).comp
        (ComputableInPolyTime.snd (encPair encUnary (encList encNat)) encL))
      ((ComputableInPolyTime.snd encUnary (encList encNat)).comp
        (ComputableInPolyTime.fst (encPair encUnary (encList encNat)) encL))
  have hpar : ComputableInPolyTime (fun x : (ℕ × List (ℕ × List ℕ)) × ℕ => x.2) encIn encUnary :=
    ComputableInPolyTime.snd (encPair encUnary (encList encL)) encUnary
  have hlist : ComputableInPolyTime (fun x : (ℕ × List (ℕ × List ℕ)) × ℕ => x.1.2)
      encIn (encList encL) :=
    (ComputableInPolyTime.snd encUnary (encList encL)).comp
      (ComputableInPolyTime.fst (encPair encUnary (encList encL)) encUnary)
  have hinit : ComputableInPolyTime
      (fun x : (ℕ × List (ℕ × List ℕ)) × ℕ => zerosList x.1.1) encIn (encList encNat) :=
    computableInPolyTime_zerosList.comp
      ((ComputableInPolyTime.fst encUnary (encList encL)).comp
        (ComputableInPolyTime.fst (encPair encUnary (encList encL)) encUnary))
  have hspec := ComputableInPolyTime.foldlWith_spec
    (step := fun attr acc (kv : ℕ × List ℕ) => if kv.1 == attr then kv.2 else acc)
    hpar hlist hinit hstep
    (fun x _ acc => acc = zerosList x.1.1 ∨ ∃ kv ∈ x.1.2, acc = kv.2)
    (fun x => Or.inl rfl)
    (fun x consumed acc kv hpref hinv => by
      split_ifs
      · exact Or.inr ⟨kv, hpref.mem (by simp), rfl⟩
      · exact hinv)
    (size := fun x => (encIn x).length)
    PolyBounded.self
    (fun x _ acc _ hinv => by
      rcases hinv with rfl | ⟨kv, hkv, rfl⟩
      · have hn : (encList encNat (zerosList x.1.1)).length ≤ x.1.1 := by
          simpa using length_encList_nat_le (zerosList x.1.1) 0 x.1.1 (by simp [zerosList_eq])
            (fun y hy => by
              rw [zerosList_eq] at hy
              rcases List.mem_replicate.mp hy with ⟨_, rfl⟩
              omega)
        have hx : x.1.1 ≤ (encIn x).length := by
          have h1 := length_le_encPair_left encUnary (encList encL) x.1
          have h2 := length_le_encPair_left (encPair encUnary (encList encL)) encUnary x
          simp only [encUnary_apply, List.length_replicate] at h1
          exact h1.trans h2
        exact hn.trans hx
      · have h1 : (encList encNat kv.2).length ≤ (encL kv).length :=
          length_le_encPair_right encUnary (encList encNat) kv
        have h2 : (encL kv).length ≤ (encList encL x.1.2).length :=
          SizedListEncoding.length_elem_le (encA := encL) x.1.2 kv hkv
        have h3 : (encList encL x.1.2).length ≤ (encIn x).length :=
          (length_le_encPair_right encUnary (encList encL) x.1).trans
            (length_le_encPair_left (encPair encUnary (encList encL)) encUnary x)
        exact h1.trans (h2.trans h3))
  exact hspec.1

end Papers.arxiv_2401_14076
