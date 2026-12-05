module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Scott Aaronson, Sabee Grewal, Vishnu Iyer,
   Simon C. Marshall, Ronak Ramachandran, "PDQMA = DQMA = NEXP: QMA With Hidden Variables and
   Non-collapsing Measurements", arXiv:2403.02543, https://arxiv.org/abs/2403.02543. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Boolean.Encoding
public import CslibFrontier.Computability.Circuit.Boolean.Encoding.PolyTime
public import CslibFrontier.Computability.Circuit.Boolean.EvaluationTime
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.BitString
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
public import CslibFrontier.Foundations.BooleanAnalysis.HadamardTester
public import CslibFrontier.Foundations.Data.Code.Hadamard
public import Mathlib.Logic.Equiv.Fin.Basic

import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Foundations.BooleanAnalysis.Hadamard
import CslibFrontier.Foundations.Data.BitString.List.Binary
import CslibFrontier.Foundations.Data.Finset.Expect
import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2403_02543.PCPOuterCodec

/-!
# Hadamard Composition Codec and Circuit Arithmetization

Supporting bit-oracle addressing, three-query Hadamard soundness lemmas, sparse `𝔽₂` quadratic
arithmetization of De Morgan circuits, and polynomial-time computable bit-vector operations for
`Papers/arxiv_2403_02543/PCPHadamard.lean`.
-/

public section

namespace Papers.arxiv_2403_02543

open Cslib Cslib.BitString Cslib.Circuits Cslib.Circuits.Boolean
open Turing.MultiTapeTM ComputableInPolyTime
open scoped BigOperators

/-! ### Part 1: Injective Bit-Oracle Addressing and 3-Query Hadamard Analysis -/

private theorem getD_of_lt {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD, hi]

/-- Injectively encode a tagged tuple `(tag, id, b₁, b₂)` as a natural oracle address by prepending
a leading `true` bit to its framed encoding and decoding MSB-first. -/
def encBitAddr (tag id1 : ℕ) (b1 b2 : List Bool) : ℕ :=
  binaryValue (true :: encPair encUnary (encPair encNat (encPair encBits encBits)) (tag, id1, b1,
    b2))

theorem encBitAddr_injective {t1 t2 i1 i2 : ℕ} {a1 a2 b1 b2 : List Bool}
    (h : encBitAddr t1 i1 a1 b1 = encBitAddr t2 i2 a2 b2) :
    t1 = t2 ∧ i1 = i2 ∧ a1 = a2 ∧ b1 = b2 := by
  have h1 := binaryValue_cons_true_injective h
  have h2 := (encPair encUnary (encPair encNat (encPair encBits encBits))).injective h1
  rcases h2 with ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨rfl, rfl, rfl, rfl⟩

theorem computableInPolyTime_encBitAddr {γ : Type} {encγ : γ ↪ List Bool}
    (tag : ℕ) {fid : γ → ℕ} {fb1 fb2 : γ → List Bool}
    (hid : ComputableInPolyTime fid encγ encNat)
    (hb1 : ComputableInPolyTime fb1 encγ encBits)
    (hb2 : ComputableInPolyTime fb2 encγ encBits) :
    ComputableInPolyTime (fun x => encBitAddr tag (fid x) (fb1 x) (fb2 x)) encγ encNat := by
  unfold encBitAddr
  have htu : ComputableInPolyTime (fun x => (tag, fid x, fb1 x, fb2 x)) encγ
      (encPair encUnary (encPair encNat (encPair encBits encBits))) :=
    (const tag).prod (hid.prod (hb1.prod hb2))
  have henc := encoding_comp htu
  have hcons : ComputableInPolyTime
      (fun x => true :: encPair encUnary (encPair encNat (encPair encBits encBits))
        (tag, fid x, fb1 x, fb2 x)) encγ encBits := by
    have h1 := bitsAppend (const [true]) henc
    exact h1.of_enc_eq fun _ => rfl
  exact bitsBinaryValue.comp hcons

/-- Direct 3-table tensor test without self-correcting `f`: checks
`selfCorrect g (y ⊗ z) t = (f y && f z)`. -/
@[expose] noncomputable def tensorTest3Acceptance {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (g : (ι × ι → Bool) → Bool) : ℝ :=
  𝔼 y, 𝔼 z, 𝔼 t, if selfCorrect g (tensor y z) t = (f y && f z) then 1 else 0

theorem tensorTest3Acceptance_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f : (ι → Bool) → Bool) (g : (ι × ι → Bool) → Bool) :
    tensorTest3Acceptance f g =
      𝔼 y, 𝔼 z, 𝔼 t, if selfCorrect g (tensor y z) t = (f y && f z) then 1 else 0 := rfl

theorem expect_boole_ne_eq_hammingDist_div {ι : Type*} [Fintype ι] [DecidableEq ι]
    (f g : (ι → Bool) → Bool) :
    (𝔼 y : ι → Bool, if f y ≠ g y then (1 : ℝ) else 0) =
      (hammingDist f g : ℝ) / 2 ^ Fintype.card ι := by
  rw [Fintype.expect_eq_sum_div_card, Finset.sum_boole, Fintype.card_fun, Fintype.card_bool,
    Nat.cast_pow, Nat.cast_ofNat]
  rfl

theorem eq_tensor_of_lt_tensorTest3Acceptance {ι : Type*} [Fintype ι] [DecidableEq ι]
    {f : (ι → Bool) → Bool} {g : (ι × ι → Bool) → Bool}
    {x : ι → Bool} {w : ι × ι → Bool} {ε ε' : ℝ}
    (hf : (hammingDist f (hadamardCode x) : ℝ) / 2 ^ Fintype.card ι ≤ ε)
    (hg : (hammingDist g (hadamardCode w) : ℝ) / 2 ^ Fintype.card (ι × ι) ≤ ε')
    (h : 3 / 4 + (2 * ε + 2 * ε') < tensorTest3Acceptance f g) : w = tensor x x := by
  by_contra hw
  set D : (ι → Bool) → (ι → Bool) → ℝ := fun y z =>
    if hadamardCode w (tensor y z) = (hadamardCode x y && hadamardCode x z) then 1 else 0
  set cf : (ι → Bool) → ℝ := fun y => if f y = hadamardCode x y then 1 else 0
  set cg : (ι → Bool) → (ι → Bool) → (ι × ι → Bool) → ℝ := fun y z t =>
    if selfCorrect g (tensor y z) t = hadamardCode w (tensor y z) then 1 else 0
  have hD : 𝔼 y, 𝔼 z, D y z ≤ 3 / 4 := by
    have hM : ∃ k, (w + tensor x x) k = true := (Function.ne_iff.1 hw).imp fun k => by
      dsimp only [Pi.add_apply]
      cases w k <;> cases tensor x x k <;> decide
    have hpt (y z : ι → Bool) : D y z =
        1 - if hadamardCode (w + tensor x x) (tensor y z) = true then 1 else 0 := by
      simp only [D, hadamardCode_add_left, hadamardCode_tensor_tensor]
      cases hadamardCode w (tensor y z) <;> cases (hadamardCode x y && hadamardCode x z) <;>
        norm_num
    simp only [hpt, Finset.expect_sub_distrib, Fintype.expect_const]
    linarith [one_div_four_le_expect_hadamardCode_tensor hM]
  have hpt_le (y z : ι → Bool) (t : ι × ι → Bool) :
      (if selfCorrect g (tensor y z) t = (f y && f z) then (1 : ℝ) else 0) ≤
        D y z + (1 - cf y) + (1 - cf z) + (1 - cg y z t) := by
    dsimp only [D, cf, cg]
    split_ifs <;> first | (exfalso; grind) | norm_num
  have hbound : tensorTest3Acceptance f g ≤
      𝔼 y, 𝔼 z, 𝔼 t, (D y z + (1 - cf y) + (1 - cf z) + (1 - cg y z t)) := by
    unfold tensorTest3Acceptance
    gcongr with y _ z _ t _
    exact hpt_le y z t
  simp only [Finset.expect_add_distrib, Fintype.expect_const] at hbound
  have hcf : 𝔼 y, (1 - cf y) ≤ ε := by
    have h1 (y : ι → Bool) : (1 - cf y) = if f y ≠ hadamardCode x y then (1 : ℝ) else 0 := by
      dsimp only [cf]; split_ifs <;> first | (exfalso; grind) | norm_num
    simp_rw [h1]
    rw [expect_boole_ne_eq_hammingDist_div]
    exact hf
  have hcg : 𝔼 y, 𝔼 z, 𝔼 t, (1 - cg y z t) ≤ 2 * ε' :=
    Finset.expect_le Finset.univ_nonempty fun y _ => Fintype.expect_expect_one_sub_le fun z =>
      one_sub_two_mul_le_expect_selfCorrect_hadamardCode hg _
  linarith

/-- Soundness of a 3-query consistency check between a table `H : (Fin W → Bool) → Bool` and the
self-corrected linear table `f : (Fin M → Bool) → Bool` restricted to a slice `emb : (Fin W → Bool)
→ (Fin M → Bool)` satisfying `hadamardCode x (emb α) = hadamardCode s α`. -/
theorem hammingDist_le_of_consistency {W M : ℕ}
    {H : (Fin W → Bool) → Bool} {f : (Fin M → Bool) → Bool}
    {x : Fin M → Bool} {s : Fin W → Bool} {emb : (Fin W → Bool) → Fin M → Bool}
    {ε δ : ℝ}
    (hf : (hammingDist f (hadamardCode x) : ℝ) / 2 ^ M ≤ ε)
    (hemb : ∀ α, hadamardCode x (emb α) = hadamardCode s α)
    (hcons : 1 - δ ≤ 𝔼 α, 𝔼 y, if H α = selfCorrect f (emb α) y then (1 : ℝ) else 0) :
    (hammingDist H (hadamardCode s) : ℝ) / 2 ^ W ≤ δ + 2 * ε := by
  have hf' : (hammingDist f (hadamardCode x) : ℝ) / 2 ^ Fintype.card (Fin M) ≤ ε := by
    simpa using hf
  have hdist_eq : (hammingDist H (hadamardCode s) : ℝ) / 2 ^ W =
      𝔼 α, if H α ≠ hadamardCode s α then (1 : ℝ) else 0 := by
    rw [expect_boole_ne_eq_hammingDist_div, Fintype.card_fin]
  rw [hdist_eq]
  have hpt (α : Fin W → Bool) (y : Fin M → Bool) :
      (if H α ≠ hadamardCode s α then (1 : ℝ) else 0) ≤
        (1 - if H α = selfCorrect f (emb α) y then 1 else 0) +
        (1 - if selfCorrect f (emb α) y = hadamardCode x (emb α) then 1 else 0) := by
    have he := hemb α
    split_ifs <;> first | (exfalso; grind) | norm_num
  have hle : 𝔼 α, (if H α ≠ hadamardCode s α then (1 : ℝ) else 0) ≤
      𝔼 α, 𝔼 y, ((1 - if H α = selfCorrect f (emb α) y then (1 : ℝ) else 0) +
        (1 - if selfCorrect f (emb α) y = hadamardCode x (emb α) then (1 : ℝ) else 0)) := by
    calc 𝔼 α, (if H α ≠ hadamardCode s α then (1 : ℝ) else 0)
        = 𝔼 α, 𝔼 (_y : Fin M → Bool), (if H α ≠ hadamardCode s α then (1 : ℝ) else 0) := by
          simp
      _ ≤ _ := Finset.expect_le_expect fun α _ => Finset.expect_le_expect fun y _ => hpt α y
  simp only [Finset.expect_add_distrib, Finset.expect_sub_distrib, Fintype.expect_const] at hle
  have hsc : 𝔼 α, (1 - 𝔼 y, if selfCorrect f (emb α) y =
    hadamardCode x (emb α) then (1 : ℝ) else 0) ≤ 2 * ε :=
    Finset.expect_le Finset.univ_nonempty fun α _ => by
      linarith [one_sub_two_mul_le_expect_selfCorrect_hadamardCode hf' (emb α)]
  rw [Finset.expect_sub_distrib, Fintype.expect_const] at hsc
  linarith

/-! ### Part 2: Sparse GF(2) Quadratic Equations for De Morgan Circuits -/

/-- Indicator bit `1` iff `(r, c) = (i, j)`. -/
def singleBit (r c i j : ℕ) : Bool :=
  decide (r = i ∧ c = j)

/-- Coefficient bit `(r, c)` of the quadratic equation for gate `(op, args)` at index `g` (wire
`w = nIn + g`). -/
def gateCoeffBit (nIn : ℕ) (p : (Op × List ℕ) × ℕ) (r c : ℕ) : Bool :=
  let w := nIn + p.2
  let u := p.1.2.getD 0 0
  let v := p.1.2.getD 1 0
  match p.1.1 with
  | .const _ => singleBit r c w w
  | .not => singleBit r c w w ^^ singleBit r c u u
  | .and => singleBit r c w w ^^ singleBit r c u v
  | .or => singleBit r c w w ^^ singleBit r c u u ^^ singleBit r c v v ^^ singleBit r c u v

/-- Right-hand side bit of the quadratic equation for operation `op`. -/
def gateRhsBit : Op → Bool
  | .const b => b
  | .not => true
  | .and => false
  | .or => false

/-- Algebraic equation coefficient matrix `A e` for `e : Fin (G + 1)` on variable width `M`. -/
def circEqCoeff (nIn G M : ℕ) (gates : List (Op × List ℕ)) (outW : ℕ)
    (e : Fin (G + 1)) : Fin M × Fin M → Bool :=
  if e.val < G then
    match gates[e.val]? with
    | some g => fun p => gateCoeffBit nIn (g, e.val) p.1.val p.2.val
    | none => fun _ => false
  else
    fun p => singleBit p.1.val p.2.val outW outW

/-- Algebraic equation right-hand side `b e` for `e : Fin (G + 1)`. -/
def circEqRhs (G : ℕ) (gates : List (Op × List ℕ)) (e : Fin (G + 1)) : Bool :=
  if e.val < G then
    match gates[e.val]? with
    | some g => gateRhsBit g.1
    | none => false
  else true

theorem hadamardCode_tensor_singleBit {M : ℕ} (x : Fin M → Bool) {i j : ℕ}
    (hi : i < M) (hj : j < M) :
    hadamardCode (tensor x x) (fun p : Fin M × Fin M => singleBit p.1.val p.2.val i j) =
      (x ⟨i, hi⟩ && x ⟨j, hj⟩) := by
  have heq : (fun p : Fin M × Fin M => singleBit p.1.val p.2.val i j) =
      Pi.single (⟨i, hi⟩, ⟨j, hj⟩) true := by
    funext ⟨r, c⟩
    simp only [singleBit, Pi.single_apply, Prod.mk.injEq, Fin.ext_iff, Bool.zero_eq_false]
    split_ifs with h <;> simp [h]
  rw [heq, hadamardCode_tensor_single]

theorem hadamardCode_tensor_gateCoeffBit {nIn M : ℕ} (x : Fin M → Bool)
    {g : Op × List ℕ} {idx : ℕ}
    (hw : nIn + idx < M)
    (hargs : g.2.length = signature.Arity g.1 ∧ ∀ i ∈ g.2, i < nIn + idx) :
    hadamardCode (tensor x x) (fun p : Fin M × Fin M => gateCoeffBit nIn (g, idx) p.1.val p.2.val) =
        gateRhsBit g.1 ↔
      x ⟨nIn + idx, hw⟩ =
        interpretation g.1 (fun a => g.2[a.val]?.elim false fun i =>
          if hi : i < M then x ⟨i, hi⟩ else false) := by
  rcases g with ⟨op, args⟩
  rcases hargs with ⟨hlen, hlt⟩
  cases op with
  | const b =>
    simp only [gateCoeffBit, gateRhsBit, hadamardCode_tensor_singleBit x hw hw, Bool.and_self,
      interpretation]
  | not =>
    have hlen' : args.length = 1 := hlen
    have h0len : 0 < args.length := by omega
    have hu_lt : args.getD 0 0 < M := by
      rw [getD_of_lt _ _ h0len]
      exact (hlt _ (List.getElem_mem h0len)).trans hw
    have heq : (fun p : Fin M × Fin M => gateCoeffBit nIn ((.not, args), idx) p.1.val p.2.val) =
        (fun p => singleBit p.1.val p.2.val (nIn + idx) (nIn + idx)) +
        (fun p => singleBit p.1.val p.2.val (args.getD 0 0) (args.getD 0 0)) := by
      funext p; rfl
    rw [heq, hadamardCode_add, hadamardCode_tensor_singleBit x hw hw,
      hadamardCode_tensor_singleBit x hu_lt hu_lt, Bool.and_self, Bool.and_self]
    have hget0 : args[0]? = some (args.getD 0 0) := by
      rw [List.getElem?_eq_getElem h0len, getD_of_lt _ _ h0len]
    simp only [gateRhsBit, interpretation, Fin.isValue, Fin.val_zero, hget0, Option.elim_some,
      hu_lt, ↓reduceDIte]
    cases x ⟨nIn + idx, hw⟩ <;> cases x ⟨args.getD 0 0, hu_lt⟩ <;> decide
  | and =>
    have hlen' : args.length = 2 := hlen
    have h0len : 0 < args.length := by omega
    have h1len : 1 < args.length := by omega
    have hu_lt : args.getD 0 0 < M := by
      rw [getD_of_lt _ _ h0len]; exact (hlt _ (List.getElem_mem h0len)).trans hw
    have hv_lt : args.getD 1 0 < M := by
      rw [getD_of_lt _ _ h1len]; exact (hlt _ (List.getElem_mem h1len)).trans hw
    have heq : (fun p : Fin M × Fin M => gateCoeffBit nIn ((.and, args), idx) p.1.val p.2.val) =
        (fun p => singleBit p.1.val p.2.val (nIn + idx) (nIn + idx)) +
        (fun p => singleBit p.1.val p.2.val (args.getD 0 0) (args.getD 1 0)) := by
      funext p; rfl
    rw [heq, hadamardCode_add, hadamardCode_tensor_singleBit x hw hw,
      hadamardCode_tensor_singleBit x hu_lt hv_lt, Bool.and_self]
    have hget0 : args[0]? = some (args.getD 0 0) := by
      rw [List.getElem?_eq_getElem h0len, getD_of_lt _ _ h0len]
    have hget1 : args[1]? = some (args.getD 1 0) := by
      rw [List.getElem?_eq_getElem h1len, getD_of_lt _ _ h1len]
    simp only [gateRhsBit, interpretation, Fin.isValue, Fin.val_zero, Fin.val_one, hget0, hget1,
      Option.elim_some, hu_lt, hv_lt, ↓reduceDIte]
    cases x ⟨nIn + idx, hw⟩ <;> cases x ⟨args.getD 0 0, hu_lt⟩ <;>
      cases x ⟨args.getD 1 0, hv_lt⟩ <;> decide
  | or =>
    have hlen' : args.length = 2 := hlen
    have h0len : 0 < args.length := by omega
    have h1len : 1 < args.length := by omega
    have hu_lt : args.getD 0 0 < M := by
      rw [getD_of_lt _ _ h0len]; exact (hlt _ (List.getElem_mem h0len)).trans hw
    have hv_lt : args.getD 1 0 < M := by
      rw [getD_of_lt _ _ h1len]; exact (hlt _ (List.getElem_mem h1len)).trans hw
    have heq : (fun p : Fin M × Fin M => gateCoeffBit nIn ((.or, args), idx) p.1.val p.2.val) =
        (fun p => singleBit p.1.val p.2.val (nIn + idx) (nIn + idx)) +
        (fun p => singleBit p.1.val p.2.val (args.getD 0 0) (args.getD 0 0)) +
        (fun p => singleBit p.1.val p.2.val (args.getD 1 0) (args.getD 1 0)) +
        (fun p => singleBit p.1.val p.2.val (args.getD 0 0) (args.getD 1 0)) := by
      funext p; rfl
    rw [heq, hadamardCode_add, hadamardCode_add, hadamardCode_add,
      hadamardCode_tensor_singleBit x hw hw, hadamardCode_tensor_singleBit x hu_lt hu_lt,
      hadamardCode_tensor_singleBit x hv_lt hv_lt, hadamardCode_tensor_singleBit x hu_lt hv_lt,
      Bool.and_self, Bool.and_self, Bool.and_self]
    have hget0 : args[0]? = some (args.getD 0 0) := by
      rw [List.getElem?_eq_getElem h0len, getD_of_lt _ _ h0len]
    have hget1 : args[1]? = some (args.getD 1 0) := by
      rw [List.getElem?_eq_getElem h1len, getD_of_lt _ _ h1len]
    simp only [gateRhsBit, interpretation, Fin.isValue, Fin.val_zero, Fin.val_one, hget0, hget1,
      Option.elim_some, hu_lt, hv_lt, ↓reduceDIte]
    cases x ⟨nIn + idx, hw⟩ <;> cases x ⟨args.getD 0 0, hu_lt⟩ <;>
      cases x ⟨args.getD 1 0, hv_lt⟩ <;> decide

/-- Soundness of the circuit quadratic equations: any `x : Fin M → Bool` satisfying all `G + 1`
equations agrees with the full circuit trace of `c` and forces `c` to output `true`. -/
theorem circuit_eval_eq_true_of_forall_circEq {nIn G M : ℕ}
    (c : Circuit signature nIn 1) (hG : c.size ≤ G) (hM : nIn + G = M)
    {x : Fin M → Bool}
    (heq : ∀ e : Fin (G + 1),
      hadamardCode (tensor x x) (circEqCoeff nIn G M c.code.1 (c.outputs 0).toNat e) =
        circEqRhs G c.code.1 e) :
    c.eval interpretation (fun i : Fin nIn => x ⟨i.val, by omega⟩) 0 = true := by
  let xIn : Fin nIn → Bool := fun i => x ⟨i.val, by omega⟩
  let trace : List Bool := evalCode interpretation false (List.ofFn xIn) c.code.1
  have hisCode : Program.IsCodeFrom signature nIn 0 c.code.1 := by
    have hsome : (Program.ofCode nIn c.program.code).isSome := by simp
    exact Program.isSome_ofCode_iff.mp hsome
  have hlen_c1 : c.code.1.length = c.size := c.length_code_fst
  have htrace_agree : ∀ idx : ℕ, (hidx : idx < nIn + c.size) →
      x ⟨idx, by omega⟩ = trace.getD idx false := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hidx
      by_cases hlt : idx < nIn
      · rw [getD_evalCode_of_lt interpretation false (List.ofFn xIn) c.code.1 (by simp [hlt])]
        rw [getD_of_lt _ _ (by simp [hlt]), List.getElem_ofFn]
      · set j := idx - nIn
        have hj : j < c.code.1.length := by omega
        have hidx_eq : idx = nIn + j := by omega
        have hg : c.code.1[j]? = some c.code.1[j] := List.getElem?_eq_getElem hj
        have hjG : j < G := by omega
        have hce := heq ⟨j, by omega⟩
        simp only [circEqCoeff, circEqRhs, hjG, ↓reduceIte, hg] at hce
        have hwf := hisCode.getElem j hj
        simp only [Nat.add_zero] at hwf
        have hstep := (hadamardCode_tensor_gateCoeffBit x (by omega : nIn + j < M) hwf).mp hce
        have htr_step := getD_evalCode interpretation false (List.ofFn xIn)
          (by simpa [List.length_ofFn] using hisCode) hg
        simp only [List.length_ofFn] at htr_step
        have hcast_x : x ⟨idx, by omega⟩ = x ⟨nIn + j, by omega⟩ := by
          congr 1; exact Fin.ext hidx_eq
        rw [hcast_x, hstep, show trace.getD idx false = trace.getD (nIn + j) false from
          congrArg (fun k => trace.getD k false) hidx_eq, htr_step]
        congr 1
        funext a
        cases harg : c.code.1[j].2[a.val]? with
        | none => rfl
        | some i =>
          have hi : i < nIn + j := hwf.2 i (List.mem_of_getElem? harg)
          have hiM : i < M := by omega
          simp only [Option.elim_some, hiM, ↓reduceDIte]
          exact ih i (by omega) (by omega)
  have hout_lt : (c.outputs 0).toNat < nIn + c.size := Wire.toNat_lt (c.outputs 0)
  have hout_eq := heq ⟨G, Nat.lt_succ_self G⟩
  simp only [circEqCoeff, circEqRhs, lt_irrefl, ↓reduceIte] at hout_eq
  rw [hadamardCode_tensor_singleBit x (by omega : (c.outputs 0).toNat < M)
    (by omega : (c.outputs 0).toNat < M), Bool.and_self] at hout_eq
  rw [Circuit.eval_eq_evalOutput, evalOutput, ← htrace_agree (c.outputs 0).toNat hout_lt]
  exact hout_eq

/-- Completeness of the circuit quadratic equations: if `c.eval interpretation xIn 0 = true`, then
padding the circuit trace `evalCode` to length `M = nIn + G` satisfies every equation. -/
theorem forall_circEq_of_circuit_eval_eq_true {nIn G M : ℕ}
    (c : Circuit signature nIn 1) (hG : c.size ≤ G) (hM : nIn + G = M)
    {xIn : Fin nIn → Bool} (hacc : c.eval interpretation xIn 0 = true) :
    let trace := evalCode interpretation false (List.ofFn xIn) c.code.1
    let x : Fin M → Bool := fun i => trace.getD i.val false
    (∀ i : Fin nIn, x ⟨i.val, by omega⟩ = xIn i) ∧
    ∀ e : Fin (G + 1),
      hadamardCode (tensor x x) (circEqCoeff nIn G M c.code.1 (c.outputs 0).toNat e) =
        circEqRhs G c.code.1 e := by
  intro trace x
  have hisCode : Program.IsCodeFrom signature nIn 0 c.code.1 := by
    have hsome : (Program.ofCode nIn c.program.code).isSome := by simp
    exact Program.isSome_ofCode_iff.mp hsome
  have hlen_c1 : c.code.1.length = c.size := c.length_code_fst
  refine ⟨fun i => ?_, fun e => ?_⟩
  · dsimp only [x, trace]
    rw [getD_evalCode_of_lt interpretation false (List.ofFn xIn) c.code.1 (by simp [i.isLt])]
    rw [getD_of_lt _ _ (by simp [i.isLt]), List.getElem_ofFn]
  · by_cases heG : e.val < G
    · simp only [circEqCoeff, circEqRhs, heG, ↓reduceIte]
      cases hg : c.code.1[e.val]? with
      | none => simp [hadamardCode, dotProduct, Bool.mul_eq_and]
      | some g =>
        obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hg
        have hwf := hisCode.getElem e.val hj
        simp only [Nat.add_zero] at hwf
        rw [hadamardCode_tensor_gateCoeffBit x (by omega : nIn + e.val < M) hwf]
        have htr := getD_evalCode interpretation false (List.ofFn xIn)
          (by simpa [List.length_ofFn] using hisCode) hg
        simp only [List.length_ofFn] at htr
        dsimp only [x, trace]
        rw [htr]
        congr 1
        funext a
        cases harg : c.code.1[e.val].2[a.val]? with
        | none => rfl
        | some i =>
          have hi : i < nIn + e.val := hwf.2 i (List.mem_of_getElem? harg)
          have hiM : i < M := by omega
          simp only [Option.elim_some, hiM, ↓reduceDIte]
    · have hout_lt : (c.outputs 0).toNat < M := by
        have := Wire.toNat_lt (c.outputs 0); omega
      simp only [circEqCoeff, circEqRhs, heG, ↓reduceIte]
      rw [hadamardCode_tensor_singleBit x hout_lt hout_lt, Bool.and_self]
      rw [Circuit.eval_eq_evalOutput, evalOutput] at hacc
      exact hacc

/-! ### Part 3: Computable Bit-List Operations for the Inner Hadamard Verifier -/

/-- Compute bit `(r, c)` of the random linear combination `∑_e k_e A_e`. -/
def combCoeffBit (nIn G : ℕ) (gates : List (Op × List ℕ)) (outW : ℕ)
    (k : List Bool) (r c : ℕ) : Bool :=
  let gXor := (gates.zipIdx.map fun p =>
    if k.getD p.2 false then gateCoeffBit nIn p r c else false).foldl Bool.xor false
  gXor ^^ (k.getD G false && singleBit r c outW outW)

/-- Compute the flat `M * M`-bit vector `∑_e k_e A_e` indexed by `r * M + c`. -/
def combCoeffVec (nIn G M : ℕ) (gates : List (Op × List ℕ)) (outW : ℕ)
    (k : List Bool) : List Bool :=
  (List.range M).flatMap fun r =>
    (List.range M).map fun c => combCoeffBit nIn G gates outW k r c

/-- Compute the combined right-hand side bit `∑_e k_e b_e`. -/
def combRhsBit (G : ℕ) (gates : List (Op × List ℕ)) (k : List Bool) : Bool :=
  let gXor := (gates.zipIdx.map fun p =>
    if k.getD p.2 false then gateRhsBit p.1.1 else false).foldl Bool.xor false
  gXor ^^ k.getD G false

/-- Compute the flat `M * M`-bit outer product `y ⊗ z` indexed by `r * M + c`. -/
def tensorBits (M : ℕ) (y z : List Bool) : List Bool :=
  (List.range M).flatMap fun r =>
    (List.range M).map fun c => y.getD r false && z.getD c false

/-- Embed a `W`-bit mask `α` into block `j` (`[j * W .. (j + 1) * W)`) of an `M`-bit vector. -/
def embedSliceBits (M W j : ℕ) (α : List Bool) : List Bool :=
  (List.range M).map fun pos =>
    if decide (j * W ≤ pos) && decide (pos < (j + 1) * W) then
      α.getD (pos - j * W) false
    else false

/-- Algebraic slice embedding of `Fin W → Bool` into block `j` of `Fin M → Bool`. -/
def embedSliceFn {W M : ℕ} (j : ℕ) (α : Fin W → Bool) : Fin M → Bool :=
  fun pos =>
    if h : j * W ≤ pos.val ∧ pos.val < (j + 1) * W then
      α ⟨pos.val - j * W, by
        have h1 : (j + 1) * W = j * W + W := by ring
        omega⟩
    else false

private theorem foldl_xor_eq_sum {n : ℕ} (f : Fin n → Bool) :
    (List.ofFn f).foldl Bool.xor false = ∑ i : Fin n, f i := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.ofFn_succ', List.concat_eq_append, List.foldl_append, List.foldl_cons,
      List.foldl_nil, ih, Fin.sum_univ_castSucc]
    rfl

theorem combCoeffBit_eq_hadamardCode {nIn G M : ℕ}
    {gates : List (Op × List ℕ)} (hlen : gates.length ≤ G) (outW : ℕ)
    (k : Fin (G + 1) → Bool) (r c : Fin M) :
    combCoeffBit nIn G gates outW (List.ofFn k) r.val c.val =
      hadamardCode k (fun e => circEqCoeff nIn G M gates outW e (r, c)) := by
  unfold combCoeffBit hadamardCode
  rw [dotProduct, Fin.sum_univ_castSucc]
  have hlast : k (Fin.last G) * circEqCoeff nIn G M gates outW (Fin.last G) (r, c) =
      ((List.ofFn k).getD G false && singleBit r.val c.val outW outW) := by
    rw [getD_of_lt _ _ (by simp), List.getElem_ofFn]
    simp only [circEqCoeff, Fin.val_last, lt_irrefl, ↓reduceIte, Bool.mul_eq_and]
    rfl
  have hmap_eq : (gates.zipIdx.map fun p =>
      if (List.ofFn k).getD p.2 false then gateCoeffBit nIn p r.val c.val else false) =
      List.ofFn fun i : Fin gates.length =>
        k ⟨i.val, by omega⟩ * gateCoeffBit nIn (gates[i.val], i.val) r.val c.val := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hi' : i < gates.length := by simpa using hi
    simp only [List.getElem_map, List.getElem_zipIdx, zero_add, List.getElem_ofFn]
    rw [getD_of_lt _ _ (by simp; omega), List.getElem_ofFn]
    cases k ⟨i, by omega⟩ <;> simp [Bool.mul_eq_and]
  rw [hmap_eq, foldl_xor_eq_sum]
  have hsum_eq : (∑ i : Fin gates.length,
      k ⟨i.val, by omega⟩ * gateCoeffBit nIn (gates[i.val], i.val) r.val c.val) =
      ∑ i : Fin G, k i.castSucc * circEqCoeff nIn G M gates outW i.castSucc (r, c) := by
    have hsplit : (∑ i : Fin G, k i.castSucc * circEqCoeff nIn G M gates outW i.castSucc (r, c)) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin G => i.val < gates.length),
          k i.castSucc * circEqCoeff nIn G M gates outW i.castSucc (r, c) := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin G => i.val < gates.length)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin G => ¬ i.val < gates.length),
          k i.castSucc * circEqCoeff nIn G M gates outW i.castSucc (r, c) = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hge : gates.length ≤ i.val := Nat.le_of_not_lt (Finset.mem_filter.mp hi).2
        simp only [circEqCoeff, Fin.val_castSucc, i.isLt, ↓reduceIte, List.getElem?_eq_none hge,
          Bool.mul_eq_and, Bool.and_false]
        rfl
      rw [hzero, add_zero]
    rw [hsplit]
    refine Finset.sum_bij (fun (i : Fin gates.length) _ => (⟨i.val, by omega⟩ : Fin G))
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ => ?_)
    have hiG : i.val < G := by omega
    simp only [circEqCoeff, Fin.val_castSucc, hiG, ↓reduceIte, List.getElem?_eq_getElem i.isLt]
    rfl
  rw [hsum_eq, hlast]
  rfl

theorem combRhsBit_eq_hadamardCode {G : ℕ}
    {gates : List (Op × List ℕ)} (hlen : gates.length ≤ G) (k : Fin (G + 1) → Bool) :
    combRhsBit G gates (List.ofFn k) = hadamardCode k (circEqRhs G gates) := by
  unfold combRhsBit hadamardCode
  rw [dotProduct, Fin.sum_univ_castSucc]
  have hlast : k (Fin.last G) * circEqRhs G gates (Fin.last G) = (List.ofFn k).getD G false := by
    rw [getD_of_lt _ _ (by simp), List.getElem_ofFn]
    simp only [circEqRhs, Fin.val_last, lt_irrefl, ↓reduceIte, Bool.mul_eq_and, Bool.and_true]
    rfl
  have hmap_eq : (gates.zipIdx.map fun p =>
      if (List.ofFn k).getD p.2 false then gateRhsBit p.1.1 else false) =
      List.ofFn fun i : Fin gates.length =>
        k ⟨i.val, by omega⟩ * gateRhsBit gates[i.val].1 := by
    refine List.ext_getElem (by simp) fun i hi _ => ?_
    have hi' : i < gates.length := by simpa using hi
    simp only [List.getElem_map, List.getElem_zipIdx, zero_add, List.getElem_ofFn]
    rw [getD_of_lt _ _ (by simp; omega), List.getElem_ofFn]
    cases k ⟨i, by omega⟩ <;> simp [Bool.mul_eq_and]
  rw [hmap_eq, foldl_xor_eq_sum]
  have hsum_eq : (∑ i : Fin gates.length, k ⟨i.val, by omega⟩ * gateRhsBit gates[i.val].1) =
      ∑ i : Fin G, k i.castSucc * circEqRhs G gates i.castSucc := by
    have hsplit : (∑ i : Fin G, k i.castSucc * circEqRhs G gates i.castSucc) =
        ∑ i ∈ Finset.univ.filter (fun i : Fin G => i.val < gates.length),
          k i.castSucc * circEqRhs G gates i.castSucc := by
      rw [← Finset.sum_filter_add_sum_filter_not _ (fun i : Fin G => i.val < gates.length)]
      have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin G => ¬ i.val < gates.length),
          k i.castSucc * circEqRhs G gates i.castSucc = 0 := by
        refine Finset.sum_eq_zero fun i hi => ?_
        have hge : gates.length ≤ i.val := Nat.le_of_not_lt (Finset.mem_filter.mp hi).2
        simp only [circEqRhs, Fin.val_castSucc, i.isLt, ↓reduceIte, List.getElem?_eq_none hge,
          Bool.mul_eq_and, Bool.and_false]
        rfl
      rw [hzero, add_zero]
    rw [hsplit]
    refine Finset.sum_bij (fun (i : Fin gates.length) _ => (⟨i.val, by omega⟩ : Fin G))
      (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩)
      (fun _ _ _ _ h => Fin.ext (Fin.mk.inj h))
      (fun j hj => ⟨⟨j.val, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ => ?_)
    have hiG : i.val < G := by omega
    simp only [circEqRhs, Fin.val_castSucc, hiG, ↓reduceIte, List.getElem?_eq_getElem i.isLt]
    rfl
  rw [hsum_eq, hlast]
  rfl

private theorem flatMap_range_map_range_aux {M : ℕ} (f : ℕ → ℕ → Bool) (k : ℕ) :
    ((List.range k).flatMap fun r => (List.range M).map fun c => f r c) =
      List.ofFn fun idx : Fin (k * M) => f (idx.val / M) (idx.val % M) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, ih]
    refine List.ext_getElem (by simp; ring) fun idx h1 _ => ?_
    simp only [List.length_append, List.length_ofFn, List.length_map, List.length_range] at h1
    rw [List.getElem_ofFn]
    by_cases hlt : idx < k * M
    · rw [List.getElem_append_left (by simp [hlt]), List.getElem_ofFn]
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn, List.getElem_map, List.getElem_range]
      have hMpos : 0 < M := by omega
      have hdiv : idx / M = k := by
        have hidx_eq : idx = (idx - k * M) + k * M := by omega
        conv_lhs => rw [hidx_eq]
        rw [Nat.add_mul_div_right _ _ hMpos, Nat.div_eq_of_lt (by omega), zero_add]
      have hmod : idx % M = idx - k * M := by
        have hidx_eq : idx = (idx - k * M) + k * M := by omega
        conv_lhs => rw [hidx_eq]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
      rw [hdiv, hmod]

theorem tensorBits_ofFn {M : ℕ} (y z : Fin M → Bool) :
    tensorBits M (List.ofFn y) (List.ofFn z) =
      List.ofFn fun idx : Fin (M * M) =>
        tensor y z ((finProdFinEquiv (m := M) (n := M)).symm idx) := by
  unfold tensorBits
  rw [flatMap_range_map_range_aux]
  refine List.ext_getElem (by simp) fun idx h1 _ => ?_
  have hidx : idx < M * M := by simpa using h1
  have hMpos : 0 < M := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hidx
  have hr : idx / M < M := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hc : idx % M < M := Nat.mod_lt idx hMpos
  rw [List.getElem_ofFn, List.getElem_ofFn, getD_of_lt _ _ (by simp [hr]),
    getD_of_lt _ _ (by simp [hc]), List.getElem_ofFn, List.getElem_ofFn]
  rfl

theorem combCoeffVec_ofFn {nIn G M : ℕ} {gates : List (Op × List ℕ)}
    (hlen : gates.length ≤ G) (outW : ℕ) (k : Fin (G + 1) → Bool) :
    combCoeffVec nIn G M gates outW (List.ofFn k) =
      List.ofFn fun idx : Fin (M * M) =>
        hadamardCode k (fun e => circEqCoeff nIn G M gates outW e
          ((finProdFinEquiv (m := M) (n := M)).symm idx)) := by
  unfold combCoeffVec
  rw [flatMap_range_map_range_aux]
  refine List.ext_getElem (by simp) fun idx h1 _ => ?_
  have hidx : idx < M * M := by simpa using h1
  have hMpos : 0 < M := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hidx
  have hr : idx / M < M := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  have hc : idx % M < M := Nat.mod_lt idx hMpos
  simp only [List.getElem_ofFn]
  exact combCoeffBit_eq_hadamardCode hlen outW k ⟨idx / M, hr⟩ ⟨idx % M, hc⟩

theorem zipWith_xor_ofFn {n : ℕ} (x y : Fin n → Bool) :
    (List.ofFn x).zipWith Bool.xor (List.ofFn y) = List.ofFn (x + y) := by
  refine List.ext_getElem (by simp) fun i hi _ => ?_
  simp only [List.getElem_zipWith, List.getElem_ofFn, Pi.add_apply]
  rfl

theorem embedSliceBits_ofFn {W M : ℕ} (j : ℕ) (α : Fin W → Bool) :
    embedSliceBits M W j (List.ofFn α) = List.ofFn (embedSliceFn (M := M) j α) := by
  refine List.ext_getElem (by simp [embedSliceBits]) fun pos hpos _ => ?_
  have hposM : pos < M := by simpa [embedSliceBits] using hpos
  simp only [embedSliceBits, embedSliceFn, List.getElem_map, List.getElem_range, List.getElem_ofFn]
  by_cases h : j * W ≤ pos ∧ pos < (j + 1) * W
  · have hcond : (decide (j * W ≤ pos) && decide (pos < (j + 1) * W)) = true := by
      simp [h.1, h.2]
    have hmul : (j + 1) * W = j * W + W := by ring
    rw [hcond]
    simp only [↓reduceIte, dite_eq_left_of_eq_true (eq_true h)]
    rw [getD_of_lt _ _ (by simp; omega), List.getElem_ofFn]
  · have hcond : (decide (j * W ≤ pos) && decide (pos < (j + 1) * W)) = false := by
      by_cases h1 : j * W ≤ pos <;> by_cases h2 : pos < (j + 1) * W <;> simp_all
    rw [hcond]
    simp only [Bool.false_eq_true, ↓reduceIte, dite_eq_right_of_eq_false (eq_false h)]

theorem hadamardCode_embedSliceFn {W M : ℕ} {j : ℕ} (hjM : (j + 1) * W ≤ M)
    (x : Fin M → Bool) (α : Fin W → Bool) :
    hadamardCode x (embedSliceFn j α) =
      hadamardCode (fun i : Fin W => x ⟨j * W + i.val, by
        have hmul : (j + 1) * W = j * W + W := by ring
        have := i.isLt; omega⟩) α := by
  simp only [hadamardCode_apply, dotProduct]
  rw [← Finset.sum_filter_add_sum_filter_not _
    (fun pos : Fin M => j * W ≤ pos.val ∧ pos.val < (j + 1) * W)]
  have hzero : ∑ pos ∈ Finset.univ.filter
      (fun pos : Fin M => ¬ (j * W ≤ pos.val ∧ pos.val < (j + 1) * W)),
      x pos * embedSliceFn j α pos = 0 := by
    refine Finset.sum_eq_zero fun pos hpos => ?_
    have hn := (Finset.mem_filter.mp hpos).2
    simp only [embedSliceFn, hn, ↓reduceDIte, Bool.mul_eq_and, Bool.and_false]
    rfl
  rw [hzero, add_zero]
  have hmul : (j + 1) * W = j * W + W := by ring
  symm
  refine Finset.sum_bij (fun (i : Fin W) _ => ⟨j * W + i.val, by have := i.isLt; omega⟩)
    (fun i _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega, by
      have := i.isLt; dsimp only; omega⟩)
    (fun _ _ _ _ h => Fin.ext (by have := Fin.mk.inj h; omega))
    (fun pos hpos => by
      obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hpos).2
      exact ⟨⟨pos.val - j * W, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp only; omega)⟩)
    (fun i _ => by
      have h1 : j * W ≤ j * W + i.val ∧ j * W + i.val < (j + 1) * W := by
        have := i.isLt; omega
      dsimp only [embedSliceFn]
      rw [dite_eq_left_of_eq_true (eq_true h1)]
      congr 2; ext; dsimp only; omega)

/-! ### Part 4: Polynomial-Time Certificates for Bit-List Operations -/

theorem computableInPolyTime_gateCoeffBit {γ : Type} {encγ : γ ↪ List Bool}
    {fnIn fr fc : γ → ℕ} {fp : γ → (Op × List ℕ) × ℕ}
    (hnIn : ComputableInPolyTime fnIn encγ encUnary)
    (hp : ComputableInPolyTime fp encγ (encPair encGate encUnary))
    (hr : ComputableInPolyTime fr encγ encUnary)
    (hc : ComputableInPolyTime fc encγ encUnary) :
    ComputableInPolyTime (fun x => gateCoeffBit (fnIn x) (fp x) (fr x) (fc x)) encγ encBool := by
  have hg := (fst encGate encUnary).comp hp
  have hidx := (snd encGate encUnary).comp hp
  have hop := (fst encOp (encList encNat)).comp hg
  have hargs := (snd encOp (encList encNat)).comp hg
  have hwB := unary_to_binary.comp (unary_add' hnIn hidx)
  have hrB := unary_to_binary.comp hr
  have hcB := unary_to_binary.comp hc
  have hu := listGetDWithInput hargs (const 0) 0
  have hv := listGetDWithInput hargs (const 1) 0
  have hsb {fi fj : γ → ℕ} (hi : ComputableInPolyTime fi encγ encNat)
      (hj : ComputableInPolyTime fj encγ encNat) :
      ComputableInPolyTime (fun x => singleBit (fr x) (fc x) (fi x) (fj x)) encγ encBool :=
    (bool_and' (ComputableInPolyTime.beq hrB hi) (ComputableInPolyTime.beq hcB hj)).of_enc_eq
      fun x => by
        unfold singleBit
        by_cases h1 : fr x = fi x <;> by_cases h2 : fc x = fj x <;> simp [h1, h2]
  have hsww := hsb hwB hwB
  have hsuu := hsb hu hu
  have hsvv := hsb hv hv
  have hsuv := hsb hu hv
  have hopN : ComputableInPolyTime (fun x => (fp x).1.1.toNat) encγ encUnary :=
    (of_eq (f := Op.toNat) (encIn := encOp) (encOut := encUnary) fun _ => rfl).comp hop
  have hnot := ComputableInPolyTime.unary_beq hopN (const 2)
  have hand := ComputableInPolyTime.unary_beq hopN (const 3)
  have hor := ComputableInPolyTime.unary_beq hopN (const 4)
  have hxor {fa fb : γ → Bool} (ha : ComputableInPolyTime fa encγ encBool)
      (hb : ComputableInPolyTime fb encγ encBool) :
      ComputableInPolyTime (fun x => fa x ^^ fb x) encγ encBool :=
    (of_finite (encOut := encBool) (fun p : Bool × Bool => p.1 ^^ p.2)).comp (ha.prod hb)
  have hres := hnot.ite' (hxor hsww hsuu)
    (hand.ite' (hxor hsww hsuv)
      (hor.ite' (hxor (hxor (hxor hsww hsuu) hsvv) hsuv) hsww))
  exact hres.of_enc_eq fun x => by
    unfold gateCoeffBit
    cases (fp x).1.1 with
    | const b => cases b <;> simp [Op.toNat]
    | not => simp [Op.toNat]
    | and => simp [Op.toNat]
    | or => simp [Op.toNat]

theorem computableInPolyTime_gateRhsBit {γ : Type} {encγ : γ ↪ List Bool}
    {fop : γ → Op} (hop : ComputableInPolyTime fop encγ encOp) :
    ComputableInPolyTime (fun x => gateRhsBit (fop x)) encγ encBool := by
  have hopN : ComputableInPolyTime (fun x => (fop x).toNat) encγ encUnary :=
    (of_eq (f := Op.toNat) (encIn := encOp) (encOut := encUnary) fun _ => rfl).comp hop
  exact (bool_or' (ComputableInPolyTime.unary_beq hopN (const 1))
    (ComputableInPolyTime.unary_beq hopN (const 2))).of_enc_eq fun x => by
    cases fop x with
    | const b => cases b <;> simp [gateRhsBit, Op.toNat]
    | not => simp [gateRhsBit, Op.toNat]
    | and => simp [gateRhsBit, Op.toNat]
    | or => simp [gateRhsBit, Op.toNat]

theorem computableInPolyTime_combCoeffVec {γ : Type} {encγ : γ ↪ List Bool}
    {fnIn fG fM : γ → ℕ} {fgates : γ → List (Op × List ℕ)} {foutW : γ → ℕ} {fk : γ → List Bool}
    (hnIn : ComputableInPolyTime fnIn encγ encUnary)
    (hG : ComputableInPolyTime fG encγ encUnary)
    (hM : ComputableInPolyTime fM encγ encUnary)
    (hgates : ComputableInPolyTime fgates encγ (encList encGate))
    (houtW : ComputableInPolyTime foutW encγ encNat)
    (hk : ComputableInPolyTime fk encγ encBits) :
    ComputableInPolyTime (fun x => combCoeffVec (fnIn x) (fG x) (fM x) (fgates x) (foutW x) (fk x))
      encγ encBits := by
  unfold combCoeffVec
  refine flatMapToBitsWithInput (range.comp hM) ?_
  have hx1 := fst encγ encUnary
  have hr1 := snd encγ encUnary
  refine mapToBitsWithInput (range.comp (hM.comp hx1)) ?_
  have hxr := fst (encPair encγ encUnary) encUnary
  have hx := hx1.comp hxr
  have hr := hr1.comp hxr
  have hc := snd (encPair encγ encUnary) encUnary
  have hzip := (zipIdx encGate).comp (hgates.comp hx)
  have hbits : ComputableInPolyTime (fun q : (γ × ℕ) × ℕ =>
      ((fgates q.1.1).zipIdx.map fun p =>
        if (fk q.1.1).getD p.2 false then gateCoeffBit (fnIn q.1.1) p q.1.2 q.2 else false))
      (encPair (encPair encγ encUnary) encUnary) encBits := by
    refine mapToBitsWithInput hzip ?_
    have hq := fst (encPair (encPair encγ encUnary) encUnary) (encPair encGate encUnary)
    have hp := snd (encPair (encPair encγ encUnary) encUnary) (encPair encGate encUnary)
    have hkbit := bitsGetDWithInput (hk.comp (hx.comp hq)) ((snd encGate encUnary).comp hp) false
    have hgc := computableInPolyTime_gateCoeffBit (hnIn.comp (hx.comp hq)) hp
      (hr.comp hq) (hc.comp hq)
    exact hkbit.ite' hgc (const false)
  have hfold := bitsFoldlWithInput Bool.xor hbits (const false)
  have hlast := bool_and' (bitsGetDWithInput (hk.comp hx) (hG.comp hx) false)
    (bool_and' (ComputableInPolyTime.beq (unary_to_binary.comp hr) (houtW.comp hx))
      (ComputableInPolyTime.beq (unary_to_binary.comp hc) (houtW.comp hx)))
  have hxor := (of_finite (encOut := encBool) (fun p : Bool × Bool => p.1 ^^ p.2)).comp
    (hfold.prod hlast)
  exact hxor.of_enc_eq fun q => by
    unfold combCoeffBit singleBit
    by_cases h1 : q.1.2 = foutW q.1.1 <;> by_cases h2 : q.2 = foutW q.1.1
    · simp [h1, h2]
    · simp [h1, h2, beq_eq_false_iff_ne.mpr h2]
    · simp [h1, h2, beq_eq_false_iff_ne.mpr h1]
    · simp [h1, h2, beq_eq_false_iff_ne.mpr h1, beq_eq_false_iff_ne.mpr h2]

theorem computableInPolyTime_combRhsBit {γ : Type} {encγ : γ ↪ List Bool}
    {fG : γ → ℕ} {fgates : γ → List (Op × List ℕ)} {fk : γ → List Bool}
    (hG : ComputableInPolyTime fG encγ encUnary)
    (hgates : ComputableInPolyTime fgates encγ (encList encGate))
    (hk : ComputableInPolyTime fk encγ encBits) :
    ComputableInPolyTime (fun x => combRhsBit (fG x) (fgates x) (fk x)) encγ encBool := by
  have hzip := (zipIdx encGate).comp hgates
  have hbits : ComputableInPolyTime (fun x =>
      ((fgates x).zipIdx.map fun p =>
        if (fk x).getD p.2 false then gateRhsBit p.1.1 else false)) encγ encBits := by
    refine mapToBitsWithInput hzip ?_
    have hx := fst encγ (encPair encGate encUnary)
    have hp := snd encγ (encPair encGate encUnary)
    have hkbit := bitsGetDWithInput (hk.comp hx) ((snd encGate encUnary).comp hp) false
    have hgr := computableInPolyTime_gateRhsBit
      ((fst encOp (encList encNat)).comp ((fst encGate encUnary).comp hp))
    exact hkbit.ite' hgr (const false)
  have hfold := bitsFoldlWithInput Bool.xor hbits (const false)
  have hlast := bitsGetDWithInput hk hG false
  exact ((of_finite (encOut := encBool) (fun p : Bool × Bool => p.1 ^^ p.2)).comp
    (hfold.prod hlast)).of_enc_eq fun _ => rfl

theorem computableInPolyTime_tensorBits {γ : Type} {encγ : γ ↪ List Bool}
    {fM : γ → ℕ} {fy fz : γ → List Bool}
    (hM : ComputableInPolyTime fM encγ encUnary)
    (hy : ComputableInPolyTime fy encγ encBits)
    (hz : ComputableInPolyTime fz encγ encBits) :
    ComputableInPolyTime (fun x => tensorBits (fM x) (fy x) (fz x)) encγ encBits := by
  unfold tensorBits
  refine flatMapToBitsWithInput (range.comp hM) ?_
  have hx1 := fst encγ encUnary
  have hr1 := snd encγ encUnary
  refine mapToBitsWithInput (range.comp (hM.comp hx1)) ?_
  have hxr := fst (encPair encγ encUnary) encUnary
  have hx := hx1.comp hxr
  have hr := hr1.comp hxr
  have hc := snd (encPair encγ encUnary) encUnary
  exact bool_and' (bitsGetDWithInput (hy.comp hx) hr false)
    (bitsGetDWithInput (hz.comp hx) hc false)

theorem computableInPolyTime_embedSliceBits {γ : Type} {encγ : γ ↪ List Bool}
    {fM fW : γ → ℕ} (j : ℕ) {fα : γ → List Bool}
    (hM : ComputableInPolyTime fM encγ encUnary)
    (hW : ComputableInPolyTime fW encγ encUnary)
    (hα : ComputableInPolyTime fα encγ encBits) :
    ComputableInPolyTime (fun x => embedSliceBits (fM x) (fW x) j (fα x)) encγ encBits := by
  unfold embedSliceBits
  refine mapToBitsWithInput (range.comp hM) ?_
  have hx := fst encγ encUnary
  have hpos := snd encγ encUnary
  have hjW := unary_mul' (const j) (hW.comp hx)
  have hj1W := unary_mul' (const (j + 1)) (hW.comp hx)
  have hcond := bool_and' (unary_le' hjW hpos) (unary_lt' hpos hj1W)
  have hbit := bitsGetDWithInput (hα.comp hx) (unary_sub' hpos hjW) false
  exact (hcond.ite' hbit (const false)).of_enc_eq fun _ => rfl

end Papers.arxiv_2403_02543
