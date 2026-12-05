module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Manuel Bodirsky, Marcin Kozik, Florent
   Madelaine, Barnaby Martin, Michal Wrona, "Model-checking positive equality free logic on a
   fixed structure (direttissima)", arXiv:2408.13840, https://arxiv.org/abs/2408.13840. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2408_13840.LogSpaceMachine
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Nat.Bits
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.NatLength

/-!
# Bit-Offset Algebra and Subroutines for `logMachine`

Bit-offset lemmas for `encList encPEFToken`, compositional reachability `Reaches`, and
subroutine reachability proofs (`skipTok`, `subSkip`, `subCheck`, `relIdx`, `varCmp`,
`argSkip`) supporting the logspace evaluator in `LogSpace.lean`.
-/

public section

namespace Papers.arxiv_2408_13840

open FirstOrder FirstOrder.Language Cslib.Logic Cslib.Complexity Turing Turing.MultiTapeTM

section LogSpaceSubroutines

/-! ### Bit-offset algebra for `encList encPEFToken` -/

/-- Length in bits of the framed binary encoding of a single PEF token. -/
@[expose] def tokLen (t : PEFToken) : ℕ :=
  (frame (encPEFToken t)).length

/-- Internal helper `tokOff` for the logspace evaluator. -/
@[expose] def tokOff (ts : List PEFToken) (k : ℕ) : ℕ :=
  ((ts.take k).map tokLen).sum

/-- Internal helper `tokLen_eq` for the logspace evaluator. -/
theorem tokLen_eq (t : PEFToken) : tokLen t = 2 * (encPEFToken t).length + 1 := by
  simp [tokLen, length_frame]

/-- Internal helper `tokLen_ge_15` for the logspace evaluator. -/
theorem tokLen_ge_15 (t : PEFToken) : 15 ≤ tokLen t := by
  rw [tokLen_eq, length_encPEFToken]
  omega

/-- Internal helper `length_encList_tokens` for the logspace evaluator. -/
theorem length_encList_tokens (ts : List PEFToken) :
    (encList encPEFToken ts).length = (ts.map tokLen).sum := by
  induction ts with
  | nil => simp [encList_nil]
  | cons t ts ih => simp [encList_cons, tokLen, ih]

/-- Internal helper `tokOff_zero` for the logspace evaluator. -/
theorem tokOff_zero (ts : List PEFToken) : tokOff ts 0 = 0 := rfl

/-- Internal helper `tokOff_length` for the logspace evaluator. -/
theorem tokOff_length (ts : List PEFToken) :
    tokOff ts ts.length = (encList encPEFToken ts).length := by
  simp [tokOff, length_encList_tokens]

/-- Internal helper `tokOff_succ` for the logspace evaluator. -/
theorem tokOff_succ {ts : List PEFToken} {k : ℕ} (hk : k < ts.length) :
    tokOff ts (k + 1) = tokOff ts k + tokLen (ts[k]'hk) := by
  simp only [tokOff, List.take_succ_eq_append_getElem hk, List.map_append, List.map_cons,
    List.map_nil, List.sum_append, List.sum_cons, List.sum_nil, Nat.add_zero]

/-- Internal helper `tokOff_mono` for the logspace evaluator. -/
theorem tokOff_mono {ts : List PEFToken} {i j : ℕ} (h : i ≤ j) :
    tokOff ts i ≤ tokOff ts j := by
  induction j with
  | zero =>
    have : i = 0 := Nat.eq_zero_of_le_zero h
    subst this; exact le_rfl
  | succ j ih =>
    rcases Nat.eq_or_lt_of_le h with rfl | hlt
    · exact le_rfl
    · have hle := ih (Nat.le_of_lt_succ hlt)
      by_cases hj : j < ts.length
      · rw [tokOff_succ hj]; omega
      · have : ts.take (j + 1) = ts.take j := by
          rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
        simpa [tokOff, this] using hle

/-- Internal helper `tokOff_strictMono` for the logspace evaluator. -/
theorem tokOff_strictMono {ts : List PEFToken} {i j : ℕ}
    (hij : i < j) (hj : j ≤ ts.length) : tokOff ts i < tokOff ts j := by
  have hi : i < ts.length := lt_of_lt_of_le hij hj
  have h1 : tokOff ts i < tokOff ts (i + 1) := by
    rw [tokOff_succ hi]; have := tokLen_ge_15 (ts[i]'hi); omega
  exact lt_of_lt_of_le h1 (tokOff_mono hij)

/-- Internal helper `tokOff_le_len` for the logspace evaluator. -/
theorem tokOff_le_len (ts : List PEFToken) (k : ℕ) :
    tokOff ts k ≤ (encList encPEFToken ts).length := by
  by_cases hk : k ≤ ts.length
  · rw [← tokOff_length]; exact tokOff_mono hk
  · have : ts.take k = ts := List.take_of_length_le (by omega)
    simp [tokOff, this, length_encList_tokens]

/-- Internal helper `encList_split_at` for the logspace evaluator. -/
theorem encList_split_at {ts : List PEFToken} {k : ℕ} (hk : k < ts.length) :
    encList encPEFToken ts =
      encList encPEFToken (ts.take k) ++ frame (encPEFToken (ts[k]'hk)) ++
        encList encPEFToken (ts.drop (k + 1)) := by
  have hts : ts = ts.take k ++ ts[k]'hk :: ts.drop (k + 1) := by
    have := (List.take_append_drop k ts).symm
    rw [List.drop_eq_getElem_cons hk] at this
    exact this
  conv_lhs => rw [hts]
  rw [encList_append, encList_cons, List.append_assoc]

/-- Internal helper `getElem` for the logspace evaluator. -/
theorem getElem?_at_tokOff {ts : List PEFToken} {k d : ℕ} (hk : k < ts.length)
    (hd : d < tokLen (ts[k]'hk)) :
    (encList encPEFToken ts)[tokOff ts k + d]? = (frame (encPEFToken (ts[k]'hk)))[d]? := by
  rw [encList_split_at hk]
  have hlen : (encList encPEFToken (ts.take k)).length = tokOff ts k := by
    rw [length_encList_tokens]; rfl
  rw [List.append_assoc, List.getElem?_append_right (by omega)]
  rw [hlen, Nat.add_sub_cancel_left, List.getElem?_append_left hd]

/-- Internal helper `frame_getElem` for the logspace evaluator. -/
theorem frame_getElem?_even {u : List Bool} {j : ℕ} (hj : j < u.length) :
    (frame u)[2 * j]? = some true := by
  induction u generalizing j with
  | nil => simp at hj
  | cons b u ih =>
    cases j with
    | zero => simp [frame_cons]
    | succ j =>
      have : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      rw [frame_cons, this, List.getElem?_cons_succ, List.getElem?_cons_succ]
      exact ih (Nat.lt_of_succ_lt_succ hj)

/-- Internal helper `frame_getElem` for the logspace evaluator. -/
theorem frame_getElem?_odd {u : List Bool} {j : ℕ} (hj : j < u.length) :
    (frame u)[2 * j + 1]? = some (u[j]'hj) := by
  induction u generalizing j with
  | nil => simp at hj
  | cons b u ih =>
    cases j with
    | zero => simp [frame_cons]
    | succ j =>
      have : 2 * (j + 1) + 1 = (2 * j + 2) + 1 := by omega
      rw [frame_cons, this, List.getElem?_cons_succ, List.getElem?_cons_succ]
      exact ih (Nat.lt_of_succ_lt_succ hj)

/-- Internal helper `frame_getElem` for the logspace evaluator. -/
theorem frame_getElem?_end (u : List Bool) :
    (frame u)[2 * u.length]? = some false := by
  induction u with
  | nil => simp [frame_nil]
  | cons b u ih =>
    have : 2 * (u.length + 1) = (2 * u.length + 1) + 1 := by omega
    rw [List.length_cons, frame_cons, this, List.getElem?_cons_succ, List.getElem?_cons_succ]
    exact ih

/-- Length of `kindBits k` is always `3`. -/
theorem kindBits_length (k : PEFKind) : (kindBits k).length = 3 :=
  length_kindBits k

/-- Internal helper `read_kind_bits` for the logspace evaluator. -/
theorem read_kind_bits {ts : List PEFToken} {k : ℕ} (hk : k < ts.length) :
    (encList encPEFToken ts)[tokOff ts k + 3]? =
      some ((kindBits (ts[k]'hk).1)[0]'(by rw [kindBits_length]; omega)) ∧
    (encList encPEFToken ts)[tokOff ts k + 7]? =
      some ((kindBits (ts[k]'hk).1)[1]'(by rw [kindBits_length]; omega)) ∧
    (encList encPEFToken ts)[tokOff ts k + 11]? =
      some ((kindBits (ts[k]'hk).1)[2]'(by rw [kindBits_length]; omega)) := by
  have h15 := tokLen_ge_15 (ts[k]'hk)
  have hget (d : ℕ) (hd : d < 15) :
      (encList encPEFToken ts)[tokOff ts k + d]? = (frame (encPEFToken (ts[k]'hk)))[d]? :=
    getElem?_at_tokOff hk (by omega)
  have h3 := hget 3 (by omega)
  have h7 := hget 7 (by omega)
  have h11 := hget 11 (by omega)
  have henc : encPEFToken (ts[k]'hk) =
      frame (kindBits (ts[k]'hk).1) ++ encPair encNat (encList encNat) (ts[k]'hk).2 := rfl
  rw [henc] at h3 h7 h11
  have hkind : ∀ (kd : PEFKind) (rest : List Bool),
      (frame (frame (kindBits kd) ++ rest))[3]? =
        some ((kindBits kd)[0]'(by rw [kindBits_length]; omega)) ∧
      (frame (frame (kindBits kd) ++ rest))[7]? =
        some ((kindBits kd)[1]'(by rw [kindBits_length]; omega)) ∧
      (frame (frame (kindBits kd) ++ rest))[11]? =
        some ((kindBits kd)[2]'(by rw [kindBits_length]; omega)) := by
    intro kd rest
    cases kd <;> simp [frame_cons, frame_nil]
  have hk0 := hkind (ts[k]'hk).1 (encPair encNat (encList encNat) (ts[k]'hk).2)
  exact ⟨h3.trans hk0.1, h7.trans hk0.2.1, h11.trans hk0.2.2⟩

/-- Generic inner-frame reader: when `encPEFToken ts[k] = u₁ ++ frame (encNat n) ++ u₂`,
the inner frame markers sit at `base + 4 * j` (`j < |encNat n|`), the payload bits sit at
`base + 4 * j + 2`, and the terminating `false` sits at `base + 4 * |encNat n|`. -/
theorem read_inner_nat {ts : List PEFToken} {k : ℕ} (hk : k < ts.length)
    {u₁ u₂ : List Bool} {n : ℕ}
    (hsplit : encPEFToken (ts[k]'hk) = u₁ ++ frame (encNat n) ++ u₂) :
    let base := tokOff ts k + 2 * u₁.length + 1
    (∀ (j : ℕ) (hj : j < (encNat n).length),
      (encList encPEFToken ts)[base + 4 * j]? = some true ∧
      (encList encPEFToken ts)[base + 4 * j + 2]? = some ((encNat n)[j]'hj)) ∧
    (encList encPEFToken ts)[base + 4 * (encNat n).length]? = some false ∧
    base + 4 * (encNat n).length + 2 ≤ tokOff ts (k + 1) := by
  intro base
  have hlen : (encPEFToken (ts[k]'hk)).length =
      u₁.length + (2 * (encNat n).length + 1) + u₂.length := by
    rw [hsplit, List.length_append, List.length_append, length_frame]
  have htl := tokLen_eq (ts[k]'hk)
  refine ⟨fun j hj => ?_, ?_, ?_⟩
  · have h1 : base + 4 * j = tokOff ts k + (2 * (u₁.length + 2 * j) + 1) := by
      dsimp only [base]; omega
    have h2 : base + 4 * j + 2 = tokOff ts k + (2 * (u₁.length + (2 * j + 1)) + 1) := by
      dsimp only [base]; omega
    constructor
    · rw [h1, getElem?_at_tokOff hk (by omega), frame_getElem?_odd (by omega)]
      rw [show (encPEFToken (ts[k]'hk))[u₁.length + 2 * j]'(by omega) = true from by
        have hg : (encPEFToken (ts[k]'hk))[u₁.length + 2 * j]? = some true := by
          rw [hsplit, List.append_assoc, List.getElem?_append_right (by omega),
            Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [length_frame]; omega),
            frame_getElem?_even hj]
        exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hg)]
    · rw [h2, getElem?_at_tokOff hk (by omega), frame_getElem?_odd (by omega)]
      rw [show (encPEFToken (ts[k]'hk))[u₁.length + (2 * j + 1)]'(by omega) = (encNat n)[j]'hj
        from by
          have hg : (encPEFToken (ts[k]'hk))[u₁.length + (2 * j + 1)]? =
              some ((encNat n)[j]'hj) := by
            rw [hsplit, List.append_assoc, List.getElem?_append_right (by omega),
              Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [length_frame]; omega),
              frame_getElem?_odd hj]
          exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hg)]
  · have h3 : base + 4 * (encNat n).length =
        tokOff ts k + (2 * (u₁.length + 2 * (encNat n).length) + 1) := by
      dsimp only [base]; omega
    rw [h3, getElem?_at_tokOff hk (by omega), frame_getElem?_odd (by omega)]
    rw [show (encPEFToken (ts[k]'hk))[u₁.length + 2 * (encNat n).length]'(by omega) = false from by
      have hg : (encPEFToken (ts[k]'hk))[u₁.length + 2 * (encNat n).length]? = some false := by
        rw [hsplit, List.append_assoc, List.getElem?_append_right (by omega),
          Nat.add_sub_cancel_left, List.getElem?_append_left (by rw [length_frame]; omega),
          frame_getElem?_end]
      exact Option.some.inj ((List.getElem?_eq_getElem (by omega)).symm.trans hg)]
  · rw [tokOff_succ hk]; dsimp only [base]; omega

/-- Internal helper `encPEFToken_arg_split` for the logspace evaluator. -/
theorem encPEFToken_arg_split (t : PEFToken) {i : ℕ} (hi : i < t.2.2.length) :
    encPEFToken t =
      (frame (kindBits t.1) ++ frame (encNat t.2.1) ++ encList encNat (t.2.2.take i)) ++
        frame (encNat (t.2.2[i]'hi)) ++ encList encNat (t.2.2.drop (i + 1)) := by
  rcases t with ⟨k, pay, args⟩
  have hargs : args = args.take i ++ args[i]'hi :: args.drop (i + 1) := by
    have := (List.take_append_drop i args).symm
    rw [List.drop_eq_getElem_cons hi] at this
    exact this
  rw [encPEFToken_pay_split]
  dsimp only
  conv_lhs => rw [hargs]
  rw [encList_append, encList_cons]
  simp only [List.append_assoc]

/-- Exact bit offset of the `i`-th argument inside token `k`. -/
@[expose] def argOff (ts : List PEFToken) (k i : ℕ) : ℕ :=
  let t := ts.getD k (.rel, 0, [])
  tokOff ts k +
    2 * (7 + (frame (encNat t.2.1)).length + (encList encNat (t.2.2.take i)).length) + 1

/-- Internal helper `argOff_zero` for the logspace evaluator. -/
theorem argOff_zero {ts : List PEFToken} {k : ℕ} (hk : k < ts.length) :
    argOff ts k 0 = tokOff ts k + 15 + 4 * (encNat (ts[k]'hk).2.1).length + 2 := by
  have hgd : ts.getD k (.rel, 0, []) = ts[k]'hk := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  simp only [argOff, hgd, List.take_zero, encList_nil, List.length_nil, length_frame]
  omega

/-- Internal helper `argOff_succ` for the logspace evaluator. -/
theorem argOff_succ {ts : List PEFToken} {k i : ℕ} (hk : k < ts.length)
    (hi : i < (ts[k]'hk).2.2.length) :
    argOff ts k (i + 1) =
      argOff ts k i + 4 * (encNat ((ts[k]'hk).2.2[i]'hi)).length + 2 := by
  have hgd : ts.getD k (.rel, 0, []) = ts[k]'hk := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  simp only [argOff, hgd, List.take_succ_eq_append_getElem hi, encList_append, encList_cons,
    encList_nil, List.append_nil, List.length_append, length_frame]
  omega

/-- Internal helper `argOff_le_next` for the logspace evaluator. -/
theorem argOff_le_next {ts : List PEFToken} {k i : ℕ} (hk : k < ts.length)
    (_hi : i ≤ (ts[k]'hk).2.2.length) :
    argOff ts k i ≤ tokOff ts (k + 1) := by
  have hgd : ts.getD k (.rel, 0, []) = ts[k]'hk := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
  have hlen : (encPEFToken (ts[k]'hk)).length =
      7 + (frame (encNat (ts[k]'hk).2.1)).length + (encList encNat (ts[k]'hk).2.2).length := by
    rw [encPEFToken_pay_split, List.length_append, List.length_append]
    have : (frame (kindBits (ts[k]'hk).1)).length = 7 := by rw [length_frame, length_kindBits]
    omega
  have htake : (encList encNat ((ts[k]'hk).2.2.take i)).length ≤
      (encList encNat (ts[k]'hk).2.2).length := by
    have hsplit : (ts[k]'hk).2.2 = (ts[k]'hk).2.2.take i ++ (ts[k]'hk).2.2.drop i :=
      (List.take_append_drop i _).symm
    conv_rhs => rw [hsplit]
    rw [encList_append, List.length_append]; omega
  rw [tokOff_succ hk, tokLen_eq, argOff, hgd]
  omega

/-! ### Compositional reachability for `logMachine` -/

/-- Reachability along `logMachine v B` maintaining `RegsBounded (logMaxArity v) w.length`. -/
@[expose] def Reaches {L : Language.{0, 0}} (v : Vocabulary L) (B : Type*) [L.Structure B]
    (w : List Bool) (s₁ s₂ : LogState v) : Prop :=
  ∃ n : ℕ, (logMachine v B).runFrom w s₁ n = s₂ ∧
    ∀ t ≤ n, RegsBounded (logMaxArity v) w.length ((logMachine v B).runFrom w s₁ t).2

/-- Internal helper `Reaches.refl` for the logspace evaluator. -/
theorem Reaches.refl {L : Language.{0, 0}} {v : Vocabulary L} {B : Type*} [L.Structure B]
    {w : List Bool} {s : LogState v} (hb : RegsBounded (logMaxArity v) w.length s.2) :
    Reaches v B w s s :=
  ⟨0, rfl, fun t ht => by rw [Nat.eq_zero_of_le_zero ht]; exact hb⟩

/-- Internal helper `Reaches.step` for the logspace evaluator. -/
theorem Reaches.step {L : Language.{0, 0}} {v : Vocabulary L} {B : Type*} [L.Structure B]
    {w : List Bool} {s₁ s₂ : LogState v}
    (hb₁ : RegsBounded (logMaxArity v) w.length s₁.2)
    (hstep : (logMachine v B).step w s₁ = s₂)
    (hb₂ : RegsBounded (logMaxArity v) w.length s₂.2) :
    Reaches v B w s₁ s₂ :=
  ⟨1, by simpa [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero] using hstep, fun t ht => by
    cases t with
    | zero => exact hb₁
    | succ t =>
      have : t = 0 := by omega
      subst this; simpa [QueryMachine.runFrom_succ, QueryMachine.runFrom_zero, hstep] using hb₂⟩

/-- Internal helper `Reaches.trans` for the logspace evaluator. -/
theorem Reaches.trans {L : Language.{0, 0}} {v : Vocabulary L} {B : Type*} [L.Structure B]
    {w : List Bool} {s₁ s₂ s₃ : LogState v}
    (h₁ : Reaches v B w s₁ s₂) (h₂ : Reaches v B w s₂ s₃) :
    Reaches v B w s₁ s₃ := by
  obtain ⟨n₁, hn₁, hb₁⟩ := h₁
  obtain ⟨n₂, hn₂, hb₂⟩ := h₂
  refine ⟨n₁ + n₂, ?_, fun t ht => ?_⟩
  · rw [QueryMachine.runFrom_add, hn₁, hn₂]
  · by_cases hle : t ≤ n₁
    · exact hb₁ t hle
    · have ht' : t = n₁ + (t - n₁) := by omega
      rw [ht', QueryMachine.runFrom_add, hn₁]
      exact hb₂ (t - n₁) (by omega)

/-- Subroutine 1: `skipTok` advances `q` from `tokOff ts k` to `tokOff ts (k + 1)` and jumps
according to `ret`. -/
theorem reaches_skipTok {L : Language.{0, 0}} (v : Vocabulary L) (B : Type*) [L.Structure B]
    {ts : List PEFToken} {k : ℕ} (hk : k < ts.length)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ)
    (hb : RegsBounded (logMaxArity v) (encList encPEFToken ts).length
      (mkRegs cur p (tokOff ts k) need best argPos cmpA cmpB bindPos))
    (hret : ret = .toDfsDown ∨ ret = .toParNext ∨ ret = .toDfsUpFirst ∨ ret = .toAncNext) :
    let w := encList encPEFToken ts
    let q' := tokOff ts (k + 1)
    let target : LogState v :=
      match ret with
      | .toDfsDown =>
        ((.dfsDown0, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs q' p q' need best argPos cmpA cmpB bindPos)
      | .toParNext =>
        ((.parLoop, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur q' q' need best argPos cmpA cmpB bindPos)
      | .toDfsUpFirst =>
        ((.dfsUpFirst, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p q' need best argPos cmpA cmpB bindPos)
      | .toAncNext =>
        ((.ancLoop, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur q' q' need best argPos cmpA cmpB bindPos)
      | _ => ((.done, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p (tokOff ts k) need best argPos cmpA cmpB bindPos)
    Reaches v B w
      ((.skipTok, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p (tokOff ts k) need best argPos cmpA cmpB bindPos)
      target := by
  intro w q' target
  set u := encPEFToken (ts[k]'hk)
  have hq'le : q' ≤ w.length := tokOff_le_len ts (k + 1)
  have hq'eq : tokOff ts k + 2 * u.length + 1 = q' := by
    dsimp only [q', u]; rw [tokOff_succ hk, tokLen_eq]; omega
  have hloop : ∀ (rem j : ℕ), j + rem = u.length →
      Reaches v B w
        ((.skipTok, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p (tokOff ts k + 2 * j) need best argPos cmpA cmpB bindPos)
        ((.skipTok, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p (tokOff ts k + 2 * u.length) need best argPos cmpA cmpB bindPos) := by
    intro rem
    induction rem with
    | zero =>
      intro j hj
      have hju : j = u.length := by omega
      subst hju
      exact Reaches.refl ⟨hb.1, hb.2.1, by rw [rQ_mkRegs]; omega, hb.2.2.2⟩
    | succ rem ih =>
      intro j hj
      have hjlt : j < u.length := by omega
      have hbit : w[tokOff ts k + 2 * j]? = some true := by
        rw [getElem?_at_tokOff hk (by rw [tokLen_eq]; dsimp only [u] at hjlt; omega)]
        exact frame_getElem?_even hjlt
      have hst : (logMachine v B).step w
          ((.skipTok, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
            mkRegs cur p (tokOff ts k + 2 * j) need best argPos cmpA cmpB bindPos) =
          ((.skipTok, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
            mkRegs cur p (tokOff ts k + 2 * (j + 1)) need best argPos cmpA cmpB bindPos) := by
        rw [logMachine_step_skipTok, hbit]
        simp only [beq_self_eq_true, ↓reduceIte,
          show tokOff ts k + 2 * j + 2 = tokOff ts k + 2 * (j + 1) by omega]
      exact (Reaches.step ⟨hb.1, hb.2.1, by rw [rQ_mkRegs]; omega, hb.2.2.2⟩ hst
        ⟨hb.1, hb.2.1, by rw [rQ_mkRegs]; omega, hb.2.2.2⟩).trans (ih (j + 1) (by omega))
  have h1 := hloop u.length 0 (Nat.zero_add _)
  simp only [Nat.mul_zero, Nat.add_zero] at h1
  have hendBit : w[tokOff ts k + 2 * u.length]? = some false := by
    rw [getElem?_at_tokOff hk (by rw [tokLen_eq]; dsimp only [u]; omega)]
    exact frame_getElem?_end u
  have hfinal : Reaches v B w
      ((.skipTok, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p (tokOff ts k + 2 * u.length) need best argPos cmpA cmpB bindPos)
      target := by
    rcases hret with rfl | rfl | rfl | rfl <;>
    · refine Reaches.step ⟨hb.1, hb.2.1, by rw [rQ_mkRegs]; omega, hb.2.2.2⟩ ?_ ?_
      · rw [logMachine_step_skipTok, hendBit]
        simp [target, hq'eq]
      · refine ⟨?_, ?_, ?_, hb.2.2.2⟩ <;>
          simp only [target, rCur_mkRegs, rP_mkRegs, rQ_mkRegs] <;>
          first | exact hb.1 | exact hb.2.1 | omega
  exact h1.trans hfinal

/-- Subroutine 2: `subSkip` advances `q` from `tokOff ts k` to `tokOff ts (k + 1)` and returns to
`subCheck` preserving `ret`. -/
theorem reaches_subSkip {L : Language.{0, 0}} (v : Vocabulary L) (B : Type*) [L.Structure B]
    {ts : List PEFToken} {k : ℕ} (hk : k < ts.length)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ)
    (hb : RegsBounded (logMaxArity v) (encList encPEFToken ts).length
      (mkRegs cur p (tokOff ts k) need best argPos cmpA cmpB bindPos)) :
    Reaches v B (encList encPEFToken ts)
      ((.subSkip, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p (tokOff ts k) need best argPos cmpA cmpB bindPos)
      ((.subCheck, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p (tokOff ts (k + 1)) need best argPos cmpA cmpB bindPos) := by
  set w := encList encPEFToken ts
  set u := encPEFToken (ts[k]'hk)
  have hq'le : tokOff ts (k + 1) ≤ w.length := tokOff_le_len ts (k + 1)
  have hq'eq : tokOff ts k + 2 * u.length + 1 = tokOff ts (k + 1) := by
    dsimp only [u]; rw [tokOff_succ hk, tokLen_eq]; omega
  have hloop : ∀ (rem j : ℕ), j + rem = u.length →
      Reaches v B w
        ((.subSkip, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p (tokOff ts k + 2 * j) need best argPos cmpA cmpB bindPos)
        ((.subSkip, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p (tokOff ts k + 2 * u.length) need best argPos cmpA cmpB bindPos) := by
    intro rem
    induction rem with
    | zero =>
      intro j hj
      have hju : j = u.length := by omega
      subst hju
      exact Reaches.refl ⟨hb.1, hb.2.1, by rw [rQ_mkRegs]; omega, hb.2.2.2⟩
    | succ rem ih =>
      intro j hj
      have hjlt : j < u.length := by omega
      have hbit : w[tokOff ts k + 2 * j]? = some true := by
        rw [getElem?_at_tokOff hk (by rw [tokLen_eq]; dsimp only [u] at hjlt; omega)]
        exact frame_getElem?_even hjlt
      have hst : (logMachine v B).step w
          ((.subSkip, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
            mkRegs cur p (tokOff ts k + 2 * j) need best argPos cmpA cmpB bindPos) =
          ((.subSkip, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
            mkRegs cur p (tokOff ts k + 2 * (j + 1)) need best argPos cmpA cmpB bindPos) := by
        rw [logMachine_step_subSkip, hbit]
        simp only [beq_self_eq_true, ↓reduceIte,
          show tokOff ts k + 2 * j + 2 = tokOff ts k + 2 * (j + 1) by omega]
      exact (Reaches.step ⟨hb.1, hb.2.1, by rw [rQ_mkRegs]; omega, hb.2.2.2⟩ hst
        ⟨hb.1, hb.2.1, by rw [rQ_mkRegs]; omega, hb.2.2.2⟩).trans (ih (j + 1) (by omega))
  have h1 := hloop u.length 0 (Nat.zero_add _)
  simp only [Nat.mul_zero, Nat.add_zero] at h1
  have hendBit : w[tokOff ts k + 2 * u.length]? = some false := by
    rw [getElem?_at_tokOff hk (by rw [tokLen_eq]; dsimp only [u]; omega)]
    exact frame_getElem?_end u
  refine h1.trans (Reaches.step ⟨hb.1, hb.2.1, by rw [rQ_mkRegs]; omega, hb.2.2.2⟩ ?_
    ⟨hb.1, hb.2.1, by rw [rQ_mkRegs]; omega, hb.2.2.2⟩)
  rw [logMachine_step_subSkip, hendBit]
  simp [hq'eq]

private theorem reaches_subCheck_head {L : Language.{0, 0}} (v : Vocabulary L) (B : Type*)
    [L.Structure B] {w : List Bool} {k0 b0' b1' : Bool} {need' : ℕ}
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p q d best argPos cmpA cmpB : ℕ) (bindPos : List ℕ)
    (hb : RegsBounded (logMaxArity v) w.length
      (mkRegs cur p q (d + 1) best argPos cmpA cmpB bindPos))
    (hb2 : RegsBounded (logMaxArity v) w.length
      (mkRegs cur p q need' best argPos cmpA cmpB bindPos))
    (h0 : w[q + 3]? = some b0') (h1 : w[q + 7]? = some b1') (_h2 : w[q + 11]? = some k0)
    (hneed : need' = if b0' then (if b1' then d + 1 else d + 2) else d) :
    Reaches v B w
      ((.subCheck, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q (d + 1) best argPos cmpA cmpB bindPos)
      ((.subSkip, ret, val, b0', b1', bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need' best argPos cmpA cmpB bindPos) := by
  have s1 : Reaches v B w
      ((.subCheck, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q (d + 1) best argPos cmpA cmpB bindPos)
      ((.subKind0, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q (d + 1) best argPos cmpA cmpB bindPos) :=
    Reaches.step hb (by
      rw [logMachine_step_subCheck]
      simp) hb
  have s2 : Reaches v B w
      ((.subKind0, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q (d + 1) best argPos cmpA cmpB bindPos)
      ((.subKind1, ret, val, b0', b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q (d + 1) best argPos cmpA cmpB bindPos) :=
    Reaches.step hb (by
      rw [logMachine_step_subKind0, h0]
      simp) hb
  have s3 : Reaches v B w
      ((.subKind1, ret, val, b0', b1, bk, ck, ri, pw, ai, bks),
        mkRegs cur p q (d + 1) best argPos cmpA cmpB bindPos)
      ((.subKind2, ret, val, b0', b1', bk, ck, ri, pw, ai, bks),
        mkRegs cur p q (d + 1) best argPos cmpA cmpB bindPos) :=
    Reaches.step hb (by
      rw [logMachine_step_subKind1, h1]
      simp) hb
  have s4 : Reaches v B w
      ((.subKind2, ret, val, b0', b1', bk, ck, ri, pw, ai, bks),
        mkRegs cur p q (d + 1) best argPos cmpA cmpB bindPos)
      ((.subSkip, ret, val, b0', b1', bk, ck, ri, pw, ai, bks),
        mkRegs cur p q need' best argPos cmpA cmpB bindPos) :=
    Reaches.step hb (by
      rw [logMachine_step_subKind2]
      cases b0' <;> cases b1' <;> simp [hneed]) hb2
  exact ((s1.trans s2).trans s3).trans s4

private theorem pefformula_size_pos {L : Language.{0, 0}} (φ : PEFFormula L) : 1 ≤ φ.size := by
  cases φ <;> simp <;> omega

/-- Subroutine 3: `subCheck` skips a complete subformula `φ` at token index `pre.length`,
decrementing `need` by 1 and advancing `q` to `tokOff ts (pre.length + φ.size)`. -/
theorem reaches_subCheck_formula {L : Language.{0, 0}} (v : Vocabulary L)
    (B : Type*) [L.Structure B] :
    ∀ (φ : PEFFormula L) (pre post : List PEFToken)
      (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
      (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
      (cur p d best argPos cmpA cmpB : ℕ) (bindPos : List ℕ),
      let ts := pre ++ φ.tokens v ++ post
      d + φ.size ≤ ts.length →
      RegsBounded (logMaxArity v) (encList encPEFToken ts).length
        (mkRegs cur p (tokOff ts pre.length) (d + 1) best argPos cmpA cmpB bindPos) →
      ∃ b0' b1', Reaches v B (encList encPEFToken ts)
        ((.subCheck, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur p (tokOff ts pre.length) (d + 1) best argPos cmpA cmpB bindPos)
        ((.subCheck, ret, val, b0', b1', bk, ck, ri, pw, ai, bks),
          mkRegs cur p (tokOff ts (pre.length + φ.size)) d best argPos cmpA cmpB bindPos) := by
  intro φ
  induction φ with
  | rel r args =>
    intro pre post ret val b0 b1 bk ck ri pw ai bks cur p d best argPos cmpA cmpB bindPos ts hd hb
    have hk : pre.length < ts.length := by simp [ts]
    have htok : ts[pre.length]'hk = (.rel, v.index ⟨_, r⟩, List.ofFn args) := by
      simp [ts]
    have hkb := read_kind_bits hk
    simp only [htok, kindBits_rel, List.getElem_cons_zero, List.getElem_cons_succ] at hkb
    have hbdD : RegsBounded (logMaxArity v) (encList encPEFToken ts).length
        (mkRegs cur p (tokOff ts pre.length) d best argPos cmpA cmpB bindPos) :=
      ⟨hb.1, hb.2.1, hb.2.2.1, by have := hb.2.2.2.1; rw [rNeed_mkRegs] at this ⊢; omega,
        hb.2.2.2.2⟩
    have s1234 := reaches_subCheck_head v B ret val b0 b1 bk ck ri pw ai bks cur p
      (tokOff ts pre.length) d best argPos cmpA cmpB bindPos hb hbdD hkb.1 hkb.2.1 hkb.2.2 rfl
    have s5 := reaches_subSkip v B hk ret val false false bk ck ri pw ai bks cur p d best argPos
      cmpA cmpB bindPos hbdD
    exact ⟨false, false, s1234.trans s5⟩
  | and φ₁ φ₂ ih₁ ih₂ =>
    intro pre post ret val b0 b1 bk ck ri pw ai bks cur p d best argPos cmpA cmpB bindPos ts hd hb
    have hk : pre.length < ts.length := by simp [ts]
    have htok : ts[pre.length]'hk = (.and, 0, []) := by simp [ts]
    have hkb := read_kind_bits hk
    simp only [htok, kindBits_and, List.getElem_cons_zero, List.getElem_cons_succ] at hkb
    have hlenW : ts.length ≤ (encList encPEFToken ts).length := by
      rw [length_encList_tokens]
      have haux : ∀ l : List PEFToken, l.length ≤ (l.map tokLen).sum := by
        intro l; induction l with
        | nil => simp
        | cons t l ih => have := tokLen_ge_15 t; simp; omega
      exact haux ts
    have hbd2 : RegsBounded (logMaxArity v) (encList encPEFToken ts).length
        (mkRegs cur p (tokOff ts pre.length) (d + 2) best argPos cmpA cmpB bindPos) :=
      ⟨hb.1, hb.2.1, hb.2.2.1,
        by have := pefformula_size_pos φ₁; have := pefformula_size_pos φ₂
           simp at hd; rw [rNeed_mkRegs]; omega,
        hb.2.2.2.2⟩
    have s1234 := reaches_subCheck_head v B ret val b0 b1 bk ck ri pw ai bks cur p
      (tokOff ts pre.length) d best argPos cmpA cmpB bindPos hb hbd2 hkb.1 hkb.2.1 hkb.2.2 rfl
    have s5 := reaches_subSkip v B hk ret val true false bk ck ri pw ai bks cur p (d + 2) best
      argPos cmpA cmpB bindPos hbd2
    let pre₁ := pre ++ [(.and, 0, [])]
    let post₁ := φ₂.tokens v ++ post
    have hts₁ : pre₁ ++ φ₁.tokens v ++ post₁ = ts := by
      simp [ts, pre₁, post₁, List.append_assoc]
    have hpre₁Len : pre₁.length = pre.length + 1 := by simp [pre₁]
    have hbdNext : RegsBounded (logMaxArity v) (encList encPEFToken ts).length
        (mkRegs cur p (tokOff ts pre₁.length) (d + 2) best argPos cmpA cmpB bindPos) := by
      rw [hpre₁Len]
      exact ⟨hb.1, hb.2.1, by have := tokOff_le_len ts (pre.length + 1); rw [rQ_mkRegs]; omega,
        hbd2.2.2.2⟩
    obtain ⟨b0a, b1a, hsub₁⟩ := ih₁ pre₁ post₁ ret val true false bk ck ri pw ai bks cur p (d + 1)
      best argPos cmpA cmpB bindPos
      (by rw [hts₁]; have := pefformula_size_pos φ₂; simp at hd; omega)
      (by rw [hts₁]; exact hbdNext)
    simp only [hts₁, hpre₁Len] at hsub₁
    let pre₂ := pre₁ ++ φ₁.tokens v
    have hts₂ : pre₂ ++ φ₂.tokens v ++ post = ts := by
      simp [ts, pre₂, pre₁, List.append_assoc]
    have hpre₂Len : pre₂.length = pre.length + 1 + φ₁.size := by
      simp [pre₂, pre₁, PEFFormula.length_tokens]; omega
    have hbdMid : RegsBounded (logMaxArity v) (encList encPEFToken ts).length
        (mkRegs cur p (tokOff ts pre₂.length) (d + 1) best argPos cmpA cmpB bindPos) := by
      rw [hpre₂Len]
      refine ⟨hb.1, hb.2.1, ?_, hb.2.2.2⟩
      have := tokOff_le_len ts (pre.length + 1 + φ₁.size); rw [rQ_mkRegs]; omega
    obtain ⟨b0b, b1b, hsub₂⟩ := ih₂ pre₂ post ret val b0a b1a bk ck ri pw ai bks cur p d best
      argPos cmpA cmpB bindPos
      (by rw [hts₂]; have := pefformula_size_pos φ₁; simp at hd; omega)
      (by simpa [hts₂] using hbdMid)
    simp only [hts₂, hpre₂Len] at hsub₂
    refine ⟨b0b, b1b, ?_⟩
    have hsz : pre.length + (φ₁.and φ₂).size = pre.length + 1 + φ₁.size + φ₂.size := by
      simp; omega
    rw [hsz]
    exact ((s1234.trans s5).trans hsub₁).trans hsub₂
  | or φ₁ φ₂ ih₁ ih₂ =>
    intro pre post ret val b0 b1 bk ck ri pw ai bks cur p d best argPos cmpA cmpB bindPos ts hd hb
    have hk : pre.length < ts.length := by simp [ts]
    have htok : ts[pre.length]'hk = (.or, 0, []) := by simp [ts]
    have hkb := read_kind_bits hk
    simp only [htok, kindBits_or, List.getElem_cons_zero, List.getElem_cons_succ] at hkb
    have hlenW : ts.length ≤ (encList encPEFToken ts).length := by
      rw [length_encList_tokens]
      have haux : ∀ l : List PEFToken, l.length ≤ (l.map tokLen).sum := by
        intro l; induction l with
        | nil => simp
        | cons t l ih => have := tokLen_ge_15 t; simp; omega
      exact haux ts
    have hbd2 : RegsBounded (logMaxArity v) (encList encPEFToken ts).length
        (mkRegs cur p (tokOff ts pre.length) (d + 2) best argPos cmpA cmpB bindPos) :=
      ⟨hb.1, hb.2.1, hb.2.2.1,
        by have := pefformula_size_pos φ₁; have := pefformula_size_pos φ₂
           simp at hd; rw [rNeed_mkRegs]; omega,
        hb.2.2.2.2⟩
    have s1234 := reaches_subCheck_head v B ret val b0 b1 bk ck ri pw ai bks cur p
      (tokOff ts pre.length) d best argPos cmpA cmpB bindPos hb hbd2 hkb.1 hkb.2.1 hkb.2.2 rfl
    have s5 := reaches_subSkip v B hk ret val true false bk ck ri pw ai bks cur p (d + 2) best
      argPos cmpA cmpB bindPos hbd2
    let pre₁ := pre ++ [(.or, 0, [])]
    let post₁ := φ₂.tokens v ++ post
    have hts₁ : pre₁ ++ φ₁.tokens v ++ post₁ = ts := by
      simp [ts, pre₁, post₁, List.append_assoc]
    have hpre₁Len : pre₁.length = pre.length + 1 := by simp [pre₁]
    have hbdNext : RegsBounded (logMaxArity v) (encList encPEFToken ts).length
        (mkRegs cur p (tokOff ts pre₁.length) (d + 2) best argPos cmpA cmpB bindPos) := by
      rw [hpre₁Len]
      exact ⟨hb.1, hb.2.1, by have := tokOff_le_len ts (pre.length + 1); rw [rQ_mkRegs]; omega,
        hbd2.2.2.2⟩
    obtain ⟨b0a, b1a, hsub₁⟩ := ih₁ pre₁ post₁ ret val true false bk ck ri pw ai bks cur p (d + 1)
      best argPos cmpA cmpB bindPos
      (by rw [hts₁]; have := pefformula_size_pos φ₂; simp at hd; omega)
      (by rw [hts₁]; exact hbdNext)
    simp only [hts₁, hpre₁Len] at hsub₁
    let pre₂ := pre₁ ++ φ₁.tokens v
    have hts₂ : pre₂ ++ φ₂.tokens v ++ post = ts := by
      simp [ts, pre₂, pre₁, List.append_assoc]
    have hpre₂Len : pre₂.length = pre.length + 1 + φ₁.size := by
      simp [pre₂, pre₁, PEFFormula.length_tokens]; omega
    have hbdMid : RegsBounded (logMaxArity v) (encList encPEFToken ts).length
        (mkRegs cur p (tokOff ts pre₂.length) (d + 1) best argPos cmpA cmpB bindPos) := by
      rw [hpre₂Len]
      refine ⟨hb.1, hb.2.1, ?_, hb.2.2.2⟩
      have := tokOff_le_len ts (pre.length + 1 + φ₁.size); rw [rQ_mkRegs]; omega
    obtain ⟨b0b, b1b, hsub₂⟩ := ih₂ pre₂ post ret val b0a b1a bk ck ri pw ai bks cur p d best
      argPos cmpA cmpB bindPos
      (by rw [hts₂]; have := pefformula_size_pos φ₁; simp at hd; omega)
      (by simpa [hts₂] using hbdMid)
    simp only [hts₂, hpre₂Len] at hsub₂
    refine ⟨b0b, b1b, ?_⟩
    have hsz : pre.length + (φ₁.or φ₂).size = pre.length + 1 + φ₁.size + φ₂.size := by
      simp; omega
    rw [hsz]
    exact ((s1234.trans s5).trans hsub₁).trans hsub₂
  | all x φ ih =>
    intro pre post ret val b0 b1 bk ck ri pw ai bks cur p d best argPos cmpA cmpB bindPos ts hd hb
    have hk : pre.length < ts.length := by simp [ts]
    have htok : ts[pre.length]'hk = (.all, x, []) := by simp [ts]
    have hkb := read_kind_bits hk
    simp only [htok, kindBits_all, List.getElem_cons_zero, List.getElem_cons_succ] at hkb
    have s1234 := reaches_subCheck_head v B ret val b0 b1 bk ck ri pw ai bks cur p
      (tokOff ts pre.length) d best argPos cmpA cmpB bindPos hb hb hkb.1 hkb.2.1 hkb.2.2 rfl
    have s5 := reaches_subSkip v B hk ret val true true bk ck ri pw ai bks cur p (d + 1) best
      argPos cmpA cmpB bindPos hb
    let pre₁ := pre ++ [(.all, x, [])]
    have hts₁ : pre₁ ++ φ.tokens v ++ post = ts := by
      simp [ts, pre₁, List.append_assoc]
    have hpre₁Len : pre₁.length = pre.length + 1 := by simp [pre₁]
    have hbdNext : RegsBounded (logMaxArity v) (encList encPEFToken ts).length
        (mkRegs cur p (tokOff ts pre₁.length) (d + 1) best argPos cmpA cmpB bindPos) := by
      rw [hpre₁Len]
      exact ⟨hb.1, hb.2.1, by have := tokOff_le_len ts (pre.length + 1); rw [rQ_mkRegs]; omega,
        hb.2.2.2⟩
    obtain ⟨b0a, b1a, hsub⟩ := ih pre₁ post ret val true true bk ck ri pw ai bks cur p d best
      argPos cmpA cmpB bindPos (by rw [hts₁]; simp at hd; omega)
      (by simpa [hts₁] using hbdNext)
    simp only [hts₁, hpre₁Len] at hsub
    refine ⟨b0a, b1a, ?_⟩
    have hsz : pre.length + (φ.all x).size = pre.length + 1 + φ.size := by
      simp; omega
    rw [hsz]
    exact (s1234.trans s5).trans hsub
  | ex x φ ih =>
    intro pre post ret val b0 b1 bk ck ri pw ai bks cur p d best argPos cmpA cmpB bindPos ts hd hb
    have hk : pre.length < ts.length := by simp [ts]
    have htok : ts[pre.length]'hk = (.ex, x, []) := by simp [ts]
    have hkb := read_kind_bits hk
    simp only [htok, kindBits_ex, List.getElem_cons_zero, List.getElem_cons_succ] at hkb
    have s1234 := reaches_subCheck_head v B ret val b0 b1 bk ck ri pw ai bks cur p
      (tokOff ts pre.length) d best argPos cmpA cmpB bindPos hb hb hkb.1 hkb.2.1 hkb.2.2 rfl
    have s5 := reaches_subSkip v B hk ret val true true bk ck ri pw ai bks cur p (d + 1) best
      argPos cmpA cmpB bindPos hb
    let pre₁ := pre ++ [(.ex, x, [])]
    have hts₁ : pre₁ ++ φ.tokens v ++ post = ts := by
      simp [ts, pre₁, List.append_assoc]
    have hpre₁Len : pre₁.length = pre.length + 1 := by simp [pre₁]
    have hbdNext : RegsBounded (logMaxArity v) (encList encPEFToken ts).length
        (mkRegs cur p (tokOff ts pre₁.length) (d + 1) best argPos cmpA cmpB bindPos) := by
      rw [hpre₁Len]
      exact ⟨hb.1, hb.2.1, by have := tokOff_le_len ts (pre.length + 1); rw [rQ_mkRegs]; omega,
        hb.2.2.2⟩
    obtain ⟨b0a, b1a, hsub⟩ := ih pre₁ post ret val true true bk ck ri pw ai bks cur p d best
      argPos cmpA cmpB bindPos (by rw [hts₁]; simp at hd; omega)
      (by simpa [hts₁] using hbdNext)
    simp only [hts₁, hpre₁Len] at hsub
    refine ⟨b0a, b1a, ?_⟩
    have hsz : pre.length + (φ.ex x).size = pre.length + 1 + φ.size := by
      simp; omega
    rw [hsz]
    exact (s1234.trans s5).trans hsub

/-- Subroutine 4: `relIdxMark` decodes `idx < v.count` from token `k`'s payload and initializes
`argPos = argOff ts k 0`, `argIdx = 0`, `bindPos = replicate K 0`, `bindKind = fun _ => false`. -/
theorem reaches_relIdx {L : Language.{0, 0}} (v : Vocabulary L) (B : Type*) [L.Structure B]
    {ts : List PEFToken} {k : ℕ} (hk : k < ts.length) {idx : Fin v.count}
    {args : List ℕ} (htok : ts[k]'hk = (.rel, idx.1, args))
    (ret : LogRet) (val b0 b1 bk ck : Bool)
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur p need best argPos cmpA cmpB : ℕ) (bindPos : List ℕ)
    (hb : RegsBounded (logMaxArity v) (encList encPEFToken ts).length
      (mkRegs cur p (tokOff ts k + 15) need best argPos cmpA cmpB bindPos)) :
    ∃ pw' : Fin (v.count + 2), Reaches v B (encList encPEFToken ts)
      ((.relIdxMark, ret, val, b0, b1, bk, ck, ⟨0, Nat.zero_lt_succ _⟩,
          ⟨min 1 (v.count + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, ai, bks),
        mkRegs cur p (tokOff ts k + 15) need best argPos cmpA cmpB bindPos)
      ((.argInit, ret, val, b0, b1, bk, ck, ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw',
          ⟨0, Nat.zero_lt_succ _⟩, fun _ => false),
        mkRegs cur p (argOff ts k 0) need best (argOff ts k 0) cmpA cmpB
          (List.replicate (logMaxArity v) 0)) := by
  set w := encList encPEFToken ts
  have hsplit := encPEFToken_pay_split (ts[k]'hk)
  rw [htok] at hsplit
  have hklen : (frame (kindBits PEFKind.rel)).length = 7 := by rw [length_frame, length_kindBits]
  have hread0 := read_inner_nat hk (by rw [htok]; exact hsplit)
  dsimp only at hread0
  rw [hklen] at hread0
  have hbase : tokOff ts k + 2 * 7 + 1 = tokOff ts k + 15 := by omega
  rw [hbase] at hread0
  have hread :
      (∀ (j : ℕ) (hj : j < (encNat idx.1).length),
        w[tokOff ts k + 15 + 4 * j]? = some true ∧
        w[tokOff ts k + 15 + 4 * j + 2]? = some ((encNat idx.1)[j]'hj)) ∧
      w[tokOff ts k + 15 + 4 * (encNat idx.1).length]? = some false ∧
      tokOff ts k + 15 + 4 * (encNat idx.1).length + 2 ≤ tokOff ts (k + 1) := hread0
  have hmax : tokOff ts k + 15 + 4 * (encNat idx.1).length + 2 ≤ w.length :=
    hread.2.2.trans (tokOff_le_len ts (k + 1))
  let bitsVal : List Bool → ℕ := List.foldr (fun b acc => Nat.bit b acc) 0
  have hbitsVal_bits : ∀ n : ℕ, bitsVal n.bits = n := fun n => by
    induction n using Nat.binaryRec with
    | zero => rfl
    | bit b n ih =>
      by_cases hbn : b = false ∧ n = 0
      · rcases hbn with ⟨rfl, rfl⟩; rfl
      · have hbits : (Nat.bit b n).bits = b :: n.bits := by
          cases b
          · have hn : n ≠ 0 := fun h => hbn ⟨rfl, h⟩
            exact Nat.bits_append_bit n false (fun h => absurd h hn)
          · exact Nat.bits_append_bit n true (fun _ => by decide)
        simp only [bitsVal, hbits, List.foldr_cons]
        exact congrArg (Nat.bit b) ih
  -- Little-endian prefix value of `idx.1.bits`
  have hbits_len : ∀ j < (encNat idx.1).length, 2 ^ j ≤ idx.1 := fun j hj => by
    have hidxpos : 0 < idx.1 := by
      by_contra h0; have : idx.1 = 0 := by omega
      simp [encNat_apply, this] at hj
    have hlen_le : (encNat idx.1).length ≤ Nat.log2 idx.1 + 1 := length_encNat_le_log2 le_rfl
    have hjle : j ≤ Nat.log2 idx.1 := by omega
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) hjle).trans (Nat.log2_self_le (by omega))
  have hval_take : ∀ (n : ℕ) (j : ℕ),
      j ≤ n.bits.length →
      bitsVal (n.bits.take j) ≤ n ∧
      ∀ (hj' : j < n.bits.length), bitsVal (n.bits.take (j + 1)) =
        bitsVal (n.bits.take j) + if n.bits[j]'hj' then 2 ^ j else 0 := by
    intro n
    induction n using Nat.binaryRec with
    | zero =>
      intro j hj
      have hj0 : j = 0 := by simpa using hj
      subst hj0; simp [bitsVal]
    | bit b n ih =>
      intro j hj
      by_cases hbn : b = false ∧ n = 0
      · rcases hbn with ⟨rfl, rfl⟩
        have hj0 : j = 0 := by simpa using hj
        subst hj0; simp [bitsVal]
      · have hbits : (Nat.bit b n).bits = b :: n.bits := by
          cases b
          · have hn : n ≠ 0 := fun h => hbn ⟨rfl, h⟩
            exact Nat.bits_append_bit n false (fun h => absurd h hn)
          · exact Nat.bits_append_bit n true (fun _ => by decide)
        cases j with
        | zero =>
          refine ⟨Nat.zero_le _, fun hlt => ?_⟩
          have hget : (Nat.bit b n).bits[0]'hlt = b := by simp [hbits]
          have htk : (Nat.bit b n).bits.take 1 = [b] := by simp [hbits]
          rw [hget, htk]
          cases b <;> simp [bitsVal, Nat.bit]
        | succ j =>
          rw [hbits] at hj
          have ⟨hle, hstep⟩ := ih j (by simpa using hj)
          have htake : bitsVal ((Nat.bit b n).bits.take (j + 1)) =
              Nat.bit b (bitsVal (n.bits.take j)) := by
            simp [hbits, bitsVal]
          refine ⟨?_, fun hlt => ?_⟩
          · rw [htake]; cases b <;> simp [Nat.bit] <;> omega
          · have hlt' : j < n.bits.length := by simpa [hbits] using hlt
            have hget : (Nat.bit b n).bits[j + 1]'hlt = n.bits[j]'hlt' := by simp [hbits]
            have htake2 : bitsVal ((Nat.bit b n).bits.take (j + 2)) =
                Nat.bit b (bitsVal (n.bits.take (j + 1))) := by
              simp [hbits, bitsVal]
            rw [htake, htake2, hget, hstep hlt']
            have hp : 2 ^ (j + 1) = 2 * 2 ^ j := pow_succ' 2 j
            cases b <;> cases n.bits[j]'hlt' <;> simp [Nat.bit, hp] <;> omega
  have hloop : ∀ (rem j : ℕ) (hjr : j + rem = (encNat idx.1).length),
      let acc := bitsVal (idx.1.bits.take j)
      let pwVal := min (2 ^ j) (v.count + 1)
      ∃ pw' : Fin (v.count + 2), Reaches v B w
        ((.relIdxMark, ret, val, b0, b1, bk, ck,
            ⟨acc, Nat.lt_succ_of_le ((hval_take idx.1 j (by rw [← encNat_apply]; omega)).1.trans
              (Nat.le_of_lt idx.2))⟩,
            ⟨pwVal, Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, ai, bks),
          mkRegs cur p (tokOff ts k + 15 + 4 * j) need best argPos cmpA cmpB bindPos)
        ((.relIdxMark, ret, val, b0, b1, bk, ck,
            ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩, pw', ai, bks),
          mkRegs cur p (tokOff ts k + 15 + 4 * (encNat idx.1).length)
            need best argPos cmpA cmpB bindPos) := by
    intro rem
    induction rem with
    | zero =>
      intro j hj
      have hju : j = (encNat idx.1).length := by omega
      subst hju
      refine ⟨⟨min (2 ^ (encNat idx.1).length) (v.count + 1),
        Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, ?_⟩
      have hacc : bitsVal (idx.1.bits.take (encNat idx.1).length) = idx.1 := by
        rw [encNat_apply, List.take_length, hbitsVal_bits]
      simpa only [hacc] using Reaches.refl (v := v) (B := B) (w := w)
        ⟨hb.1, hb.2.1, by rw [rQ_mkRegs]; omega, hb.2.2.2⟩
    | succ rem ih =>
      intro j hj
      have hjlt : j < (encNat idx.1).length := by omega
      have hrb := hread.1 j hjlt
      have hpow_le : 2 ^ j ≤ idx.1 := hbits_len j hjlt
      have hpw_eq : min (2 ^ j) (v.count + 1) = 2 ^ j := Nat.min_eq_left (by omega)
      have hbit_eq : (encNat idx.1)[j]'hjlt = idx.1.bits[j]'(by rw [← encNat_apply]; exact hjlt) :=
        rfl
      have hacc_next : min (bitsVal (idx.1.bits.take j) +
          if (encNat idx.1)[j]'hjlt then min (2 ^ j) (v.count + 1) else 0) v.count =
          bitsVal (idx.1.bits.take (j + 1)) := by
        rw [hpw_eq, hbit_eq, ← (hval_take idx.1 j (by rw [← encNat_apply]; omega)).2
          (by rw [← encNat_apply]; exact hjlt)]
        exact Nat.min_eq_left
          ((hval_take idx.1 (j + 1) (by rw [← encNat_apply]; omega)).1.trans (Nat.le_of_lt idx.2))
      have hpw_next : min (2 * min (2 ^ j) (v.count + 1)) (v.count + 1) =
          min (2 ^ (j + 1)) (v.count + 1) := by
        rw [hpw_eq, pow_succ']
      have hbd1 : RegsBounded (logMaxArity v) w.length
          (mkRegs cur p (tokOff ts k + 15 + 4 * j) need best argPos cmpA cmpB bindPos) :=
        ⟨hb.1, hb.2.1, by rw [rQ_mkRegs]; omega, hb.2.2.2⟩
      have hbd2 : RegsBounded (logMaxArity v) w.length
          (mkRegs cur p (tokOff ts k + 15 + 4 * (j + 1)) need best argPos cmpA cmpB bindPos) :=
        ⟨hb.1, hb.2.1, by rw [rQ_mkRegs]; omega, hb.2.2.2⟩
      have s1 : Reaches v B w
          ((.relIdxMark, ret, val, b0, b1, bk, ck,
              ⟨bitsVal (idx.1.bits.take j),
                Nat.lt_succ_of_le ((hval_take idx.1 j (by rw [← encNat_apply]; omega)).1.trans
                  (Nat.le_of_lt idx.2))⟩,
              ⟨min (2 ^ j) (v.count + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, ai, bks),
            mkRegs cur p (tokOff ts k + 15 + 4 * j) need best argPos cmpA cmpB bindPos)
          ((.relIdxBit, ret, val, b0, b1, bk, ck,
              ⟨bitsVal (idx.1.bits.take j),
                Nat.lt_succ_of_le ((hval_take idx.1 j (by rw [← encNat_apply]; omega)).1.trans
                  (Nat.le_of_lt idx.2))⟩,
              ⟨min (2 ^ j) (v.count + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, ai, bks),
            mkRegs cur p (tokOff ts k + 15 + 4 * j) need best argPos cmpA cmpB bindPos) :=
        Reaches.step hbd1 (by
          rw [logMachine_step_relIdxMark, hrb.1]
          simp) hbd1
      have s2 : Reaches v B w
          ((.relIdxBit, ret, val, b0, b1, bk, ck,
              ⟨bitsVal (idx.1.bits.take j),
                Nat.lt_succ_of_le ((hval_take idx.1 j (by rw [← encNat_apply]; omega)).1.trans
                  (Nat.le_of_lt idx.2))⟩,
              ⟨min (2 ^ j) (v.count + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩, ai, bks),
            mkRegs cur p (tokOff ts k + 15 + 4 * j) need best argPos cmpA cmpB bindPos)
          ((.relIdxMark, ret, val, b0, b1, bk, ck,
              ⟨bitsVal (idx.1.bits.take (j + 1)),
                Nat.lt_succ_of_le ((hval_take idx.1 (j + 1) (by rw [← encNat_apply]; omega)).1.trans
                  (Nat.le_of_lt idx.2))⟩,
              ⟨min (2 ^ (j + 1)) (v.count + 1), Nat.lt_succ_of_le (Nat.min_le_right _ _)⟩,
              ai, bks),
            mkRegs cur p (tokOff ts k + 15 + 4 * (j + 1)) need best argPos cmpA cmpB bindPos) := by
        refine Reaches.step hbd1 ?_ hbd2
        rw [logMachine_step_relIdxBit, hrb.2]
        have hacc_next' : min (bitsVal (idx.1.bits.take j) +
            if idx.1.bits[j]'(by rw [← encNat_apply]; exact hjlt) then
              min (2 ^ j) (v.count + 1)
            else 0) v.count = bitsVal (idx.1.bits.take (j + 1)) := by
          simpa only [hbit_eq] using hacc_next
        simp [hacc_next', hpw_next,
          show tokOff ts k + 15 + 4 * j + 4 = tokOff ts k + 15 + 4 * (j + 1) by omega]
      obtain ⟨pw', hrest⟩ := ih (j + 1) (by omega)
      exact ⟨pw', (s1.trans s2).trans hrest⟩
  obtain ⟨pw', h1⟩ := hloop (encNat idx.1).length 0 (Nat.zero_add _)
  have hbits0 : bitsVal (idx.1.bits.take 0) = 0 := rfl
  simp only [hbits0, pow_zero, Nat.mul_zero, Nat.add_zero] at h1
  have harg0 : tokOff ts k + 15 + 4 * (encNat idx.1).length + 2 = argOff ts k 0 := by
    rw [argOff_zero hk, htok]
  have harg0Le : argOff ts k 0 ≤ w.length := by rw [← harg0]; exact hmax
  have hbdEnd : RegsBounded (logMaxArity v) w.length
      (mkRegs cur p (tokOff ts k + 15 + 4 * (encNat idx.1).length) need best argPos cmpA cmpB
        bindPos) :=
    ⟨hb.1, hb.2.1, by rw [rQ_mkRegs]; omega, hb.2.2.2⟩
  have hbdOut : RegsBounded (logMaxArity v) w.length
      (mkRegs cur p (argOff ts k 0) need best (argOff ts k 0) cmpA cmpB
        (List.replicate (logMaxArity v) 0)) :=
    ⟨hb.1, hb.2.1, by rw [rQ_mkRegs]; omega, hb.2.2.2.1, hb.2.2.2.2.1,
     by rw [rArgPos_mkRegs]; omega, hb.2.2.2.2.2.2.1, hb.2.2.2.2.2.2.2.1,
     by simp, fun x hx => by
       simp only [rBindPos_mkRegs, List.mem_replicate] at hx
       rcases hx with ⟨_, rfl⟩; omega⟩
  refine ⟨pw', h1.trans (Reaches.step hbdEnd ?_ hbdOut)⟩
  have hend : w[tokOff ts k + 15 + 4 * (encNat idx.1).length]? = some false := hread.2.1
  rw [logMachine_step_relIdxMark, hend, harg0]
  simp

/-- Subroutine 5: `cmpMarkA` compares the variable encoded at `tokOff ts j + 15` (`y`) against
argument `i` of token `k` (`argOff ts k i`, encoding `x`), jumping to `.skipTok (.toAncNext)` and
updating `(best, bestKind)` to `(tokOff ts j, ck)` iff `y = x`. -/
theorem reaches_varCmp {L : Language.{0, 0}} (v : Vocabulary L) (B : Type*) [L.Structure B]
    {ts : List PEFToken} {j k i : ℕ} (hj : j < ts.length) (hk : k < ts.length)
    (hi : i < (ts[k]'hk).2.2.length)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (ai : Fin (logMaxArity v + 1)) (bks : Fin (logMaxArity v) → Bool)
    (cur q need best _cmpA _cmpB : ℕ) (bindPos : List ℕ)
    (hb : RegsBounded (logMaxArity v) (encList encPEFToken ts).length
      (mkRegs cur (tokOff ts j) q need best (argOff ts k i) (tokOff ts j + 15) (argOff ts k i)
        bindPos)) :
    let y := (ts[j]'hj).2.1
    let x := (ts[k]'hk).2.2[i]'hi
    ∃ b0' cA cB, cA ≤ (encList encPEFToken ts).length + 20 ∧
      cB ≤ (encList encPEFToken ts).length + 20 ∧
      Reaches v B (encList encPEFToken ts)
        ((.cmpMarkA, ret, val, b0, b1, bk, ck, ri, pw, ai, bks),
          mkRegs cur (tokOff ts j) q need best (argOff ts k i) (tokOff ts j + 15) (argOff ts k i)
            bindPos)
        ((.skipTok, .toAncNext, val, b0', b1, if y = x then ck else bk, ck, ri, pw, ai, bks),
          mkRegs cur (tokOff ts j) (tokOff ts j) need (if y = x then tokOff ts j else best)
            (argOff ts k i) cA cB bindPos) := by
  intro y x
  set w := encList encPEFToken ts
  have hreadA0 := read_inner_nat hj (encPEFToken_pay_split (ts[j]'hj))
  have hreadB0 := read_inner_nat hk (encPEFToken_arg_split (ts[k]'hk) hi)
  dsimp only at hreadA0 hreadB0
  have hklA : (frame (kindBits (ts[j]'hj).1)).length = 7 := by rw [length_frame, length_kindBits]
  have hklB : (frame (kindBits (ts[k]'hk).1)).length = 7 := by rw [length_frame, length_kindBits]
  have hbaseA : tokOff ts j + 2 * (frame (kindBits (ts[j]'hj).1)).length + 1 =
      tokOff ts j + 15 := by rw [hklA]
  have hbaseB : tokOff ts k +
      2 * (frame (kindBits (ts[k]'hk).1) ++ frame (encNat (ts[k]'hk).2.1) ++
        encList encNat ((ts[k]'hk).2.2.take i)).length + 1 = argOff ts k i := by
    have hgd : ts.getD k (.rel, 0, []) = ts[k]'hk := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    simp only [argOff, hgd, List.length_append, hklB]
  rw [hbaseA] at hreadA0
  rw [hbaseB] at hreadB0
  have hreadA :
      (∀ (u : ℕ) (hu : u < (encNat y).length),
        w[tokOff ts j + 15 + 4 * u]? = some true ∧
        w[tokOff ts j + 15 + 4 * u + 2]? = some ((encNat y)[u]'hu)) ∧
      w[tokOff ts j + 15 + 4 * (encNat y).length]? = some false ∧
      tokOff ts j + 15 + 4 * (encNat y).length + 2 ≤ tokOff ts (j + 1) := hreadA0
  have hreadB :
      (∀ (u : ℕ) (hu : u < (encNat x).length),
        w[argOff ts k i + 4 * u]? = some true ∧
        w[argOff ts k i + 4 * u + 2]? = some ((encNat x)[u]'hu)) ∧
      w[argOff ts k i + 4 * (encNat x).length]? = some false ∧
      argOff ts k i + 4 * (encNat x).length + 2 ≤ tokOff ts (k + 1) := hreadB0
  have hmaxA : tokOff ts j + 15 + 4 * (encNat y).length ≤ w.length := by
    have h1 := hreadA.2.2
    have h2 : tokOff ts (j + 1) ≤ w.length := tokOff_le_len ts (j + 1)
    omega
  have hmaxB : argOff ts k i + 4 * (encNat x).length ≤ w.length := by
    have h1 := hreadB.2.2
    have h2 : tokOff ts (k + 1) ≤ w.length := tokOff_le_len ts (k + 1)
    omega
  have hloop : ∀ (rem t : ℕ), t + rem = min (encNat y).length (encNat x).length →
      (∀ u < t, (encNat y)[u]? = (encNat x)[u]?) →
      ∀ b0c, ∃ b0' cA cB, cA ≤ w.length + 20 ∧ cB ≤ w.length + 20 ∧
        Reaches v B w
          ((.cmpMarkA, ret, val, b0c, b1, bk, ck, ri, pw, ai, bks),
            mkRegs cur (tokOff ts j) q need best (argOff ts k i)
              (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos)
          ((.skipTok, .toAncNext, val, b0', b1, if y = x then ck else bk, ck, ri, pw, ai, bks),
            mkRegs cur (tokOff ts j) (tokOff ts j) need (if y = x then tokOff ts j else best)
              (argOff ts k i) cA cB bindPos) := by
    intro rem
    induction rem with
    | zero =>
      intro t ht hpre b0c
      have htEq : t = min (encNat y).length (encNat x).length := by omega
      have hleA : tokOff ts j + 15 + 4 * t ≤ w.length := by omega
      have hleB : argOff ts k i + 4 * t ≤ w.length := by omega
      have hbd : RegsBounded (logMaxArity v) w.length
          (mkRegs cur (tokOff ts j) q need best (argOff ts k i)
            (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos) :=
        ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
         by rw [rCmpA_mkRegs]; omega, by rw [rCmpB_mkRegs]; omega, hb.2.2.2.2.2.2.2.2⟩
      have hbdOut (b' : ℕ) (hb' : b' ≤ w.length + 20) : RegsBounded (logMaxArity v) w.length
          (mkRegs cur (tokOff ts j) (tokOff ts j) need b' (argOff ts k i)
            (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos) :=
        ⟨hb.1, hb.2.1, hb.2.1, hb.2.2.2.1, hb', hb.2.2.2.2.2.1,
         by rw [rCmpA_mkRegs]; omega, by rw [rCmpB_mkRegs]; omega, hb.2.2.2.2.2.2.2.2⟩
      by_cases htA : t < (encNat y).length
      · have htBeq : t = (encNat x).length := by omega
        have hne : y ≠ x := fun heq => by rw [heq] at htA; omega
        have hmA := (hreadA.1 t htA).1
        have hmB : w[argOff ts k i + 4 * t]? = some false := by rw [htBeq]; exact hreadB.2.1
        have s1 : Reaches v B w
            ((.cmpMarkA, ret, val, b0c, b1, bk, ck, ri, pw, ai, bks),
              mkRegs cur (tokOff ts j) q need best (argOff ts k i)
                (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos)
            ((.cmpMarkB, ret, val, true, b1, bk, ck, ri, pw, ai, bks),
              mkRegs cur (tokOff ts j) q need best (argOff ts k i)
                (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos) :=
          Reaches.step hbd (by
            rw [logMachine_step_cmpMarkA, hmA]
            simp) hbd
        have s2 : Reaches v B w
            ((.cmpMarkB, ret, val, true, b1, bk, ck, ri, pw, ai, bks),
              mkRegs cur (tokOff ts j) q need best (argOff ts k i)
                (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos)
            ((.skipTok, .toAncNext, val, true, b1, bk, ck, ri, pw, ai, bks),
              mkRegs cur (tokOff ts j) (tokOff ts j) need best (argOff ts k i)
                (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos) :=
          Reaches.step hbd (by
            rw [logMachine_step_cmpMarkB, hmB]
            simp) (hbdOut best hb.2.2.2.2.1)
        refine ⟨true, tokOff ts j + 15 + 4 * t, argOff ts k i + 4 * t, by omega, by omega, ?_⟩
        simpa only [hne, ↓reduceIte] using s1.trans s2
      · have htAeq : t = (encNat y).length := by omega
        have hmA : w[tokOff ts j + 15 + 4 * t]? = some false := by rw [htAeq]; exact hreadA.2.1
        by_cases htB : t < (encNat x).length
        · have hne : y ≠ x := fun heq => by rw [← heq] at htB; omega
          have hmB := (hreadB.1 t htB).1
          have s1 : Reaches v B w
              ((.cmpMarkA, ret, val, b0c, b1, bk, ck, ri, pw, ai, bks),
                mkRegs cur (tokOff ts j) q need best (argOff ts k i)
                  (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos)
              ((.cmpMarkB, ret, val, false, b1, bk, ck, ri, pw, ai, bks),
                mkRegs cur (tokOff ts j) q need best (argOff ts k i)
                  (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos) :=
            Reaches.step hbd (by
              rw [logMachine_step_cmpMarkA, hmA]
              simp) hbd
          have s2 : Reaches v B w
              ((.cmpMarkB, ret, val, false, b1, bk, ck, ri, pw, ai, bks),
                mkRegs cur (tokOff ts j) q need best (argOff ts k i)
                  (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos)
              ((.skipTok, .toAncNext, val, false, b1, bk, ck, ri, pw, ai, bks),
                mkRegs cur (tokOff ts j) (tokOff ts j) need best (argOff ts k i)
                  (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos) :=
            Reaches.step hbd (by
              rw [logMachine_step_cmpMarkB, hmB]
              simp) (hbdOut best hb.2.2.2.2.1)
          refine ⟨false, tokOff ts j + 15 + 4 * t, argOff ts k i + 4 * t, by omega, by omega, ?_⟩
          simpa only [hne, ↓reduceIte] using s1.trans s2
        · have htBeq : t = (encNat x).length := by omega
          have heqEnc : encNat y = encNat x := List.ext_getElem? fun u => by
            by_cases hu : u < t
            · exact hpre u hu
            · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
          have heq : y = x := encNat.injective heqEnc
          have hmB : w[argOff ts k i + 4 * t]? = some false := by rw [htBeq]; exact hreadB.2.1
          have s1 : Reaches v B w
              ((.cmpMarkA, ret, val, b0c, b1, bk, ck, ri, pw, ai, bks),
                mkRegs cur (tokOff ts j) q need best (argOff ts k i)
                  (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos)
              ((.cmpMarkB, ret, val, false, b1, bk, ck, ri, pw, ai, bks),
                mkRegs cur (tokOff ts j) q need best (argOff ts k i)
                  (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos) :=
            Reaches.step hbd (by
              rw [logMachine_step_cmpMarkA, hmA]
              simp) hbd
          have s2 : Reaches v B w
              ((.cmpMarkB, ret, val, false, b1, bk, ck, ri, pw, ai, bks),
                mkRegs cur (tokOff ts j) q need best (argOff ts k i)
                  (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos)
              ((.skipTok, .toAncNext, val, false, b1, ck, ck, ri, pw, ai, bks),
                mkRegs cur (tokOff ts j) (tokOff ts j) need (tokOff ts j) (argOff ts k i)
                  (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos) :=
            Reaches.step hbd (by
              rw [logMachine_step_cmpMarkB, hmB]
              simp) (hbdOut (tokOff ts j) hb.2.1)
          refine ⟨false, tokOff ts j + 15 + 4 * t, argOff ts k i + 4 * t, by omega, by omega, ?_⟩
          simpa only [heq, ↓reduceIte] using s1.trans s2
    | succ rem ih =>
      intro t ht hpre b0c
      have htA : t < (encNat y).length := by omega
      have htB : t < (encNat x).length := by omega
      have hleA : tokOff ts j + 15 + 4 * t ≤ w.length := by omega
      have hleB : argOff ts k i + 4 * t ≤ w.length := by omega
      have hbd : RegsBounded (logMaxArity v) w.length
          (mkRegs cur (tokOff ts j) q need best (argOff ts k i)
            (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos) :=
        ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
         by rw [rCmpA_mkRegs]; omega, by rw [rCmpB_mkRegs]; omega, hb.2.2.2.2.2.2.2.2⟩
      have hbdOut (b' : ℕ) (hb' : b' ≤ w.length + 20) : RegsBounded (logMaxArity v) w.length
          (mkRegs cur (tokOff ts j) (tokOff ts j) need b' (argOff ts k i)
            (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos) :=
        ⟨hb.1, hb.2.1, hb.2.1, hb.2.2.2.1, hb', hb.2.2.2.2.2.1,
         by rw [rCmpA_mkRegs]; omega, by rw [rCmpB_mkRegs]; omega, hb.2.2.2.2.2.2.2.2⟩
      have hmA := (hreadA.1 t htA).1
      have hmB := (hreadB.1 t htB).1
      have hbA := (hreadA.1 t htA).2
      have hbB := (hreadB.1 t htB).2
      have s1 : Reaches v B w
          ((.cmpMarkA, ret, val, b0c, b1, bk, ck, ri, pw, ai, bks),
            mkRegs cur (tokOff ts j) q need best (argOff ts k i)
              (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos)
          ((.cmpMarkB, ret, val, true, b1, bk, ck, ri, pw, ai, bks),
            mkRegs cur (tokOff ts j) q need best (argOff ts k i)
              (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos) :=
        Reaches.step hbd (by
          rw [logMachine_step_cmpMarkA, hmA]
          simp) hbd
      have s2 : Reaches v B w
          ((.cmpMarkB, ret, val, true, b1, bk, ck, ri, pw, ai, bks),
            mkRegs cur (tokOff ts j) q need best (argOff ts k i)
              (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos)
          ((.cmpBitA, ret, val, true, b1, bk, ck, ri, pw, ai, bks),
            mkRegs cur (tokOff ts j) q need best (argOff ts k i)
              (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos) :=
        Reaches.step hbd (by
          rw [logMachine_step_cmpMarkB, hmB]
          simp) hbd
      have s3 : Reaches v B w
          ((.cmpBitA, ret, val, true, b1, bk, ck, ri, pw, ai, bks),
            mkRegs cur (tokOff ts j) q need best (argOff ts k i)
              (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos)
          ((.cmpBitB, ret, val, (encNat y)[t]'htA, b1, bk, ck, ri, pw, ai, bks),
            mkRegs cur (tokOff ts j) q need best (argOff ts k i)
              (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos) :=
        Reaches.step hbd (by
          rw [logMachine_step_cmpBitA, hbA]
          simp) hbd
      by_cases heqBit : (encNat y)[t]'htA = (encNat x)[t]'htB
      · have hbdNext : RegsBounded (logMaxArity v) w.length
            (mkRegs cur (tokOff ts j) q need best (argOff ts k i)
              (tokOff ts j + 15 + 4 * (t + 1)) (argOff ts k i + 4 * (t + 1)) bindPos) :=
          ⟨hb.1, hb.2.1, hb.2.2.1, hb.2.2.2.1, hb.2.2.2.2.1, hb.2.2.2.2.2.1,
           by rw [rCmpA_mkRegs]; omega, by rw [rCmpB_mkRegs]; omega,
           hb.2.2.2.2.2.2.2.2⟩
        have s4 : Reaches v B w
            ((.cmpBitB, ret, val, (encNat y)[t]'htA, b1, bk, ck, ri, pw, ai, bks),
              mkRegs cur (tokOff ts j) q need best (argOff ts k i)
                (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos)
            ((.cmpMarkA, ret, val, (encNat y)[t]'htA, b1, bk, ck, ri, pw, ai, bks),
              mkRegs cur (tokOff ts j) q need best (argOff ts k i)
                (tokOff ts j + 15 + 4 * (t + 1)) (argOff ts k i + 4 * (t + 1)) bindPos) := by
          refine Reaches.step hbd ?_ hbdNext
          rw [logMachine_step_cmpBitB, hbB, ← heqBit]
          cases (encNat y)[t]'htA <;>
            simp [show tokOff ts j + 15 + 4 * t + 4 = tokOff ts j + 15 + 4 * (t + 1) by omega,
              show argOff ts k i + 4 * t + 4 = argOff ts k i + 4 * (t + 1) by omega]
        have hpre' : ∀ u < t + 1, (encNat y)[u]? = (encNat x)[u]? := fun u hu => by
          rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hlt | rfl
          · exact hpre u hlt
          · rw [List.getElem?_eq_getElem htA, List.getElem?_eq_getElem htB, heqBit]
        obtain ⟨b0', cA, cB, hcA, hcB, hrest⟩ := ih (t + 1) (by omega) hpre' ((encNat y)[t]'htA)
        exact ⟨b0', cA, cB, hcA, hcB, (((s1.trans s2).trans s3).trans s4).trans hrest⟩
      · have hne : y ≠ x := fun heq => heqBit (by simp [heq])
        have s4 : Reaches v B w
            ((.cmpBitB, ret, val, (encNat y)[t]'htA, b1, bk, ck, ri, pw, ai, bks),
              mkRegs cur (tokOff ts j) q need best (argOff ts k i)
                (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos)
            ((.skipTok, .toAncNext, val, (encNat y)[t]'htA, b1, bk, ck, ri, pw, ai, bks),
              mkRegs cur (tokOff ts j) (tokOff ts j) need best (argOff ts k i)
                (tokOff ts j + 15 + 4 * t) (argOff ts k i + 4 * t) bindPos) := by
          refine Reaches.step hbd ?_ (hbdOut best hb.2.2.2.2.1)
          rw [logMachine_step_cmpBitB, hbB]
          cases hyb : (encNat y)[t]'htA <;> cases hxb : (encNat x)[t]'htB <;>
            simp_all
        refine ⟨(encNat y)[t]'htA, tokOff ts j + 15 + 4 * t, argOff ts k i + 4 * t,
          by omega, by omega, ?_⟩
        simpa only [hne, ↓reduceIte] using ((s1.trans s2).trans s3).trans s4
  obtain ⟨b0', cA, cB, hcA, hcB, hr⟩ :=
    hloop (min (encNat y).length (encNat x).length) 0 (Nat.zero_add _)
      (fun u hu => absurd hu (Nat.not_lt_zero _)) b0
  simp only [Nat.mul_zero, Nat.add_zero] at hr
  exact ⟨b0', cA, cB, hcA, hcB, hr⟩

/-- Subroutine 6: `argSkip` advances `argPos` from `argOff ts k i` to `argOff ts k (i + 1)` and
increments `argIdx` to `i + 1`. -/
theorem reaches_argSkip {L : Language.{0, 0}} (v : Vocabulary L) (B : Type*) [L.Structure B]
    {ts : List PEFToken} {k i : ℕ} (hk : k < ts.length) (hi : i < (ts[k]'hk).2.2.length)
    (hiMax : i < logMaxArity v)
    (ret : LogRet) (val b0 b1 bk ck : Bool) (ri : Fin (v.count + 1)) (pw : Fin (v.count + 2))
    (bks : Fin (logMaxArity v) → Bool) (cur p need best cmpA cmpB : ℕ) (bindPos : List ℕ)
    (hb : RegsBounded (logMaxArity v) (encList encPEFToken ts).length
      (mkRegs cur p (argOff ts k i) need best (argOff ts k i) cmpA cmpB bindPos)) :
    Reaches v B (encList encPEFToken ts)
      ((.argSkip, ret, val, b0, b1, bk, ck, ri, pw, ⟨i, by omega⟩, bks),
        mkRegs cur p (argOff ts k i) need best (argOff ts k i) cmpA cmpB bindPos)
      ((.argInit, ret, val, b0, b1, bk, ck, ri, pw, ⟨i + 1, by omega⟩, bks),
        mkRegs cur p (argOff ts k (i + 1)) need best (argOff ts k (i + 1)) cmpA cmpB bindPos) := by
  set w := encList encPEFToken ts
  set x := (ts[k]'hk).2.2[i]'hi
  have hread := read_inner_nat hk (encPEFToken_arg_split (ts[k]'hk) hi)
  dsimp only at hread
  have hkl : (frame (kindBits (ts[k]'hk).1)).length = 7 := by rw [length_frame, length_kindBits]
  have hbase : tokOff ts k +
      2 * (frame (kindBits (ts[k]'hk).1) ++ frame (encNat (ts[k]'hk).2.1) ++
        encList encNat ((ts[k]'hk).2.2.take i)).length + 1 = argOff ts k i := by
    have hgd : ts.getD k (.rel, 0, []) = ts[k]'hk := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    simp only [argOff, hgd, List.length_append, hkl]
  rw [hbase] at hread
  have hread' :
      (∀ (j : ℕ) (hj : j < (encNat x).length),
        w[argOff ts k i + 4 * j]? = some true ∧
        w[argOff ts k i + 4 * j + 2]? = some ((encNat x)[j]'hj)) ∧
      w[argOff ts k i + 4 * (encNat x).length]? = some false ∧
      argOff ts k i + 4 * (encNat x).length + 2 ≤ tokOff ts (k + 1) := hread
  have hmax : argOff ts k i + 4 * (encNat x).length + 2 ≤ w.length :=
    hread'.2.2.trans (tokOff_le_len ts (k + 1))
  have hloop : ∀ (rem j : ℕ), j + rem = (encNat x).length →
      Reaches v B w
        ((.argSkip, ret, val, b0, b1, bk, ck, ri, pw, ⟨i, by omega⟩, bks),
          mkRegs cur p (argOff ts k i + 4 * j) need best (argOff ts k i) cmpA cmpB bindPos)
        ((.argSkip, ret, val, b0, b1, bk, ck, ri, pw, ⟨i, by omega⟩, bks),
          mkRegs cur p (argOff ts k i + 4 * (encNat x).length) need best (argOff ts k i)
            cmpA cmpB bindPos) := by
    intro rem
    induction rem with
    | zero =>
      intro j hj
      have : j = (encNat x).length := by omega
      subst this
      exact Reaches.refl ⟨hb.1, hb.2.1, by rw [rQ_mkRegs]; omega, hb.2.2.2⟩
    | succ rem ih =>
      intro j hj
      have hjlt : j < (encNat x).length := by omega
      have hbit : w[argOff ts k i + 4 * j]? = some true := (hread'.1 j hjlt).1
      have hst : (logMachine v B).step w
          ((.argSkip, ret, val, b0, b1, bk, ck, ri, pw, ⟨i, by omega⟩, bks),
            mkRegs cur p (argOff ts k i + 4 * j) need best (argOff ts k i) cmpA cmpB bindPos) =
          ((.argSkip, ret, val, b0, b1, bk, ck, ri, pw, ⟨i, by omega⟩, bks),
            mkRegs cur p (argOff ts k i + 4 * (j + 1)) need best (argOff ts k i)
              cmpA cmpB bindPos) := by
        rw [logMachine_step_argSkip, hbit]
        simp only [beq_self_eq_true, ↓reduceIte,
          show argOff ts k i + 4 * j + 4 = argOff ts k i + 4 * (j + 1) by omega]
      exact (Reaches.step ⟨hb.1, hb.2.1, by rw [rQ_mkRegs]; omega, hb.2.2.2⟩ hst
        ⟨hb.1, hb.2.1, by rw [rQ_mkRegs]; omega, hb.2.2.2⟩).trans (ih (j + 1) (by omega))
  have h1 := hloop (encNat x).length 0 (Nat.zero_add _)
  simp only [Nat.mul_zero, Nat.add_zero] at h1
  have hnext : argOff ts k i + 4 * (encNat x).length + 2 = argOff ts k (i + 1) :=
    (argOff_succ hk hi).symm
  have hnextLe : argOff ts k (i + 1) ≤ w.length := by rw [← hnext]; exact hmax
  have hend : w[argOff ts k i + 4 * (encNat x).length]? = some false := hread'.2.1
  have hmin : min (i + 1) (logMaxArity v) = i + 1 := Nat.min_eq_left (by omega)
  refine h1.trans (Reaches.step ⟨hb.1, hb.2.1, by rw [rQ_mkRegs]; omega, hb.2.2.2⟩ ?_
    ⟨hb.1, hb.2.1, by rw [rQ_mkRegs]; omega, hb.2.2.2.1, hb.2.2.2.2.1,
     by rw [rArgPos_mkRegs]; omega, hb.2.2.2.2.2.2⟩)
  rw [logMachine_step_argSkip, hend, hnext]
  simp [hmin]


end LogSpaceSubroutines

end Papers.arxiv_2408_13840
