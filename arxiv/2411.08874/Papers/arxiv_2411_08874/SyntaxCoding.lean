module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wen Zhang, Aurojit Panda, Mooly Sagiv,
   Scott Shenker, "A Decidable Case of Query Determinacy: Project-Select Views",
   arXiv:2411.08874v1, https://arxiv.org/abs/2411.08874v1. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import «Papers».arxiv_2411_08874.FormulaReduction
public import Mathlib.Computability.Primrec.List

/-!
# Primitive Recursive Coding of First-Order Syntax and Determinacy Instances

This module builds a general `Primcodable` coding for Mathlib's `FirstOrder.Language.Term` and
`FirstOrder.Language.BoundedFormula` over any first-order language `L : FirstOrder.Language.{0, 0}`
with primcodable function and relation symbols (with primitive recursive arity projections) —
supporting both function and relation symbols without restricting to relational or finite
signatures.

To avoid creating global orphan instances on `Mathlib` types, the `Primcodable` instance on
`FirstOrder.Language.BoundedFormula` is provided as a named definition
`primcodableBoundedFormula` inside `namespace Papers.«arxiv-2411.08874»`.

## Main definitions

* `Papers.«arxiv-2411.08874».codeVar`, `codeTerm`, `decodeTerm`, `codeBF`, `decodeBF`
* `Papers.«arxiv-2411.08874».primcodableBoundedFormula`

## Main results

* `Papers.«arxiv-2411.08874».decodeBF_codeBF`, `codeBF_of_decodeBF`
* `Papers.«arxiv-2411.08874».primrec_isValidTermCode`, `primrec_isValidBFCode`
* `Papers.«arxiv-2411.08874».encode_eq_codeBF`
-/

public section

namespace Papers.arxiv_2411_08874

open FirstOrder FirstOrder.Language Encodable

/-! ### Auxiliary list encoding inequality and `Primrec` helpers -/

/-- Every element of a list `l : List ℕ` is strictly smaller than `Encodable.encode l`. -/
theorem lt_encode_of_mem_list {x : ℕ} {l : List ℕ} (hx : x ∈ l) :
    x < Encodable.encode l := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rw [Encodable.encode_list_cons]
    rcases List.mem_cons.1 hx with rfl | ht
    · exact Nat.lt_succ_of_le (Nat.left_le_pair (Encodable.encode x) _)
    · exact Nat.lt_succ_of_le (le_trans (le_of_lt (ih ht)) (Nat.right_le_pair _ _))

/-- Helper: if `decode₂ (List ℕ) p = some xs` and `x ∈ xs`, then `x < p`. -/
theorem lt_of_mem_decode₂_list {p x : ℕ} {xs : List ℕ}
    (h : Encodable.decode₂ (List ℕ) p = some xs) (hx : x ∈ xs) : x < p := by
  rw [← Encodable.decode₂_eq_some.1 h]
  exact lt_encode_of_mem_list hx

/-- Helper: `Primrec` for `Bool.and`. -/
theorem primrec_bool_and : Primrec₂ (fun a b : Bool ↦ a && b) :=
  (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)).of_eq fun ⟨a, _⟩ ↦ by
    cases a <;> rfl

/-- Helper: `Primrec` for `Bool.or`. -/
theorem primrec_bool_or : Primrec₂ (fun a b : Bool ↦ a || b) :=
  (Primrec.cond Primrec.fst (Primrec.const true) Primrec.snd).of_eq fun ⟨a, _⟩ ↦ by
    cases a <;> rfl

/-! ### Variable coding -/

section VarCoding

variable {α : Type}

/-- Parity-based coding of a variable in `α ⊕ Fin n`: bound variables map to even numbers `2 * i`
and free variables map to odd numbers `2 * encode a + 1`. -/
@[expose]
def codeVar [Encodable α] {n : ℕ} : α ⊕ Fin n → ℕ
  | .inl a => 2 * Encodable.encode a + 1
  | .inr i => 2 * i.1

/-- Partial inverse of `codeVar` at bound depth `n`. -/
def decodeVar [Encodable α] (n y : ℕ) : Option (α ⊕ Fin n) :=
  if h : y % 2 = 0 ∧ y / 2 < n then
    some (.inr ⟨y / 2, h.2⟩)
  else if y % 2 = 1 then
    (Encodable.decode₂ α (y / 2)).map .inl
  else
    none

/-- `decodeVar` inverts `codeVar`. -/
@[simp]
theorem decodeVar_codeVar [Encodable α] {n : ℕ} (v : α ⊕ Fin n) :
    decodeVar n (codeVar v) = some v := by
  rcases v with a | i
  · unfold codeVar decodeVar
    have hmod1 : (2 * Encodable.encode a + 1) % 2 = 1 := by omega
    have hdiv : (2 * Encodable.encode a + 1) / 2 = Encodable.encode a := by omega
    simp only [hmod1, Nat.one_ne_zero, false_and, ↓reduceDIte, ↓reduceIte, hdiv,
      Encodable.encodek₂, Option.map_some]
  · unfold codeVar decodeVar
    have hok : (2 * i.1) % 2 = 0 ∧ (2 * i.1) / 2 < n := ⟨by omega, by have := i.2; omega⟩
    have hdiv : (2 * i.1) / 2 = i.1 := by omega
    simp only [hok, and_self, ↓reduceDIte]
    congr 2
    exact Fin.ext hdiv

/-- `codeVar` inverts `decodeVar` on its domain. -/
theorem codeVar_of_decodeVar [Encodable α] {n y : ℕ} {v : α ⊕ Fin n}
    (h : decodeVar n y = some v) : codeVar v = y := by
  unfold decodeVar at h
  split_ifs at h with h1 h2
  · cases h
    simp only [codeVar]
    omega
  · obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 h
    rw [codeVar, Encodable.decode₂_eq_some.1 ha]
    omega

/-- Boolean validity check for `decodeVar`. -/
def isValidVarCode [Encodable α] (n y : ℕ) : Bool :=
  (decide (y % 2 = 0) && decide (y / 2 < n)) ||
    (decide (y % 2 = 1) && (Encodable.decode₂ α (y / 2)).isSome)

/-- `isValidVarCode` matches `(decodeVar n y).isSome`. -/
theorem isValidVarCode_eq_isSome [Encodable α] (n y : ℕ) :
    isValidVarCode (α := α) n y = (decodeVar (α := α) n y).isSome := by
  unfold isValidVarCode decodeVar
  by_cases h0 : y % 2 = 0
  · by_cases hlt : y / 2 < n
    · simp only [h0, hlt, decide_true, Bool.and_self, Bool.true_or, and_self, ↓reduceDIte,
        Option.isSome_some]
    · simp only [h0, hlt, Nat.zero_ne_one, decide_true, decide_false, Bool.and_false,
        Bool.false_and, Bool.or_self, and_false, ↓reduceDIte, ↓reduceIte, Option.isSome_none]
  · have h1 : y % 2 = 1 := by omega
    simp only [h1, Nat.one_ne_zero, decide_false, decide_true, Bool.false_and, Bool.true_and,
      Bool.false_or, false_and, ↓reduceDIte, ↓reduceIte, Option.isSome_map]

/-- `isValidVarCode` is primitive recursive when `α` is `Primcodable`. -/
theorem primrec_isValidVarCode [Primcodable α] :
    Primrec₂ (isValidVarCode (α := α)) := by
  have hmod : Primrec₂ (fun (_ : ℕ) (y : ℕ) ↦ y % 2) :=
    Primrec.nat_mod.comp Primrec.snd (Primrec.const 2)
  have hdiv : Primrec₂ (fun (_ : ℕ) (y : ℕ) ↦ y / 2) :=
    Primrec.nat_div.comp Primrec.snd (Primrec.const 2)
  have hp0 : Primrec₂ (fun (n y : ℕ) ↦ decide (y % 2 = 0)) :=
    (Primrec.beq.comp hmod (Primrec.const 0)).of_eq fun ⟨_, y⟩ ↦ by
      by_cases h : y % 2 = 0 <;> simp [h]
  have hplt : Primrec₂ (fun (n y : ℕ) ↦ decide (y / 2 < n)) :=
    (Primrec.ite (Primrec.nat_lt.comp hdiv Primrec.fst)
      (Primrec.const true) (Primrec.const false)).of_eq fun ⟨n, y⟩ ↦ by
      by_cases h : y / 2 < n <;> simp [h]
  have hp1 : Primrec₂ (fun (n y : ℕ) ↦ decide (y % 2 = 1)) :=
    (Primrec.beq.comp hmod (Primrec.const 1)).of_eq fun ⟨_, y⟩ ↦ by
      by_cases h : y % 2 = 1 <;> simp [h]
  have hdec : Primrec₂ (fun (_ : ℕ) (y : ℕ) ↦ (Encodable.decode₂ α (y / 2)).isSome) :=
    Primrec.option_isSome.comp (Primrec.decode₂.comp hdiv)
  exact primrec_bool_or.comp
    (primrec_bool_and.comp hp0 hplt)
    (primrec_bool_and.comp hp1 hdec)

end VarCoding

/-! ### General `Term` and `BoundedFormula` coding -/

section SyntaxCode

variable {L : FirstOrder.Language.{0, 0}} {α : Type}

/-- Natural-number code of a term `t : L.Term (α ⊕ Fin n)`. -/
@[expose]
def codeTerm [Encodable α] [Encodable (Σ l, L.Functions l)] {n : ℕ} :
    L.Term (α ⊕ Fin n) → ℕ
  | .var v => Nat.pair 0 (codeVar v) + 1
  | @Term.func _ _ l f ts =>
    Nat.pair (Encodable.encode (⟨l, f⟩ : Σ l, L.Functions l) + 1)
      (Encodable.encode (List.ofFn fun i : Fin l ↦ codeTerm (ts i))) + 1

/-- Partial inverse of `codeTerm` at bound depth `n`, defined by strong recursion on `m`. -/
def decodeTerm [Encodable α] [Encodable (Σ l, L.Functions l)] (n : ℕ) :
    ℕ → Option (L.Term (α ⊕ Fin n))
  | 0 => none
  | k + 1 =>
    let p := k.unpair
    if p.1 = 0 then
      (decodeVar n p.2).map Term.var
    else
      match Encodable.decode₂ (Σ l, L.Functions l) (p.1 - 1) with
      | none => none
      | some ⟨l, f⟩ =>
        match hxs : Encodable.decode₂ (List ℕ) p.2 with
        | none => none
        | some xs =>
          if hlen : xs.length = l then
            let sub : ∀ i : Fin l, Option (L.Term (α ⊕ Fin n)) := fun i ↦
              have hi : i.1 < xs.length := hlen.symm ▸ i.2
              have hlt : xs[i.1] < k + 1 := by
                have h1 : xs[i.1] < p.2 := lt_of_mem_decode₂_list hxs (List.getElem_mem hi)
                have h2 : p.2 ≤ k := Nat.right_le_pair p.1 p.2 |> fun h ↦ by
                  simpa only [p, Nat.pair_unpair] using h
                omega
              decodeTerm n xs[i.1]
            if hall : ∀ i : Fin l, (sub i).isSome then
              some (.func f fun i ↦ (sub i).get (hall i))
            else
              none
          else
            none
termination_by m => m

/-- `decodeTerm` inverts `codeTerm`. -/
theorem decodeTerm_codeTerm [Encodable α] [Encodable (Σ l, L.Functions l)] {n : ℕ}
    (t : L.Term (α ⊕ Fin n)) :
    decodeTerm n (codeTerm t) = some t := by
  induction t with
  | var v =>
    unfold codeTerm
    rw [decodeTerm]
    simp only [Nat.unpair_pair, ↓reduceIte, decodeVar_codeVar, Option.map_some]
  | @func l f ts ih =>
    unfold codeTerm
    rw [decodeTerm]
    simp only [Nat.unpair_pair, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel,
      Encodable.encodek₂]
    split
    · rename_i hnone
      rw [Nat.unpair_pair, Encodable.encodek₂] at hnone
      cases hnone
    · rename_i xs hxs
      rw [Nat.unpair_pair, Encodable.encodek₂] at hxs
      cases hxs
      have hlen : (List.ofFn fun i : Fin l ↦ codeTerm (ts i)).length = l := List.length_ofFn
      rw [dite_eq_left hlen]
      have hsub : ∀ i : Fin l,
          decodeTerm n ((List.ofFn fun j : Fin l ↦ codeTerm (ts j))[i.1]'(hlen.symm ▸ i.2)) =
            some (ts i) := fun i ↦ by
        simp only [List.getElem_ofFn, Fin.eta]
        exact ih i
      have hall : ∀ i : Fin l,
          (decodeTerm n
            ((List.ofFn fun j : Fin l ↦ codeTerm (ts j))[i.1]'(hlen.symm ▸ i.2))).isSome :=
        fun i ↦ by rw [hsub i]; rfl
      rw [dite_eq_left hall]
      congr 2
      funext i
      exact Option.get_of_eq_some (hall i) (hsub i)

/-- `codeTerm` inverts `decodeTerm` on its domain. -/
theorem codeTerm_of_decodeTerm [Encodable α] [Encodable (Σ l, L.Functions l)] {n : ℕ} :
    ∀ {m : ℕ} {t : L.Term (α ⊕ Fin n)}, decodeTerm n m = some t → codeTerm t = m
  | 0, _, h => by simp [decodeTerm] at h
  | k + 1, t, h => by
    rw [decodeTerm] at h
    dsimp only at h
    split_ifs at h with hp0
    · obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.1 h
      rw [codeTerm, codeVar_of_decodeVar hv, ← hp0, Nat.pair_unpair]
    · cases hfc : Encodable.decode₂ (Σ l, L.Functions l) (k.unpair.1 - 1) with
      | none => simp only [hfc] at h; cases h
      | some sf =>
        rcases sf with ⟨l, f⟩
        simp only [hfc] at h
        split at h
        · cases h
        · rename_i xs hxs
          by_cases hlen : xs.length = l
          · rw [dite_eq_left hlen] at h
            by_cases hall : ∀ i : Fin l, (decodeTerm (L := L) (α := α) n
                (xs[i.1]'(hlen.symm ▸ i.2))).isSome
            · rw [dite_eq_left hall] at h
              cases h
              rw [codeTerm]
              have hf_eq : Encodable.encode (⟨l, f⟩ : Σ l, L.Functions l) + 1 = k.unpair.1 := by
                have h1 := Encodable.decode₂_eq_some.1 hfc
                omega
              have hlist : (List.ofFn fun i : Fin l ↦
                  codeTerm ((decodeTerm n (xs[i.1]'(hlen.symm ▸ i.2))).get (hall i))) = xs := by
                apply List.ext_getElem (by simp [hlen])
                intro idx h1 h2
                simp only [List.getElem_ofFn]
                have hmem : xs[idx] ∈ xs := List.getElem_mem h2
                have hlt : xs[idx] < k + 1 := by
                  have hlt1 := lt_of_mem_decode₂_list hxs hmem
                  have hle2 : k.unpair.2 ≤ k := by
                    simpa only [Nat.pair_unpair] using
                      Nat.right_le_pair k.unpair.1 k.unpair.2
                  omega
                exact codeTerm_of_decodeTerm (Option.some_get (hall ⟨idx, hlen ▸ h2⟩)).symm
              rw [hf_eq, hlist, Encodable.decode₂_eq_some.1 hxs, Nat.pair_unpair]
            · rw [dite_eq_right hall] at h; cases h
          · rw [dite_eq_right hlen] at h; cases h
termination_by m => m

/-- Natural-number code of a bounded formula `φ : L.BoundedFormula α n`. -/
@[expose]
def codeBF [Encodable α] [Encodable (Σ l, L.Functions l)] [Encodable (Σ l, L.Relations l)] :
    ∀ {n : ℕ}, L.BoundedFormula α n → ℕ
  | _, .falsum => 0
  | _, .equal t₁ t₂ => 4 * Nat.pair (codeTerm t₁) (codeTerm t₂) + 1
  | _, @BoundedFormula.rel _ _ _ l R ts =>
    4 * Nat.pair (Encodable.encode (⟨l, R⟩ : Σ l, L.Relations l))
      (Encodable.encode (List.ofFn fun i : Fin l ↦ codeTerm (ts i))) + 2
  | _, .imp φ₁ φ₂ => 4 * Nat.pair (codeBF φ₁) (codeBF φ₂) + 3
  | _, .all φ => 4 * codeBF φ + 4

/-- Partial inverse of `codeBF` at bound depth `n`, defined by strong recursion on `m`. -/
def decodeBF [Encodable α] [Encodable (Σ l, L.Functions l)] [Encodable (Σ l, L.Relations l)]
    (n : ℕ) (m : ℕ) : Option (L.BoundedFormula α n) :=
  if hm : m = 0 then
    some .falsum
  else
    let q := (m - 1) / 4
    have hq_lt : q < m := by dsimp only [q]; omega
    if m % 4 = 1 then
      match decodeTerm n q.unpair.1, decodeTerm n q.unpair.2 with
      | some t₁, some t₂ => some (.equal t₁ t₂)
      | _, _ => none
    else if m % 4 = 2 then
      match Encodable.decode₂ (Σ l, L.Relations l) q.unpair.1,
          Encodable.decode₂ (List ℕ) q.unpair.2 with
      | some ⟨l, R⟩, some xs =>
        if hlen : xs.length = l then
          let sub : Fin l → Option (L.Term (α ⊕ Fin n)) :=
            fun i ↦ decodeTerm n (xs[i.1]'(hlen.symm ▸ i.2))
          if hall : ∀ i : Fin l, (sub i).isSome then
            some (.rel R fun i ↦ (sub i).get (hall i))
          else
            none
        else
          none
      | _, _ => none
    else if m % 4 = 3 then
      have h1_lt : q.unpair.1 < m := lt_of_le_of_lt
        (by simpa only [Nat.pair_unpair] using Nat.left_le_pair q.unpair.1 q.unpair.2) hq_lt
      have h2_lt : q.unpair.2 < m := lt_of_le_of_lt
        (by simpa only [Nat.pair_unpair] using Nat.right_le_pair q.unpair.1 q.unpair.2) hq_lt
      match decodeBF n q.unpair.1, decodeBF n q.unpair.2 with
      | some φ₁, some φ₂ => some (.imp φ₁ φ₂)
      | _, _ => none
    else
      (decodeBF (n + 1) q).map BoundedFormula.all
termination_by m

/-- `decodeBF` inverts `codeBF`. -/
theorem decodeBF_codeBF [Encodable α] [Encodable (Σ l, L.Functions l)]
    [Encodable (Σ l, L.Relations l)] :
    ∀ {n : ℕ} (φ : L.BoundedFormula α n), decodeBF n (codeBF φ) = some φ
  | _, .falsum => by rw [codeBF, decodeBF]; simp
  | n, .equal t₁ t₂ => by
    rw [codeBF, decodeBF]
    have hne : 4 * Nat.pair (codeTerm t₁) (codeTerm t₂) + 1 ≠ 0 := by omega
    have hmod : (4 * Nat.pair (codeTerm t₁) (codeTerm t₂) + 1) % 4 = 1 := by omega
    have hdiv : (4 * Nat.pair (codeTerm t₁) (codeTerm t₂) + 1 - 1) / 4 =
        Nat.pair (codeTerm t₁) (codeTerm t₂) := by omega
    simp only [hne, ↓reduceDIte, hmod, ↓reduceIte, hdiv, Nat.unpair_pair, decodeTerm_codeTerm]
  | n, @BoundedFormula.rel _ _ _ l R ts => by
    rw [codeBF, decodeBF]
    have hne : 4 * Nat.pair (Encodable.encode (⟨l, R⟩ : Σ l, L.Relations l))
        (Encodable.encode (List.ofFn fun i : Fin l ↦ codeTerm (ts i))) + 2 ≠ 0 := by omega
    have hmod2 : (4 * Nat.pair (Encodable.encode (⟨l, R⟩ : Σ l, L.Relations l))
        (Encodable.encode (List.ofFn fun i : Fin l ↦ codeTerm (ts i))) + 2) % 4 = 2 := by omega
    have h21 : (2 : ℕ) ≠ 1 := by decide
    have hdiv : (4 * Nat.pair (Encodable.encode (⟨l, R⟩ : Σ l, L.Relations l))
        (Encodable.encode (List.ofFn fun i : Fin l ↦ codeTerm (ts i))) + 2 - 1) / 4 =
        Nat.pair (Encodable.encode (⟨l, R⟩ : Σ l, L.Relations l))
          (Encodable.encode (List.ofFn fun i : Fin l ↦ codeTerm (ts i))) := by omega
    simp only [hne, ↓reduceDIte, hmod2, h21, ↓reduceIte, hdiv, Nat.unpair_pair,
      Encodable.encodek₂]
    have hlen : (List.ofFn fun i : Fin l ↦ codeTerm (ts i)).length = l := List.length_ofFn
    rw [dite_eq_left hlen]
    have hsub : ∀ i : Fin l,
        decodeTerm n ((List.ofFn fun j : Fin l ↦ codeTerm (ts j))[i.1]'(hlen.symm ▸ i.2)) =
          some (ts i) := fun i ↦ by
      simp only [List.getElem_ofFn, Fin.eta]
      exact decodeTerm_codeTerm (ts i)
    have hall : ∀ i : Fin l,
        (decodeTerm n
          ((List.ofFn fun j : Fin l ↦ codeTerm (ts j))[i.1]'(hlen.symm ▸ i.2))).isSome :=
      fun i ↦ by rw [hsub i]; rfl
    rw [dite_eq_left hall]
    congr 2
    funext i
    exact Option.get_of_eq_some (hall i) (hsub i)
  | n, .imp φ₁ φ₂ => by
    rw [codeBF, decodeBF]
    have hne : 4 * Nat.pair (codeBF φ₁) (codeBF φ₂) + 3 ≠ 0 := by omega
    have hm3 : (4 * Nat.pair (codeBF φ₁) (codeBF φ₂) + 3) % 4 = 3 := by omega
    have h31 : (3 : ℕ) ≠ 1 := by decide
    have h32 : (3 : ℕ) ≠ 2 := by decide
    have hdiv : (4 * Nat.pair (codeBF φ₁) (codeBF φ₂) + 3 - 1) / 4 =
        Nat.pair (codeBF φ₁) (codeBF φ₂) := by omega
    simp only [hne, ↓reduceDIte, hm3, h31, h32, ↓reduceIte, hdiv, Nat.unpair_pair,
      decodeBF_codeBF φ₁, decodeBF_codeBF φ₂]
  | n, .all φ => by
    rw [codeBF, decodeBF]
    have hne : 4 * codeBF φ + 4 ≠ 0 := by omega
    have hm1 : (4 * codeBF φ + 4) % 4 ≠ 1 := by omega
    have hm2 : (4 * codeBF φ + 4) % 4 ≠ 2 := by omega
    have hm3 : (4 * codeBF φ + 4) % 4 ≠ 3 := by omega
    have hdiv : (4 * codeBF φ + 4 - 1) / 4 = codeBF φ := by omega
    simp only [hne, ↓reduceDIte, hm1, hm2, hm3, ↓reduceIte, hdiv, decodeBF_codeBF φ,
      Option.map_some]

/-- `codeBF` inverts `decodeBF` on its domain. -/
theorem codeBF_of_decodeBF [Encodable α] [Encodable (Σ l, L.Functions l)]
    [Encodable (Σ l, L.Relations l)] :
    ∀ {n m : ℕ} {φ : L.BoundedFormula α n}, decodeBF n m = some φ → codeBF φ = m := by
  intro n m φ h
  rw [decodeBF] at h
  dsimp only at h
  by_cases hm0 : m = 0
  · simp only [hm0, ↓reduceDIte] at h
    cases h
    exact hm0.symm
  · simp only [hm0, ↓reduceDIte] at h
    by_cases hm1 : m % 4 = 1
    · simp only [hm1, ↓reduceIte] at h
      cases h1 : decodeTerm (L := L) (α := α) n ((m - 1) / 4).unpair.1 with
      | none => simp only [h1] at h; cases h
      | some t₁ =>
        cases h2 : decodeTerm (L := L) (α := α) n ((m - 1) / 4).unpair.2 with
        | none => simp only [h1, h2] at h; cases h
        | some t₂ =>
          simp only [h1, h2] at h
          cases h
          rw [codeBF, codeTerm_of_decodeTerm h1, codeTerm_of_decodeTerm h2, Nat.pair_unpair]
          omega
    · simp only [hm1, ↓reduceIte] at h
      by_cases hm2 : m % 4 = 2
      · simp only [hm2, ↓reduceIte] at h
        cases hR : Encodable.decode₂ (Σ l, L.Relations l) ((m - 1) / 4).unpair.1 with
        | none => simp only [hR] at h; cases h
        | some sR =>
          rcases sR with ⟨l, R⟩
          cases hxs : Encodable.decode₂ (List ℕ) ((m - 1) / 4).unpair.2 with
          | none => simp only [hR, hxs] at h; cases h
          | some xs =>
            simp only [hR, hxs] at h
            by_cases hlen : xs.length = l
            · rw [dite_eq_left hlen] at h
              by_cases hall : ∀ i : Fin l,
                  (decodeTerm (L := L) (α := α) n (xs[i.1]'(hlen.symm ▸ i.2))).isSome
              · rw [dite_eq_left hall] at h
                cases h
                rw [codeBF]
                have hR_eq : Encodable.encode (⟨l, R⟩ : Σ l, L.Relations l) =
                    ((m - 1) / 4).unpair.1 := Encodable.decode₂_eq_some.1 hR
                have hlist : (List.ofFn fun i : Fin l ↦
                    codeTerm ((decodeTerm n (xs[i.1]'(hlen.symm ▸ i.2))).get (hall i))) = xs := by
                  apply List.ext_getElem (by simp [hlen])
                  intro idx h1 h2
                  simp only [List.getElem_ofFn]
                  exact codeTerm_of_decodeTerm (Option.some_get (hall ⟨idx, hlen ▸ h2⟩)).symm
                rw [hR_eq, hlist, Encodable.decode₂_eq_some.1 hxs, Nat.pair_unpair]
                omega
              · rw [dite_eq_right hall] at h; cases h
            · rw [dite_eq_right hlen] at h; cases h
      · simp only [hm2, ↓reduceIte] at h
        by_cases hm3 : m % 4 = 3
        · simp only [hm3, ↓reduceIte] at h
          have hq_lt : (m - 1) / 4 < m := by omega
          have h1_lt : ((m - 1) / 4).unpair.1 < m := lt_of_le_of_lt
            (by simpa only [Nat.pair_unpair] using
              Nat.left_le_pair ((m - 1) / 4).unpair.1 ((m - 1) / 4).unpair.2) hq_lt
          have h2_lt : ((m - 1) / 4).unpair.2 < m := lt_of_le_of_lt
            (by simpa only [Nat.pair_unpair] using
              Nat.right_le_pair ((m - 1) / 4).unpair.1 ((m - 1) / 4).unpair.2) hq_lt
          cases h1 : decodeBF (L := L) (α := α) n ((m - 1) / 4).unpair.1 with
          | none => simp only [h1] at h; cases h
          | some φ₁ =>
            cases h2 : decodeBF (L := L) (α := α) n ((m - 1) / 4).unpair.2 with
            | none => simp only [h1, h2] at h; cases h
            | some φ₂ =>
              simp only [h1, h2] at h
              cases h
              rw [codeBF, codeBF_of_decodeBF h1, codeBF_of_decodeBF h2, Nat.pair_unpair]
              omega
        · simp only [hm3, ↓reduceIte] at h
          have hq_lt : (m - 1) / 4 < m := by omega
          obtain ⟨ψ, hψ, rfl⟩ := Option.map_eq_some_iff.1 h
          rw [codeBF, codeBF_of_decodeBF hψ]
          omega
termination_by _ m _ _ => m

/-- `Encodable` instance for `L.BoundedFormula α n` using `codeBF` and `decodeBF`. -/
@[instance_reducible]
def encodableBoundedFormula [Encodable α] [Encodable (Σ l, L.Functions l)]
    [Encodable (Σ l, L.Relations l)] {n : ℕ} : Encodable (L.BoundedFormula α n) where
  encode := codeBF
  decode := decodeBF n
  encodek := decodeBF_codeBF

/-! ### Primitive recursive validity checkers and `Primcodable` for `BoundedFormula` -/

/-- Step function for strong recursion defining term-code validity. -/
private def isValidTermStep [Encodable α] [Encodable (Σ l, L.Functions l)]
    (n : ℕ) (prev : List Bool) : Option Bool :=
  match prev.length with
  | 0 => some false
  | k + 1 =>
    let p := k.unpair
    if p.1 = 0 then
      some (isValidVarCode (α := α) n p.2)
    else
      Option.casesOn (motive := fun _ ↦ Option Bool)
        (Encodable.decode₂ (Σ l, L.Functions l) (p.1 - 1)) (some false) fun s ↦
      Option.casesOn (motive := fun _ ↦ Option Bool)
        (Encodable.decode₂ (List ℕ) p.2) (some false) fun xs ↦
        some (decide (xs.length = s.1) && xs.all fun x ↦ (prev[x]?).getD false)

/-- Boolean validity checker for term codes matching `(decodeTerm n m).isSome`. -/
def isValidTermCode [Encodable α] [Encodable (Σ l, L.Functions l)] (n m : ℕ) : Bool :=
  (decodeTerm (L := L) (α := α) n m).isSome

/-- Strong-recursion equation for `isValidTermCode`. -/
private theorem isValidTermStep_eq [Encodable α] [Encodable (Σ l, L.Functions l)]
    (n m : ℕ) :
    isValidTermStep (L := L) (α := α) n ((List.range m).map (isValidTermCode (L := L) (α := α) n)) =
      some (isValidTermCode (L := L) (α := α) n m) := by
  unfold isValidTermStep
  rw [List.length_map, List.length_range]
  cases m with
  | zero =>
    simp only [isValidTermCode, decodeTerm, Option.isSome_none]
  | succ k =>
    dsimp only
    unfold isValidTermCode
    rw [decodeTerm]
    dsimp only
    split_ifs with hp0
    · simp only [Option.isSome_map, isValidVarCode_eq_isSome]
    · cases hfc : Encodable.decode₂ (Σ l, L.Functions l) (k.unpair.1 - 1) with
      | none => simp only [Option.isSome_none]
      | some sf =>
        rcases sf with ⟨l, f⟩
        dsimp only
        split
        · rename_i hnone
          rw [hnone]
          simp only [Option.isSome_none]
        · rename_i xs hxs
          rw [hxs]
          simp only [Option.some.injEq]
          by_cases hlen : xs.length = l
          · rw [dite_eq_left hlen]
            simp only [hlen, decide_true, Bool.true_and]
            by_cases hall : ∀ i : Fin l, (decodeTerm (L := L) (α := α) n
                (xs[i.1]'(hlen.symm ▸ i.2))).isSome
            · rw [dite_eq_left hall, Option.isSome_some, List.all_eq_true]
              intro x hx
              have hlt : x < k + 1 := by
                have h1 := lt_of_mem_decode₂_list hxs hx
                have h2 : k.unpair.2 ≤ k := by
                  simpa only [Nat.pair_unpair] using Nat.right_le_pair k.unpair.1 k.unpair.2
                omega
              rw [List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some,
                List.getElem_map, List.getElem_range]
              obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
              exact hall ⟨idx, hlen ▸ hidx⟩
            · rw [dite_eq_right hall, Option.isSome_none, Bool.eq_false_iff]
              intro hall_list
              apply hall
              intro i
              have hi : i.1 < xs.length := hlen.symm ▸ i.2
              have hx := List.getElem_mem hi
              have hlt : xs[i.1]'hi < k + 1 := by
                have h1 := lt_of_mem_decode₂_list hxs hx
                have h2 : k.unpair.2 ≤ k := by
                  simpa only [Nat.pair_unpair] using Nat.right_le_pair k.unpair.1 k.unpair.2
                omega
              have hb := List.all_eq_true.1 hall_list _ hx
              rw [List.getElem?_eq_getElem (by simp [hlt]), Option.getD_some,
                List.getElem_map, List.getElem_range] at hb
              exact hb
          · rw [dite_eq_right hlen]
            simp only [hlen, decide_false, Bool.false_and, Option.isSome_none]

variable (L) in
/-- `isValidTermCode` is primitive recursive. -/
theorem primrec_isValidTermCode [Primcodable α] [Primcodable (Σ l, L.Functions l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ)) :
    Primrec₂ (isValidTermCode (L := L) (α := α)) := by
  refine Primrec.nat_strong_rec (isValidTermCode (L := L) (α := α)) ?_ (isValidTermStep_eq)
  -- Show `isValidTermStep` is `Primrec₂`.
  have hlen : Primrec (fun p : ℕ × List Bool ↦ p.2.length) :=
    Primrec.list_length.comp Primrec.snd
  have hk : Primrec (fun p : ℕ × List Bool ↦ p.2.length - 1) :=
    Primrec.nat_sub.comp hlen (Primrec.const 1)
  have hunp : Primrec (fun p : ℕ × List Bool ↦ (p.2.length - 1).unpair) :=
    Primrec.unpair.comp hk
  have hp1 : Primrec (fun p : ℕ × List Bool ↦ (p.2.length - 1).unpair.1) :=
    Primrec.fst.comp hunp
  have hp2 : Primrec (fun p : ℕ × List Bool ↦ (p.2.length - 1).unpair.2) :=
    Primrec.snd.comp hunp
  have hvar : Primrec (fun p : ℕ × List Bool ↦
      some (isValidVarCode (α := α) p.1 (p.2.length - 1).unpair.2)) :=
    Primrec.option_some.comp (primrec_isValidVarCode.comp Primrec.fst hp2)
  have hdecF : Primrec (fun p : ℕ × List Bool ↦
      Encodable.decode₂ (Σ l, L.Functions l) ((p.2.length - 1).unpair.1 - 1)) :=
    Primrec.decode₂.comp (Primrec.nat_sub.comp hp1 (Primrec.const 1))
  have hdecL : Primrec (fun p : ℕ × List Bool ↦
      Encodable.decode₂ (List ℕ) (p.2.length - 1).unpair.2) :=
    Primrec.decode₂.comp hp2
  have hfunc : Primrec (fun p : ℕ × List Bool ↦
      Option.casesOn (motive := fun _ ↦ Option Bool)
        (Encodable.decode₂ (Σ l, L.Functions l) ((p.2.length - 1).unpair.1 - 1))
        (some false) fun s ↦
      Option.casesOn (motive := fun _ ↦ Option Bool)
        (Encodable.decode₂ (List ℕ) (p.2.length - 1).unpair.2)
        (some false) fun xs ↦
      some (decide (xs.length = s.1) && xs.all fun x ↦ (p.2[x]?).getD false)) := by
    refine Primrec.option_casesOn hdecF (Primrec.const (some false)) ?_
    refine Primrec.option_casesOn (hdecL.comp Primrec.fst) (Primrec.const (some false)) ?_
    have hbeq : Primrec (fun q : ((ℕ × List Bool) × (Σ l, L.Functions l)) × List ℕ ↦
        decide (q.2.length = q.1.2.1)) :=
      (Primrec.beq.comp (Primrec.list_length.comp Primrec.snd)
        (hf.comp (Primrec.snd.comp Primrec.fst))).of_eq fun q ↦ by
        by_cases h : q.2.length = q.1.2.1 <;> simp [h]
    have hall : Primrec (fun q : ((ℕ × List Bool) × (Σ l, L.Functions l)) × List ℕ ↦
        q.2.all fun x ↦ (q.1.1.2[x]?).getD false) :=
      Primrec.list_all Primrec.snd
        (Primrec.option_getD.comp
          (Primrec.list_getElem?.comp
            (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
            Primrec.snd)
          (Primrec.const false))
    exact Primrec.option_some.comp (primrec_bool_and.comp hbeq hall)
  have hbranch : Primrec (fun p : ℕ × List Bool ↦
      if p.2.length = 0 then some false
      else if (p.2.length - 1).unpair.1 = 0 then
        some (isValidVarCode (α := α) p.1 (p.2.length - 1).unpair.2)
      else
        Option.casesOn (motive := fun _ ↦ Option Bool)
          (Encodable.decode₂ (Σ l, L.Functions l) ((p.2.length - 1).unpair.1 - 1))
          (some false) fun s ↦
        Option.casesOn (motive := fun _ ↦ Option Bool)
          (Encodable.decode₂ (List ℕ) (p.2.length - 1).unpair.2)
          (some false) fun xs ↦
        some (decide (xs.length = s.1) && xs.all fun x ↦ (p.2[x]?).getD false)) :=
    Primrec.ite (Primrec.eq.comp hlen (Primrec.const 0)) (Primrec.const (some false))
      (Primrec.ite (Primrec.eq.comp hp1 (Primrec.const 0)) hvar hfunc)
  refine hbranch.of_eq fun ⟨n, prev⟩ ↦ ?_
  unfold isValidTermStep
  cases h : prev.length with
  | zero => simp
  | succ k =>
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel]

/-- Boolean validity checker for bounded-formula codes matching `(decodeBF n m).isSome`. -/
def isValidBFCode [Encodable α] [Encodable (Σ l, L.Functions l)]
    [Encodable (Σ l, L.Relations l)] (p : ℕ × ℕ) : Bool :=
  (decodeBF (L := L) (α := α) p.1 p.2).isSome

/-- Child list for `Primrec.nat_omega_rec'` checking `isValidBFCode`. -/
@[expose]
def validBFChildren (p : ℕ × ℕ) : List (ℕ × ℕ) :=
  let n := p.1
  let m := p.2
  if m = 0 then []
  else
    let q := (m - 1) / 4
    if m % 4 = 1 then []
    else if m % 4 = 2 then []
    else if m % 4 = 3 then [(n, q.unpair.1), (n, q.unpair.2)]
    else [(n + 1, q)]

/-- `validBFChildren` is primitive recursive. -/
theorem primrec_validBFChildren : Primrec validBFChildren := by
  have hq : Primrec (fun p : ℕ × ℕ ↦ (p.2 - 1) / 4) :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)) (Primrec.const 4)
  have hm4 : Primrec (fun p : ℕ × ℕ ↦ p.2 % 4) :=
    Primrec.nat_mod.comp Primrec.snd (Primrec.const 4)
  have hq1 : Primrec (fun p : ℕ × ℕ ↦ ((p.2 - 1) / 4).unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hq)
  have hq2 : Primrec (fun p : ℕ × ℕ ↦ ((p.2 - 1) / 4).unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hq)
  unfold validBFChildren
  refine Primrec.ite (Primrec.eq.comp Primrec.snd (Primrec.const 0)) (Primrec.const []) ?_
  refine Primrec.ite (Primrec.eq.comp hm4 (Primrec.const 1)) (Primrec.const []) ?_
  refine Primrec.ite (Primrec.eq.comp hm4 (Primrec.const 2)) (Primrec.const []) ?_
  refine Primrec.ite (Primrec.eq.comp hm4 (Primrec.const 3)) ?_ ?_
  · exact Primrec.list_cons.comp (Primrec.pair Primrec.fst hq1)
      (Primrec.list_cons.comp (Primrec.pair Primrec.fst hq2) (Primrec.const []))
  · exact Primrec.list_cons.comp (Primrec.pair (Primrec.succ.comp Primrec.fst) hq)
      (Primrec.const [])

/-- Step function for `Primrec.nat_omega_rec'` checking `isValidBFCode`. -/
private def validBFStep [Encodable α] [Encodable (Σ l, L.Functions l)]
    [Encodable (Σ l, L.Relations l)] (p : ℕ × ℕ) (res : List Bool) : Option Bool :=
  let n := p.1
  let m := p.2
  if m = 0 then some true
  else
    let q := (m - 1) / 4
    if m % 4 = 1 then
      some (isValidTermCode (L := L) (α := α) n q.unpair.1 &&
        isValidTermCode (L := L) (α := α) n q.unpair.2)
    else if m % 4 = 2 then
      Option.casesOn (motive := fun _ ↦ Option Bool)
        (Encodable.decode₂ (Σ l, L.Relations l) q.unpair.1) (some false) fun s ↦
      Option.casesOn (motive := fun _ ↦ Option Bool)
        (Encodable.decode₂ (List ℕ) q.unpair.2) (some false) fun xs ↦
        some (decide (xs.length = s.1) && xs.all (isValidTermCode (L := L) (α := α) n))
    else if m % 4 = 3 then
      some ((res[0]?).getD false && (res[1]?).getD false)
    else
      some ((res[0]?).getD false)

/-- `validBFStep` is primitive recursive. -/
private theorem primrec_validBFStep [Primcodable α] [Primcodable (Σ l, L.Functions l)]
    [Primcodable (Σ l, L.Relations l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    Primrec₂ (validBFStep (L := L) (α := α)) := by
  have hterm : Primrec₂ (isValidTermCode (L := L) (α := α)) := primrec_isValidTermCode L hf
  have hp1 : Primrec (fun x : (ℕ × ℕ) × List Bool ↦ x.1.1) := Primrec.fst.comp Primrec.fst
  have hp2 : Primrec (fun x : (ℕ × ℕ) × List Bool ↦ x.1.2) := Primrec.snd.comp Primrec.fst
  have hq : Primrec (fun x : (ℕ × ℕ) × List Bool ↦ (x.1.2 - 1) / 4) :=
    Primrec.nat_div.comp (Primrec.nat_sub.comp hp2 (Primrec.const 1)) (Primrec.const 4)
  have hm4 : Primrec (fun x : (ℕ × ℕ) × List Bool ↦ x.1.2 % 4) :=
    Primrec.nat_mod.comp hp2 (Primrec.const 4)
  have hq1 : Primrec (fun x : (ℕ × ℕ) × List Bool ↦ ((x.1.2 - 1) / 4).unpair.1) :=
    Primrec.fst.comp (Primrec.unpair.comp hq)
  have hq2 : Primrec (fun x : (ℕ × ℕ) × List Bool ↦ ((x.1.2 - 1) / 4).unpair.2) :=
    Primrec.snd.comp (Primrec.unpair.comp hq)
  have hrel : Primrec (fun x : (ℕ × ℕ) × List Bool ↦
      Option.casesOn (motive := fun _ ↦ Option Bool)
        (Encodable.decode₂ (Σ l, L.Relations l) ((x.1.2 - 1) / 4).unpair.1) (some false) fun s ↦
      Option.casesOn (motive := fun _ ↦ Option Bool)
        (Encodable.decode₂ (List ℕ) ((x.1.2 - 1) / 4).unpair.2) (some false) fun xs ↦
      some (decide (xs.length = s.1) && xs.all (isValidTermCode (L := L) (α := α) x.1.1))) := by
    refine Primrec.option_casesOn (Primrec.decode₂.comp hq1) (Primrec.const (some false)) ?_
    refine Primrec.option_casesOn (Primrec.decode₂.comp (hq2.comp Primrec.fst))
      (Primrec.const (some false)) ?_
    have hbeq : Primrec (fun y : (((ℕ × ℕ) × List Bool) × (Σ l, L.Relations l)) × List ℕ ↦
        decide (y.2.length = y.1.2.1)) :=
      (Primrec.beq.comp (Primrec.list_length.comp Primrec.snd)
        (hr.comp (Primrec.snd.comp Primrec.fst))).of_eq fun y ↦ by
        by_cases h : y.2.length = y.1.2.1 <;> simp [h]
    have hyn : Primrec (fun z :
        ((((ℕ × ℕ) × List Bool) × (Σ l, L.Relations l)) × List ℕ) × ℕ ↦ z.1.1.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
    have hall : Primrec (fun y : (((ℕ × ℕ) × List Bool) × (Σ l, L.Relations l)) × List ℕ ↦
        y.2.all (isValidTermCode (L := L) (α := α) y.1.1.1.1)) :=
      Primrec.list_all Primrec.snd (hterm.comp hyn Primrec.snd)
    exact Primrec.option_some.comp (primrec_bool_and.comp hbeq hall)
  have hcase1 : Primrec (fun x : (ℕ × ℕ) × List Bool ↦
      some (isValidTermCode (L := L) (α := α) x.1.1 ((x.1.2 - 1) / 4).unpair.1 &&
        isValidTermCode (L := L) (α := α) x.1.1 ((x.1.2 - 1) / 4).unpair.2)) :=
    Primrec.option_some.comp (primrec_bool_and.comp (hterm.comp hp1 hq1) (hterm.comp hp1 hq2))
  have hcase3 : Primrec (fun x : (ℕ × ℕ) × List Bool ↦
      some ((x.2[0]?).getD false && (x.2[1]?).getD false)) :=
    Primrec.option_some.comp (primrec_bool_and.comp
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp Primrec.snd (Primrec.const 0)) (Primrec.const false))
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp Primrec.snd (Primrec.const 1)) (Primrec.const false)))
  have hcase4 : Primrec (fun x : (ℕ × ℕ) × List Bool ↦ some ((x.2[0]?).getD false)) :=
    Primrec.option_some.comp
      (Primrec.option_getD.comp
        (Primrec.list_getElem?.comp Primrec.snd (Primrec.const 0)) (Primrec.const false))
  unfold validBFStep
  refine Primrec.ite (Primrec.eq.comp hp2 (Primrec.const 0)) (Primrec.const (some true)) ?_
  refine Primrec.ite (Primrec.eq.comp hm4 (Primrec.const 1)) hcase1 ?_
  refine Primrec.ite (Primrec.eq.comp hm4 (Primrec.const 2)) hrel ?_
  exact Primrec.ite (Primrec.eq.comp hm4 (Primrec.const 3)) hcase3 hcase4

variable (L)

/-- `isValidBFCode` is primitive recursive. -/
theorem primrec_isValidBFCode [Primcodable α] [Primcodable (Σ l, L.Functions l)]
    [Primcodable (Σ l, L.Relations l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ)) :
    Primrec (isValidBFCode (L := L) (α := α)) := by
  refine Primrec.nat_omega_rec' (isValidBFCode (L := L) (α := α)) Primrec.snd
    primrec_validBFChildren (primrec_validBFStep (L := L) (α := α) hf hr) ?_ ?_
  · intro ⟨n, m⟩ p' hp'
    unfold validBFChildren at hp'
    dsimp only at hp'
    split_ifs at hp' with hm0 hm1 hm2 hm3
    · cases hp'
    · cases hp'
    · cases hp'
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      have hq_lt : (m - 1) / 4 < m := by omega
      rcases hp' with rfl | rfl
      · have hle : ((m - 1) / 4).unpair.1 ≤ (m - 1) / 4 := by
          simpa only [Nat.pair_unpair] using
            Nat.left_le_pair ((m - 1) / 4).unpair.1 ((m - 1) / 4).unpair.2
        exact lt_of_le_of_lt hle hq_lt
      · have hle : ((m - 1) / 4).unpair.2 ≤ (m - 1) / 4 := by
          simpa only [Nat.pair_unpair] using
            Nat.right_le_pair ((m - 1) / 4).unpair.1 ((m - 1) / 4).unpair.2
        exact lt_of_le_of_lt hle hq_lt
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hp'
      subst hp'
      dsimp only
      omega
  · intro ⟨n, m⟩
    unfold validBFStep validBFChildren isValidBFCode
    dsimp only
    rw [decodeBF]
    by_cases hm0 : m = 0
    · simp only [hm0, ↓reduceIte, ↓reduceDIte, Option.isSome_some]
    · simp only [hm0, ↓reduceIte, ↓reduceDIte]
      by_cases hm1 : m % 4 = 1
      · simp only [hm1, ↓reduceIte]
        dsimp only [isValidTermCode]
        cases decodeTerm (L := L) (α := α) n ((m - 1) / 4).unpair.1 <;>
          cases decodeTerm (L := L) (α := α) n ((m - 1) / 4).unpair.2 <;> rfl
      · simp only [hm1, ↓reduceIte]
        by_cases hm2 : m % 4 = 2
        · simp only [hm2, ↓reduceIte]
          cases hR : Encodable.decode₂ (Σ l, L.Relations l) ((m - 1) / 4).unpair.1 with
          | none => simp only [Option.isSome_none]
          | some sR =>
            rcases sR with ⟨l, R⟩
            cases hxs : Encodable.decode₂ (List ℕ) ((m - 1) / 4).unpair.2 with
            | none => simp only [Option.isSome_none]
            | some xs =>
              simp only [Option.some.injEq]
              by_cases hlen : xs.length = l
              · rw [dite_eq_left hlen]
                simp only [hlen, decide_true, Bool.true_and]
                by_cases hall : ∀ i : Fin l,
                    (decodeTerm (L := L) (α := α) n (xs[i.1]'(hlen.symm ▸ i.2))).isSome
                · rw [dite_eq_left hall, Option.isSome_some, List.all_eq_true]
                  intro x hx
                  obtain ⟨idx, hidx, rfl⟩ := List.getElem_of_mem hx
                  exact hall ⟨idx, hlen ▸ hidx⟩
                · rw [dite_eq_right hall, Option.isSome_none, Bool.eq_false_iff]
                  intro hall_list
                  apply hall
                  intro i
                  exact List.all_eq_true.1 hall_list _ (List.getElem_mem (hlen.symm ▸ i.2))
              · rw [dite_eq_right hlen]
                simp only [hlen, decide_false, Bool.false_and, Option.isSome_none]
        · simp only [hm2, ↓reduceIte]
          by_cases hm3 : m % 4 = 3
          · simp only [hm3, ↓reduceIte, List.map_cons, List.map_nil, List.getElem?_cons_zero,
              List.getElem?_cons_succ, Option.getD_some]
            cases decodeBF (L := L) (α := α) n ((m - 1) / 4).unpair.1 <;>
              cases decodeBF (L := L) (α := α) n ((m - 1) / 4).unpair.2 <;> rfl
          · simp only [hm3, ↓reduceIte, List.map_cons, List.map_nil, List.getElem?_cons_zero,
              Option.getD_some, Option.isSome_map]

/-- General `Primcodable` instance for `L.BoundedFormula α n` over any first-order language `L`
with primcodable function and relation symbols and primitive recursive arity projections. -/
@[instance_reducible]
def primcodableBoundedFormula [Primcodable α] [Primcodable (Σ l, L.Functions l)]
    [Primcodable (Σ l, L.Relations l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ))
    {n : ℕ} : Primcodable (L.BoundedFormula α n) :=
  let _ : Encodable (L.BoundedFormula α n) := encodableBoundedFormula
  { prim := by
      have hv : Primrec (fun m : ℕ ↦ isValidBFCode (L := L) (α := α) (n, m)) :=
        (primrec_isValidBFCode L hf hr).comp (Primrec.pair (Primrec.const n) Primrec.id)
      have hite : Primrec (fun m : ℕ ↦
          if isValidBFCode (L := L) (α := α) (n, m) then m + 1 else 0) :=
        Primrec.ite (Primrec.eq.comp hv (Primrec.const true)) Primrec.succ (Primrec.const 0)
      refine Primrec.nat_iff.1 (hite.of_eq fun m ↦ ?_)
      change (if (decodeBF (L := L) (α := α) n m).isSome = true then m + 1 else 0) =
        Encodable.encode (decodeBF (L := L) (α := α) n m)
      cases hd : decodeBF (L := L) (α := α) n m with
      | none => simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte,
          Encodable.encode_none]
      | some φ =>
        simp only [Option.isSome_some, ↓reduceIte, Encodable.encode_some]
        change m + 1 = codeBF φ + 1
        rw [codeBF_of_decodeBF hd] }

/-- Under `primcodableBoundedFormula`, `encode φ = codeBF φ`. -/
theorem encode_eq_codeBF [Primcodable α] [Primcodable (Σ l, L.Functions l)]
    [Primcodable (Σ l, L.Relations l)]
    (hf : Primrec (Sigma.fst : (Σ l, L.Functions l) → ℕ))
    (hr : Primrec (Sigma.fst : (Σ l, L.Relations l) → ℕ))
    {n : ℕ} (φ : L.BoundedFormula α n) :
    @Encodable.encode _ (primcodableBoundedFormula L hf hr).toEncodable φ = codeBF φ := by rfl

end SyntaxCode

end Papers.arxiv_2411_08874
