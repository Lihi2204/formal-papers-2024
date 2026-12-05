module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noga Alon, Baruch Schieber, "Optimal
   Preprocessing for Answering On-Line Product Queries", arXiv:2406.06321,
   https://arxiv.org/abs/2406.06321. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_06321.Hierarchy
public import Papers.arxiv_2406_06321.Model
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Linear Product Building Blocks & Base Schemes (`main.tex`, Section 2.1)

This module provides reusable straight-line preprocessing combinators together with the base
Linear Product schemes of Section 2.1 (`main.tex`, lines 447–495, 606–617) of Alon and Schieber
(`arXiv:2406.06321`).

## Main definitions & results

* `Papers.arxiv_2406_06321.MultiProg` and `Papers.arxiv_2406_06321.buildMultiProg`:
  concatenation of a `Fin q`-indexed family of `PrepProgram`s with exact summed size.
* `Papers.arxiv_2406_06321.prefixSuffixProg`, `prefixIdx`, `suffixIdx`: `3 * n`-step prefix
  and suffix precomputation building block.
* `Papers.arxiv_2406_06321.linearSchemeOne`: 1-step naive scheme of exact size
  `n * (n + 1) / 2` (`main.tex`, lines 454–457).
* `Papers.arxiv_2406_06321.linearSchemeTwo`: 2-step midpoint divide-and-conquer scheme of size
  `≤ 3 * n * Nat.clog 2 n + n` (`main.tex`, lines 459–479).
* `Papers.arxiv_2406_06321.linearSchemeTwoPow2`: 2-step power-of-two split scheme with
  `≤ 3 * n * Nat.clog 2 n + n` size and explicit highest-differing-bit (`Nat.log 2 (i ^^^ j)`)
  retrieval (`main.tex`, lines 481–495).
* `Papers.arxiv_2406_06321.linearSchemeBalancedTree`: simple balanced binary tree linear-size
  scheme with `prog.size ≤ 2 * n - 1` and `≤ max 1 (2 * Nat.clog 2 n)` steps (`main.tex`,
  lines 606–617).
-/

public section

namespace Papers.arxiv_2406_06321

/-! ### Helper Lemmas for Input Remapping and Index Casting -/

private theorem eval_cast_prog {V S : Type*} [Semigroup S] {P Q : PrepProgram V}
    (h : P = Q) (s : V → S) (t : Fin P.size) :
    Q.eval s (Fin.cast (congrArg PrepProgram.size h) t) = P.eval s t := by
  subst h
  rfl

/-- Congruence for `rangeProd` across equal endpoint indices. -/
theorem rangeProd_congr {S : Type*} [Semigroup S] {n : ℕ} (s : Fin n → S)
    {i₁ i₂ j₁ j₂ : Fin n} (hi : i₁ = i₂) (hj : j₁ = j₂) (h₁ : i₁ ≤ j₁) (h₂ : i₂ ≤ j₂) :
    rangeProd s i₁ j₁ h₁ = rangeProd s i₂ j₂ h₂ := by
  subst hi
  subst hj
  rfl

/-- Evaluating a remapped preprocessing program on `FreeSemigroup.of` agrees with lifting the
input map through `FreeSemigroup.lift`. -/
theorem eval_mapInput_free {V W : Type*} (f : V → W) (P : PrepProgram V)
    (t : Fin P.size) :
    (P.mapInput f).eval FreeSemigroup.of t =
      FreeSemigroup.lift (FreeSemigroup.of ∘ f) (P.eval FreeSemigroup.of t) := by
  rcases t with ⟨k, hk⟩
  have h1 : (P.mapInput f).eval FreeSemigroup.of ⟨k, hk⟩ =
      P.eval (FreeSemigroup.of ∘ f) ⟨k, hk⟩ :=
    P.eval_mapInput f FreeSemigroup.of ⟨k, hk⟩
  let g : FreeSemigroup V →ₙ* FreeSemigroup W := FreeSemigroup.lift (FreeSemigroup.of ∘ f)
  have hg : FreeSemigroup.of ∘ f = g ∘ FreeSemigroup.of := by funext v; simp [g]
  exact h1.trans (by rw [hg]; exact P.eval_map g FreeSemigroup.of ⟨k, hk⟩)

/-- Lifting a slice `rangeProd` on `Fin len` into `Fin n` via `offset + ·`. -/
theorem rangeProd_lift_slice {n len offset : ℕ} (hlen : offset + len ≤ n)
    (a b : Fin len) (h : a ≤ b) :
    FreeSemigroup.lift
        (FreeSemigroup.of ∘ fun t : Fin len ↦ (⟨offset + t.1, by omega⟩ : Fin n))
        (rangeProd FreeSemigroup.of a b h) =
      rangeProd FreeSemigroup.of ⟨offset + a.1, by omega⟩ ⟨offset + b.1, by omega⟩
        (Nat.add_le_add_left h offset) := by
  let emb : Fin len → Fin n := fun t ↦ ⟨offset + t.1, by omega⟩
  let g : FreeSemigroup (Fin len) →ₙ* FreeSemigroup (Fin n) :=
    FreeSemigroup.lift (FreeSemigroup.of ∘ emb)
  have hg : FreeSemigroup.of ∘ emb = g ∘ FreeSemigroup.of := by funext t; simp [g]
  rw [← rangeProd_map g FreeSemigroup.of a b h, ← hg]
  exact rangeProd_slice hlen FreeSemigroup.of a b h

/-! ### Concatenation of Indexed Preprocessing Programs -/

/-- Concatenation of a `Fin q`-indexed family of preprocessing programs over `V`,
preserving every register evaluation on `FreeSemigroup V`. -/
structure MultiProg {V : Type*} (q : ℕ) (P : Fin q → PrepProgram V) where
  /-- The combined preprocessing program. -/
  prog : PrepProgram V
  /-- Exact size equals the sum of component sizes. -/
  size_eq : prog.size = ∑ b : Fin q, (P b).size
  /-- Register inclusion from component `b` into `prog`. -/
  idx : ∀ (b : Fin q), Fin (P b).size → Fin prog.size
  /-- Evaluation preservation on `FreeSemigroup V`. -/
  eval_idx : ∀ (b : Fin q) (t : Fin (P b).size),
    prog.eval FreeSemigroup.of (idx b t) = (P b).eval FreeSemigroup.of t

/-- Build the concatenated `MultiProg` for any `Fin q`-indexed family of preprocessing programs. -/
def buildMultiProg {V : Type*} :
    ∀ (q : ℕ) (P : Fin q → PrepProgram V), MultiProg q P
  | 0, _ =>
    { prog := PrepProgram.empty V
      size_eq := by simp [PrepProgram.empty]
      idx := fun b ↦ b.elim0
      eval_idx := fun b ↦ b.elim0 }
  | q + 1, P =>
    let rest := buildMultiProg q (fun b : Fin q ↦ P b.castSucc)
    let lastP := P (Fin.last q)
    { prog := rest.prog.append lastP
      size_eq := by
        change rest.prog.size + lastP.size = ∑ b : Fin (q + 1), (P b).size
        rw [rest.size_eq, Fin.sum_univ_castSucc]
      idx := fun b t ↦
        if h : b.1 < q then
          have hb : P b = P (⟨b.1, h⟩ : Fin q).castSucc := by congr 1
          PrepProgram.appendLeft (rest.idx ⟨b.1, h⟩ (Fin.cast (congrArg PrepProgram.size hb) t))
        else
          have hb : P b = lastP := by
            dsimp only [lastP]
            congr 1; ext; simp [Fin.last]; omega
          PrepProgram.appendRight (Fin.cast (congrArg PrepProgram.size hb) t)
      eval_idx := fun b t ↦ by
        by_cases h : b.1 < q
        · simp only [h, ↓reduceDIte]
          rw [PrepProgram.eval_appendLeft, rest.eval_idx]
          exact eval_cast_prog (by congr 1) FreeSemigroup.of t
        · simp only [h, ↓reduceDIte]
          rw [PrepProgram.eval_appendRight]
          exact eval_cast_prog (by dsimp only [lastP]; congr 1; ext; simp [Fin.last]; omega)
            FreeSemigroup.of t }

/-! ### Prefix and Suffix Precomputation Building Block -/

/-- A `3 * n`-step straight-line program over `Fin n` computing all inputs `s_i` (`0 ≤ i < n`),
all prefix products `s_0 ∘ ⋯ ∘ s_j` (`n ≤ n + j < 2n`), and all suffix products
`s_{n - 1 - d} ∘ ⋯ ∘ s_{n - 1}` (`2n ≤ 2n + d < 3n`). -/
@[expose] def prefixSuffixProg (n : ℕ) : PrepProgram (Fin n) where
  size := 3 * n
  op t :=
    if h1 : t.1 < n then .input ⟨t.1, h1⟩
    else if h2 : t.1 < 2 * n then
      if h0 : t.1 = n then .input ⟨0, by omega⟩
      else .mul ⟨t.1 - 1, by omega⟩ ⟨t.1 - n, by omega⟩
    else
      if h0 : t.1 = 2 * n then .input ⟨n - 1, by omega⟩
      else .mul ⟨n - 1 - (t.1 - 2 * n), by omega⟩ ⟨t.1 - 1, by omega⟩

/-- The prefix/suffix table program on `n` elements has size `3 * n`. -/
@[simp]
theorem prefixSuffixProg_size (n : ℕ) : (prefixSuffixProg n).size = 3 * n := by rfl

/-- Register index of the prefix product `s_0 ∘ ⋯ ∘ s_j` in `prefixSuffixProg n`. -/
@[expose] def prefixIdx {n : ℕ} (j : Fin n) : Fin (prefixSuffixProg n).size :=
  ⟨n + j.1, by simp only [prefixSuffixProg]; omega⟩

/-- Register index of the suffix product `s_i ∘ ⋯ ∘ s_{n - 1}` in `prefixSuffixProg n`. -/
@[expose] def suffixIdx {n : ℕ} (i : Fin n) : Fin (prefixSuffixProg n).size :=
  ⟨2 * n + (n - 1 - i.1), by simp only [prefixSuffixProg]; omega⟩

private theorem eval_prefixSuffixProg_input {S : Type*} [Semigroup S] {n : ℕ}
    (s : Fin n → S) (i : Fin n) :
    (prefixSuffixProg n).eval s ⟨i.1, by simp only [prefixSuffixProg]; omega⟩ = s i := by
  apply PrepProgram.eval_input
  simp [prefixSuffixProg, i.2]

/-- Correctness of prefix registers in `prefixSuffixProg n`. -/
theorem eval_prefixIdx {S : Type*} [Semigroup S] {n : ℕ} (s : Fin n → S) (j : Fin n) :
    (prefixSuffixProg n).eval s (prefixIdx j) =
      rangeProd s ⟨0, lt_of_le_of_lt (Nat.zero_le _) j.2⟩ j (Nat.zero_le j.1) := by
  rcases j with ⟨k, hk⟩
  induction k with
  | zero =>
    have hlt2 : n < 2 * n := by omega
    have hop : (prefixSuffixProg n).op (prefixIdx ⟨0, hk⟩) = .input ⟨0, hk⟩ := by
      simp [prefixSuffixProg, prefixIdx, hlt2]
    rw [PrepProgram.eval_input _ _ hop, rangeProd_self]
  | succ k ih =>
    have hlt1 : ¬ (n + (k + 1) < n) := by omega
    have hlt2 : n + (k + 1) < 2 * n := by omega
    have hne : n + (k + 1) ≠ n := by omega
    have hop : (prefixSuffixProg n).op (prefixIdx ⟨k + 1, hk⟩) =
        .mul ⟨n + k, by simp only [prefixIdx]; omega⟩
          ⟨k + 1, by simp only [prefixIdx]; omega⟩ := by
      simp only [prefixSuffixProg, prefixIdx, hlt1, ↓reduceDIte, hlt2, hne]
      congr 1; ext; dsimp only; omega
    rw [PrepProgram.eval_mul _ _ hop]
    have h1 := ih (by omega)
    have h2 := eval_prefixSuffixProg_input s ⟨k + 1, hk⟩
    have heq1 : (⟨n + k, by simp only [prefixSuffixProg]; omega⟩ :
        Fin (prefixSuffixProg n).size) = prefixIdx ⟨k, by omega⟩ := rfl
    rw [heq1, h1, h2]
    exact rangeProd_succ_right s (Nat.zero_le k) hk

/-- Correctness of suffix registers in `prefixSuffixProg n`. -/
theorem eval_suffixIdx {S : Type*} [Semigroup S] {n : ℕ} (s : Fin n → S) (i : Fin n) :
    (prefixSuffixProg n).eval s (suffixIdx i) =
      rangeProd s i ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.2) Nat.zero_lt_one⟩
        (Nat.le_sub_one_of_lt i.2) := by
  have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le _) i.2
  have hlast_lt : n - 1 < n := Nat.sub_lt hn_pos Nat.zero_lt_one
  obtain ⟨d, hd⟩ : ∃ d, n - 1 - i.1 = d := ⟨n - 1 - i.1, rfl⟩
  induction d generalizing i with
  | zero =>
    have hi : i = ⟨n - 1, hlast_lt⟩ := by ext; dsimp only; omega
    subst hi
    have hlt1 : ¬ (2 * n < n) := by omega
    have hop : (prefixSuffixProg n).op (suffixIdx ⟨n - 1, hlast_lt⟩) =
        .input ⟨n - 1, hlast_lt⟩ := by
      simp [prefixSuffixProg, suffixIdx, hlt1]
    rw [PrepProgram.eval_input _ _ hop, rangeProd_self]
  | succ d ih =>
    have hlt1 : ¬ (2 * n + (n - 1 - i.1) < n) := by omega
    have hlt2 : ¬ (2 * n + (n - 1 - i.1) < 2 * n) := by omega
    have hne : 2 * n + (n - 1 - i.1) ≠ 2 * n := by omega
    have hop : (prefixSuffixProg n).op (suffixIdx i) =
        .mul ⟨i.1, by simp only [suffixIdx]; omega⟩
          ⟨2 * n + d, by simp only [suffixIdx]; omega⟩ := by
      simp only [prefixSuffixProg, suffixIdx, hlt1, ↓reduceDIte, hlt2, hne]
      congr 1 <;> (ext; dsimp only; omega)
    rw [PrepProgram.eval_mul _ _ hop]
    let next : Fin n := ⟨i.1 + 1, by omega⟩
    have h1 := eval_prefixSuffixProg_input s i
    have h2 := ih next (by dsimp [next]; omega)
    have heq2 : (⟨2 * n + d, by simp only [prefixSuffixProg]; omega⟩ :
        Fin (prefixSuffixProg n).size) = suffixIdx next := by
      ext
      simp only [suffixIdx, next]
      omega
    rw [heq2, h1, h2]
    exact rangeProd_succ_left s (j := ⟨n - 1, hlast_lt⟩) (by change i.1 + 1 ≤ n - 1; omega)

/-! ### 1-Step Naive Algorithm (`main.tex`, lines 454–457) -/

private structure OneStepData (n : ℕ) where
  prog : PrepProgram (Fin n)
  size_eq : prog.size = n * (n + 1) / 2
  idx : ∀ (i j : Fin n), i ≤ j → Fin prog.size
  eval_idx : ∀ (i j : Fin n) (h : i ≤ j),
    prog.eval FreeSemigroup.of (idx i j h) = rangeProd FreeSemigroup.of i j h

/-- Inductive step for `oneStepAux`. -/
private def oneStepStep (n : ℕ) (prev : OneStepData n) : OneStepData (n + 1) := by
  let P := prev.prog
  let base : PrepProgram (Fin (n + 1)) :=
    (P.mapInput Fin.castSucc).snocInput (Fin.last n)
  have hbase_old : ∀ (i j : Fin n) (h : i ≤ j),
      base.eval FreeSemigroup.of ⟨(prev.idx i j h).1, Nat.lt_succ_of_lt (prev.idx i j h).2⟩ =
        rangeProd FreeSemigroup.of i.castSucc j.castSucc h := by
    intro i j h
    have h1 := (P.mapInput Fin.castSucc).eval_snocInput_castSucc (Fin.last n)
      FreeSemigroup.of (prev.idx i j h)
    have h2 := eval_mapInput_free Fin.castSucc P (prev.idx i j h)
    rw [h1, h2, prev.eval_idx i j h]
    have hsl := rangeProd_lift_slice (offset := 0) (len := n) (n := n + 1) (by omega) i j h
    have hf : (fun t : Fin n ↦ (⟨0 + t.1, by omega⟩ : Fin (n + 1))) = Fin.castSucc := by
      funext t; ext; simp [Fin.castSucc]
    rw [hf] at hsl
    have hi1 : (⟨0 + i.1, by omega⟩ : Fin (n + 1)) = i.castSucc := by ext; simp [Fin.castSucc]
    have hj1 : (⟨0 + j.1, by omega⟩ : Fin (n + 1)) = j.castSucc := by ext; simp [Fin.castSucc]
    exact hsl.trans (rangeProd_congr FreeSemigroup.of hi1 hj1 _ _)
  have hbase_last : base.eval FreeSemigroup.of ⟨P.size, Nat.lt_succ_self P.size⟩ =
      FreeSemigroup.of (Fin.last n) :=
    (P.mapInput Fin.castSucc).eval_snocInput_last (Fin.last n) FreeSemigroup.of
  have hbase_sz : base.size = prev.prog.size + 1 := rfl
  let final : PrepProgram (Fin (n + 1)) :=
    { size := base.size + n
      op := fun t ↦
        if h : t.1 < base.size then base.op ⟨t.1, h⟩
        else
          let r : Fin n := ⟨t.1 - base.size, by omega⟩
          let lastPrev : Fin n := ⟨n - 1, by omega⟩
          have hrl : r ≤ lastPrev := by
            change t.1 - base.size ≤ n - 1
            omega
          .mul ⟨(prev.idx r lastPrev hrl).1, by
              have := (prev.idx r lastPrev hrl).2
              omega⟩
            ⟨P.size, by
              have : P.size = prev.prog.size := rfl
              omega⟩ }
  have hfinal_base : ∀ (t : Fin base.size),
      final.eval FreeSemigroup.of ⟨t.1, Nat.lt_add_right n t.2⟩ =
        base.eval FreeSemigroup.of t := by
    intro ⟨k, hk⟩
    induction k using Nat.strongRecOn with
    | ind k ih =>
      have hop : final.op ⟨k, Nat.lt_add_right n hk⟩ = base.op ⟨k, hk⟩ := by
        simp [final, hk]
      cases h : base.op ⟨k, hk⟩ with
      | input v =>
        rw [PrepProgram.eval_input final _ (hop.trans h), PrepProgram.eval_input base _ h]
      | mul a b =>
        rw [PrepProgram.eval_mul final _ (hop.trans h), PrepProgram.eval_mul base _ h]
        exact congrArg₂ (· * ·)
          (ih a.1 a.2 (lt_trans a.2 hk)) (ih b.1 b.2 (lt_trans b.2 hk))
  refine
    { prog := final
      size_eq := by
        change P.size + 1 + n = (n + 1) * (n + 1 + 1) / 2
        rw [prev.size_eq]
        obtain ⟨q, hq⟩ := Nat.even_mul_succ_self n |>.two_dvd
        have hq2 : (n + 1) * (n + 1 + 1) = 2 * (q + (n + 1)) := by
          calc (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
            _ = 2 * q + 2 * (n + 1) := by rw [hq]
            _ = 2 * (q + (n + 1)) := by ring
        rw [hq, hq2]
        omega
      idx := fun i j h ↦
        if hj : j.1 < n then
          ⟨(prev.idx ⟨i.1, by omega⟩ ⟨j.1, hj⟩ h).1, by
            have := (prev.idx ⟨i.1, by omega⟩ ⟨j.1, hj⟩ h).2
            change _ < base.size + n
            omega⟩
        else if hi : i.1 < n then
          ⟨base.size + i.1, by change base.size + i.1 < base.size + n; omega⟩
        else
          ⟨P.size, by
            change P.size < base.size + n; have : P.size = prev.prog.size := rfl; omega⟩
      eval_idx := fun i j h ↦ by
        by_cases hj : j.1 < n
        · simp only [hj, ↓reduceDIte]
          have h1 := hfinal_base ⟨(prev.idx ⟨i.1, by omega⟩ ⟨j.1, hj⟩ h).1,
            Nat.lt_succ_of_lt (prev.idx ⟨i.1, by omega⟩ ⟨j.1, hj⟩ h).2⟩
          rw [h1, hbase_old]
          rfl
        · simp only [hj, ↓reduceDIte]
          have hj_eq : j = Fin.last n := by ext; simp [Fin.last]; omega
          subst hj_eq
          by_cases hi : i.1 < n
          · simp only [hi, ↓reduceDIte]
            have hge : ¬ (base.size + i.1 < base.size) := by omega
            let r : Fin n := ⟨i.1, hi⟩
            let lastPrev : Fin n := ⟨n - 1, by omega⟩
            have hrl : r ≤ lastPrev := by change i.1 ≤ n - 1; omega
            have hop : final.op
                ⟨base.size + i.1, by change base.size + i.1 < base.size + n; omega⟩ =
                .mul ⟨(prev.idx r lastPrev hrl).1, by
                    have := (prev.idx r lastPrev hrl).2
                    change (prev.idx r lastPrev hrl).1 < base.size + i.1
                    omega⟩
                  ⟨P.size, by
                    have : P.size = prev.prog.size := rfl
                    change P.size < base.size + i.1
                    omega⟩ := by
              simp only [final, hge, ↓reduceDIte]
              have hsub : base.size + i.1 - base.size = i.1 := Nat.add_sub_cancel_left _ _
              congr 1
              ext
              dsimp only
              congr 2
              ext
              exact hsub
            rw [PrepProgram.eval_mul final _ hop]
            have hleft := hfinal_base ⟨(prev.idx r lastPrev hrl).1,
              Nat.lt_succ_of_lt (prev.idx r lastPrev hrl).2⟩
            have hright := hfinal_base ⟨P.size, Nat.lt_succ_self P.size⟩
            rw [hleft, hbase_old r lastPrev hrl, hright, hbase_last]
            have hsplit := rangeProd_succ_right FreeSemigroup.of (i := r.castSucc)
              (j := lastPrev.castSucc) hrl (by simp [lastPrev]; omega)
            have hlast_eq : (⟨lastPrev.castSucc.1 + 1, by simp [lastPrev]; omega⟩ : Fin (n + 1)) =
                Fin.last n := by ext; simp [lastPrev, Fin.last]; omega
            have hi_eq : r.castSucc = i := by ext; rfl
            calc rangeProd FreeSemigroup.of r.castSucc lastPrev.castSucc hrl *
                    FreeSemigroup.of (Fin.last n)
                = rangeProd FreeSemigroup.of r.castSucc lastPrev.castSucc hrl *
                    FreeSemigroup.of ⟨lastPrev.castSucc.1 + 1, by simp [lastPrev]; omega⟩ := by
                  rw [hlast_eq]
              _ = rangeProd FreeSemigroup.of r.castSucc
                    ⟨lastPrev.castSucc.1 + 1, by simp [lastPrev]; omega⟩ _ := hsplit
              _ = rangeProd FreeSemigroup.of i (Fin.last n) h :=
                  rangeProd_congr FreeSemigroup.of hi_eq hlast_eq _ _
          · simp only [hi, ↓reduceDIte]
            have hi_eq : i = Fin.last n := by ext; simp [Fin.last]; omega
            subst hi_eq
            rw [hfinal_base ⟨P.size, Nat.lt_succ_self P.size⟩, hbase_last, rangeProd_self] }

/-- Auxiliary builder for the 1-step naive table of exact size `n * (n + 1) / 2`. -/
private def oneStepAux : ∀ n : ℕ, OneStepData n
  | 0 =>
    { prog := PrepProgram.empty (Fin 0)
      size_eq := by simp [PrepProgram.empty]
      idx := fun i ↦ i.elim0
      eval_idx := fun i ↦ i.elim0 }
  | n + 1 => oneStepStep n (oneStepAux n)

/-- The 1-step naive Linear Product preprocessing scheme (`main.tex`, lines 454–457),
with exact preprocessing size `n * (n + 1) / 2`. -/
def linearSchemeOne (n : ℕ) : LinearQueryScheme n 1 where
  prog := (oneStepAux n).prog
  plan i j h := [(oneStepAux n).idx i j h]
  plan_ne_nil _ _ _ := List.cons_ne_nil _ _
  plan_length_le _ _ _ := le_rfl
  correct_free i j h := by
    simp only [List.map_cons, List.map_nil, listProd_singleton]
    exact (oneStepAux n).eval_idx i j h

/-- Exact size of the 1-step Linear Product scheme: `n * (n + 1) / 2` (matching `P_1(n)`). -/
theorem linearSchemeOne_size (n : ℕ) : (linearSchemeOne n).prog.size = n * (n + 1) / 2 :=
  (oneStepAux n).size_eq

/-! ### 2-Step Divide-and-Conquer Schemes (`main.tex`, lines 459–495) -/

/-- Generic single-split 2-step combinator: splitting `Fin n` at any pivot `mid` with
`1 ≤ mid < n` combines two 2-step schemes on `[0, mid)` and `[mid, n)` with `prefixSuffixProg`
on both halves, adding `3 * n` preprocessing steps. -/
private def splitTwoCombine {n mid : ℕ} (hmid1 : 1 ≤ mid) (hmid2 : mid < n)
    (L : LinearQueryScheme mid 2) (R : LinearQueryScheme (n - mid) 2) :
    { S : LinearQueryScheme n 2 // S.prog.size = L.prog.size + R.prog.size + 3 * n } := by
  let embL : Fin mid → Fin n := fun t ↦ ⟨0 + t.1, by omega⟩
  let embR : Fin (n - mid) → Fin n := fun t ↦ ⟨mid + t.1, by omega⟩
  let PL : PrepProgram (Fin n) := L.prog.mapInput embL
  let PR : PrepProgram (Fin n) := R.prog.mapInput embR
  let PSuf : PrepProgram (Fin n) := (prefixSuffixProg mid).mapInput embL
  let PPref : PrepProgram (Fin n) := (prefixSuffixProg (n - mid)).mapInput embR
  let P1 : PrepProgram (Fin n) := PL.append PR
  let P2 : PrepProgram (Fin n) := PSuf.append PPref
  let P : PrepProgram (Fin n) := P1.append P2
  let liftL (t : Fin L.prog.size) : Fin P.size :=
    PrepProgram.appendLeft (P := P1) (Q := P2)
      (PrepProgram.appendLeft (P := PL) (Q := PR) (⟨t.1, t.2⟩ : Fin PL.size))
  let liftR (t : Fin R.prog.size) : Fin P.size :=
    PrepProgram.appendLeft (P := P1) (Q := P2)
      (PrepProgram.appendRight (P := PL) (Q := PR) (⟨t.1, t.2⟩ : Fin PR.size))
  let liftSuf (i : Fin mid) : Fin P.size :=
    PrepProgram.appendRight (P := P1) (Q := P2)
      (PrepProgram.appendLeft (P := PSuf) (Q := PPref)
        (⟨(suffixIdx i).1, (suffixIdx i).2⟩ : Fin PSuf.size))
  let liftPref (j : Fin (n - mid)) : Fin P.size :=
    PrepProgram.appendRight (P := P1) (Q := P2)
      (PrepProgram.appendRight (P := PSuf) (Q := PPref)
        (⟨(prefixIdx j).1, (prefixIdx j).2⟩ : Fin PPref.size))
  have hPsize : P.size = L.prog.size + R.prog.size + 3 * n := by
    change (L.prog.size + R.prog.size) + (3 * mid + 3 * (n - mid)) = _
    omega
  have hevalL : ∀ (t : Fin L.prog.size),
      P.eval FreeSemigroup.of (liftL t) = L.prog.eval (FreeSemigroup.of ∘ embL) t := by
    intro t
    dsimp only [P, liftL]
    rw [PrepProgram.eval_appendLeft P1 P2]
    dsimp only [P1]
    rw [PrepProgram.eval_appendLeft PL PR]
    exact L.prog.eval_mapInput embL FreeSemigroup.of t
  have hevalR : ∀ (t : Fin R.prog.size),
      P.eval FreeSemigroup.of (liftR t) = R.prog.eval (FreeSemigroup.of ∘ embR) t := by
    intro t
    dsimp only [P, liftR]
    rw [PrepProgram.eval_appendLeft P1 P2]
    dsimp only [P1]
    rw [PrepProgram.eval_appendRight PL PR]
    exact R.prog.eval_mapInput embR FreeSemigroup.of t
  have hevalSuf : ∀ (i : Fin mid),
      P.eval FreeSemigroup.of (liftSuf i) =
        rangeProd FreeSemigroup.of (embL i) ⟨mid - 1, by omega⟩
          (by change 0 + i.1 ≤ mid - 1; omega) := by
    intro i
    dsimp only [P, liftSuf]
    rw [PrepProgram.eval_appendRight P1 P2]
    dsimp only [P2]
    rw [PrepProgram.eval_appendLeft PSuf PPref]
    dsimp only [PSuf]
    rw [(prefixSuffixProg mid).eval_mapInput embL FreeSemigroup.of (suffixIdx i), eval_suffixIdx]
    have hsl := rangeProd_slice (n := n) (offset := 0) (len := mid) (by omega) FreeSemigroup.of i
      ⟨mid - 1, by omega⟩ (by change i.1 ≤ mid - 1; omega)
    have hm : (⟨0 + (mid - 1), by omega⟩ : Fin n) = ⟨mid - 1, by omega⟩ := by ext; simp
    exact hsl.trans (rangeProd_congr FreeSemigroup.of rfl hm _ _)
  have hevalPref : ∀ (j : Fin (n - mid)),
      P.eval FreeSemigroup.of (liftPref j) =
        rangeProd FreeSemigroup.of ⟨mid, hmid2⟩ (embR j)
          (by change mid ≤ mid + j.1; omega) := by
    intro j
    dsimp only [P, liftPref]
    rw [PrepProgram.eval_appendRight P1 P2]
    dsimp only [P2]
    rw [PrepProgram.eval_appendRight PSuf PPref]
    dsimp only [PPref]
    rw [(prefixSuffixProg (n - mid)).eval_mapInput embR FreeSemigroup.of (prefixIdx j),
      eval_prefixIdx]
    have hsl := rangeProd_slice (n := n) (offset := mid) (len := n - mid) (by omega)
      FreeSemigroup.of ⟨0, by omega⟩ j (Nat.zero_le j.1)
    have hm : (⟨mid + 0, by omega⟩ : Fin n) = ⟨mid, hmid2⟩ := by ext; simp
    exact hsl.trans (rangeProd_congr FreeSemigroup.of hm rfl _ _)
  refine ⟨{
    prog := P
    plan := fun i j h ↦
      if hj : j.1 < mid then
        (L.plan ⟨i.1, by omega⟩ ⟨j.1, hj⟩ h).map liftL
      else if hi : mid ≤ i.1 then
        (R.plan ⟨i.1 - mid, by omega⟩ ⟨j.1 - mid, by omega⟩
          (by change i.1 - mid ≤ j.1 - mid; omega)).map liftR
      else
        [liftSuf ⟨i.1, by omega⟩, liftPref ⟨j.1 - mid, by omega⟩]
    plan_ne_nil := fun i j h ↦ by
      by_cases hj : j.1 < mid
      · simp only [hj, ↓reduceDIte, ne_eq, List.map_eq_nil_iff]
        exact L.plan_ne_nil _ _ _
      · by_cases hi : mid ≤ i.1
        · simp only [hj, ↓reduceDIte, hi, ne_eq, List.map_eq_nil_iff]
          exact R.plan_ne_nil _ _ _
        · simp [hj, hi]
    plan_length_le := fun i j h ↦ by
      by_cases hj : j.1 < mid
      · simp only [hj, ↓reduceDIte, List.length_map]
        exact L.plan_length_le _ _ _
      · by_cases hi : mid ≤ i.1
        · simp only [hj, ↓reduceDIte, hi, List.length_map]
          exact R.plan_length_le _ _ _
        · simp [hj, hi]
    correct_free := fun i j h ↦ by
      by_cases hj : j.1 < mid
      · simp only [hj, ↓reduceDIte]
        have hmap :
            ((L.plan ⟨i.1, by omega⟩ ⟨j.1, hj⟩ h).map liftL).map (P.eval FreeSemigroup.of) =
            (L.plan ⟨i.1, by omega⟩ ⟨j.1, hj⟩ h).map (L.prog.eval (FreeSemigroup.of ∘ embL)) := by
          rw [List.map_map]
          apply List.map_congr_left
          intro t _
          exact hevalL t
        rw [listProd_congr hmap _ (by simp [L.plan_ne_nil]), L.correct (FreeSemigroup.of ∘ embL)]
        have hsl := rangeProd_slice (n := n) (offset := 0) (len := mid) (by omega) FreeSemigroup.of
          ⟨i.1, by omega⟩ ⟨j.1, hj⟩ h
        have hi_eq : (⟨0 + i.1, by omega⟩ : Fin n) = i := by ext; simp
        have hj_eq : (⟨0 + j.1, by omega⟩ : Fin n) = j := by ext; simp
        exact hsl.trans (rangeProd_congr FreeSemigroup.of hi_eq hj_eq _ _)
      · by_cases hi : mid ≤ i.1
        · simp only [hj, ↓reduceDIte, hi]
          have hsub : (⟨i.1 - mid, by omega⟩ : Fin (n - mid)) ≤ ⟨j.1 - mid, by omega⟩ := by
            change i.1 - mid ≤ j.1 - mid; omega
          have hmap :
              ((R.plan ⟨i.1 - mid, by omega⟩ ⟨j.1 - mid, by omega⟩ hsub).map liftR).map
                  (P.eval FreeSemigroup.of) =
              (R.plan ⟨i.1 - mid, by omega⟩ ⟨j.1 - mid, by omega⟩ hsub).map
                (R.prog.eval (FreeSemigroup.of ∘ embR)) := by
            rw [List.map_map]
            apply List.map_congr_left
            intro t _
            exact hevalR t
          rw [listProd_congr hmap _ (by simp [R.plan_ne_nil]), R.correct (FreeSemigroup.of ∘ embR)]
          have hsl := rangeProd_slice (n := n) (offset := mid) (len := n - mid) (by omega)
            FreeSemigroup.of ⟨i.1 - mid, by omega⟩ ⟨j.1 - mid, by omega⟩ hsub
          have hi_eq : (⟨mid + (i.1 - mid), by omega⟩ : Fin n) = i := by ext; dsimp only; omega
          have hj_eq : (⟨mid + (j.1 - mid), by omega⟩ : Fin n) = j := by ext; dsimp only; omega
          exact hsl.trans (rangeProd_congr FreeSemigroup.of hi_eq hj_eq _ _)
        · simp only [hj, ↓reduceDIte, hi, List.map_cons, List.map_nil]
          rw [listProd_cons_of_ne_nil _ (List.cons_ne_nil _ _), listProd_singleton,
            hevalSuf ⟨i.1, by omega⟩, hevalPref ⟨j.1 - mid, by omega⟩]
          have hsplit := rangeProd_split FreeSemigroup.of (i := i) (m := ⟨mid - 1, by omega⟩)
            (j := j) (by change i.1 ≤ mid - 1; omega) (by change mid - 1 + 1 ≤ j.1; omega)
          have hm_eq : (⟨(⟨mid - 1, by omega⟩ : Fin n).1 + 1, by
              change mid - 1 + 1 < n; omega⟩ : Fin n) = ⟨mid, hmid2⟩ := by
            ext; dsimp only; omega
          have hj_eq : embR ⟨j.1 - mid, by omega⟩ = j := by ext; simp [embR]; omega
          have hi_eq : embL ⟨i.1, by omega⟩ = i := by ext; simp [embL]
          simpa [hm_eq, hj_eq, hi_eq] using hsplit
  }, hPsize⟩

/-- Helper lemma: `Nat.clog 2 ((n + 1) / 2) + 1 = Nat.clog 2 n` for all `n ≥ 2`. -/
theorem clog_two_half_ceil_add_one {n : ℕ} (hn : 2 ≤ n) :
    Nat.clog 2 ((n + 1) / 2) + 1 = Nat.clog 2 n :=
  (Nat.clog_of_one_lt (b := 2) (n := n) (by decide) (by omega)).symm

/-- Auxiliary well-founded builder for the 2-step midpoint divide-and-conquer scheme. -/
private noncomputable def twoStepMidAux (n : ℕ) :
    { S : LinearQueryScheme n 2 // S.prog.size ≤ 3 * n * Nat.clog 2 n + n } :=
  WellFounded.fix Nat.lt_wfRel.wf
    (C := fun m ↦ { S : LinearQueryScheme m 2 // S.prog.size ≤ 3 * m * Nat.clog 2 m + m })
    (fun n ih ↦
      if hn : n ≤ 1 then
        ⟨{ prog := (linearSchemeOne n).prog
           plan := (linearSchemeOne n).plan
           plan_ne_nil := (linearSchemeOne n).plan_ne_nil
           plan_length_le := fun i j h ↦
             ((linearSchemeOne n).plan_length_le i j h).trans (by decide)
           correct_free := (linearSchemeOne n).correct_free },
         by
          rw [linearSchemeOne_size]
          have : n = 0 ∨ n = 1 := by omega
          rcases this with rfl | rfl <;> decide⟩
      else
        let mid := n / 2
        have hmid1 : 1 ≤ mid := by omega
        have hmid2 : mid < n := by omega
        have hrm : n - mid < n := by omega
        let L := ih mid hmid2
        let R := ih (n - mid) hrm
        let C := splitTwoCombine hmid1 hmid2 L.1 R.1
        ⟨C.1, by
          have hclog := clog_two_half_ceil_add_one (n := n) (by omega)
          have hL_clog : Nat.clog 2 mid ≤ Nat.clog 2 n - 1 := by
            have : Nat.clog 2 mid ≤ Nat.clog 2 ((n + 1) / 2) := Nat.clog_mono_right 2 (by omega)
            omega
          have hR_clog : Nat.clog 2 (n - mid) ≤ Nat.clog 2 n - 1 := by
            have : n - mid = (n + 1) / 2 := by omega
            rw [this]
            omega
          have h1 : L.1.prog.size ≤ 3 * mid * (Nat.clog 2 n - 1) + mid :=
            L.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (3 * mid) hL_clog) mid)
          have h2 : R.1.prog.size ≤ 3 * (n - mid) * (Nat.clog 2 n - 1) + (n - mid) :=
            R.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (3 * (n - mid)) hR_clog) (n - mid))
          have hsum : 3 * mid * (Nat.clog 2 n - 1) + 3 * (n - mid) * (Nat.clog 2 n - 1) + 3 * n =
              3 * n * Nat.clog 2 n := by
            have hsub : Nat.clog 2 n = (Nat.clog 2 n - 1) + 1 := by omega
            calc 3 * mid * (Nat.clog 2 n - 1) + 3 * (n - mid) * (Nat.clog 2 n - 1) + 3 * n
                = 3 * (mid + (n - mid)) * (Nat.clog 2 n - 1) + 3 * n := by ring
              _ = 3 * n * (Nat.clog 2 n - 1) + 3 * n := by rw [Nat.add_sub_of_le hmid2.le]
              _ = 3 * n * ((Nat.clog 2 n - 1) + 1) := by ring
              _ = 3 * n * Nat.clog 2 n := by rw [← hsub]
          rw [C.2]
          omega⟩) n

/-- The 2-step Linear Product preprocessing scheme via midpoint recursion (`main.tex`,
lines 459–479), with preprocessing size `≤ 3 * n * ⌈log₂ n⌉ + n = O(n log n)`. -/
noncomputable def linearSchemeTwo (n : ℕ) : LinearQueryScheme n 2 :=
  (twoStepMidAux n).1

/-- Size bound for `linearSchemeTwo`: `prog.size ≤ 3 * n * Nat.clog 2 n + n`. -/
theorem linearSchemeTwo_size_le (n : ℕ) :
    (linearSchemeTwo n).prog.size ≤ 3 * n * Nat.clog 2 n + n :=
  (twoStepMidAux n).2

/-- Auxiliary well-founded builder for the 2-step power-of-two split scheme (`main.tex`,
lines 481–495), splitting at `2 ^ Nat.log 2 (n - 1)` for `n ≥ 2`. -/
private noncomputable def twoStepPow2Aux (n : ℕ) :
    { S : LinearQueryScheme n 2 // S.prog.size ≤ 3 * n * Nat.clog 2 n + n } :=
  WellFounded.fix Nat.lt_wfRel.wf
    (C := fun m ↦ { S : LinearQueryScheme m 2 // S.prog.size ≤ 3 * m * Nat.clog 2 m + m })
    (fun n ih ↦
      if hn : n ≤ 1 then
        ⟨{ prog := (linearSchemeOne n).prog
           plan := (linearSchemeOne n).plan
           plan_ne_nil := (linearSchemeOne n).plan_ne_nil
           plan_length_le := fun i j h ↦
             ((linearSchemeOne n).plan_length_le i j h).trans (by decide)
           correct_free := (linearSchemeOne n).correct_free },
         by
          rw [linearSchemeOne_size]
          have : n = 0 ∨ n = 1 := by omega
          rcases this with rfl | rfl <;> decide⟩
      else
        let b := Nat.log 2 (n - 1)
        let mid := 2 ^ b
        have hmid1 : 1 ≤ mid := Nat.one_le_two_pow
        have hmid_le : mid ≤ n - 1 := Nat.pow_log_le_self 2 (by omega)
        have hmid2 : mid < n := by omega
        have hrm_le : n - mid ≤ mid := by
          have hlt : n - 1 < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) (n - 1)
          rw [pow_succ'] at hlt
          omega
        have hrm : n - mid < n := by omega
        let L := ih mid hmid2
        let R := ih (n - mid) hrm
        let C := splitTwoCombine hmid1 hmid2 L.1 R.1
        ⟨C.1, by
          have hclog_n : Nat.clog 2 n = b + 1 := by
            apply le_antisymm
            · rw [Nat.clog_le_iff_le_pow (by decide)]
              have hlt : n - 1 < 2 ^ (b + 1) := Nat.lt_pow_succ_log_self (by decide) (n - 1)
              omega
            · have : b < Nat.clog 2 n := (Nat.lt_clog_iff_pow_lt (by decide)).mpr hmid2
              omega
          have hL_clog : Nat.clog 2 mid ≤ b := (Nat.clog_le_iff_le_pow (by decide)).mpr le_rfl
          have hR_clog : Nat.clog 2 (n - mid) ≤ b := (Nat.clog_le_iff_le_pow (by decide)).mpr hrm_le
          have h1 : L.1.prog.size ≤ 3 * mid * b + mid :=
            L.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (3 * mid) hL_clog) mid)
          have h2 : R.1.prog.size ≤ 3 * (n - mid) * b + (n - mid) :=
            R.2.trans (Nat.add_le_add_right (Nat.mul_le_mul_left (3 * (n - mid)) hR_clog) (n - mid))
          have hsum : 3 * mid * b + 3 * (n - mid) * b + 3 * n = 3 * n * (b + 1) := by
            calc 3 * mid * b + 3 * (n - mid) * b + 3 * n
                = 3 * (mid + (n - mid)) * b + 3 * n := by ring
              _ = 3 * n * b + 3 * n := by rw [Nat.add_sub_of_le hmid2.le]
              _ = 3 * n * (b + 1) := by ring
          rw [C.2, hclog_n]
          omega⟩) n

/-- The 2-step power-of-two split Linear Product scheme (`main.tex`, lines 481–495),
with preprocessing size `≤ 3 * n * ⌈log₂ n⌉ + n`. -/
noncomputable def linearSchemeTwoPow2 (n : ℕ) : LinearQueryScheme n 2 :=
  (twoStepPow2Aux n).1

/-- Size bound for `linearSchemeTwoPow2`: `prog.size ≤ 3 * n * Nat.clog 2 n + n`. -/
theorem linearSchemeTwoPow2_size_le (n : ℕ) :
    (linearSchemeTwoPow2 n).prog.size ≤ 3 * n * Nat.clog 2 n + n :=
  (twoStepPow2Aux n).2

private theorem testBit_eq_false_of_lt_two_pow {x b : ℕ} (h : x < 2 ^ b) :
    x.testBit b = false := by
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt h]
  decide

private theorem testBit_eq_true_of_two_pow_le_lt {x b : ℕ}
    (h1 : 2 ^ b ≤ x) (h2 : x < 2 ^ (b + 1)) :
    x.testBit b = true := by
  have hdiv : x / 2 ^ b = 1 :=
    Nat.div_eq_of_lt_le (by simpa using h1) (by rw [pow_succ'] at h2; omega)
  rw [Nat.testBit_eq_decide_div_mod_eq, hdiv]
  decide

/-- Bit-level retrieval characterization (`main.tex`, lines 486–491): for `i < j < 2^(b + 1)`,
the pair `(i, j)` straddles the power-of-two midpoint `2^b` if and only if the highest differing
bit `Nat.log 2 (i ^^^ j)` equals `b`. -/
theorem straddles_two_pow_iff_log_xor {b i j : ℕ} (hij : i < j) (hj : j < 2 ^ (b + 1)) :
    (i < 2 ^ b ∧ 2 ^ b ≤ j) ↔ Nat.log 2 (i ^^^ j) = b := by
  have hxor_pos : i ^^^ j ≠ 0 := by
    intro h0
    have heq : i = j := Nat.eq_of_testBit_eq fun k ↦ by
      have hk := congrArg (fun m : ℕ ↦ m.testBit k) h0
      rw [Nat.testBit_xor, Nat.zero_testBit] at hk
      cases hi : i.testBit k <;> cases hj : j.testBit k <;> simp_all
    omega
  have hxor_lt : i ^^^ j < 2 ^ (b + 1) :=
    Nat.xor_lt_two_pow (lt_trans hij hj) hj
  have hlog_le : Nat.log 2 (i ^^^ j) ≤ b := by
    have : Nat.log 2 (i ^^^ j) < b + 1 := (Nat.log_lt_iff_lt_pow (by decide) hxor_pos).mpr hxor_lt
    omega
  constructor
  · rintro ⟨hi, hjge⟩
    apply le_antisymm hlog_le
    rw [Nat.le_log_iff_pow_le (by decide) hxor_pos]
    have hbit_i : i.testBit b = false := testBit_eq_false_of_lt_two_pow hi
    have hbit_j : j.testBit b = true := testBit_eq_true_of_two_pow_le_lt hjge hj
    have hbit_xor : (i ^^^ j).testBit b = true := by
      rw [Nat.testBit_xor, hbit_i, hbit_j]
      rfl
    exact Nat.ge_two_pow_of_testBit hbit_xor
  · intro hlog
    have hge : 2 ^ b ≤ i ^^^ j := (Nat.le_log_iff_pow_le (by decide) hxor_pos).mp hlog.ge
    have hbit_xor : (i ^^^ j).testBit b = true :=
      testBit_eq_true_of_two_pow_le_lt hge hxor_lt
    rw [Nat.testBit_xor] at hbit_xor
    by_cases hi : i < 2 ^ b
    · refine ⟨hi, ?_⟩
      have hbi : i.testBit b = false := testBit_eq_false_of_lt_two_pow hi
      rw [hbi, Bool.false_xor] at hbit_xor
      exact Nat.ge_two_pow_of_testBit hbit_xor
    · exfalso
      have hbi : i.testBit b = true :=
        testBit_eq_true_of_two_pow_le_lt (by omega) (lt_trans hij hj)
      have hbj : j.testBit b = true :=
        testBit_eq_true_of_two_pow_le_lt (by omega) hj
      rw [hbi, hbj] at hbit_xor
      exact Bool.false_ne_true hbit_xor

/-! ### Simple Balanced Binary Tree Linear Scheme (`main.tex`, lines 606–617) -/

/-- Internal state of the balanced binary tree (segment tree) preprocessing structure on `Fin n`
with `≤ 2 * n - 1` entries (`main.tex`, lines 606–617). -/
private structure SegTreeData (n : ℕ) where
  prog : PrepProgram (Fin n)
  size_le : prog.size ≤ 2 * n - 1
  root : 0 < n → Fin prog.size
  eval_root : ∀ (hn : 0 < n),
    prog.eval FreeSemigroup.of (root hn) =
      rangeProd FreeSemigroup.of ⟨0, hn⟩ ⟨n - 1, by omega⟩ (Nat.zero_le _)
  prefPlan : Fin n → List (Fin prog.size)
  pref_ne : ∀ j, prefPlan j ≠ []
  pref_len : ∀ j, (prefPlan j).length ≤ max 1 (Nat.clog 2 n)
  pref_corr : ∀ j,
    listProd ((prefPlan j).map (prog.eval FreeSemigroup.of)) (by simp [pref_ne j]) =
      rangeProd FreeSemigroup.of ⟨0, lt_of_le_of_lt (Nat.zero_le _) j.2⟩ j (Nat.zero_le j.1)
  sufPlan : Fin n → List (Fin prog.size)
  suf_ne : ∀ i, sufPlan i ≠ []
  suf_len : ∀ i, (sufPlan i).length ≤ max 1 (Nat.clog 2 n)
  suf_corr : ∀ i,
    listProd ((sufPlan i).map (prog.eval FreeSemigroup.of)) (by simp [suf_ne i]) =
      rangeProd FreeSemigroup.of i
        ⟨n - 1, Nat.sub_lt (lt_of_le_of_lt (Nat.zero_le _) i.2) Nat.zero_lt_one⟩
        (Nat.le_sub_one_of_lt i.2)
  queryPlan : ∀ (i j : Fin n), i ≤ j → List (Fin prog.size)
  query_ne : ∀ i j h, queryPlan i j h ≠ []
  query_len : ∀ i j h, (queryPlan i j h).length ≤ max 1 (2 * Nat.clog 2 n)
  query_corr : ∀ i j h,
    listProd ((queryPlan i j h).map (prog.eval FreeSemigroup.of)) (by simp [query_ne i j h]) =
      rangeProd FreeSemigroup.of i j h

private def combineSegTree {n : ℕ} (hn : 2 ≤ n)
    (L : SegTreeData (n / 2)) (R : SegTreeData (n - n / 2)) : SegTreeData n := by
  set mid : ℕ := n / 2
  have hmid_pos : 0 < mid := by omega
  have hmid_lt : mid < n := by omega
  have hrm_pos : 0 < n - mid := by omega
  let embL : Fin mid → Fin n := fun t ↦ ⟨0 + t.1, by omega⟩
  let embR : Fin (n - mid) → Fin n := fun t ↦ ⟨mid + t.1, by omega⟩
  let PL := L.prog.mapInput embL
  let PR := R.prog.mapInput embR
  let Pbase := PL.append PR
  let rL : Fin Pbase.size :=
    PrepProgram.appendLeft (P := PL) (Q := PR)
      (⟨(L.root hmid_pos).1, (L.root hmid_pos).2⟩ : Fin PL.size)
  let rR : Fin Pbase.size :=
    PrepProgram.appendRight (P := PL) (Q := PR)
      (⟨(R.root hrm_pos).1, (R.root hrm_pos).2⟩ : Fin PR.size)
  let P := Pbase.snocMul rL rR
  let liftL (t : Fin L.prog.size) : Fin P.size :=
    let idx := PrepProgram.appendLeft (P := PL) (Q := PR) (⟨t.1, t.2⟩ : Fin PL.size)
    ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩
  let liftR (t : Fin R.prog.size) : Fin P.size :=
    let idx := PrepProgram.appendRight (P := PL) (Q := PR) (⟨t.1, t.2⟩ : Fin PR.size)
    ⟨idx.1, Nat.lt_succ_of_lt idx.2⟩
  let rootIdx : Fin P.size := ⟨Pbase.size, Nat.lt_succ_self Pbase.size⟩
  have hclog_step := clog_two_half_ceil_add_one hn
  have hclog_L : Nat.clog 2 mid ≤ Nat.clog 2 n - 1 := by
    have : Nat.clog 2 mid ≤ Nat.clog 2 ((n + 1) / 2) := Nat.clog_mono_right 2 (by omega)
    omega
  have hclog_R : Nat.clog 2 (n - mid) ≤ Nat.clog 2 n - 1 := by
    have : n - mid = (n + 1) / 2 := by omega
    rw [this]; omega
  have hclog_pos : 1 ≤ Nat.clog 2 n := by omega
  have hevalL : ∀ (t : Fin L.prog.size),
      P.eval FreeSemigroup.of (liftL t) =
        FreeSemigroup.lift (FreeSemigroup.of ∘ embL) (L.prog.eval FreeSemigroup.of t) := by
    intro t
    dsimp only [P, liftL]
    rw [Pbase.eval_snocMul_castSucc rL rR FreeSemigroup.of
      (PrepProgram.appendLeft (P := PL) (Q := PR) (⟨t.1, t.2⟩ : Fin PL.size))]
    dsimp only [Pbase]
    rw [PrepProgram.eval_appendLeft PL PR FreeSemigroup.of (⟨t.1, t.2⟩ : Fin PL.size)]
    exact eval_mapInput_free embL L.prog t
  have hevalR : ∀ (t : Fin R.prog.size),
      P.eval FreeSemigroup.of (liftR t) =
        FreeSemigroup.lift (FreeSemigroup.of ∘ embR) (R.prog.eval FreeSemigroup.of t) := by
    intro t
    dsimp only [P, liftR]
    rw [Pbase.eval_snocMul_castSucc rL rR FreeSemigroup.of
      (PrepProgram.appendRight (P := PL) (Q := PR) (⟨t.1, t.2⟩ : Fin PR.size))]
    dsimp only [Pbase]
    rw [PrepProgram.eval_appendRight PL PR FreeSemigroup.of (⟨t.1, t.2⟩ : Fin PR.size)]
    exact eval_mapInput_free embR R.prog t
  have heval_rootL : P.eval FreeSemigroup.of (liftL (L.root hmid_pos)) =
      rangeProd FreeSemigroup.of ⟨0, by omega⟩ ⟨mid - 1, by omega⟩ (Nat.zero_le _) := by
    rw [hevalL, L.eval_root hmid_pos]
    have h := rangeProd_lift_slice (n := n) (offset := 0) (len := mid) (by omega) ⟨0, hmid_pos⟩
      ⟨mid - 1, by omega⟩ (Nat.zero_le _)
    exact h.trans (rangeProd_congr FreeSemigroup.of (by ext; simp) (by ext; simp) _ _)
  have heval_rootR : P.eval FreeSemigroup.of (liftR (R.root hrm_pos)) =
      rangeProd FreeSemigroup.of ⟨mid, hmid_lt⟩ ⟨n - 1, by omega⟩
        (by change mid ≤ n - 1; omega) := by
    rw [hevalR, R.eval_root hrm_pos]
    have h := rangeProd_lift_slice (n := n) (offset := mid) (len := n - mid) (by omega)
      ⟨0, hrm_pos⟩ ⟨n - mid - 1, by omega⟩ (Nat.zero_le _)
    have h1 : (⟨mid + 0, by omega⟩ : Fin n) = ⟨mid, hmid_lt⟩ := by ext; simp
    have h2 : (⟨mid + (n - mid - 1), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
      ext; dsimp only; omega
    exact h.trans (rangeProd_congr FreeSemigroup.of h1 h2 _ _)
  have heval_root : P.eval FreeSemigroup.of rootIdx =
      rangeProd FreeSemigroup.of ⟨0, by omega⟩ ⟨n - 1, by omega⟩ (Nat.zero_le _) := by
    dsimp only [P, rootIdx]
    rw [Pbase.eval_snocMul_last rL rR FreeSemigroup.of]
    have hl : Pbase.eval FreeSemigroup.of rL = P.eval FreeSemigroup.of (liftL (L.root hmid_pos)) :=
      (Pbase.eval_snocMul_castSucc rL rR FreeSemigroup.of rL).symm
    have hr : Pbase.eval FreeSemigroup.of rR = P.eval FreeSemigroup.of (liftR (R.root hrm_pos)) :=
      (Pbase.eval_snocMul_castSucc rL rR FreeSemigroup.of rR).symm
    rw [hl, hr, heval_rootL, heval_rootR]
    have hsplit := rangeProd_split (n := n) FreeSemigroup.of (i := ⟨0, by omega⟩)
      (m := ⟨mid - 1, by omega⟩) (j := ⟨n - 1, by omega⟩) (Nat.zero_le _)
      (by change mid - 1 + 1 ≤ n - 1; omega)
    have hm_eq : (⟨(⟨mid - 1, by omega⟩ : Fin n).1 + 1, by
        change mid - 1 + 1 < n; omega⟩ : Fin n) = ⟨mid, hmid_lt⟩ := by
      ext; dsimp only; omega
    simpa [hm_eq] using hsplit
  have hmapL : ∀ (M : List (Fin L.prog.size)) (hM : M ≠ []),
      listProd ((M.map liftL).map (P.eval FreeSemigroup.of)) (by simpa using hM) =
        FreeSemigroup.lift (FreeSemigroup.of ∘ embL)
          (listProd (M.map (L.prog.eval FreeSemigroup.of)) (by simpa using hM)) := by
    intro M hM
    have hm : (M.map liftL).map (P.eval FreeSemigroup.of) =
        (M.map (L.prog.eval FreeSemigroup.of)).map
          (FreeSemigroup.lift (FreeSemigroup.of ∘ embL)) := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro t _
      exact hevalL t
    rw [listProd_congr hm _ (by simp [hM]), listProd_map]
  have hmapR : ∀ (M : List (Fin R.prog.size)) (hM : M ≠ []),
      listProd ((M.map liftR).map (P.eval FreeSemigroup.of)) (by simpa using hM) =
        FreeSemigroup.lift (FreeSemigroup.of ∘ embR)
          (listProd (M.map (R.prog.eval FreeSemigroup.of)) (by simpa using hM)) := by
    intro M hM
    have hm : (M.map liftR).map (P.eval FreeSemigroup.of) =
        (M.map (R.prog.eval FreeSemigroup.of)).map
          (FreeSemigroup.lift (FreeSemigroup.of ∘ embR)) := by
      rw [List.map_map, List.map_map]
      apply List.map_congr_left
      intro t _
      exact hevalR t
    rw [listProd_congr hm _ (by simp [hM]), listProd_map]
  refine
    { prog := P
      size_le := by
        change L.prog.size + R.prog.size + 1 ≤ 2 * n - 1
        have hL := L.size_le
        have hR := R.size_le
        omega
      root := fun _ ↦ rootIdx
      eval_root := fun _ ↦ heval_root
      prefPlan := fun j ↦
        if hjend : j.1 = n - 1 then [rootIdx]
        else if hj : j.1 < mid then (L.prefPlan ⟨j.1, hj⟩).map liftL
        else liftL (L.root hmid_pos) :: (R.prefPlan ⟨j.1 - mid, by omega⟩).map liftR
      pref_ne := fun j ↦ by
        by_cases hjend : j.1 = n - 1
        · simp [hjend]
        · by_cases hj : j.1 < mid
          · simp only [hjend, ↓reduceDIte, hj, ne_eq, List.map_eq_nil_iff]
            exact L.pref_ne _
          · simp [hjend, hj]
      pref_len := fun j ↦ by
        by_cases hjend : j.1 = n - 1
        · simp [hjend]
        · by_cases hj : j.1 < mid
          · simp only [hjend, ↓reduceDIte, hj, List.length_map]
            have := L.pref_len ⟨j.1, hj⟩
            omega
          · simp only [hjend, ↓reduceDIte, hj, List.length_cons, List.length_map]
            have hclog_R_pos : 1 ≤ Nat.clog 2 (n - mid) := by
              have : 0 < Nat.clog 2 (n - mid) :=
                (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
              omega
            have := R.pref_len ⟨j.1 - mid, by omega⟩
            omega
      pref_corr := fun j ↦ by
        by_cases hjend : j.1 = n - 1
        · simp only [hjend, ↓reduceDIte, List.map_cons, List.map_nil, listProd_singleton]
          rw [heval_root]
          have hj_eq : (⟨n - 1, by omega⟩ : Fin n) = j := by ext; exact hjend.symm
          congr 1
        · by_cases hj : j.1 < mid
          · simp only [hjend, ↓reduceDIte, hj]
            rw [hmapL _ (L.pref_ne _), L.pref_corr]
            have hl := rangeProd_lift_slice (n := n) (offset := 0) (len := mid) (by omega)
              ⟨0, hmid_pos⟩ ⟨j.1, hj⟩ (Nat.zero_le _)
            have hj_eq : (⟨0 + j.1, by omega⟩ : Fin n) = j := by ext; simp
            exact hl.trans (rangeProd_congr FreeSemigroup.of (by ext; simp) hj_eq _ _)
          · simp only [hjend, ↓reduceDIte, hj, List.map_cons]
            rw [listProd_cons_of_ne_nil _ (by simp [R.pref_ne]), heval_rootL,
              hmapR _ (R.pref_ne _), R.pref_corr]
            have hr := rangeProd_lift_slice (n := n) (offset := mid) (len := n - mid) (by omega)
              ⟨0, hrm_pos⟩ ⟨j.1 - mid, by omega⟩ (Nat.zero_le _)
            have h2 : (⟨mid + (j.1 - mid), by omega⟩ : Fin n) = j := by ext; dsimp only; omega
            rw [hr]
            have hsplit := rangeProd_split FreeSemigroup.of (i := ⟨0, by omega⟩)
              (m := ⟨mid - 1, by omega⟩) (j := j) (Nat.zero_le _)
              (by change mid - 1 + 1 ≤ j.1; omega)
            have hm_eq : (⟨(⟨mid - 1, by omega⟩ : Fin n).1 + 1, by
                change mid - 1 + 1 < n; omega⟩ : Fin n) = ⟨mid + 0, by omega⟩ := by
              ext; dsimp only; omega
            simpa [hm_eq, h2] using hsplit
      sufPlan := fun i ↦
        if hi0 : i.1 = 0 then [rootIdx]
        else if hi : mid ≤ i.1 then (R.sufPlan ⟨i.1 - mid, by omega⟩).map liftR
        else (L.sufPlan ⟨i.1, by omega⟩).map liftL ++ [liftR (R.root hrm_pos)]
      suf_ne := fun i ↦ by
        by_cases hi0 : i.1 = 0
        · simp [hi0]
        · by_cases hi : mid ≤ i.1
          · simp only [hi0, ↓reduceDIte, hi, ne_eq, List.map_eq_nil_iff]
            exact R.suf_ne _
          · simp [hi0, hi]
      suf_len := fun i ↦ by
        by_cases hi0 : i.1 = 0
        · simp [hi0]
        · by_cases hi : mid ≤ i.1
          · simp only [hi0, ↓reduceDIte, hi, List.length_map]
            have := R.suf_len ⟨i.1 - mid, by omega⟩
            omega
          · simp only [hi0, ↓reduceDIte, hi, List.length_append, List.length_map,
              List.length_singleton]
            have hclog_L_pos : 1 ≤ Nat.clog 2 mid := by
              have : 0 < Nat.clog 2 mid := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by omega)
              omega
            have := L.suf_len ⟨i.1, by omega⟩
            omega
      suf_corr := fun i ↦ by
        by_cases hi0 : i.1 = 0
        · simp only [hi0, ↓reduceDIte, List.map_cons, List.map_nil, listProd_singleton]
          rw [heval_root]
          have hi_eq : (⟨0, by omega⟩ : Fin n) = i := by ext; exact hi0.symm
          congr 1
        · by_cases hi : mid ≤ i.1
          · simp only [hi0, ↓reduceDIte, hi]
            rw [hmapR _ (R.suf_ne _), R.suf_corr]
            have hr := rangeProd_lift_slice (n := n) (offset := mid) (len := n - mid) (by omega)
              ⟨i.1 - mid, by omega⟩ ⟨n - mid - 1, by omega⟩
              (by change i.1 - mid ≤ n - mid - 1; omega)
            have h1 : (⟨mid + (i.1 - mid), by omega⟩ : Fin n) = i := by ext; dsimp only; omega
            have h2 : (⟨mid + (n - mid - 1), by omega⟩ : Fin n) = ⟨n - 1, by omega⟩ := by
              ext; dsimp only; omega
            simpa [h1, h2] using hr
          · simp only [hi0, ↓reduceDIte, hi, List.map_append, List.map_singleton]
            rw [listProd_append (by simp [L.suf_ne]) (List.cons_ne_nil _ _), listProd_singleton,
              hmapL _ (L.suf_ne _), L.suf_corr, heval_rootR]
            have hl := rangeProd_lift_slice (n := n) (offset := 0) (len := mid) (by omega)
              ⟨i.1, by omega⟩ ⟨mid - 1, by omega⟩ (by change i.1 ≤ mid - 1; omega)
            rw [hl]
            have hsplit := rangeProd_split FreeSemigroup.of (i := i)
              (m := ⟨mid - 1, by omega⟩) (j := ⟨n - 1, by omega⟩)
              (by change i.1 ≤ mid - 1; omega) (by change mid - 1 + 1 ≤ n - 1; omega)
            have hm_eq : (⟨(⟨mid - 1, by omega⟩ : Fin n).1 + 1, by
                change mid - 1 + 1 < n; omega⟩ : Fin n) = ⟨mid, hmid_lt⟩ := by
              ext; dsimp only; omega
            have hi_eq : (⟨0 + i.1, by omega⟩ : Fin n) = i := by ext; simp
            have hmid_eq : (⟨0 + (mid - 1), by omega⟩ : Fin n) = ⟨mid - 1, by omega⟩ := by
              ext; simp
            simpa [hm_eq, hi_eq, hmid_eq] using hsplit
      queryPlan := fun i j h ↦
        if hj : j.1 < mid then (L.queryPlan ⟨i.1, by omega⟩ ⟨j.1, hj⟩ h).map liftL
        else if hi : mid ≤ i.1 then
          (R.queryPlan ⟨i.1 - mid, by omega⟩ ⟨j.1 - mid, by omega⟩
            (by change i.1 - mid ≤ j.1 - mid; omega)).map liftR
        else (L.sufPlan ⟨i.1, by omega⟩).map liftL ++ (R.prefPlan ⟨j.1 - mid, by omega⟩).map liftR
      query_ne := fun i j h ↦ by
        by_cases hj : j.1 < mid
        · simp only [hj, ↓reduceDIte, ne_eq, List.map_eq_nil_iff]
          exact L.query_ne _ _ _
        · by_cases hi : mid ≤ i.1
          · simp only [hj, ↓reduceDIte, hi, ne_eq, List.map_eq_nil_iff]
            exact R.query_ne _ _ _
          · simp only [hj, ↓reduceDIte, hi, ne_eq, List.append_eq_nil_iff, List.map_eq_nil_iff,
              not_and]
            intro hnil
            exact absurd hnil (L.suf_ne _)
      query_len := fun i j h ↦ by
        by_cases hj : j.1 < mid
        · simp only [hj, ↓reduceDIte, List.length_map]
          have := L.query_len ⟨i.1, by omega⟩ ⟨j.1, hj⟩ h
          omega
        · by_cases hi : mid ≤ i.1
          · simp only [hj, ↓reduceDIte, hi, List.length_map]
            have := R.query_len ⟨i.1 - mid, by omega⟩ ⟨j.1 - mid, by omega⟩
              (by change i.1 - mid ≤ j.1 - mid; omega)
            omega
          · simp only [hj, ↓reduceDIte, hi, List.length_append, List.length_map]
            have hL := L.suf_len ⟨i.1, by omega⟩
            have hR := R.pref_len ⟨j.1 - mid, by omega⟩
            omega
      query_corr := fun i j h ↦ by
        by_cases hj : j.1 < mid
        · simp only [hj, ↓reduceDIte]
          rw [hmapL _ (L.query_ne _ _ _), L.query_corr]
          have hl := rangeProd_lift_slice (n := n) (offset := 0) (len := mid) (by omega)
            ⟨i.1, by omega⟩ ⟨j.1, hj⟩ h
          have hi_eq : (⟨0 + i.1, by omega⟩ : Fin n) = i := by ext; simp
          have hj_eq : (⟨0 + j.1, by omega⟩ : Fin n) = j := by ext; simp
          exact hl.trans (rangeProd_congr FreeSemigroup.of hi_eq hj_eq _ _)
        · by_cases hi : mid ≤ i.1
          · simp only [hj, ↓reduceDIte, hi]
            have hsub : (⟨i.1 - mid, by omega⟩ : Fin (n - mid)) ≤ ⟨j.1 - mid, by omega⟩ := by
              change i.1 - mid ≤ j.1 - mid; omega
            rw [hmapR _ (R.query_ne _ _ _), R.query_corr]
            have hr := rangeProd_lift_slice (n := n) (offset := mid) (len := n - mid) (by omega)
              ⟨i.1 - mid, by omega⟩ ⟨j.1 - mid, by omega⟩ hsub
            have hi_eq : (⟨mid + (i.1 - mid), by omega⟩ : Fin n) = i := by ext; dsimp only; omega
            have hj_eq : (⟨mid + (j.1 - mid), by omega⟩ : Fin n) = j := by ext; dsimp only; omega
            simpa [hi_eq, hj_eq] using hr
          · simp only [hj, ↓reduceDIte, hi, List.map_append]
            rw [listProd_append (by simp [L.suf_ne]) (by simp [R.pref_ne]),
              hmapL _ (L.suf_ne _), L.suf_corr, hmapR _ (R.pref_ne _), R.pref_corr]
            have hl := rangeProd_lift_slice (n := n) (offset := 0) (len := mid) (by omega)
              ⟨i.1, by omega⟩ ⟨mid - 1, by omega⟩ (by change i.1 ≤ mid - 1; omega)
            have hr := rangeProd_lift_slice (n := n) (offset := mid) (len := n - mid) (by omega)
              ⟨0, hrm_pos⟩ ⟨j.1 - mid, by omega⟩ (Nat.zero_le _)
            rw [hl, hr]
            have hsplit := rangeProd_split FreeSemigroup.of (i := i)
              (m := ⟨mid - 1, by omega⟩) (j := j)
              (by change i.1 ≤ mid - 1; omega) (by change mid - 1 + 1 ≤ j.1; omega)
            have hi_eq : (⟨0 + i.1, by omega⟩ : Fin n) = i := by ext; simp
            have hmid_eq : (⟨0 + (mid - 1), by omega⟩ : Fin n) = ⟨mid - 1, by omega⟩ := by
              ext; simp
            have hmid_succ : (⟨(⟨mid - 1, by omega⟩ : Fin n).1 + 1, by
                change mid - 1 + 1 < n; omega⟩ : Fin n) = ⟨mid + 0, by omega⟩ := by
              ext; dsimp only; omega
            have hj_eq : (⟨mid + (j.1 - mid), by omega⟩ : Fin n) = j := by ext; dsimp only; omega
            simpa [hi_eq, hmid_eq, hmid_succ, hj_eq] using hsplit }

private def segTreeZero : SegTreeData 0 where
  prog := PrepProgram.empty (Fin 0)
  size_le := by simp [PrepProgram.size_empty]
  root hn := (Nat.not_lt_zero 0 hn).elim
  eval_root hn := (Nat.not_lt_zero 0 hn).elim
  prefPlan j := j.elim0
  pref_ne j := j.elim0
  pref_len j := j.elim0
  pref_corr j := j.elim0
  sufPlan i := i.elim0
  suf_ne i := i.elim0
  suf_len i := i.elim0
  suf_corr i := i.elim0
  queryPlan i _ _ := i.elim0
  query_ne i _ _ := i.elim0
  query_len i _ _ := i.elim0
  query_corr i _ _ := i.elim0

private def segTreeOne : SegTreeData 1 :=
  let P : PrepProgram (Fin 1) := (PrepProgram.empty (Fin 1)).snocInput 0
  let idx0 : Fin P.size := ⟨0, Nat.lt_succ_self 0⟩
  have heval0 : P.eval FreeSemigroup.of idx0 = FreeSemigroup.of (0 : Fin 1) :=
    (PrepProgram.empty (Fin 1)).eval_snocInput_last 0 FreeSemigroup.of
  { prog := P
    size_le := by decide
    root := fun _ ↦ idx0
    eval_root := fun _ ↦ by
      rw [heval0]
      exact (rangeProd_self FreeSemigroup.of (0 : Fin 1)).symm
    prefPlan := fun _ ↦ [idx0]
    pref_ne := fun _ ↦ List.cons_ne_nil _ _
    pref_len := fun _ ↦ by decide
    pref_corr := fun j ↦ by
      have hj : j = 0 := Fin.eq_zero j
      subst hj
      simp only [List.map_cons, List.map_nil, listProd_singleton]
      rw [heval0]
      exact (rangeProd_self FreeSemigroup.of (0 : Fin 1)).symm
    sufPlan := fun _ ↦ [idx0]
    suf_ne := fun _ ↦ List.cons_ne_nil _ _
    suf_len := fun _ ↦ by decide
    suf_corr := fun i ↦ by
      have hi : i = 0 := Fin.eq_zero i
      subst hi
      simp only [List.map_cons, List.map_nil, listProd_singleton]
      rw [heval0]
      exact (rangeProd_self FreeSemigroup.of (0 : Fin 1)).symm
    queryPlan := fun _ _ _ ↦ [idx0]
    query_ne := fun _ _ _ ↦ List.cons_ne_nil _ _
    query_len := fun _ _ _ ↦ by decide
    query_corr := fun i j _ ↦ by
      have hi : i = 0 := Fin.eq_zero i
      have hj : j = 0 := Fin.eq_zero j
      subst hi; subst hj
      simp only [List.map_cons, List.map_nil, listProd_singleton]
      rw [heval0]
      exact (rangeProd_self FreeSemigroup.of (0 : Fin 1)).symm }

private noncomputable def buildSegTree (n : ℕ) : SegTreeData n :=
  WellFounded.fix Nat.lt_wfRel.wf (C := SegTreeData) (fun n ih ↦
    if h0 : n = 0 then h0 ▸ segTreeZero
    else if h1 : n = 1 then h1 ▸ segTreeOne
    else
      have h1lt : n / 2 < n := by omega
      have h2lt : n - n / 2 < n := by omega
      combineSegTree (by omega) (ih (n / 2) h1lt) (ih (n - n / 2) h2lt)) n

/-- The simple linear-preprocessing Linear Product scheme via a balanced binary tree (`main.tex`,
lines 606–617), using at most `2 * n - 1` preprocessing steps and answering every query in at
most `max 1 (2 * ⌈log₂ n⌉)` steps (hence `≤ 2 * ⌈log₂ n⌉` for all `n ≥ 2`). -/
noncomputable def linearSchemeBalancedTree (n : ℕ) :
    LinearQueryScheme n (max 1 (2 * Nat.clog 2 n)) where
  prog := (buildSegTree n).prog
  plan := (buildSegTree n).queryPlan
  plan_ne_nil := (buildSegTree n).query_ne
  plan_length_le := (buildSegTree n).query_len
  correct_free := (buildSegTree n).query_corr

/-- Size bound for `linearSchemeBalancedTree`: `prog.size ≤ 2 * n - 1 ≤ 2 * n`. -/
theorem linearSchemeBalancedTree_size_le (n : ℕ) :
    (linearSchemeBalancedTree n).prog.size ≤ 2 * n - 1 :=
  (buildSegTree n).size_le

end Papers.arxiv_2406_06321
