/-
Copyright (c) 2026 Google DeepMind. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Iddo Tzameret, Lu-Ming Zhang, "Stretching
   Demi-Bits and Nondeterministic-Secure Pseudorandomness", lipics-itcs-2024-95, DOI:
   https://doi.org/10.4230/LIPIcs.ITCS.2024.95. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_itcs_2024_95.Defs
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Closure
import CslibFrontier.Foundations.Data.Nat.PolynomialBound.Exponential
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Demi-Bit Stretching Algorithm and Main Theorem (Section 4)

This module formalizes Section 4 of Iddo Tzameret and Lu-Ming Zhang, *"Stretching Demi-Bits and
Nondeterministic-Secure Pseudorandomness"* (LIPIcs ITCS 2024, Article 95,
`doi:10.4230/LIPIcs.ITCS.2024.95`):

* **Algorithm 24** (`demiStretch`, `demiStretchEval`): stretching a 1-demi-bit generator
  `b_n : {0, 1}^n → {0, 1}^{n + 1}` to `m = max 1 ⌈N^c⌉` extra bits by partitioning an `N`-bit
  seed into `m` chunks of length `⌊N / m⌋` plus a remainder suffix.
* **Finite-length reduction** (`breaksDemi_of_breaksDemi_demiStretchEval`): any nondeterministic
  circuit breaking the stretched generator yields a nondeterministic circuit breaking `b_{⌊N/m⌋}`
  with explicit linear/polynomial overhead, without assuming `m ∣ N`.
* **Theorem 25** (`theorem25_demiBitStretch`, `isSuperPolyDemiBit_demiStretchEval`): for any
  `0 < c < 1`, Algorithm 24 preserves both exponential demi-hardness (`IsDemiBit`) and
  super-polynomial demi-hardness (`IsSuperPolyDemiBit`).
-/

public section

namespace Papers.lipics_itcs_2024_95

open Cslib Cslib.Circuits Cslib.Circuits.Boolean Filter
open scoped BigOperators ENNReal

/-! ### Algorithm 24: block parameters and bit-string splitting -/

/-- Number of stretched output bits `m = max 1 ⌈N^c⌉` in Algorithm 24. For `N ≥ 1` and `c ≥ 0`,
this equals `⌈N^c⌉`; using `max 1` ensures strict stretching even at `N = 0`. -/
noncomputable def stretchBlockCount (c : ℝ) (N : ℕ) : ℕ :=
  max 1 ⌈(N : ℝ) ^ c⌉₊

/-- Block length `n = ⌊N / m⌋` in Algorithm 24. -/
noncomputable def stretchBlockLen (c : ℝ) (N : ℕ) : ℕ :=
  N / stretchBlockCount c N

theorem one_le_stretchBlockCount (c : ℝ) (N : ℕ) : 1 ≤ stretchBlockCount c N :=
  le_max_left 1 _

theorem stretchBlockCount_pos (c : ℝ) (N : ℕ) : 0 < stretchBlockCount c N :=
  one_le_stretchBlockCount c N

theorem stretchBlockCount_eq_ceil {c : ℝ} {N : ℕ} (hN : 1 ≤ N) (hc : 0 ≤ c) :
    stretchBlockCount c N = ⌈(N : ℝ) ^ c⌉₊ := by
  unfold stretchBlockCount
  have h1 : (1 : ℝ) ≤ (N : ℝ) ^ c :=
    Real.one_le_rpow (by exact_mod_cast hN) hc
  have hceil : 1 ≤ ⌈(N : ℝ) ^ c⌉₊ := Nat.one_le_cast.mp (h1.trans (Nat.le_ceil _))
  exact max_eq_right hceil

theorem stretchBlockCount_le_succ {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (N : ℕ) :
    stretchBlockCount c N ≤ N + 1 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · unfold stretchBlockCount
    by_cases hc : c = 0
    · subst hc; simp
    · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
      simp [Real.zero_rpow hcpos.ne']
  · rw [stretchBlockCount_eq_ceil hN hc0]
    have hr : (N : ℝ) ^ c ≤ (N : ℝ) := by
      calc (N : ℝ) ^ c ≤ (N : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN) hc1
        _ = (N : ℝ) := Real.rpow_one _
    exact (Nat.ceil_le.mpr hr).trans (Nat.le_succ N)

theorem stretchBlockLen_le (c : ℝ) (N : ℕ) : stretchBlockLen c N ≤ N :=
  Nat.div_le_self N _

/-- Equivalence splitting a bit string of length `N = m * k + r` into `m` chunks of length `k`
and a remainder suffix of length `r`. -/
@[expose] def blockSplit (m k N r : ℕ) (h : m * k + r = N) :
    BitString N ≃ (Fin m → BitString k) × BitString r where
  toFun x :=
    (fun i j => x ⟨i.val * k + j.val, by
      have hi : i.val + 1 ≤ m := i.isLt
      have hj : j.val < k := j.isLt
      have hmul : i.val * k + j.val < (i.val + 1) * k := by
        rw [add_mul, one_mul]; omega
      have hm : (i.val + 1) * k ≤ m * k := Nat.mul_le_mul_right k hi
      omega⟩,
     fun t => x ⟨m * k + t.val, by omega⟩)
  invFun p idx :=
    if h1 : idx.val < m * k then
      have hk : 0 < k := Nat.pos_of_ne_zero fun hk0 => by simp [hk0] at h1
      p.1 ⟨idx.val / k, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h1)⟩
          ⟨idx.val % k, Nat.mod_lt _ hk⟩
    else
      p.2 ⟨idx.val - m * k, by omega⟩
  left_inv p := by
    ext idx
    dsimp only
    by_cases h1 : idx.val < m * k
    · simp only [h1, ↓reduceDIte]
      congr 1
      ext
      dsimp only
      exact Nat.div_add_mod' idx.val k
    · simp only [h1, ↓reduceDIte]
      congr 1
      ext
      dsimp only
      omega
  right_inv p := by
    apply Prod.ext
    · funext i j
      dsimp only
      have hk : 0 < k := j.pos
      have hi : i.val + 1 ≤ m := i.isLt
      have hj : j.val < k := j.isLt
      have h1 : i.val * k + j.val < m * k := by
        have hmul : i.val * k + j.val < (i.val + 1) * k := by
          rw [add_mul, one_mul]; omega
        exact lt_of_lt_of_le hmul (Nat.mul_le_mul_right k hi)
      simp only [h1, ↓reduceDIte]
      refine congrArg₂ p.1 (Fin.ext ?_) (Fin.ext ?_)
      · dsimp only
        rw [mul_comm i.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt hj, add_zero]
      · dsimp only
        rw [mul_comm i.val k, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
    · funext t
      dsimp only
      have hneg : ¬ (m * k + t.val < m * k) := by omega
      simp only [hneg, ↓reduceDIte]
      exact congrArg p.2 (Fin.ext (by dsimp only; omega))

theorem blockSplit_symm_apply {m k N r : ℕ} (h : m * k + r = N)
    (ys : Fin m → BitString k) (rem : BitString r) (idx : Fin N) :
    (blockSplit m k N r h).symm (ys, rem) idx =
      if h1 : idx.val < m * k then
        ys ⟨idx.val / k, Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h1)⟩
           ⟨idx.val % k, Nat.mod_lt _ (Nat.pos_of_ne_zero fun hk0 => by simp [hk0] at h1)⟩
      else
        rem ⟨idx.val - m * k, by omega⟩ := by
  unfold blockSplit
  rfl

/-- Parameterized block-wise stretching map (Algorithm 24) for arbitrary chunk count `m` and
input length `N`, outputting `N + m` bits without requiring `m ∣ N`. -/
@[expose] def demiStretchEvalGen (b : ∀ n, BitString n → BitString (n + 1)) (m N : ℕ) :
    BitString N → BitString (N + m) :=
  fun x =>
    let n := N / m
    have hle : m * n ≤ N := Nat.mul_div_le N m
    have hin : m * n + (N - m * n) = N := Nat.add_sub_cancel' hle
    have hout : m * (n + 1) + (N - m * n) = N + m := by
      rw [mul_add, mul_one]; omega
    let p := blockSplit m n N (N - m * n) hin x
    (blockSplit m (n + 1) (N + m) (N - m * n) hout).symm (fun i => b n (p.1 i), p.2)

/-- Algorithm 24 evaluation map at input length `N` and stretch exponent `c`. -/
@[expose] noncomputable def demiStretchEval (b : ∀ n, BitString n → BitString (n + 1)) (c : ℝ)
    (N : ℕ) : BitString N → BitString (N + stretchBlockCount c N) :=
  demiStretchEvalGen b (stretchBlockCount c N) N

/-! ### Circuit complexity of chunked evaluation -/

private def chunkEval {L n l : ℕ} (k : ℕ) (f : BitString n → BitString l)
    (sel : Fin k → Fin n → Fin L) (x : BitString L) : BitString (k * l) :=
  fun idx =>
    have hl : 0 < l := Nat.pos_of_ne_zero fun h0 => by
      subst h0; rw [Nat.mul_zero] at idx; exact Fin.elim0 idx
    have hdiv : idx.val / l < k :=
      Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm l k]; exact idx.isLt)
    f (fun j => x (sel ⟨idx.val / l, hdiv⟩ j)) ⟨idx.val % l, Nat.mod_lt _ hl⟩

private theorem complexity_chunkEval_le {L n l : ℕ} (f : BitString n → BitString l) :
    ∀ (k : ℕ) (sel : Fin k → Fin n → Fin L),
      complexity interpretation (chunkEval k f sel) ≤ k * complexity interpretation f
  | 0, sel => by
    have heq : chunkEval 0 f sel =
        fun x : BitString L => x ∘ (fun i : Fin (0 * l) =>
          Fin.elim0 (Fin.cast (Nat.zero_mul l) i)) := by
      funext x idx
      exact Fin.elim0 (Fin.cast (Nat.zero_mul l) idx)
    rw [heq, complexity_wiring, zero_mul]
  | k + 1, sel => by
    have hlen : k * l + l = (k + 1) * l := by ring
    let prev : BitString L → BitString (k * l) := chunkEval k f (sel ∘ Fin.castSucc)
    let last : BitString L → BitString l := fun x => f (fun j => x (sel (Fin.last k) j))
    have hcomp_last : complexity interpretation last ≤ complexity interpretation f := by
      have h := complexity_comp_le (I := interpretation)
        (fun x : BitString L => x ∘ sel (Fin.last k)) f
      rw [complexity_wiring, zero_add] at h
      exact h
    have happ : complexity interpretation (fun x => Fin.append (prev x) (last x)) ≤
        k * complexity interpretation f + complexity interpretation f := by
      calc complexity interpretation (fun x => Fin.append (prev x) (last x))
          ≤ complexity interpretation prev + complexity interpretation last :=
            complexity_append_le prev last
        _ ≤ k * complexity interpretation f + complexity interpretation f :=
            add_le_add (complexity_chunkEval_le f k (sel ∘ Fin.castSucc)) hcomp_last
    have heq : chunkEval (k + 1) f sel =
        (fun y : BitString (k * l + l) => y ∘ Fin.cast hlen.symm) ∘
          (fun x => Fin.append (prev x) (last x)) := by
      funext x idx
      dsimp only [Function.comp_apply, chunkEval]
      have hl : 0 < l := Nat.pos_of_ne_zero fun h0 => by
        subst h0; rw [Nat.mul_zero] at idx; exact Fin.elim0 idx
      by_cases h1 : idx.val < k * l
      · have hcast : Fin.cast hlen.symm idx = Fin.castAdd l ⟨idx.val, h1⟩ := rfl
        rw [hcast, Fin.append_left]
        dsimp only [prev, chunkEval]
        rfl
      · have hsub : idx.val - k * l < l := by omega
        have hcast : Fin.cast hlen.symm idx = Fin.natAdd (k * l) ⟨idx.val - k * l, hsub⟩ :=
          Fin.ext (by dsimp; omega)
        rw [hcast, Fin.append_right]
        dsimp only [last]
        have hidx : (idx : ℕ) = l * k + ((idx : ℕ) - k * l) := by
          rw [Nat.mul_comm l k]; omega
        have hdiv : (idx : ℕ) / l = k := by
          conv_lhs => rw [hidx]
          rw [Nat.mul_add_div hl, Nat.div_eq_of_lt hsub, add_zero]
        have hmod : (idx : ℕ) % l = (idx : ℕ) - k * l := by
          conv_lhs => rw [hidx]
          rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsub]
        congr 1
        · funext j; congr 2; exact Fin.ext hdiv
        · ext; exact hmod
    rw [heq]
    have hcomp := complexity_comp_le (I := interpretation)
      (fun x => Fin.append (prev x) (last x))
      (fun y : BitString (k * l + l) => y ∘ Fin.cast hlen.symm)
    rw [complexity_wiring, add_zero] at hcomp
    calc complexity interpretation ((fun y : BitString (k * l + l) => y ∘ Fin.cast hlen.symm) ∘
            fun x => Fin.append (prev x) (last x))
        ≤ complexity interpretation (fun x => Fin.append (prev x) (last x)) := hcomp
      _ ≤ k * complexity interpretation f + complexity interpretation f := happ
      _ = (k + 1) * complexity interpretation f := by ring

theorem complexity_demiStretchEvalGen_le (b : ∀ n, BitString n → BitString (n + 1)) (m N : ℕ) :
    complexity interpretation (demiStretchEvalGen b m N) ≤
      m * complexity interpretation (b (N / m)) := by
  set n := N / m
  have hle : m * n ≤ N := Nat.mul_div_le N m
  have hin : m * n + (N - m * n) = N := Nat.add_sub_cancel' hle
  have hout : m * (n + 1) + (N - m * n) = N + m := by rw [mul_add, mul_one]; omega
  let selChunks : Fin m → Fin n → Fin N := fun i j =>
    ⟨i.val * n + j.val, by
      have hi : i.val + 1 ≤ m := i.isLt
      have hj : j.val < n := j.isLt
      have hmul : i.val * n + j.val < (i.val + 1) * n := by rw [add_mul, one_mul]; omega
      have hm : (i.val + 1) * n ≤ m * n := Nat.mul_le_mul_right n hi
      omega⟩
  let selRem : Fin (N - m * n) → Fin N := fun t => ⟨m * n + t.val, by omega⟩
  let chunksFn : BitString N → BitString (m * (n + 1)) := chunkEval m (b n) selChunks
  let appFn : BitString N → BitString (m * (n + 1) + (N - m * n)) :=
    fun x => Fin.append (chunksFn x) (x ∘ selRem)
  have heq : demiStretchEvalGen b m N =
      (fun y : BitString (m * (n + 1) + (N - m * n)) => y ∘ Fin.cast hout.symm) ∘ appFn := by
    funext x idx
    dsimp only [demiStretchEvalGen, Function.comp_apply, appFn]
    rw [blockSplit_symm_apply]
    have hn_eq : m * (N / m + 1) = m * (n + 1) := rfl
    by_cases h1 : idx.val < m * (N / m + 1)
    · simp only [h1, ↓reduceDIte]
      rw [hn_eq] at h1
      have hcast : Fin.cast hout.symm idx = Fin.castAdd (N - m * n) ⟨idx.val, h1⟩ := rfl
      rw [hcast, Fin.append_left]
      rfl
    · simp only [h1, ↓reduceDIte]
      rw [hn_eq] at h1
      have hcast : Fin.cast hout.symm idx =
          Fin.natAdd (m * (n + 1)) ⟨idx.val - m * (n + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hcast, Fin.append_right]
      rfl
  rw [heq]
  have h1 := complexity_comp_le (I := interpretation) appFn
    (fun y : BitString (m * (n + 1) + (N - m * n)) => y ∘ Fin.cast hout.symm)
  rw [complexity_wiring, add_zero] at h1
  have h2 := complexity_append_le (I := interpretation) chunksFn (fun x : BitString N => x ∘ selRem)
  rw [complexity_wiring, add_zero] at h2
  exact h1.trans (h2.trans (complexity_chunkEval_le (b n) m selChunks))

/-- Algorithm 24 as a `PolyCircuitGenerator`: given a `P/poly` generator `b` with
`b.outLen n = n + 1` and `0 < c < 1`, stretches `N` bits to `N + max 1 ⌈N^c⌉` bits. -/
noncomputable def demiStretch (b : PolyCircuitGenerator) (hb : ∀ n, b.outLen n = n + 1)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) : PolyCircuitGenerator where
  outLen N := N + stretchBlockCount c N
  stretching N := Nat.lt_add_of_pos_right (stretchBlockCount_pos c N)
  outLen_poly :=
    (PolynomiallyBounded.id.add (PolynomiallyBounded.id.add (.const 1))).mono_of_le fun N =>
      Nat.add_le_add_left (stretchBlockCount_le_succ hc0.le hc1.le N) N
  eval N := demiStretchEval (fun n x => b.eval n x ∘ Fin.cast (hb n).symm) c N
  inPPoly := by
    obtain ⟨C, d, hb_poly⟩ := polynomiallyBounded_iff_le.1 b.inPPoly
    refine PolynomiallyBounded.of_forall_le C (d + 1) fun N => ?_
    set m := stretchBlockCount c N
    set n := N / m
    have hb_cast : complexity interpretation (fun x => b.eval n x ∘ Fin.cast (hb n).symm) ≤
        complexity interpretation (b.eval n) := by
      have h := complexity_comp_le (I := interpretation) (b.eval n)
        (fun y : BitString (b.outLen n) => y ∘ Fin.cast (hb n).symm)
      rw [complexity_wiring, add_zero] at h
      exact h
    have hm_le : m ≤ N + 1 := stretchBlockCount_le_succ hc0.le hc1.le N
    have hn_le : n ≤ N := Nat.div_le_self N m
    calc complexity interpretation
          (demiStretchEval (fun k x => b.eval k x ∘ Fin.cast (hb k).symm) c N)
        ≤ m * complexity interpretation (fun x => b.eval n x ∘ Fin.cast (hb n).symm) :=
          complexity_demiStretchEvalGen_le _ m N
      _ ≤ m * complexity interpretation (b.eval n) := Nat.mul_le_mul_left m hb_cast
      _ ≤ (N + 1) * (C * (n + 1) ^ d) := Nat.mul_le_mul hm_le (hb_poly n)
      _ ≤ (N + 1) * (C * (N + 1) ^ d) := by gcongr
      _ = C * (N + 1) ^ (d + 1) := by rw [pow_succ']; ring

@[simp] theorem demiStretch_outLen (b : PolyCircuitGenerator) (hb : ∀ n, b.outLen n = n + 1)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (N : ℕ) :
    (demiStretch b hb c hc0 hc1).outLen N = N + stretchBlockCount c N := by
  cases b; unfold demiStretch; rfl

theorem demiStretch_eval (b : PolyCircuitGenerator) (hb : ∀ n, b.outLen n = n + 1)
    (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) (N : ℕ) (x : BitString N) :
    (demiStretch b hb c hc0 hc1).eval N x =
      demiStretchEval (fun n y => b.eval n y ∘ Fin.cast (hb n).symm) c N x ∘
        Fin.cast (demiStretch_outLen b hb c hc0 hc1 N) := by
  cases b; unfold demiStretch; rfl

/-! ### Core finite-length hybrid reduction -/

private def splitCoordEquiv (m i : ℕ) (hi : i < m) (α : Type*) :
    (Fin m → α) ≃ (Fin i → α) × α × (Fin (m - 1 - i) → α) where
  toFun f :=
    (fun j => f ⟨j.val, by omega⟩, f ⟨i, hi⟩, fun k => f ⟨i + 1 + k.val, by omega⟩)
  invFun p j :=
    if h1 : j.val < i then p.1 ⟨j.val, h1⟩
    else if h2 : j.val = i then p.2.1
    else p.2.2 ⟨j.val - (i + 1), by omega⟩
  left_inv f := by
    funext j
    dsimp only
    by_cases h1 : j.val < i
    · simp only [h1, ↓reduceDIte]
    · by_cases h2 : j.val = i
      · simp only [h2, lt_irrefl, ↓reduceDIte]
        exact congrArg f (Fin.ext h2.symm)
      · simp only [h1, h2, ↓reduceDIte]
        exact congrArg f (Fin.ext (by dsimp only; omega))
  right_inv p := by
    rcases p with ⟨head, mid, tail⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · funext j
      dsimp only
      have hj : j.val < i := j.isLt
      simp only [hj, ↓reduceDIte]
    · dsimp only
      have h1 : ¬ (i < i) := lt_irrefl i
      simp only [h1, ↓reduceDIte]
    · funext k
      dsimp only
      have h1 : ¬ (i + 1 + k.val < i) := by omega
      have h2 : ¬ (i + 1 + k.val = i) := by omega
      simp only [h1, h2, ↓reduceDIte]
      exact congrArg tail (Fin.ext (by dsimp only; omega))

private theorem exists_ge_of_fintype_avg_ge {α : Type*} [Fintype α] [Nonempty α]
    {f : α → ℝ} {c : ℝ} (h : c ≤ (∑ a : α, f a) / (Fintype.card α : ℝ)) :
    ∃ a : α, c ≤ f a := by
  by_contra hall
  push Not at hall
  have hlt : ∑ a : α, f a < ∑ _a : α, c :=
    Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun a _ => hall a
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hlt
  have hpos : (0 : ℝ) < (Fintype.card α : ℝ) := by positivity
  have hle : c * (Fintype.card α : ℝ) ≤ ∑ a : α, f a := (le_div_iff₀ hpos).mp h
  linarith

private theorem exists_ge_of_range_avg_ge {m : ℕ} (hm : 1 ≤ m) {f : ℕ → ℝ} {c : ℝ}
    (h : c ≤ (∑ i ∈ Finset.range m, f i) / (m : ℝ)) :
    ∃ i ∈ Finset.range m, c ≤ f i := by
  by_contra hall
  push Not at hall
  have hne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr (by omega)
  have hlt : ∑ i ∈ Finset.range m, f i < ∑ _i ∈ Finset.range m, c :=
    Finset.sum_lt_sum_of_nonempty hne fun i hi => hall i hi
  rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
  have hpos : (0 : ℝ) < (m : ℝ) := by positivity
  have hle : c * (m : ℝ) ≤ ∑ i ∈ Finset.range m, f i := (le_div_iff₀ hpos).mp h
  linarith

private noncomputable def tupleProb {m k : ℕ} (P : (Fin m → BitString k) → Bool) : ℝ :=
  (∑ ys : Fin m → BitString k, if P ys = true then (1 : ℝ) else 0) / (2 : ℝ) ^ (m * k)

private theorem card_tuple_cast (m k : ℕ) :
    (Fintype.card (Fin m → BitString k) : ℝ) = (2 : ℝ) ^ (m * k) := by
  rw [Fintype.card_fun, BitString.card, Fintype.card_fin]
  push_cast
  rw [← pow_mul, mul_comm]

/-- Core finite-length reduction (Section 4): any nondeterministic circuit of size `≤ s` breaking
`demiStretchEvalGen b m N` yields a nondeterministic circuit breaking `b (N / m)` of size and
advantage parameter bounded by `m * s + N + m * complexity interpretation (b (N / m)) + 3`.
Works for all `N` and `m ≥ 1` without requiring `m ∣ N`. -/
theorem breaksDemi_of_breaksDemi_demiStretchEval
    (b : ∀ n, BitString n → BitString (n + 1)) {N m s : ℕ} (hm : 1 ≤ m)
    (hbr : BreaksDemi (demiStretchEvalGen b m N) s) :
    BreaksDemi (b (N / m)) (m * s + N + m * complexity interpretation (b (N / m)) + 3) := by
  classical
  obtain ⟨hs_pos, D, hD_size, hD_acc, hD_zero⟩ := hbr
  set n := N / m
  have hle : m * n ≤ N := Nat.mul_div_le N m
  have hin : m * n + (N - m * n) = N := Nat.add_sub_cancel' hle
  have hout : m * (n + 1) + (N - m * n) = N + m := by rw [mul_add, mul_one]; omega
  let outE := blockSplit m (n + 1) (N + m) (N - m * n) hout
  let inE := blockSplit m n N (N - m * n) hin
  have hD_false : ∀ x : BitString N, D.accepts (demiStretchEvalGen b m N x) = false :=
    uniformProb_eq_zero_iff.mp hD_zero
  -- Step A: fix the remainder suffix `rStar : BitString (N - m * n)`.
  let Prem : BitString (N - m * n) → (Fin m → BitString (n + 1)) → Bool :=
    fun r ys => D.accepts (outE.symm (ys, r))
  have havg_rem : uniformProb D.accepts =
      (∑ r : BitString (N - m * n), tupleProb (Prem r)) /
        (Fintype.card (BitString (N - m * n)) : ℝ) := by
    rw [uniformProb_eq_sum]
    have hsum : (∑ z : BitString (N + m), if D.accepts z = true then (1 : ℝ) else 0) =
        ∑ r : BitString (N - m * n),
          ∑ ys : Fin m → BitString (n + 1), if Prem r ys = true then (1 : ℝ) else 0 := by
      rw [← outE.symm.sum_comp, Fintype.sum_prod_type_right]
    rw [hsum, BitString.card, Nat.cast_pow, Nat.cast_ofNat]
    simp_rw [tupleProb, ← Finset.sum_div, div_div, ← pow_add, hout]
  have hrem_ge : (1 : ℝ) / (s : ℝ) ≤
      (∑ r : BitString (N - m * n), tupleProb (Prem r)) /
        (Fintype.card (BitString (N - m * n)) : ℝ) := by
    linarith
  obtain ⟨rStar, hrStar_ge⟩ := exists_ge_of_fintype_avg_ge hrem_ge
  have hrStar_zero : ∀ xs : Fin m → BitString n, Prem rStar (fun i => b n (xs i)) = false := by
    intro xs
    have hcalc : outE.symm (fun i => b n (xs i), rStar) =
        demiStretchEvalGen b m N (inE.symm (xs, rStar)) := by
      dsimp only [demiStretchEvalGen, outE, inE]
      rw [Equiv.apply_symm_apply]
    change D.accepts (outE.symm (fun i => b n (xs i), rStar)) = false
    rw [hcalc]
    exact hD_false (inE.symm (xs, rStar))
  -- Step B & C: hybrid predicates `Hpred i` and telescoping.
  let Hpred : ℕ → (Fin m → BitString (n + 1)) → Bool := fun i ys =>
    decide (∃ xs : Fin i → BitString n,
      Prem rStar (fun j : Fin m => if hj : j.val < i then b n (xs ⟨j.val, hj⟩) else ys j) = true)
  let P : ℕ → ℝ := fun i => tupleProb (Hpred i)
  have hP0 : P 0 = tupleProb (Prem rStar) := by
    have h0 : Hpred 0 = Prem rStar := by
      funext ys
      simp only [Hpred, Nat.not_lt_zero, ↓reduceDIte]
      rw [Bool.eq_iff_iff, decide_eq_true_eq]
      exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨Fin.elim0, h⟩⟩
    simp only [P, h0]
  have hPm : P m = 0 := by
    have hm_false : ∀ ys, Hpred m ys = false := by
      intro ys
      rw [Bool.eq_false_iff, ne_eq, decide_eq_true_eq]
      rintro ⟨xs, hxs⟩
      have heq : (fun j : Fin m => if hj : j.val < m then b n (xs ⟨j.val, hj⟩) else ys j) =
          fun j : Fin m => b n (xs j) := by
        funext j; simp only [j.isLt, ↓reduceDIte, Fin.eta]
      rw [heq, hrStar_zero xs] at hxs
      cases hxs
    simp only [P, tupleProb, hm_false, Bool.false_eq_true, ↓reduceIte, Finset.sum_const_zero,
      zero_div]
  have htele : (1 : ℝ) / (s : ℝ) ≤ ∑ i ∈ Finset.range m, (P i - P (i + 1)) := by
    have hsub : ∑ i ∈ Finset.range m, (P i - P (i + 1)) = P 0 - P m := by
      have h := Finset.sum_range_sub' P m
      linarith
    linarith
  have havg_i : (1 : ℝ) / ((m : ℝ) * (s : ℝ)) ≤
      (∑ i ∈ Finset.range m, (P i - P (i + 1))) / (m : ℝ) := by
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    rw [mul_comm (m : ℝ) (s : ℝ), ← div_div, div_le_div_iff_of_pos_right hm_pos]
    exact htele
  obtain ⟨i, hi_mem, hi_diff⟩ := exists_ge_of_range_avg_ge hm havg_i
  have hi : i < m := Finset.mem_range.mp hi_mem
  -- Step D: split coordinates at `i` and pick `tailStar` outside `S₁`.
  let combine : (Fin i → BitString n) → BitString (n + 1) →
      (Fin (m - 1 - i) → BitString (n + 1)) → (Fin m → BitString (n + 1)) :=
    fun xs y tail j =>
      if h1 : j.val < i then b n (xs ⟨j.val, h1⟩)
      else if h2 : j.val = i then y
      else tail ⟨j.val - (i + 1), by omega⟩
  let Q : BitString (n + 1) → (Fin (m - 1 - i) → BitString (n + 1)) → Bool :=
    fun y tail => decide (∃ xs : Fin i → BitString n, Prem rStar (combine xs y tail) = true)
  let inS1 : (Fin (m - 1 - i) → BitString (n + 1)) → Bool :=
    fun tail => decide (∃ (xs : Fin i → BitString n) (xi : BitString n),
      Prem rStar (combine xs (b n xi) tail) = true)
  let E := splitCoordEquiv m i hi (BitString (n + 1))
  have hPi_eq : P i =
      (∑ tail : Fin (m - 1 - i) → BitString (n + 1),
        ∑ y : BitString (n + 1), if Q y tail = true then (1 : ℝ) else 0) /
          ((2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ ((m - 1 - i) * (n + 1))) := by
    have hH : ∀ (head : Fin i → BitString (n + 1)) (y : BitString (n + 1))
        (tail : Fin (m - 1 - i) → BitString (n + 1)),
        Hpred i (E.symm (head, y, tail)) = Q y tail := by
      intro head y tail
      rw [Bool.eq_iff_iff]
      simp only [Hpred, Q, decide_eq_true_eq]
      constructor <;> rintro ⟨xs, hxs⟩ <;> refine ⟨xs, ?_⟩ <;> convert hxs using 2 <;> funext j
      · dsimp only [E, splitCoordEquiv, Equiv.coe_fn_symm_mk, combine]
        by_cases h1 : j.val < i
        · simp only [h1, ↓reduceDIte]
        · by_cases h2 : j.val = i
          · simp only [h2, lt_irrefl, ↓reduceDIte]
          · simp only [h1, h2, ↓reduceDIte]
      · dsimp only [E, splitCoordEquiv, Equiv.coe_fn_symm_mk, combine]
        by_cases h1 : j.val < i
        · simp only [h1, ↓reduceDIte]
        · by_cases h2 : j.val = i
          · simp only [h2, lt_irrefl, ↓reduceDIte]
          · simp only [h1, h2, ↓reduceDIte]
    have hsum : (∑ ys : Fin m → BitString (n + 1), if Hpred i ys = true then (1 : ℝ) else 0) =
        (2 : ℝ) ^ (i * (n + 1)) *
          (∑ tail : Fin (m - 1 - i) → BitString (n + 1),
            ∑ y : BitString (n + 1), if Q y tail = true then (1 : ℝ) else 0) := by
      rw [← E.symm.sum_comp, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, hH, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        card_tuple_cast]
      congr 1
      exact Finset.sum_comm
    have hpow : (2 : ℝ) ^ (m * (n + 1)) =
        (2 : ℝ) ^ (i * (n + 1)) * ((2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ ((m - 1 - i) * (n + 1))) := by
      rw [← pow_add, ← pow_add]
      congr 1
      have hmul : (i + 1 + (m - 1 - i)) * (n + 1) = m * (n + 1) := by congr 1; omega
      rw [← hmul]
      ring
    simp only [P, tupleProb, hsum, hpow]
    have hne : (2 : ℝ) ^ (i * (n + 1)) ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ hne]
  have hPi1_eq : P (i + 1) =
      (∑ tail : Fin (m - 1 - i) → BitString (n + 1),
        if inS1 tail = true then (2 : ℝ) ^ (n + 1) else 0) /
          ((2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ ((m - 1 - i) * (n + 1))) := by
    have hH : ∀ (head : Fin i → BitString (n + 1)) (y : BitString (n + 1))
        (tail : Fin (m - 1 - i) → BitString (n + 1)),
        Hpred (i + 1) (E.symm (head, y, tail)) = inS1 tail := by
      intro head y tail
      rw [Bool.eq_iff_iff]
      simp only [Hpred, inS1, decide_eq_true_eq]
      constructor
      · rintro ⟨xs', hxs'⟩
        refine ⟨fun k => xs' ⟨k.val, by omega⟩, xs' ⟨i, Nat.lt_succ_self i⟩, ?_⟩
        convert hxs' using 2
        funext j
        dsimp only [E, splitCoordEquiv, Equiv.coe_fn_symm_mk, combine]
        by_cases h1 : j.val < i
        · have h1' : j.val < i + 1 := by omega
          simp only [h1, h1', ↓reduceDIte]
        · by_cases h2 : j.val = i
          · simp only [h2, lt_irrefl, Nat.lt_succ_self, ↓reduceDIte]
          · have h1' : ¬ (j.val < i + 1) := by omega
            simp only [h1, h2, h1', ↓reduceDIte]
      · rintro ⟨xs, xi, hxs⟩
        refine ⟨fun k => if hk : k.val < i then xs ⟨k.val, hk⟩ else xi, ?_⟩
        convert hxs using 2
        funext j
        dsimp only [E, splitCoordEquiv, Equiv.coe_fn_symm_mk, combine]
        by_cases h1 : j.val < i
        · have h1' : j.val < i + 1 := by omega
          simp only [h1, h1', ↓reduceDIte]
        · by_cases h2 : j.val = i
          · simp only [h2, lt_irrefl, Nat.lt_succ_self, ↓reduceDIte]
          · have h1' : ¬ (j.val < i + 1) := by omega
            simp only [h1, h2, h1', ↓reduceDIte]
    have hsum : (∑ ys : Fin m → BitString (n + 1), if Hpred (i + 1) ys = true then (1 : ℝ) else 0) =
        (2 : ℝ) ^ (i * (n + 1)) *
          (∑ tail : Fin (m - 1 - i) → BitString (n + 1),
            if inS1 tail = true then (2 : ℝ) ^ (n + 1) else 0) := by
      rw [← E.symm.sum_comp, Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type, hH, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        card_tuple_cast, BitString.card, Nat.cast_pow, Nat.cast_ofNat]
      refine congrArg ((2 : ℝ) ^ (i * (n + 1)) * ·) ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun tail _ => ?_
      cases inS1 tail <;> simp
    have hpow : (2 : ℝ) ^ (m * (n + 1)) =
        (2 : ℝ) ^ (i * (n + 1)) * ((2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ ((m - 1 - i) * (n + 1))) := by
      rw [← pow_add, ← pow_add]
      congr 1
      have hmul : (i + 1 + (m - 1 - i)) * (n + 1) = m * (n + 1) := by congr 1; omega
      rw [← hmul]
      ring
    simp only [P, tupleProb, hsum, hpow]
    have hne : (2 : ℝ) ^ (i * (n + 1)) ≠ 0 := by positivity
    rw [mul_div_mul_left _ _ hne]
  have hdiff_le : P i - P (i + 1) ≤
      (∑ tail : Fin (m - 1 - i) → BitString (n + 1),
        if inS1 tail = false then uniformProb (fun y => Q y tail) else 0) /
          (Fintype.card (Fin (m - 1 - i) → BitString (n + 1)) : ℝ) := by
    rw [hPi_eq, hPi1_eq, ← sub_div, ← Finset.sum_sub_distrib, card_tuple_cast]
    have hterm : ∀ tail : Fin (m - 1 - i) → BitString (n + 1),
        (∑ y : BitString (n + 1), if Q y tail = true then (1 : ℝ) else 0) -
          (if inS1 tail = true then (2 : ℝ) ^ (n + 1) else 0) ≤
          if inS1 tail = false then
            (∑ y : BitString (n + 1), if Q y tail = true then (1 : ℝ) else 0) else 0 := by
      intro tail
      cases ht : inS1 tail
      · simp
      · simp only [↓reduceIte, Bool.true_eq_false]
        have hle2 : (∑ y : BitString (n + 1), if Q y tail = true then (1 : ℝ) else 0) ≤
            (2 : ℝ) ^ (n + 1) := by
          calc (∑ y : BitString (n + 1), if Q y tail = true then (1 : ℝ) else 0)
              ≤ ∑ _y : BitString (n + 1), (1 : ℝ) := Finset.sum_le_sum fun y _ => by
                cases Q y tail <;> norm_num
            _ = (2 : ℝ) ^ (n + 1) := by
                simp [Finset.sum_const, nsmul_eq_mul]
        linarith
    have hsum_le := Finset.sum_le_sum fun tail (_ : tail ∈ Finset.univ) => hterm tail
    have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (n + 1) * (2 : ℝ) ^ ((m - 1 - i) * (n + 1)) := by
      positivity
    refine (div_le_div_of_nonneg_right hsum_le hden_pos.le).trans_eq ?_
    rw [← div_div, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun tail _ => ?_
    cases inS1 tail
    · simp only [↓reduceIte, uniformProb_eq_sum]
    · simp
  obtain ⟨tailStar, htailStar⟩ := exists_ge_of_fintype_avg_ge (hi_diff.trans hdiff_le)
  have hms_pos : (0 : ℝ) < 1 / ((m : ℝ) * (s : ℝ)) := by positivity
  have hinS1_false : inS1 tailStar = false := by
    by_contra htrue
    simp only [Bool.not_eq_false] at htrue
    simp only [htrue, Bool.true_eq_false, ↓reduceIte] at htailStar
    linarith
  have htailStar_acc : (1 : ℝ) / ((m : ℝ) * (s : ℝ)) ≤ uniformProb (fun y => Q y tailStar) := by
    simpa only [hinS1_false, ↓reduceIte] using htailStar
  have htailStar_zero : ∀ xi : BitString n, Q (b n xi) tailStar = false := by
    intro xi
    rw [Bool.eq_false_iff, ne_eq]
    intro htrue
    simp only [Q, decide_eq_true_eq] at htrue
    obtain ⟨xs, hxs⟩ := htrue
    have hS1 : inS1 tailStar = true := decide_eq_true ⟨xs, xi, hxs⟩
    rw [hinS1_false] at hS1
    cases hS1
  -- Step E: construct the nondeterministic circuit `C` on `n + 1` inputs and bound its size.
  let wLen := i * n + D.witnessLen
  let V : BooleanFunction ((n + 1) + wLen) := fun z =>
    let y : BitString (n + 1) := fun j => z (Fin.castAdd wLen j)
    let xs : Fin i → BitString n := fun q j =>
      z (Fin.natAdd (n + 1) (Fin.castAdd D.witnessLen ⟨q.val * n + j.val, by
        have hq : q.val + 1 ≤ i := q.isLt
        have hj : j.val < n := j.isLt
        have hmul : q.val * n + j.val < (q.val + 1) * n := by rw [add_mul, one_mul]; omega
        exact lt_of_lt_of_le hmul (Nat.mul_le_mul_right n hq)⟩))
    let w : BitString D.witnessLen := fun t => z (Fin.natAdd (n + 1) (Fin.natAdd (i * n) t))
    D.circuit.eval interpretation (Fin.append (outE.symm (combine xs y tailStar, rStar)) w) 0
  let C : NondetCircuit (n + 1) := NondetCircuit.ofVerifier V
  have hC_accepts : ∀ y : BitString (n + 1), C.accepts y = Q y tailStar := by
    intro y
    dsimp only [C]
    rw [NondetCircuit.ofVerifier_accepts, Bool.eq_iff_iff, existsGuess, decide_eq_true_eq]
    simp only [Q, decide_eq_true_eq]
    let splitW := blockSplit i n wLen D.witnessLen rfl
    constructor
    · rintro ⟨r, hr⟩
      let p := splitW r
      refine ⟨p.1, ?_⟩
      change D.accepts (outE.symm (combine p.1 y tailStar, rStar)) = true
      rw [NondetCircuit.accepts_eq_true_iff]
      refine ⟨p.2, ?_⟩
      have hy : (fun j => Fin.append y r (Fin.castAdd wLen j)) = y := by
        funext j; simp [Fin.append_left]
      have hxs : (fun q j => Fin.append y r (Fin.natAdd (n + 1) (Fin.castAdd D.witnessLen
          ⟨q.val * n + j.val, by
            have hq : q.val + 1 ≤ i := q.isLt
            have hj : j.val < n := j.isLt
            have hmul : q.val * n + j.val < (q.val + 1) * n := by rw [add_mul, one_mul]; omega
            exact lt_of_lt_of_le hmul (Nat.mul_le_mul_right n hq)⟩))) = p.1 := by
        funext q j
        rw [Fin.append_right]
        rfl
      have hw' : (fun t => Fin.append y r (Fin.natAdd (n + 1) (Fin.natAdd (i * n) t))) = p.2 := by
        funext t
        rw [Fin.append_right]
        rfl
      simpa only [V, hy, hxs, hw'] using hr
    · rintro ⟨xs, hxs⟩
      change D.accepts (outE.symm (combine xs y tailStar, rStar)) = true at hxs
      rw [NondetCircuit.accepts_eq_true_iff] at hxs
      obtain ⟨w, hw⟩ := hxs
      refine ⟨splitW.symm (xs, w), ?_⟩
      have hy : (fun j => Fin.append y (splitW.symm (xs, w)) (Fin.castAdd wLen j)) = y := by
        funext j; simp [Fin.append_left]
      have hxs_eq : (fun q j => Fin.append y (splitW.symm (xs, w))
          (Fin.natAdd (n + 1) (Fin.castAdd D.witnessLen ⟨q.val * n + j.val, by
            have hq : q.val + 1 ≤ i := q.isLt
            have hj : j.val < n := j.isLt
            have hmul : q.val * n + j.val < (q.val + 1) * n := by rw [add_mul, one_mul]; omega
            exact lt_of_lt_of_le hmul (Nat.mul_le_mul_right n hq)⟩))) = xs := by
        funext q j
        rw [Fin.append_right]
        dsimp only [splitW]
        rw [blockSplit_symm_apply]
        have hq : q.val + 1 ≤ i := q.isLt
        have hj : j.val < n := j.isLt
        have h1 : q.val * n + j.val < i * n := by
          have hmul : q.val * n + j.val < (q.val + 1) * n := by rw [add_mul, one_mul]; omega
          exact lt_of_lt_of_le hmul (Nat.mul_le_mul_right n hq)
        simp only [Fin.val_castAdd, h1, ↓reduceDIte]
        have hk : 0 < n := j.pos
        refine congrArg₂ xs (Fin.ext ?_) (Fin.ext ?_)
        · dsimp only
          rw [mul_comm q.val n, Nat.mul_add_div hk, Nat.div_eq_of_lt hj, add_zero]
        · dsimp only
          rw [mul_comm q.val n, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]
      have hw' : (fun t => Fin.append y (splitW.symm (xs, w))
          (Fin.natAdd (n + 1) (Fin.natAdd (i * n) t))) = w := by
        funext t
        rw [Fin.append_right]
        dsimp only [splitW]
        rw [blockSplit_symm_apply]
        have hneg : ¬ (i * n + t.val < i * n) := by omega
        simp only [Fin.val_natAdd, hneg, ↓reduceDIte]
        exact congrArg w (Fin.ext (by dsimp only; omega))
      simpa only [V, hy, hxs_eq, hw'] using hw
  -- Complexity bound for `single V`.
  let selWitness : Fin i → Fin n → Fin ((n + 1) + wLen) := fun q j =>
    Fin.natAdd (n + 1) (Fin.castAdd D.witnessLen ⟨q.val * n + j.val, by
      have hq : q.val + 1 ≤ i := q.isLt
      have hj : j.val < n := j.isLt
      have hmul : q.val * n + j.val < (q.val + 1) * n := by rw [add_mul, one_mul]; omega
      exact lt_of_lt_of_le hmul (Nat.mul_le_mul_right n hq)⟩)
  let Bfn : BitString ((n + 1) + wLen) → BitString (i * (n + 1)) :=
    chunkEval i (b n) selWitness
  let joined : BitString ((n + 1) + wLen) → BitString (i * (n + 1) + ((n + 1) + wLen)) :=
    fun z => Fin.append (Bfn z) z
  have hjoined_comp : complexity interpretation joined ≤ i * complexity interpretation (b n) := by
    have hid : complexity interpretation (fun z : BitString ((n + 1) + wLen) => z) = 0 := by
      change complexity interpretation (fun z : BitString ((n + 1) + wLen) => z ∘ id) = 0
      exact complexity_wiring id
    calc complexity interpretation joined
        ≤ complexity interpretation Bfn +
            complexity interpretation (fun z : BitString ((n + 1) + wLen) => z) :=
          complexity_append_le _ _
      _ ≤ i * complexity interpretation (b n) + 0 :=
          add_le_add (complexity_chunkEval_le (b n) i selWitness) hid.le
      _ = i * complexity interpretation (b n) := add_zero _
  let ρ : Fin ((N + m) + D.witnessLen) → Fin (i * (n + 1) + ((n + 1) + wLen)) ⊕ Bool :=
    fun idx =>
      if h1 : idx.val < N + m then
        if h2 : idx.val < m * (n + 1) then
          if h3 : idx.val < i * (n + 1) then
            .inl (Fin.castAdd ((n + 1) + wLen) ⟨idx.val, h3⟩)
          else if h4 : idx.val < (i + 1) * (n + 1) then
            .inl (Fin.natAdd (i * (n + 1)) (Fin.castAdd wLen ⟨idx.val - i * (n + 1), by
              rw [add_mul, one_mul] at h4; omega⟩))
          else
            .inr (tailStar ⟨idx.val / (n + 1) - (i + 1), by
              have hdiv : idx.val / (n + 1) < m :=
                Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h2)
              have hge : i + 1 ≤ idx.val / (n + 1) :=
                (Nat.le_div_iff_mul_le (Nat.succ_pos n)).mpr (not_lt.mp h4)
              omega⟩ ⟨idx.val % (n + 1), Nat.mod_lt _ (Nat.succ_pos n)⟩)
        else
          .inr (rStar ⟨idx.val - m * (n + 1), by omega⟩)
      else
        .inl (Fin.natAdd (i * (n + 1)) (Fin.natAdd (n + 1)
          (Fin.natAdd (i * n) ⟨idx.val - (N + m), by omega⟩)))
  have hV_eq : single V =
      ((single fun u : BitString ((N + m) + D.witnessLen) =>
          D.circuit.eval interpretation u 0) ∘
        (substitute ρ)) ∘ joined := by
    funext z k
    have hk : k = 0 := Subsingleton.elim k 0
    subst hk
    dsimp only [single, Function.comp_apply, V]
    congr 2
    funext idx
    dsimp only [substitute, ρ, joined]
    by_cases h1 : idx.val < N + m
    · have hcast1 : idx = Fin.castAdd D.witnessLen ⟨idx.val, h1⟩ := rfl
      conv_lhs => rw [hcast1, Fin.append_left]
      dsimp only [outE]
      rw [blockSplit_symm_apply]
      by_cases h2 : idx.val < m * (n + 1)
      · by_cases h3 : idx.val < i * (n + 1)
        · simp only [h1, h2, h3, ↓reduceDIte, Sum.elim_inl, Fin.append_left]
          have hdiv : idx.val / (n + 1) < i :=
            Nat.div_lt_of_lt_mul (by rw [mul_comm]; exact h3)
          dsimp only [combine, Bfn, chunkEval]
          simp only [hdiv, ↓reduceDIte]
          rfl
        · by_cases h4 : idx.val < (i + 1) * (n + 1)
          · simp only [h1, h2, h3, h4, ↓reduceDIte, Sum.elim_inl, Fin.append_right]
            have hle_i : i * (n + 1) ≤ idx.val := not_lt.mp h3
            have hsub : idx.val - i * (n + 1) < n + 1 := by
              rw [add_mul, one_mul] at h4; omega
            have hidx_eq : idx.val = (n + 1) * i + (idx.val - i * (n + 1)) := by
              rw [mul_comm]; omega
            have hdiv : idx.val / (n + 1) = i := by
              conv_lhs => rw [hidx_eq]
              rw [Nat.mul_add_div (Nat.succ_pos n), Nat.div_eq_of_lt hsub, add_zero]
            have hmod : idx.val % (n + 1) = idx.val - i * (n + 1) := by
              conv_lhs => rw [hidx_eq]
              rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hsub]
            dsimp only [combine]
            simp only [hdiv, lt_irrefl, ↓reduceDIte]
            exact congrArg (fun j => z (Fin.castAdd wLen j)) (Fin.ext hmod)
          · simp only [h1, h2, h3, h4, ↓reduceDIte, Sum.elim_inr, id_eq]
            have hle_i1 : (i + 1) * (n + 1) ≤ idx.val := not_lt.mp h4
            have hdiv_ge : i + 1 ≤ idx.val / (n + 1) := by
              rw [Nat.le_div_iff_mul_le (Nat.succ_pos n)]
              exact hle_i1
            have h1' : ¬ (idx.val / (n + 1) < i) := by omega
            have h2' : ¬ (idx.val / (n + 1) = i) := by omega
            dsimp only [combine]
            simp only [h1', h2', ↓reduceDIte]
      · simp only [h1, h2, ↓reduceDIte, Sum.elim_inr, id_eq]
    · have hsub : idx.val - (N + m) < D.witnessLen := by omega
      have hcast2 : idx = Fin.natAdd (N + m) ⟨idx.val - (N + m), hsub⟩ :=
        Fin.ext (by simp; omega)
      conv_lhs => rw [hcast2, Fin.append_right]
      simp only [h1, ↓reduceDIte, Sum.elim_inl, Fin.append_right]
  have hD_comp : complexity interpretation
      (single fun u : BitString ((N + m) + D.witnessLen) =>
        D.circuit.eval interpretation u 0) ≤ D.circuit.size := by
    refine complexity_le_of_computes D.circuit fun u => ?_
    funext k
    exact congrArg (D.circuit.eval interpretation u) (Subsingleton.elim k 0)
  have hV_comp : complexity interpretation (single V) ≤
      i * complexity interpretation (b n) + 2 + D.circuit.size := by
    have hc1 := complexity_comp_le (I := interpretation) joined
      ((single fun u => D.circuit.eval interpretation u 0) ∘ substitute ρ)
    have hc2 := complexity_comp_le (I := interpretation) (substitute ρ)
      (single fun u => D.circuit.eval interpretation u 0)
    have hs := complexity_substitute_le_two ρ
    calc complexity interpretation (single V)
        = complexity interpretation
            (((single fun u => D.circuit.eval interpretation u 0) ∘ substitute ρ) ∘ joined) := by
          rw [hV_eq]
      _ ≤ complexity interpretation joined +
            complexity interpretation
              ((single fun u => D.circuit.eval interpretation u 0) ∘ substitute ρ) := hc1
      _ ≤ i * complexity interpretation (b n) +
            (complexity interpretation (substitute ρ) +
              complexity interpretation
                (single fun u => D.circuit.eval interpretation u 0)) := by
          gcongr
      _ ≤ i * complexity interpretation (b n) + (2 + D.circuit.size) := by gcongr
      _ = i * complexity interpretation (b n) + 2 + D.circuit.size := by ring
  set s' := m * s + N + m * complexity interpretation (b n) + 3
  have hs'_pos : 0 < s' := by omega
  refine ⟨hs'_pos, C, ?_, ?_, ?_⟩
  · have hC_sz : C.size = (n + 1) + wLen + complexity interpretation (single V) :=
      NondetCircuit.ofVerifier_size V
    have hi_n : (n + 1) + i * n ≤ N + 1 := by
      have h1 : (i + 1) * n ≤ m * n := Nat.mul_le_mul_right n (by omega)
      rw [add_mul, one_mul] at h1
      omega
    have hi_comp : i * complexity interpretation (b n) ≤ m * complexity interpretation (b n) :=
      Nat.mul_le_mul_right _ hi.le
    have hw_c : D.witnessLen + D.circuit.size ≤ D.size := by
      have hD_def : D.size = (N + m) + D.witnessLen + D.circuit.size := rfl
      omega
    have hs_ms : s ≤ m * s := Nat.le_mul_of_pos_left s hm
    omega
  · rw [uniformProb_congr hC_accepts]
    have hs_le : ((m * s : ℕ) : ℝ) ≤ (s' : ℝ) := by
      exact_mod_cast (show m * s ≤ s' by omega)
    have hms_pos' : (0 : ℝ) < ((m * s : ℕ) : ℝ) := by positivity
    have hinv : (1 : ℝ) / (s' : ℝ) ≤ (1 : ℝ) / ((m : ℝ) * (s : ℝ)) := by
      have := one_div_le_one_div_of_le hms_pos' hs_le
      simpa [Nat.cast_mul] using this
    exact hinv.trans htailStar_acc
  · rw [uniformProb_eq_zero_iff]
    intro xi
    rw [hC_accepts (b n xi)]
    exact htailStar_zero xi

/-! ### Theorem 25: preserving exponential and super-polynomial demi-hardness -/

private theorem breaksDemi_of_comp_cast {n l₁ l₂ : ℕ} (h : l₁ = l₂)
    {f : BitString n → BitString l₁} {s : ℕ}
    (hbr : BreaksDemi (fun x => f x ∘ Fin.cast h.symm) s) : BreaksDemi f s := by
  subst h
  exact hbr

private theorem eventually_rpow_ge {α : ℝ} (hα : 0 < α) (B : ℝ) :
    ∀ᶠ N : ℕ in atTop, B ≤ (N : ℝ) ^ α := by
  have hB : B ≤ max B 1 := le_max_left B 1
  have h1 : (0 : ℝ) < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  refine (eventually_ge_atTop (max 1 ⌈(max B 1) ^ (1 / α)⌉₊)).mono fun N hN => ?_
  have hN_ceil : (max B 1) ^ (1 / α) ≤ (N : ℝ) := by
    have hle : (⌈(max B 1) ^ (1 / α)⌉₊ : ℝ) ≤ (N : ℝ) := by
      exact_mod_cast (le_trans (le_max_right _ _) hN)
    exact (Nat.le_ceil _).trans hle
  have hr := Real.rpow_le_rpow (by positivity) hN_ceil hα.le
  rw [← Real.rpow_mul h1.le, one_div_mul_cancel hα.ne', Real.rpow_one] at hr
  exact hB.trans hr

private theorem eventually_poly_lt_rpow_two (C k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (C : ℝ) * ((N : ℝ) + 1) ^ k < (2 : ℝ) ^ ((N : ℝ) ^ δ) := by
  obtain ⟨K0, hK0⟩ := exists_nat_one_div_lt hδ
  set K := K0 + 1
  have hK_pos : 0 < K := Nat.succ_pos K0
  have hK_le : (1 : ℝ) / (K : ℝ) ≤ δ := by
    simpa [K, Nat.cast_add, Nat.cast_one] using hK0.le
  let P : ℕ → ℕ := fun u => C * ((u + 1) ^ K + 1) ^ k
  have hP_poly : PolynomiallyBounded P := by
    have h1 : PolynomiallyBounded (fun u : ℕ => u + 1) :=
      PolynomiallyBounded.id.add (.const 1)
    have h2 : PolynomiallyBounded (fun u : ℕ => ((u + 1) ^ K + 1) ^ k) :=
      ((h1.pow K).add (.const 1)).pow k
    exact (PolynomiallyBounded.const C).mul h2
  obtain ⟨U0, hU0⟩ := eventually_atTop.mp hP_poly.eventually_lt_two_pow
  refine (eventually_ge_atTop (max 1 (U0 ^ K))).mono fun N hN => ?_
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_U : U0 ^ K ≤ N := le_trans (le_max_right _ _) hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  let u := ⌊(N : ℝ) ^ ((1 : ℝ) / (K : ℝ))⌋₊
  have hu_ge : U0 ≤ u := by
    apply Nat.le_floor
    have hU_le : (U0 : ℝ) ^ (K : ℝ) ≤ (N : ℝ) := by
      rw [Real.rpow_natCast]
      exact_mod_cast hN_U
    have hpow := Real.rpow_le_rpow (by positivity) hU_le (by positivity : (0 : ℝ) ≤ 1 / (K : ℝ))
    rw [← Real.rpow_mul (Nat.cast_nonneg U0), mul_one_div_cancel (by positivity : (K : ℝ) ≠ 0),
      Real.rpow_one] at hpow
    exact hpow
  have hu_le : (u : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) :=
    Nat.floor_le (by positivity)
  have hN_lt_u : N ≤ (u + 1) ^ K := by
    have hlt : (N : ℝ) ^ ((1 : ℝ) / (K : ℝ)) < (u : ℝ) + 1 := Nat.lt_floor_add_one _
    have hpow := pow_lt_pow_left₀ hlt (by positivity) hK_pos.ne'
    have hlhs : ((N : ℝ) ^ ((1 : ℝ) / (K : ℝ))) ^ K = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_pos.le,
        one_div_mul_cancel (by positivity : (K : ℝ) ≠ 0), Real.rpow_one]
    rw [hlhs] at hpow
    have hpow_nat : N < (u + 1) ^ K := by exact_mod_cast hpow
    exact hpow_nat.le
  have hpoly_lt : (C : ℝ) * ((N : ℝ) + 1) ^ k < (2 : ℝ) ^ u := by
    have hle_nat : C * (N + 1) ^ k ≤ P u := by
      dsimp only [P]
      gcongr
    have hlt_nat : C * (N + 1) ^ k < 2 ^ u := lt_of_le_of_lt hle_nat (hU0 u hu_ge)
    exact_mod_cast hlt_nat
  have hu_rpow : (u : ℝ) ≤ (N : ℝ) ^ δ := by
    refine hu_le.trans (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) hK_le)
  have htwo_le : (2 : ℝ) ^ u ≤ (2 : ℝ) ^ ((N : ℝ) ^ δ) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hu_rpow
  exact hpoly_lt.trans_le htwo_le

private theorem eventually_stretchBlockLen_ge {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ᶠ N : ℕ in atTop, (1 / 4 : ℝ) * (N : ℝ) ^ (1 - c) ≤ (stretchBlockLen c N : ℝ) := by
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  filter_upwards [eventually_ge_atTop 1, eventually_rpow_ge h1c 4] with N hN1 hN4
  set m := stretchBlockCount c N
  set n := stretchBlockLen c N
  have hm_eq : m = ⌈(N : ℝ) ^ c⌉₊ := stretchBlockCount_eq_ceil hN1 hc0.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hm_lt : (m : ℝ) < (N : ℝ) ^ c + 1 := by
    rw [hm_eq]
    exact Nat.ceil_lt_add_one (by positivity)
  have h1_le_Nc : (1 : ℝ) ≤ (N : ℝ) ^ c := Real.one_le_rpow (by exact_mod_cast hN1) hc0.le
  have hm_le : (m : ℝ) ≤ 2 * (N : ℝ) ^ c := by linarith
  have hdiv : N < (n + 1) * m := by
    have h := Nat.lt_div_mul_add (a := N) (stretchBlockCount_pos c N)
    dsimp only [n, m]
    rw [add_mul, one_mul]
    exact h
  have hdiv_r : (N : ℝ) < ((n : ℝ) + 1) * (m : ℝ) := by exact_mod_cast hdiv
  have hsub_eq : (N : ℝ) / (2 * (N : ℝ) ^ c) = (1 / 2 : ℝ) * (N : ℝ) ^ (1 - c) := by
    rw [Real.rpow_sub hN_pos, Real.rpow_one]
    ring
  have hhalf_lt : (1 / 2 : ℝ) * (N : ℝ) ^ (1 - c) < (n : ℝ) + 1 := by
    rw [← hsub_eq, div_lt_iff₀ (by positivity)]
    have : ((n : ℝ) + 1) * (m : ℝ) ≤ ((n : ℝ) + 1) * (2 * (N : ℝ) ^ c) :=
      mul_le_mul_of_nonneg_left hm_le (by positivity)
    linarith
  linarith

private theorem tendsto_stretchBlockLen {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    Tendsto (stretchBlockLen c) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro M
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp
    ((eventually_stretchBlockLen_ge hc0 hc1).and (eventually_rpow_ge h1c (4 * (M : ℝ))))
  refine ⟨N0, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN0 N hN
  have hM : (M : ℝ) ≤ (stretchBlockLen c N : ℝ) := by linarith
  exact_mod_cast hM

/-- **Theorem 25**: For any `0 < c < 1`, Algorithm 24 stretches a 1-demi-bit generator `b` into
an exponential demi-bit generator `demiStretch b hb c hc0 hc1` of output length
`N + max 1 ⌈N^c⌉`. -/
theorem theorem25_demiBitStretch (b : PolyCircuitGenerator) (hb : ∀ n, b.outLen n = n + 1)
    (hb_demi : IsDemiBit b) (c : ℝ) (hc0 : 0 < c) (hc1 : c < 1) :
    IsDemiBit (demiStretch b hb c hc0 hc1) := by
  obtain ⟨ε, hε, hfreq⟩ := hb_demi
  obtain ⟨C, d, hb_poly⟩ := polynomiallyBounded_iff_le.1 b.inPPoly
  have hfreq_b : ∀ᶠ n : ℕ in atTop, ∀ s' : ℕ, BreaksDemi (b.eval n) s' →
      (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ (s' : ℝ) :=
    hfreq.mono fun n hn => ofReal_le_demiHardness_iff.mp hn
  let δ : ℝ := ε * (1 - c) / 2
  have hδ : 0 < δ := by
    have : 0 < 1 - c := sub_pos.mpr hc1
    positivity
  refine ⟨δ, hδ, ?_⟩
  have hfreq_n : ∀ᶠ N : ℕ in atTop, ∀ s' : ℕ, BreaksDemi (b.eval (stretchBlockLen c N)) s' →
      (2 : ℝ) ^ ((stretchBlockLen c N : ℝ) ^ ε) ≤ (s' : ℝ) :=
    (tendsto_stretchBlockLen hc0 hc1).eventually hfreq_b
  have hbound_pow : ∀ᶠ N : ℕ in atTop, (2 : ℝ) ≤ ((1 / 4 : ℝ) ^ ε) * (N : ℝ) ^ δ := by
    have hcoeff_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ ε := by positivity
    refine (eventually_rpow_ge hδ (2 / (1 / 4 : ℝ) ^ ε)).mono fun N hN => ?_
    have := (div_le_iff₀' hcoeff_pos).mp hN
    linarith
  filter_upwards [eventually_ge_atTop 1, eventually_stretchBlockLen_ge hc0 hc1, hfreq_n,
    hbound_pow, eventually_poly_lt_rpow_two (C + 8) (d + 1) hδ] with
    N hN1 hn_ge hN_b hN_pow hN_poly
  rw [ofReal_le_demiHardness_iff]
  intro s hbr
  by_contra hlt
  push Not at hlt
  set m := stretchBlockCount c N
  set n := stretchBlockLen c N
  have hm_pos : 1 ≤ m := one_le_stretchBlockCount c N
  let bCast : ∀ k, BitString k → BitString (k + 1) :=
    fun k x => b.eval k x ∘ Fin.cast (hb k).symm
  have hbr_eq : (demiStretch b hb c hc0 hc1).eval N =
      fun x => demiStretchEvalGen bCast m N x ∘
        Fin.cast (demiStretch_outLen b hb c hc0 hc1 N) := by
    funext x
    exact demiStretch_eval b hb c hc0 hc1 N x
  have hbr_eval : BreaksDemi (demiStretchEvalGen bCast m N) s :=
    breaksDemi_of_comp_cast (demiStretch_outLen b hb c hc0 hc1 N).symm (hbr_eq ▸ hbr)
  have hbr_bCast := breaksDemi_of_breaksDemi_demiStretchEval bCast hm_pos hbr_eval
  have hbr_b : BreaksDemi (b.eval n)
      (m * s + N + m * complexity interpretation (bCast n) + 3) :=
    breaksDemi_of_comp_cast (hb n) hbr_bCast
  set s' := m * s + N + m * complexity interpretation (bCast n) + 3
  have hs'_low : (2 : ℝ) ^ ((n : ℝ) ^ ε) ≤ (s' : ℝ) := hN_b s' hbr_b
  have hb_cast : complexity interpretation (bCast n) ≤ complexity interpretation (b.eval n) := by
    have h := complexity_comp_le (I := interpretation) (b.eval n)
      (fun y : BitString (b.outLen n) => y ∘ Fin.cast (hb n).symm)
    rw [complexity_wiring, add_zero] at h
    exact h
  have hm_le : m ≤ N + 1 := stretchBlockCount_le_succ hc0.le hc1.le N
  have hn_le : n ≤ N := stretchBlockLen_le c N
  have hs'_nat : s' ≤ (N + 1) * s + N + C * (N + 1) ^ (d + 1) + 3 := by
    have hcomp_le : m * complexity interpretation (bCast n) ≤ C * (N + 1) ^ (d + 1) := by
      calc m * complexity interpretation (bCast n)
          ≤ m * complexity interpretation (b.eval n) := Nat.mul_le_mul_left m hb_cast
        _ ≤ (N + 1) * (C * (n + 1) ^ d) := Nat.mul_le_mul hm_le (hb_poly n)
        _ ≤ (N + 1) * (C * (N + 1) ^ d) := by gcongr
        _ = C * (N + 1) ^ (d + 1) := by rw [pow_succ']; ring
    have hms : m * s ≤ (N + 1) * s := Nat.mul_le_mul_right s hm_le
    dsimp only [s']
    omega
  have h2Nδ_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ ((N : ℝ) ^ δ) :=
    Real.one_le_rpow (by norm_num) (by positivity)
  have hN_pow1 : (1 : ℝ) ≤ ((N : ℝ) + 1) ^ (d + 1) := by
    have : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
    exact one_le_pow₀ this
  have hs'_up : (s' : ℝ) < (2 : ℝ) ^ ((N : ℝ) ^ δ) * (2 : ℝ) ^ ((N : ℝ) ^ δ) := by
    have hs'_r : (s' : ℝ) ≤
        ((N : ℝ) + 1) * (s : ℝ) + (N : ℝ) + (C : ℝ) * ((N : ℝ) + 1) ^ (d + 1) + 3 := by
      exact_mod_cast hs'_nat
    have hterm1 : ((N : ℝ) + 1) * (s : ℝ) ≤ ((N : ℝ) + 1) * (2 : ℝ) ^ ((N : ℝ) ^ δ) :=
      mul_le_mul_of_nonneg_left hlt.le (by positivity)
    have hterm2 : (N : ℝ) + (C : ℝ) * ((N : ℝ) + 1) ^ (d + 1) + 3 ≤
        ((N : ℝ) + (C : ℝ) * ((N : ℝ) + 1) ^ (d + 1) + 3) * (2 : ℝ) ^ ((N : ℝ) ^ δ) :=
      le_mul_of_one_le_right (by positivity) h2Nδ_ge1
    have hcoeff : ((N : ℝ) + 1) + ((N : ℝ) + (C : ℝ) * ((N : ℝ) + 1) ^ (d + 1) + 3) <
        (2 : ℝ) ^ ((N : ℝ) ^ δ) := by
      have h1 : (N : ℝ) + 1 ≤ ((N : ℝ) + 1) ^ (d + 1) :=
        le_self_pow₀ (by linarith) (Nat.succ_ne_zero d)
      have hsum : ((N : ℝ) + 1) + ((N : ℝ) + (C : ℝ) * ((N : ℝ) + 1) ^ (d + 1) + 3) ≤
          ((C + 8 : ℕ) : ℝ) * ((N : ℝ) + 1) ^ (d + 1) := by
        push_cast; nlinarith [h1, hN_pow1]
      exact hsum.trans_lt hN_poly
    calc (s' : ℝ)
        ≤ ((N : ℝ) + 1) * (2 : ℝ) ^ ((N : ℝ) ^ δ) +
            ((N : ℝ) + (C : ℝ) * ((N : ℝ) + 1) ^ (d + 1) + 3) * (2 : ℝ) ^ ((N : ℝ) ^ δ) := by
          linarith
      _ = (((N : ℝ) + 1) + ((N : ℝ) + (C : ℝ) * ((N : ℝ) + 1) ^ (d + 1) + 3)) *
            (2 : ℝ) ^ ((N : ℝ) ^ δ) := by ring
      _ < (2 : ℝ) ^ ((N : ℝ) ^ δ) * (2 : ℝ) ^ ((N : ℝ) ^ δ) :=
          mul_lt_mul_of_pos_right hcoeff (by positivity)
  have hmul_pow : (2 : ℝ) ^ ((N : ℝ) ^ δ) * (2 : ℝ) ^ ((N : ℝ) ^ δ) =
      (2 : ℝ) ^ (2 * (N : ℝ) ^ δ) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2), two_mul]
  have hnε_ge : 2 * (N : ℝ) ^ δ ≤ (n : ℝ) ^ ε := by
    have hr1 : ((1 / 4 : ℝ) * (N : ℝ) ^ (1 - c)) ^ ε ≤ (n : ℝ) ^ ε :=
      Real.rpow_le_rpow (by positivity) hn_ge hε.le
    have hr2 : ((1 / 4 : ℝ) * (N : ℝ) ^ (1 - c)) ^ ε =
        (1 / 4 : ℝ) ^ ε * (N : ℝ) ^ ((1 - c) * ε) := by
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul (Nat.cast_nonneg N)]
    have hr3 : (N : ℝ) ^ ((1 - c) * ε) = (N : ℝ) ^ δ * (N : ℝ) ^ δ := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < N)]
      congr 1
      dsimp only [δ]
      ring
    rw [hr2, hr3, ← mul_assoc] at hr1
    have hmul : 2 * (N : ℝ) ^ δ ≤ ((1 / 4 : ℝ) ^ ε * (N : ℝ) ^ δ) * (N : ℝ) ^ δ :=
      mul_le_mul_of_nonneg_right hN_pow (by positivity)
    exact hmul.trans hr1
  have hexp_le : (2 : ℝ) ^ (2 * (N : ℝ) ^ δ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ ε) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hnε_ge
  linarith

/-- Super-polynomial version of Theorem 25 (used in Section 4.1): if `b` is polynomially
computable and super-polynomially demi-hard against `NP/poly`, then so is `demiStretchEval b c`. -/
theorem isSuperPolyDemiBit_demiStretchEval (b : ∀ n, BitString n → BitString (n + 1))
    (hb_poly : PolynomiallyBounded (fun n => complexity interpretation (b n)))
    (hb_sp : IsSuperPolyDemiBit b) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    IsSuperPolyDemiBit (demiStretchEval b c) := by
  intro k
  obtain ⟨C, d, hb_le⟩ := polynomiallyBounded_iff_le.1 hb_poly
  have h1c : 0 < 1 - c := sub_pos.mpr hc1
  obtain ⟨q0, hq0⟩ := exists_nat_one_div_lt h1c
  set q := q0 + 1
  have hq_inv : (1 : ℝ) ≤ (q : ℝ) * (1 - c) := by
    have hpos : (0 : ℝ) < (q : ℝ) := by positivity
    have h1 : (1 : ℝ) / (q : ℝ) ≤ 1 - c := by
      simpa [q, Nat.cast_add, Nat.cast_one] using hq0.le
    exact (div_le_iff₀' hpos).mp h1
  have hN_le_n : ∀ᶠ N : ℕ in atTop, N ≤ 4 ^ q * (stretchBlockLen c N) ^ q := by
    filter_upwards [eventually_ge_atTop 1, eventually_stretchBlockLen_ge hc0 hc1] with N hN1 hn_ge
    have hN_pow : (N : ℝ) ≤ ((N : ℝ) ^ (1 - c)) ^ q := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
      calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (N : ℝ) ^ ((1 - c) * (q : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hN1) (by linarith)
    have h4n : (N : ℝ) ^ (1 - c) ≤ 4 * (stretchBlockLen c N : ℝ) := by linarith
    have hpow := pow_le_pow_left₀ (by positivity) h4n q
    rw [mul_pow] at hpow
    have hN_r : (N : ℝ) ≤ (4 : ℝ) ^ q * (stretchBlockLen c N : ℝ) ^ q := hN_pow.trans hpow
    exact_mod_cast hN_r
  let E := (3 * q + 2) * (k + 1) + C + d + 2
  let K := E + 2
  have hsp_K : ∀ᶠ N : ℕ in atTop,
      ∀ s' : ℕ, s' ≤ (stretchBlockLen c N + 2) ^ K → ¬ BreaksDemi (b (stretchBlockLen c N)) s' := by
    have hfreq_K := hb_sp K
    have hmono : ∀ᶠ n : ℕ in atTop, ∀ s' : ℕ, s' ≤ (n + 2) ^ K → ¬ BreaksDemi (b n) s' :=
      hfreq_K.mono fun n hn s' hs' => hn s' (by simpa [add_assoc] using hs')
    exact (tendsto_stretchBlockLen hc0 hc1).eventually hmono
  filter_upwards [eventually_ge_atTop 1, hN_le_n, hsp_K] with N hN1 hNq hnot s hs hbr
  set m := stretchBlockCount c N
  set n := stretchBlockLen c N
  have hm_pos : 1 ≤ m := one_le_stretchBlockCount c N
  have hbr_eval : BreaksDemi (demiStretchEvalGen b m N) s := hbr
  have hbr_n := breaksDemi_of_breaksDemi_demiStretchEval b hm_pos hbr_eval
  set s' := m * s + N + m * complexity interpretation (b n) + 3
  have hm_le : m ≤ N + 1 := stretchBlockCount_le_succ hc0.le hc1.le N
  have hs_le : s ≤ (2 * N + 2) ^ k := hs.trans (Nat.pow_le_pow_left (by omega) k)
  have hbase : 2 ≤ n + 2 := by omega
  have h2N2_le : 2 * N + 2 ≤ (n + 2) ^ (3 * q + 2) := by
    have hn_pow : n ^ q ≤ (n + 2) ^ q := Nat.pow_le_pow_left (Nat.le_add_right n 2) q
    have h1 : 1 ≤ 4 ^ q := Nat.one_le_pow _ _ (by norm_num)
    have h2 : 1 ≤ (n + 2) ^ q := Nat.one_le_pow _ _ (by omega)
    have hpow4 : 4 ^ (q + 1) ≤ (n + 2) ^ (2 * q + 2) := by
      calc 4 ^ (q + 1) = 2 ^ (2 * (q + 1)) := by
            rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_mul]
        _ = 2 ^ (2 * q + 2) := by ring_nf
        _ ≤ (n + 2) ^ (2 * q + 2) := Nat.pow_le_pow_left hbase _
    have hmul_le : 4 ^ q * n ^ q ≤ 4 ^ q * (n + 2) ^ q := Nat.mul_le_mul_left _ hn_pow
    have hpos : 1 ≤ 4 ^ q * (n + 2) ^ q := Nat.mul_pos h1 h2
    calc 2 * N + 2 ≤ 2 * (4 ^ q * n ^ q) + 2 :=
          Nat.add_le_add_right (Nat.mul_le_mul_left 2 hNq) 2
      _ ≤ 2 * (4 ^ q * (n + 2) ^ q) + 2 * (4 ^ q * (n + 2) ^ q) := by omega
      _ = 4 ^ (q + 1) * (n + 2) ^ q := by rw [pow_succ']; ring
      _ ≤ (n + 2) ^ (2 * q + 2) * (n + 2) ^ q := Nat.mul_le_mul_right _ hpow4
      _ = (n + 2) ^ (3 * q + 2) := by rw [← pow_add]; congr 1; ring
  have h3q_le : 3 * q + 2 ≤ E := by
    have hmul : 3 * q + 2 ≤ (3 * q + 2) * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
    dsimp [E]
    omega
  have hs'_le : s' ≤ (n + 2) ^ K := by
    have hN_pow' : N ≤ (n + 2) ^ E :=
      (by omega : N ≤ 2 * N + 2).trans
        (h2N2_le.trans (Nat.pow_le_pow_right (by omega) h3q_le))
    have hms_pow : m * s ≤ (n + 2) ^ E := by
      have hm1 : m ≤ (n + 2) ^ (3 * q + 2) := (hm_le.trans (by omega)).trans h2N2_le
      have hs1 : s ≤ (n + 2) ^ ((3 * q + 2) * k) :=
        hs_le.trans ((Nat.pow_le_pow_left h2N2_le k).trans (by rw [← pow_mul]))
      calc m * s ≤ (n + 2) ^ (3 * q + 2) * (n + 2) ^ ((3 * q + 2) * k) := Nat.mul_le_mul hm1 hs1
        _ = (n + 2) ^ ((3 * q + 2) * (k + 1)) := by rw [← pow_add]; congr 1; ring
        _ ≤ (n + 2) ^ E := Nat.pow_le_pow_right (by omega) (by dsimp [E]; omega)
    have hcomp_pow : m * complexity interpretation (b n) ≤ (n + 2) ^ E := by
      have hm1 : m ≤ (n + 2) ^ (3 * q + 2) := (hm_le.trans (by omega)).trans h2N2_le
      have hC_le : C ≤ (n + 2) ^ C :=
        Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hbase C)
      have hb1 : complexity interpretation (b n) ≤ (n + 2) ^ (C + d) := by
        calc complexity interpretation (b n)
            ≤ C * (n + 1) ^ d := hb_le n
          _ ≤ (n + 2) ^ C * (n + 2) ^ d :=
              Nat.mul_le_mul hC_le (Nat.pow_le_pow_left (by omega) d)
          _ = (n + 2) ^ (C + d) := (pow_add _ _ _).symm
      calc m * complexity interpretation (b n)
          ≤ (n + 2) ^ (3 * q + 2) * (n + 2) ^ (C + d) := Nat.mul_le_mul hm1 hb1
        _ = (n + 2) ^ (3 * q + 2 + C + d) := by rw [← pow_add]; congr 1; ring
        _ ≤ (n + 2) ^ E := Nat.pow_le_pow_right (by omega) (by
            dsimp [E]
            have : 3 * q + 2 ≤ (3 * q + 2) * (k + 1) := Nat.le_mul_of_pos_right _ (Nat.succ_pos k)
            omega)
    have h3_pow : 3 ≤ (n + 2) ^ E := by
      have h4 : 4 ≤ (n + 2) ^ 2 := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left hbase 2
      have h2E : 2 ≤ E := by dsimp [E]; omega
      exact (by omega : 3 ≤ 4).trans (h4.trans (Nat.pow_le_pow_right (by omega) h2E))
    have h4_le : 4 ≤ (n + 2) ^ 2 := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ (n + 2) ^ 2 := Nat.pow_le_pow_left hbase 2
    calc s' = m * s + N + m * complexity interpretation (b n) + 3 := rfl
      _ ≤ (n + 2) ^ E + (n + 2) ^ E + (n + 2) ^ E + (n + 2) ^ E := by omega
      _ = 4 * (n + 2) ^ E := by ring
      _ ≤ (n + 2) ^ 2 * (n + 2) ^ E := Nat.mul_le_mul_right _ h4_le
      _ = (n + 2) ^ K := by rw [← pow_add]; congr 1; dsimp [K]; ring
  exact hnot s' hs'_le hbr_n

end Papers.lipics_itcs_2024_95
