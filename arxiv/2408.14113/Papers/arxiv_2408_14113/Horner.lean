module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Debrup Chakraborty, Sebati Ghosh,
   Cuauhtemoc Mancillas-Lopez, Palash Sarkar, "Fast Low Level Disk Encryption Using FPGAs",
   arXiv:2408.14113, https://arxiv.org/abs/2408.14113. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import CslibFrontier.Probability.HashFamily
public import CslibFrontier.Probability.HashFamily.Polynomial
public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Data.Fintype.Defs
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Ring

/-!
# Horner Evaluation, `d`-Decimated Horner Identity, and FAST Horner Hashes (`arXiv:2408.14113`)

Formalizes the polynomial evaluation function `Horner_τ(Y₁, …, Y_m)` (Section 2.1, lines 240–250),
the arithmetic circuit model comparing Horner's `m - 1` multiplications against BRW (lines 265–268),
the `d`-decimated Horner decomposition identity used for pipelined hardware multipliers
(Section 3, lines 507–521 and 599–601), and the XOR-universal (`Δ`-universal) FAST Horner hash
functions `h_τ` and `h'_τ` (Equations `eq:flPoly` and `eq:flPoly1`, lines 375–379).

## Main definitions

* `Papers.arxiv_2408_14113.horner`: Horner evaluation `Horner_τ(Y₁, …, Y_m)` over any semiring.
* `Papers.arxiv_2408_14113.PolyCircuit`: arithmetic circuit with shared power-of-two squaring
  leaves `τ^(2^k)`, field additions, and field multiplications (shared with `BRW.lean`).
* `Papers.arxiv_2408_14113.hornerCircuit`: explicit `PolyCircuit m` evaluating `Horner_τ` with
  exactly `m - 1` multiplications and `0` squarings.
* `Papers.arxiv_2408_14113.decimate`: the `i`-th `d`-decimated subsequence
  `(P_{i+1}, P_{i+1+d}, P_{i+1+2d}, …)`.
* `Papers.arxiv_2408_14113.fastHornerHash`, `fastHornerHash'`: the FAST Horner hash functions
  `h_τ` and `h'_τ` of Equations `eq:flPoly` and `eq:flPoly1`.

## Main results

* `Papers.arxiv_2408_14113.horner_eq_sum`: closed form `∑ j, Y[j] * τ ^ (m - 1 - j)`.
* `Papers.arxiv_2408_14113.horner_ofFn_eq_coeffPolyHash`, `horner_cons_one_eq_polyHash`,
  `fastHornerHash_eq_xpolyHash`: 1:1 bridges to `Cslib.Probability.{coeffPolyHash, polyHash,
  xpolyHash}`.
* `Papers.arxiv_2408_14113.eval_hornerCircuit`, `mulCount_hornerCircuit`: Horner uses `m - 1`
  field multiplications.
* `Papers.arxiv_2408_14113.horner_decimated`: exact `d`-decimated Horner identity for all
  `d > 0` and all lists `P` over any commutative semiring (`horner_decimated_eight` for `d = 8`).
* `Papers.arxiv_2408_14113.isDeltaUniversalHash_fastHornerHash`,
  `isDeltaUniversalHash_fastHornerHash'`: `Δ`-universality (AXU bounds) of `h_τ` and `h'_τ`.
-/

public section

namespace Papers.arxiv_2408_14113

open scoped ENNReal

/-! ### Horner polynomial evaluation (Section 2.1, lines 240–250) -/

/-- Horner polynomial evaluation `Horner_τ(Y₁, …, Y_m)` (`main.tex` lines 240–250):
`Horner_τ() = 0` and `Horner_τ(Y₁, …, Y_m) = Y₁ τ^{m-1} + ⋯ + Y_{m-1} τ + Y_m`. -/
def horner {R : Type*} [Semiring R] (τ : R) (Y : List R) : R :=
  Y.foldl (fun acc y => acc * τ + y) 0

/-- Horner evaluation of the empty list is `0`. -/
@[simp]
theorem horner_nil {R : Type*} [Semiring R] (τ : R) : horner τ [] = 0 := by
  unfold horner
  rfl

/-- Horner evaluation of a singleton list `[y]` is `y`. -/
@[simp]
theorem horner_singleton {R : Type*} [Semiring R] (τ y : R) : horner τ [y] = y := by
  simp [horner]

/-- Appending a single block performs one Horner multiply-add step. -/
@[simp]
theorem horner_append_singleton {R : Type*} [Semiring R] (τ : R) (Y : List R) (y : R) :
    horner τ (Y ++ [y]) = horner τ Y * τ + y := by
  simp [horner, List.foldl_append]

private theorem foldl_horner_shift {R : Type*} [Semiring R] (τ a : R) (Y : List R) :
    Y.foldl (fun acc y => acc * τ + y) a = a * τ ^ Y.length + horner τ Y := by
  induction Y generalizing a with
  | nil => simp [horner]
  | cons y ys ih =>
    simp only [horner, List.foldl_cons, List.length_cons, zero_mul, zero_add]
    rw [ih (a * τ + y), ih y]
    simp only [pow_succ', add_mul, mul_assoc, add_assoc]

/-- Prepending a leading block `y` adds `y * τ ^ Y.length`. -/
theorem horner_cons {R : Type*} [Semiring R] (τ y : R) (Y : List R) :
    horner τ (y :: Y) = y * τ ^ Y.length + horner τ Y := by
  simpa [horner] using foldl_horner_shift τ y Y

/-- Closed-form sum formula for `horner τ Y` matching `main.tex` line 247:
`Horner_τ(Y₁, …, Y_m) = Y₁ τ^{m-1} + Y₂ τ^{m-2} + ⋯ + Y_{m-1} τ + Y_m`. -/
theorem horner_eq_sum {R : Type*} [Semiring R] (τ : R) (Y : List R) :
    horner τ Y = ∑ j : Fin Y.length, Y[j.val] * τ ^ (Y.length - 1 - j.val) := by
  induction Y with
  | nil => simp
  | cons y ys ih =>
    rw [horner_cons, ih]
    simp only [List.length_cons]
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, Nat.add_sub_cancel, Nat.sub_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ, Nat.sub_sub]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 2
    omega

/-- Bridge to `Cslib.Probability.coeffPolyHash`: on fixed-length vectors `Y : Fin m → F`,
`horner τ (List.ofFn Y)` coincides identically with `Cslib.Probability.coeffPolyHash τ Y`. -/
theorem horner_ofFn_eq_coeffPolyHash {F : Type*} [Field F] (τ : F) {m : ℕ} (Y : Fin m → F) :
    horner τ (List.ofFn Y) = Cslib.Probability.coeffPolyHash τ Y := by
  rw [Cslib.Probability.coeffPolyHash_eq_polynomialHash_rev, Cslib.Probability.polynomialHash,
    horner_eq_sum]
  refine Finset.sum_equiv ((finCongr List.length_ofFn).trans Fin.revPerm) (fun _ => by simp)
    fun j _ => ?_
  simp only [Equiv.trans_apply, finCongr_apply, Fin.revPerm_apply, Function.comp_apply,
    Fin.rev_rev, List.length_ofFn, List.getElem_ofFn, Fin.val_rev, Fin.val_cast]
  congr 2
  omega

/-- Bridge to `Cslib.Probability.polyHash`: `horner τ (1 :: Y) = Cslib.Probability.polyHash τ Y`. -/
theorem horner_cons_one_eq_polyHash {R : Type*} [Semiring R] (τ : R) (Y : List R) :
    horner τ (1 :: Y) = Cslib.Probability.polyHash τ Y := by
  simp [horner, Cslib.Probability.polyHash]

/-! ### Arithmetic circuit model and Horner multiplication count (Section 2.1, lines 265–268) -/

/-- An arithmetic expression tree over `m` input blocks `Y : Fin m → R` and precomputed
power-of-two squarings `τ^(2^k)` (`k : ℕ`). Used to compare exact field multiplication and
squaring counts between Horner evaluation and BRW polynomials (`main.tex` lines 265–268). -/
inductive PolyCircuit (m : ℕ) where
  /-- Constant zero. -/
  | zero
  /-- Input block `Y_i` (`0 ≤ i < m`). -/
  | input (i : Fin m)
  /-- Precomputed `k`-th repeated square `τ^(2^k)` (for `k = 0`, this is `τ` itself). -/
  | tauPow2 (k : ℕ)
  /-- Field addition (XOR in characteristic `2`). -/
  | add (e₁ e₂ : PolyCircuit m)
  /-- Field multiplication. -/
  | mul (e₁ e₂ : PolyCircuit m)

namespace PolyCircuit

/-- Evaluate a `PolyCircuit m` at key `τ` and input blocks `Y : Fin m → R`. -/
def eval {R : Type*} [Semiring R] {m : ℕ} (τ : R) (Y : Fin m → R) : PolyCircuit m → R
  | .zero => 0
  | .input i => Y i
  | .tauPow2 k => τ ^ (2 ^ k)
  | .add e₁ e₂ => e₁.eval τ Y + e₂.eval τ Y
  | .mul e₁ e₂ => e₁.eval τ Y * e₂.eval τ Y

@[simp]
theorem eval_zero {R : Type*} [Semiring R] {m : ℕ} (τ : R) (Y : Fin m → R) :
    (PolyCircuit.zero : PolyCircuit m).eval τ Y = 0 := by rw [eval]

@[simp]
theorem eval_input {R : Type*} [Semiring R] {m : ℕ} (τ : R) (Y : Fin m → R) (i : Fin m) :
    (PolyCircuit.input i).eval τ Y = Y i := by rw [eval]

@[simp]
theorem eval_tauPow2 {R : Type*} [Semiring R] {m : ℕ} (τ : R) (Y : Fin m → R) (k : ℕ) :
    (PolyCircuit.tauPow2 k : PolyCircuit m).eval τ Y = τ ^ (2 ^ k) := by rw [eval]

@[simp]
theorem eval_add {R : Type*} [Semiring R] {m : ℕ} (τ : R) (Y : Fin m → R)
    (e₁ e₂ : PolyCircuit m) :
    (e₁.add e₂).eval τ Y = e₁.eval τ Y + e₂.eval τ Y := by rw [eval]

@[simp]
theorem eval_mul {R : Type*} [Semiring R] {m : ℕ} (τ : R) (Y : Fin m → R)
    (e₁ e₂ : PolyCircuit m) :
    (e₁.mul e₂).eval τ Y = e₁.eval τ Y * e₂.eval τ Y := by rw [eval]

/-- Exact number of field multiplication gates in a `PolyCircuit m`. -/
def mulCount {m : ℕ} : PolyCircuit m → ℕ
  | .zero => 0
  | .input _ => 0
  | .tauPow2 _ => 0
  | .add e₁ e₂ => e₁.mulCount + e₂.mulCount
  | .mul e₁ e₂ => e₁.mulCount + e₂.mulCount + 1

@[simp]
theorem mulCount_zero {m : ℕ} : (PolyCircuit.zero : PolyCircuit m).mulCount = 0 := by
  rw [mulCount]

@[simp]
theorem mulCount_input {m : ℕ} (i : Fin m) : (PolyCircuit.input i).mulCount = 0 := by
  rw [mulCount]

@[simp]
theorem mulCount_tauPow2 {m : ℕ} (k : ℕ) :
    (PolyCircuit.tauPow2 k : PolyCircuit m).mulCount = 0 := by
  rw [mulCount]

@[simp]
theorem mulCount_add {m : ℕ} (e₁ e₂ : PolyCircuit m) :
    (e₁.add e₂).mulCount = e₁.mulCount + e₂.mulCount := by
  rw [mulCount]

@[simp]
theorem mulCount_mul {m : ℕ} (e₁ e₂ : PolyCircuit m) :
    (e₁.mul e₂).mulCount = e₁.mulCount + e₂.mulCount + 1 := by
  rw [mulCount]

/-- Maximum repeated-squaring exponent `k` among all `tauPow2 k` leaves in a `PolyCircuit m`.
Computing all needed powers `τ², τ⁴, …, τ^(2^k)` from `τ` requires exactly `maxSqDepth` field
squarings. -/
def maxSqDepth {m : ℕ} : PolyCircuit m → ℕ
  | .zero => 0
  | .input _ => 0
  | .tauPow2 k => k
  | .add e₁ e₂ => max e₁.maxSqDepth e₂.maxSqDepth
  | .mul e₁ e₂ => max e₁.maxSqDepth e₂.maxSqDepth

@[simp]
theorem maxSqDepth_zero {m : ℕ} : (PolyCircuit.zero : PolyCircuit m).maxSqDepth = 0 := by
  rw [maxSqDepth]

@[simp]
theorem maxSqDepth_input {m : ℕ} (i : Fin m) : (PolyCircuit.input i).maxSqDepth = 0 := by
  rw [maxSqDepth]

@[simp]
theorem maxSqDepth_tauPow2 {m : ℕ} (k : ℕ) :
    (PolyCircuit.tauPow2 k : PolyCircuit m).maxSqDepth = k := by
  rw [maxSqDepth]

@[simp]
theorem maxSqDepth_add {m : ℕ} (e₁ e₂ : PolyCircuit m) :
    (e₁.add e₂).maxSqDepth = max e₁.maxSqDepth e₂.maxSqDepth := by
  rw [maxSqDepth]

@[simp]
theorem maxSqDepth_mul {m : ℕ} (e₁ e₂ : PolyCircuit m) :
    (e₁.mul e₂).maxSqDepth = max e₁.maxSqDepth e₂.maxSqDepth := by
  rw [maxSqDepth]

/-- Reindex the input variables of a `PolyCircuit m` along a map `f : Fin m → Fin n`. -/
def mapInputs {m n : ℕ} (f : Fin m → Fin n) : PolyCircuit m → PolyCircuit n
  | .zero => .zero
  | .input i => .input (f i)
  | .tauPow2 k => .tauPow2 k
  | .add e₁ e₂ => .add (e₁.mapInputs f) (e₂.mapInputs f)
  | .mul e₁ e₂ => .mul (e₁.mapInputs f) (e₂.mapInputs f)

/-- Evaluating a reindexed circuit composes the input vector with `f`. -/
@[simp]
theorem eval_mapInputs {R : Type*} [Semiring R] {m n : ℕ} (f : Fin m → Fin n)
    (τ : R) (Y : Fin n → R) (c : PolyCircuit m) :
    (c.mapInputs f).eval τ Y = c.eval τ (Y ∘ f) := by
  induction c with
  | zero => rfl
  | input i => rfl
  | tauPow2 k => rfl
  | add _ _ ih₁ ih₂ => simp [mapInputs, eval, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [mapInputs, eval, ih₁, ih₂]

/-- Reindexing input variables preserves multiplication count. -/
@[simp]
theorem mulCount_mapInputs {m n : ℕ} (f : Fin m → Fin n) (c : PolyCircuit m) :
    (c.mapInputs f).mulCount = c.mulCount := by
  induction c with
  | zero => rfl
  | input _ => rfl
  | tauPow2 _ => rfl
  | add _ _ ih₁ ih₂ => simp [mapInputs, mulCount, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [mapInputs, mulCount, ih₁, ih₂]

/-- Reindexing input variables preserves squaring depth. -/
@[simp]
theorem maxSqDepth_mapInputs {m n : ℕ} (f : Fin m → Fin n) (c : PolyCircuit m) :
    (c.mapInputs f).maxSqDepth = c.maxSqDepth := by
  induction c with
  | zero => rfl
  | input _ => rfl
  | tauPow2 _ => rfl
  | add _ _ ih₁ ih₂ => simp [mapInputs, maxSqDepth, ih₁, ih₂]
  | mul _ _ ih₁ ih₂ => simp [mapInputs, maxSqDepth, ih₁, ih₂]

end PolyCircuit

/-- Explicit Horner evaluation circuit on `m` input blocks using `m - 1` field multiplications
and `0` field squarings (`main.tex` lines 267–268). -/
def hornerCircuit : (m : ℕ) → PolyCircuit m
  | 0 => .zero
  | 1 => .input ⟨0, by omega⟩
  | m + 2 =>
    .add (.mul ((hornerCircuit (m + 1)).mapInputs Fin.castSucc) (.tauPow2 0))
      (.input (Fin.last (m + 1)))

/-- `hornerCircuit m` evaluates identically to `horner τ (List.ofFn Y)`. -/
theorem eval_hornerCircuit {R : Type*} [Semiring R] (τ : R) :
    ∀ {m : ℕ} (Y : Fin m → R), (hornerCircuit m).eval τ Y = horner τ (List.ofFn Y)
  | 0, Y => by simp [hornerCircuit]
  | 1, Y => by simp [hornerCircuit, List.ofFn_succ]
  | m + 2, Y => by
    have ih := eval_hornerCircuit τ (fun i : Fin (m + 1) => Y i.castSucc)
    simp only [hornerCircuit, PolyCircuit.eval_add, PolyCircuit.eval_mul,
      PolyCircuit.eval_mapInputs, PolyCircuit.eval_tauPow2, PolyCircuit.eval_input,
      pow_zero, pow_one]
    change (hornerCircuit (m + 1)).eval τ (fun i => Y i.castSucc) * τ + Y (Fin.last (m + 1)) = _
    rw [ih, ← horner_append_singleton, ← List.ofFn_succ_last]

/-- Horner evaluation on `m` blocks requires exactly `m - 1` field multiplications
(`main.tex` lines 267–268). -/
theorem mulCount_hornerCircuit : ∀ m : ℕ, (hornerCircuit m).mulCount = m - 1
  | 0 => by simp [hornerCircuit]
  | 1 => by simp [hornerCircuit]
  | m + 2 => by
    simp only [hornerCircuit, PolyCircuit.mulCount_add, PolyCircuit.mulCount_mul,
      PolyCircuit.mulCount_mapInputs, PolyCircuit.mulCount_tauPow2, PolyCircuit.mulCount_input,
      mulCount_hornerCircuit (m + 1)]
    omega

/-- Horner evaluation uses no repeated squarings beyond `τ = τ^(2^0)`. -/
theorem maxSqDepth_hornerCircuit : ∀ m : ℕ, (hornerCircuit m).maxSqDepth = 0
  | 0 => by simp [hornerCircuit]
  | 1 => by simp [hornerCircuit]
  | m + 2 => by
    simp only [hornerCircuit, PolyCircuit.maxSqDepth_add, PolyCircuit.maxSqDepth_mul,
      PolyCircuit.maxSqDepth_mapInputs, PolyCircuit.maxSqDepth_tauPow2,
      PolyCircuit.maxSqDepth_input, maxSqDepth_hornerCircuit (m + 1), max_self]

/-! ### `d`-decimated Horner decomposition (Section 3, lines 507–521, 599–601) -/

/-- Length of the `i`-th `d`-decimated subsequence of a length-`m` list (`0 ≤ i < d`). -/
def decimateLen (m d i : ℕ) : ℕ :=
  if i < m then (m - 1 - i) / d + 1 else 0

/-- The `i`-th `d`-decimated subsequence `(P_{i+1}, P_{i+1+d}, P_{i+1+2d}, …)` of `P`
(`main.tex` lines 510–518), using 0-based `i : Fin d`. -/
def decimate {α : Type*} (d : ℕ) (i : Fin d) (P : List α) : List α :=
  List.ofFn fun k : Fin (decimateLen P.length d i.val) =>
    P[i.val + k.val * d]'(by
      have hk := k.isLt
      unfold decimateLen at hk
      split_ifs at hk with hi
      · have hle : k.val ≤ (P.length - 1 - i.val) / d := by omega
        have hmul : k.val * d ≤ ((P.length - 1 - i.val) / d) * d := Nat.mul_le_mul_right d hle
        have hdm : ((P.length - 1 - i.val) / d) * d ≤ P.length - 1 - i.val :=
          Nat.div_mul_le_self _ _
        omega
      · omega)

/-- The length of `decimate d i P` is `decimateLen P.length d i.val`. -/
@[simp]
theorem length_decimate {α : Type*} (d : ℕ) (i : Fin d) (P : List α) :
    (decimate d i P).length = decimateLen P.length d i.val := by
  simp [decimate]

/-- Element lookup in `decimate d i P`: the `k`-th entry is `P[i + k * d]`. -/
theorem getElem_decimate {α : Type*} (d : ℕ) (i : Fin d) (P : List α) (k : ℕ)
    (hk : k < (decimate d i P).length)
    (hidx : i.val + k * d < P.length) :
    (decimate d i P)[k] = P[i.val + k * d] := by
  simp [decimate]

/-- **`d`-decimated Horner identity** (`main.tex` Section 3, lines 510–518):
for any commutative semiring `R`, key `τ : R`, message blocks `P = (P₁, …, P_m)`, and decimation
factor `d > 0`, letting `χ_i = (m - i) mod d` (for 1-based `i = 1, …, d`),
`Horner_τ(P₁, …, P_m) = ∑_{i=1}^d τ^{χ_i} · Horner_{τ^d}(P_i, P_{i+d}, P_{i+2d}, …)`. -/
theorem horner_decimated {R : Type*} [CommSemiring R] (τ : R) (P : List R)
    {d : ℕ} (hd : 0 < d) :
    horner τ P =
      ∑ i : Fin d,
        τ ^ ((P.length - (i.val + 1)) % d) * horner (τ ^ d) (decimate d i P) := by
  rw [horner_eq_sum]
  -- Expand each decimated Horner evaluation via `horner_eq_sum` and absorb `τ ^ χ_i`.
  have hterm : ∀ i : Fin d,
      τ ^ ((P.length - (i.val + 1)) % d) * horner (τ ^ d) (decimate d i P) =
        ∑ k : Fin (decimateLen P.length d i.val),
          P[i.val + k.val * d]'(by
            have hk := k.isLt
            unfold decimateLen at hk
            split_ifs at hk with hi
            · have hle : k.val ≤ (P.length - 1 - i.val) / d := by omega
              have hmul : k.val * d ≤ ((P.length - 1 - i.val) / d) * d :=
                Nat.mul_le_mul_right d hle
              have hdm : ((P.length - 1 - i.val) / d) * d ≤ P.length - 1 - i.val :=
                Nat.div_mul_le_self _ _
              omega
            · omega) * τ ^ (P.length - 1 - (i.val + k.val * d)) := by
    intro i
    rw [horner_eq_sum, Finset.mul_sum]
    have hlen : (decimate d i P).length = decimateLen P.length d i.val := length_decimate d i P
    refine Finset.sum_equiv (finCongr hlen) (fun _ => by simp) fun k _ => ?_
    have hk : k.val < decimateLen P.length d i.val := hlen ▸ k.isLt
    have hi : i.val < P.length := by
      unfold decimateLen at hk
      split_ifs at hk with h
      · exact h
      · omega
    have hL : decimateLen P.length d i.val = (P.length - 1 - i.val) / d + 1 := by
      simp [decimateLen, hi]
    have hidx : i.val + k.val * d < P.length := by
      rw [hL] at hk
      have hle : k.val ≤ (P.length - 1 - i.val) / d := by omega
      have hmul : k.val * d ≤ ((P.length - 1 - i.val) / d) * d := Nat.mul_le_mul_right d hle
      have hdm : ((P.length - 1 - i.val) / d) * d ≤ P.length - 1 - i.val :=
        Nat.div_mul_le_self _ _
      omega
    have hexp :
        (P.length - (i.val + 1)) % d + d * ((decimate d i P).length - 1 - k.val) =
          P.length - 1 - (i.val + k.val * d) := by
      generalize hkv : k.val = kv
      rw [hkv] at hk
      rw [hlen, hL, Nat.add_sub_cancel]
      have hsub : P.length - (i.val + 1) = P.length - 1 - i.val := by omega
      rw [hsub]
      have hdivmod := Nat.mod_add_div (P.length - 1 - i.val) d
      have hkle : kv ≤ (P.length - 1 - i.val) / d := by omega
      have hdist : d * ((P.length - 1 - i.val) / d - kv) + d * kv =
          d * ((P.length - 1 - i.val) / d) := by
        rw [← Nat.mul_add, Nat.sub_add_cancel hkle]
      have hkmul : kv * d = d * kv := Nat.mul_comm _ _
      omega
    simp only [finCongr_apply, Fin.val_cast, getElem_decimate d i P k.val k.isLt hidx, ← pow_mul]
    calc τ ^ ((P.length - (i.val + 1)) % d) *
            (P[i.val + k.val * d] * τ ^ (d * ((decimate d i P).length - 1 - k.val)))
        = P[i.val + k.val * d] *
            (τ ^ ((P.length - (i.val + 1)) % d) *
              τ ^ (d * ((decimate d i P).length - 1 - k.val))) := by ring
      _ = P[i.val + k.val * d] *
            τ ^ ((P.length - (i.val + 1)) % d + d * ((decimate d i P).length - 1 - k.val)) := by
          rw [pow_add]
      _ = P[i.val + k.val * d] * τ ^ (P.length - 1 - (i.val + k.val * d)) := by rw [hexp]
  simp_rw [hterm]
  -- Biject `(Σ i : Fin d, Fin (decimateLen P.length d i.val))` with `Fin P.length`.
  let e : (Σ i : Fin d, Fin (decimateLen P.length d i.val)) ≃ Fin P.length :=
    { toFun := fun ⟨i, k⟩ =>
        ⟨i.val + k.val * d, by
          have hk := k.isLt
          unfold decimateLen at hk
          split_ifs at hk with hi
          · have hle : k.val ≤ (P.length - 1 - i.val) / d := by omega
            have hmul : k.val * d ≤ ((P.length - 1 - i.val) / d) * d :=
              Nat.mul_le_mul_right d hle
            have hdm : ((P.length - 1 - i.val) / d) * d ≤ P.length - 1 - i.val :=
              Nat.div_mul_le_self _ _
            omega
          · omega⟩
      invFun := fun j =>
        ⟨⟨j.val % d, Nat.mod_lt _ hd⟩,
          ⟨j.val / d, by
            have hj : j.val < P.length := j.isLt
            have hmod : j.val % d < P.length := lt_of_le_of_lt (Nat.mod_le _ _) hj
            simp only [decimateLen, hmod, ↓reduceIte]
            have hdm := Nat.mod_add_div j.val d
            have hle : d * (j.val / d) ≤ P.length - 1 - j.val % d := by omega
            have hdiv : j.val / d ≤ (P.length - 1 - j.val % d) / d := by
              rw [Nat.le_div_iff_mul_le hd, Nat.mul_comm]
              exact hle
            omega⟩⟩
      left_inv := fun ⟨i, k⟩ => by
        have hi : (i.val + k.val * d) % d = i.val := by
          rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.isLt]
        have hk : (i.val + k.val * d) / d = k.val := by
          rw [Nat.add_mul_div_right _ _ hd, Nat.div_eq_of_lt i.isLt, zero_add]
        refine Sigma.ext (Fin.ext hi) ?_
        exact (Fin.heq_ext_iff (by simp [hi])).2 hk
      right_inv := fun j => by
        apply Fin.ext
        change j.val % d + j.val / d * d = j.val
        rw [Nat.mul_comm]
        exact Nat.mod_add_div j.val d }
  let g : Fin P.length → R := fun j => P[j.val] * τ ^ (P.length - 1 - j.val)
  symm
  calc (∑ i : Fin d, ∑ k : Fin (decimateLen P.length d i.val), g (e ⟨i, k⟩))
      = ∑ p : Σ i : Fin d, Fin (decimateLen P.length d i.val), g (e p) :=
        (Fintype.sum_sigma (fun p => g (e p))).symm
    _ = ∑ j : Fin P.length, g j := Fintype.sum_equiv e _ _ fun _ => rfl

/-- Specialization of `horner_decimated` to `d = 4` (4-stage pipelined multiplier,
`main.tex` line 520). -/
theorem horner_decimated_four {R : Type*} [CommSemiring R] (τ : R) (P : List R) :
    horner τ P =
      ∑ i : Fin 4,
        τ ^ ((P.length - (i.val + 1)) % 4) * horner (τ ^ 4) (decimate 4 i P) :=
  horner_decimated τ P (by omega)

/-- Specialization of `horner_decimated` to `d = 8` (`FAST[AES,Horner]-2` using two 4-stage
pipelined multipliers, `main.tex` lines 599–601). -/
theorem horner_decimated_eight {R : Type*} [CommSemiring R] (τ : R) (P : List R) :
    horner τ P =
      ∑ i : Fin 8,
        τ ^ ((P.length - (i.val + 1)) % 8) * horner (τ ^ 8) (decimate 8 i P) :=
  horner_decimated τ P (by omega)

/-! ### FAST Horner hash functions `h_τ`, `h'_τ` and `Δ`-universality (Equations 2–3) -/

/-- The first FAST Horner hash function `h_τ(T, X₃‖⋯‖X_m) = τ · Horner_τ(1, X₃, …, X_m, T)`
(`main.tex` Equation `eq:flPoly`, line 377). -/
def fastHornerHash {R : Type*} [Semiring R] (τ T : R) (X : List R) : R :=
  τ * horner τ (1 :: (X ++ [T]))

/-- The second FAST Horner hash function `h'_τ(T, X₃‖⋯‖X_m) = τ² · Horner_τ(1, X₃, …, X_m, T)`
(`main.tex` Equation `eq:flPoly1`, line 378). -/
def fastHornerHash' {R : Type*} [Semiring R] (τ T : R) (X : List R) : R :=
  τ ^ 2 * horner τ (1 :: (X ++ [T]))

/-- `fastHornerHash` equals `Cslib.Probability.xpolyHash` on `X ++ [T]`. -/
theorem fastHornerHash_eq_xpolyHash {F : Type*} [Field F] (τ T : F) (X : List F) :
    fastHornerHash τ T X = Cslib.Probability.xpolyHash τ (X ++ [T]) := by
  rw [fastHornerHash, horner_cons_one_eq_polyHash, Cslib.Probability.xpolyHash]

/-- `fastHornerHash'` equals `τ * Cslib.Probability.xpolyHash` on `X ++ [T]`. -/
theorem fastHornerHash'_eq_mul_xpolyHash {F : Type*} [Field F] (τ T : F) (X : List F) :
    fastHornerHash' τ T X = τ * Cslib.Probability.xpolyHash τ (X ++ [T]) := by
  rw [fastHornerHash', horner_cons_one_eq_polyHash, Cslib.Probability.xpolyHash, pow_two,
    mul_assoc]

/-- `fastHornerHash'` is `τ` times `fastHornerHash`. -/
theorem fastHornerHash'_eq_mul_fastHornerHash {R : Type*} [Semiring R] (τ T : R) (X : List R) :
    fastHornerHash' τ T X = τ * fastHornerHash τ T X := by
  rw [fastHornerHash', fastHornerHash, pow_two, mul_assoc]

/-- Difference cancellation of the constant leading term `1` for fixed-length inputs:
`fastHornerHash τ T₁ (List.ofFn X₁) - fastHornerHash τ T₂ (List.ofFn X₂)` equals
`τ * (coeffPolyHash τ (Fin.snoc X₁ T₁) - coeffPolyHash τ (Fin.snoc X₂ T₂))`. -/
theorem fastHornerHash_sub_eq {F : Type*} [Field F] (τ : F) {m : ℕ}
    (T₁ T₂ : F) (X₁ X₂ : Fin m → F) :
    fastHornerHash τ T₁ (List.ofFn X₁) - fastHornerHash τ T₂ (List.ofFn X₂) =
      τ * Cslib.Probability.coeffPolyHash τ (Fin.snoc X₁ T₁) -
        τ * Cslib.Probability.coeffPolyHash τ (Fin.snoc X₂ T₂) := by
  have hsnoc : ∀ (X : Fin m → F) (T : F),
      List.ofFn X ++ [T] = List.ofFn (Fin.snoc X T) := fun X T => by
    rw [List.ofFn_succ_last]
    simp
  rw [fastHornerHash_eq_xpolyHash, fastHornerHash_eq_xpolyHash, hsnoc, hsnoc,
    Cslib.Probability.xpolyHash, Cslib.Probability.xpolyHash,
    Cslib.Probability.polyHash_ofFn_eq, Cslib.Probability.polyHash_ofFn_eq]
  ring

/-- **AXU (`Δ`-universality) of `fastHornerHash`** on fixed-length inputs (`m` tail blocks plus
tweak `T`, i.e., `m + 1` hashed blocks; `main.tex` lines 226, 377): for uniform `τ ∈ F`, the
family is `(m + 1) / |F|`-`Δ`-universal. -/
theorem isDeltaUniversalHash_fastHornerHash {F : Type*} [Field F] [Fintype F] (m : ℕ) :
    Cslib.Probability.IsDeltaUniversalHash
      (Cslib.Probability.PMF.uniformOfFintype F)
      (fun τ (p : F × (Fin m → F)) => fastHornerHash τ p.1 (List.ofFn p.2))
      (((m + 1 : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  have hbase := Cslib.Probability.isDeltaUniversalHash_mul_coeffPolyHash (F := F) (m + 1)
  intro p₁ p₂ hne d
  have hsnoc_ne : Fin.snoc (α := fun _ => F) p₁.2 p₁.1 ≠ Fin.snoc (α := fun _ => F) p₂.2 p₂.1 := by
    intro heq
    apply hne
    ext
    · simpa using congrFun heq (Fin.last m)
    · rename_i i
      simpa using congrFun heq i.castSucc
  have hset :
      {τ : F | fastHornerHash τ p₁.1 (List.ofFn p₁.2) -
          fastHornerHash τ p₂.1 (List.ofFn p₂.2) = d} =
      {τ : F | τ * Cslib.Probability.coeffPolyHash τ (Fin.snoc p₁.2 p₁.1) -
          τ * Cslib.Probability.coeffPolyHash τ (Fin.snoc p₂.2 p₂.1) = d} := by
    ext τ
    simp only [Set.mem_ofPred_eq, fastHornerHash_sub_eq]
  rw [hset]
  exact hbase (Fin.snoc p₁.2 p₁.1) (Fin.snoc p₂.2 p₂.1) hsnoc_ne d

/-- **AXU (`Δ`-universality) of `fastHornerHash'`** on fixed-length inputs (`m` tail blocks plus
tweak `T`; `main.tex` lines 226, 378): for uniform `τ ∈ F`, the family is
`(m + 2) / |F|`-`Δ`-universal. -/
theorem isDeltaUniversalHash_fastHornerHash' {F : Type*} [Field F] [Fintype F] (m : ℕ) :
    Cslib.Probability.IsDeltaUniversalHash
      (Cslib.Probability.PMF.uniformOfFintype F)
      (fun τ (p : F × (Fin m → F)) => fastHornerHash' τ p.1 (List.ofFn p.2))
      (((m + 2 : ℕ) : ℝ≥0∞) / Fintype.card F) := by
  classical
  refine Cslib.Probability.IsDeltaUniversalHash.of_card_le fun p₁ p₂ hne d => ?_
  have hsnoc_ne : Fin.snoc (α := fun _ => F) p₁.2 p₁.1 ≠ Fin.snoc (α := fun _ => F) p₂.2 p₂.1 := by
    intro heq
    apply hne
    ext
    · simpa using congrFun heq (Fin.last m)
    · rename_i i
      simpa using congrFun heq i.castSucc
  let v : Fin (m + 1) → F := Fin.snoc p₁.2 p₁.1 - Fin.snoc p₂.2 p₂.1
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr hsnoc_ne
  -- Build the polynomial `Q(X) = X² · (∑ j, v (rev j) X^j) - C d` of degree `≤ m + 2`.
  let P : Polynomial F :=
    ∑ j : Fin (m + 1), Polynomial.monomial j.val (v (Fin.rev j))
  let Q : Polynomial F := Polynomial.X ^ 2 * P - Polynomial.C d
  have hP_eval : ∀ τ : F, P.eval τ = Cslib.Probability.coeffPolyHash τ v := fun τ => by
    rw [Cslib.Probability.coeffPolyHash_eq_polynomialHash_rev, Cslib.Probability.polynomialHash]
    change Polynomial.evalRingHom τ P = _
    simp only [P, map_sum, Polynomial.coe_evalRingHom, Polynomial.eval_monomial,
      Function.comp_apply]
  have hQ_eval : ∀ τ : F,
      Q.eval τ =
        fastHornerHash' τ p₁.1 (List.ofFn p₁.2) - fastHornerHash' τ p₂.1 (List.ofFn p₂.2) - d :=
    fun τ => by
      have hdiff :
          fastHornerHash' τ p₁.1 (List.ofFn p₁.2) - fastHornerHash' τ p₂.1 (List.ofFn p₂.2) =
            τ ^ 2 * Cslib.Probability.coeffPolyHash τ v := by
        rw [fastHornerHash'_eq_mul_fastHornerHash, fastHornerHash'_eq_mul_fastHornerHash,
          ← mul_sub, fastHornerHash_sub_eq]
        have hlin : Cslib.Probability.coeffPolyHash τ (Fin.snoc p₁.2 p₁.1) -
            Cslib.Probability.coeffPolyHash τ (Fin.snoc p₂.2 p₂.1) =
            Cslib.Probability.coeffPolyHash τ v := by
          have := (Cslib.Probability.coeffPolyHashLinear τ (m + 1)).map_sub
            (Fin.snoc p₁.2 p₁.1) (Fin.snoc p₂.2 p₂.1)
          simpa [v] using this.symm
        calc τ * (τ * Cslib.Probability.coeffPolyHash τ (Fin.snoc p₁.2 p₁.1) -
                τ * Cslib.Probability.coeffPolyHash τ (Fin.snoc p₂.2 p₂.1))
            = τ ^ 2 * (Cslib.Probability.coeffPolyHash τ (Fin.snoc p₁.2 p₁.1) -
                Cslib.Probability.coeffPolyHash τ (Fin.snoc p₂.2 p₂.1)) := by ring
          _ = τ ^ 2 * Cslib.Probability.coeffPolyHash τ v := by rw [hlin]
      simp [Q, hP_eval, hdiff]
  have hP_coeff : ∀ k : ℕ, P.coeff k =
      ∑ j : Fin (m + 1), if j.val = k then v (Fin.rev j) else 0 := fun k => by
    change Polynomial.lcoeff F k P = _
    simp only [P, map_sum, Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply]
  have hP_ne : P ≠ 0 := by
    obtain ⟨idx, hidx⟩ : ∃ idx : Fin (m + 1), v idx ≠ 0 := by
      by_contra h
      push Not at h
      exact hv_ne (funext h)
    intro hP0
    have hcoeff := congrArg (fun p : Polynomial F => p.coeff (Fin.rev idx).val) hP0
    rw [hP_coeff, Polynomial.coeff_zero, Finset.sum_eq_single (Fin.rev idx)] at hcoeff
    · simp only [↓reduceIte, Fin.rev_rev] at hcoeff
      exact hidx hcoeff
    · intro j _ hj
      have hne' : j.val ≠ (Fin.rev idx).val := fun h => hj (Fin.ext h)
      exact ite_eq_right_iff.mpr fun h => absurd h hne'
    · intro h
      exact absurd (Finset.mem_univ _) h
  have hQ_ne : Q ≠ 0 := by
    intro hQ0
    have hX2P : Polynomial.X ^ 2 * P = Polynomial.C d := sub_eq_zero.mp hQ0
    obtain ⟨idx, hidx⟩ : ∃ idx : Fin (m + 1), P.coeff idx.val ≠ 0 := by
      by_contra h
      push Not at h
      apply hP_ne
      ext k
      rw [hP_coeff, Polynomial.coeff_zero]
      by_cases hk : k < m + 1
      · simpa [hP_coeff] using h ⟨k, hk⟩
      · refine Finset.sum_eq_zero fun j _ => ?_
        have : j.val ≠ k := by omega
        simp [this]
    have hcoeff := congrArg (fun p : Polynomial F => p.coeff (idx.val + 2)) hX2P
    have h1 : (Polynomial.X ^ 2 * P).coeff (idx.val + 2) = P.coeff idx.val := by
      rw [mul_comm, Polynomial.coeff_mul_X_pow]
    have h2 : (Polynomial.C d : Polynomial F).coeff (idx.val + 2) = 0 :=
      Polynomial.coeff_C_of_ne_zero (by omega)
    rw [h1, h2] at hcoeff
    exact hidx hcoeff
  have hP_deg : P.natDegree ≤ m := by
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ => ?_
    exact (Polynomial.natDegree_monomial_le _).trans (Nat.lt_succ_iff.mp j.isLt)
  have hQ_deg : Q.natDegree ≤ m + 2 := by
    calc Q.natDegree
        ≤ max (Polynomial.X ^ 2 * P).natDegree (Polynomial.C d).natDegree :=
          Polynomial.natDegree_sub_le _ _
      _ ≤ max (2 + P.natDegree) 0 := by
          gcongr
          · calc (Polynomial.X ^ 2 * P).natDegree
                ≤ (Polynomial.X ^ 2 : Polynomial F).natDegree + P.natDegree :=
                  Polynomial.natDegree_mul_le
              _ = 2 + P.natDegree := by simp
          · simp
      _ = 2 + P.natDegree := Nat.max_zero _
      _ ≤ m + 2 := by omega
  have hsub_roots :
      (Finset.univ.filter fun τ : F =>
        fastHornerHash' τ p₁.1 (List.ofFn p₁.2) - fastHornerHash' τ p₂.1 (List.ofFn p₂.2) = d) ⊆
      Q.roots.toFinset := by
    intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hτ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hQ_ne, Polynomial.IsRoot, hQ_eval, hτ,
      sub_self]
  calc (Finset.univ.filter fun τ : F =>
          fastHornerHash' τ p₁.1 (List.ofFn p₁.2) -
            fastHornerHash' τ p₂.1 (List.ofFn p₂.2) = d).card
      ≤ Q.roots.toFinset.card := Finset.card_le_card hsub_roots
    _ ≤ Q.roots.card := Multiset.toFinset_card_le _
    _ ≤ Q.natDegree := Polynomial.card_roots' Q
    _ ≤ m + 2 := hQ_deg

end Papers.arxiv_2408_14113
