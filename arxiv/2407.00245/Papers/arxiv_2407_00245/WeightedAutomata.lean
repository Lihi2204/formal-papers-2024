module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ekaterina Piotrovskaya, Leo Lobski, Fabio
   Zanasi, "Learning Closed Signal Flow Graphs", arXiv:2407.00245,
   https://arxiv.org/abs/2407.00245. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Papers.arxiv_2407_00245.RationalStreams

import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Weighted Finite Automata and Weighted Stream Automata

Formalizes Section 2.3 (`main.tex:108-135`), the Remark in Section 3 (`main.tex:172-194`), and
the WFA part of Theorem `thm:correctness` (`main.tex:226-245`) of *Learning Closed Signal Flow
Graphs* (`arXiv:2407.00245`).

## Main definitions

* `Papers.arxiv_2407_00245.WFA`: weighted finite automaton `(Q, o, t)` over a field `k` and
  alphabet `A` (`main.tex:109`).
* `Papers.arxiv_2407_00245.WSA`: weighted stream automaton `(Q, o, t)` corresponding to the
  singleton-alphabet specialization (`main.tex:115`).
* `Papers.arxiv_2407_00245.WSA.pathCost` and `WSA.stream`: path-weight semantics of a WSA
  (`main.tex:129, 226`).
* `Papers.arxiv_2407_00245.companionWSA`: the companion WSA built from stream prefixes and
  recurrence coefficients (`main.tex:134, 172-194, 207-211`).

## Main results

* `WSA.stream_eq_pow_mulVec`: the stream represented by state `q` equals `(T ^ n *ᵥ o) q`.
* `rationalOrder_le_card_of_wsa`: any finite WSA state representing `σ` has at least
  `rationalOrder σ` states.
* `isRationalStream_iff_exists_wsa`: Theorem (`\label{Linear System to WSA}`, `main.tex:130-133`):
  a stream `σ` over `k` is rational iff it is represented by some state of a finite `k`-valued WSA.
* `linearStreamWSA_stream_zero`: verification of the paper's 2-state WSA example
  (`main.tex:116-129`) computing `σₙ = a + n + 1`.
-/

public section

namespace Papers.arxiv_2407_00245

universe u v w

/-- A weighted finite automaton (WFA) over scalar type `k`, alphabet `A`, and state type `Q`,
represented coalgebraically as `(o, t)` (`main.tex:109-113`). -/
@[ext]
structure WFA (k : Type u) (A : Type v) (Q : Type w) where
  /-- Output (final) weight of each state. -/
  output : Q → k
  /-- Transition weight `t q a q'` from state `q` to `q'` on symbol `a`. -/
  trans : Q → A → Q → k

/-- A weighted stream automaton (WSA) over scalar type `k` and state type `Q`, i.e. a WFA on a
singleton alphabet (`main.tex:115`). -/
@[ext]
structure WSA (k : Type u) (Q : Type w) where
  /-- Output weight of each state. -/
  output : Q → k
  /-- Transition weight `t q q'` from state `q` to `q'`. -/
  trans : Q → Q → k

/-- Equivalence between weighted stream automata and weighted finite automata over the singleton
alphabet `PUnit` (`main.tex:115`). -/
@[expose, simps]
def wsaEquivWFAUnit (k : Type u) (Q : Type w) : WSA k Q ≃ WFA k PUnit Q where
  toFun W := ⟨W.output, fun q _ q' ↦ W.trans q q'⟩
  invFun M := ⟨M.output, fun q q' ↦ M.trans q PUnit.unit q'⟩
  left_inv _ := rfl
  right_inv _ := rfl

namespace WSA

section MatrixDef

variable {k : Type u} {Q : Type w}

/-- The transition matrix `T q q' = W.trans q q'` of a WSA. -/
def transMatrix (W : WSA k Q) : Matrix Q Q k :=
  Matrix.of W.trans

@[simp]
theorem transMatrix_apply (W : WSA k Q) (q q' : Q) : W.transMatrix q q' = W.trans q q' := by
  rfl

end MatrixDef

section SemiringSemantics

variable {k : Type u} {Q : Type w} [CommSemiring k]

/-- The cost of a length-`R` state path `p : Fin (R + 1) → Q`, defined as the product of its
transition weights and the output weight of its final state (`main.tex:129, 226`). -/
def pathCost (W : WSA k Q) {R : ℕ} (p : Fin (R + 1) → Q) : k :=
  (∏ i : Fin R, W.trans (p i.castSucc) (p i.succ)) * W.output (p (Fin.last R))

@[simp]
theorem pathCost_zero (W : WSA k Q) (p : Fin 1 → Q) :
    W.pathCost p = W.output (p 0) := by
  simp [pathCost]

theorem pathCost_cons_succ (W : WSA k Q) {R : ℕ} (q : Q) (q' : Q) (p : Fin R → Q) :
    W.pathCost (Fin.cons q (Fin.cons q' p)) = W.trans q q' * W.pathCost (Fin.cons q' p) := by
  simp only [pathCost, Fin.prod_univ_succ, Fin.castSucc_zero, Fin.cons_zero, Fin.castSucc_succ,
    Fin.cons_succ, mul_assoc]
  rfl

/-- The stream computed (represented) by state `q` of a finite WSA `W`, whose `R`-th entry is the
sum of costs of all length-`R` paths starting at `q` (`main.tex:129, 226`). -/
def stream [Fintype Q] (W : WSA k Q) (q : Q) : ℕ → k :=
  fun R ↦ ∑ p : Fin R → Q, W.pathCost (Fin.cons q p)

/-- Equivalence with summing over all length-`R` paths `p : Fin (R + 1) → Q` pinned at `p 0 = q`
(`main.tex:226`). -/
theorem stream_eq_sum_paths [Fintype Q] [DecidableEq Q] (W : WSA k Q) (q : Q) (R : ℕ) :
    W.stream q R = ∑ p : { p : Fin (R + 1) → Q // p 0 = q }, W.pathCost p.1 := by
  let e : (Fin R → Q) ≃ { p : Fin (R + 1) → Q // p 0 = q } :=
    { toFun := fun p ↦ ⟨Fin.cons q p, rfl⟩
      invFun := fun p ↦ Fin.tail p.1
      left_inv := fun p ↦ by funext i; simp
      right_inv := fun p ↦ by
        ext i
        refine Fin.cases ?_ ?_ i
        · simp [p.2]
        · intro j
          simp only [Fin.cons_succ]
          rfl }
  unfold stream
  exact Fintype.sum_equiv e _ _ fun _ ↦ rfl

@[simp]
theorem stream_zero [Fintype Q] (W : WSA k Q) (q : Q) :
    W.stream q 0 = W.output q := by
  unfold stream
  rw [Fintype.sum_unique]
  simp [pathCost]

theorem stream_succ [Fintype Q] (W : WSA k Q) (q : Q) (R : ℕ) :
    W.stream q (R + 1) = ∑ q' : Q, W.trans q q' * W.stream q' R := by
  unfold stream
  let e := Fin.consEquiv (fun _ : Fin (R + 1) ↦ Q)
  rw [← Fintype.sum_equiv e (fun x : Q × (Fin R → Q) ↦ W.pathCost (Fin.cons q (e x)))
    (fun p : Fin (R + 1) → Q ↦ W.pathCost (Fin.cons q p)) (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q' _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  simpa [e, Fin.consEquiv_apply] using W.pathCost_cons_succ q q' p

/-- Matrix-power characterization of the stream computed by a WSA: `W.stream q n = (T ^ n *ᵥ o) q`.
-/
theorem stream_eq_pow_mulVec [Fintype Q] [DecidableEq Q] (W : WSA k Q) (q : Q) (n : ℕ) :
    W.stream q n = Matrix.mulVec (W.transMatrix ^ n) W.output q := by
  induction n generalizing q with
  | zero =>
    simp
  | succ n ih =>
    rw [stream_succ, pow_succ', ← Matrix.mulVec_mulVec]
    change ∑ q' : Q, W.trans q q' * W.stream q' n =
      ∑ q' : Q, W.trans q q' * Matrix.mulVec (W.transMatrix ^ n) W.output q'
    refine Finset.sum_congr rfl fun q' _ ↦ ?_
    rw [ih q']

end SemiringSemantics

end WSA

section RationalEquivalence

variable {k : Type u} [Field k]

/-- The companion WSA on `Fin n` with outputs `vals`, forward unit transitions `s ↦ s + 1` for
`s < n - 1`, and feedback transitions `n - 1 ↦ s` weighted by `coeffs s`
(`main.tex:134, 172-194, 207-211`). -/
def companionWSA (n : ℕ) (vals coeffs : Fin n → k) : WSA k (Fin n) where
  output := vals
  trans s s' :=
    if s.1 + 1 = n then coeffs s'
    else if s'.1 = s.1 + 1 then 1
    else 0

@[simp]
theorem companionWSA_output (n : ℕ) (vals coeffs : Fin n → k) (s : Fin n) :
    (companionWSA n vals coeffs).output s = vals s := by
  rfl

/-- Transition weight formula of `companionWSA`. -/
theorem companionWSA_trans (n : ℕ) (vals coeffs : Fin n → k) (s s' : Fin n) :
    (companionWSA n vals coeffs).trans s s' =
      if s.1 + 1 = n then coeffs s' else if s'.1 = s.1 + 1 then 1 else 0 := by
  rfl

theorem companionWSA_stream_succ_of_lt {n : ℕ} (vals coeffs : Fin n → k)
    {s : Fin n} (hs : s.1 + 1 < n) (m : ℕ) :
    (companionWSA n vals coeffs).stream s (m + 1) =
      (companionWSA n vals coeffs).stream ⟨s.1 + 1, hs⟩ m := by
  rw [WSA.stream_succ]
  have hne : s.1 + 1 ≠ n := by omega
  have hsum :
      ∑ s' : Fin n, (companionWSA n vals coeffs).trans s s' *
        (companionWSA n vals coeffs).stream s' m =
      ∑ s' : Fin n, if s' = ⟨s.1 + 1, hs⟩ then
        (companionWSA n vals coeffs).stream s' m else 0 := by
    refine Finset.sum_congr rfl fun s' _ ↦ ?_
    simp only [companionWSA, hne, ↓reduceIte]
    by_cases h : s' = ⟨s.1 + 1, hs⟩
    · subst h; simp
    · have hval : s'.1 ≠ s.1 + 1 := fun hv ↦ h (Fin.ext hv)
      simp [h, hval]
  rw [hsum, Finset.sum_ite_eq']
  simp

theorem companionWSA_stream_succ_last {n : ℕ} (hn : 0 < n) (vals coeffs : Fin n → k) (m : ℕ) :
    (companionWSA n vals coeffs).stream ⟨n - 1, by omega⟩ (m + 1) =
      ∑ s' : Fin n, coeffs s' * (companionWSA n vals coeffs).stream s' m := by
  rw [WSA.stream_succ]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  have hlast : n - 1 + 1 = n := by omega
  simp [companionWSA, hlast]

/-- First `n` stream values of `companionWSA` from state `0`: `sⱼ = vals j` for every `j < n`
(`main.tex:235-242`). -/
theorem companionWSA_stream_lt {n : ℕ} (vals coeffs : Fin n → k) (j : Fin n) :
    (companionWSA n vals coeffs).stream ⟨0, Nat.zero_lt_of_lt j.2⟩ j.1 = vals j := by
  suffices h : ∀ (r : ℕ) (s : Fin n) (hs : s.1 + r < n),
      (companionWSA n vals coeffs).stream s r = vals ⟨s.1 + r, hs⟩ by
    simpa using h j.1 ⟨0, Nat.zero_lt_of_lt j.2⟩ (by simp)
  intro r
  induction r with
  | zero =>
    intro s hs
    simp [companionWSA]
  | succ r ih =>
    intro s hs
    rw [companionWSA_stream_succ_of_lt vals coeffs (by omega : s.1 + 1 < n) r]
    have hnext := ih ⟨s.1 + 1, by omega⟩ (by dsimp only; omega)
    rw [hnext]
    congr 1
    ext
    dsimp only
    omega

/-- Value of `companionWSA` at step `n` from state `0`: `sₙ = ∑ s, coeffs s * vals s`
(`main.tex:244`). -/
theorem companionWSA_stream_eq_n {n : ℕ} (hn : 0 < n) (vals coeffs : Fin n → k) :
    (companionWSA n vals coeffs).stream ⟨0, hn⟩ n = ∑ s : Fin n, coeffs s * vals s := by
  suffices h : ∀ (r : ℕ) (s : Fin n) (hs : s.1 + r + 1 = n),
      (companionWSA n vals coeffs).stream s (r + 1) = ∑ s' : Fin n, coeffs s' * vals s' by
    have h0 := h (n - 1) ⟨0, hn⟩ (by dsimp only; omega)
    have hidx : n - 1 + 1 = n := by omega
    simpa [hidx] using h0
  intro r
  induction r with
  | zero =>
    intro s hs
    have hseq : s = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
    rw [hseq, companionWSA_stream_succ_last hn vals coeffs 0]
    simp [companionWSA]
  | succ r ih =>
    intro s hs
    rw [companionWSA_stream_succ_of_lt vals coeffs (by omega : s.1 + 1 < n) (r + 1)]
    exact ih ⟨s.1 + 1, by omega⟩ (by dsimp only; omega)

/-- Closed-table prefix agreement for `companionWSA`: if `σ (n + e) = ∑ s, coeffs s * σ (s + e)`
for all `e < n`, then every state `s : Fin n` agrees with `σ (s + m)` for all `m < n`. -/
theorem companionWSA_stream_prefix_of_closed {n : ℕ} {σ : ℕ → k} {coeffs : Fin n → k}
    (hclosed : ∀ e : Fin n, σ (n + e.1) = ∑ s : Fin n, coeffs s * σ (s.1 + e.1))
    (m : ℕ) (hm : m < n) (s : Fin n) :
    (companionWSA n (fun j ↦ σ j.1) coeffs).stream s m = σ (s.1 + m) := by
  induction m generalizing s with
  | zero =>
    simp [companionWSA]
  | succ m ih =>
    by_cases hs : s.1 + 1 < n
    · rw [companionWSA_stream_succ_of_lt _ _ hs m, ih (by omega) ⟨s.1 + 1, hs⟩]
      congr 1
      dsimp only
      omega
    · have hpos : 0 < n := by omega
      have hseq : s = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hseq, companionWSA_stream_succ_last hpos _ _ m]
      have hterm : ∀ s' : Fin n,
          coeffs s' * (companionWSA n (fun j ↦ σ j.1) coeffs).stream s' m =
            coeffs s' * σ (s'.1 + m) :=
        fun s' ↦ by rw [ih (by omega) s']
      rw [Finset.sum_congr rfl fun s' _ ↦ hterm s', ← hclosed ⟨m, by omega⟩]
      congr 1
      dsimp only
      omega

/-- Exact stream equality for `companionWSA` whenever `coeffs` gives a full recurrence
`iterDeriv σ n = ∑ s, coeffs s • iterDeriv σ s` (`main.tex:134, 232-245`). -/
theorem companionWSA_stream_eq_of_recurrence {n : ℕ} {σ : ℕ → k} {coeffs : Fin n → k}
    (hrec : iterDeriv σ n = ∑ s : Fin n, coeffs s • iterDeriv σ s.1)
    (m : ℕ) (s : Fin n) :
    (companionWSA n (fun j ↦ σ j.1) coeffs).stream s m = σ (s.1 + m) := by
  induction m generalizing s with
  | zero =>
    simp [companionWSA]
  | succ m ih =>
    by_cases hs : s.1 + 1 < n
    · rw [companionWSA_stream_succ_of_lt _ _ hs m, ih ⟨s.1 + 1, hs⟩]
      congr 1
      dsimp only
      omega
    · have hpos : 0 < n := by omega
      have hseq : s = ⟨n - 1, by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hseq, companionWSA_stream_succ_last hpos _ _ m]
      have hval := congrFun hrec m
      rw [Finset.sum_apply] at hval
      simp only [iterDeriv_apply, Pi.smul_apply, smul_eq_mul] at hval
      have hidx : (⟨n - 1, by omega⟩ : Fin n).1 + (m + 1) = n + m := by
        dsimp only
        omega
      rw [hidx, hval]
      refine Finset.sum_congr rfl fun s' _ ↦ ?_
      rw [ih s']

/-- Every stream represented by a state of a finite `k`-valued WSA satisfies a linear recurrence of
order `Fintype.card Q` (by Cayley-Hamilton on the transition matrix). -/
theorem exists_linearRecurrence_of_wsa {Q : Type w} [Fintype Q] (W : WSA k Q) (q : Q) :
    ∃ E : LinearRecurrence k, E.order = Fintype.card Q ∧ E.IsSolution (W.stream q) := by
  classical
  set d := Fintype.card Q
  set T := W.transMatrix
  set P := T.charpoly
  have hdeg : P.natDegree = d := Matrix.charpoly_natDegree_eq_dim T
  have hmonic : P.Monic := Matrix.charpoly_monic T
  have hch : Polynomial.aeval T P = 0 := Matrix.aeval_self_charpoly T
  have hpow : T ^ d = ∑ i : Fin d, (-P.coeff i.1) • T ^ i.1 := by
    have hexpand :
        Polynomial.aeval T P =
          (∑ i ∈ Finset.range d, P.coeff i • T ^ i) + T ^ d := by
      rw [Polynomial.aeval_eq_sum_range, hdeg, Finset.sum_range_succ,
        ← hdeg, hmonic.coeff_natDegree, one_smul]
    rw [hexpand] at hch
    have hneg : T ^ d = -(∑ i ∈ Finset.range d, P.coeff i • T ^ i) :=
      eq_neg_of_add_eq_zero_right hch
    rw [hneg, ← Finset.sum_neg_distrib, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [neg_smul]
  refine ⟨⟨d, fun i ↦ -P.coeff i.1⟩, rfl, fun n ↦ ?_⟩
  change W.stream q (n + d) = ∑ i : Fin d, (-P.coeff i.1) * W.stream q (n + i.1)
  rw [W.stream_eq_pow_mulVec q (n + d), pow_add, hpow, Finset.mul_sum]
  rw [Matrix.sum_mulVec, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_smul, Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, ← pow_add,
    ← W.stream_eq_pow_mulVec q (n + i.1)]

/-- Every stream represented by a state of a finite `k`-valued WSA is rational. -/
theorem isRationalStream_of_wsa {Q : Type w} [Fintype Q] (W : WSA k Q) (q : Q) :
    IsRationalStream (W.stream q) := by
  rcases exists_linearRecurrence_of_wsa W q with ⟨E, _, hsol⟩
  exact isRationalStream_of_linearRecurrence hsol

/-- State-count lower bound: any finite WSA with a state representing `σ` has at least
`rationalOrder σ` states. -/
theorem rationalOrder_le_card_of_wsa {Q : Type w} [Fintype Q] (W : WSA k Q) (q : Q) :
    rationalOrder (W.stream q) ≤ Fintype.card Q := by
  rcases exists_linearRecurrence_of_wsa W q with ⟨E, hord, hsol⟩
  simpa [hord] using rationalOrder_le_of_isSolution hsol

/-- Every rational stream is represented by state `0` of a companion WSA with
`max (rationalOrder σ) 1` states (`main.tex:130-134`). -/
theorem exists_wsa_of_isRationalStream {σ : ℕ → k} (hσ : IsRationalStream σ) :
    ∃ (n : ℕ) (W : WSA k (Fin n)) (q : Fin n),
      n = max (rationalOrder σ) 1 ∧ W.stream q = σ := by
  by_cases h0 : σ = 0
  · subst h0
    have hord : rationalOrder (0 : ℕ → k) = 0 :=
      (rationalOrder_eq_zero_iff isRationalStream_zero).mpr rfl
    refine ⟨1, companionWSA 1 (fun _ ↦ 0) 0, ⟨0, by omega⟩, by simp [hord], ?_⟩
    funext m
    have hrec : iterDeriv (0 : ℕ → k) 1 = ∑ s : Fin 1, (0 : Fin 1 → k) s • iterDeriv 0 s.1 := by
      simp
    simpa using companionWSA_stream_eq_of_recurrence (n := 1) (σ := 0) (coeffs := 0) hrec m
      ⟨0, by omega⟩
  · have hpos : 1 ≤ rationalOrder σ := (one_le_rationalOrder_iff hσ).mpr h0
    rcases (rationalOrder_spec hσ).2.2 with ⟨c, hc, _⟩
    refine ⟨rationalOrder σ, companionWSA (rationalOrder σ) (fun j ↦ σ j.1) c,
      ⟨0, by omega⟩, by omega, ?_⟩
    funext m
    simpa using companionWSA_stream_eq_of_recurrence hc m ⟨0, by omega⟩

/-- **Theorem (`\label{Linear System to WSA}`, `main.tex:130-133`)**: a stream `σ ∈ k^ω` is rational
if and only if there is a finite `k`-valued WSA `(Q, o, t)` and a state `q ∈ Q` representing `σ`.
-/
theorem isRationalStream_iff_exists_wsa {σ : ℕ → k} :
    IsRationalStream σ ↔
      ∃ (Q : Type u) (_ : Fintype Q) (W : WSA k Q) (q : Q), W.stream q = σ := by
  constructor
  · intro hσ
    rcases exists_wsa_of_isRationalStream hσ with ⟨n, W, q, _, hW⟩
    let W' : WSA k (ULift.{u} (Fin n)) :=
      ⟨fun s ↦ W.output s.down, fun s s' ↦ W.trans s.down s'.down⟩
    refine ⟨ULift.{u} (Fin n), inferInstance, W', ULift.up q, ?_⟩
    funext m
    suffices h : ∀ (r : ℕ) (s : Fin n), W'.stream (ULift.up s) r = W.stream s r by
      rw [h m q, hW]
    intro r
    induction r with
    | zero => intro s; simp [W']
    | succ r ih =>
      intro s
      rw [WSA.stream_succ, WSA.stream_succ]
      rw [Fintype.sum_equiv Equiv.ulift (fun u ↦ W'.trans (ULift.up s) u * W'.stream u r)
        (fun s' ↦ W.trans s s' * W.stream s' r)]
      intro u
      simp only [Equiv.ulift_apply, W']
      rw [← ih u.down]
  · rintro ⟨Q, _, W, q, rfl⟩
    exact isRationalStream_of_wsa W q

/-- The 2-state WSA example from `main.tex:116-129`, with outputs `o(q₁) = a + 1`, `o(q₂) = a + 2`
and transitions `t(q₁, q₂) = 1`, `t(q₂, q₁) = -1`, `t(q₂, q₂) = 2`. -/
def linearStreamWSA (a : k) : WSA k (Fin 2) where
  output := ![a + 1, a + 2]
  trans
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => -1
    | 1, 1 => 2

/-- Output weights of `linearStreamWSA a`. -/
theorem linearStreamWSA_output (a : k) :
    (linearStreamWSA a).output = ![a + 1, a + 2] := by
  rfl

/-- `linearStreamWSA a` coincides with the 2-state companion WSA for `![a + 1, a + 2]` and
`![-1, 2]`. -/
theorem companionWSA_eq_linearStreamWSA (a : k) :
    companionWSA 2 (![a + 1, a + 2] : Fin 2 → k) ![-1, 2] = linearStreamWSA a := by
  ext q q'
  · fin_cases q <;> rfl
  · fin_cases q <;> fin_cases q' <;> simp [companionWSA, linearStreamWSA]

/-- State `q₁` (index `0`) of `linearStreamWSA a` represents the stream `σₙ = a + n + 1`
(`main.tex:129`). -/
theorem linearStreamWSA_stream_zero (a : k) :
    (linearStreamWSA a).stream 0 = fun n : ℕ ↦ a + (n : k) + 1 := by
  have hboth : ∀ n : ℕ,
      (linearStreamWSA a).stream 0 n = a + (n : k) + 1 ∧
      (linearStreamWSA a).stream 1 n = a + (n : k) + 2 := by
    intro n
    induction n with
    | zero =>
      simp [linearStreamWSA]
    | succ n ih =>
      constructor
      · rw [WSA.stream_succ, Fin.sum_univ_two, ih.1, ih.2]
        change 0 * (a + ↑n + 1) + 1 * (a + ↑n + 2) = a + ↑(n + 1) + 1
        push_cast
        ring
      · rw [WSA.stream_succ, Fin.sum_univ_two, ih.1, ih.2]
        change (-1 : k) * (a + ↑n + 1) + 2 * (a + ↑n + 2) = a + ↑(n + 1) + 2
        push_cast
        ring
  funext n
  exact (hboth n).1

end RationalEquivalence

end Papers.arxiv_2407_00245
