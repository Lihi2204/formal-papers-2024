module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Verónica Becher, Olivier Carton, and Santiago Figueira, "Rauzy complexity and block entropy",
arXiv:2406.18383 (v2), https://arxiv.org/abs/2406.18383v2. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2406_18383.Defs

/-!
# Labeled Finite-State Markov Chains and Cylinder Probabilities

Finite-state symbol-labeled Markov chains, transition path weights, stationary cylinder-set
probabilities $\mu([w])$, expected word-occurrence identities, and Bernoulli Markov chains.

## Main declarations
- `LabeledMarkovChain`, `LabeledMarkovChain.transOut`, `pathWeight`, `cylProb`:
  finite-state symbol-labeled Markov chains, transition path weights, and stationary cylinder
  probabilities $\mu([w])$.
- `sum_cylProb_blockToWord`, `sum_cylProb_append_blockToWord`,
  `sum_cylProb_prepend_blockToWord`, `sum_cylProb_mul_occ`:
  cylinder normalization over $\mathbb{B}^k$ and expected word-occurrence count identity.
- `bernoulliChain`, `cylProb_bernoulliChain_cons`, `cylProb_bernoulliChain_half`:
  one-state Bernoulli Markov chains and their cylinder probabilities.

## Source correspondence
In `rauzydim_R2.tex` (`arXiv:2406.18383v2`), Sections 4 and 5:
- Cylinder measure $\mu([w])$ (Section 4, lines 1060–1065): `LabeledMarkovChain`, `cylProb`.
- Bernoulli measure $\mu(0) = \alpha, \mu(1) = 1 - \alpha$ (Section 4, lines 1073–1084):
  `bernoulliChain`.
- Outgoing symbol probabilities $\theta_{i,b}$ (Section 5, `Lemma~\ref{lem:snake}`):
  `LabeledMarkovChain.transOut`.

## Formalization Notes
See `README.md#formalization-notes` for the cylinder-measure product formula discrepancy on
line 1062 (`cylProb` uses the corrected $|w|$-step transition product).
-/

@[expose] public section

noncomputable section

open scoped BigOperators Topology
open Filter

namespace Papers.arxiv_2406_18383

/-! ### 1. Labeled Markov Chains and Cylinder Probabilities -/

section MarkovChains

/-- A finite-state Markov chain over state space `Q` with transitions labeled by `Bool` and a
stationary distribution `stat`. -/
@[ext]
structure LabeledMarkovChain (Q : Type*) [Fintype Q] where
  /-- Transition probability `trans q b q'` from `q` to `q'` emitting symbol `b`. -/
  trans : Q → Bool → Q → ℝ
  /-- All transition probabilities are nonnegative. -/
  trans_nonneg : ∀ q b q', 0 ≤ trans q b q'
  /-- Total outgoing transition probability from each state equals `1`. -/
  trans_sum_one : ∀ q, ∑ b : Bool, ∑ q' : Q, trans q b q' = 1
  /-- Stationary state distribution. -/
  stat : Q → ℝ
  /-- Stationary state probabilities are nonnegative. -/
  stat_nonneg : ∀ q, 0 ≤ stat q
  /-- Stationary state probabilities sum to `1`. -/
  stat_sum_one : ∑ q : Q, stat q = 1
  /-- Stationarity equation `∑_{q, b} stat q * trans q b q' = stat q'`. -/
  stat_stationary : ∀ q', ∑ q : Q, ∑ b : Bool, stat q * trans q b q' = stat q'

namespace LabeledMarkovChain

variable {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q)

/-- Total probability `θ_{q, b}` of emitting symbol `b` from state `q`. -/
def transOut (q : Q) (b : Bool) : ℝ :=
  ∑ q' : Q, M.trans q b q'

lemma transOut_def (q : Q) (b : Bool) :
    M.transOut q b = ∑ q' : Q, M.trans q b q' := rfl

lemma transOut_nonneg (q : Q) (b : Bool) : 0 ≤ M.transOut q b :=
  Finset.sum_nonneg fun q' _ ↦ M.trans_nonneg q b q'

lemma transOut_sum_bool (q : Q) : M.transOut q false + M.transOut q true = 1 := by
  have h := M.trans_sum_one q
  rw [Fintype.sum_bool, add_comm] at h
  exact h

lemma transOut_le_one (q : Q) (b : Bool) : M.transOut q b ≤ 1 := by
  have hsum := M.transOut_sum_bool q
  cases b
  · linarith [M.transOut_nonneg q true]
  · linarith [M.transOut_nonneg q false]

lemma stat_le_one (q : Q) : M.stat q ≤ 1 := by
  have h := Finset.single_le_sum (f := M.stat) (fun r _ ↦ M.stat_nonneg r) (Finset.mem_univ q)
  linarith [M.stat_sum_one]

end LabeledMarkovChain

/-- Total transition weight from state `q` to state `q'` along a finite word `w : List Bool`. -/
def pathWeight {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) :
    Q → List Bool → Q → ℝ
  | q, [], q' => @ite ℝ (q = q') (Classical.propDecidable (q = q')) 1 0
  | q, b :: w, q' => ∑ r : Q, M.trans q b r * pathWeight M r w q'

@[simp]
lemma pathWeight_nil {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (q q' : Q) :
    pathWeight M q [] q' = @ite ℝ (q = q') (Classical.propDecidable (q = q')) 1 0 := rfl

@[simp]
lemma pathWeight_cons {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q)
    (q : Q) (b : Bool) (w : List Bool) (q' : Q) :
    pathWeight M q (b :: w) q' = ∑ r : Q, M.trans q b r * pathWeight M r w q' := rfl

private lemma sum_mul_ite_one_zero {Q : Type*} [Fintype Q] [DecidableEq Q] (f : Q → ℝ) (q' : Q) :
    (∑ r : Q, f r * (if r = q' then (1 : ℝ) else 0)) = f q' := by
  rw [Finset.sum_eq_single q']
  · simp
  · intro r _ hne
    simp [hne]
  · intro hmem
    exact (hmem (Finset.mem_univ q')).elim

private lemma sum_ite_one_zero_mul {Q : Type*} [Fintype Q] [DecidableEq Q] (f : Q → ℝ) (q : Q) :
    (∑ r : Q, (if q = r then (1 : ℝ) else 0) * f r) = f q := by
  rw [Finset.sum_eq_single q]
  · simp
  · intro r _ hne
    simp [Ne.symm hne]
  · intro hmem
    exact (hmem (Finset.mem_univ q)).elim

lemma pathWeight_singleton {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q)
    (q : Q) (b : Bool) (q' : Q) :
    pathWeight M q [b] q' = M.trans q b q' := by
  classical
  rw [pathWeight_cons]
  simp_rw [pathWeight_nil]
  convert sum_mul_ite_one_zero (fun r ↦ M.trans q b r) q'

lemma pathWeight_nonneg {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q)
    (q : Q) (w : List Bool) (q' : Q) :
    0 ≤ pathWeight M q w q' := by
  induction w generalizing q with
  | nil =>
    simp only [pathWeight_nil]
    split_ifs <;> norm_num
  | cons b w ih =>
    simp only [pathWeight_cons]
    exact Finset.sum_nonneg fun r _ ↦ mul_nonneg (M.trans_nonneg q b r) (ih r)

lemma pathWeight_append {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q)
    (q : Q) (u v : List Bool) (q' : Q) :
    pathWeight M q (u ++ v) q' = ∑ r : Q, pathWeight M q u r * pathWeight M r v q' := by
  classical
  induction u generalizing q with
  | nil =>
    rw [List.nil_append]
    simp_rw [pathWeight_nil]
    symm
    convert sum_ite_one_zero_mul (fun r ↦ pathWeight M r v q') q
  | cons b u ih =>
    simp only [List.cons_append, pathWeight_cons]
    simp_rw [ih, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    ring

/-- Stationary cylinder probability `μ([w])` of a finite binary word `w` under `M`. -/
def cylProb {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (w : List Bool) : ℝ :=
  ∑ q : Q, ∑ q' : Q, M.stat q * pathWeight M q w q'

lemma cylProb_def {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (w : List Bool) :
    cylProb M w = ∑ q : Q, ∑ q' : Q, M.stat q * pathWeight M q w q' := rfl

@[simp]
lemma cylProb_nil {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) :
    cylProb M [] = 1 := by
  classical
  rw [cylProb_def]
  have h1 : ∀ q : Q, (∑ q' : Q, M.stat q * pathWeight M q [] q') = M.stat q := by
    intro q
    simp_rw [pathWeight_nil, ← Finset.mul_sum]
    have hsum : (∑ q' : Q, if q = q' then (1 : ℝ) else 0) = 1 := by
      convert sum_ite_one_zero_mul (fun _ : Q ↦ (1 : ℝ)) q
      simp
    convert congrArg (M.stat q * ·) hsum using 2
    rw [mul_one]
  simp_rw [h1]
  exact M.stat_sum_one

lemma cylProb_singleton {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (b : Bool) :
    cylProb M [b] = ∑ q : Q, M.stat q * M.transOut q b := by
  rw [cylProb_def]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  simp_rw [pathWeight_singleton, ← Finset.mul_sum, LabeledMarkovChain.transOut_def]

lemma cylProb_nonneg {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (w : List Bool) :
    0 ≤ cylProb M w := by
  rw [cylProb_def]
  exact Finset.sum_nonneg fun q _ ↦ Finset.sum_nonneg fun q' _ ↦
    mul_nonneg (M.stat_nonneg q) (pathWeight_nonneg M q w q')

lemma cylProb_append_bool {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (w : List Bool) :
    cylProb M (w ++ [false]) + cylProb M (w ++ [true]) = cylProb M w := by
  rw [cylProb_def, cylProb_def, cylProb_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  simp_rw [pathWeight_append, pathWeight_singleton, ← mul_add, ← Finset.mul_sum]
  congr 1
  simp_rw [← Finset.sum_add_distrib]
  rw [Finset.sum_comm]
  have h1 : ∀ r : Q, (∑ q' : Q, M.trans r false q') + (∑ q' : Q, M.trans r true q') = 1 := by
    intro r
    have h := M.trans_sum_one r
    rw [Fintype.sum_bool, add_comm] at h
    exact h
  calc ∑ r : Q, ∑ q' : Q, (pathWeight M q w r * M.trans r false q' +
          pathWeight M q w r * M.trans r true q')
      = ∑ r : Q, pathWeight M q w r * ((∑ q' : Q, M.trans r false q') +
          (∑ q' : Q, M.trans r true q')) := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← mul_add]
    _ = ∑ r : Q, pathWeight M q w r := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [h1 r, mul_one]

lemma cylProb_cons_bool {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (w : List Bool) :
    cylProb M (false :: w) + cylProb M (true :: w) = cylProb M w := by
  rw [cylProb_def, cylProb_def, cylProb_def, ← Finset.sum_add_distrib]
  simp_rw [pathWeight_cons, ← Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun q' _ ↦ ?_
  calc ∑ q : Q, ((∑ r : Q, M.stat q * (M.trans q false r * pathWeight M r w q')) +
          (∑ r : Q, M.stat q * (M.trans q true r * pathWeight M r w q')))
      = ∑ r : Q, (∑ q : Q, (M.stat q * M.trans q false r + M.stat q * M.trans q true r)) *
          pathWeight M r w q' := by
        simp_rw [← Finset.sum_add_distrib]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        ring
    _ = ∑ r : Q, M.stat r * pathWeight M r w q' := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        have hstat := M.stat_stationary r
        simp_rw [Fintype.sum_bool, add_comm] at hstat
        rw [Finset.sum_add_distrib, add_comm] at hstat
        rw [Finset.sum_add_distrib, add_comm]
        exact congrArg (· * pathWeight M r w q') hstat

private lemma blockToWord_snoc {m : ℕ} (a : Fin (m + 1) → Bool) :
    blockToWord a = blockToWord (fun j : Fin m ↦ a j.castSucc) ++ [a (Fin.last m)] := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  have hi_lt : i < m + 1 := by simpa using hi1
  simp only [blockToWord_def, List.getElem_ofFn]
  by_cases him : i < m
  · rw [List.getElem_append_left (by simp [him])]
    simp [Fin.castSucc]
  · have hi_eq : i = m := by omega
    subst hi_eq
    rw [List.getElem_append_right (by simp)]
    simp [Fin.last]

private lemma blockToWord_cons {m : ℕ} (a : Fin (m + 1) → Bool) :
    blockToWord a = a 0 :: blockToWord (fun j : Fin m ↦ a j.succ) := by
  refine List.ext_getElem (by simp) fun i hi1 hi2 ↦ ?_
  cases i with
  | zero =>
    simp [blockToWord_def]
  | succ j =>
    simp [blockToWord_def]

lemma sum_cylProb_blockToWord {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (k : ℕ) :
    ∑ a : Fin k → Bool, cylProb M (blockToWord a) = 1 := by
  induction k with
  | zero =>
    have huniq : Unique (Fin 0 → Bool) := inferInstance
    rw [Finset.univ_unique, Finset.sum_singleton]
    have hnil : ∀ a : Fin 0 → Bool, blockToWord a = [] := fun a ↦ by simp [blockToWord_def]
    rw [hnil, cylProb_nil]
  | succ m ih =>
    let e : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
      { toFun := fun a ↦ (fun j : Fin m ↦ a j.castSucc, a (Fin.last m))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun a ↦ by
          funext i
          refine Fin.lastCases ?_ ?_ i <;> simp
        right_inv := fun p ↦ by
          ext1
          · funext j; simp
          · simp }
    rw [← e.symm.sum_comp (fun a : Fin (m + 1) → Bool ↦ cylProb M (blockToWord a))]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ a₀ : Fin m → Bool,
        ∑ b : Bool, cylProb M (blockToWord (e.symm (a₀, b))) = cylProb M (blockToWord a₀) := by
      intro a₀
      rw [Fintype.sum_bool, add_comm]
      have h0 : blockToWord (e.symm (a₀, false)) = blockToWord a₀ ++ [false] := by
        rw [blockToWord_snoc]
        congr 1 <;> simp [e]
      have h1 : blockToWord (e.symm (a₀, true)) = blockToWord a₀ ++ [true] := by
        rw [blockToWord_snoc]
        congr 1 <;> simp [e]
      rw [h0, h1, cylProb_append_bool]
    simp_rw [hterm]
    exact ih

lemma cylProb_le_one {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q) (w : List Bool) :
    cylProb M w ≤ 1 := by
  have hsum := sum_cylProb_blockToWord M w.length
  let a₀ : Fin w.length → Bool := wordToBlock (ℓ := w.length) w 0
  have ha₀ : blockToWord a₀ = w := by
    simpa [a₀] using blockToWord_wordToBlock (w := w) (i := 0) (ℓ := w.length) (by omega)
  have hle := Finset.single_le_sum (f := fun a : Fin w.length → Bool ↦ cylProb M (blockToWord a))
    (fun a _ ↦ cylProb_nonneg M (blockToWord a)) (Finset.mem_univ a₀)
  rw [ha₀] at hle
  linarith

lemma sum_cylProb_append_blockToWord {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q)
    (v : List Bool) (r : ℕ) :
    ∑ q : Fin r → Bool, cylProb M (v ++ blockToWord q) = cylProb M v := by
  induction r with
  | zero =>
    have huniq : Unique (Fin 0 → Bool) := inferInstance
    rw [Finset.univ_unique, Finset.sum_singleton]
    have hnil : ∀ q : Fin 0 → Bool, blockToWord q = [] := fun q ↦ by simp [blockToWord_def]
    rw [hnil, List.append_nil]
  | succ m ih =>
    let e : (Fin (m + 1) → Bool) ≃ (Fin m → Bool) × Bool :=
      { toFun := fun a ↦ (fun j : Fin m ↦ a j.castSucc, a (Fin.last m))
        invFun := fun p ↦ Fin.snoc p.1 p.2
        left_inv := fun a ↦ by
          funext i
          refine Fin.lastCases ?_ ?_ i <;> simp
        right_inv := fun p ↦ by
          ext1
          · funext j; simp
          · simp }
    rw [← e.symm.sum_comp (fun q : Fin (m + 1) → Bool ↦ cylProb M (v ++ blockToWord q))]
    rw [Fintype.sum_prod_type]
    have hterm : ∀ q₀ : Fin m → Bool,
        ∑ b : Bool, cylProb M (v ++ blockToWord (e.symm (q₀, b))) =
          cylProb M (v ++ blockToWord q₀) := by
      intro q₀
      rw [Fintype.sum_bool, add_comm]
      have h0 : v ++ blockToWord (e.symm (q₀, false)) = (v ++ blockToWord q₀) ++ [false] := by
        rw [blockToWord_snoc, ← List.append_assoc]
        congr 2 <;> simp [e]
      have h1 : v ++ blockToWord (e.symm (q₀, true)) = (v ++ blockToWord q₀) ++ [true] := by
        rw [blockToWord_snoc, ← List.append_assoc]
        congr 2 <;> simp [e]
      rw [h0, h1, cylProb_append_bool]
    simp_rw [hterm]
    exact ih

lemma sum_cylProb_prepend_blockToWord {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q)
    (u : List Bool) (r : ℕ) :
    ∑ p : Fin r → Bool, cylProb M (blockToWord p ++ u) = cylProb M u := by
  induction r with
  | zero =>
    have huniq : Unique (Fin 0 → Bool) := inferInstance
    rw [Finset.univ_unique, Finset.sum_singleton]
    have hnil : ∀ p : Fin 0 → Bool, blockToWord p = [] := fun p ↦ by simp [blockToWord_def]
    rw [hnil, List.nil_append]
  | succ m ih =>
    let e : (Fin (m + 1) → Bool) ≃ Bool × (Fin m → Bool) :=
      { toFun := fun a ↦ (a 0, fun j : Fin m ↦ a j.succ)
        invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := fun a ↦ by
          funext i
          refine Fin.cases ?_ ?_ i <;> simp
        right_inv := fun p ↦ by
          ext1
          · simp
          · funext j; simp }
    rw [← e.symm.sum_comp (fun p : Fin (m + 1) → Bool ↦ cylProb M (blockToWord p ++ u))]
    rw [Fintype.sum_prod_type, Fintype.sum_bool, add_comm, ← Finset.sum_add_distrib]
    have hterm : ∀ p₀ : Fin m → Bool,
        cylProb M (blockToWord (e.symm (false, p₀)) ++ u) +
          cylProb M (blockToWord (e.symm (true, p₀)) ++ u) =
            cylProb M (blockToWord p₀ ++ u) := by
      intro p₀
      have h0 : blockToWord (e.symm (false, p₀)) ++ u = false :: (blockToWord p₀ ++ u) := by
        rw [blockToWord_cons]
        simp [e]
      have h1 : blockToWord (e.symm (true, p₀)) ++ u = true :: (blockToWord p₀ ++ u) := by
        rw [blockToWord_cons]
        simp [e]
      rw [h0, h1, cylProb_cons_bool]
    simp_rw [hterm]
    exact ih

private def splitBlockEquiv (k i m : ℕ) (him : i + m ≤ k) :
    (Fin i → Bool) × (Fin m → Bool) × (Fin (k - (i + m)) → Bool) ≃ (Fin k → Bool) where
  toFun p r :=
    if h1 : r.1 < i then p.1 ⟨r.1, h1⟩
    else if h2 : r.1 < i + m then p.2.1 ⟨r.1 - i, by omega⟩
    else p.2.2 ⟨r.1 - (i + m), by omega⟩
  invFun a :=
    (fun r : Fin i ↦ a ⟨r.1, by omega⟩,
     fun s : Fin m ↦ a ⟨i + s.1, by omega⟩,
     fun t : Fin (k - (i + m)) ↦ a ⟨i + m + t.1, by omega⟩)
  left_inv p := by
    ext1
    · funext r
      dsimp only
      rw [dite_eq_left r.2]
    · ext1
      · funext s
        dsimp only
        rw [dite_eq_right (by omega), dite_eq_left (by omega)]
        exact congrArg p.2.1 (Fin.ext (by dsimp only; omega))
      · funext t
        dsimp only
        rw [dite_eq_right (by omega), dite_eq_right (by omega)]
        exact congrArg p.2.2 (Fin.ext (by dsimp only; omega))
  right_inv a := by
    funext r
    dsimp only
    split_ifs with h1 h2
    · rfl
    · congr 1
      ext
      dsimp only
      omega
    · congr 1
      ext
      dsimp only
      omega

private lemma blockToWord_splitBlockEquiv {k i m : ℕ} (him : i + m ≤ k)
    (p : Fin i → Bool) (u' : Fin m → Bool) (q : Fin (k - (i + m)) → Bool) :
    blockToWord (splitBlockEquiv k i m him (p, u', q)) =
      blockToWord p ++ (blockToWord u' ++ blockToWord q) := by
  refine List.ext_getElem (by simp; omega) fun r hr1 hr2 ↦ ?_
  have hrk : r < k := by simpa using hr1
  simp only [blockToWord_def, List.getElem_ofFn, splitBlockEquiv, Equiv.coe_fn_mk]
  by_cases h1 : r < i
  · rw [dite_eq_left h1, List.getElem_append_left (by simp [h1])]
    simp
  · rw [dite_eq_right h1, List.getElem_append_right (by simp; omega)]
    by_cases h2 : r < i + m
    · rw [dite_eq_left h2, List.getElem_append_left (by simp; omega)]
      simp
    · rw [dite_eq_right h2, List.getElem_append_right (by simp; omega)]
      simp only [List.length_ofFn, List.getElem_ofFn]
      congr 1
      ext
      dsimp only
      omega

private lemma wordSlice_blockToWord_splitBlockEquiv {k i m : ℕ} (him : i + m ≤ k)
    (p : Fin i → Bool) (u' : Fin m → Bool) (q : Fin (k - (i + m)) → Bool) :
    wordSlice (blockToWord (splitBlockEquiv k i m him (p, u', q))) i (i + m) = blockToWord u' := by
  rw [blockToWord_splitBlockEquiv, wordSlice_def, Nat.add_sub_cancel_left]
  have hp_len : (blockToWord p).length = i := blockToWord_length p
  have hu_len : (blockToWord u').length = m := blockToWord_length u'
  rw [List.drop_append_of_le_length (by omega), List.drop_eq_nil_of_le (by omega),
    List.nil_append, List.take_append_of_le_length (by omega), List.take_of_length_le (by omega)]

lemma sum_cylProb_mul_occ {Q : Type*} [Fintype Q] (M : LabeledMarkovChain Q)
    {m k : ℕ} (hm : 1 ≤ m) (hmk : m ≤ k) {u : List Bool} (hu : u.length = m) :
    ∑ a : Fin k → Bool,
      cylProb M (blockToWord a) * (InfiniteWord.wordOccurrenceCount u (blockToWord a) : ℝ) =
        ((k + 1 - m : ℕ) : ℝ) * cylProb M u := by
  have hu_pos : 1 ≤ u.length := hu ▸ hm
  have hocc_eq : ∀ a : Fin k → Bool,
      (InfiniteWord.wordOccurrenceCount u (blockToWord a) : ℝ) =
        ∑ i ∈ Finset.range (k + 1 - m),
          if wordSlice (blockToWord a) i (i + m) = u then (1 : ℝ) else 0 := by
    intro a
    rw [occ_eq_card_filter hu_pos, blockToWord_length, hu, Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs <;> simp
  simp_rw [hocc_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hconst : ((k + 1 - m : ℕ) : ℝ) * cylProb M u =
      ∑ _ ∈ Finset.range (k + 1 - m), cylProb M u := by
    simp [nsmul_eq_mul]
  rw [hconst]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have him : i + m ≤ k := by
    have := Finset.mem_range.1 hi
    omega
  rw [← (splitBlockEquiv k i m him).sum_comp]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, wordSlice_blockToWord_splitBlockEquiv,
    blockToWord_splitBlockEquiv]
  let u₀ : Fin m → Bool := wordToBlock (ℓ := m) u 0
  have hu₀ : blockToWord u₀ = u := by
    dsimp only [u₀]
    rw [blockToWord_wordToBlock (w := u) (i := 0) (ℓ := m) (by omega), ← hu]
    simp [wordSlice_def]
  have hsum_q : ∀ (p : Fin i → Bool) (u' : Fin m → Bool),
      ∑ q : Fin (k - (i + m)) → Bool,
        cylProb M (blockToWord p ++ (blockToWord u' ++ blockToWord q)) *
          (if blockToWord u' = u then (1 : ℝ) else 0) =
        cylProb M (blockToWord p ++ blockToWord u') *
          (if blockToWord u' = u then (1 : ℝ) else 0) := by
    intro p u'
    rw [← Finset.sum_mul]
    congr 1
    simp_rw [← List.append_assoc]
    exact sum_cylProb_append_blockToWord M (blockToWord p ++ blockToWord u') (k - (i + m))
  have hsum_p : ∀ u' : Fin m → Bool,
      ∑ p : Fin i → Bool,
        cylProb M (blockToWord p ++ blockToWord u') *
          (if blockToWord u' = u then (1 : ℝ) else 0) =
        cylProb M (blockToWord u') * (if blockToWord u' = u then (1 : ℝ) else 0) := by
    intro u'
    rw [← Finset.sum_mul]
    congr 1
    exact sum_cylProb_prepend_blockToWord M (blockToWord u') i
  calc ∑ p : Fin i → Bool, ∑ u' : Fin m → Bool, ∑ q : Fin (k - (i + m)) → Bool,
          cylProb M (blockToWord p ++ (blockToWord u' ++ blockToWord q)) *
            (if blockToWord u' = u then (1 : ℝ) else 0)
      = ∑ p : Fin i → Bool, ∑ u' : Fin m → Bool,
          cylProb M (blockToWord p ++ blockToWord u') *
            (if blockToWord u' = u then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun u' _ ↦ hsum_q p u'
    _ = ∑ u' : Fin m → Bool, ∑ p : Fin i → Bool,
          cylProb M (blockToWord p ++ blockToWord u') *
            (if blockToWord u' = u then (1 : ℝ) else 0) := Finset.sum_comm
    _ = ∑ u' : Fin m → Bool,
          cylProb M (blockToWord u') * (if blockToWord u' = u then (1 : ℝ) else 0) := by
        refine Finset.sum_congr rfl fun u' _ ↦ hsum_p u'
    _ = cylProb M u := by
        rw [Finset.sum_eq_single u₀]
        · rw [hu₀, ite_eq_left rfl, mul_one]
        · intro u' _ hne
          have hne_w : blockToWord u' ≠ u := by
            intro heq
            exact hne (blockToWord_injective m (heq.trans hu₀.symm))
          rw [ite_eq_right hne_w, mul_zero]
        · intro hmem
          exact (hmem (Finset.mem_univ u₀)).elim

end MarkovChains

/-! ### 2. Bernoulli Markov Chains -/

section Bernoulli

/-- One-state Bernoulli Markov chain emitting `0` (`false`) with probability `α` and `1` (`true`)
with probability `1 - α`. -/
def bernoulliChain (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1) : LabeledMarkovChain Unit where
  trans _ b _ := if b then 1 - α else α
  trans_nonneg _ b _ := by
    cases b <;> simp <;> linarith
  trans_sum_one _ := by
    rw [Fintype.sum_bool]
    simp
  stat _ := 1
  stat_nonneg _ := zero_le_one
  stat_sum_one := by simp
  stat_stationary _ := by
    rw [Fintype.sum_bool]
    simp

lemma cylProb_bernoulliChain_cons (α : ℝ) (h0 : 0 ≤ α) (h1 : α ≤ 1)
    (b : Bool) (w : List Bool) :
    cylProb (bernoulliChain α h0 h1) (b :: w) =
      (if b then 1 - α else α) * cylProb (bernoulliChain α h0 h1) w := by
  simp [cylProb_def, pathWeight_cons, bernoulliChain]

lemma cylProb_bernoulliChain_half (w : List Bool) :
    cylProb (bernoulliChain (1 / 2) (by norm_num) (by norm_num)) w = 1 / (2 : ℝ) ^ w.length := by
  induction w with
  | nil =>
    simp
  | cons b w ih =>
    rw [cylProb_bernoulliChain_cons, ih, List.length_cons, pow_succ']
    cases b <;> simp <;> ring

end Bernoulli

end Papers.arxiv_2406_18383
