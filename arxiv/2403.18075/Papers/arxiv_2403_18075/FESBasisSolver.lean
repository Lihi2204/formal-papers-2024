module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jianqiang Zhao, "Finite and Symmetric Euler
   Sums and Finite and Symmetric (Alternating) Multiple $T$-Values", arXiv:2403.18075 (v1),
   https://arxiv.org/abs/2403.18075, DOI: https://doi.org/10.3390/axioms13040210. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_18075.SmallWeights
public import Papers.arxiv_2403_18075.StuffleAndReversal
public import Papers.arxiv_2403_18075.LinearShuffle

/-!
# Sparse Linear Algebra and Relation Generators for Low-Weight Finite Euler Sums

Support module for Theorem 3.10 (`\label{thm:FESbasis}`, `main.tex` lines 742--753) of
Jianqiang Zhao, *Finite and Symmetric Euler Sums and Finite and Symmetric (Alternating) Multiple
$T$-Values* (`arXiv:2403.18075v1`, *Axioms* 2024, 13(4), 210):

- Encoding/decoding of signed compositions (`encodeSignedList`, `decodeSignedList`) and enumeration
  of weight-$w$ signed/unsigned/admissible lists.
- Sparse rational row arithmetic (`SparseRow`, `sparseRowEval`) and dense coordinate evaluation
  (`vecEval`, `AugRow.Valid`).
- Homogeneous stuffle, reversal, and shuffle relation generators (`homRelExprs`,
  `stuffleEval_homRelExprs`).
-/

@[expose] public section

namespace Papers.arxiv_2403_18075

open MultipleZeta

section LowWeightGeneratingSets
/-- Enumerate all signed compositions (`List SignedIndex`) of weight `w`. -/
def allSignedLists : ℕ → List (List SignedIndex)
  | 0 => [[]]
  | w + 1 =>
      (List.range (w + 1)).flatMap fun i ↦
        let a : ℕ+ := Nat.succPNat i
        let rest := allSignedLists (w - i)
        rest.map (.pos a :: ·) ++ rest.map (.neg a :: ·)

lemma allSignedLists_def (w : ℕ) : allSignedLists w = match w with
    | 0 => [[]]
    | w + 1 => (List.range (w + 1)).flatMap fun i ↦
        let a : ℕ+ := Nat.succPNat i
        let rest := allSignedLists (w - i)
        rest.map (.pos a :: ·) ++ rest.map (.neg a :: ·) := by
  cases w with | zero => simp [allSignedLists] | succ w => rw [allSignedLists]

lemma weight_mem_allSignedLists_aux :
    ∀ (n w : ℕ) {s : List SignedIndex}, w ≤ n → s ∈ allSignedLists w → SignedIndex.weight s = w
  | 0, 0, _, _, hs => by simp only [allSignedLists, List.mem_singleton] at hs; subst hs; rfl
  | 0, _ + 1, _, h, _ => by omega
  | n + 1, 0, _, _, hs => by simp only [allSignedLists, List.mem_singleton] at hs; subst hs; rfl
  | n + 1, w + 1, _, hwn, hs => by
    simp only [allSignedLists, List.mem_flatMap, List.mem_range,
      List.mem_append, List.mem_map] at hs
    rcases hs with ⟨i, _, ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩⟩
    · have := weight_mem_allSignedLists_aux n (w - i) (by omega) hr
      simp only [SignedIndex.weight_cons, SignedIndex.pos_abs, Nat.succPNat_coe] at this ⊢
      omega
    · have := weight_mem_allSignedLists_aux n (w - i) (by omega) hr
      simp only [SignedIndex.weight_cons, SignedIndex.neg_abs, Nat.succPNat_coe] at this ⊢
      omega

lemma mem_allSignedLists_of_weight_aux :
    ∀ (n w : ℕ) {s : List SignedIndex}, w ≤ n → SignedIndex.weight s = w → s ∈ allSignedLists w
  | 0, 0, [], _, _ => by simp [allSignedLists]
  | 0, 0, x :: _, _, hws => by
    simp only [SignedIndex.weight_cons] at hws
    have := SignedIndex.one_le_abs x; omega
  | 0, _ + 1, _, h, _ => by omega
  | n + 1, 0, [], _, _ => by simp [allSignedLists]
  | n + 1, 0, x :: _, _, hws => by
    simp only [SignedIndex.weight_cons] at hws
    have := SignedIndex.one_le_abs x; omega
  | n + 1, w + 1, [], _, hws => by simp at hws
  | n + 1, w + 1, x :: xs, hwn, hws => by
    simp only [allSignedLists, List.mem_flatMap, List.mem_range, List.mem_append, List.mem_map]
    cases x with
    | pos a =>
      simp only [SignedIndex.weight_cons, SignedIndex.pos_abs] at hws
      have ha1 : 1 ≤ (a : ℕ) := a.pos
      have hw' : SignedIndex.weight xs = w - ((a : ℕ) - 1) := by omega
      refine ⟨(a : ℕ) - 1, by omega, Or.inl ⟨xs,
        mem_allSignedLists_of_weight_aux n (w - ((a : ℕ) - 1)) (by omega) hw', ?_⟩⟩
      congr 1; refine congrArg SignedIndex.pos (PNat.eq ?_)
      rw [Nat.succPNat_coe]; omega
    | neg a =>
      simp only [SignedIndex.weight_cons, SignedIndex.neg_abs] at hws
      have ha1 : 1 ≤ (a : ℕ) := a.pos
      have hw' : SignedIndex.weight xs = w - ((a : ℕ) - 1) := by omega
      refine ⟨(a : ℕ) - 1, by omega, Or.inr ⟨xs,
        mem_allSignedLists_of_weight_aux n (w - ((a : ℕ) - 1)) (by omega) hw', ?_⟩⟩
      congr 1; refine congrArg SignedIndex.neg (PNat.eq ?_)
      rw [Nat.succPNat_coe]; omega

lemma weight_mem_allSignedLists {w : ℕ} {s : List SignedIndex} (hs : s ∈ allSignedLists w) :
    SignedIndex.weight s = w := weight_mem_allSignedLists_aux w w le_rfl hs

lemma mem_allSignedLists_of_weight {w : ℕ} {s : List SignedIndex}
    (hs : SignedIndex.weight s = w) : s ∈ allSignedLists w :=
  mem_allSignedLists_of_weight_aux w w le_rfl hs

/-- Sorted association list representing a rational combination of encoded signed indices. -/
abbrev SparseRow := List (Nat × ℚ)

/-- Merge-add two sorted `SparseRow` vectors, cancelling zero coefficients. -/
def SparseRow.add : SparseRow → SparseRow → SparseRow
  | [], r₂ => r₂
  | r₁, [] => r₁
  | (i₁, c₁) :: t₁, (i₂, c₂) :: t₂ =>
      if i₁ < i₂ then (i₁, c₁) :: SparseRow.add t₁ ((i₂, c₂) :: t₂)
      else if i₂ < i₁ then (i₂, c₂) :: SparseRow.add ((i₁, c₁) :: t₁) t₂
      else
        let c := c₁ + c₂
        if c = 0 then SparseRow.add t₁ t₂ else (i₁, c) :: SparseRow.add t₁ t₂

/-- Scale a `SparseRow` by a rational scalar `c`. -/
def SparseRow.scale (c : ℚ) (r : SparseRow) : SparseRow :=
  if c = 0 then [] else r.map fun p ↦ (p.1, c * p.2)

/-- Base-16 digit encoding of a `SignedIndex` (`pos a ↦ 2a`, `neg a ↦ 2a + 1`). -/
def encodeSignedIndex : SignedIndex → ℕ
  | .pos a => 2 * a.1
  | .neg a => 2 * a.1 + 1

/-- Base-16 integer encoding of a `List SignedIndex` of weight `≤ 6`. -/
def encodeSignedList : List SignedIndex → ℕ
  | [] => 0
  | x :: xs => encodeSignedIndex x + 16 * encodeSignedList xs

/-- Inverse of `encodeSignedIndex` on valid base-16 digit codes. -/
def decodeSignedIndex (k : ℕ) : SignedIndex :=
  let a : ℕ+ := (k / 2).toPNat'
  if k % 2 = 0 then .pos a else .neg a

/-- Inverse of `encodeSignedList` on base-16 encoded signed lists. -/
def decodeSignedList : ℕ → List SignedIndex
  | 0 => []
  | k + 1 =>
      let n := k + 1
      decodeSignedIndex (n % 16) :: decodeSignedList (n / 16)

lemma decodeSignedList_of_pos {n : ℕ} (hn : 0 < n) :
    decodeSignedList n = decodeSignedIndex (n % 16) :: decodeSignedList (n / 16) := by
  rcases n with _ | m
  · omega
  · simp [decodeSignedList]

lemma decodeSignedIndex_encodeSignedIndex {x : SignedIndex}
    (hx : SignedIndex.weight [x] ≤ 6) :
    decodeSignedIndex (encodeSignedIndex x) = x ∧
      2 ≤ encodeSignedIndex x ∧ encodeSignedIndex x < 16 := by
  cases x with
  | pos a =>
    simp only [SignedIndex.weight_cons, SignedIndex.weight_nil, SignedIndex.pos_abs,
      add_zero] at hx
    have ha : 0 < (a : ℕ) := a.pos
    have hdiv : 2 * (a : ℕ) / 2 = (a : ℕ) := Nat.mul_div_right (a : ℕ) (by decide)
    have hmod : 2 * (a : ℕ) % 2 = 0 := Nat.mul_mod_right 2 (a : ℕ)
    change (if 2 * (a : ℕ) % 2 = 0 then SignedIndex.pos (2 * (a : ℕ) / 2).toPNat'
        else SignedIndex.neg (2 * (a : ℕ) / 2).toPNat') =
      SignedIndex.pos a ∧ 2 ≤ 2 * (a : ℕ) ∧ 2 * (a : ℕ) < 16
    simp only [hdiv, hmod, ↓reduceIte]
    exact ⟨congrArg SignedIndex.pos (PNat.eq ((Nat.toPNat'_coe (a : ℕ)).trans (ite_eq_left ha))),
      by omega, by omega⟩
  | neg a =>
    simp only [SignedIndex.weight_cons, SignedIndex.weight_nil, SignedIndex.neg_abs,
      add_zero] at hx
    have ha : 0 < (a : ℕ) := a.pos
    have hdiv : (2 * (a : ℕ) + 1) / 2 = (a : ℕ) := by omega
    have hmod : (2 * (a : ℕ) + 1) % 2 = 1 := by omega
    change (if (2 * (a : ℕ) + 1) % 2 = 0 then SignedIndex.pos ((2 * (a : ℕ) + 1) / 2).toPNat'
        else SignedIndex.neg ((2 * (a : ℕ) + 1) / 2).toPNat') =
      SignedIndex.neg a ∧ 2 ≤ 2 * (a : ℕ) + 1 ∧ 2 * (a : ℕ) + 1 < 16
    simp only [hdiv, hmod, one_ne_zero, ↓reduceIte]
    exact ⟨congrArg SignedIndex.neg (PNat.eq ((Nat.toPNat'_coe (a : ℕ)).trans (ite_eq_left ha))),
      by omega, by omega⟩

lemma decodeSignedList_encodeSignedList :
    ∀ (s : List SignedIndex), SignedIndex.weight s ≤ 6 →
      decodeSignedList (encodeSignedList s) = s
  | [], _ => by simp [encodeSignedList, decodeSignedList]
  | x :: xs, hwt => by
    have hx_wt : SignedIndex.weight [x] ≤ 6 := by
      simp only [SignedIndex.weight_cons, SignedIndex.weight_nil, add_zero] at hwt ⊢
      omega
    have hxs_wt : SignedIndex.weight xs ≤ 6 := by
      simp only [SignedIndex.weight_cons] at hwt
      omega
    obtain ⟨hdec_x, hge2, hlt16⟩ := decodeSignedIndex_encodeSignedIndex hx_wt
    have hpos : 0 < encodeSignedList (x :: xs) := by
      dsimp only [encodeSignedList]; omega
    rw [decodeSignedList_of_pos hpos]
    dsimp only [encodeSignedList]
    have hmod : (encodeSignedIndex x + 16 * encodeSignedList xs) % 16 = encodeSignedIndex x := by
      omega
    have hdiv : (encodeSignedIndex x + 16 * encodeSignedList xs) / 16 = encodeSignedList xs := by
      omega
    rw [hmod, hdiv, hdec_x, decodeSignedList_encodeSignedList xs hxs_wt]

/-- Evaluate a `SparseRow` in `KanekoZagierRing` by decoding each index key. -/
noncomputable def sparseRowEval (r : SparseRow) : KanekoZagierRing :=
  (r.map fun p ↦ p.2 • finiteEulerSum (decodeSignedList p.1)).sum

lemma sparseRowEval_def (r : SparseRow) :
    sparseRowEval r = (r.map fun p ↦ p.2 • finiteEulerSum (decodeSignedList p.1)).sum := rfl

lemma sparseRow_eval_scale (c : ℚ) (r : SparseRow) :
    sparseRowEval (SparseRow.scale c r) = c • sparseRowEval r := by
  dsimp only [SparseRow.scale, sparseRowEval]; split_ifs with hc
  · subst hc; simp
  · induction r with
    | nil => simp
    | cons p ps ih => simp only [List.map_cons, List.sum_cons, smul_add, smul_smul, ih]

lemma sparseRow_eval_add_aux :
    ∀ (n : ℕ) (r₁ r₂ : SparseRow), r₁.length + r₂.length ≤ n →
      sparseRowEval (SparseRow.add r₁ r₂) = sparseRowEval r₁ + sparseRowEval r₂
  | 0, [], [], _ => by
      simp only [SparseRow.add, sparseRowEval, List.map_nil, List.sum_nil, add_zero]
  | 0, _ :: _, _, h => by simp at h
  | 0, _, _ :: _, h => by simp at h
  | n + 1, [], r₂, _ => by
      simp only [SparseRow.add, sparseRowEval, List.map_nil, List.sum_nil, zero_add]
  | n + 1, r₁, [], _ => by
      cases r₁ <;> simp only [SparseRow.add, sparseRowEval, List.map_nil, List.sum_nil, add_zero]
  | n + 1, (i₁, c₁) :: t₁, (i₂, c₂) :: t₂, hlen => by
    simp only [SparseRow.add]; split_ifs with hlt1 hlt2 heq0
    · have hrec := sparseRow_eval_add_aux n t₁ ((i₂, c₂) :: t₂) (by simp at hlen ⊢; omega)
      simp only [sparseRowEval, List.map_cons, List.sum_cons] at hrec ⊢
      rw [hrec]; abel
    · have hrec := sparseRow_eval_add_aux n ((i₁, c₁) :: t₁) t₂ (by simp at hlen ⊢; omega)
      simp only [sparseRowEval, List.map_cons, List.sum_cons] at hrec ⊢
      rw [hrec]; abel
    · have hi : i₁ = i₂ := by omega
      subst hi
      have hrec := sparseRow_eval_add_aux n t₁ t₂ (by simp at hlen ⊢; omega)
      simp only [sparseRowEval, List.map_cons, List.sum_cons] at hrec ⊢
      rw [hrec]
      have h0 : c₁ • finiteEulerSum (decodeSignedList i₁) +
          c₂ • finiteEulerSum (decodeSignedList i₁) = 0 := by
        rw [← add_smul, heq0, zero_smul]
      calc (t₁.map fun p ↦ p.2 • finiteEulerSum (decodeSignedList p.1)).sum +
            (t₂.map fun p ↦ p.2 • finiteEulerSum (decodeSignedList p.1)).sum
          = (c₁ • finiteEulerSum (decodeSignedList i₁) +
              c₂ • finiteEulerSum (decodeSignedList i₁)) +
              ((t₁.map fun p ↦ p.2 • finiteEulerSum (decodeSignedList p.1)).sum +
                (t₂.map fun p ↦ p.2 • finiteEulerSum (decodeSignedList p.1)).sum) := by
            rw [h0, zero_add]
        _ = _ := by abel
    · have hi : i₁ = i₂ := by omega
      subst hi
      have hrec := sparseRow_eval_add_aux n t₁ t₂ (by simp at hlen ⊢; omega)
      simp only [sparseRowEval, List.map_cons, List.sum_cons] at hrec ⊢
      rw [hrec, add_smul]; abel

lemma sparseRow_eval_add (r₁ r₂ : SparseRow) :
    sparseRowEval (SparseRow.add r₁ r₂) = sparseRowEval r₁ + sparseRowEval r₂ :=
  sparseRow_eval_add_aux (r₁.length + r₂.length) r₁ r₂ le_rfl

/-- Check that sparse row indices are strictly increasing and bounded below by `lb`. -/
def SparseRow.isSortedFrom : ℕ → SparseRow → Bool
  | _, [] => true
  | lb, (i, _) :: rest => (lb ≤ i) && SparseRow.isSortedFrom (i + 1) rest

lemma sparseRow_isSortedFrom_mono {lb₁ lb₂ : ℕ} (h : lb₁ ≤ lb₂) :
    ∀ {r : SparseRow}, r.isSortedFrom lb₂ = true → r.isSortedFrom lb₁ = true
  | [], _ => rfl
  | (i, _) :: rest, hr => by
    simp only [SparseRow.isSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
    exact ⟨by omega, hr.2⟩

lemma sparseRow_scale_isSortedFrom (c : ℚ) (lb : ℕ) (r : SparseRow)
    (hr : r.isSortedFrom lb = true) : (SparseRow.scale c r).isSortedFrom lb = true := by
  dsimp only [SparseRow.scale]; split_ifs with hc
  · rfl
  · induction r generalizing lb with
    | nil => rfl
    | cons p ps ih =>
      simp only [List.map_cons, SparseRow.isSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hr ⊢
      exact ⟨hr.1, ih (p.1 + 1) hr.2⟩

lemma sparseRow_add_isSortedFrom_aux :
    ∀ (n lb : ℕ) (r₁ r₂ : SparseRow), r₁.length + r₂.length ≤ n →
      r₁.isSortedFrom lb = true → r₂.isSortedFrom lb = true →
      (SparseRow.add r₁ r₂).isSortedFrom lb = true
  | 0, _, [], [], _, _, _ => by simp only [SparseRow.add, SparseRow.isSortedFrom]
  | 0, _, _ :: _, _, h, _, _ => by simp at h
  | 0, _, _, _ :: _, h, _, _ => by simp at h
  | n + 1, _, [], r₂, _, _, hs₂ => by simpa only [SparseRow.add] using hs₂
  | n + 1, _, r₁, [], _, hs₁, _ => by cases r₁ <;> simpa only [SparseRow.add] using hs₁
  | n + 1, lb, (i₁, c₁) :: t₁, (i₂, c₂) :: t₂, hlen, hs₁, hs₂ => by
    simp only [SparseRow.isSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hs₁ hs₂
    simp only [SparseRow.add]; split_ifs with hlt1 hlt2 heq0
    · simp only [SparseRow.isSortedFrom, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hs₁.1, sparseRow_add_isSortedFrom_aux n (i₁ + 1) t₁ ((i₂, c₂) :: t₂)
        (by simp at hlen ⊢; omega) hs₁.2 (by simp [SparseRow.isSortedFrom, hlt1, hs₂.2])⟩
    · simp only [SparseRow.isSortedFrom, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hs₂.1, sparseRow_add_isSortedFrom_aux n (i₂ + 1) ((i₁, c₁) :: t₁) t₂
        (by simp at hlen ⊢; omega) (by simp [SparseRow.isSortedFrom, hlt2, hs₁.2]) hs₂.2⟩
    · have hi : i₁ = i₂ := by omega
      subst hi
      exact sparseRow_isSortedFrom_mono (by omega : lb ≤ i₁ + 1)
        (sparseRow_add_isSortedFrom_aux n (i₁ + 1) t₁ t₂ (by simp at hlen ⊢; omega) hs₁.2 hs₂.2)
    · have hi : i₁ = i₂ := by omega
      subst hi; simp only [SparseRow.isSortedFrom, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨hs₁.1, sparseRow_add_isSortedFrom_aux n (i₁ + 1) t₁ t₂
        (by simp at hlen ⊢; omega) hs₁.2 hs₂.2⟩

lemma sparseRow_add_isSortedFrom (lb : ℕ) (r₁ r₂ : SparseRow)
    (hs₁ : r₁.isSortedFrom lb = true) (hs₂ : r₂.isSortedFrom lb = true) :
    (SparseRow.add r₁ r₂).isSortedFrom lb = true :=
  sparseRow_add_isSortedFrom_aux (r₁.length + r₂.length) lb r₁ r₂ le_rfl hs₁ hs₂

lemma sparseRow_isSortedFrom_tail_gt {lb i : ℕ} {c : ℚ} {rest : SparseRow}
    (hr : SparseRow.isSortedFrom lb ((i, c) :: rest) = true) :
    ∀ p ∈ rest, i < p.1 := by
  simp only [SparseRow.isSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hr
  have haux : ∀ (m : ℕ) (l : SparseRow), l.isSortedFrom m = true → ∀ p ∈ l, m ≤ p.1 := by
    intro m l; induction l generalizing m with
    | nil => intro _ _ hp; simp at hp
    | cons q qs ih =>
      intro hl p hp
      simp only [SparseRow.isSortedFrom, Bool.and_eq_true, decide_eq_true_eq] at hl
      rcases List.mem_cons.mp hp with rfl | hmem
      · exact hl.1
      · have := ih (q.1 + 1) hl.2 p hmem; omega
  intro p hp; have := haux (i + 1) rest hr.2 p hp; omega

/-- Rational linear combination of signed index lists representing a finite Euler sum. -/
abbrev StuffleExpr := List (ℚ × List SignedIndex)

/-- Evaluate a `StuffleExpr` in `KanekoZagierRing`. -/
noncomputable def stuffleEval (e : StuffleExpr) : KanekoZagierRing :=
  (e.map fun p ↦ p.1 • finiteEulerSum p.2).sum

lemma stuffleEval_def (e : StuffleExpr) :
    stuffleEval e = (e.map fun p ↦ p.1 • finiteEulerSum p.2).sum := rfl

/-- Fuel-bounded recursive computation of the signed stuffle product `signedStuffle`. -/
def signedStuffleFuel : ℕ → List SignedIndex → List SignedIndex → List (List SignedIndex)
  | 0, u, v => match u, v with | [], v => [v] | u, [] => [u] | _, _ => []
  | _ + 1, [], v => [v]
  | _ + 1, u, [] => [u]
  | fuel + 1, a :: u, b :: v =>
      (signedStuffleFuel fuel u (b :: v)).map (a :: ·) ++
        ((signedStuffleFuel fuel (a :: u) v).map (b :: ·) ++
          (signedStuffleFuel fuel u v).map (signedIndexMul a b :: ·))

lemma signedStuffleFuel_eq :
    ∀ (fuel : ℕ) (u v : List SignedIndex), u.length + v.length ≤ fuel →
      signedStuffleFuel fuel u v = signedStuffle u v
  | 0, [], v, _ => by simp [signedStuffleFuel, signedStuffle_def]
  | 0, a :: u, [], _ => by simp [signedStuffleFuel, signedStuffle_nil_right]
  | 0, _ :: _, _ :: _, h => by simp at h
  | _ + 1, [], v, _ => by simp [signedStuffleFuel, signedStuffle_def]
  | _ + 1, a :: u, [], _ => by simp [signedStuffleFuel, signedStuffle_nil_right]
  | fuel + 1, a :: u, b :: v, h => by
      simp only [signedStuffleFuel, signedStuffle_cons_cons,
        signedStuffleFuel_eq fuel u (b :: v) (by simp at h ⊢; omega),
        signedStuffleFuel_eq fuel (a :: u) v (by simp at h ⊢; omega),
        signedStuffleFuel_eq fuel u v (by simp at h ⊢; omega)]

/-- Fuel-bounded recursive computation of the three-letter shuffle product `listShuffle3`. -/
def listShuffle3Fuel : ℕ → List Letter3 → List Letter3 → List (List Letter3)
  | 0, u, v => match u, v with | [], v => [v] | u, [] => [u] | _, _ => []
  | _ + 1, [], v => [v]
  | _ + 1, u, [] => [u]
  | fuel + 1, a :: u, b :: v =>
      (listShuffle3Fuel fuel u (b :: v)).map (a :: ·) ++
        (listShuffle3Fuel fuel (a :: u) v).map (b :: ·)

lemma listShuffle3Fuel_eq :
    ∀ (fuel : ℕ) (u v : List Letter3), u.length + v.length ≤ fuel →
      listShuffle3Fuel fuel u v = listShuffle3 u v
  | 0, [], v, _ => by simp [listShuffle3Fuel, listShuffle3_nil_left]
  | 0, a :: u, [], _ => by simp [listShuffle3Fuel, listShuffle3_nil_right]
  | 0, _ :: _, _ :: _, h => by simp at h
  | _ + 1, [], v, _ => by simp [listShuffle3Fuel, listShuffle3_nil_left]
  | _ + 1, a :: u, [], _ => by simp [listShuffle3Fuel, listShuffle3_nil_right]
  | fuel + 1, a :: u, b :: v, h => by
      simp only [listShuffle3Fuel, listShuffle3_cons_cons,
        listShuffle3Fuel_eq fuel u (b :: v) (by simp at h ⊢; omega),
        listShuffle3Fuel_eq fuel (a :: u) v (by simp at h ⊢; omega)]

/-- Formal product of two `StuffleExpr` values via signed stuffle multiplication. -/
def stuffleMul (e₁ e₂ : StuffleExpr) : StuffleExpr :=
  e₁.flatMap fun p₁ ↦ e₂.flatMap fun p₂ ↦
    (signedStuffleFuel (p₁.2.length + p₂.2.length) p₁.2 p₂.2).map fun w ↦ (p₁.1 * p₂.1, w)

lemma stuffleEval_append (e₁ e₂ : StuffleExpr) :
    stuffleEval (e₁ ++ e₂) = stuffleEval e₁ + stuffleEval e₂ := by
  simp [stuffleEval, List.map_append, List.sum_append]

lemma stuffleEval_mul (e₁ e₂ : StuffleExpr) :
    stuffleEval (stuffleMul e₁ e₂) = stuffleEval e₁ * stuffleEval e₂ := by
  induction e₁ with
  | nil => simp [stuffleMul, stuffleEval]
  | cons p₁ rest₁ ih₁ =>
    have h1 : stuffleMul (p₁ :: rest₁) e₂ =
        (e₂.flatMap fun p₂ ↦
          (signedStuffleFuel (p₁.2.length + p₂.2.length) p₁.2 p₂.2).map
            fun w ↦ (p₁.1 * p₂.1, w)) ++ stuffleMul rest₁ e₂ := rfl
    have h2 : stuffleEval (p₁ :: rest₁) = p₁.1 • finiteEulerSum p₁.2 + stuffleEval rest₁ := rfl
    rw [h1, stuffleEval_append, ih₁, h2, add_mul]; congr 1
    clear h1 h2 ih₁ rest₁
    induction e₂ with
    | nil => simp [stuffleEval]
    | cons p₂ rest₂ ih₂ =>
      have h3 : ((p₂ :: rest₂).flatMap fun p₂' ↦
          (signedStuffleFuel (p₁.2.length + p₂'.2.length) p₁.2 p₂'.2).map
            fun w ↦ (p₁.1 * p₂'.1, w)) =
          ((signedStuffleFuel (p₁.2.length + p₂.2.length) p₁.2 p₂.2).map
            fun w ↦ (p₁.1 * p₂.1, w)) ++
          rest₂.flatMap fun p₂' ↦
            (signedStuffleFuel (p₁.2.length + p₂'.2.length) p₁.2 p₂'.2).map
              fun w ↦ (p₁.1 * p₂'.1, w) := rfl
      have h4 : stuffleEval (p₂ :: rest₂) = p₂.1 • finiteEulerSum p₂.2 + stuffleEval rest₂ := rfl
      rw [h3, stuffleEval_append, ih₂, h4, mul_add]; congr 1
      rw [signedStuffleFuel_eq _ _ _ le_rfl, smul_mul_smul_comm,
        finiteEulerSum_mul_eq_sum_signedStuffle]
      induction (signedStuffle p₁.2 p₂.2) with
      | nil => simp [stuffleEval]
      | cons w ws ihw =>
        have h5 : stuffleEval ((w :: ws).map fun w' ↦ (p₁.1 * p₂.1, w')) =
            (p₁.1 * p₂.1) • finiteEulerSum w +
              stuffleEval (ws.map fun w' ↦ (p₁.1 * p₂.1, w')) := rfl
        rw [h5, ihw, List.map_cons, List.sum_cons, smul_add]

/-- Convert a weight-`≤ 6` stuffle expression into a sorted `SparseRow`, if valid. -/
def stuffleExprToRow : StuffleExpr → Option SparseRow
  | [] => some []
  | (c, s) :: rest =>
      if SignedIndex.weight s ≤ 6 then
        match stuffleExprToRow rest with
        | some r => some (SparseRow.add (if c = 0 then [] else [(encodeSignedList s, c)]) r)
        | none => none
      else none

lemma stuffleExprToRow_spec :
    ∀ (e : StuffleExpr) {r : SparseRow}, stuffleExprToRow e = some r →
      SparseRow.isSortedFrom 0 r = true ∧ sparseRowEval r = stuffleEval e
  | [], r, hr => by
      dsimp only [stuffleExprToRow] at hr; cases hr; exact ⟨rfl, rfl⟩
  | (c, s) :: rest, r, hr => by
      dsimp only [stuffleExprToRow] at hr
      by_cases hwt : SignedIndex.weight s ≤ 6
      · simp only [hwt, ↓reduceIte] at hr
        cases hrest : stuffleExprToRow rest with
        | none => simp [hrest] at hr
        | some r' =>
          simp only [hrest, Option.some.injEq] at hr; subst hr
          obtain ⟨hsort', heval'⟩ := stuffleExprToRow_spec rest hrest
          by_cases hc0 : c = 0
          · subst hc0
            simp only [↓reduceIte]
            exact ⟨sparseRow_add_isSortedFrom 0 [] r' rfl hsort',
              by rw [sparseRow_eval_add, heval']; simp [sparseRowEval, stuffleEval]⟩
          · simp only [hc0, ↓reduceIte]
            have hhead_sort : SparseRow.isSortedFrom 0 [(encodeSignedList s, c)] = true := by
              simp [SparseRow.isSortedFrom]
            have hhead_eval : sparseRowEval [(encodeSignedList s, c)] = c • finiteEulerSum s := by
              simp [sparseRowEval, decodeSignedList_encodeSignedList s hwt]
            exact ⟨sparseRow_add_isSortedFrom 0 _ _ hhead_sort hsort',
              by rw [sparseRow_eval_add, hhead_eval, heval']; simp [stuffleEval]⟩
      · simp only [hwt, ↓reduceIte] at hr; cases hr

/-- Stuffle expression representing `fermatQuotientTwo`. -/
def q2Expr : StuffleExpr := [(-1 / 2, [.neg 1])]
/-- Stuffle expression representing `fermatQuotientTwo ^ k`. -/
def q2PowExpr : ℕ → StuffleExpr
  | 0 => [(1, [])]
  | k + 1 => stuffleMul q2Expr (q2PowExpr k)
/-- Stuffle expression representing `bernoulliKanekoZagier 3`. -/
def beta3Expr : StuffleExpr := [(-2 / 3, [.neg 3])]
/-- Stuffle expression representing `bernoulliKanekoZagier 5`. -/
def beta5Expr : StuffleExpr := [(-8 / 15, [.neg 5])]

lemma stuffleEval_q2Expr : stuffleEval q2Expr = fermatQuotientTwo := by
  simp only [q2Expr, stuffleEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, finiteEulerSum_singleton_neg_one, smul_smul]
  have hq : (-1 / 2 : ℚ) * (-2 : ℚ) = 1 := by norm_num
  rw [hq, one_smul]

lemma stuffleEval_q2PowExpr (k : ℕ) : stuffleEval (q2PowExpr k) = fermatQuotientTwo ^ k := by
  induction k with
  | zero => simp [q2PowExpr, stuffleEval]
  | succ k ih => rw [q2PowExpr, stuffleEval_mul, stuffleEval_q2Expr, ih, pow_succ']

lemma stuffleEval_beta3Expr : stuffleEval beta3Expr = bernoulliKanekoZagier 3 := by
  simp only [beta3Expr, stuffleEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, finiteEulerSum_singleton_neg_of_two_le (s := (3 : ℕ+)) (by decide),
    PNat.val_ofNat, smul_smul]
  have hq : (-2 / 3 : ℚ) * (2 * (2 / 2 ^ (3 : ℕ) - 1)) = 1 := by norm_num
  rw [hq, one_smul]

lemma stuffleEval_beta5Expr : stuffleEval beta5Expr = bernoulliKanekoZagier 5 := by
  simp only [beta5Expr, stuffleEval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    add_zero, finiteEulerSum_singleton_neg_of_two_le (s := (5 : ℕ+)) (by decide),
    PNat.val_ofNat, smul_smul]
  have hq : (-8 / 15 : ℚ) * (2 * (2 / 2 ^ (5 : ℕ) - 1)) = 1 := by norm_num
  rw [hq, one_smul]

/-- Generating list for $\mathsf{FES}_w$ ($1 \le w \le 6$) in Theorem 3.10. -/
noncomputable def fesGens : ℕ → List KanekoZagierRing
  | 1 => [fermatQuotientTwo]
  | 2 => [fermatQuotientTwo ^ 2]
  | 3 => [fermatQuotientTwo ^ 3, bernoulliKanekoZagier 3]
  | 4 => [fermatQuotientTwo ^ 4, fermatQuotientTwo * bernoulliKanekoZagier 3,
      finiteEulerSum [.pos 1, .neg 3]]
  | 5 => [fermatQuotientTwo ^ 5, fermatQuotientTwo ^ 2 * bernoulliKanekoZagier 3,
      bernoulliKanekoZagier 5, finiteEulerSum [.neg 1, .pos 2, .pos 2],
      finiteEulerSum [.neg 1, .neg 2, .pos 2]]
  | 6 => [fermatQuotientTwo ^ 6, fermatQuotientTwo ^ 3 * bernoulliKanekoZagier 3,
      bernoulliKanekoZagier 3 ^ 2, fermatQuotientTwo * bernoulliKanekoZagier 5,
      finiteEulerSum [.neg 1, .pos 1, .pos 2, .pos 2],
      finiteEulerSum [.neg 1, .pos 2, .pos 2, .pos 1],
      finiteEulerSum [.neg 1, .pos 2, .pos 1, .pos 2],
      finiteEulerSum [.neg 1, .pos 1, .pos 1, .pos 1, .pos 2]]
  | _ => []

/-- Symbolic stuffle-algebra expressions for the Theorem 3.10 generating list `fesGens w`. -/
def fesGenExprs : ℕ → List StuffleExpr
  | 1 => [q2Expr]
  | 2 => [q2PowExpr 2]
  | 3 => [q2PowExpr 3, beta3Expr]
  | 4 => [q2PowExpr 4, stuffleMul q2Expr beta3Expr, [(1, [.pos 1, .neg 3])]]
  | 5 => [q2PowExpr 5, stuffleMul (q2PowExpr 2) beta3Expr, beta5Expr,
      [(1, [.neg 1, .pos 2, .pos 2])], [(1, [.neg 1, .neg 2, .pos 2])]]
  | 6 => [q2PowExpr 6, stuffleMul (q2PowExpr 3) beta3Expr, stuffleMul beta3Expr beta3Expr,
      stuffleMul q2Expr beta5Expr, [(1, [.neg 1, .pos 1, .pos 2, .pos 2])],
      [(1, [.neg 1, .pos 2, .pos 2, .pos 1])], [(1, [.neg 1, .pos 2, .pos 1, .pos 2])],
      [(1, [.neg 1, .pos 1, .pos 1, .pos 1, .pos 2])]]
  | _ => []

lemma fesGenExprs_eval (w : ℕ) : (fesGenExprs w).map stuffleEval = fesGens w := by
  rcases w with _ | _ | _ | _ | _ | _ | _ | w <;>
    simp [fesGenExprs, fesGens, stuffleEval_mul, stuffleEval_q2Expr, stuffleEval_q2PowExpr,
      stuffleEval_beta3Expr, stuffleEval_beta5Expr, sq]
  all_goals simp [stuffleEval_def]

/-- Enumerate all admissible tail words of length `m` over `Letter3`. -/
def allAdmissibleLetterLists : ℕ → List (List Letter3)
  | 0 => [[]]
  | m + 1 =>
      (List.range (m + 1)).flatMap fun i ↦
        let rest := allAdmissibleLetterLists (m - i)
        rest.map (fun r ↦ List.replicate i .zero ++ .pos :: r) ++
          rest.map (fun r ↦ List.replicate i .zero ++ .neg :: r)

/-- Enumerate all unsigned words of length `m` over `Letter3`. -/
def allUnsignedLetterLists : ℕ → List (List Letter3)
  | 0 => [[]]
  | m + 1 =>
      (List.range (m + 1)).flatMap fun i ↦
        (allUnsignedLetterLists (m - i)).map (fun r ↦ List.replicate i .zero ++ .pos :: r)

lemma allAdmissibleLetterLists_spec :
    ∀ (n m : ℕ) {l : List Letter3}, m ≤ n → l ∈ allAdmissibleLetterLists m →
      IsAdmissibleTailWord (FreeMonoid.ofList l)
  | 0, 0, _, _, hl => by
      simp only [allAdmissibleLetterLists, List.mem_singleton] at hl; subst hl; left; rfl
  | 0, _ + 1, _, h, _ => by omega
  | n + 1, 0, _, _, hl => by
      simp only [allAdmissibleLetterLists, List.mem_singleton] at hl; subst hl; left; rfl
  | n + 1, m + 1, l, hmn, hl => by
    simp only [allAdmissibleLetterLists, List.mem_flatMap, List.mem_range, List.mem_append,
      List.mem_map] at hl
    rcases hl with ⟨i, _, ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩⟩
    · have ih := allAdmissibleLetterLists_spec n (m - i) (by omega) hr
      right; rw [FreeMonoid.toList_ofList]
      cases r with
      | nil => simp
      | cons x xs =>
        rcases ih with h1 | ⟨hlast, _⟩
        · simp at h1
        · rw [FreeMonoid.toList_ofList] at hlast
          refine ⟨?_, by simp⟩
          rw [List.getLast?_append_of_ne_nil _ (by simp)]
          simpa using hlast
    · have ih := allAdmissibleLetterLists_spec n (m - i) (by omega) hr
      right; rw [FreeMonoid.toList_ofList]
      cases r with
      | nil => simp
      | cons x xs =>
        rcases ih with h1 | ⟨hlast, _⟩
        · simp at h1
        · rw [FreeMonoid.toList_ofList] at hlast
          refine ⟨?_, by simp⟩
          rw [List.getLast?_append_of_ne_nil _ (by simp)]
          simpa using hlast

lemma allUnsignedLetterLists_spec :
    ∀ (n m : ℕ) {l : List Letter3}, m ≤ n → l ∈ allUnsignedLetterLists m →
      IsUnsignedWord (FreeMonoid.ofList l)
  | 0, 0, _, _, hl => by
    simp only [allUnsignedLetterLists, List.mem_singleton] at hl; subst hl
    exact ⟨Or.inl rfl, fun _ hc ↦ by simp at hc⟩
  | 0, _ + 1, _, h, _ => by omega
  | n + 1, 0, _, _, hl => by
    simp only [allUnsignedLetterLists, List.mem_singleton] at hl; subst hl
    exact ⟨Or.inl rfl, fun _ hc ↦ by simp at hc⟩
  | n + 1, m + 1, l, hmn, hl => by
    simp only [allUnsignedLetterLists, List.mem_flatMap, List.mem_range, List.mem_map] at hl
    rcases hl with ⟨i, _, r, hr, rfl⟩
    have ih := allUnsignedLetterLists_spec n (m - i) (by omega) hr
    refine ⟨?_, ?_⟩
    · right; rw [FreeMonoid.toList_ofList]
      cases r with
      | nil => simp
      | cons x xs =>
        rcases ih.1 with h1 | ⟨hlast, _⟩
        · simp at h1
        · rw [FreeMonoid.toList_ofList] at hlast
          refine ⟨?_, by simp⟩
          rw [List.getLast?_append_of_ne_nil _ (by simp)]
          simpa using hlast
    · intro c hc; rw [FreeMonoid.toList_ofList, List.mem_append, List.mem_replicate,
        List.mem_cons] at hc
      rcases hc with ⟨_, rfl⟩ | rfl | hcr
      · nofun
      · nofun
      · exact ih.2 c (by simpa using hcr)

/-- Homogeneous linear relations among weight-`w` finite Euler sums (stuffle, reversal,
linear shuffle). -/
def homRelExprs (w : ℕ) : List StuffleExpr :=
  (if _hw : 1 ≤ w then [[(1, [.pos w.toPNat'])]] else []) ++
  ((allSignedLists w).map fun s ↦
    [(1, s.reverse), (-((-1 : ℚ) ^ (w + signedNegCount s)), s)]) ++
  (((List.range (w - 1)).map (· + 1)).flatMap fun w₁ ↦
    if _hw₁ : 1 ≤ w₁ then
      (allSignedLists (w - w₁)).map fun v ↦
        stuffleMul [(1, [.pos w₁.toPNat'])] [(1, v)]
    else []) ++
  (((List.range (w - 1)).map (· + 1)).flatMap fun w₁ ↦
    (allUnsignedLetterLists w₁).flatMap fun lu ↦
      (allAdmissibleLetterLists (w - w₁)).map fun lv ↦
        let u := FreeMonoid.ofList lu
        let v := FreeMonoid.ofList lv
        ((listShuffle3Fuel (lu.length + lv.length) lu lv).map fun lw ↦
          (1, signedListOfWord (wordToSeries (FreeMonoid.ofList lw)))) ++
          [(-((-1 : ℚ) ^ w₁),
            signedListOfWord (wordToSeries
              (wordOfSignedList (signedListOfWord u).reverse * v)))])

lemma stuffleEval_homRelExprs (w : ℕ) {e : StuffleExpr} (he : e ∈ homRelExprs w) :
    stuffleEval e = 0 := by
  simp only [homRelExprs, List.mem_append, List.mem_map, List.mem_flatMap,
    List.mem_range] at he
  rcases he with ((h1 | ⟨s, hs, rfl⟩) | ⟨w₁, ⟨k₁, hk₁, rfl⟩, hst⟩) |
    ⟨w₁, ⟨k₁, hk₁, rfl⟩, lu, hlu, lv, hlv, rfl⟩
  · split_ifs at h1 with hw
    · simp only [List.mem_singleton] at h1; subst h1
      rw [stuffleEval_def, List.map_singleton, List.sum_singleton, one_smul,
        finiteEulerSum_singleton_pos]
    · simp at h1
  · have hw := weight_mem_allSignedLists hs
    simp [stuffleEval, finiteEulerSum_reverse, hw]
  · split_ifs at hst with hw₁
    · rcases List.mem_map.mp hst with ⟨v, _, rfl⟩
      rw [stuffleEval_mul, stuffleEval_def, List.map_singleton, List.sum_singleton, one_smul,
        finiteEulerSum_singleton_pos, zero_mul]
    · simp at hst
  · have hu := allUnsignedLetterLists_spec (k₁ + 1) (k₁ + 1) le_rfl hlu
    have hv := allAdmissibleLetterLists_spec (w - (k₁ + 1)) (w - (k₁ + 1)) le_rfl hlv
    have hid := finiteEulerSum_shuffle_eq_tauRev hu hv
    rw [listShuffle3Fuel_eq _ _ _ le_rfl]
    have hsingle : ∀ (z : Word3) (c : ℚ),
        finiteEulerSumLin (MonoidAlgebra.single z c) = c • finiteEulerSumWord z := by
      intro z c
      rw [finiteEulerSumLin_def]
      exact Finsupp.sum_single_index (zero_smul _ _)
    have hlhs : finiteEulerSumLin (algShuffle3 (MonoidAlgebra.single (FreeMonoid.ofList lu) 1)
        (MonoidAlgebra.single (FreeMonoid.ofList lv) 1)) =
        stuffleEval ((listShuffle3 lu lv).map fun lw ↦
          (1, signedListOfWord (wordToSeries (FreeMonoid.ofList lw)))) := by
      rw [algShuffle3_def, stuffleEval_def]
      have ha : algShuffle3 (MonoidAlgebra.single (FreeMonoid.ofList lu) 1)
          (MonoidAlgebra.single (FreeMonoid.ofList lv) 1) =
          ((listShuffle3 lu lv).map fun lw ↦
            MonoidAlgebra.single (FreeMonoid.ofList lw) (1 : ℚ)).sum := by
        rw [algShuffle3_def]
        erw [Finsupp.sum_single_index (by simp), Finsupp.sum_single_index (by simp)]
        simp only [one_mul, wordShuffle3_def, List.map_map, Function.comp_def]
      rw [← algShuffle3_def, ha]
      induction (listShuffle3 lu lv) with
      | nil => simp [finiteEulerSumLin_def]
      | cons lw lws ih =>
        simp only [List.map_cons, List.sum_cons]
        rw [finiteEulerSumLin_def, map_add]
        have hadd :
            ((MonoidAlgebra.coeffAddEquiv (MonoidAlgebra.single (FreeMonoid.ofList lw) (1 : ℚ)) +
                MonoidAlgebra.coeffAddEquiv
                  (List.map (fun lw ↦ MonoidAlgebra.single (FreeMonoid.ofList lw) (1 : ℚ))
                    lws).sum).sum
              (fun w c ↦ c • finiteEulerSumWord w)) =
            (MonoidAlgebra.coeffAddEquiv (MonoidAlgebra.single (FreeMonoid.ofList lw) (1 : ℚ))).sum
                (fun w c ↦ c • finiteEulerSumWord w) +
              (MonoidAlgebra.coeffAddEquiv
                  (List.map (fun lw ↦ MonoidAlgebra.single (FreeMonoid.ofList lw) (1 : ℚ))
                    lws).sum).sum
                (fun w c ↦ c • finiteEulerSumWord w) :=
          Finsupp.sum_add_index' (fun _ ↦ zero_smul _ _) (fun _ _ _ ↦ add_smul _ _ _)
        rw [hadd, ← finiteEulerSumLin_def, ← finiteEulerSumLin_def, hsingle, ih]
        simp only [one_smul, finiteEulerSumWord_def]
    have hrhs : finiteEulerSumLin (tauRev (MonoidAlgebra.single (FreeMonoid.ofList lu) 1) *
        MonoidAlgebra.single (FreeMonoid.ofList lv) 1) =
        ((-1 : ℚ) ^ (k₁ + 1)) • finiteEulerSum (signedListOfWord (wordToSeries
          (wordOfSignedList (signedListOfWord (FreeMonoid.ofList lu)).reverse *
            FreeMonoid.ofList lv))) := by
      have htr : tauRev (MonoidAlgebra.single (FreeMonoid.ofList lu) 1) =
          tauRevWord (FreeMonoid.ofList lu) := by
        rw [tauRev_def]
        erw [Finsupp.sum_single_index (by simp)]
        simp
      have hwt : SignedIndex.weight (signedListOfWord (FreeMonoid.ofList lu)) = k₁ + 1 := by
        have hlen_lu : lu.length = k₁ + 1 := by
          have haux : ∀ (n m : ℕ) (l : List Letter3), m ≤ n → l ∈ allUnsignedLetterLists m →
              l.length = m := by
            intro n; induction n with
            | zero => intro m l hm hl; cases m <;> simp_all [allUnsignedLetterLists]
            | succ n ih =>
              intro m l hm hl; cases m with
              | zero => simp_all [allUnsignedLetterLists]
              | succ m =>
                simp only [allUnsignedLetterLists, List.mem_flatMap, List.mem_range,
                  List.mem_map] at hl
                rcases hl with ⟨i, hi, r, hr, rfl⟩
                have := ih (m - i) r (by omega) hr; simp [this]; omega
          exact haux (k₁ + 1) (k₁ + 1) lu le_rfl hlu
        rw [← wordWeight_wordOfSignedList, wordOfSignedList_signedListOfWord hu.1,
          wordWeight_def, FreeMonoid.toList_ofList, hlen_lu]
      rw [htr, tauRevWord_def, MonoidAlgebra.single_mul_single, mul_one, hwt, hsingle,
        finiteEulerSumWord_def]
    rw [stuffleEval_append, ← hlhs, hid, hrhs]
    simp [stuffleEval_def]

/-- Augmented relation row pairing a sparse relation vector with dense generator coordinates. -/
abbrev AugRow := SparseRow × List ℚ

/-- Componentwise sum of two rational coordinate lists. -/
def vecAdd (v₁ v₂ : List ℚ) : List ℚ := List.zipWith (· + ·) v₁ v₂

/-- Scale a rational coordinate list by `c`. -/
def vecScale (c : ℚ) (v : List ℚ) : List ℚ := v.map (c * ·)

/-- Standard unit vector of length `len` with `1` at index `k` and `0` elsewhere. -/
def unitVec (len k : ℕ) : List ℚ := (List.range len).map fun j ↦ if j = k then 1 else 0

/-- Zero vector of length `len`. -/
def zeroVec (len : ℕ) : List ℚ := List.replicate len 0

/-- Evaluate a dense rational coordinate list against a list of ring generators. -/
noncomputable def vecEval (gens : List KanekoZagierRing) (v : List ℚ) :
    KanekoZagierRing :=
  (List.zipWith (fun c g ↦ c • g) v gens).sum

lemma vecEval_def (gens : List KanekoZagierRing) (v : List ℚ) :
    vecEval gens v = (List.zipWith (fun c g ↦ c • g) v gens).sum := rfl

lemma vecEval_zeroVec (gens : List KanekoZagierRing) :
    vecEval gens (zeroVec gens.length) = 0 := by
  dsimp only [vecEval, zeroVec]
  induction gens with
  | nil => simp
  | cons g gs ih => simp only [List.length_cons, List.replicate_succ, List.zipWith_cons_cons,
      List.sum_cons, zero_smul, zero_add, ih]

lemma vecEval_unitVec (gens : List KanekoZagierRing) {k : ℕ} (hk : k < gens.length) :
    vecEval gens (unitVec gens.length k) = gens[k] := by
  dsimp only [vecEval, unitVec]
  induction gens generalizing k with
  | nil => simp at hk
  | cons g gs ih =>
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.zipWith_cons_cons,
      List.sum_cons]
    cases k with
    | zero =>
      simp only [↓reduceIte, one_smul, List.getElem_cons_zero]
      have h0 : ∀ (n : ℕ) (r : List KanekoZagierRing),
          (List.zipWith (fun c x ↦ c • x)
            ((List.range n).map fun j ↦ if j + 1 = 0 then (1 : ℚ) else 0) r).sum = 0 := by
        intro n; induction n with
        | zero => intro r; cases r <;> simp
        | succ n ihn =>
          intro r; cases r with
          | nil => simp
          | cons y ys =>
            simp only [List.range_succ_eq_map, List.map_cons, Nat.add_eq_zero_iff,
              one_ne_zero, and_false, ↓reduceIte, List.zipWith_cons_cons, List.sum_cons,
              zero_smul, zero_add, List.map_map]
            exact ihn ys
      rw [List.map_map]
      exact add_eq_left.mpr (h0 gs.length gs)
    | succ k' =>
      have hne : (0 : ℕ) ≠ k' + 1 := Nat.zero_ne_add_one k'
      simp only [hne, ↓reduceIte, zero_smul, zero_add, List.getElem_cons_succ]
      have hshift : ((List.range gs.length).map (· + 1)).map
          (fun j ↦ if j = k' + 1 then (1 : ℚ) else 0) =
          (List.range gs.length).map (fun j ↦ if j = k' then (1 : ℚ) else 0) := by
        rw [List.map_map]; congr 1; ext j; simp
      rw [hshift]; exact ih (by simp at hk; omega)

lemma vecEval_vecScale (gens : List KanekoZagierRing) (c : ℚ) (v : List ℚ) :
    vecEval gens (vecScale c v) = c • vecEval gens v := by
  dsimp only [vecEval, vecScale]
  induction v generalizing gens with
  | nil => simp
  | cons x xs ih =>
    cases gens with | nil => simp | cons g gs => simp [smul_add, smul_smul, ih gs]

lemma vecEval_vecAdd (gens : List KanekoZagierRing) {v₁ v₂ : List ℚ}
    (hlen : v₁.length = v₂.length) :
    vecEval gens (vecAdd v₁ v₂) = vecEval gens v₁ + vecEval gens v₂ := by
  dsimp only [vecEval, vecAdd]
  induction v₁ generalizing v₂ gens with
  | nil => cases v₂ with | nil => simp | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases v₂ with
    | nil => simp at hlen
    | cons y ys =>
      cases gens with
      | nil => simp
      | cons g gs =>
        simp only [List.zipWith_cons_cons, List.sum_cons, add_smul,
          @ih gs ys (Nat.succ.inj hlen)]; abel

lemma vecEval_vecAdd_def (gens : List KanekoZagierRing) {v₁ v₂ : List ℚ}
    (hlen : v₁.length = v₂.length) :
    vecEval gens (vecAdd v₁ v₂) = vecEval gens v₁ + vecEval gens v₂ :=
  vecEval_vecAdd gens hlen

/-- Validity invariant for an augmented row: sorted sparse indices and matching evaluation. -/
def AugRow.Valid (gens : List KanekoZagierRing) (ar : AugRow) : Prop :=
  ar.1.isSortedFrom 0 = true ∧ sparseRowEval ar.1 = vecEval gens ar.2

/-- Scale both components of an augmented row by `c`. -/
def augScale (c : ℚ) (ar : AugRow) : AugRow :=
  (SparseRow.scale c ar.1, vecScale c ar.2)

/-- Add two augmented rows componentwise (sparse indices and generator vectors). -/
def augAdd (ar₁ ar₂ : AugRow) : AugRow :=
  (SparseRow.add ar₁.1 ar₂.1, vecAdd ar₁.2 ar₂.2)

lemma augScale_valid {gens : List KanekoZagierRing} (c : ℚ) {ar : AugRow}
    (har : AugRow.Valid gens ar) : AugRow.Valid gens (augScale c ar) :=
  ⟨sparseRow_scale_isSortedFrom c 0 ar.1 har.1,
   by dsimp only [augScale]; rw [sparseRow_eval_scale, vecEval_vecScale, har.2]⟩

lemma augAdd_valid {gens : List KanekoZagierRing} {ar₁ ar₂ : AugRow}
    (h₁ : AugRow.Valid gens ar₁) (h₂ : AugRow.Valid gens ar₂)
    (hlen : ar₁.2.length = ar₂.2.length) :
    AugRow.Valid gens (augAdd ar₁ ar₂) :=
  ⟨sparseRow_add_isSortedFrom 0 ar₁.1 ar₂.1 h₁.1 h₂.1,
   by dsimp only [augAdd]; rw [sparseRow_eval_add, vecEval_vecAdd gens hlen, h₁.2, h₂.2]⟩


lemma SparseRow.scale_def (c : ℚ) (r : SparseRow) :
    SparseRow.scale c r = if c = 0 then [] else r.map fun p ↦ (p.1, c * p.2) := rfl
lemma unitVec_def (len k : ℕ) :
    unitVec len k = (List.range len).map fun j ↦ if j = k then 1 else 0 := rfl
lemma augScale_def (c : ℚ) (ar : AugRow) :
    augScale c ar = (SparseRow.scale c ar.1, vecScale c ar.2) := rfl
lemma augAdd_def (ar₁ ar₂ : AugRow) :
    augAdd ar₁ ar₂ = (SparseRow.add ar₁.1 ar₂.1, vecAdd ar₁.2 ar₂.2) := rfl
lemma vecAdd_def (v₁ v₂ : List ℚ) : vecAdd v₁ v₂ = List.zipWith (· + ·) v₁ v₂ := rfl
lemma vecScale_def (c : ℚ) (v : List ℚ) : vecScale c v = v.map (c * ·) := rfl
lemma zeroVec_def (len : ℕ) : zeroVec len = List.replicate len 0 := rfl
lemma fesGens_def (w : ℕ) : fesGens w = match w with
    | 1 => [fermatQuotientTwo]
    | 2 => [fermatQuotientTwo ^ 2]
    | 3 => [fermatQuotientTwo ^ 3, bernoulliKanekoZagier 3]
    | 4 => [fermatQuotientTwo ^ 4, fermatQuotientTwo * bernoulliKanekoZagier 3,
            finiteEulerSum [.pos 1, .neg 3]]
    | 5 => [fermatQuotientTwo ^ 5, fermatQuotientTwo ^ 2 * bernoulliKanekoZagier 3,
            bernoulliKanekoZagier 5, finiteEulerSum [.neg 1, .pos 2, .pos 2],
            finiteEulerSum [.neg 1, .neg 2, .pos 2]]
    | 6 => [fermatQuotientTwo ^ 6, fermatQuotientTwo ^ 3 * bernoulliKanekoZagier 3,
            bernoulliKanekoZagier 3 ^ 2, fermatQuotientTwo * bernoulliKanekoZagier 5,
            finiteEulerSum [.neg 1, .pos 1, .pos 2, .pos 2],
            finiteEulerSum [.neg 1, .pos 2, .pos 2, .pos 1],
            finiteEulerSum [.neg 1, .pos 2, .pos 1, .pos 2],
            finiteEulerSum [.neg 1, .pos 1, .pos 1, .pos 1, .pos 2]]
    | _ => [] := by
  rcases w with _ | _ | _ | _ | _ | _ | _ <;> rfl

end LowWeightGeneratingSets
end Papers.arxiv_2403_18075
