module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li Guo, Wenchuan Hu, Hongyu Xiang, Bin
   Zhang, "Hopf algebras for the shuffle algebra and fractions from multiple zeta values",
   arXiv:2401.01372, https://arxiv.org/abs/2401.01372. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2401_01372/README.md.
-/

public import PaperLib.FieldTheory.Transcendence.RationalFunctionField
public import PaperLib.NumberTheory.MultipleZeta.Basic
public import Mathlib.Algebra.DirectSum.Module
import Mathlib.Algebra.Polynomial.Basic

/-!
# Chen Fractions, Convergent MZV Series, and Rational Linear Independence

This module formalizes the rational-function carrier, convergent MZV series identity, linear
independence, and multiplicative non-closure of Chen fractions from Section 3.1 of Li Guo,
Wenchuan Hu, Hongyu Xiang, and Bin Zhang, *Hopf algebras for the shuffle algebra and fractions
from multiple zeta values* (`arXiv:2401.01372`), under standard Lean axioms:

1. **Multivariate rational function field and Chen fractions**:
   Chen fraction indices `ChenIdx` (lists of `(exponent, variable)` pairs in `ℕ+ × ℕ+` with
   distinct variables), denominator polynomials `chenTailSumPoly` and `chenDenomPoly` in
   `MvPolynomial ℕ+ ℚ`, rational evaluations `chenEval` in
   `ChenRatFunc = FractionRing (MvPolynomial ℕ+ ℚ)`, explicit nested tail-sum product formula,
   and convergent series identity equating nested tail sums over `ℕ+` with
   `MultipleZeta.multipleZeta`.
2. **Rational linear independence and the Chen fraction space $\mathbb{Q} F^{\mathrm{Ch}}$**:
   Linear independence of `chenEval` over `ℚ` (`linearIndependent_chenEval`), the spanned
   submodule `ChenFractionSpace`, canonical basis `chenBasis`, depth-one product example
   (Example 3.2), and non-closure of `ChenFractionSpace` under unrestricted rational
   multiplication.

## Main declarations

- `Papers.arxiv_2401_01372.ChenRatFunc`, `Papers.arxiv_2401_01372.chenVar`,
  `Papers.arxiv_2401_01372.ChenIdx`, `Papers.arxiv_2401_01372.chenEval`:
  rational function field carrier, coordinate generators, Chen indices, and Chen fractions.
- `Papers.arxiv_2401_01372.summable_chenSeries`,
  `Papers.arxiv_2401_01372.chenSeries_eq_multipleZeta`:
  convergence and series equality with `MultipleZeta.multipleZeta`.
- `Papers.arxiv_2401_01372.linearIndependent_chenEval`,
  `Papers.arxiv_2401_01372.ChenFractionSpace`, `Papers.arxiv_2401_01372.chenBasis`,
  `Papers.arxiv_2401_01372.chenEval_singleton_mul_singleton`,
  `Papers.arxiv_2401_01372.chenEval_mul_not_mem_chenFractionSpace`:
  linear independence over `ℚ`, canonical basis of $\mathbb{Q} F^{\mathrm{Ch}}$, depth-one
  product example, and multiplicative non-closure witness.

## Source correspondence

- `Shuffle_Hopf_AlgebraMZV.tex` Subsection 3.1:
  - Chen fraction definition and MZV series (`L797–808`): `ChenRatFunc`, `chenVar`, `ChenIdx`,
    `chenTailSumPoly`, `chenDenomPoly`, `chenEval`, `chenEval_ofLists`, `summable_chenSeries`,
    `chenSeries_eq_multipleZeta`.
  - Basis property of $F^{\mathrm{Ch}}$, non-closure witness, and Example 3.2
    (`L835–858`): `linearIndependent_chenEval`, `ChenFractionSpace`, `chenBasis`, `chenFrac`,
    `chenEval_singleton_mul_singleton`, `chenEval_mul_not_mem_chenFractionSpace`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2401_01372

/-! ### Part 1: Multivariate Rational Function Carrier, Chen Fractions, and MZV Series -/

/-- The multivariate rational function field $\mathbb{Q}(x_1, x_2, \dots)$ in countably many
variables indexed by $\mathbb{N}_+$. -/
abbrev ChenRatFunc : Type := FractionRing (MvPolynomial ℕ+ ℚ)

/-- The $i$-th canonical rational coordinate generator $x_i \in \mathbb{Q}(x_1, x_2, \dots)$ for
$i \in \mathbb{N}_+$. -/
noncomputable def chenVar (i : ℕ+) : ChenRatFunc :=
  PaperLib.MvPolynomial.fractionRingX ℚ ℕ+ i

theorem chenVar_def (i : ℕ+) : chenVar i = PaperLib.MvPolynomial.fractionRingX ℚ ℕ+ i := rfl

@[simp, grind =]
theorem chenVar_eq_algebraMap (i : ℕ+) :
    chenVar i = algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc (MvPolynomial.X i) :=
  PaperLib.MvPolynomial.fractionRingX_apply ℚ ℕ+ i

/-- Every coordinate generator $x_i$ in `ChenRatFunc` is nonzero. -/
theorem chenVar_ne_zero (i : ℕ+) : chenVar i ≠ 0 :=
  PaperLib.MvPolynomial.fractionRingX_ne_zero ℚ i

/-- Index of a Chen fraction $\binom{s_1, \dots, s_k}{x_{i_1}, \dots, x_{i_k}} \in F^{\mathrm{Ch}}$
(including the empty index representing $1$), storing the list of `(exponent, variable)` pairs in
`ℕ+ × ℕ+` together with pairwise distinctness of the variable indices. -/
@[ext]
structure ChenIdx where
  /-- The ordered list of `(s_r, i_r)` pairs with positive integer exponents and variable
  indices. -/
  entries : List (ℕ+ × ℕ+)
  /-- Pairwise distinctness of the variable indices $i_1, \dots, i_k$. -/
  nodup_vars : (entries.map Prod.snd).Nodup
  deriving DecidableEq

/-- The empty Chen index representing the constant function $1 \in F^{\mathrm{Ch}}$. -/
def ChenIdx.empty : ChenIdx := ⟨[], List.nodup_nil⟩

/-- Unit instance on `ChenIdx` given by the empty index `ChenIdx.empty`. -/
instance instOneChenIdx : One ChenIdx := ⟨ChenIdx.empty⟩

@[simp] theorem ChenIdx.empty_entries : ChenIdx.empty.entries = [] := rfl
@[simp] theorem ChenIdx.one_entries : (1 : ChenIdx).entries = [] := rfl
theorem ChenIdx.one_eq_empty : (1 : ChenIdx) = ChenIdx.empty := rfl

private lemma map_snd_zip_of_length_eq {α β : Type*} :
    ∀ (s : List α) (xs : List β), s.length = xs.length → (List.zip s xs).map Prod.snd = xs
  | [], [], _ => rfl
  | _ :: s, b :: xs, h => congrArg (b :: ·) (map_snd_zip_of_length_eq s xs (Nat.succ.inj h))

private lemma map_fst_zip_of_length_eq {α β : Type*} :
    ∀ (s : List α) (xs : List β), s.length = xs.length → (List.zip s xs).map Prod.fst = s
  | [], [], _ => rfl
  | a :: s, _ :: xs, h => congrArg (a :: ·) (map_fst_zip_of_length_eq s xs (Nat.succ.inj h))

/-- Construct a `ChenIdx` from parallel lists `s` of exponents and `xs` of distinct variables of
equal length. -/
def ChenIdx.ofLists (s xs : List ℕ+) (hlen : s.length = xs.length) (hnodup : xs.Nodup) :
    ChenIdx where
  entries := List.zip s xs
  nodup_vars := by
    rw [map_snd_zip_of_length_eq s xs hlen]
    exact hnodup

@[simp]
theorem ChenIdx.ofLists_entries (s xs : List ℕ+) (hlen : s.length = xs.length)
    (hnodup : xs.Nodup) : (ChenIdx.ofLists s xs hlen hnodup).entries = List.zip s xs :=
  rfl

@[simp]
theorem ChenIdx.ofLists_nil : ChenIdx.ofLists [] [] rfl List.nodup_nil = ChenIdx.empty := rfl

/-- Prepend a pair `(a, i)` with fresh variable `i` to a `ChenIdx`. -/
def ChenIdx.cons (a i : ℕ+) (idx : ChenIdx) (hi : i ∉ idx.entries.map Prod.snd) : ChenIdx where
  entries := (a, i) :: idx.entries
  nodup_vars := List.nodup_cons.mpr ⟨hi, idx.nodup_vars⟩

@[simp]
theorem ChenIdx.cons_entries (a i : ℕ+) (idx : ChenIdx) (hi : i ∉ idx.entries.map Prod.snd) :
    (idx.cons a i hi).entries = (a, i) :: idx.entries :=
  rfl

/-- Total homogeneous weight $s_1 + \cdots + s_k$ of a Chen fraction index. -/
def ChenIdx.weight (idx : ChenIdx) : ℕ :=
  (idx.entries.map fun p ↦ p.1.val).sum

/-- Depth $k$ (number of variables) of a Chen fraction index. -/
def ChenIdx.depth (idx : ChenIdx) : ℕ :=
  idx.entries.length

/-- Finite set $\{i_1, \dots, i_k\} \subseteq \mathbb{N}_+$ of variables occurring in `idx`. -/
def ChenIdx.varFinset (idx : ChenIdx) : Finset ℕ+ :=
  (idx.entries.map Prod.snd).toFinset

@[simp] theorem ChenIdx.weight_empty : ChenIdx.empty.weight = 0 := rfl
@[simp] theorem ChenIdx.depth_empty : ChenIdx.empty.depth = 0 := rfl
@[simp] theorem ChenIdx.varFinset_empty : ChenIdx.empty.varFinset = ∅ := rfl

@[simp]
theorem ChenIdx.weight_cons (a i : ℕ+) (idx : ChenIdx) (hi : i ∉ idx.entries.map Prod.snd) :
    (idx.cons a i hi).weight = a.val + idx.weight := by
  simp [ChenIdx.weight]

@[simp]
theorem ChenIdx.depth_cons (a i : ℕ+) (idx : ChenIdx) (hi : i ∉ idx.entries.map Prod.snd) :
    (idx.cons a i hi).depth = idx.depth + 1 := by
  simp [ChenIdx.depth]

@[simp]
theorem ChenIdx.mem_varFinset_iff {idx : ChenIdx} {i : ℕ+} :
    i ∈ idx.varFinset ↔ i ∈ idx.entries.map Prod.snd :=
  List.mem_toFinset

@[simp]
theorem ChenIdx.varFinset_cons (a i : ℕ+) (idx : ChenIdx) (hi : i ∉ idx.entries.map Prod.snd) :
    (idx.cons a i hi).varFinset = insert i idx.varFinset := by
  simp [ChenIdx.varFinset]

@[simp]
theorem ChenIdx.varFinset_ofLists (s xs : List ℕ+) (hlen : s.length = xs.length)
    (hnodup : xs.Nodup) : (ChenIdx.ofLists s xs hlen hnodup).varFinset = xs.toFinset := by
  simp [ChenIdx.varFinset, map_snd_zip_of_length_eq s xs hlen]

@[simp]
theorem ChenIdx.weight_ofLists (s xs : List ℕ+) (hlen : s.length = xs.length)
    (hnodup : xs.Nodup) : (ChenIdx.ofLists s xs hlen hnodup).weight = (s.map PNat.val).sum := by
  have hmap : (List.zip s xs).map (fun p : ℕ+ × ℕ+ ↦ p.1.val) =
      ((List.zip s xs).map Prod.fst).map PNat.val := by
    rw [List.map_map]
    rfl
  rw [ChenIdx.weight, ChenIdx.ofLists_entries, hmap, map_fst_zip_of_length_eq s xs hlen]

@[simp]
theorem ChenIdx.depth_ofLists (s xs : List ℕ+) (hlen : s.length = xs.length)
    (hnodup : xs.Nodup) : (ChenIdx.ofLists s xs hlen hnodup).depth = s.length := by
  simp [ChenIdx.depth, hlen]

/-- Linear polynomial $x_{i_1} + \cdots + x_{i_k} \in \mathbb{Q}[x_1, x_2, \dots]$ summing the
variables of a list of `(exponent, variable)` pairs. -/
noncomputable def chenTailSumPoly (l : List (ℕ+ × ℕ+)) : MvPolynomial ℕ+ ℚ :=
  (l.map fun p ↦ MvPolynomial.X p.2).sum

theorem chenTailSumPoly_def (l : List (ℕ+ × ℕ+)) :
    chenTailSumPoly l = (l.map fun p ↦ MvPolynomial.X p.2).sum :=
  rfl

@[simp] theorem chenTailSumPoly_nil : chenTailSumPoly [] = 0 := rfl

@[simp]
theorem chenTailSumPoly_cons (p : ℕ+ × ℕ+) (rest : List (ℕ+ × ℕ+)) :
    chenTailSumPoly (p :: rest) = MvPolynomial.X p.2 + chenTailSumPoly rest :=
  rfl

@[simp]
theorem chenTailSumPoly_append (l₁ l₂ : List (ℕ+ × ℕ+)) :
    chenTailSumPoly (l₁ ++ l₂) = chenTailSumPoly l₁ + chenTailSumPoly l₂ := by
  simp [chenTailSumPoly, List.map_append, List.sum_append]

/-- For any Chen fraction index `idx`, `chenTailSumPoly idx.entries` equals the sum of
`MvPolynomial.X j` over `j ∈ idx.varFinset`. -/
theorem chenTailSumPoly_eq_sum_varFinset (idx : ChenIdx) :
    chenTailSumPoly idx.entries = ∑ j ∈ idx.varFinset, MvPolynomial.X j := by
  have hmap : (idx.entries.map fun p ↦ (MvPolynomial.X p.2 : MvPolynomial ℕ+ ℚ)) =
      (idx.entries.map Prod.snd).map MvPolynomial.X := by
    rw [List.map_map]
    rfl
  rw [chenTailSumPoly, hmap, ChenIdx.varFinset, List.sum_toFinset _ idx.nodup_vars]

private lemma aeval_one_chenTailSumPoly (l : List (ℕ+ × ℕ+)) :
    MvPolynomial.aeval (fun _ : ℕ+ ↦ (1 : ℚ)) (chenTailSumPoly l) = (l.length : ℚ) := by
  induction l with
  | nil => simp
  | cons p rest ih =>
    rw [chenTailSumPoly_cons, map_add, MvPolynomial.aeval_X, ih, List.length_cons, Nat.cast_add,
      Nat.cast_one, add_comm]

/-- For every nonempty list `l`, the linear polynomial `chenTailSumPoly l` is nonzero in
`MvPolynomial ℕ+ ℚ`. -/
theorem chenTailSumPoly_ne_zero {l : List (ℕ+ × ℕ+)} (hl : l ≠ []) :
    chenTailSumPoly l ≠ 0 := by
  intro h0
  have h1 := aeval_one_chenTailSumPoly l
  rw [h0, map_zero] at h1
  have hpos : 0 < l.length := List.length_pos_iff.mpr hl
  exact Nat.cast_ne_zero.mpr hpos.ne' h1.symm

/-- Denominator polynomial $\prod_{r=1}^k (x_{i_r} + \cdots + x_{i_k})^{s_r}$ of a Chen fraction
in `MvPolynomial ℕ+ ℚ`. -/
noncomputable def chenDenomPoly : List (ℕ+ × ℕ+) → MvPolynomial ℕ+ ℚ
  | [] => 1
  | (s, i) :: rest => chenTailSumPoly ((s, i) :: rest) ^ (s : ℕ) * chenDenomPoly rest

@[simp] theorem chenDenomPoly_nil : chenDenomPoly [] = 1 := rfl

@[simp]
theorem chenDenomPoly_cons (s i : ℕ+) (rest : List (ℕ+ × ℕ+)) :
    chenDenomPoly ((s, i) :: rest) =
      chenTailSumPoly ((s, i) :: rest) ^ (s : ℕ) * chenDenomPoly rest :=
  rfl

/-- Every Chen denominator polynomial `chenDenomPoly l` is nonzero in `MvPolynomial ℕ+ ℚ`. -/
theorem chenDenomPoly_ne_zero (l : List (ℕ+ × ℕ+)) : chenDenomPoly l ≠ 0 := by
  induction l with
  | nil => exact one_ne_zero
  | cons p rest ih =>
    rcases p with ⟨s, i⟩
    rw [chenDenomPoly_cons]
    exact mul_ne_zero (pow_ne_zero _ (chenTailSumPoly_ne_zero (List.cons_ne_nil _ _))) ih

/-- Rational-function evaluation of a Chen index `idx` in `ChenRatFunc`, sending `idx` to the
reciprocal of `chenDenomPoly idx.entries`. -/
noncomputable def chenEval (idx : ChenIdx) : ChenRatFunc :=
  (algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc (chenDenomPoly idx.entries))⁻¹

theorem chenEval_def (idx : ChenIdx) :
    chenEval idx = (algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc (chenDenomPoly idx.entries))⁻¹ :=
  rfl

/-- Every Chen fraction `chenEval idx` is nonzero in `ChenRatFunc`. -/
theorem chenEval_ne_zero (idx : ChenIdx) : chenEval idx ≠ 0 := by
  rw [chenEval_def]
  refine inv_ne_zero ?_
  exact (map_ne_zero_iff _
    (IsFractionRing.injective (MvPolynomial ℕ+ ℚ) ChenRatFunc)).mpr
    (chenDenomPoly_ne_zero idx.entries)

@[simp, grind =]
theorem chenEval_empty : chenEval ChenIdx.empty = 1 := by
  simp [chenEval_def]

@[simp]
theorem chenEval_one : chenEval 1 = 1 :=
  chenEval_empty

/-- Recursive factorization of `chenEval` upon prepending a fresh variable pair `(a, i)`. -/
theorem chenEval_cons (a i : ℕ+) (idx : ChenIdx) (hi : i ∉ idx.entries.map Prod.snd) :
    chenEval (idx.cons a i hi) =
      (algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc
        (chenTailSumPoly ((a, i) :: idx.entries)))⁻¹ ^ (a : ℕ) * chenEval idx := by
  rw [chenEval_def, ChenIdx.cons_entries, chenDenomPoly_cons, map_mul, map_pow, mul_inv, inv_pow,
    ← chenEval_def]

private lemma algebraMap_chenTailSumPoly_zip :
    ∀ (s xs : List ℕ+) (hlen : s.length = xs.length),
      algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc (chenTailSumPoly (List.zip s xs)) =
        ∑ m : Fin s.length, chenVar (xs[m.val]'(hlen ▸ m.isLt))
  | [], [], _ => by simp
  | a :: as, x :: xs, hlen => by
    have hlen' : as.length = xs.length := Nat.succ.inj hlen
    simp only [List.zip_cons_cons, chenTailSumPoly_cons, map_add, List.length_cons]
    rw [Fin.sum_univ_succ, algebraMap_chenTailSumPoly_zip as xs hlen', ← chenVar_eq_algebraMap]
    rfl

/-- Explicit nested tail-sum product formula for `chenEval` on `ChenIdx.ofLists s xs`:
$\binom{s_1, \dots, s_k}{x_{i_1}, \dots, x_{i_k}} =
\prod_{r=0}^{k-1} \left(\sum_{m=r}^{k-1} x_{i_m}\right)^{-s_r}$. -/
theorem chenEval_ofLists (s xs : List ℕ+) (hlen : s.length = xs.length) (hnodup : xs.Nodup) :
    chenEval (ChenIdx.ofLists s xs hlen hnodup) =
      ∏ r : Fin s.length,
        (∑ m ∈ Finset.Ici r, chenVar (xs[m.val]'(hlen ▸ m.isLt)))⁻¹ ^ (s[r] : ℕ) := by
  induction s generalizing xs with
  | nil =>
    cases xs with
    | nil => simp
    | cons _ _ => cases hlen
  | cons a as ih =>
    cases xs with
    | nil => cases hlen
    | cons x xs' =>
      have hlen' : as.length = xs'.length := Nat.succ.inj hlen
      have hnodup' : xs'.Nodup := (List.nodup_cons.mp hnodup).2
      have hx : x ∉ (ChenIdx.ofLists as xs' hlen' hnodup').entries.map Prod.snd := by
        rw [ChenIdx.ofLists_entries, map_snd_zip_of_length_eq as xs' hlen']
        exact (List.nodup_cons.mp hnodup).1
      have hcons : ChenIdx.ofLists (a :: as) (x :: xs') hlen hnodup =
          (ChenIdx.ofLists as xs' hlen' hnodup').cons a x hx := rfl
      rw [hcons, chenEval_cons, ih xs' hlen' hnodup']
      dsimp only [List.length_cons]
      rw [Fin.prod_univ_succ]
      congr 1
      · have hIci0 : (Finset.Ici (0 : Fin (as.length + 1))) = Finset.univ := by
          ext m
          simp
        rw [hIci0]
        have hsum := algebraMap_chenTailSumPoly_zip (a :: as) (x :: xs') hlen
        simp only [List.zip_cons_cons] at hsum
        rw [ChenIdx.ofLists_entries, hsum]
        rfl
      · refine Finset.prod_congr rfl fun j _ ↦ ?_
        congr 2
        refine Finset.sum_nbij Fin.succ (fun m hm ↦ ?_) (fun _ _ _ _ h ↦ Fin.succ_injective _ h)
          (fun m hm ↦ ?_) (fun _ _ ↦ rfl)
        · exact Finset.mem_Ici.mpr (Fin.succ_le_succ_iff.mpr (Finset.mem_Ici.mp hm))
        · cases m using Fin.cases with
          | zero =>
            exact absurd (Finset.mem_Ici.mp hm) (not_le_of_gt (Fin.succ_pos j))
          | succ m' =>
            exact ⟨m', Finset.mem_Ici.mpr
              (Fin.succ_le_succ_iff.mp (Finset.mem_Ici.mp hm)), rfl⟩

private def tailNatSum {k : ℕ} (n : Fin k → ℕ+) (r : Fin k) : ℕ :=
  ∑ m ∈ Finset.Ici r, (n m : ℕ)

private lemma one_le_tailNatSum {k : ℕ} (n : Fin k → ℕ+) (r : Fin k) :
    1 ≤ tailNatSum n r := by
  have hr : (n r : ℕ) ≤ tailNatSum n r :=
    Finset.single_le_sum (f := fun m : Fin k ↦ (n m : ℕ)) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_Ici.mpr le_rfl)
  exact le_trans (n r).pos hr

private lemma ici_eq_insert_of_lt {k : ℕ} (r : Fin k) (h : r.val + 1 < k) :
    Finset.Ici r = insert r (Finset.Ici (⟨r.val + 1, h⟩ : Fin k)) := by
  ext j
  simp only [Finset.mem_Ici, Finset.mem_insert, Fin.le_def, Fin.ext_iff]
  omega

private lemma ici_eq_singleton_of_not_lt {k : ℕ} (r : Fin k) (h : ¬ (r.val + 1 < k)) :
    Finset.Ici r = {r} := by
  ext j
  simp only [Finset.mem_Ici, Finset.mem_singleton, Fin.le_def, Fin.ext_iff]
  have hj := j.isLt
  omega

/-- Canonical bijection between positive integer tuples `n : Fin k → ℕ+` and strictly antitone
natural-number tuples `m : Fin k → ℕ` given by nested tail summation
$m_r + 1 = \sum_{j = r}^{k - 1} n_j$. -/
def chenStrictAntiEquiv (k : ℕ) : (Fin k → ℕ+) ≃ {m : Fin k → ℕ // StrictAnti m} where
  toFun n :=
    ⟨fun r ↦ (∑ m ∈ Finset.Ici r, (n m : ℕ)) - 1, fun r₁ r₂ hr ↦ by
      have hsub : Finset.Ici r₂ ⊆ Finset.Ici r₁ :=
        fun j hj ↦ Finset.mem_Ici.mpr (le_trans hr.le (Finset.mem_Ici.mp hj))
      have hr₁ : r₁ ∉ Finset.Ici r₂ := fun hmem ↦ not_le_of_gt hr (Finset.mem_Ici.mp hmem)
      have hlt : tailNatSum n r₂ < tailNatSum n r₁ :=
        Finset.sum_lt_sum_of_subset hsub (Finset.mem_Ici.mpr le_rfl) hr₁ (n r₁).pos
          (fun _ _ _ ↦ Nat.zero_le _)
      have h1 := one_le_tailNatSum n r₂
      dsimp only [tailNatSum] at hlt h1 ⊢
      omega⟩
  invFun m := fun r ↦
    if h : r.val + 1 < k then
      ⟨m.1 r - m.1 ⟨r.val + 1, h⟩, by
        have hlt : m.1 ⟨r.val + 1, h⟩ < m.1 r := m.2 (Nat.lt_succ_self r.val)
        omega⟩
    else
      ⟨m.1 r + 1, Nat.succ_pos _⟩
  left_inv n := by
    ext r
    apply PNat.eq
    by_cases h : r.val + 1 < k
    · simp only [h, ↓reduceDIte, PNat.mk_coe]
      have hnotmem : r ∉ Finset.Ici (⟨r.val + 1, h⟩ : Fin k) := by
        simp [Fin.le_def]
      have hstep : tailNatSum n r = (n r : ℕ) + tailNatSum n ⟨r.val + 1, h⟩ := by
        rw [tailNatSum, ici_eq_insert_of_lt r h, Finset.sum_insert hnotmem]
        rfl
      have h1 := one_le_tailNatSum n ⟨r.val + 1, h⟩
      dsimp only [tailNatSum] at hstep h1 ⊢
      omega
    · simp only [h, ↓reduceDIte, PNat.mk_coe]
      have hlast : tailNatSum n r = (n r : ℕ) := by
        rw [tailNatSum, ici_eq_singleton_of_not_lt r h, Finset.sum_singleton]
      have h1 := (n r).pos
      dsimp only [tailNatSum] at hlast ⊢
      omega
  right_inv m := by
    ext r
    suffices hsum : ∀ (d : ℕ) (q : Fin k), k - q.val = d →
        (∑ j ∈ Finset.Ici q,
          (if h : j.val + 1 < k then m.1 j - m.1 ⟨j.val + 1, h⟩ else m.1 j + 1)) =
          m.1 q + 1 by
      dsimp only
      have hcongr :
          (∑ j ∈ Finset.Ici r,
            ((if h : j.val + 1 < k then
                ⟨m.1 j - m.1 ⟨j.val + 1, h⟩,
                  Nat.sub_pos_of_lt (m.2 (Nat.lt_succ_self j.val))⟩
              else ⟨m.1 j + 1, Nat.succ_pos _⟩ : ℕ+) : ℕ)) =
          ∑ j ∈ Finset.Ici r,
            (if h : j.val + 1 < k then m.1 j - m.1 ⟨j.val + 1, h⟩ else m.1 j + 1) :=
        Finset.sum_congr rfl fun j _ ↦ by
          by_cases hj : j.val + 1 < k <;> simp [hj]
      rw [hcongr, hsum (k - r.val) r rfl]
      omega
    intro d
    induction d with
    | zero =>
      intro q hq
      exfalso
      have := q.isLt
      omega
    | succ d ih =>
      intro q hq
      by_cases h : q.val + 1 < k
      · have hnotmem : q ∉ Finset.Ici (⟨q.val + 1, h⟩ : Fin k) := by
          simp [Fin.le_def]
        rw [ici_eq_insert_of_lt q h, Finset.sum_insert hnotmem,
          ih ⟨q.val + 1, h⟩ (by dsimp only; omega)]
        simp only [h, ↓reduceDIte]
        have hlt : m.1 ⟨q.val + 1, h⟩ < m.1 q := m.2 (Nat.lt_succ_self q.val)
        omega
      · rw [ici_eq_singleton_of_not_lt q h, Finset.sum_singleton]
        simp only [h, ↓reduceDIte]

@[simp]
theorem chenStrictAntiEquiv_apply_add_one {k : ℕ} (n : Fin k → ℕ+) (r : Fin k) :
    ((chenStrictAntiEquiv k n).1 r : ℝ) + 1 = ∑ m ∈ Finset.Ici r, ((n m : ℕ) : ℝ) := by
  have h1 : 1 ≤ tailNatSum n r := one_le_tailNatSum n r
  have hnat : (chenStrictAntiEquiv k n).1 r + 1 = tailNatSum n r := by
    change (∑ m ∈ Finset.Ici r, (n m : ℕ)) - 1 + 1 = tailNatSum n r
    dsimp only [tailNatSum] at h1 ⊢
    omega
  exact_mod_cast hnat

/-- Unconditional series identity equating the Chen fraction summation over `n : Fin s.length → ℕ+`
with `MultipleZeta.multipleZeta (s.map PNat.val)`. -/
theorem chenSeries_eq_multipleZeta (s : List ℕ+) :
    (∑' n : Fin s.length → ℕ+,
      ∏ r : Fin s.length, 1 / ((∑ m ∈ Finset.Ici r, ((n m : ℕ) : ℝ)) ^ (s[r] : ℕ))) =
    MultipleZeta.multipleZeta (s.map PNat.val) := by
  rw [MultipleZeta.multipleZeta_def]
  let eFin : Fin s.length ≃ Fin (s.map PNat.val).length := finCongr (List.length_map _).symm
  let eSeq : {m : Fin s.length → ℕ // StrictAnti m} ≃
      {m : Fin (s.map PNat.val).length → ℕ // StrictAnti m} :=
    { toFun := fun m ↦ ⟨fun i ↦ m.1 (eFin.symm i), fun i j hij ↦ m.2 (by simpa [eFin] using hij)⟩
      invFun := fun m ↦ ⟨fun i ↦ m.1 (eFin i), fun i j hij ↦ m.2 (by simpa [eFin] using hij)⟩
      left_inv := fun m ↦ Subtype.ext (funext fun i ↦ by simp [eFin])
      right_inv := fun m ↦ Subtype.ext (funext fun i ↦ by simp [eFin]) }
  rw [← ((chenStrictAntiEquiv s.length).trans eSeq).tsum_eq]
  refine tsum_congr fun n ↦ ?_
  rw [← eFin.prod_comp]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hget : (s.map PNat.val)[eFin r] = (s[r] : ℕ) := by
    simp [eFin]
  have hval : (((chenStrictAntiEquiv s.length).trans eSeq) n).1 (eFin r) =
      (chenStrictAntiEquiv s.length n).1 r := by
    simp [eSeq, eFin]
  rw [hget, hval, chenStrictAntiEquiv_apply_add_one]

/-- When $s = a :: \mathrm{as}$ has leading exponent $a \ge 2$, the nested Chen fraction series over
`Fin s.length → ℕ+` is unconditionally summable in $\mathbb{R}$. -/
theorem summable_chenSeries {a : ℕ+} (as : List ℕ+) (ha : 2 ≤ a.val) :
    Summable (fun n : Fin (a :: as).length → ℕ+ ↦
      ∏ r : Fin (a :: as).length,
        1 / ((∑ m ∈ Finset.Ici r, ((n m : ℕ) : ℝ)) ^ ((a :: as)[r] : ℕ))) := by
  let maj : {m : Fin (as.length + 1) → ℕ // Antitone m} → ℝ :=
    fun m ↦ (1 / ((m.1 0 + 1 : ℝ) ^ 2)) * ∏ i : Fin as.length, (1 / (m.1 i.succ + 1 : ℝ))
  have hmaj : Summable maj := by
    rw [← (MultipleZeta.antitoneSuccEquiv as.length).symm.summable_iff]
    refine (summable_sigma_of_nonneg
        (fun z ↦ by dsimp only [Function.comp_apply, maj]; positivity)).mpr
      ⟨fun _ ↦ (hasSum_fintype _).summable, ?_⟩
    have hsum : (fun x : ℕ ↦ ∑' y : MultipleZeta.BoundedAntitone as.length x,
        (maj ∘ (MultipleZeta.antitoneSuccEquiv as.length).symm) ⟨x, y⟩) =
        fun x : ℕ ↦ MultipleZeta.boundedAntitoneSum x as.length / ((x + 1 : ℝ) ^ 1) := by
      ext x
      rw [tsum_fintype, pow_one, MultipleZeta.boundedAntitoneSum_def]
      simp only [Function.comp_apply, maj, MultipleZeta.antitoneSuccEquiv_symm_apply_zero,
        MultipleZeta.antitoneSuccEquiv_symm_apply_succ]
      rw [Finset.mul_sum, Finset.sum_div]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [sq, ← div_div, div_mul_eq_mul_div]
    rw [hsum]
    exact MultipleZeta.summable_boundedAntitoneSum_div_pow le_rfl as.length
  have hanti : Summable (fun m : {m : Fin (as.length + 1) → ℕ // StrictAnti m} ↦
      ∏ r : Fin (a :: as).length, 1 / ((m.1 r + 1 : ℝ) ^ ((a :: as)[r] : ℕ))) := by
    have hinj : Function.Injective
        (fun m : {m : Fin (as.length + 1) → ℕ // StrictAnti m} ↦
          (⟨m.1, m.2.antitone⟩ : {m : Fin (as.length + 1) → ℕ // Antitone m})) :=
      fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)
    refine Summable.of_nonneg_of_le (fun _ ↦ Finset.prod_nonneg fun _ _ ↦ by positivity)
      (fun m ↦ ?_) (hmaj.comp_injective hinj)
    dsimp only [Function.comp_apply, maj, List.length_cons]
    rw [Fin.prod_univ_succ]
    refine mul_le_mul ?_ ?_ (Finset.prod_nonneg fun _ _ ↦ by positivity) (by positivity)
    · have h0 : (1 : ℝ) ≤ m.1 0 + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (m.1 0)]
      exact one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ h0 ha)
    · gcongr with i
      have hi : (1 : ℝ) ≤ m.1 i.succ + 1 := by linarith [Nat.cast_nonneg (α := ℝ) (m.1 i.succ)]
      have hexp : ((a :: as)[i.succ] : ℕ) = (as[i] : ℕ) := by simp
      rw [hexp]
      simpa only [pow_one] using pow_le_pow_right₀ hi (as[i]).pos
  rw [← (chenStrictAntiEquiv (a :: as).length).symm.summable_iff]
  refine hanti.congr fun m ↦ ?_
  dsimp only [Function.comp_apply]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  have hr := chenStrictAntiEquiv_apply_add_one ((chenStrictAntiEquiv (a :: as).length).symm m) r
  rw [Equiv.apply_symm_apply] at hr
  rw [hr]

/-! ### Part 2: Linear Independence of Chen Fractions and the Space $\mathbb{Q} F^{\mathrm{Ch}}$ -/

private def lastExp (m : ℕ+) : List (ℕ+ × ℕ+) → ℕ
  | [] => 0
  | [(q, j)] => if j = m then q.val else 0
  | _ :: b :: rest => lastExp m (b :: rest)

private noncomputable def strippedDenom (m : ℕ+) : List (ℕ+ × ℕ+) → MvPolynomial ℕ+ ℚ
  | [] => 1
  | [(q, j)] => if j = m then 1 else MvPolynomial.X j ^ (q : ℕ)
  | (s, i) :: b :: rest =>
      chenTailSumPoly ((s, i) :: b :: rest) ^ (s : ℕ) * strippedDenom m (b :: rest)

private lemma chenDenomPoly_eq_X_pow_mul_strippedDenom (m : ℕ+) :
    ∀ l : List (ℕ+ × ℕ+),
      chenDenomPoly l = MvPolynomial.X m ^ lastExp m l * strippedDenom m l
  | [] => by simp [lastExp, strippedDenom]
  | [(q, j)] => by
    simp only [chenDenomPoly_cons, chenDenomPoly_nil, mul_one, chenTailSumPoly_cons,
      chenTailSumPoly_nil, add_zero, lastExp, strippedDenom]
    split_ifs with h
    · subst h
      simp
    · simp
  | (s, i) :: b :: rest => by
    rw [chenDenomPoly_cons, chenDenomPoly_eq_X_pow_mul_strippedDenom m (b :: rest)]
    dsimp only [lastExp, strippedDenom]
    ring

private noncomputable def killVar (m : ℕ+) : MvPolynomial ℕ+ ℚ →ₐ[ℚ] MvPolynomial ℕ+ ℚ :=
  MvPolynomial.aeval (fun j : ℕ+ ↦ if j = m then 0 else MvPolynomial.X j)

private lemma killVar_X_self (m : ℕ+) : killVar m (MvPolynomial.X m) = 0 := by
  simp [killVar]

private lemma killVar_X_of_ne {m j : ℕ+} (h : j ≠ m) :
    killVar m (MvPolynomial.X j) = MvPolynomial.X j := by
  simp [killVar, h]

private lemma killVar_chenTailSumPoly_of_not_mem (m : ℕ+) :
    ∀ (u : List (ℕ+ × ℕ+)), m ∉ u.map Prod.snd → killVar m (chenTailSumPoly u) = chenTailSumPoly u
  | [], _ => by simp
  | (s, i) :: u, hm => by
    simp only [List.map_cons, List.mem_cons, not_or] at hm
    rw [chenTailSumPoly_cons, map_add, killVar_X_of_ne (Ne.symm hm.1),
      killVar_chenTailSumPoly_of_not_mem m u hm.2]

private lemma lastExp_append_singleton (m : ℕ+) :
    ∀ (u : List (ℕ+ × ℕ+)) (q j : ℕ+),
      lastExp m (u ++ [(q, j)]) = if j = m then q.val else 0
  | [], _, _ => rfl
  | [_], q, j => lastExp_append_singleton m [] q j
  | _ :: b :: u, q, j => lastExp_append_singleton m (b :: u) q j

private lemma strippedDenom_append_singleton_self (m : ℕ+) :
    ∀ (u : List (ℕ+ × ℕ+)) (q : ℕ+),
      m ∉ u.map Prod.snd → killVar m (strippedDenom m (u ++ [(q, m)])) = chenDenomPoly u
  | [], _, _ => by simp [strippedDenom]
  | [(s, i)], _, hm => by
    simp only [List.singleton_append, strippedDenom, ↓reduceIte, map_pow,
      chenTailSumPoly_cons, chenTailSumPoly_nil, add_zero, map_add, killVar_X_self,
      chenDenomPoly_cons, chenDenomPoly_nil, mul_one]
    simp only [List.map_singleton, List.mem_singleton] at hm
    rw [killVar_X_of_ne (Ne.symm hm)]
  | (s, i) :: b :: u, q, hm => by
    have hm' : m ∉ (b :: u).map Prod.snd := fun h ↦ hm (List.mem_cons_of_mem _ h)
    have hstep : strippedDenom m (((s, i) :: b :: u) ++ [(q, m)]) =
        chenTailSumPoly (((s, i) :: b :: u) ++ [(q, m)]) ^ (s : ℕ) *
          strippedDenom m ((b :: u) ++ [(q, m)]) := rfl
    have hqm : killVar m (chenTailSumPoly [(q, m)]) = 0 := by
      simp [chenTailSumPoly, killVar_X_self]
    rw [hstep, map_mul, map_pow, chenTailSumPoly_append, map_add,
      killVar_chenTailSumPoly_of_not_mem m ((s, i) :: b :: u) hm, hqm, add_zero,
      strippedDenom_append_singleton_self m (b :: u) q hm']
    rfl

private lemma aeval_one_killVar_chenTailSumPoly_nonneg (m : ℕ+) :
    ∀ l : List (ℕ+ × ℕ+),
      0 ≤ MvPolynomial.aeval (fun _ : ℕ+ ↦ (1 : ℚ)) (killVar m (chenTailSumPoly l))
  | [] => by simp
  | (s, j) :: rest => by
    rw [chenTailSumPoly_cons, map_add, map_add]
    refine add_nonneg ?_ (aeval_one_killVar_chenTailSumPoly_nonneg m rest)
    by_cases h : j = m
    · subst h
      simp [killVar_X_self]
    · simp [killVar_X_of_ne h]

private lemma killVar_chenTailSumPoly_ne_zero_of_mem {m : ℕ+} {l : List (ℕ+ × ℕ+)} {q j : ℕ+}
    (hmem : (q, j) ∈ l) (hj : j ≠ m) :
    killVar m (chenTailSumPoly l) ≠ 0 := by
  have hpos : 1 ≤ MvPolynomial.aeval (fun _ : ℕ+ ↦ (1 : ℚ)) (killVar m (chenTailSumPoly l)) := by
    induction l with
    | nil => cases hmem
    | cons p rest ih =>
      rw [chenTailSumPoly_cons, map_add, map_add]
      rcases List.mem_cons.mp hmem with rfl | hrest
      · have h1 : MvPolynomial.aeval (fun _ : ℕ+ ↦ (1 : ℚ)) (killVar m (MvPolynomial.X j)) = 1 := by
          simp [killVar_X_of_ne hj]
        linarith [aeval_one_killVar_chenTailSumPoly_nonneg m rest]
      · have hnonneg :
            0 ≤ MvPolynomial.aeval (fun _ : ℕ+ ↦ (1 : ℚ)) (killVar m (MvPolynomial.X p.2)) := by
          by_cases hp : p.2 = m
          · subst hp; simp [killVar_X_self]
          · simp [killVar_X_of_ne hp]
        linarith [ih hrest]
  intro h0
  rw [h0, map_zero] at hpos
  linarith

private lemma killVar_strippedDenom_ne_zero_of_lastExp_eq_zero (m : ℕ+) :
    ∀ l : List (ℕ+ × ℕ+), lastExp m l = 0 → killVar m (strippedDenom m l) ≠ 0
  | [], _ => by simp [strippedDenom]
  | [(q, j)], h0 => by
    have hj : j ≠ m := by
      intro hjm
      subst hjm
      simp [lastExp] at h0
    simp only [strippedDenom, hj, ↓reduceIte, map_pow, killVar_X_of_ne hj]
    exact pow_ne_zero _ (MvPolynomial.X_ne_zero j)
  | (s, i) :: b :: rest, h0 => by
    have h0' : lastExp m (b :: rest) = 0 := h0
    have hne : b :: rest ≠ [] := List.cons_ne_nil _ _
    let lastPair := (b :: rest).getLast hne
    have hsplit : b :: rest = (b :: rest).dropLast ++ [lastPair] :=
      (List.dropLast_append_getLast hne).symm
    have hj : lastPair.2 ≠ m := by
      intro hjm
      have hexp := lastExp_append_singleton m (b :: rest).dropLast lastPair.1 lastPair.2
      rw [← hsplit, h0'] at hexp
      simp only [hjm, ↓reduceIte] at hexp
      exact lastPair.1.ne_zero hexp.symm
    have hmem : lastPair ∈ (s, i) :: b :: rest :=
      List.mem_cons_of_mem _ (List.getLast_mem hne)
    dsimp only [strippedDenom]
    rw [map_mul, map_pow]
    exact mul_ne_zero
      (pow_ne_zero _ (killVar_chenTailSumPoly_ne_zero_of_mem hmem hj))
      (killVar_strippedDenom_ne_zero_of_lastExp_eq_zero m (b :: rest) h0')

private def dropLastChenIdx (idx : ChenIdx) : ChenIdx where
  entries := idx.entries.dropLast
  nodup_vars := (idx.entries.dropLast_sublist.map Prod.snd).nodup idx.nodup_vars

private def mkPNat (p : ℕ) (hp : 0 < p) : ℕ+ := ⟨p, hp⟩

private lemma entries_eq_dropLast_append_of_pos_lastExp {m : ℕ+} {idx : ChenIdx} {p : ℕ}
    (hp : 0 < p) (hexp : lastExp m idx.entries = p) :
    idx.entries = (dropLastChenIdx idx).entries ++ [(mkPNat p hp, m)] ∧
      m ∉ (dropLastChenIdx idx).entries.map Prod.snd := by
  have hne : idx.entries ≠ [] := by
    intro hnil
    rw [hnil] at hexp
    exact hp.ne' hexp.symm
  let lp := idx.entries.getLast hne
  have hsplit : idx.entries = idx.entries.dropLast ++ [lp] :=
    (List.dropLast_append_getLast hne).symm
  have hlp : lastExp m idx.entries = if lp.2 = m then lp.1.val else 0 := by
    conv_lhs => rw [hsplit]
    exact lastExp_append_singleton m idx.entries.dropLast lp.1 lp.2
  rw [hexp] at hlp
  have hm : lp.2 = m := by
    by_contra hne_m
    simp only [hne_m, ↓reduceIte] at hlp
    exact hp.ne' hlp
  simp only [hm, ↓reduceIte] at hlp
  have hpair : lp = (mkPNat p hp, m) := by
    ext
    · exact PNat.eq hlp.symm
    · exact hm
  rw [hpair] at hsplit
  have hnodup := idx.nodup_vars
  rw [hsplit, List.map_append, List.map_singleton, List.nodup_append] at hnodup
  exact ⟨hsplit, fun hmem ↦ hnodup.2.2 m hmem m (List.mem_singleton.mpr rfl) rfl⟩

private lemma killVar_strippedDenom_ne_zero (m : ℕ+) (idx : ChenIdx) :
    killVar m (strippedDenom m idx.entries) ≠ 0 := by
  by_cases h0 : lastExp m idx.entries = 0
  · exact killVar_strippedDenom_ne_zero_of_lastExp_eq_zero m idx.entries h0
  · obtain ⟨hsplit, hnotmem⟩ :=
      entries_eq_dropLast_append_of_pos_lastExp (Nat.pos_of_ne_zero h0) rfl
    rw [hsplit, strippedDenom_append_singleton_self m _ _ hnotmem]
    exact chenDenomPoly_ne_zero _

/-- The family of Chen fractions `chenEval : ChenIdx → ChenRatFunc` is linearly independent over
$\mathbb{Q}$. -/
theorem linearIndependent_chenEval : LinearIndependent ℚ chenEval := by
  classical
  rw [linearIndependent_iff']
  suffices hmain : ∀ (N : ℕ) (S : Finset ChenIdx) (c : ChenIdx → ℚ),
      (∑ idx ∈ S, idx.entries.length) = N →
      (∑ idx ∈ S, c idx • chenEval idx) = 0 →
      ∀ idx ∈ S, c idx = 0 by
    intro S c hsum idx hidx
    exact hmain _ S c rfl hsum idx hidx
  intro N
  induction N using Nat.strong_induction_on with
  | ind N ih =>
    intro S c hN hsum idx_goal hidx_goal
    by_contra hne_goal
    let S' : Finset ChenIdx := S.filter fun idx ↦ c idx ≠ 0
    have hmemS' : idx_goal ∈ S' := Finset.mem_filter.mpr ⟨hidx_goal, hne_goal⟩
    have hsum' : (∑ idx ∈ S', c idx • chenEval idx) = 0 := by
      rw [← hsum]
      refine (Finset.sum_subset (Finset.filter_subset _ S) fun idx hS hnot ↦ ?_)
      have hc0 : c idx = 0 := by
        simpa [S', hS] using hnot
      simp [hc0]
    have hlen_le : (∑ idx ∈ S', idx.entries.length) ≤ N := by
      rw [← hN]
      exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ S)
    by_cases hall_nil : ∀ idx ∈ S', idx.entries = []
    · have hgoal_eq : idx_goal = ChenIdx.empty := ChenIdx.ext (hall_nil idx_goal hmemS')
      have hS'_eq : S' = {ChenIdx.empty} := by
        ext idx
        simp only [Finset.mem_singleton]
        exact ⟨fun h ↦ ChenIdx.ext (hall_nil idx h), fun h ↦ h ▸ hgoal_eq ▸ hmemS'⟩
      rw [hS'_eq, Finset.sum_singleton, chenEval_empty, Algebra.smul_def, mul_one] at hsum'
      have hc0 : c ChenIdx.empty = 0 :=
        (map_eq_zero_iff _ (algebraMap ℚ ChenRatFunc).injective).mp hsum'
      have hempty_mem : ChenIdx.empty ∈ S' := hS'_eq ▸ Finset.mem_singleton_self _
      exact (Finset.mem_filter.mp hempty_mem).2 hc0
    · push Not at hall_nil
      rcases hall_nil with ⟨idx₀, hidx₀, hne₀⟩
      let m : ℕ+ := (idx₀.entries.getLast hne₀).2
      have hexp₀ : 0 < lastExp m idx₀.entries := by
        let lp := idx₀.entries.getLast hne₀
        have hsp : idx₀.entries = idx₀.entries.dropLast ++ [lp] :=
          (List.dropLast_append_getLast hne₀).symm
        rw [hsp, lastExp_append_singleton]
        dsimp only [lp, m]
        simp only [↓reduceIte]
        exact lp.1.pos
      let p : ℕ := S'.sup fun idx ↦ lastExp m idx.entries
      have hp : 0 < p :=
        lt_of_lt_of_le hexp₀ (Finset.le_sup (f := fun idx ↦ lastExp m idx.entries) hidx₀)
      let D : MvPolynomial ℕ+ ℚ := ∏ idx' ∈ S', strippedDenom m idx'.entries
      have hclear : ∀ idx ∈ S',
          algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc (MvPolynomial.X m ^ p * D) * chenEval idx =
            algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc
              (MvPolynomial.X m ^ (p - lastExp m idx.entries) *
                ∏ idx' ∈ S'.erase idx, strippedDenom m idx'.entries) := by
        intro idx hidx
        have hle : lastExp m idx.entries ≤ p :=
          Finset.le_sup (f := fun idx ↦ lastExp m idx.entries) hidx
        have hD : D = strippedDenom m idx.entries *
            ∏ idx' ∈ S'.erase idx, strippedDenom m idx'.entries :=
          (Finset.mul_prod_erase S' (fun idx' ↦ strippedDenom m idx'.entries) hidx).symm
        have hpoly : MvPolynomial.X m ^ p * D =
            chenDenomPoly idx.entries *
              (MvPolynomial.X m ^ (p - lastExp m idx.entries) *
                ∏ idx' ∈ S'.erase idx, strippedDenom m idx'.entries) := by
          rw [chenDenomPoly_eq_X_pow_mul_strippedDenom m idx.entries, hD]
          have hpow : (MvPolynomial.X m : MvPolynomial ℕ+ ℚ) ^ p =
              MvPolynomial.X m ^ lastExp m idx.entries *
                MvPolynomial.X m ^ (p - lastExp m idx.entries) := by
            rw [← pow_add, Nat.add_sub_cancel' hle]
          rw [hpow]
          ring
        have hden_ne :
            algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc (chenDenomPoly idx.entries) ≠ 0 :=
          (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial ℕ+ ℚ) ChenRatFunc)).mpr
            (chenDenomPoly_ne_zero idx.entries)
        rw [hpoly, map_mul, chenEval_def, mul_comm (algebraMap _ _ (chenDenomPoly idx.entries)),
          mul_assoc, mul_inv_cancel₀ hden_ne, mul_one]
      have hpoly_zero :
          (∑ idx ∈ S', c idx •
            (MvPolynomial.X m ^ (p - lastExp m idx.entries) *
              ∏ idx' ∈ S'.erase idx, strippedDenom m idx'.entries)) = 0 := by
        apply IsFractionRing.injective (MvPolynomial ℕ+ ℚ) ChenRatFunc
        rw [map_zero, map_sum]
        have hlhs :
            algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc (MvPolynomial.X m ^ p * D) *
              (∑ idx ∈ S', c idx • chenEval idx) = 0 := by
          rw [hsum', mul_zero]
        rw [Finset.mul_sum] at hlhs
        rw [← hlhs]
        refine Finset.sum_congr rfl fun idx hidx ↦ ?_
        rw [Algebra.smul_def, Algebra.smul_def, map_mul,
          ← IsScalarTower.algebraMap_apply ℚ (MvPolynomial ℕ+ ℚ) ChenRatFunc,
          ← hclear idx hidx]
        ring
      let S_top : Finset ChenIdx := S'.filter fun idx ↦ lastExp m idx.entries = p
      have hkill := congrArg (killVar m) hpoly_zero
      rw [map_zero, map_sum] at hkill
      have hkill_top :
          (∑ idx ∈ S_top, c idx •
            (∏ idx' ∈ S'.erase idx, killVar m (strippedDenom m idx'.entries))) = 0 := by
        have hcongr :
            (∑ idx ∈ S_top, c idx •
              (∏ idx' ∈ S'.erase idx, killVar m (strippedDenom m idx'.entries))) =
            ∑ idx ∈ S_top, killVar m (c idx •
              (MvPolynomial.X m ^ (p - lastExp m idx.entries) *
                ∏ idx' ∈ S'.erase idx, strippedDenom m idx'.entries)) := by
          refine Finset.sum_congr rfl fun idx htop ↦ ?_
          have hexp_p : lastExp m idx.entries = p := (Finset.mem_filter.mp htop).2
          rw [hexp_p, Nat.sub_self, pow_zero, one_mul, AlgHom.map_smul_of_tower, map_prod]
        rw [hcongr, ← hkill]
        refine Finset.sum_subset (Finset.filter_subset _ S') fun idx hS' hnot ↦ ?_
        have hle : lastExp m idx.entries ≤ p :=
          Finset.le_sup (f := fun idx ↦ lastExp m idx.entries) hS'
        have hne_p : lastExp m idx.entries ≠ p := by
          simpa [S_top, hS'] using hnot
        have hpos_sub : 0 < p - lastExp m idx.entries := by omega
        rw [AlgHom.map_smul_of_tower, map_mul, map_pow, killVar_X_self, zero_pow hpos_sub.ne',
          zero_mul, smul_zero]
      let K : ChenRatFunc :=
        ∏ idx' ∈ S',
          algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc (killVar m (strippedDenom m idx'.entries))
      have hfactor_ne : ∀ idx' ∈ S',
          algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc (killVar m (strippedDenom m idx'.entries)) ≠
            0 := fun idx' _ ↦
        (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial ℕ+ ℚ) ChenRatFunc)).mpr
          (killVar_strippedDenom_ne_zero m idx')
      have hdiv_zero : (∑ idx ∈ S_top, c idx • chenEval (dropLastChenIdx idx)) = 0 := by
        have hmap := congrArg (algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc) hkill_top
        rw [map_zero, map_sum] at hmap
        have hmulK : K⁻¹ * (∑ idx ∈ S_top,
            algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc
              (c idx • ∏ idx' ∈ S'.erase idx, killVar m (strippedDenom m idx'.entries))) = 0 := by
          rw [hmap, mul_zero]
        rw [Finset.mul_sum] at hmulK
        rw [← hmulK]
        refine Finset.sum_congr rfl fun idx htop ↦ ?_
        have hidxS' : idx ∈ S' := (Finset.mem_filter.mp htop).1
        have hexp_p : lastExp m idx.entries = p := (Finset.mem_filter.mp htop).2
        obtain ⟨hsplit, hnotmem⟩ := entries_eq_dropLast_append_of_pos_lastExp hp hexp_p
        have hstripped : killVar m (strippedDenom m idx.entries) =
            chenDenomPoly (dropLastChenIdx idx).entries := by
          rw [hsplit, strippedDenom_append_singleton_self m _ _ hnotmem]
        have hK_split : K =
            algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc (killVar m (strippedDenom m idx.entries)) *
              ∏ idx' ∈ S'.erase idx,
                algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc
                  (killVar m (strippedDenom m idx'.entries)) :=
          (Finset.mul_prod_erase S' _ hidxS').symm
        have hprod_ne :
            (∏ idx' ∈ S'.erase idx,
              algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc
                (killVar m (strippedDenom m idx'.entries))) ≠ 0 :=
          Finset.prod_ne_zero_iff.mpr fun idx' h' ↦ hfactor_ne idx' (Finset.mem_of_mem_erase h')
        rw [Algebra.smul_def, Algebra.smul_def, map_mul, map_prod,
          ← IsScalarTower.algebraMap_apply ℚ (MvPolynomial ℕ+ ℚ) ChenRatFunc,
          hK_split, mul_inv, hstripped, ← chenEval_def]
        set a := algebraMap ℚ ChenRatFunc (c idx)
        set b := chenEval (dropLastChenIdx idx)
        set q := ∏ idx' ∈ S'.erase idx,
          algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc (killVar m (strippedDenom m idx'.entries))
        calc
          a * b = a * b * (q⁻¹ * q) := by rw [inv_mul_cancel₀ hprod_ne, mul_one]
          _ = b * q⁻¹ * (a * q) := by ring
      have hinj_top : Set.InjOn dropLastChenIdx S_top := by
        intro idx₁ h₁ idx₂ h₂ heq
        obtain ⟨hsp₁, _⟩ := entries_eq_dropLast_append_of_pos_lastExp hp (Finset.mem_filter.mp h₁).2
        obtain ⟨hsp₂, _⟩ := entries_eq_dropLast_append_of_pos_lastExp hp (Finset.mem_filter.mp h₂).2
        apply ChenIdx.ext
        rw [hsp₁, hsp₂, heq]
      obtain ⟨idx_max, hidx_max, hmax_eq⟩ :=
        Finset.exists_mem_eq_sup S' ⟨idx₀, hidx₀⟩ fun idx ↦ lastExp m idx.entries
      have htop_mem : idx_max ∈ S_top := Finset.mem_filter.mpr ⟨hidx_max, hmax_eq.symm⟩
      let T : Finset ChenIdx := S_top.image dropLastChenIdx
      let cT : ChenIdx → ℚ := fun d ↦
        if hd : ∃ idx ∈ S_top, dropLastChenIdx idx = d then c hd.choose else 0
      have hcT : ∀ idx ∈ S_top, cT (dropLastChenIdx idx) = c idx := by
        intro idx hidx
        have hex : ∃ u ∈ S_top, dropLastChenIdx u = dropLastChenIdx idx := ⟨idx, hidx, rfl⟩
        dsimp only [cT]
        simp only [hex, ↓reduceDIte]
        exact congrArg c (hinj_top hex.choose_spec.1 hidx hex.choose_spec.2)
      have hsumT : (∑ d ∈ T, cT d • chenEval d) = 0 := by
        rw [Finset.sum_image hinj_top]
        rw [← hdiv_zero]
        exact Finset.sum_congr rfl fun idx hidx ↦ by rw [hcT idx hidx]
      have hlenT : (∑ d ∈ T, d.entries.length) < N := by
        rw [Finset.sum_image hinj_top]
        have hlt_max : (dropLastChenIdx idx_max).entries.length < idx_max.entries.length := by
          obtain ⟨hsp, _⟩ := entries_eq_dropLast_append_of_pos_lastExp hp hmax_eq.symm
          have hne_max : idx_max.entries ≠ [] := by
            intro hnil; rw [hnil] at hsp; simp at hsp
          dsimp only [dropLastChenIdx]
          rw [List.length_dropLast]
          exact Nat.sub_lt (List.length_pos_iff.mpr hne_max) Nat.one_pos
        have hlt_top : (∑ idx ∈ S_top, (dropLastChenIdx idx).entries.length) <
            ∑ idx ∈ S_top, idx.entries.length :=
          Finset.sum_lt_sum (fun idx _ ↦ by simp [dropLastChenIdx]) ⟨idx_max, htop_mem, hlt_max⟩
        exact lt_of_lt_of_le hlt_top
          (le_trans (Finset.sum_le_sum_of_subset (Finset.filter_subset _ S')) hlen_le)
      have hc0 := ih _ hlenT T cT rfl hsumT (dropLastChenIdx idx_max)
        (Finset.mem_image_of_mem _ htop_mem)
      rw [hcT idx_max htop_mem] at hc0
      exact (Finset.mem_filter.mp hidx_max).2 hc0

/-- The $\mathbb{Q}$-vector space $\mathbb{Q} F^{\mathrm{Ch}} \subseteq \mathrm{ChenRatFunc}$
spanned by all Chen fractions (including $1$). -/
noncomputable def ChenFractionSpace : Submodule ℚ ChenRatFunc :=
  LinearMap.range (Finsupp.linearCombination ℚ chenEval)

theorem chenFractionSpace_eq_span :
    ChenFractionSpace = Submodule.span ℚ (Set.range chenEval) :=
  Finsupp.range_linearCombination ℚ

/-- Canonical $\mathbb{Q}$-linear basis $F^{\mathrm{Ch}}$ of `ChenFractionSpace` indexed by
`ChenIdx`. -/
noncomputable def chenBasis : Module.Basis ChenIdx ℚ ChenFractionSpace :=
  Module.Basis.span linearIndependent_chenEval |>.map
    (LinearEquiv.ofEq _ _ chenFractionSpace_eq_span.symm)

/-- The basis Chen fraction $\binom{s_1, \dots, s_k}{x_{i_1}, \dots, x_{i_k}} \in
\mathbb{Q} F^{\mathrm{Ch}}$ viewed inside `ChenFractionSpace`. -/
noncomputable def chenFrac (idx : ChenIdx) : ChenFractionSpace :=
  chenBasis idx

@[simp, grind =]
theorem coe_chenFrac (idx : ChenIdx) : (chenFrac idx : ChenRatFunc) = chenEval idx := by
  simp [chenFrac, chenBasis, Module.Basis.span_apply]

theorem chenEval_mem_chenFractionSpace (idx : ChenIdx) :
    chenEval idx ∈ ChenFractionSpace :=
  coe_chenFrac idx ▸ (chenFrac idx).2

/-- Unit element $1 \in \mathbb{Q} F^{\mathrm{Ch}}$ given by the empty Chen fraction. -/
noncomputable instance instOneChenFractionSpace : One ChenFractionSpace :=
  ⟨chenFrac ChenIdx.empty⟩

@[simp]
theorem one_eq_chenFrac_empty : (1 : ChenFractionSpace) = chenFrac ChenIdx.empty :=
  rfl

theorem coe_one_chenFractionSpace : ((1 : ChenFractionSpace) : ChenRatFunc) = 1 := by
  rw [one_eq_chenFrac_empty, coe_chenFrac, chenEval_empty]

/-- Depth-one multiplication identity for distinct variables $i \ne j$:
$\binom{1}{x_i} \cdot \binom{1}{x_j} = \binom{1, 1}{x_j, x_i} + \binom{1, 1}{x_i, x_j}$. -/
theorem chenEval_singleton_mul_singleton {i j : ℕ+} (hij : i ≠ j) :
    chenEval (ChenIdx.ofLists [1] [i] rfl (List.nodup_singleton i)) *
      chenEval (ChenIdx.ofLists [1] [j] rfl (List.nodup_singleton j)) =
    chenEval (ChenIdx.ofLists [1, 1] [j, i] rfl (by simp [hij.symm])) +
      chenEval (ChenIdx.ofLists [1, 1] [i, j] rfl (by simp [hij])) := by
  have hi : chenVar i ≠ 0 := chenVar_ne_zero i
  have hj : chenVar j ≠ 0 := chenVar_ne_zero j
  have hij_sum : chenVar i + chenVar j ≠ 0 := by
    have hpoly : (MvPolynomial.X i + MvPolynomial.X j : MvPolynomial ℕ+ ℚ) ≠ 0 := by
      simpa [chenTailSumPoly] using chenTailSumPoly_ne_zero (l := [(1, i), (1, j)]) (by simp)
    rw [chenVar_eq_algebraMap, chenVar_eq_algebraMap, ← map_add]
    exact (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial ℕ+ ℚ) ChenRatFunc)).mpr hpoly
  have hj_i : chenVar j + chenVar i ≠ 0 := by rwa [add_comm]
  simp only [chenEval_def, ChenIdx.ofLists_entries, List.zip_cons_cons, List.zip_nil_right,
    chenDenomPoly_cons, chenDenomPoly_nil, PNat.val_ofNat, pow_one, mul_one,
    chenTailSumPoly_cons, chenTailSumPoly_nil, add_zero, map_mul, map_add,
    ← chenVar_eq_algebraMap]
  field_simp
  ring

private noncomputable def specUV : MvPolynomial ℕ+ ℚ →ₐ[ℚ] Polynomial (Polynomial ℚ) :=
  MvPolynomial.aeval fun j : ℕ+ ↦
    if j.val = 1 then 1
    else if j.val = 2 then Polynomial.C Polynomial.X - 1
    else if j.val = 3 then Polynomial.X - 1
    else 3

private noncomputable def eval00 (P : Polynomial (Polynomial ℚ)) : ℚ :=
  (P.coeff 0).coeff 0

private lemma eval00_one : eval00 1 = 1 := by simp [eval00]

private lemma eval00_mul (P Q : Polynomial (Polynomial ℚ)) :
    eval00 (P * Q) = eval00 P * eval00 Q := by
  simp [eval00, Polynomial.mul_coeff_zero]

private lemma specUV_tailSum_trichotomy {l : List (ℕ+ × ℕ+)} (hl : l ≠ [])
    (hnodup : (l.map Prod.snd).Nodup) :
    let J := (l.map Prod.snd).toFinset
    (J = {1, 2} ∧ specUV (chenTailSumPoly l) = Polynomial.C Polynomial.X) ∨
    (J = {1, 3} ∧ specUV (chenTailSumPoly l) = Polynomial.X) ∨
    eval00 (specUV (chenTailSumPoly l)) ≠ 0 := by
  intro J
  have hsum : chenTailSumPoly l = ∑ j ∈ J, MvPolynomial.X j :=
    chenTailSumPoly_eq_sum_varFinset ⟨l, hnodup⟩
  have hJne : J.Nonempty := by
    rcases List.exists_mem_of_ne_nil l hl with ⟨p, hp⟩
    exact ⟨p.2, List.mem_toFinset.mpr (List.mem_map_of_mem hp)⟩
  by_cases hsub : J ⊆ ({1, 2, 3} : Finset ℕ+)
  · by_cases h12 : J = {1, 2}
    · refine Or.inl ⟨h12, ?_⟩
      rw [hsum, h12, Finset.sum_pair (by decide), map_add]
      simp [specUV]
    · by_cases h13 : J = {1, 3}
      · refine Or.inr (Or.inl ⟨h13, ?_⟩)
        rw [hsum, h13, Finset.sum_pair (by decide), map_add]
        simp [specUV]
      · refine Or.inr (Or.inr ?_)
        have hcases : J = {1} ∨ J = {2} ∨ J = {3} ∨ J = {2, 3} ∨ J = {1, 2, 3} := by
          rcases hJne with ⟨x, hx⟩
          have hmem : ∀ y ∈ J, y = 1 ∨ y = 2 ∨ y = 3 := by
            intro y hy
            simpa using hsub hy
          by_cases m1 : (1 : ℕ+) ∈ J <;> by_cases m2 : (2 : ℕ+) ∈ J <;>
            by_cases m3 : (3 : ℕ+) ∈ J
          · right; right; right; right
            ext y; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨hmem y, by rintro (rfl | rfl | rfl) <;> assumption⟩
          · exfalso; apply h12; ext y; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun hy ↦ (hmem y hy).elim Or.inl
              (fun h23 ↦ h23.elim Or.inr fun h3 ↦ absurd (h3 ▸ hy) m3),
              by rintro (rfl | rfl) <;> assumption⟩
          · exfalso; apply h13; ext y; simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun hy ↦ (hmem y hy).elim Or.inl
              (fun h23 ↦ h23.elim (fun h2 ↦ absurd (h2 ▸ hy) m2) Or.inr),
              by rintro (rfl | rfl) <;> assumption⟩
          · left; ext y; simp only [Finset.mem_singleton]
            exact ⟨fun hy ↦ (hmem y hy).elim id fun h23 ↦
              h23.elim (fun h2 ↦ absurd (h2 ▸ hy) m2) (fun h3 ↦ absurd (h3 ▸ hy) m3),
              fun hy ↦ hy ▸ m1⟩
          · right; right; right; left; ext y
            simp only [Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun hy ↦ (hmem y hy).elim (fun h1 ↦ absurd (h1 ▸ hy) m1) id,
              by rintro (rfl | rfl) <;> assumption⟩
          · right; left; ext y; simp only [Finset.mem_singleton]
            exact ⟨fun hy ↦ (hmem y hy).elim (fun h1 ↦ absurd (h1 ▸ hy) m1)
              (fun h23 ↦ h23.elim id fun h3 ↦ absurd (h3 ▸ hy) m3), fun hy ↦ hy ▸ m2⟩
          · right; right; left; ext y; simp only [Finset.mem_singleton]
            exact ⟨fun hy ↦ (hmem y hy).elim (fun h1 ↦ absurd (h1 ▸ hy) m1)
              (fun h23 ↦ h23.elim (fun h2 ↦ absurd (h2 ▸ hy) m2) id), fun hy ↦ hy ▸ m3⟩
          · exfalso
            rcases hmem x hx with rfl | rfl | rfl <;> contradiction
        rcases hcases with hJ | hJ | hJ | hJ | hJ
        · rw [hsum, hJ, Finset.sum_singleton]; simp [specUV, eval00]
        · rw [hsum, hJ, Finset.sum_singleton]; simp [specUV, eval00]
        · rw [hsum, hJ, Finset.sum_singleton]; simp [specUV, eval00]
        · rw [hsum, hJ, Finset.sum_pair (by decide), map_add]; norm_num [specUV, eval00]
        · rw [hsum, hJ, Finset.sum_insert (by decide), Finset.sum_pair (by decide), map_add,
            map_add]
          norm_num [specUV, eval00]
  · refine Or.inr (Or.inr ?_)
    rw [Finset.not_subset] at hsub
    rcases hsub with ⟨j₀, hj₀, hnot123⟩
    let J_hi := J.filter fun j ↦ 4 ≤ j.val
    have hj₀_hi : j₀ ∈ J_hi := by
      simp only [J_hi, Finset.mem_filter]
      refine ⟨hj₀, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot123
      have h1 : j₀.val ≠ 1 := fun h ↦ hnot123.1 (PNat.eq h)
      have h2 : j₀.val ≠ 2 := fun h ↦ hnot123.2.1 (PNat.eq h)
      have h3 : j₀.val ≠ 3 := fun h ↦ hnot123.2.2 (PNat.eq h)
      have hpos := j₀.pos
      omega
    have hcard_hi : 1 ≤ J_hi.card := Finset.card_pos.mpr ⟨j₀, hj₀_hi⟩
    let f0 : ℕ+ → ℚ := fun j ↦
      if j.val = 1 then 1 else if j.val = 2 then -1 else if j.val = 3 then -1 else 3
    have heval : eval00 (specUV (chenTailSumPoly l)) = ∑ j ∈ J, f0 j := by
      rw [hsum, map_sum]
      unfold eval00
      change Polynomial.lcoeff ℚ 0 (Polynomial.lcoeff (Polynomial ℚ) 0 _) = _
      rw [map_sum, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change ((specUV (MvPolynomial.X j)).coeff 0).coeff 0 = f0 j
      dsimp only [specUV, f0]
      rw [MvPolynomial.aeval_X]
      split_ifs <;> simp
    rw [heval, ← Finset.sum_filter_add_sum_filter_not J (fun j : ℕ+ ↦ 4 ≤ j.val)]
    have hhi_sum : (∑ j ∈ J_hi, f0 j) = 3 * (J_hi.card : ℚ) := by
      have : ∀ j ∈ J_hi, f0 j = 3 := by
        intro j hj
        have hj4 : 4 ≤ j.val := (Finset.mem_filter.mp hj).2
        dsimp only [f0]
        split_ifs <;> first | rfl | omega
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hlo_ge : (-2 : ℚ) ≤ ∑ j ∈ J.filter (fun j : ℕ+ ↦ ¬ 4 ≤ j.val), f0 j := by
      have hsub23 : (J.filter fun j : ℕ+ ↦ ¬ 4 ≤ j.val) =
          (J.filter fun j : ℕ+ ↦ j = 1) ∪ (J.filter fun j : ℕ+ ↦ j = 2 ∨ j = 3) := by
        ext j
        simp only [Finset.mem_filter, Finset.mem_union]
        have hjpos := j.pos
        refine ⟨fun ⟨hjJ, hlt⟩ ↦ ?_, fun h ↦ ?_⟩
        · by_cases h1 : j.val = 1
          · exact Or.inl ⟨hjJ, PNat.eq h1⟩
          · refine Or.inr ⟨hjJ, ?_⟩
            by_cases h2 : j.val = 2
            · exact Or.inl (PNat.eq h2)
            · exact Or.inr (PNat.eq (show j.val = 3 by omega))
        · rcases h with ⟨hjJ, rfl⟩ | ⟨hjJ, rfl | rfl⟩ <;> exact ⟨hjJ, by decide⟩
      have hdisj : Disjoint (J.filter fun j : ℕ+ ↦ j = 1)
          (J.filter fun j : ℕ+ ↦ j = 2 ∨ j = 3) := by
        rw [Finset.disjoint_filter]
        rintro j _ rfl
        decide
      rw [hsub23, Finset.sum_union hdisj]
      have hpos1 : (0 : ℚ) ≤ ∑ j ∈ J.filter (fun j : ℕ+ ↦ j = 1), f0 j :=
        Finset.sum_nonneg fun j hj ↦ by
          rcases (Finset.mem_filter.mp hj).2 with rfl
          norm_num [f0]
      have hsub_23 : (J.filter fun j : ℕ+ ↦ j = 2 ∨ j = 3) ⊆ ({2, 3} : Finset ℕ+) := by
        intro j hj
        rcases (Finset.mem_filter.mp hj).2 with rfl | rfl <;> simp
      have hcard_23 : (J.filter fun j : ℕ+ ↦ j = 2 ∨ j = 3).card ≤ 2 :=
        le_trans (Finset.card_le_card hsub_23) (by decide)
      have heq_23 : (∑ j ∈ J.filter (fun j : ℕ+ ↦ j = 2 ∨ j = 3), f0 j) =
          - ((J.filter fun j : ℕ+ ↦ j = 2 ∨ j = 3).card : ℚ) := by
        have hval : ∀ j ∈ J.filter (fun j : ℕ+ ↦ j = 2 ∨ j = 3), f0 j = -1 := by
          intro j hj
          rcases (Finset.mem_filter.mp hj).2 with rfl | rfl <;> norm_num [f0]
        rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
        ring
      rw [heq_23]
      have hcast : ((J.filter fun j : ℕ+ ↦ j = 2 ∨ j = 3).card : ℚ) ≤ 2 := by
        exact_mod_cast hcard_23
      linarith
    have hcard_q : (1 : ℚ) ≤ (J_hi.card : ℚ) := by exact_mod_cast hcard_hi
    change (∑ j ∈ J_hi, f0 j) + _ ≠ 0
    rw [hhi_sum]
    linarith

private lemma specUV_chenDenomPoly_decomp (idx : ChenIdx) :
    ∃ (u v : ℕ) (R : Polynomial (Polynomial ℚ)),
      (u = 0 ∨ v = 0) ∧ eval00 R ≠ 0 ∧
      specUV (chenDenomPoly idx.entries) =
        Polynomial.C Polynomial.X ^ u * Polynomial.X ^ v * R := by
  suffices h : ∀ (l : List (ℕ+ × ℕ+)) (hnodup : (l.map Prod.snd).Nodup),
      ∃ (u v : ℕ) (R : Polynomial (Polynomial ℚ)),
        (u = 0 ∨ v = 0) ∧
        (u ≠ 0 → (2 : ℕ+) ∈ (l.map Prod.snd).toFinset) ∧
        (v ≠ 0 → (3 : ℕ+) ∈ (l.map Prod.snd).toFinset) ∧
        eval00 R ≠ 0 ∧
        specUV (chenDenomPoly l) =
          Polynomial.C Polynomial.X ^ u * Polynomial.X ^ v * R by
    rcases h idx.entries idx.nodup_vars with ⟨u, v, R, huv, _, _, hR, heq⟩
    exact ⟨u, v, R, huv, hR, heq⟩
  intro l
  induction l with
  | nil =>
    intro _
    exact ⟨0, 0, 1, Or.inl rfl, fun h ↦ (h rfl).elim, fun h ↦ (h rfl).elim,
      eval00_one ▸ one_ne_zero, by simp⟩
  | cons p rest ih =>
    rcases p with ⟨s, i⟩
    intro hnodup
    have hnodup' : (rest.map Prod.snd).Nodup := (List.nodup_cons.mp hnodup).2
    rcases ih hnodup' with ⟨u, v, R, huv, hu2, hv3, hR, heq⟩
    have hsub_rest : (rest.map Prod.snd).toFinset ⊆ (((s, i) :: rest).map Prod.snd).toFinset := by
      intro x hx
      exact List.mem_toFinset.mpr (List.mem_cons_of_mem _ (List.mem_toFinset.mp hx))
    rw [chenDenomPoly_cons, map_mul, map_pow, heq]
    rcases specUV_tailSum_trichotomy (List.cons_ne_nil (s, i) rest) hnodup with
      ⟨hJ12, hU⟩ | ⟨hJ13, hV⟩ | hconst
    · have hv0 : v = 0 := by
        by_contra hv_ne
        have h3 : (3 : ℕ+) ∈ ({1, 2} : Finset ℕ+) := hJ12 ▸ hsub_rest (hv3 hv_ne)
        revert h3; decide
      refine ⟨s.val + u, 0, R, Or.inr rfl, ?_, fun h ↦ (h rfl).elim, hR, ?_⟩
      · intro _
        rw [hJ12]; decide
      · rw [hU, hv0, pow_add]
        ring
    · have hu0 : u = 0 := by
        by_contra hu_ne
        have h2 : (2 : ℕ+) ∈ ({1, 3} : Finset ℕ+) := hJ13 ▸ hsub_rest (hu2 hu_ne)
        revert h2; decide
      refine ⟨0, s.val + v, R, Or.inl rfl, fun h ↦ (h rfl).elim, ?_, hR, ?_⟩
      · intro _
        rw [hJ13]; decide
      · rw [hV, hu0, pow_add]
        ring
    · refine ⟨u, v, specUV (chenTailSumPoly ((s, i) :: rest)) ^ (s : ℕ) * R, huv,
        fun hu ↦ hsub_rest (hu2 hu), fun hv ↦ hsub_rest (hv3 hv), ?_, by ring⟩
      have hpow_eval : eval00 (specUV (chenTailSumPoly ((s, i) :: rest)) ^ (s : ℕ) * R) =
          eval00 (specUV (chenTailSumPoly ((s, i) :: rest))) ^ (s : ℕ) * eval00 R := by
        rw [eval00_mul]
        congr 1
        clear hR heq hsub_rest hu2 hv3 huv hnodup' hnodup
        induction (s : ℕ) with
        | zero => simp [eval00_one]
        | succ n ihn => rw [pow_succ, eval00_mul, ihn, pow_succ]
      rw [hpow_eval]
      exact mul_ne_zero (pow_ne_zero _ hconst) hR

/-- The subspace $\mathbb{Q} F^{\mathrm{Ch}}$ is not closed under unrestricted multiplication in
`ChenRatFunc`: the product $\frac{1}{(x_2 + x_1) x_1} \cdot \frac{1}{(x_3 + x_1) x_1}$ does not
belong to `ChenFractionSpace`. -/
theorem chenEval_mul_not_mem_chenFractionSpace :
    chenEval (ChenIdx.ofLists [1, 1] [2, 1] rfl (by decide)) *
      chenEval (ChenIdx.ofLists [1, 1] [3, 1] rfl (by decide)) ∉ ChenFractionSpace := by
  classical
  intro hmem
  rcases LinearMap.mem_range.mp hmem with ⟨f_coeff, hf⟩
  let S : Finset ChenIdx := f_coeff.support
  let c : ChenIdx → ℚ := fun idx ↦ f_coeff idx
  have hsum : ∑ idx ∈ S, c idx • chenEval idx =
      chenEval (ChenIdx.ofLists [1, 1] [2, 1] rfl (by decide)) *
        chenEval (ChenIdx.ofLists [1, 1] [3, 1] rfl (by decide)) := by
    simpa [Finsupp.linearCombination_apply, Finsupp.sum, S, c] using hf
  let idx₁₂ := ChenIdx.ofLists [1, 1] [2, 1] rfl (by decide)
  let idx₁₃ := ChenIdx.ofLists [1, 1] [3, 1] rfl (by decide)
  let B₀ : MvPolynomial ℕ+ ℚ := chenDenomPoly idx₁₂.entries * chenDenomPoly idx₁₃.entries
  have hB₀_ne : algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc B₀ ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (MvPolynomial ℕ+ ℚ) ChenRatFunc)).mpr
      (mul_ne_zero (chenDenomPoly_ne_zero _) (chenDenomPoly_ne_zero _))
  have hpoly :
      (∏ idx ∈ S, chenDenomPoly idx.entries) =
        ∑ idx ∈ S, c idx • (B₀ * ∏ idx' ∈ S.erase idx, chenDenomPoly idx'.entries) := by
    apply IsFractionRing.injective (MvPolynomial ℕ+ ℚ) ChenRatFunc
    have hprod_ne : ∀ idx ∈ S,
        algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc (chenDenomPoly idx.entries) ≠ 0 :=
      fun idx _ ↦ (map_ne_zero_iff _ (IsFractionRing.injective _ _)).mpr
        (chenDenomPoly_ne_zero idx.entries)
    let P_all : MvPolynomial ℕ+ ℚ := ∏ idx ∈ S, chenDenomPoly idx.entries
    have hrhs_eq :
        algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc (B₀ * P_all) *
          (chenEval idx₁₂ * chenEval idx₁₃) =
          algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc P_all := by
      have hmulB : chenEval idx₁₂ * chenEval idx₁₃ =
          (algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc B₀)⁻¹ := by
        simp only [B₀, chenEval_def, map_mul, mul_inv]
      rw [hmulB, map_mul, mul_comm (algebraMap _ _ B₀), mul_assoc, mul_inv_cancel₀ hB₀_ne, mul_one]
    rw [← hrhs_eq, ← hsum, Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun idx hidx ↦ ?_
    have hP_split : P_all = chenDenomPoly idx.entries *
        ∏ idx' ∈ S.erase idx, chenDenomPoly idx'.entries :=
      (Finset.mul_prod_erase S _ hidx).symm
    set d := algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc (chenDenomPoly idx.entries)
    have hd : d ≠ 0 := hprod_ne idx hidx
    have hlhs_i :
        algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc (B₀ * P_all) * (c idx • chenEval idx) =
          (algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc B₀ *
            (d * algebraMap _ _ (∏ idx' ∈ S.erase idx, chenDenomPoly idx'.entries))) *
            (algebraMap ℚ ChenRatFunc (c idx) * d⁻¹) := by
      rw [Algebra.smul_def, chenEval_def, hP_split, map_mul (algebraMap _ ChenRatFunc) B₀,
        map_mul (algebraMap _ ChenRatFunc) (chenDenomPoly idx.entries)]
    have hrhs_i :
        algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc
            (c idx • (B₀ * ∏ idx' ∈ S.erase idx, chenDenomPoly idx'.entries)) =
          algebraMap ℚ ChenRatFunc (c idx) *
            (algebraMap _ _ B₀ *
              algebraMap _ _ (∏ idx' ∈ S.erase idx, chenDenomPoly idx'.entries)) := by
      rw [Algebra.smul_def, map_mul (algebraMap _ ChenRatFunc) (algebraMap ℚ _ (c idx)),
        ← IsScalarTower.algebraMap_apply ℚ (MvPolynomial ℕ+ ℚ) ChenRatFunc,
        map_mul (algebraMap _ ChenRatFunc) B₀]
    rw [hlhs_i, hrhs_i]
    calc
      (algebraMap (MvPolynomial ℕ+ ℚ) ChenRatFunc B₀ *
          (d * algebraMap _ _ (∏ idx' ∈ S.erase idx, chenDenomPoly idx'.entries))) *
        (algebraMap ℚ ChenRatFunc (c idx) * d⁻¹)
        = (algebraMap ℚ ChenRatFunc (c idx) *
            (algebraMap _ _ B₀ *
              algebraMap _ _ (∏ idx' ∈ S.erase idx, chenDenomPoly idx'.entries))) *
            (d * d⁻¹) := by ring
      _ = algebraMap ℚ ChenRatFunc (c idx) *
            (algebraMap _ _ B₀ *
              algebraMap _ _ (∏ idx' ∈ S.erase idx, chenDenomPoly idx'.entries)) := by
          rw [mul_inv_cancel₀ hd, mul_one]
  choose uFn vFn rFn hdata using specUV_chenDenomPoly_decomp
  let E : ℕ := ∑ idx ∈ S, uFn idx
  let F : ℕ := ∑ idx ∈ S, vFn idx
  have hspec := congrArg specUV hpoly
  have hB₀_spec : specUV B₀ = Polynomial.C Polynomial.X * Polynomial.X := by
    simp [B₀, idx₁₂, idx₁₃, ChenIdx.ofLists_entries, chenDenomPoly, chenTailSumPoly, specUV]
  have hlhs_spec : specUV (∏ idx ∈ S, chenDenomPoly idx.entries) =
      Polynomial.C Polynomial.X ^ E * Polynomial.X ^ F * ∏ idx ∈ S, rFn idx := by
    rw [map_prod]
    have hcongr : (∏ idx ∈ S, specUV (chenDenomPoly idx.entries)) =
        ∏ idx ∈ S, (Polynomial.C Polynomial.X ^ uFn idx * Polynomial.X ^ vFn idx * rFn idx) :=
      Finset.prod_congr rfl fun idx _ ↦ (hdata idx).2.2
    rw [hcongr, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
      Finset.prod_pow_eq_pow_sum]
  have hlhs_coeff : ((specUV (∏ idx ∈ S, chenDenomPoly idx.entries)).coeff F).coeff E =
      eval00 (∏ idx ∈ S, rFn idx) := by
    rw [hlhs_spec, mul_assoc, ← Polynomial.C_pow]
    have h1 : (Polynomial.C (Polynomial.X ^ E) * (Polynomial.X ^ F * ∏ idx ∈ S, rFn idx)).coeff F =
        Polynomial.X ^ E * (∏ idx ∈ S, rFn idx).coeff 0 := by
      rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
      simp
    rw [h1]
    simp [Polynomial.coeff_X_pow_mul', eval00]
  have hrhs_coeff :
      ((specUV (∑ idx ∈ S, c idx • (B₀ * ∏ idx' ∈ S.erase idx, chenDenomPoly idx'.entries))).coeff
        F).coeff E = 0 := by
    rw [← Polynomial.lcoeff_apply, ← Polynomial.lcoeff_apply, map_sum specUV,
      map_sum (Polynomial.lcoeff (Polynomial ℚ) F), map_sum (Polynomial.lcoeff ℚ E)]
    refine Finset.sum_eq_zero fun idx hidx ↦ ?_
    rw [Polynomial.lcoeff_apply, Polynomial.lcoeff_apply]
    rw [AlgHom.map_smul_of_tower, map_mul, hB₀_spec, map_prod]
    have hprod_er : (∏ idx' ∈ S.erase idx, specUV (chenDenomPoly idx'.entries)) =
        Polynomial.C Polynomial.X ^ (∑ idx' ∈ S.erase idx, uFn idx') *
          Polynomial.X ^ (∑ idx' ∈ S.erase idx, vFn idx') *
          ∏ idx' ∈ S.erase idx, rFn idx' := by
      have hc : (∏ idx' ∈ S.erase idx, specUV (chenDenomPoly idx'.entries)) =
          ∏ idx' ∈ S.erase idx,
            (Polynomial.C Polynomial.X ^ uFn idx' * Polynomial.X ^ vFn idx' * rFn idx') :=
        Finset.prod_congr rfl fun idx' _ ↦ (hdata idx').2.2
      rw [hc, Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
        Finset.prod_pow_eq_pow_sum]
    have hE_split : E = uFn idx + ∑ idx' ∈ S.erase idx, uFn idx' :=
      (Finset.add_sum_erase S uFn hidx).symm
    have hF_split : F = vFn idx + ∑ idx' ∈ S.erase idx, vFn idx' :=
      (Finset.add_sum_erase S vFn hidx).symm
    let u' := 1 + ∑ idx' ∈ S.erase idx, uFn idx'
    let v' := 1 + ∑ idx' ∈ S.erase idx, vFn idx'
    let Q := ∏ idx' ∈ S.erase idx, rFn idx'
    have hterm : Polynomial.C Polynomial.X * Polynomial.X *
        (∏ idx' ∈ S.erase idx, specUV (chenDenomPoly idx'.entries)) =
        Polynomial.C (Polynomial.X ^ u') * (Polynomial.X ^ v' * Q) := by
      rw [hprod_er, Polynomial.C_pow]
      dsimp only [u', v', Q]
      rw [pow_add, pow_one, pow_add, pow_one]
      ring
    rw [hterm, AddMonoidAlgebra.coeff_smul_apply, Polynomial.coeff_C_mul]
    rcases (hdata idx).1 with hu0 | hv0
    · have hu_gt : E < u' := by omega
      rw [AddMonoidAlgebra.coeff_smul_apply]
      have : (Polynomial.X ^ u' * (Polynomial.X ^ v' * Q).coeff F).coeff E = 0 := by
        rw [Polynomial.coeff_X_pow_mul']
        simp [not_le_of_gt hu_gt]
      simp [this]
    · have hv_gt : F < v' := by omega
      have : (Polynomial.X ^ v' * Q).coeff F = 0 := by
        simp [Polynomial.coeff_X_pow_mul', not_le_of_gt hv_gt]
      simp [this]
  have heval_ne : eval00 (∏ idx ∈ S, rFn idx) ≠ 0 := by
    have hmul_prod : ∀ T : Finset ChenIdx,
        eval00 (∏ idx ∈ T, rFn idx) = ∏ idx ∈ T, eval00 (rFn idx) := by
      intro T
      induction T using Finset.cons_induction with
      | empty => simp [eval00_one]
      | cons a T ha ih => rw [Finset.prod_cons, eval00_mul, ih, Finset.prod_cons]
    rw [hmul_prod]
    exact Finset.prod_ne_zero_iff.mpr fun idx _ ↦ (hdata idx).2.1
  rw [hspec, hrhs_coeff] at hlhs_coeff
  exact heval_ne hlhs_coeff.symm

end Papers.arxiv_2401_01372
