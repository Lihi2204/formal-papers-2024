module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shreya Dhar, "Classification of Certain
   Regular Subalgebras of $\mathfrak{sl}(n, \mathbb C)$ up to Conjugacy", arXiv:2406.17833,
   https://arxiv.org/abs/2406.17833. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Abelian
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2406_17833.RegularSubalgebras
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# General Closure, Invariance, and Conjugacy Lemmas

This module formalizes Section 2.1 (Observation `multiplication by star matrix`), Section 2.2
(closure under Lie bracket: Lemmas `lemma 1`, `remove h_i`, and removal of off-diagonal), Section
2.3 (conjugacy invariants: nilpotent subalgebra, commutator, derived series, min/max matrix rank,
left/right vector actions, column/row rank), Section 2.4 (matrix-entry conjugacy lemmas), Lemma
`conjugation of center`, and Lemma `min max rank of adjoint action` of `arXiv:2406.17833`.

## Main declarations

* `nilpotentIdeal`, `nilpotentDim`: the maximal nilpotent subalgebra (strictly upper-triangular
  nilpotent ideal for upper-triangular subalgebras) and its dimension.
* `commutatorSub`, `derivedTerm`, `lcsTerm`: commutator `[L, L]`, derived series $L^{(k)}$, and
  lower central series $L^k$ as Lie subalgebras of $\mathfrak{sl}(n, \mathbb C)$.
* `leftActionSpace`, `rightActionSpace`, `colRank`, `rowRank`: left/right matrix action subspaces
  on $\mathbb C^n$ and their dimensions (`column rank` and `row rank`).
* `maxMatrixRank`, `minMatrixRank`, `maxAdRank`, `minAdRank`: max/min matrix ranks on a
  subalgebra and on the image of $\mathrm{ad}(x)$.
* `nilpotent_removal_bound`, `nilpotent_removal_tight`, `remove_off_diagonal`,
  `remove_or_add_hSimple`: Section 2.2 bracket-closure lemmas.
* `isNilpotent_slConj`, `slConj_mem_strictlyUpperSL_of_nilpotent`,
  `IsSLConjugate.nilpotentDim_eq`, `IsSLConjugate.commutatorSub`,
  `IsSLConjugate.derivedTerm`, `IsSLConjugate.lcsTerm`, `IsSLConjugate.maxMatrixRank_eq`,
  `IsSLConjugate.minMatrixRank_eq`, `IsSLConjugate.colRank_eq`, `IsSLConjugate.rowRank_eq`,
  `IsSLConjugate.center`, `slConj_ad_maxMatrixRank_eq`: Section 2.3, Lemma `conjugation of
  center`, and Lemma `min max rank of adjoint action`.
* `slConj_eMat_last_row_zero`, `not_isSLConjugate_of_hMat_last_row`: Section 2.4 conjugacy
  lemmas (`Lemmas on Conjugacy` and `conjugacy of h_pq`).

## Source correspondence

Corresponds to Section 2 (`multiplication by star matrix`, `lemma 1`, `remove h_i`, `nilpotent
conjugacy`, `nilpotent algebras conjugate to nilpotent algebras`, `nilpotent dimension`,
`dimension of commutator`, `dimension of derived series`, `min/max rank invariance`, `acting on
column vectors lemma`, `acting on row vectors lemma`, `Derived Series Left and row rank`,
`conjugacy of h_pq`), Section 3 (`conjugation of center`), and Lemma `min max rank of adjoint
action` of `arXiv:2406.17833`.

## Formalization notes

* In `lemma 1`, the paper writes $|E| + |H| = n(n+1)/2$ rather than $n(n+1)/2 - 1$, giving upper
  bound $n(n+1)/2 - j + i$ instead of the sharp bound $n(n+1)/2 - 1 - (j - i)$ for $n \ge 1$.
* In `multiplication by star matrix`, for a strictly upper-triangular regular subalgebra $N$,
  the commutator $[N, N]$ corresponds to the square of its star matrix $N^2$, and the $k$-th
  derived term corresponds to $N^{2^k}$ (while the lower central series corresponds to $N^k$).
  The inductive proofs in Sections 4.1–4.4 use the linear powers $N^k$ (lower central series).
See `README.md#formalization-notes`.
-/

namespace Papers.arxiv_2406_17833

open LieAlgebra.SpecialLinear

public section

/-! ### Section 2.2: Closure under Lie bracket -/

/-- Lemma `lemma 1` (Nilpotent Element Removal): if `L` is a standard regular subalgebra without
`E_{ij}` (`i < j`), then for every intermediate index `i < k < j`, at least one of `E_{ik}` or
`E_{kj}` is missing from `L`. -/
theorem nilpotent_removal_pair {n : ℕ} {SE : Finset (Fin n × Fin n)} (hclosed : IsTransClosed SE)
    {i j : Fin n} (hnot : (i, j) ∉ SE) (k : Fin n) :
    (i, k) ∉ SE ∨ (k, j) ∉ SE := by
  by_contra hboth
  push Not at hboth
  have hc := (isTransClosed_def SE).mp hclosed
  exact hnot (hc i k j hboth.1 hboth.2)

/-- Sharp cardinality bound for a transitively closed subset `SE ⊆ upperPairs n` missing `(i, j)`:
at least `j - i` pairs of `upperPairs n` are missing, so `SE.card ≤ n(n - 1)/2 - (j - i)`. -/
theorem card_le_of_not_mem_transClosed {n : ℕ} {SE : Finset (Fin n × Fin n)}
    (hSE : SE ⊆ upperPairs n) (hclosed : IsTransClosed SE)
    {i j : Fin n} (hij : i < j) (hnot : (i, j) ∉ SE) :
    SE.card + (j.val - i.val) ≤ n * (n - 1) / 2 := by
  classical
  let missing := (upperPairs n) \ SE
  have hdisj : Disjoint SE missing := Finset.disjoint_sdiff
  have hunion : SE ∪ missing = upperPairs n := Finset.union_sdiff_of_subset hSE
  have hsum : SE.card + missing.card = n * (n - 1) / 2 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_upperPairs]
  let f : Fin (j.val - i.val) → Fin n × Fin n := fun t ↦
    if ht : t.val = 0 then (i, j)
    else
      let k : Fin n := ⟨i.val + t.val, by omega⟩
      if (i, k) ∉ SE then (i, k) else (k, j)
  have hf_mem : ∀ t : Fin (j.val - i.val), f t ∈ missing := by
    intro t
    simp only [missing, Finset.mem_sdiff, mem_upperPairs_iff, f]
    by_cases ht : t.val = 0
    · simp only [ht, ↓reduceDIte]
      exact ⟨hij, hnot⟩
    · simp only [ht, ↓reduceDIte]
      set k : Fin n := ⟨i.val + t.val, by omega⟩
      by_cases h1 : (i, k) ∉ SE
      · simp only [h1]
        exact ⟨show i.val < i.val + t.val by omega, h1⟩
      · simp only [h1, ↓reduceIte]
        push Not at h1
        refine ⟨show i.val + t.val < j.val by omega, ?_⟩
        rcases nilpotent_removal_pair hclosed hnot k with h | h
        · exact absurd h1 h
        · exact h
  have hf_inj : Function.Injective f := by
    intro t₁ t₂ heq
    have hlt1 : t₁.val < j.val - i.val := t₁.isLt
    have hlt2 : t₂.val < j.val - i.val := t₂.isLt
    have hij_lt : i.val < j.val := hij
    by_cases h1 : t₁.val = 0 <;> by_cases h2 : t₂.val = 0
    · exact Fin.ext (h1.trans h2.symm)
    · exfalso
      simp only [f, h1, h2, ↓reduceDIte] at heq
      split_ifs at heq
      · have hval : i.val = i.val + t₂.val := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq
        omega
      · have hval : j.val = i.val + t₂.val := congrArg (fun p : Fin n × Fin n ↦ p.2.val) heq
        omega
    · exfalso
      simp only [f, h1, h2, ↓reduceDIte] at heq
      split_ifs at heq
      · have hval : i.val + t₁.val = i.val := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq
        omega
      · have hval : i.val + t₁.val = j.val := congrArg (fun p : Fin n × Fin n ↦ p.2.val) heq
        omega
    · simp only [f, h1, h2, ↓reduceDIte] at heq
      split_ifs at heq
      · have hval : i.val + t₁.val = i.val + t₂.val :=
          congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq
        exact Fin.ext (by omega)
      · have hval : i.val + t₁.val = i.val := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq
        omega
      · have hval : i.val = i.val + t₂.val := congrArg (fun p : Fin n × Fin n ↦ p.1.val) heq
        omega
      · have hval : i.val + t₁.val = i.val + t₂.val :=
          congrArg (fun p : Fin n × Fin n ↦ p.2.val) heq
        exact Fin.ext (by omega)
  have hcard : j.val - i.val ≤ missing.card := by
    have h1 := Finset.card_image_of_injective Finset.univ hf_inj
    have h2 : Finset.univ.image f ⊆ missing := by
      intro p hp
      rcases Finset.mem_image.mp hp with ⟨t, _, rfl⟩
      exact hf_mem t
    have h3 := Finset.card_le_card h2
    rw [h1, Finset.card_fin] at h3
    exact h3
  omega

/-- Sharp dimension bound for any standard regular subalgebra `L` omitting `E_{ij}` (`i < j`):
`dim L + (j - i) ≤ dim (upperSL n)` (and for purely nilpotent `L`, `dim L + (j - i) ≤ n(n-1)/2`).
Note: in `arXiv:2406.17833`, Lemma `lemma 1` states `dim L ≤ n(n+1)/2 - j + i`, which is off by 1
since `dim (upperSL n) = n(n+1)/2 - 1`. -/
theorem nilpotent_removal_dim_bound {n : ℕ} {SE : Finset (Fin n × Fin n)}
    (hSE : SE ⊆ upperPairs n) (hclosed : IsTransClosed SE) (SH : Finset (Fin (n - 1)))
    {i j : Fin n} (hij : i < j) (hnot : (i, j) ∉ SE) :
    Module.finrank ℂ (mkStdRegular SE hclosed SH) + (j.val - i.val) ≤
      Module.finrank ℂ (upperSL n) := by
  rw [finrank_mkStdRegular SE hSE hclosed SH, finrank_upperSL]
  have h1 := card_le_of_not_mem_transClosed hSE hclosed hij hnot
  have h2 : SH.card ≤ n - 1 := by
    calc SH.card ≤ (Finset.univ : Finset (Fin (n - 1))).card := Finset.card_le_univ SH
      _ = n - 1 := Finset.card_fin (n - 1)
  omega

/-- Tightness of Lemma `lemma 1`: removing `{E_{ik} | i < k ≤ j}` yields a transitively closed
subset of `upperPairs n` of cardinality `n(n - 1)/2 - (j - i)`. -/
theorem nilpotent_removal_tight {n : ℕ} {i j : Fin n} (hij : i < j) :
    ∃ (SE : Finset (Fin n × Fin n)) (_ : SE ⊆ upperPairs n) (hclosed : IsTransClosed SE),
      (i, j) ∉ SE ∧
      SE.card + (j.val - i.val) = n * (n - 1) / 2 ∧
      Module.finrank ℂ (mkStdRegular SE hclosed Finset.univ) + (j.val - i.val) =
        Module.finrank ℂ (upperSL n) := by
  let rem : Finset (Fin n × Fin n) :=
    (upperPairs n).filter fun p ↦ p.1 = i ∧ p.2 ≤ j
  let SE : Finset (Fin n × Fin n) := (upperPairs n) \ rem
  have hSE : SE ⊆ upperPairs n := Finset.sdiff_subset
  have hclosed : IsTransClosed SE := by
    rw [isTransClosed_def]
    intro a b c hab hbc
    simp only [SE, rem, Finset.mem_sdiff, Finset.mem_filter, mem_upperPairs_iff] at hab hbc ⊢
    refine ⟨lt_trans hab.1 hbc.1, ?_⟩
    rintro ⟨_, rfl, hac⟩
    exact hab.2 ⟨hab.1, rfl, le_trans (le_of_lt hbc.1) hac⟩
  have hnot : (i, j) ∉ SE := by
    simp [SE, rem, hij]
  have hrem_sub : rem ⊆ upperPairs n := Finset.filter_subset _ _
  have hrem_card : rem.card = j.val - i.val := by
    have hbij : rem.card = (Finset.range (j.val - i.val)).card := by
      refine Finset.card_bij (fun p _ ↦ p.2.val - i.val - 1) ?_ ?_ ?_
      · intro p hp
        simp only [rem, Finset.mem_filter, mem_upperPairs_iff, Fin.lt_def, Fin.le_def] at hp
        exact Finset.mem_range.mpr (by omega)
      · intro p₁ hp₁ p₂ hp₂ heq
        simp only [rem, Finset.mem_filter, mem_upperPairs_iff, Fin.lt_def, Fin.le_def] at hp₁ hp₂
        exact Prod.ext (hp₁.2.1.trans hp₂.2.1.symm) (Fin.ext (by omega))
      · intro t ht
        rw [Finset.mem_range] at ht
        refine ⟨(i, ⟨i.val + t + 1, by omega⟩), ?_, by dsimp; omega⟩
        simp only [rem, Finset.mem_filter, mem_upperPairs_iff, Fin.lt_def, Fin.le_def]
        exact ⟨by omega, trivial, by omega⟩
    rw [hbij, Finset.card_range]
  have hcard : SE.card + (j.val - i.val) = n * (n - 1) / 2 := by
    have hdisj : Disjoint SE rem := Finset.sdiff_disjoint
    have hunion : SE ∪ rem = upperPairs n := Finset.sdiff_union_of_subset hrem_sub
    rw [← hrem_card, ← Finset.card_union_of_disjoint hdisj, hunion, card_upperPairs]
  refine ⟨SE, hSE, hclosed, hnot, hcard, ?_⟩
  rw [finrank_mkStdRegular SE hSE hclosed Finset.univ, finrank_upperSL, Finset.card_univ,
    Fintype.card_fin]
  omega

/-- Corollary (Removal of Off-Diagonal): removing a superdiagonal pair `(i, i + 1)` from any
transitively closed subset `SE ⊆ upperPairs n` preserves transitive closure, decreasing dimension
by `1` if `(i, i + 1) ∈ SE`. -/
theorem remove_off_diagonal {n : ℕ} {SE : Finset (Fin n × Fin n)} (hSE : SE ⊆ upperPairs n)
    (hclosed : IsTransClosed SE) (SH : Finset (Fin (n - 1))) (i : Fin (n - 1)) :
    IsTransClosed (SE.erase (idxCast i, idxSucc i)) ∧
      ((idxCast i, idxSucc i) ∈ SE →
        Module.finrank ℂ (mkStdRegular (SE.erase (idxCast i, idxSucc i))
          (by
            rw [isTransClosed_def]
            intro a b c hab hbc
            rw [Finset.mem_erase] at hab hbc ⊢
            refine ⟨?_, (isTransClosed_def SE).mp hclosed a b c hab.2 hbc.2⟩
            intro heq
            have h1 : a < b := mem_upperPairs_iff.mp (hSE hab.2)
            have h2 : b < c := mem_upperPairs_iff.mp (hSE hbc.2)
            have ha : a = idxCast i := congrArg Prod.fst heq
            have hc : c = idxSucc i := congrArg Prod.snd heq
            rw [ha] at h1
            rw [hc] at h2
            simp only [Fin.lt_def, idxCast_val, idxSucc_val] at h1 h2
            omega) SH) + 1 = Module.finrank ℂ (mkStdRegular SE hclosed SH)) := by
  have hc' : IsTransClosed (SE.erase (idxCast i, idxSucc i)) := by
    rw [isTransClosed_def]
    intro a b c hab hbc
    rw [Finset.mem_erase] at hab hbc ⊢
    refine ⟨?_, (isTransClosed_def SE).mp hclosed a b c hab.2 hbc.2⟩
    intro heq
    have h1 : a < b := mem_upperPairs_iff.mp (hSE hab.2)
    have h2 : b < c := mem_upperPairs_iff.mp (hSE hbc.2)
    have ha : a = idxCast i := congrArg Prod.fst heq
    have hc : c = idxSucc i := congrArg Prod.snd heq
    rw [ha] at h1
    rw [hc] at h2
    simp only [Fin.lt_def, idxCast_val, idxSucc_val] at h1 h2
    omega
  refine ⟨hc', fun hin ↦ ?_⟩
  have hsub : SE.erase (idxCast i, idxSucc i) ⊆ upperPairs n :=
    Finset.Subset.trans (Finset.erase_subset _ _) hSE
  rw [finrank_mkStdRegular _ hsub hc' SH, finrank_mkStdRegular SE hSE hclosed SH,
    Finset.card_erase_of_mem hin]
  have hpos : 0 < SE.card := Finset.card_pos.mpr ⟨_, hin⟩
  omega

/-- Lemma `remove h_i` (Removal or Addition of `H_i`): for any standard regular subalgebra
`mkStdRegular SE hclosed SH`, removing or adding `H_i` produces a standard regular subalgebra. -/
theorem remove_or_add_hSimple {n : ℕ} {SE : Finset (Fin n × Fin n)} (hSE : SE ⊆ upperPairs n)
    (hclosed : IsTransClosed SE) (SH : Finset (Fin (n - 1))) (i : Fin (n - 1)) :
    IsStdRegular (mkStdRegular SE hclosed (SH.erase i)) ∧
      IsStdRegular (mkStdRegular SE hclosed (insert i SH)) := by
  rw [isStdRegular_def, isStdRegular_def]
  exact ⟨⟨SE, hSE, hclosed, SH.erase i, rfl⟩, ⟨SE, hSE, hclosed, insert i SH, rfl⟩⟩

/-! ### Section 2.3: Conjugacy Invariants -/

/-- Lemma `nilpotent conjugacy` (Nilpotent Invariance): matrix nilpotency is preserved under
$\mathrm{SL}(n, \mathbb C)$-conjugation. -/
theorem isNilpotent_slConj {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℂ) (X : sl (Fin n) ℂ) :
    IsNilpotent (slConj g X).val ↔ IsNilpotent X.val := by
  have hpow : ∀ (h : Matrix.SpecialLinearGroup (Fin n) ℂ) (Y : sl (Fin n) ℂ) (k : ℕ),
      (slConj h Y).val ^ k =
        (h : Matrix (Fin n) (Fin n) ℂ) * Y.val ^ k *
          ((h⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
    intro h Y k
    induction k with
    | zero =>
      simp only [pow_zero, Matrix.mul_one]
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    | succ k ih =>
      rw [pow_succ, pow_succ, ih, val_slConj]
      have hcancel :
          ((h⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
            (h : Matrix (Fin n) (Fin n) ℂ) = 1 := by
        rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
      calc (h : Matrix (Fin n) (Fin n) ℂ) * Y.val ^ k *
            ((h⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
            ((h : Matrix (Fin n) (Fin n) ℂ) * Y.val *
              ((h⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ))
          = (h : Matrix (Fin n) (Fin n) ℂ) * Y.val ^ k *
            (((h⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
              (h : Matrix (Fin n) (Fin n) ℂ)) * Y.val *
            ((h⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
            simp [Matrix.mul_assoc]
        _ = (h : Matrix (Fin n) (Fin n) ℂ) * (Y.val ^ k * Y.val) *
            ((h⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
            rw [hcancel, Matrix.mul_one]; simp [Matrix.mul_assoc]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have hinv := hpow g⁻¹ (slConj g X) k
    have hback : slConj g⁻¹ (slConj g X) = X := by
      rw [← slConj_mul, inv_mul_cancel, slConj_one]
    rw [hback, hk, Matrix.mul_zero, Matrix.zero_mul] at hinv
    exact hinv
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hpow g X k, hk, Matrix.mul_zero, Matrix.zero_mul]

/-- An upper-triangular matrix `X ∈ upperSL n` is nilpotent if and only if it is strictly
upper-triangular (`X ∈ strictlyUpperSL n`). -/
theorem isNilpotent_iff_mem_strictlyUpperSL {n : ℕ} {X : sl (Fin n) ℂ} (hX : X ∈ upperSL n) :
    IsNilpotent X.val ↔ X ∈ strictlyUpperSL n := by
  have hXu := mem_upperSL_iff.mp hX
  constructor
  · rintro ⟨k, hk⟩
    have hdiag_pow : ∀ m : ℕ, ∀ i : Fin n, (X.val ^ m) i i = (X.val i i) ^ m ∧
        ∀ j : Fin n, j < i → (X.val ^ m) i j = 0 := by
      intro m
      induction m with
      | zero =>
        intro i
        refine ⟨by simp, fun j hj ↦ by simp [Matrix.one_apply_ne (ne_of_gt hj)]⟩
      | succ m ih =>
        intro i
        constructor
        · rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i]
          · rw [(ih i).1, pow_succ]
          · intro r _ hri
            by_cases hlt : r < i
            · rw [(ih i).2 r hlt, zero_mul]
            · have hgt : i < r := lt_of_le_of_ne (not_lt.mp hlt) hri.symm
              rw [hXu r i hgt, mul_zero]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro j hj
          rw [pow_succ, Matrix.mul_apply]
          refine Finset.sum_eq_zero fun r _ ↦ ?_
          by_cases hri : r < i
          · rw [(ih i).2 r hri, zero_mul]
          · have hjr : j < r := lt_of_lt_of_le hj (not_lt.mp hri)
            rw [hXu r j hjr, mul_zero]
    rw [mem_strictlyUpperSL_iff]
    intro i j hij
    rcases eq_or_lt_of_le hij with heq | hlt
    · subst heq
      have h0 : (X.val j j) ^ k = 0 := by
        rw [← (hdiag_pow k j).1, hk]; rfl
      exact eq_zero_of_pow_eq_zero h0
    · exact hXu i j hlt
  · intro hsu
    have hXsu := mem_strictlyUpperSL_iff.mp hsu
    have hshift : ∀ m : ℕ, ∀ i j : Fin n, j.val < i.val + m → (X.val ^ m) i j = 0 := by
      intro m
      induction m with
      | zero =>
        intro i j hij
        have hne : i ≠ j := fun h ↦ by subst h; omega
        simp [Matrix.one_apply_ne hne]
      | succ m ih =>
        intro i j hij
        rw [pow_succ, Matrix.mul_apply]
        refine Finset.sum_eq_zero fun r _ ↦ ?_
        by_cases hr : r.val < i.val + m
        · rw [ih i r hr, zero_mul]
        · have hjr : j ≤ r := by simp only [Fin.le_def]; omega
          rw [hXsu r j hjr, mul_zero]
    refine ⟨n, ?_⟩
    ext i j
    exact hshift n i j (by omega)

/-- Corollary `nilpotent algebras conjugate to nilpotent algebras`: if `L, M ≤ upperSL n` are
conjugate via `g ∈ SL(n, ℂ)`, then `slConj g` sends `E_{ij} ∈ L` into `M ⊓ strictlyUpperSL n`
(a linear combination of `E_{kl} ∈ M`). -/
theorem slConj_eMat_mem_strictlyUpperSL {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hM : M ≤ upperSL n) {g : Matrix.SpecialLinearGroup (Fin n) ℂ}
    (hg : L.map (slConj g).toLieHom = M) {i j : Fin n} (hij : i < j)
    (hmem : eMat i j (ne_of_lt hij) ∈ L) :
    slConj g (eMat i j (ne_of_lt hij)) ∈ M ⊓ strictlyUpperSL n := by
  have h1 : slConj g (eMat i j (ne_of_lt hij)) ∈ M := by
    rw [← hg]; exact ⟨eMat i j (ne_of_lt hij), hmem, rfl⟩
  have hnil : IsNilpotent (eMat i j (ne_of_lt hij)).val :=
    (isNilpotent_iff_mem_strictlyUpperSL (strictlyUpperSL_le_upperSL n
      (eMat_mem_strictlyUpperSL hij))).mpr (eMat_mem_strictlyUpperSL hij)
  have hnil' : IsNilpotent (slConj g (eMat i j (ne_of_lt hij))).val :=
    (isNilpotent_slConj g _).mpr hnil
  exact ⟨h1, (isNilpotent_iff_mem_strictlyUpperSL (hM h1)).mp hnil'⟩

/-- The maximal nilpotent subalgebra (intersection with `strictlyUpperSL n`) of an upper-triangular
subalgebra `L`. For `L ≤ upperSL n`, this coincides with the set of all nilpotent elements in `L`.
-/
def nilpotentPart {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) : LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  L ⊓ strictlyUpperSL n

lemma mem_nilpotentPart_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} {X : sl (Fin n) ℂ} :
    X ∈ nilpotentPart L ↔ X ∈ L ∧ X ∈ strictlyUpperSL n := by rfl

/-- Definition (nilpotent dimension): the dimension of the maximal nilpotent subalgebra of `L`. -/
noncomputable def nilpotentDim {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) : ℕ :=
  Module.finrank ℂ (nilpotentPart L)

lemma nilpotentDim_def {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) :
    nilpotentDim L = Module.finrank ℂ (nilpotentPart L) := by rfl

/-- For `mkRegularDiag SE hclosed D`, the nilpotent part has dimension `SE.card`. -/
theorem nilpotentDim_mkRegularDiag {n : ℕ} (SE : Finset (Fin n × Fin n)) (hSE : SE ⊆ upperPairs n)
    (hclosed : IsTransClosed SE) (D : Submodule ℂ (sl (Fin n) ℂ)) :
    nilpotentDim (mkRegularDiag SE hclosed D) = SE.card := by
  have heq : nilpotentPart (mkRegularDiag SE hclosed D) = mkRegularDiag SE hclosed ⊥ := by
    ext X
    simp only [mem_nilpotentPart_iff, mem_mkRegularDiag_iff, Submodule.mem_bot]
    constructor
    · rintro ⟨⟨h1, h2, _⟩, hsu⟩
      exact ⟨h1, h2, diagPart_eq_zero_of_mem_strictlyUpperSL hsu⟩
    · rintro ⟨h1, h2, hdiag0⟩
      refine ⟨⟨h1, h2, by rw [hdiag0]; exact D.zero_mem⟩, ?_⟩
      have hsu := strictUpperPart_mem_strictlyUpperSL h1
      have hXeq : strictUpperPart X = X := by
        have hsum := diagPart_add_strictUpperPart X
        rw [hdiag0, zero_add] at hsum
        exact hsum
      rwa [hXeq] at hsu
  rw [nilpotentDim, heq, finrank_mkRegularDiag SE hSE hclosed ⊥ bot_le, finrank_bot, add_zero]

/-- For `mkStdRegular SE hclosed SH`, the nilpotent part has dimension `SE.card`. -/
theorem nilpotentDim_mkStdRegular {n : ℕ} (SE : Finset (Fin n × Fin n)) (hSE : SE ⊆ upperPairs n)
    (hclosed : IsTransClosed SE) (SH : Finset (Fin (n - 1))) :
    nilpotentDim (mkStdRegular SE hclosed SH) = SE.card := by
  have heq : nilpotentPart (mkStdRegular SE hclosed SH) = mkRegularDiag SE hclosed ⊥ := by
    ext X
    simp only [mem_nilpotentPart_iff, mem_mkStdRegular_iff, mem_mkRegularDiag_iff,
      Submodule.mem_bot]
    constructor
    · rintro ⟨⟨h1, h2, _⟩, hsu⟩
      exact ⟨h1, h2, diagPart_eq_zero_of_mem_strictlyUpperSL hsu⟩
    · rintro ⟨h1, h2, hdiag0⟩
      refine ⟨⟨h1, h2, fun i _ ↦ by rw [← corootCoord_diagPart, hdiag0, corootCoord_zero]⟩, ?_⟩
      have hsu := strictUpperPart_mem_strictlyUpperSL h1
      have hXeq : strictUpperPart X = X := by
        have hsum := diagPart_add_strictUpperPart X
        rw [hdiag0, zero_add] at hsum
        exact hsum
      rwa [hXeq] at hsu
  rw [nilpotentDim, heq, finrank_mkRegularDiag SE hSE hclosed ⊥ bot_le, finrank_bot, add_zero]

/-- If `L, M ≤ upperSL n` are conjugate by `g`, then `slConj g` conjugates `nilpotentPart L` onto
`nilpotentPart M`. -/
theorem slConj_nilpotentPart {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ≤ upperSL n) (hM : M ≤ upperSL n)
    {g : Matrix.SpecialLinearGroup (Fin n) ℂ} (hg : L.map (slConj g).toLieHom = M) :
    (nilpotentPart L).map (slConj g).toLieHom = nilpotentPart M := by
  ext Y
  simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom, mem_nilpotentPart_iff]
  constructor
  · rintro ⟨X, ⟨hXL, hXsu⟩, rfl⟩
    have hYM : slConj g X ∈ M := by rw [← hg]; exact ⟨X, hXL, rfl⟩
    have hnil : IsNilpotent (slConj g X).val :=
      (isNilpotent_slConj g X).mpr ((isNilpotent_iff_mem_strictlyUpperSL (hL hXL)).mpr hXsu)
    exact ⟨hYM, (isNilpotent_iff_mem_strictlyUpperSL (hM hYM)).mp hnil⟩
  · rintro ⟨hYM, hYsu⟩
    have hXmem : slConj g⁻¹ Y ∈ L := by
      rw [← hg] at hYM
      rcases hYM with ⟨X, hXL, rfl⟩
      change slConj g⁻¹ (slConj g X) ∈ L
      have : slConj g⁻¹ (slConj g X) = X := by rw [← slConj_mul, inv_mul_cancel, slConj_one]
      rwa [this]
    have hnil : IsNilpotent (slConj g⁻¹ Y).val :=
      (isNilpotent_slConj g⁻¹ Y).mpr ((isNilpotent_iff_mem_strictlyUpperSL (hM hYM)).mpr hYsu)
    refine ⟨slConj g⁻¹ Y, ⟨hXmem, (isNilpotent_iff_mem_strictlyUpperSL (hL hXmem)).mp hnil⟩, ?_⟩
    rw [← slConj_mul, mul_inv_cancel, slConj_one]

/-- Corollary `nilpotent dimension`: conjugate upper-triangular subalgebras have conjugate maximal
nilpotent subalgebras and the same nilpotent dimension. -/
theorem IsSLConjugate.nilpotentPart {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ≤ upperSL n) (hM : M ≤ upperSL n) (h : IsSLConjugate L M) :
    IsSLConjugate (nilpotentPart L) (nilpotentPart M) := by
  rw [isSLConjugate_def] at h ⊢
  obtain ⟨g, hg⟩ := h
  exact ⟨g, slConj_nilpotentPart hL hM hg⟩

theorem IsSLConjugate.nilpotentDim_eq {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (hL : L ≤ upperSL n) (hM : M ≤ upperSL n) (h : IsSLConjugate L M) :
    nilpotentDim L = nilpotentDim M :=
  (h.nilpotentPart hL hM).finrank_eq

/-! ### Commutator, derived series, and lower central series -/

/-- The commutator `[L, L]` viewed as a Lie subalgebra of $\mathfrak{sl}(n, \mathbb C)$. -/
def commutatorSub {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) :
    LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  (LieAlgebra.derivedSeries ℂ L 1).toLieSubalgebra.map L.incl

lemma mem_commutatorSub_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} {X : sl (Fin n) ℂ} :
    X ∈ commutatorSub L ↔ ∃ x : L, x ∈ LieAlgebra.derivedSeries ℂ L 1 ∧ x.1 = X := by
  simp [commutatorSub, LieSubalgebra.mem_map]

/-- The `k`-th term of the derived series of `L` viewed inside $\mathfrak{sl}(n, \mathbb C)$. -/
def derivedTerm {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) (k : ℕ) :
    LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  (LieAlgebra.derivedSeries ℂ L k).toLieSubalgebra.map L.incl

lemma derivedTerm_def {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) (k : ℕ) :
    derivedTerm L k = (LieAlgebra.derivedSeries ℂ L k).toLieSubalgebra.map L.incl := by rfl

lemma mem_derivedTerm_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} {k : ℕ} {X : sl (Fin n) ℂ} :
    X ∈ derivedTerm L k ↔ ∃ x : L, x ∈ LieAlgebra.derivedSeries ℂ L k ∧ x.1 = X := by
  simp [derivedTerm, LieSubalgebra.mem_map]

/-- The `k`-th term of the lower central series `L^k` (with `L^0 = L`, `L^{k+1} = [L, L^k]`)
viewed inside $\mathfrak{sl}(n, \mathbb C)$. -/
def lcsTerm {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) (k : ℕ) :
    LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  LieSubalgebra.map L.incl (LieIdeal.toLieSubalgebra ℂ L (LieModule.lowerCentralSeries ℂ L L k))

lemma mem_lcsTerm_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} {k : ℕ} {X : sl (Fin n) ℂ} :
    X ∈ lcsTerm L k ↔ ∃ x : L, x ∈ LieModule.lowerCentralSeries ℂ L L k ∧ x.1 = X := by
  simp [lcsTerm, LieSubalgebra.mem_map]

lemma derivedTerm_zero {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) :
    derivedTerm L 0 = L := by
  ext X
  simp [derivedTerm, LieSubalgebra.mem_map]

lemma lcsTerm_zero {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) :
    lcsTerm L 0 = L := by
  ext X
  simp [lcsTerm, LieSubalgebra.mem_map]

lemma derivedTerm_one {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) :
    derivedTerm L 1 = commutatorSub L := by rfl

lemma lcsTerm_one {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) :
    lcsTerm L 1 = commutatorSub L := by
  ext X
  simp only [lcsTerm, commutatorSub, LieSubalgebra.mem_map, LieSubalgebra.coe_incl]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, ?_, rfl⟩
    change x ∈ LieAlgebra.derivedSeries ℂ L 1
    change x ∈ LieModule.lowerCentralSeries ℂ L L 1 at hx
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero] at hx
    simpa [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero] using hx
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x, ?_, rfl⟩
    change x ∈ LieModule.lowerCentralSeries ℂ L L 1
    change x ∈ LieAlgebra.derivedSeries ℂ L 1 at hx
    rw [LieModule.lowerCentralSeries_succ, LieModule.lowerCentralSeries_zero]
    simpa [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ,
      LieAlgebra.derivedSeriesOfIdeal_zero] using hx

/-- The `k`-th derived term of `L.map f` equals `(derivedTerm L k).map f` for any Lie
automorphism `f`. -/
theorem derivedTerm_map_equiv {n : ℕ} (e : sl (Fin n) ℂ ≃ₗ⁅ℂ⁆ sl (Fin n) ℂ)
    (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) (k : ℕ) :
    derivedTerm (L.map e.toLieHom) k = (derivedTerm L k).map e.toLieHom := by
  let eL : L ≃ₗ⁅ℂ⁆ L.map e.toLieHom := LieEquiv.lieSubalgebraMap L e
  have hideal : ∀ m, (LieAlgebra.derivedSeries ℂ L m).map eL.toLieHom =
      LieAlgebra.derivedSeries ℂ (L.map e.toLieHom) m := by
    intro m
    induction m with
    | zero =>
      ext y
      simp only [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_zero,
        LieSubmodule.mem_top, iff_true]
      rw [← eL.apply_symm_apply y]
      exact LieIdeal.mem_map (I := ⊤) (f := eL.toLieHom) (x := eL.symm y) trivial
    | succ m ih =>
      have h1 : LieAlgebra.derivedSeries ℂ L (m + 1) =
          ⁅LieAlgebra.derivedSeries ℂ L m, LieAlgebra.derivedSeries ℂ L m⁆ := by
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
      have h2 : LieAlgebra.derivedSeries ℂ (L.map e.toLieHom) (m + 1) =
          ⁅LieAlgebra.derivedSeries ℂ (L.map e.toLieHom) m,
            LieAlgebra.derivedSeries ℂ (L.map e.toLieHom) m⁆ := by
        rw [LieAlgebra.derivedSeries_def, LieAlgebra.derivedSeriesOfIdeal_succ]
      rw [h1, h2, ← ih]
      exact LieIdeal.map_bracket_eq eL.toLieHom eL.surjective
  ext Y
  simp only [derivedTerm, LieSubalgebra.mem_map, LieSubalgebra.coe_incl, LieEquiv.coe_toLieHom]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change y ∈ LieAlgebra.derivedSeries ℂ (L.map e.toLieHom) k at hy
    rw [← hideal k] at hy
    obtain ⟨⟨x, hx⟩, hxy⟩ := LieIdeal.mem_map_of_surjective eL.surjective hy
    have hval : e x.1 = y.1 := congrArg Subtype.val hxy
    exact ⟨x.1, ⟨x, hx, rfl⟩, hval⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨eL x, ?_, rfl⟩
    change eL x ∈ LieAlgebra.derivedSeries ℂ (L.map e.toLieHom) k
    rw [← hideal k]
    exact LieIdeal.mem_map hx

/-- The `k`-th lower central series term of `L.map e` equals `(lcsTerm L k).map e`. -/
theorem lcsTerm_map_equiv {n : ℕ} (e : sl (Fin n) ℂ ≃ₗ⁅ℂ⁆ sl (Fin n) ℂ)
    (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) (k : ℕ) :
    lcsTerm (L.map e.toLieHom) k = (lcsTerm L k).map e.toLieHom := by
  let eL : L ≃ₗ⁅ℂ⁆ L.map e.toLieHom := LieEquiv.lieSubalgebraMap L e
  have hideal : LieIdeal.map eL.toLieHom (LieModule.lowerCentralSeries ℂ L L k) =
      LieModule.lowerCentralSeries ℂ (L.map e.toLieHom) (L.map e.toLieHom) k :=
    LieIdeal.lowerCentralSeries_map_eq k eL.surjective
  ext Y
  simp only [lcsTerm, LieSubalgebra.mem_map, LieSubalgebra.coe_incl, LieEquiv.coe_toLieHom]
  constructor
  · rintro ⟨y, hy, rfl⟩
    change y ∈ LieModule.lowerCentralSeries ℂ (L.map e.toLieHom) (L.map e.toLieHom) k at hy
    rw [← hideal] at hy
    obtain ⟨⟨x, hx⟩, hxy⟩ := LieIdeal.mem_map_of_surjective eL.surjective hy
    have hval : e x.1 = y.1 := congrArg Subtype.val hxy
    exact ⟨x.1, ⟨x, hx, rfl⟩, hval⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    refine ⟨eL x, ?_, rfl⟩
    change eL x ∈ LieModule.lowerCentralSeries ℂ (L.map e.toLieHom) (L.map e.toLieHom) k
    rw [← hideal]
    exact LieIdeal.mem_map hx

/-- Lemma `dimension of commutator`: if `L` and `M` are conjugate, then `[L, L]` and `[M, M]` are
conjugate and have the same dimension. -/
theorem IsSLConjugate.commutatorSub_conj {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (h : IsSLConjugate L M) : IsSLConjugate (commutatorSub L) (commutatorSub M) := by
  rw [isSLConjugate_def] at h ⊢
  obtain ⟨g, rfl⟩ := h
  exact ⟨g, (derivedTerm_map_equiv (slConj g) L 1).symm⟩

theorem IsSLConjugate.finrank_commutatorSub_eq {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (h : IsSLConjugate L M) :
    Module.finrank ℂ (commutatorSub L) = Module.finrank ℂ (commutatorSub M) :=
  h.commutatorSub_conj.finrank_eq

/-- Corollary `dimension of derived series`: conjugacy preserves every term of the derived series
and of the lower central series, together with their dimensions. -/
theorem IsSLConjugate.derivedTerm_conj {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (h : IsSLConjugate L M) (k : ℕ) :
    IsSLConjugate (derivedTerm L k) (derivedTerm M k) := by
  rw [isSLConjugate_def] at h ⊢
  obtain ⟨g, rfl⟩ := h
  exact ⟨g, (derivedTerm_map_equiv (slConj g) L k).symm⟩

theorem IsSLConjugate.lcsTerm_conj {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (h : IsSLConjugate L M) (k : ℕ) :
    IsSLConjugate (lcsTerm L k) (lcsTerm M k) := by
  rw [isSLConjugate_def] at h ⊢
  obtain ⟨g, rfl⟩ := h
  exact ⟨g, (lcsTerm_map_equiv (slConj g) L k).symm⟩

/-! ### Matrix rank, left/right actions on $\mathbb C^n$, and column/row rank -/

/-- The maximum matrix rank attained by elements of `L`. -/
noncomputable def maxMatrixRank {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) : ℕ :=
  sSup {r : ℕ | ∃ X ∈ L, X.val.rank = r}

/-- The minimum matrix rank attained by nonzero elements of `L` (0 if `L = ⊥`). -/
noncomputable def minMatrixRank {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) : ℕ :=
  sInf {r : ℕ | ∃ X ∈ L, X ≠ 0 ∧ X.val.rank = r}

/-- Conjugation by `g ∈ SL(n, ℂ)` preserves matrix rank. -/
theorem rank_slConj {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℂ) (X : sl (Fin n) ℂ) :
    (slConj g X).val.rank = X.val.rank := by
  rw [val_slConj]
  have h1 : IsUnit (g : Matrix (Fin n) (Fin n) ℂ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [g.2]; exact isUnit_one)
  have h2 : IsUnit ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) :=
    (Matrix.isUnit_iff_isUnit_det _).mpr (by rw [g⁻¹.2]; exact isUnit_one)
  have hle1 : ((g : Matrix (Fin n) (Fin n) ℂ) * X.val *
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)).rank ≤
      X.val.rank :=
    le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  have hback : X.val =
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        ((g : Matrix (Fin n) (Fin n) ℂ) * X.val *
          ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) *
        (g : Matrix (Fin n) (Fin n) ℂ) := by
    have hL : ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        (g : Matrix (Fin n) (Fin n) ℂ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    have hR : (g : Matrix (Fin n) (Fin n) ℂ) *
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
    calc X.val = 1 * X.val * 1 := by simp
      _ = (((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
            (g : Matrix (Fin n) (Fin n) ℂ)) * X.val *
            (((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
              (g : Matrix (Fin n) (Fin n) ℂ)) := by rw [hL]
      _ = _ := by simp [Matrix.mul_assoc]
  have hle2 : X.val.rank ≤ ((g : Matrix (Fin n) (Fin n) ℂ) * X.val *
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)).rank := by
    conv_lhs => rw [hback]
    exact le_trans (Matrix.rank_mul_le_left _ _) (Matrix.rank_mul_le_right _ _)
  exact le_antisymm hle1 hle2

/-- Lemma `min/max rank invariance`: maximum and minimum matrix ranks are invariant under
$\mathrm{SL}(n, \mathbb C)$-conjugation. -/
theorem IsSLConjugate.maxMatrixRank_eq {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (h : IsSLConjugate L M) : maxMatrixRank L = maxMatrixRank M := by
  rw [isSLConjugate_def] at h
  obtain ⟨g, rfl⟩ := h
  simp only [maxMatrixRank]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
  constructor
  · rintro ⟨X, hX, rfl⟩
    exact ⟨slConj g X, ⟨X, hX, rfl⟩, rank_slConj g X⟩
  · rintro ⟨_, ⟨X, hX, rfl⟩, rfl⟩
    exact ⟨X, hX, (rank_slConj g X).symm⟩

theorem IsSLConjugate.minMatrixRank_eq {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (h : IsSLConjugate L M) : minMatrixRank L = minMatrixRank M := by
  rw [isSLConjugate_def] at h
  obtain ⟨g, rfl⟩ := h
  simp only [minMatrixRank]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
  constructor
  · rintro ⟨X, hX, hne, rfl⟩
    exact ⟨slConj g X, ⟨X, hX, rfl⟩,
      fun h0 ↦ hne ((slConj g).injective (h0.trans (map_zero _).symm)), rank_slConj g X⟩
  · rintro ⟨_, ⟨X, hX, rfl⟩, hne, rfl⟩
    exact ⟨X, hX, fun h0 ↦ hne (by rw [h0, map_zero]), (rank_slConj g X).symm⟩

/-- The subspace of $\mathbb C^n$ spanned by the left action `{X *ᵥ v | X ∈ L, v ∈ ℂⁿ}` of a
subalgebra `L`. -/
def leftActionSpace {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ {w | ∃ X ∈ L, ∃ v : Fin n → ℂ, X.val.mulVec v = w}

lemma leftActionSpace_def {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) :
    leftActionSpace L = Submodule.span ℂ {w | ∃ X ∈ L, ∃ v : Fin n → ℂ, X.val.mulVec v = w} := by
  rfl

/-- The subspace of $\mathbb C^n$ spanned by the right action `{v ᵥ* X | X ∈ L, v ∈ ℂⁿ}` of a
subalgebra `L`. -/
def rightActionSpace {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) : Submodule ℂ (Fin n → ℂ) :=
  Submodule.span ℂ {w | ∃ X ∈ L, ∃ v : Fin n → ℂ, Matrix.vecMul v X.val = w}

lemma rightActionSpace_def {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) :
    rightActionSpace L =
      Submodule.span ℂ {w | ∃ X ∈ L, ∃ v : Fin n → ℂ, Matrix.vecMul v X.val = w} := by rfl

/-- Definition (`column rank`): dimension of the left-action image of `L` on $\mathbb C^n$. -/
noncomputable def colRank {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) : ℕ :=
  Module.finrank ℂ (leftActionSpace L)

lemma colRank_def {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) :
    colRank L = Module.finrank ℂ (leftActionSpace L) := by rfl

/-- Definition (`row rank`): dimension of the right-action image of `L` on $\mathbb C^n$. -/
noncomputable def rowRank {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) : ℕ :=
  Module.finrank ℂ (rightActionSpace L)

lemma rowRank_def {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) :
    rowRank L = Module.finrank ℂ (rightActionSpace L) := by rfl

/-- Conjugation by `g ∈ SL(n, ℂ)` maps `leftActionSpace L` onto `leftActionSpace (g L g⁻¹)`
via the linear equivalence `Matrix.SpecialLinearGroup.toLin' g`. -/
theorem leftActionSpace_slConj {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℂ)
    (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) :
    (leftActionSpace L).map (Matrix.SpecialLinearGroup.toLin' g).toLinearMap =
      leftActionSpace (L.map (slConj g).toLieHom) := by
  let e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) := Matrix.SpecialLinearGroup.toLin' g
  rw [leftActionSpace, leftActionSpace, Submodule.map_span]
  congr 1
  ext w
  simp only [Set.mem_image, Set.mem_ofPred_eq, LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
  constructor
  · rintro ⟨_, ⟨X, hX, v, rfl⟩, rfl⟩
    refine ⟨slConj g X, ⟨X, hX, rfl⟩, e v, ?_⟩
    change (slConj g X).val.mulVec ((g : Matrix (Fin n) (Fin n) ℂ).mulVec v) =
      (g : Matrix (Fin n) (Fin n) ℂ).mulVec (X.val.mulVec v)
    rw [val_slConj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc,
      Matrix.mul_assoc]
    have hinv : ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        (g : Matrix (Fin n) (Fin n) ℂ) = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
    rw [hinv, Matrix.mul_one]
  · rintro ⟨_, ⟨X, hX, rfl⟩, v, rfl⟩
    refine ⟨X.val.mulVec (e.symm v), ⟨X, hX, e.symm v, rfl⟩, ?_⟩
    change (g : Matrix (Fin n) (Fin n) ℂ).mulVec
        (X.val.mulVec (((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) :
          Matrix (Fin n) (Fin n) ℂ).mulVec v)) =
      (slConj g X).val.mulVec v
    rw [val_slConj, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Lemma `acting on column vectors lemma`: conjugate subalgebras have isomorphic left-action
subspaces and equal column ranks. -/
theorem IsSLConjugate.colRank_eq {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (h : IsSLConjugate L M) : colRank L = colRank M := by
  rw [isSLConjugate_def] at h
  obtain ⟨g, rfl⟩ := h
  rw [colRank, colRank, ← leftActionSpace_slConj g L]
  exact ((Matrix.SpecialLinearGroup.toLin' g).submoduleMap (leftActionSpace L)).finrank_eq

/-- Lemma `acting on row vectors lemma`: conjugate subalgebras have isomorphic right-action
subspaces and equal row ranks. -/
theorem IsSLConjugate.rowRank_eq {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (h : IsSLConjugate L M) : rowRank L = rowRank M := by
  rw [isSLConjugate_def] at h
  obtain ⟨g, rfl⟩ := h
  let e : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ) :=
    Matrix.SpecialLinearGroup.toLin' (g⁻¹).transpose
  have he_apply : ∀ v : Fin n → ℂ, e v =
      Matrix.vecMul v ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
    intro v
    change ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).transpose.mulVec
      v = _
    rw [Matrix.mulVec_transpose]
  have hinvL : ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
      (g : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one]
  have hinvR : (g : Matrix (Fin n) (Fin n) ℂ) *
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = 1 := by
    rw [← Matrix.SpecialLinearGroup.coe_mul, mul_inv_cancel, Matrix.SpecialLinearGroup.coe_one]
  have he_symm_apply : ∀ v : Fin n → ℂ, e.symm v =
      Matrix.vecMul v (g : Matrix (Fin n) (Fin n) ℂ) := by
    intro v
    apply e.injective
    rw [e.apply_symm_apply, he_apply, Matrix.vecMul_vecMul, hinvR, Matrix.vecMul_one]
  have hmap : (rightActionSpace L).map e.toLinearMap =
      rightActionSpace (L.map (slConj g).toLieHom) := by
    rw [rightActionSpace, rightActionSpace, Submodule.map_span]
    congr 1
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
    constructor
    · rintro ⟨_, ⟨X, hX, v, rfl⟩, rfl⟩
      refine ⟨slConj g X, ⟨X, hX, rfl⟩, e v, ?_⟩
      change Matrix.vecMul (e v) (slConj g X).val = e (Matrix.vecMul v X.val)
      rw [he_apply, he_apply, val_slConj, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
      have hmul : ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
            ((g : Matrix (Fin n) (Fin n) ℂ) * X.val *
              ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) =
          X.val * ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
        rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hinvL, Matrix.one_mul]
      rw [hmul]
    · rintro ⟨_, ⟨X, hX, rfl⟩, v, rfl⟩
      refine ⟨Matrix.vecMul (e.symm v) X.val, ⟨X, hX, e.symm v, rfl⟩, ?_⟩
      change e (Matrix.vecMul (e.symm v) X.val) = Matrix.vecMul v (slConj g X).val
      rw [he_apply, he_symm_apply, val_slConj, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul]
      simp [Matrix.mul_assoc]
  rw [rowRank, rowRank, ← hmap]
  exact (e.submoduleMap (rightActionSpace L)).finrank_eq

/-- Corollary `Derived Series Left and row rank`: column and row ranks of every term of the
derived series and lower central series are conjugacy invariants. -/
theorem IsSLConjugate.derivedTerm_colRank_eq {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (h : IsSLConjugate L M) (k : ℕ) :
    colRank (derivedTerm L k) = colRank (derivedTerm M k) :=
  (h.derivedTerm_conj k).colRank_eq

theorem IsSLConjugate.derivedTerm_rowRank_eq {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (h : IsSLConjugate L M) (k : ℕ) :
    rowRank (derivedTerm L k) = rowRank (derivedTerm M k) :=
  (h.derivedTerm_conj k).rowRank_eq

theorem IsSLConjugate.lcsTerm_colRank_eq {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (h : IsSLConjugate L M) (k : ℕ) :
    colRank (lcsTerm L k) = colRank (lcsTerm M k) :=
  (h.lcsTerm_conj k).colRank_eq

theorem IsSLConjugate.lcsTerm_rowRank_eq {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (h : IsSLConjugate L M) (k : ℕ) :
    rowRank (lcsTerm L k) = rowRank (lcsTerm M k) :=
  (h.lcsTerm_conj k).rowRank_eq

/-! ### Center and adjoint-action rank invariance (Lemmas `conjugation of center` and
`min max rank of adjoint action`) -/

/-- The center of `L` viewed as a Lie subalgebra of $\mathfrak{sl}(n, \mathbb C)$. -/
def centerSub {n : ℕ} (L : LieSubalgebra ℂ (sl (Fin n) ℂ)) : LieSubalgebra ℂ (sl (Fin n) ℂ) :=
  (LieAlgebra.center ℂ L).toLieSubalgebra.map L.incl

lemma mem_centerSub_iff {n : ℕ} {L : LieSubalgebra ℂ (sl (Fin n) ℂ)} {X : sl (Fin n) ℂ} :
    X ∈ centerSub L ↔ X ∈ L ∧ ∀ Y ∈ L, ⁅Y, X⁆ = 0 := by
  simp only [centerSub, LieSubalgebra.mem_map, LieSubalgebra.coe_incl]
  constructor
  · rintro ⟨x, hx, rfl⟩
    refine ⟨x.2, fun Y hY ↦ ?_⟩
    have h0 : ⁅(⟨Y, hY⟩ : L), x⁆ = 0 := (LieModule.mem_maxTrivSubmodule ℂ L L x).mp hx ⟨Y, hY⟩
    exact congrArg Subtype.val h0
  · rintro ⟨hXL, hcomm⟩
    refine ⟨⟨X, hXL⟩, ?_, rfl⟩
    change (⟨X, hXL⟩ : L) ∈ LieModule.maxTrivSubmodule ℂ L L
    rw [LieModule.mem_maxTrivSubmodule]
    intro y
    exact Subtype.ext (hcomm y.1 y.2)

/-- Lemma `conjugation of center`: if `L` and `M` are conjugate by `g`, then `slConj g` sends
the center of `L` onto the center of `M`. -/
theorem slConj_centerSub {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    {g : Matrix.SpecialLinearGroup (Fin n) ℂ} (hg : L.map (slConj g).toLieHom = M) :
    (centerSub L).map (slConj g).toLieHom = centerSub M := by
  ext Z
  simp only [LieSubalgebra.mem_map, LieEquiv.coe_toLieHom, mem_centerSub_iff]
  constructor
  · rintro ⟨X, ⟨hXL, hcomm⟩, rfl⟩
    refine ⟨by rw [← hg]; exact ⟨X, hXL, rfl⟩, fun Y hYM ↦ ?_⟩
    rw [← hg] at hYM
    rcases hYM with ⟨W, hWL, rfl⟩
    change ⁅slConj g W, slConj g X⁆ = 0
    rw [← LieEquiv.map_lie, hcomm W hWL, map_zero]
  · rintro ⟨hZM, hcomm⟩
    have hZ' := hZM
    rw [← hg] at hZ'
    rcases hZ' with ⟨X, hXL, rfl⟩
    refine ⟨X, ⟨hXL, fun W hWL ↦ ?_⟩, rfl⟩
    have hWM : slConj g W ∈ M := by rw [← hg]; exact ⟨W, hWL, rfl⟩
    have h0 : ⁅slConj g W, slConj g X⁆ = 0 := hcomm (slConj g W) hWM
    rw [← LieEquiv.map_lie] at h0
    exact (slConj g).injective (h0.trans (map_zero _).symm)

theorem IsSLConjugate.centerSub_conj {n : ℕ} {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)}
    (h : IsSLConjugate L M) : IsSLConjugate (centerSub L) (centerSub M) := by
  rw [isSLConjugate_def] at h ⊢
  obtain ⟨g, hg⟩ := h
  exact ⟨g, slConj_centerSub hg⟩

/-- The image of $\mathrm{ad}(X)$ acting on `M`, as a submodule of $\mathfrak{sl}(n, \mathbb C)$. -/
def adImage {n : ℕ} (X : sl (Fin n) ℂ) (M : LieSubalgebra ℂ (sl (Fin n) ℂ)) :
    Submodule ℂ (sl (Fin n) ℂ) where
  carrier := {Z | ∃ Y ∈ M, ⁅X, Y⁆ = Z}
  add_mem' := by
    rintro _ _ ⟨Y₁, h1, rfl⟩ ⟨Y₂, h2, rfl⟩
    exact ⟨Y₁ + Y₂, M.add_mem h1 h2, by rw [lie_add]⟩
  zero_mem' := ⟨0, M.zero_mem, by simp⟩
  smul_mem' := by
    rintro c _ ⟨Y, hY, rfl⟩
    exact ⟨c • Y, M.smul_mem c hY, by rw [lie_smul]⟩

/-- Maximum matrix rank in `adImage X M`. -/
noncomputable def maxAdRank {n : ℕ} (X : sl (Fin n) ℂ) (M : LieSubalgebra ℂ (sl (Fin n) ℂ)) : ℕ :=
  sSup {r : ℕ | ∃ Y ∈ M, (⁅X, Y⁆ : sl (Fin n) ℂ).val.rank = r}

/-- Minimum matrix rank of nonzero elements in `adImage X M`. -/
noncomputable def minAdRank {n : ℕ} (X : sl (Fin n) ℂ) (M : LieSubalgebra ℂ (sl (Fin n) ℂ)) : ℕ :=
  sInf {r : ℕ | ∃ Y ∈ M, ⁅X, Y⁆ ≠ 0 ∧ (⁅X, Y⁆ : sl (Fin n) ℂ).val.rank = r}

/-- Lemma `min max rank of adjoint action`: conjugating `(X, M)` by `g ∈ SL(n, ℂ)` preserves
both `maxAdRank` and `minAdRank`. -/
theorem maxAdRank_slConj {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℂ) (X : sl (Fin n) ℂ)
    (M : LieSubalgebra ℂ (sl (Fin n) ℂ)) :
    maxAdRank (slConj g X) (M.map (slConj g).toLieHom) = maxAdRank X M := by
  simp only [maxAdRank]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
  constructor
  · rintro ⟨_, ⟨Y, hY, rfl⟩, rfl⟩
    exact ⟨Y, hY, by rw [← LieEquiv.map_lie, rank_slConj]⟩
  · rintro ⟨Y, hY, rfl⟩
    exact ⟨slConj g Y, ⟨Y, hY, rfl⟩, by rw [← LieEquiv.map_lie, rank_slConj]⟩

theorem minAdRank_slConj {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℂ) (X : sl (Fin n) ℂ)
    (M : LieSubalgebra ℂ (sl (Fin n) ℂ)) :
    minAdRank (slConj g X) (M.map (slConj g).toLieHom) = minAdRank X M := by
  simp only [minAdRank]
  congr 1
  ext r
  simp only [Set.mem_ofPred_eq, LieSubalgebra.mem_map, LieEquiv.coe_toLieHom]
  constructor
  · rintro ⟨_, ⟨Y, hY, rfl⟩, hne, rfl⟩
    refine ⟨Y, hY, fun h0 ↦ hne (by rw [← LieEquiv.map_lie, h0, map_zero]),
      by rw [← LieEquiv.map_lie, rank_slConj]⟩
  · rintro ⟨Y, hY, hne, rfl⟩
    refine ⟨slConj g Y, ⟨Y, hY, rfl⟩, ?_, by rw [← LieEquiv.map_lie, rank_slConj]⟩
    intro h0
    rw [← LieEquiv.map_lie] at h0
    exact hne ((slConj g).injective (h0.trans (map_zero _).symm))

/-! ### Section 2.4: Matrix-entry conjugacy lemmas -/

/-- Entrywise formula for `g * E_{kl} * g⁻¹`. -/
theorem val_slConj_eMat_apply {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℂ)
    {k l : Fin n} (hkl : k ≠ l) (a b : Fin n) :
    (slConj g (eMat k l hkl)).val a b =
      (g : Matrix (Fin n) (Fin n) ℂ) a k *
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) l b := by
  rw [val_slConj, Matrix.mul_apply]
  have hinner : ∀ c : Fin n,
      ((g : Matrix (Fin n) (Fin n) ℂ) * (eMat k l hkl).val) a c =
        if l = c then (g : Matrix (Fin n) (Fin n) ℂ) a k else 0 := by
    intro c
    rw [Matrix.mul_apply]
    simp_rw [val_eMat_apply]
    by_cases hlc : l = c
    · subst hlc
      rw [Finset.sum_eq_single k]
      · simp
      · intro r _ hrk
        simp [hrk.symm]
      · intro h; exact absurd (Finset.mem_univ _) h
    · simp only [hlc, ↓reduceIte]
      refine Finset.sum_eq_zero fun r _ ↦ ?_
      simp
  simp_rw [hinner]
  rw [Finset.sum_eq_single l]
  · simp
  · intro c _ hcl; simp [hcl.symm]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Entrywise formula for `g * H_{pq} * g⁻¹`. -/
theorem val_slConj_hMat_apply {n : ℕ} (g : Matrix.SpecialLinearGroup (Fin n) ℂ)
    (p q a b : Fin n) :
    (slConj g (hMat p q)).val a b =
      (g : Matrix (Fin n) (Fin n) ℂ) a p *
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) p b -
      (g : Matrix (Fin n) (Fin n) ℂ) a q *
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) q b := by
  rw [val_slConj, val_hMat, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
  have hsingle : ∀ r : Fin n,
      ((g : Matrix (Fin n) (Fin n) ℂ) * Matrix.single r r (1 : ℂ) *
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) a b =
        (g : Matrix (Fin n) (Fin n) ℂ) a r *
          ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) r b := by
    intro r
    rw [Matrix.mul_apply]
    have hinner : ∀ c : Fin n,
        ((g : Matrix (Fin n) (Fin n) ℂ) * Matrix.single r r (1 : ℂ)) a c =
          if r = c then (g : Matrix (Fin n) (Fin n) ℂ) a r else 0 := by
      intro c
      rw [Matrix.mul_apply]
      simp_rw [Matrix.single_apply]
      by_cases hrc : r = c
      · subst hrc
        rw [Finset.sum_eq_single r]
        · simp
        · intro x _ hxr
          simp [hxr.symm]
        · intro h; exact absurd (Finset.mem_univ _) h
      · simp only [hrc, ↓reduceIte]
        refine Finset.sum_eq_zero fun x _ ↦ ?_
        simp
    simp_rw [hinner]
    rw [Finset.sum_eq_single r]
    · simp
    · intro c _ hcr; simp [hcr.symm]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [hsingle p, hsingle q]

/-- Lemma (Conjugacy for `E_{ij}`): if `g * E_{kl} * g⁻¹` is strictly upper-triangular, then the
last-row entry `g (n - 1) k` must vanish (for `n ≥ 1`). -/
theorem slConj_eMat_last_row_zero {n : ℕ} (hn : 1 ≤ n)
    (g : Matrix.SpecialLinearGroup (Fin n) ℂ) {k l : Fin n} (hkl : k ≠ l)
    (hsu : slConj g (eMat k l hkl) ∈ strictlyUpperSL n) :
    (g : Matrix (Fin n) (Fin n) ℂ) ⟨n - 1, by omega⟩ k = 0 := by
  let last : Fin n := ⟨n - 1, by omega⟩
  have hrow0 : ∀ b : Fin n,
      (g : Matrix (Fin n) (Fin n) ℂ) last k *
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) l b = 0 := by
    intro b
    rw [← val_slConj_eMat_apply g hkl last b]
    exact mem_strictlyUpperSL_iff.mp hsu last b (by simp [last, Fin.le_def]; omega)
  have hex : ∃ b : Fin n,
      ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) l b ≠ 0 := by
    by_contra hall
    push Not at hall
    have hmul : (((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) *
        (g : Matrix (Fin n) (Fin n) ℂ)) l l = 1 := by
      rw [← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel, Matrix.SpecialLinearGroup.coe_one,
        Matrix.one_apply_eq]
    rw [Matrix.mul_apply] at hmul
    have h0 : ∑ b : Fin n,
        ((g⁻¹ : Matrix.SpecialLinearGroup (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) l b *
          (g : Matrix (Fin n) (Fin n) ℂ) b l = 0 :=
      Finset.sum_eq_zero fun b _ ↦ by rw [hall b, zero_mul]
    rw [h0] at hmul
    exact zero_ne_one hmul
  rcases hex with ⟨b, hb⟩
  exact (mul_eq_zero.mp (hrow0 b)).resolve_right hb

/-- Lemma `conjugacy of h_pq`: let `L, M ≤ upperSL n` (with `n ≥ 1`). Suppose `L` has an element
whose `(n - 1, n - 1)` diagonal entry is nonzero (e.g. `H_{a, n-1}`), while every `Y ∈ M` splits
into `diagPart Y` and `strictUpperPart Y` inside `M`, and `diagPart Y` is a linear combination of
`H_{pq}` whose indices `p, q` each appear as the row index of some `E_{p, j}, E_{q, k} ∈ M`. Then
`L` and `M` are not $\mathrm{SL}(n, \mathbb C)$-conjugate. -/
theorem not_isSLConjugate_of_last_diag_entry {n : ℕ} (hn : 1 ≤ n)
    {L M : LieSubalgebra ℂ (sl (Fin n) ℂ)} (hL : L ≤ upperSL n) (hM : M ≤ upperSL n)
    (hL_diag : ∃ X ∈ L, X.val ⟨n - 1, by omega⟩ ⟨n - 1, by omega⟩ ≠ 0)
    (hM_split : ∀ Y ∈ M, diagPart Y ∈ M)
    (hM_row : ∀ Y ∈ M,
      ∃ (S : Finset (Fin n × Fin n)) (c : Fin n × Fin n → ℂ),
        diagPart Y = ∑ pq ∈ S, c pq • hMat pq.1 pq.2 ∧
        ∀ pq ∈ S, (∃ j : Fin n, ∃ h : pq.1 < j, eMat pq.1 j (ne_of_lt h) ∈ M) ∧
                  (∃ k : Fin n, ∃ h : pq.2 < k, eMat pq.2 k (ne_of_lt h) ∈ M)) :
    ¬ IsSLConjugate L M := by
  intro hconj
  have hsym := hconj.symm
  rw [isSLConjugate_def] at hsym
  obtain ⟨g, hg⟩ := hsym
  let last : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨X, hXL, hXne⟩ := hL_diag
  have hXmap : X ∈ M.map (slConj g).toLieHom := by rw [hg]; exact hXL
  rcases hXmap with ⟨Y, hYM, hYX⟩
  have hg_zero : ∀ r : Fin n, (∃ j : Fin n, ∃ h : r < j, eMat r j (ne_of_lt h) ∈ M) →
      (g : Matrix (Fin n) (Fin n) ℂ) last r = 0 := by
    rintro r ⟨j, hrj, hmem⟩
    have hsu := (slConj_eMat_mem_strictlyUpperSL hL hg hrj hmem).2
    exact slConj_eMat_last_row_zero hn g (ne_of_lt hrj) hsu
  have hdiagM : diagPart Y ∈ M := hM_split Y hYM
  have hsuM : strictUpperPart Y ∈ M := by
    rw [strictUpperPart_def]
    exact M.sub_mem hYM hdiagM
  have hsu_nil : IsNilpotent (strictUpperPart Y).val :=
    (isNilpotent_iff_mem_strictlyUpperSL (hM hsuM)).mpr
      (strictUpperPart_mem_strictlyUpperSL (hM hYM))
  have hsu_conj_mem : slConj g (strictUpperPart Y) ∈ L := by
    rw [← hg]; exact ⟨strictUpperPart Y, hsuM, rfl⟩
  have hsu_conj : slConj g (strictUpperPart Y) ∈ strictlyUpperSL n :=
    (isNilpotent_iff_mem_strictlyUpperSL (hL hsu_conj_mem)).mp
      ((isNilpotent_slConj g _).mpr hsu_nil)
  have hsu_last : (slConj g (strictUpperPart Y)).val last last = 0 :=
    mem_strictlyUpperSL_iff.mp hsu_conj last last le_rfl
  obtain ⟨S, c, hdiag_eq, hS⟩ := hM_row Y hYM
  have hdiag_last : (slConj g (diagPart Y)).val last last = 0 := by
    rw [hdiag_eq, map_sum]
    have hsum_val : ∀ (T : Finset (Fin n × Fin n)) (f : Fin n × Fin n → sl (Fin n) ℂ),
        (∑ pq ∈ T, f pq).val last last = ∑ pq ∈ T, (f pq).val last last := by
      intro T f
      classical
      induction T using Finset.induction_on with
      | empty => simp
      | insert a T ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, AddSubmonoid.coe_add, Matrix.add_apply, ih]
    rw [hsum_val]
    refine Finset.sum_eq_zero fun pq hpq ↦ ?_
    rw [map_smul, SetLike.val_smul, Matrix.smul_apply, smul_eq_mul, val_slConj_hMat_apply]
    have hp0 := hg_zero pq.1 (hS pq hpq).1
    have hq0 := hg_zero pq.2 (hS pq hpq).2
    rw [hp0, hq0]; ring
  have hYsplit : Y = diagPart Y + strictUpperPart Y := (diagPart_add_strictUpperPart Y).symm
  have hXlast : X.val last last = 0 := by
    have hYX' : slConj g Y = X := hYX
    rw [← hYX', hYsplit, map_add, AddSubmonoid.coe_add, Matrix.add_apply, hdiag_last, hsu_last,
      add_zero]
  exact hXne hXlast

end

end Papers.arxiv_2406_17833
