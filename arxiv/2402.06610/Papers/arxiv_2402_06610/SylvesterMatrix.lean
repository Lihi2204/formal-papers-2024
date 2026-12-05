module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hoon Hong, Irina A. Kogan, "Equi-affine
   minimal-degree moving frames for polynomial curves", arXiv:2402.06610 (v2),
   https://arxiv.org/abs/2402.06610. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2402_06610.Defs

import Mathlib.Algebra.Polynomial.Degree.Support
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.LinearAlgebra.StdBasis

/-!
# Sylvester-Type Matrix and Bounded-Degree Polynomial Vector Isomorphism

Formalization of Appendix 6.1 (`ssect-A`) and Appendix 6.2 (`ssect-iso`) of Hong and Kogan
(`arXiv:2402.06610v2`), using standard Lean axioms only.

## Main declarations

- `coeffMatrix`, `sylvesterMatrix`: coefficient matrix `V` (`eq-a`) and Sylvester-type matrix
  `A ∈ K^{(2d+1) × n(d+1)}` (`eq-A`) of a polynomial vector `v : Fin n → K[X]`.
- `IsPivotalCol`, `pivotalIndices`, `nonPivotalIndices`: pivotal and non-pivotal column indices
  of a matrix `N`, with linear-combination, linear-independence, and rank characterizations.
- `lem_periodic`, `lem_periodic_comb`: periodicity of non-pivotal columns and column-shift
  linear combinations (`periodic`, `eq-periodic`).
- `basicNonPivotalIndices`, `mem_basicNonPivotalIndices_iff_min`: basic non-pivotal indices
  (`def-bnp`) and equivalence with minimal non-pivotal indices in each residue class mod `n`.
- `lem_card`: `(basicNonPivotalIndices (sylvesterMatrix v d)).card = n - 1` (`lem-card`).
- `sharpVec`, `flatVec`, `sharpScalar`, `flatScalar`, `monomialBlockMatrix`, `polyVecLe`,
  `polyVecLeEquiv`, `lem_aA`: explicit isomorphism `K[t]^n_d ≃ₗ[K] K^{n(d+1)}` and intertwining
  of `⟨v, ·⟩` with multiplication by `sylvesterMatrix v d` (`lem-aA`).
- `lem_rank`: direct proof in `K[X]` that `(sylvesterMatrix v d).rank = 2 * d + 1` when
  `vecDeg v = d` and `vecGcd v = 1` (`lem-rank`).

## Source correspondence

Corresponds to `arXiv:2402.06610v2` (`arXiv-2024-07-11.tex`), `\label{eq-a}`, `\label{eq-A}`,
`\label{periodic}`, `\label{eq-periodic}`, `\label{def-bnp}`, `\label{lem-card}`,
`\label{lem-rank}`, `\label{ssect-iso}`, `\label{lem-aA}`, `\label{eq-aA}`.

-/

public section

namespace Papers.arxiv_2402_06610

open Polynomial Matrix

noncomputable section

section IndexingHelpers

lemma mod_lt_of_lt_mul {n m j : ℕ} (hj : j < n * m) : j % n < n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hj
  · exact Nat.mod_lt j hn

lemma div_lt_of_lt_mul {n m j : ℕ} (hj : j < n * m) : j / n < m := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp at hj
  · exact Nat.div_lt_of_lt_mul hj

lemma mul_add_lt_mul {n m a b : ℕ} (ha : a < m) (hb : b < n) : a * n + b < n * m := by
  calc
    a * n + b < a * n + n := Nat.add_lt_add_left hb (a * n)
    _ = (a + 1) * n := by ring
    _ ≤ m * n := Nat.mul_le_mul_right n ha
    _ = n * m := Nat.mul_comm m n

private def blockEquiv (n d : ℕ) : Fin (d + 1) × Fin n ≃ Fin (n * (d + 1)) where
  toFun p := ⟨p.1.1 * n + p.2.1, mul_add_lt_mul p.1.2 p.2.2⟩
  invFun j := (⟨j.1 / n, div_lt_of_lt_mul j.2⟩, ⟨j.1 % n, mod_lt_of_lt_mul j.2⟩)
  left_inv p := by
    ext
    · dsimp
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt p.2.2),
        Nat.div_eq_of_lt p.2.2, zero_add]
    · dsimp
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt p.2.2]
  right_inv j := by
    ext
    dsimp
    rw [mul_comm (j.1 / n) n, Nat.div_add_mod]

end IndexingHelpers

section SylvesterDef

variable {K : Type*} [Field K]

/-- The `n × (d + 1)` coefficient matrix `V` of `v : Fin n → K[X]` (`eq-a`), whose `(i, m)`
entry is `(v i).coeff m`. -/
def coeffMatrix {n : ℕ} (v : Fin n → K[X]) (d : ℕ) : Matrix (Fin n) (Fin (d + 1)) K :=
  fun i m ↦ (v i).coeff m.1

theorem coeffMatrix_def {n : ℕ} (v : Fin n → K[X]) (d : ℕ) :
    coeffMatrix v d = fun i m ↦ (v i).coeff m.1 := by
  unfold coeffMatrix
  rfl

@[simp]
lemma coeffMatrix_apply {n : ℕ} (v : Fin n → K[X]) (d : ℕ) (i : Fin n) (m : Fin (d + 1)) :
    coeffMatrix v d i m = (v i).coeff m.1 := by
  unfold coeffMatrix
  rfl

/-- The `(2 * d + 1) × n * (d + 1)` Sylvester-type matrix `A` associated to `v : Fin n → K[X]`
and degree bound `d` (`eq-A`). -/
def sylvesterMatrix {n : ℕ} [NeZero n] (v : Fin n → K[X]) (d : ℕ) :
    Matrix (Fin (2 * d + 1)) (Fin (n * (d + 1))) K :=
  fun i j ↦
    if j.1 / n ≤ i.1 then
      (v ⟨j.1 % n, Nat.mod_lt j.1 (NeZero.pos n)⟩).coeff (i.1 - j.1 / n)
    else 0

theorem sylvesterMatrix_def {n : ℕ} [NeZero n] (v : Fin n → K[X]) (d : ℕ) :
    sylvesterMatrix v d = fun i j ↦
      if j.1 / n ≤ i.1 then
        (v ⟨j.1 % n, Nat.mod_lt j.1 (NeZero.pos n)⟩).coeff (i.1 - j.1 / n)
      else 0 := by
  unfold sylvesterMatrix
  rfl

@[simp]
lemma sylvesterMatrix_apply {n : ℕ} [NeZero n] (v : Fin n → K[X]) (d : ℕ)
    (i : Fin (2 * d + 1)) (j : Fin (n * (d + 1))) :
    sylvesterMatrix v d i j =
      if j.1 / n ≤ i.1 then
        (v ⟨j.1 % n, Nat.mod_lt j.1 (NeZero.pos n)⟩).coeff (i.1 - j.1 / n)
      else 0 := by
  unfold sylvesterMatrix
  rfl

lemma sylvesterMatrix_apply_block {n : ℕ} [NeZero n] (v : Fin n → K[X]) (d : ℕ)
    (i : Fin (2 * d + 1)) (m : Fin (d + 1)) (r : Fin n) :
    sylvesterMatrix v d i ⟨m.1 * n + r.1, mul_add_lt_mul m.2 r.2⟩ =
      if m.1 ≤ i.1 then (v r).coeff (i.1 - m.1) else 0 := by
  have hdiv : (m.1 * n + r.1) / n = m.1 := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (NeZero.pos n), Nat.div_eq_of_lt r.2, zero_add]
  have hmod : (m.1 * n + r.1) % n = r.1 := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
  rw [sylvesterMatrix_apply]
  simp only [hdiv, hmod, Fin.eta]

end SylvesterDef

section PivotalColumns

variable {K : Type*} [Field K]

/-- Column `j` of `N` is pivotal if it does not lie in the `K`-linear span of the strictly
preceding columns (`m < j`). -/
def IsPivotalCol {r c : ℕ} (N : Matrix (Fin r) (Fin c) K) (j : Fin c) : Prop :=
  (fun i ↦ N i j) ∉
    Submodule.span K (Set.image (fun m : Fin c ↦ fun i ↦ N i m) { m : Fin c | m < j })

theorem isPivotalCol_def {r c : ℕ} (N : Matrix (Fin r) (Fin c) K) (j : Fin c) :
    IsPivotalCol N j ↔
      (fun i ↦ N i j) ∉
        Submodule.span K (Set.image (fun m : Fin c ↦ fun i ↦ N i m) { m : Fin c | m < j }) := by
  unfold IsPivotalCol
  rfl

/-- Finset of pivotal column indices of `N`. -/
def pivotalIndices {r c : ℕ} (N : Matrix (Fin r) (Fin c) K) : Finset (Fin c) :=
  @Finset.filter (Fin c) (IsPivotalCol N) (Classical.decPred _) Finset.univ

@[simp]
lemma mem_pivotalIndices {r c : ℕ} (N : Matrix (Fin r) (Fin c) K) (j : Fin c) :
    j ∈ pivotalIndices N ↔ IsPivotalCol N j := by
  unfold pivotalIndices
  rw [@Finset.mem_filter _ _ (Classical.decPred _)]
  simp only [Finset.mem_univ, true_and]

/-- Finset of non-pivotal column indices of `N`. -/
def nonPivotalIndices {r c : ℕ} (N : Matrix (Fin r) (Fin c) K) : Finset (Fin c) :=
  Finset.univ \ pivotalIndices N

@[simp]
lemma mem_nonPivotalIndices {r c : ℕ} (N : Matrix (Fin r) (Fin c) K) (j : Fin c) :
    j ∈ nonPivotalIndices N ↔ ¬ IsPivotalCol N j := by
  unfold nonPivotalIndices
  simp only [Finset.mem_sdiff, Finset.mem_univ, mem_pivotalIndices, true_and]

lemma mem_pivotal_or_nonPivotal {r c : ℕ} (N : Matrix (Fin r) (Fin c) K) (j : Fin c) :
    j ∈ pivotalIndices N ∨ j ∈ nonPivotalIndices N := by
  rw [mem_pivotalIndices, mem_nonPivotalIndices]
  exact em (IsPivotalCol N j)

lemma col_mem_span_pivotal_le {r c : ℕ} (N : Matrix (Fin r) (Fin c) K) :
    ∀ k : Fin c,
      N.col k ∈ Submodule.span K (N.col '' { m : Fin c | m ∈ pivotalIndices N ∧ m ≤ k }) := by
  intro k
  have hind : ∀ idx : ℕ, ∀ hk : idx < c,
      N.col ⟨idx, hk⟩ ∈
        Submodule.span K (N.col '' { m : Fin c | m ∈ pivotalIndices N ∧ m ≤ ⟨idx, hk⟩ }) := by
    intro idx
    induction idx using Nat.strong_induction_on with
    | ind idx ih =>
      intro hk
      let j : Fin c := ⟨idx, hk⟩
      by_cases hp : j ∈ pivotalIndices N
      · exact Submodule.subset_span ⟨j, ⟨hp, le_rfl⟩, rfl⟩
      · have hnot : ¬ IsPivotalCol N j := by rwa [← mem_pivotalIndices]
        rw [isPivotalCol_def, not_not] at hnot
        have hsub : Submodule.span K (N.col '' { m : Fin c | m < j }) ≤
            Submodule.span K (N.col '' { m : Fin c | m ∈ pivotalIndices N ∧ m ≤ j }) := by
          rw [Submodule.span_le]
          rintro _ ⟨m, hm, rfl⟩
          refine Submodule.span_mono (Set.image_mono ?_) (ih m.1 hm m.2)
          intro x hx
          exact ⟨hx.1, le_trans hx.2 (le_of_lt hm)⟩
        exact hsub hnot
  simpa using hind k.1 k.2

lemma nonPivotalCol_mem_span_pivotal_lt {r c : ℕ} (N : Matrix (Fin r) (Fin c) K)
    {j : Fin c} (hj : j ∈ nonPivotalIndices N) :
    N.col j ∈ Submodule.span K (N.col '' { m : Fin c | m ∈ pivotalIndices N ∧ m < j }) := by
  rw [mem_nonPivotalIndices, isPivotalCol_def, not_not] at hj
  have hsub : Submodule.span K (N.col '' { m : Fin c | m < j }) ≤
      Submodule.span K (N.col '' { m : Fin c | m ∈ pivotalIndices N ∧ m < j }) := by
    rw [Submodule.span_le]
    rintro _ ⟨m, hm, rfl⟩
    refine Submodule.span_mono (Set.image_mono ?_) (col_mem_span_pivotal_le N m)
    intro x hx
    exact ⟨hx.1, lt_of_le_of_lt hx.2 hm⟩
  exact hsub hj

theorem exists_linearComb_pivotal_of_nonPivotal {r c : ℕ} (N : Matrix (Fin r) (Fin c) K)
    {j : Fin c} (hj : j ∈ nonPivotalIndices N) :
    ∃ α : Fin c → K,
      (∀ m, α m ≠ 0 → m ∈ pivotalIndices N ∧ m < j) ∧
      N.col j = ∑ m ∈ (pivotalIndices N).filter (· < j), α m • N.col m := by
  classical
  have hmem := nonPivotalCol_mem_span_pivotal_lt N hj
  have himg : N.col '' { m : Fin c | m ∈ pivotalIndices N ∧ m < j } =
      Set.range (fun m : ((pivotalIndices N).filter (· < j)) ↦ N.col m.1) := by
    ext x
    simp only [Set.mem_image, Set.mem_ofPred_eq, Set.mem_range, Subtype.exists,
      Finset.mem_filter, exists_prop]
  rw [himg, Finsupp.mem_span_range_iff_exists_finsupp] at hmem
  rcases hmem with ⟨f, hf⟩
  let α : Fin c → K := fun m ↦
    if hm : m ∈ (pivotalIndices N).filter (· < j) then f ⟨m, hm⟩ else 0
  refine ⟨α, ?_, ?_⟩
  · intro m hm
    by_cases h : m ∈ (pivotalIndices N).filter (· < j)
    · exact Finset.mem_filter.mp h
    · exfalso
      apply hm
      dsimp [α]
      exact dite_eq_right_iff.mpr fun h' ↦ absurd h' h
  · rw [← hf, Finsupp.sum_fintype f (fun i a ↦ a • N.col i.1) (fun _ ↦ zero_smul K _),
      ← Finset.sum_coe_sort ((pivotalIndices N).filter (· < j))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp [α]
    split_ifs with h
    · rfl
    · exact absurd m.2 h

theorem span_pivotalIndices_eq_span_cols {r c : ℕ} (N : Matrix (Fin r) (Fin c) K) :
    Submodule.span K (Set.range (fun j : pivotalIndices N ↦ N.col j.1)) =
      Submodule.span K (Set.range N.col) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact Submodule.subset_span ⟨j.1, rfl⟩
  · rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    refine Submodule.span_mono ?_ (col_mem_span_pivotal_le N k)
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨⟨m, hm.1⟩, rfl⟩

theorem linearIndependent_pivotalIndices {r c : ℕ} (N : Matrix (Fin r) (Fin c) K) :
    LinearIndependent K (fun j : pivotalIndices N ↦ N.col j.1) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg j
  by_contra hgj
  let s : Finset (pivotalIndices N) := Finset.univ.filter (fun x ↦ g x ≠ 0)
  have hs : s.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hgj⟩⟩
  rcases Finset.exists_max_image s (fun x ↦ x.1.1) hs with ⟨j₀, hj₀, hmax⟩
  have hj₀_ne : g j₀ ≠ 0 := (Finset.mem_filter.mp hj₀).2
  have hcol : N.col j₀.1 = ∑ x ∈ s.erase j₀, (- (g j₀)⁻¹ * g x) • N.col x.1 := by
    have hsum_s : ∑ x ∈ s, g x • N.col x.1 = 0 := by
      rw [← hg]
      refine Finset.sum_subset (f := fun x : pivotalIndices N ↦ g x • N.col x.1)
        (Finset.subset_univ s) fun x _ hxs ↦ ?_
      have hxg : g x = 0 := by
        by_contra hne
        exact hxs (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hne⟩)
      simp [hxg]
    have hsplit : g j₀ • N.col j₀.1 + ∑ x ∈ s.erase j₀, g x • N.col x.1 = 0 := by
      rwa [Finset.add_sum_erase s (fun x ↦ g x • N.col x.1) hj₀]
    have hneg : g j₀ • N.col j₀.1 = - ∑ x ∈ s.erase j₀, g x • N.col x.1 :=
      eq_neg_of_add_eq_zero_left hsplit
    calc
      N.col j₀.1 = (g j₀)⁻¹ • (g j₀ • N.col j₀.1) := by
            rw [smul_smul, inv_mul_cancel₀ hj₀_ne, one_smul]
      _ = (g j₀)⁻¹ • (- ∑ x ∈ s.erase j₀, g x • N.col x.1) := by rw [hneg]
      _ = ∑ x ∈ s.erase j₀, (- (g j₀)⁻¹ * g x) • N.col x.1 := by
            rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun x _ ↦ ?_
            rw [smul_smul, ← neg_smul, neg_mul]
  have hmem : N.col j₀.1 ∈
      Submodule.span K (Set.image (fun m : Fin c ↦ fun i ↦ N i m) { m : Fin c | m < j₀.1 }) := by
    rw [hcol]
    refine Submodule.sum_mem _ fun x hx ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    refine ⟨x.1, ?_, rfl⟩
    rcases Finset.mem_erase.mp hx with ⟨hne, hxs⟩
    have hle : x.1.1 ≤ j₀.1.1 := hmax x hxs
    have hval_ne : x.1.1 ≠ j₀.1.1 := fun heq ↦ hne (Subtype.ext (Fin.ext heq))
    exact Nat.lt_of_le_of_ne hle hval_ne
  exact ((mem_pivotalIndices N j₀.1).mp j₀.2) hmem

theorem rank_eq_card_pivotalIndices {r c : ℕ} (N : Matrix (Fin r) (Fin c) K) :
    N.rank = (pivotalIndices N).card := by
  rw [Matrix.rank_eq_finrank_span_cols, ← span_pivotalIndices_eq_span_cols N,
    finrank_span_eq_card (linearIndependent_pivotalIndices N), Fintype.card_coe]

theorem card_pivotalIndices_le {r c : ℕ} (N : Matrix (Fin r) (Fin c) K) :
    (pivotalIndices N).card ≤ r := by
  rw [← rank_eq_card_pivotalIndices]
  exact Matrix.rank_le_height N

theorem span_pivotalIndices_eq_top_of_rank_eq {r c : ℕ} {N : Matrix (Fin r) (Fin c) K}
    (hrank : N.rank = r) :
    Submodule.span K (Set.range (fun j : pivotalIndices N ↦ N.col j.1)) = ⊤ := by
  apply Submodule.eq_top_of_finrank_eq
  rw [finrank_span_eq_card (linearIndependent_pivotalIndices N), Fintype.card_coe,
    ← rank_eq_card_pivotalIndices, hrank, Module.finrank_fin_fun]

end PivotalColumns

private def shiftDownLin (K : Type*) [Field K] (d : ℕ) :
    (Fin (2 * d + 1) → K) →ₗ[K] (Fin (2 * d + 1) → K) where
  toFun x i := if _ : 0 < i.1 then x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩ else 0
  map_add' x y := by
    ext i
    simp only [Pi.add_apply]
    split_ifs <;> simp only [add_zero]
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply]
    split_ifs <;> simp only [smul_zero, RingHom.id_apply]

section PeriodicityAndCard

variable {K : Type*} [Field K]

private lemma shiftDownLin_iterate_apply (d k : ℕ) (x : Fin (2 * d + 1) → K)
    (i : Fin (2 * d + 1)) :
    (shiftDownLin K d)^[k] x i =
      if _ : k ≤ i.1 then x ⟨i.1 - k, Nat.lt_of_le_of_lt (Nat.sub_le i.1 k) i.2⟩ else 0 := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (if _ : 0 < i.1 then
        (shiftDownLin K d)^[k] x ⟨i.1 - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.1 1) i.2⟩
      else 0) = _
    by_cases h0 : 0 < i.1
    · rw [dite_eq_left_iff.mpr fun h ↦ absurd h0 h, ih]
      by_cases hk : k ≤ i.1 - 1
      · have hk1 : k + 1 ≤ i.1 := by omega
        rw [dite_eq_left_iff.mpr fun h ↦ absurd hk h,
          dite_eq_left_iff.mpr fun h ↦ absurd hk1 h]
        congr 1
        ext
        change (i.1 - 1) - k = i.1 - (k + 1)
        omega
      · have hnk1 : ¬ k + 1 ≤ i.1 := by omega
        rw [dite_eq_right_iff.mpr fun h ↦ absurd h hk,
          dite_eq_right_iff.mpr fun h ↦ absurd h hnk1]
    · have hnk1 : ¬ k + 1 ≤ i.1 := by omega
      rw [dite_eq_right_iff.mpr fun h ↦ absurd h h0,
        dite_eq_right_iff.mpr fun h ↦ absurd h hnk1]

private lemma linearMap_iterate_map_sum {M : Type*} [AddCommMonoid M] [Module K M]
    (f : M →ₗ[K] M) (k : ℕ) {ι : Type*} (s : Finset ι) (g : ι → M) :
    f^[k] (∑ i ∈ s, g i) = ∑ i ∈ s, f^[k] (g i) := by
  induction k with
  | zero => simp
  | succ k ih => simp [Function.iterate_succ_apply', map_sum, ih]

private lemma linearMap_iterate_map_smul {M : Type*} [AddCommMonoid M] [Module K M]
    (f : M →ₗ[K] M) (k : ℕ) (c : K) (x : M) :
    f^[k] (c • x) = c • f^[k] x := by
  induction k with
  | zero => simp
  | succ k ih => simp [Function.iterate_succ_apply', map_smul, ih]

private lemma shiftDownLin_iterate_sylvesterMatrix_col {n d : ℕ} [NeZero n]
    (v : Fin n → K[X]) {r : Fin (n * (d + 1))} {k : ℕ}
    (hr : r.1 + k * n < n * (d + 1)) :
    (shiftDownLin K d)^[k] ((sylvesterMatrix v d).col r) =
      (sylvesterMatrix v d).col ⟨r.1 + k * n, hr⟩ := by
  ext i
  rw [shiftDownLin_iterate_apply]
  have hdiv : (r.1 + k * n) / n = r.1 / n + k :=
    Nat.add_mul_div_right r.1 k (NeZero.pos n)
  have hmod : (r.1 + k * n) % n = r.1 % n :=
    Nat.add_mul_mod_self_right r.1 k n
  change (if _ : k ≤ i.1 then
      sylvesterMatrix v d ⟨i.1 - k, Nat.lt_of_le_of_lt (Nat.sub_le i.1 k) i.2⟩ r else 0) =
    sylvesterMatrix v d i ⟨r.1 + k * n, hr⟩
  by_cases hk : k ≤ i.1
  · rw [dite_eq_left_iff.mpr fun h ↦ absurd hk h, sylvesterMatrix_apply, sylvesterMatrix_apply]
    dsimp only
    by_cases hle : r.1 / n + k ≤ i.1
    · have hle1 : r.1 / n ≤ i.1 - k := by omega
      have hle2 : (r.1 + k * n) / n ≤ i.1 := by rwa [hdiv]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd hle1 h,
        ite_eq_left_iff.mpr fun h ↦ absurd hle2 h]
      simp only [hdiv, hmod]
      congr 1
      omega
    · have hnle1 : ¬ r.1 / n ≤ i.1 - k := by omega
      have hnle2 : ¬ (r.1 + k * n) / n ≤ i.1 := by rwa [hdiv]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnle1,
        ite_eq_right_iff.mpr fun h ↦ absurd h hnle2]
  · rw [dite_eq_right_iff.mpr fun h ↦ absurd h hk, sylvesterMatrix_apply]
    have hnle2 : ¬ (r.1 + k * n) / n ≤ i.1 := by
      rw [hdiv]
      exact fun hle ↦ hk (le_trans (Nat.le_add_left k (r.1 / n)) hle)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnle2]

/-- Periodicity of linear combinations of columns of `sylvesterMatrix` (`eq-periodic`). Note that
for the truncated Sylvester matrix `sylvesterMatrix v d`, the shift identity holds unconditionally
for every `v` (in particular whenever `vecDeg v ≤ d`). -/
theorem lem_periodic_comb {n d : ℕ} [NeZero n] (v : Fin n → K[X])
    {j : Fin (n * (d + 1))} {k : ℕ} (hk : j.1 + k * n < n * (d + 1))
    (α : Fin (n * (d + 1)) → K)
    (hcomb : (sylvesterMatrix v d).col j =
      ∑ r ∈ Finset.univ.filter (· < j), α r • (sylvesterMatrix v d).col r) :
    (sylvesterMatrix v d).col ⟨j.1 + k * n, hk⟩ =
      ∑ r ∈ (Finset.univ.filter (· < j)).attach,
        α r.1 • (sylvesterMatrix v d).col
          ⟨r.1.1 + k * n, Nat.lt_trans (Nat.add_lt_add_right
            (Fin.lt_def.mp (Finset.mem_filter.mp r.2).2) (k * n)) hk⟩ := by
  have hlin : (shiftDownLin K d)^[k] ((sylvesterMatrix v d).col j) =
      ∑ r ∈ (Finset.univ.filter (· < j)).attach,
        α r.1 • (shiftDownLin K d)^[k] ((sylvesterMatrix v d).col r.1) := by
    rw [hcomb, ← Finset.sum_attach (Finset.univ.filter (· < j))]
    rw [linearMap_iterate_map_sum]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact linearMap_iterate_map_smul (shiftDownLin K d) k (α r.1) ((sylvesterMatrix v d).col r.1)
  rw [shiftDownLin_iterate_sylvesterMatrix_col v hk] at hlin
  rw [hlin]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hrk : r.1.1 + k * n < n * (d + 1) :=
    Nat.lt_trans (Nat.add_lt_add_right (Fin.lt_def.mp (Finset.mem_filter.mp r.2).2) (k * n)) hk
  rw [shiftDownLin_iterate_sylvesterMatrix_col v hrk]

/-- Periodicity of non-pivotal column indices of `sylvesterMatrix` (`periodic`). -/
theorem lem_periodic {n d : ℕ} [NeZero n] (v : Fin n → K[X])
    {j : Fin (n * (d + 1))} (hj : j ∈ nonPivotalIndices (sylvesterMatrix v d))
    {k : ℕ} (hk : j.1 + k * n < n * (d + 1)) :
    ⟨j.1 + k * n, hk⟩ ∈ nonPivotalIndices (sylvesterMatrix v d) := by
  rcases exists_linearComb_pivotal_of_nonPivotal (sylvesterMatrix v d) hj with ⟨α, hsupp, hcomb⟩
  have hcomb' : (sylvesterMatrix v d).col j =
      ∑ r ∈ Finset.univ.filter (· < j), α r • (sylvesterMatrix v d).col r := by
    rw [hcomb]
    refine Finset.sum_subset ?_ fun r hr hnr ↦ ?_
    · intro r hr
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ r, (Finset.mem_filter.mp hr).2⟩
    · have hr0 : α r = 0 := by
        by_contra hne
        have h := hsupp r hne
        exact hnr (Finset.mem_filter.mpr ⟨h.1, h.2⟩)
      simp [hr0]
  have hshift := lem_periodic_comb v hk α hcomb'
  rw [mem_nonPivotalIndices, isPivotalCol_def, not_not]
  change (sylvesterMatrix v d).col ⟨j.1 + k * n, hk⟩ ∈
    Submodule.span K (Set.image (fun m : Fin (n * (d + 1)) ↦
      (sylvesterMatrix v d).col m) { m : Fin (n * (d + 1)) | m < ⟨j.1 + k * n, hk⟩ })
  rw [hshift]
  refine Submodule.sum_mem _ fun r _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
  have hrlt : r.1.1 < j.1 := Fin.lt_def.mp (Finset.mem_filter.mp r.2).2
  have hrk : r.1.1 + k * n < n * (d + 1) :=
    Nat.lt_trans (Nat.add_lt_add_right hrlt (k * n)) hk
  exact ⟨⟨r.1.1 + k * n, hrk⟩, Nat.add_lt_add_right hrlt (k * n), rfl⟩

/-- Basic non-pivotal indices of a matrix with `n * k` columns (`def-bnp`): non-pivotal indices `j`
that are either `< n` or have `j - n` pivotal. -/
def basicNonPivotalIndices {r n k : ℕ} (A : Matrix (Fin r) (Fin (n * k)) K) :
    Finset (Fin (n * k)) :=
  (nonPivotalIndices A).filter fun j ↦
    if _ : n ≤ j.1 then
      ⟨j.1 - n, Nat.lt_of_le_of_lt (Nat.sub_le j.1 n) j.2⟩ ∉ nonPivotalIndices A
    else True

@[simp]
lemma mem_basicNonPivotalIndices {r n k : ℕ} (A : Matrix (Fin r) (Fin (n * k)) K)
    (j : Fin (n * k)) :
    j ∈ basicNonPivotalIndices A ↔
      j ∈ nonPivotalIndices A ∧
        (∀ _ : n ≤ j.1,
          ⟨j.1 - n, Nat.lt_of_le_of_lt (Nat.sub_le j.1 n) j.2⟩ ∉ nonPivotalIndices A) := by
  unfold basicNonPivotalIndices
  rw [Finset.mem_filter]
  split_ifs with h
  · exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, fun _ ↦ h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2 h⟩⟩
  · exact ⟨fun ⟨h1, _⟩ ↦ ⟨h1, fun hn ↦ absurd hn h⟩, fun ⟨h1, _⟩ ↦ ⟨h1, trivial⟩⟩

/-- Equivalence between `basicNonPivotalIndices` and being the minimum non-pivotal index in its
residue class mod `n` (`def-bnp`). -/
theorem mem_basicNonPivotalIndices_iff_min {n d : ℕ} [NeZero n] (v : Fin n → K[X])
    (j : Fin (n * (d + 1))) :
    j ∈ basicNonPivotalIndices (sylvesterMatrix v d) ↔
      j ∈ nonPivotalIndices (sylvesterMatrix v d) ∧
        ∀ j' ∈ nonPivotalIndices (sylvesterMatrix v d), j'.1 % n = j.1 % n → j ≤ j' := by
  rw [mem_basicNonPivotalIndices]
  constructor
  · rintro ⟨hj, hprev⟩
    refine ⟨hj, fun j' hj' hmod ↦ ?_⟩
    by_contra hlt
    have hlt' : j'.1 < j.1 := Nat.lt_of_not_ge hlt
    have hdiv_lt : j'.1 / n < j.1 / n := by
      by_contra hge
      have hle : j.1 / n ≤ j'.1 / n := Nat.le_of_not_lt hge
      have hcmp : j.1 ≤ j'.1 := by
        calc
          j.1 = n * (j.1 / n) + j.1 % n := (Nat.div_add_mod j.1 n).symm
          _ = n * (j.1 / n) + j'.1 % n := by rw [hmod]
          _ ≤ n * (j'.1 / n) + j'.1 % n := Nat.add_le_add_right (Nat.mul_le_mul_left n hle) _
          _ = j'.1 := Nat.div_add_mod j'.1 n
      exact Nat.not_le_of_gt hlt' hcmp
    have hn : n ≤ j.1 := by
      have hpos : 0 < j.1 / n := Nat.lt_of_le_of_lt (Nat.zero_le _) hdiv_lt
      calc
        n = n * 1 := (mul_one n).symm
        _ ≤ n * (j.1 / n) := Nat.mul_le_mul_left n hpos
        _ ≤ n * (j.1 / n) + j.1 % n := Nat.le_add_right _ _
        _ = j.1 := Nat.div_add_mod j.1 n
    let k : ℕ := (j.1 / n - 1) - j'.1 / n
    have hjk : j'.1 + k * n = j.1 - n := by
      have hpos : 1 ≤ j.1 / n := Nat.one_le_of_lt hdiv_lt
      have h1 : j'.1 / n + k = j.1 / n - 1 := by
        dsimp [k]
        exact Nat.add_sub_of_le (Nat.le_sub_one_of_lt hdiv_lt)
      have hjn : (j.1 / n) * n + j.1 % n = j.1 := by rw [mul_comm, Nat.div_add_mod]
      have hj'n : (j'.1 / n) * n + j'.1 % n = j'.1 := by rw [mul_comm, Nat.div_add_mod]
      calc
        j'.1 + k * n = ((j'.1 / n) * n + j'.1 % n) + k * n := by rw [hj'n]
        _ = (j'.1 / n + k) * n + j'.1 % n := by ring
        _ = (j.1 / n - 1) * n + j.1 % n := by rw [h1, hmod]
        _ = (j.1 / n) * n - n + j.1 % n := by rw [Nat.sub_mul, one_mul]
        _ = (j.1 / n) * n + j.1 % n - n :=
              (Nat.sub_add_comm (Nat.le_mul_of_pos_left n hpos)).symm
        _ = j.1 - n := by rw [hjn]
    have hlt_mul : j'.1 + k * n < n * (d + 1) := by
      rw [hjk]
      exact Nat.lt_of_le_of_lt (Nat.sub_le j.1 n) j.2
    have hper := lem_periodic v hj' hlt_mul
    have heq : (⟨j'.1 + k * n, hlt_mul⟩ : Fin (n * (d + 1))) =
        ⟨j.1 - n, Nat.lt_of_le_of_lt (Nat.sub_le j.1 n) j.2⟩ := Fin.ext hjk
    rw [heq] at hper
    exact hprev hn hper
  · rintro ⟨hj, hmin⟩
    refine ⟨hj, fun hn hmem ↦ ?_⟩
    let j' : Fin (n * (d + 1)) := ⟨j.1 - n, Nat.lt_of_le_of_lt (Nat.sub_le j.1 n) j.2⟩
    have hmod : j'.1 % n = j.1 % n := by
      have hadd : j'.1 + 1 * n = j.1 := by dsimp [j']; omega
      rw [← hadd, Nat.add_mul_mod_self_right]
    have hle : j ≤ j' := hmin j' hmem hmod
    have hpos : 0 < n := NeZero.pos n
    change j.1 ≤ j.1 - n at hle
    omega

lemma existsUnique_basicNonPivotal_of_mod_eq {n d : ℕ} [NeZero n] (v : Fin n → K[X])
    {j₀ : Fin (n * (d + 1))} (hj₀ : j₀ ∈ nonPivotalIndices (sylvesterMatrix v d)) :
    ∃! j ∈ basicNonPivotalIndices (sylvesterMatrix v d), j.1 % n = j₀.1 % n := by
  let cls : Finset (Fin (n * (d + 1))) :=
    (nonPivotalIndices (sylvesterMatrix v d)).filter fun x ↦ x.1 % n = j₀.1 % n
  have hne : cls.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀, rfl⟩⟩
  let j := cls.min' hne
  have hj_cls : j ∈ cls := Finset.min'_mem cls hne
  have hj_np : j ∈ nonPivotalIndices (sylvesterMatrix v d) := (Finset.mem_filter.mp hj_cls).1
  have hj_mod : j.1 % n = j₀.1 % n := (Finset.mem_filter.mp hj_cls).2
  refine ⟨j, ⟨?_, hj_mod⟩, ?_⟩
  · rw [mem_basicNonPivotalIndices_iff_min]
    refine ⟨hj_np, fun j' hj' hmod ↦ ?_⟩
    exact Finset.min'_le cls j' (Finset.mem_filter.mpr ⟨hj', hmod.trans hj_mod⟩)
  · rintro j' ⟨hj'_basic, hj'_mod⟩
    rw [mem_basicNonPivotalIndices_iff_min] at hj'_basic
    have h1 : j' ≤ j := hj'_basic.2 j hj_np (hj_mod.trans hj'_mod.symm)
    have h2 : j ≤ j' := Finset.min'_le cls j' (Finset.mem_filter.mpr ⟨hj'_basic.1, hj'_mod⟩)
    exact le_antisymm h1 h2

private lemma exists_natDegree_eq_vecDeg_ne_zero {n : ℕ} [NeZero n]
    {v : Fin n → K[X]} (hv0 : v ≠ 0) :
    ∃ r : Fin n, v r ≠ 0 ∧ (v r).natDegree = vecDeg v := by
  by_cases h0 : vecDeg v = 0
  · obtain ⟨r, hr⟩ := Function.ne_iff.mp hv0
    have hle : (v r).natDegree ≤ 0 := h0 ▸ natDegree_le_vecDeg v r
    exact ⟨r, hr, by rw [Nat.le_zero.mp hle, h0]⟩
  · have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
      ⟨⟨0, NeZero.pos n⟩, Finset.mem_univ _⟩
    obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup Finset.univ hne (fun i ↦ (v i).natDegree)
    have hrdeg : (v r).natDegree = vecDeg v := by rw [vecDeg_def, hr]
    have hrne : v r ≠ 0 := fun hz ↦ h0 (by rw [← hrdeg, hz, natDegree_zero])
    exact ⟨r, hrne, hrdeg⟩

/-- There are exactly `n - 1` basic non-pivotal indices for `sylvesterMatrix v d` when
`v ≠ 0` and `vecDeg v ≤ d` (`lem-card`). -/
theorem lem_card {n d : ℕ} [NeZero n] {v : Fin n → K[X]} (hv0 : v ≠ 0) (hv : vecDeg v ≤ d) :
    (basicNonPivotalIndices (sylvesterMatrix v d)).card = n - 1 := by
  classical
  let A := sylvesterMatrix v d
  let d' := vecDeg v
  have hd' : d' ≤ d := hv
  obtain ⟨r_ex, hr_ne, hr_deg⟩ := exists_natDegree_eq_vecDeg_ne_zero hv0
  let S : Finset (Fin n) := Finset.univ.filter fun r ↦ (v r).coeff d' ≠ 0
  have hS : S.Nonempty := by
    refine ⟨r_ex, Finset.mem_filter.mpr ⟨Finset.mem_univ r_ex, ?_⟩⟩
    dsimp [d']
    rw [← hr_deg]
    exact Polynomial.leadingCoeff_ne_zero.mpr hr_ne
  let r₀ : Fin n := S.min' hS
  have hr₀_coeff : (v r₀).coeff d' ≠ 0 := (Finset.mem_filter.mp (S.min'_mem hS)).2
  have hr₀_min : ∀ r : Fin n, r < r₀ → (v r).coeff d' = 0 := by
    intro r hr
    by_contra hne
    exact Nat.not_lt_of_ge (S.min'_le r (Finset.mem_filter.mpr ⟨Finset.mem_univ r, hne⟩)) hr
  have hpiv_r₀ : ∀ m : Fin (d + 1),
      (⟨m.1 * n + r₀.1, mul_add_lt_mul m.2 r₀.2⟩ : Fin (n * (d + 1))) ∈ pivotalIndices A := by
    intro m
    let j_m : Fin (n * (d + 1)) := ⟨m.1 * n + r₀.1, mul_add_lt_mul m.2 r₀.2⟩
    let i₀ : Fin (2 * d + 1) := ⟨m.1 + d', by omega⟩
    rw [mem_pivotalIndices, isPivotalCol_def]
    intro hmem
    have hzero_on_lt : ∀ x ∈ Submodule.span K (Set.image (fun c : Fin (n * (d + 1)) ↦
        fun i ↦ A i c) { c : Fin (n * (d + 1)) | c < j_m }), x i₀ = 0 := by
      intro x hx
      induction hx using Submodule.span_induction with
      | mem y hy =>
        rcases hy with ⟨c, hc, rfl⟩
        have hlt : c.1 < m.1 * n + r₀.1 := hc
        have hdiv_le : c.1 / n ≤ m.1 := by
          by_contra hgt
          have hge : m.1 + 1 ≤ c.1 / n := Nat.lt_of_not_ge hgt
          have hcmp : m.1 * n + r₀.1 < c.1 := by
            calc
              m.1 * n + r₀.1 < m.1 * n + n := Nat.add_lt_add_left r₀.2 _
              _ = (m.1 + 1) * n := by ring
              _ ≤ (c.1 / n) * n := Nat.mul_le_mul_right n hge
              _ ≤ (c.1 / n) * n + c.1 % n := Nat.le_add_right _ _
              _ = c.1 := by rw [mul_comm, Nat.div_add_mod]
          exact Nat.not_lt_of_gt hlt hcmp
        dsimp [A]
        rw [sylvesterMatrix_apply]
        split_ifs with hle
        · rcases Nat.lt_or_eq_of_le hdiv_le with hdiv_lt | hdiv_eq
          · have hdeg_lt : (v ⟨c.1 % n, Nat.mod_lt c.1 (NeZero.pos n)⟩).natDegree <
                i₀.1 - c.1 / n := by
              have hle_d' := natDegree_le_vecDeg v ⟨c.1 % n, Nat.mod_lt c.1 (NeZero.pos n)⟩
              have hi₀ : i₀.1 = m.1 + d' := rfl
              omega
            exact Polynomial.coeff_eq_zero_of_natDegree_lt hdeg_lt
          · have hmod_lt : c.1 % n < r₀.1 := by
              have hc_eq : c.1 = m.1 * n + c.1 % n := by
                conv_lhs => rw [← Nat.div_add_mod c.1 n, hdiv_eq, mul_comm]
              omega
            have hsub : i₀.1 - c.1 / n = d' := by
              have hi₀ : i₀.1 = m.1 + d' := rfl
              omega
            rw [hsub]
            exact hr₀_min ⟨c.1 % n, Nat.mod_lt c.1 (NeZero.pos n)⟩ hmod_lt
        · rfl
      | zero => rfl
      | add x y _ _ hx hy => simp [hx, hy]
      | smul a x _ hx => simp [hx]
    have hval := hzero_on_lt _ hmem
    have hentry : A i₀ j_m = (v r₀).coeff d' := by
      dsimp [A]
      rw [sylvesterMatrix_apply_block]
      have hle : m.1 ≤ i₀.1 := by change m.1 ≤ m.1 + d'; omega
      have hsub : i₀.1 - m.1 = d' := by change (m.1 + d') - m.1 = d'; omega
      simp [hle, hsub]
    rw [hentry] at hval
    exact hr₀_coeff hval
  have hex_np_of_ne : ∀ r : Fin n, r ≠ r₀ →
      ∃ j ∈ nonPivotalIndices A, j.1 % n = r.1 := by
    intro r hne
    by_contra hnone
    push Not at hnone
    have hpiv_r : ∀ m : Fin (d + 1),
        (⟨m.1 * n + r.1, mul_add_lt_mul m.2 r.2⟩ : Fin (n * (d + 1))) ∈ pivotalIndices A := by
      intro m
      let j_m : Fin (n * (d + 1)) := ⟨m.1 * n + r.1, mul_add_lt_mul m.2 r.2⟩
      rcases mem_pivotal_or_nonPivotal A j_m with hp | hnp
      · exact hp
      · exfalso
        have hmod : j_m.1 % n = r.1 := by
          dsimp [j_m]
          rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
        exact hnone j_m hnp hmod
    let f : Fin (d + 1) ⊕ Fin (d + 1) → pivotalIndices A := Sum.elim
      (fun m ↦ ⟨⟨m.1 * n + r₀.1, mul_add_lt_mul m.2 r₀.2⟩, hpiv_r₀ m⟩)
      (fun m ↦ ⟨⟨m.1 * n + r.1, mul_add_lt_mul m.2 r.2⟩, hpiv_r m⟩)
    have hinj : Function.Injective f := by
      intro x y hxy
      have hval : (f x).1.1 = (f y).1.1 := congrArg (fun z ↦ z.1.1) hxy
      rcases x with m₁ | m₁ <;> rcases y with m₂ | m₂ <;> dsimp [f] at hval
      · have h1 := congrArg (· / n) hval
        simp only [Nat.add_comm _ r₀.1, Nat.add_mul_div_right _ _ (NeZero.pos n),
          Nat.div_eq_of_lt r₀.2, zero_add] at h1
        exact congrArg Sum.inl (Fin.ext h1)
      · have h1 := congrArg (· % n) hval
        simp only [Nat.add_comm _ r₀.1, Nat.add_comm _ r.1,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r₀.2, Nat.mod_eq_of_lt r.2] at h1
        exact absurd (Fin.ext h1.symm) hne
      · have h1 := congrArg (· % n) hval
        simp only [Nat.add_comm _ r₀.1, Nat.add_comm _ r.1,
          Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r₀.2, Nat.mod_eq_of_lt r.2] at h1
        exact absurd (Fin.ext h1) hne
      · have h1 := congrArg (· / n) hval
        simp only [Nat.add_comm _ r.1, Nat.add_mul_div_right _ _ (NeZero.pos n),
          Nat.div_eq_of_lt r.2, zero_add] at h1
        exact congrArg Sum.inr (Fin.ext h1)
    have hle_card := Fintype.card_le_of_injective f hinj
    simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_coe] at hle_card
    have hbound := card_pivotalIndices_le A
    omega
  have hbij : (basicNonPivotalIndices A).card = (Finset.univ.erase r₀).card := by
    refine Finset.card_nbij (fun j ↦ ⟨j.1 % n, Nat.mod_lt j.1 (NeZero.pos n)⟩) ?_ ?_ ?_
    · intro j hj
      simp only [Finset.mem_coe, Finset.mem_erase, Finset.mem_univ, and_true]
      intro heq
      have hj_np : j ∈ nonPivotalIndices A :=
        (mem_basicNonPivotalIndices_iff_min v j).mp hj |>.1
      let m : Fin (d + 1) := ⟨j.1 / n, div_lt_of_lt_mul j.2⟩
      have hj_eq : j = ⟨m.1 * n + r₀.1, mul_add_lt_mul m.2 r₀.2⟩ := by
        ext
        have hmod : j.1 % n = r₀.1 := congrArg Fin.val heq
        dsimp [m]
        rw [mul_comm (j.1 / n) n, ← hmod, Nat.div_add_mod]
      have hpiv := hpiv_r₀ m
      rw [← hj_eq] at hpiv
      rw [mem_nonPivotalIndices, ← mem_pivotalIndices] at hj_np
      exact hj_np hpiv
    · intro j₁ hj₁ j₂ hj₂ heq
      have h1 := (mem_basicNonPivotalIndices_iff_min v j₁).mp hj₁
      have h2 := (mem_basicNonPivotalIndices_iff_min v j₂).mp hj₂
      have hmod : j₁.1 % n = j₂.1 % n := congrArg Fin.val heq
      exact le_antisymm (h1.2 j₂ h2.1 hmod.symm) (h2.2 j₁ h1.1 hmod)
    · intro r hr
      rcases Finset.mem_erase.mp (Finset.mem_coe.mp hr) with ⟨hne, _⟩
      obtain ⟨j₀, hj₀, hmod⟩ := hex_np_of_ne r hne
      obtain ⟨j, ⟨hj_basic, hj_mod⟩, _⟩ := existsUnique_basicNonPivotal_of_mod_eq v hj₀
      refine ⟨j, hj_basic, Fin.ext (hj_mod.trans hmod)⟩
  rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ r₀), Finset.card_fin]

end PeriodicityAndCard

section SharpFlatAndIso

section ScalarSharpFlat

variable {K : Type*} [Field K]

private lemma coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → K[X]) (m : ℕ) :
    (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  simp

/-- Scalar `♯` map sending a polynomial `p ∈ K[X]` to its first `m + 1` coefficients in
`Fin (m + 1) → K` (`ssect-iso`). -/
def sharpScalar (m : ℕ) (p : K[X]) : Fin (m + 1) → K :=
  fun i ↦ p.coeff i.1

theorem sharpScalar_def (m : ℕ) (p : K[X]) :
    sharpScalar m p = fun i ↦ p.coeff i.1 := by
  unfold sharpScalar
  rfl

@[simp]
lemma sharpScalar_apply (m : ℕ) (p : K[X]) (i : Fin (m + 1)) :
    sharpScalar m p i = p.coeff i.1 := by
  unfold sharpScalar
  rfl

/-- Scalar `♭` map sending `y : Fin (m + 1) → K` to `∑ i, C (y i) * X ^ i.1` (`ssect-iso`). -/
def flatScalar (m : ℕ) (y : Fin (m + 1) → K) : K[X] :=
  ∑ i : Fin (m + 1), C (y i) * X ^ i.1

theorem flatScalar_def (m : ℕ) (y : Fin (m + 1) → K) :
    flatScalar m y = ∑ i : Fin (m + 1), C (y i) * X ^ i.1 := by
  unfold flatScalar
  rfl

@[simp]
lemma sharpScalar_flatScalar (m : ℕ) (y : Fin (m + 1) → K) :
    sharpScalar m (flatScalar m y) = y := by
  ext i
  rw [sharpScalar_apply, flatScalar_def, coeff_finset_sum]
  have hterm : ∀ j : Fin (m + 1), (C (y j) * X ^ j.1).coeff i.1 = if j = i then y j else 0 := by
    intro j
    rw [coeff_C_mul, coeff_X_pow]
    split_ifs with h1 h2 h2
    · exact mul_one _
    · exfalso; exact h2 (Fin.ext h1.symm)
    · exfalso; exact h1 (congrArg Fin.val h2.symm)
    · exact mul_zero _
  simp_rw [hterm]
  rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_univ i) hnot]

lemma flatScalar_sharpScalar (m : ℕ) {p : K[X]} (hp : p.natDegree ≤ m) :
    flatScalar m (sharpScalar m p) = p := by
  simp only [flatScalar_def, sharpScalar_apply]
  rw [Fin.sum_univ_eq_sum_range (fun i ↦ C (p.coeff i) * X ^ i) (m + 1)]
  exact (Polynomial.as_sum_range_C_mul_X_pow' p (Nat.lt_succ_of_le hp)).symm

end ScalarSharpFlat

/-- The `n × n(d + 1)` monomial block matrix `S^n_d = [I_n  t I_n  ⋯  t^d I_n]` (`ssect-iso`). -/
def monomialBlockMatrix (K : Type*) [Field K] (n d : ℕ) :
    Matrix (Fin n) (Fin (n * (d + 1))) K[X] :=
  fun i j ↦ if i.1 = j.1 % n then (X : K[X]) ^ (j.1 / n) else 0

theorem monomialBlockMatrix_def (K : Type*) [Field K] (n d : ℕ) :
    monomialBlockMatrix K n d =
      fun i j ↦ if i.1 = j.1 % n then (X : K[X]) ^ (j.1 / n) else 0 := by
  unfold monomialBlockMatrix
  rfl

@[simp]
lemma monomialBlockMatrix_apply (K : Type*) [Field K] (n d : ℕ) (i : Fin n)
    (j : Fin (n * (d + 1))) :
    monomialBlockMatrix K n d i j = if i.1 = j.1 % n then (X : K[X]) ^ (j.1 / n) else 0 := by
  unfold monomialBlockMatrix
  rfl

section VecSharpFlat

variable {K : Type*} [Field K]

/-- Vector `♯` map sending `h : Fin n → K[X]` to the stacked coefficient vector in
`Fin (n * (d + 1)) → K` (`iso1`). -/
def sharpVec {n : ℕ} (d : ℕ) (h : Fin n → K[X]) : Fin (n * (d + 1)) → K :=
  fun j ↦ (h ⟨j.1 % n, mod_lt_of_lt_mul j.2⟩).coeff (j.1 / n)

theorem sharpVec_def {n : ℕ} (d : ℕ) (h : Fin n → K[X]) :
    sharpVec d h = fun j ↦ (h ⟨j.1 % n, mod_lt_of_lt_mul j.2⟩).coeff (j.1 / n) := by
  unfold sharpVec
  rfl

@[simp]
lemma sharpVec_apply {n : ℕ} (d : ℕ) (h : Fin n → K[X]) (j : Fin (n * (d + 1))) :
    sharpVec d h j = (h ⟨j.1 % n, mod_lt_of_lt_mul j.2⟩).coeff (j.1 / n) := by
  unfold sharpVec
  rfl

/-- Vector `♭` map sending `h : Fin (n * (d + 1)) → K` to `S^n_d *ᵥ C(h)` in `Fin n → K[X]`
(`iso2`). -/
def flatVec {n : ℕ} (d : ℕ) (h : Fin (n * (d + 1)) → K) : Fin n → K[X] :=
  (monomialBlockMatrix K n d) *ᵥ (fun j ↦ C (h j))

theorem flatVec_def {n : ℕ} (d : ℕ) (h : Fin (n * (d + 1)) → K) :
    flatVec d h = (monomialBlockMatrix K n d) *ᵥ (fun j ↦ C (h j)) := by
  unfold flatVec
  rfl

lemma flatVec_apply {n : ℕ} (d : ℕ) (h : Fin (n * (d + 1)) → K) (i : Fin n) :
    flatVec d h i =
      ∑ m : Fin (d + 1), C (h ⟨m.1 * n + i.1, mul_add_lt_mul m.2 i.2⟩) * X ^ m.1 := by
  rw [flatVec_def, Matrix.mulVec, dotProduct]
  rw [← Fintype.sum_equiv (blockEquiv n d)
    (fun p ↦ monomialBlockMatrix K n d i (blockEquiv n d p) * C (h (blockEquiv n d p)))
    (fun j ↦ monomialBlockMatrix K n d i j * C (h j)) (fun _ ↦ rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hsum : ∀ r : Fin n,
      monomialBlockMatrix K n d i (blockEquiv n d (m, r)) * C (h (blockEquiv n d (m, r))) =
        if r = i then C (h ⟨m.1 * n + i.1, mul_add_lt_mul m.2 i.2⟩) * X ^ m.1 else 0 := by
    intro r
    have hdiv : (m.1 * n + r.1) / n = m.1 := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt i.2),
        Nat.div_eq_of_lt r.2, zero_add]
    have hmod : (m.1 * n + r.1) % n = r.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]
    dsimp [blockEquiv]
    rw [monomialBlockMatrix_apply, hdiv, hmod]
    split_ifs with h1 h2 h2
    · have hri : r = i := Fin.ext h1.symm
      subst hri
      rw [mul_comm]
    · exfalso; exact h2 (Fin.ext h1.symm)
    · exfalso; exact h1 (congrArg Fin.val h2.symm)
    · rw [zero_mul]
  simp_rw [hsum]
  rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_univ i) hnot]

lemma coeff_flatVec {n : ℕ} (d : ℕ) (h : Fin (n * (d + 1)) → K) (i : Fin n) (k : ℕ) :
    (flatVec d h i).coeff k =
      if hk : k ≤ d then h ⟨k * n + i.1, mul_add_lt_mul (Nat.lt_succ_of_le hk) i.2⟩ else 0 := by
  rw [flatVec_apply, coeff_finset_sum]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  split_ifs with hk
  · let k₀ : Fin (d + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have heq : ∀ m : Fin (d + 1),
        (if k = m.1 then h ⟨m.1 * n + i.1, mul_add_lt_mul m.2 i.2⟩ else 0) =
          if m = k₀ then h ⟨k * n + i.1, mul_add_lt_mul (Nat.lt_succ_of_le hk) i.2⟩ else 0 := by
      intro m
      split_ifs with h1 h2 h2
      · subst h2; rfl
      · exfalso; exact h2 (Fin.ext h1.symm)
      · exfalso; exact h1 (congrArg Fin.val h2.symm)
      · rfl
    simp_rw [heq]
    rw [Finset.sum_ite_eq', ite_eq_left_iff.mpr fun hnot ↦ absurd (Finset.mem_univ k₀) hnot]
  · refine Finset.sum_eq_zero fun m _ ↦ ?_
    have hm : k ≠ m.1 := by omega
    exact ite_eq_right_iff.mpr fun hnot ↦ absurd hnot hm

lemma vecDeg_flatVec_le_of_forall {n d m : ℕ} (h : Fin (n * (d + 1)) → K)
    (hm : ∀ j : Fin (n * (d + 1)), h j ≠ 0 → j.1 / n ≤ m) :
    vecDeg (flatVec d h) ≤ m := by
  rw [vecDeg_le_iff]
  intro i
  rw [flatVec_apply]
  refine le_trans (natDegree_sum_le _ _) ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le m, fun k _ ↦ ?_⟩
  let j : Fin (n * (d + 1)) := ⟨k.1 * n + i.1, mul_add_lt_mul k.2 i.2⟩
  by_cases h0 : h j = 0
  · simp [j, h0]
  · have hk_le : k.1 ≤ m := by
      have hdiv : j.1 / n = k.1 := by
        dsimp [j]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt i.2),
          Nat.div_eq_of_lt i.2, zero_add]
      rw [← hdiv]
      exact hm j h0
    refine le_trans natDegree_mul_le ?_
    rw [natDegree_C, zero_add]
    exact le_trans (natDegree_X_pow_le k.1) hk_le

lemma vecDeg_flatVec_le {n : ℕ} (d : ℕ) (h : Fin (n * (d + 1)) → K) :
    vecDeg (flatVec d h) ≤ d :=
  vecDeg_flatVec_le_of_forall h fun j _ ↦ Nat.le_of_lt_succ (div_lt_of_lt_mul j.2)

lemma div_le_vecDeg_flatVec_of_ne_zero {n : ℕ} (d : ℕ) {h : Fin (n * (d + 1)) → K}
    {j : Fin (n * (d + 1))} (hj : h j ≠ 0) :
    j.1 / n ≤ vecDeg (flatVec d h) := by
  let r : Fin n := ⟨j.1 % n, mod_lt_of_lt_mul j.2⟩
  have hle : j.1 / n ≤ (flatVec d h r).natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [coeff_flatVec]
    have hd : j.1 / n ≤ d := Nat.le_of_lt_succ (div_lt_of_lt_mul j.2)
    have heq : (⟨(j.1 / n) * n + r.1, mul_add_lt_mul (Nat.lt_succ_of_le hd) r.2⟩ :
        Fin (n * (d + 1))) = j := by
      ext
      dsimp [r]
      rw [mul_comm (j.1 / n) n, Nat.div_add_mod]
    split_ifs
    rw [heq]
    exact hj
  exact le_trans hle (natDegree_le_vecDeg (flatVec d h) r)

@[simp]
lemma sharpVec_flatVec {n : ℕ} (d : ℕ) (h : Fin (n * (d + 1)) → K) :
    sharpVec d (flatVec d h) = h := by
  ext j
  rw [sharpVec_apply, coeff_flatVec]
  have hd : j.1 / n ≤ d := Nat.le_of_lt_succ (div_lt_of_lt_mul j.2)
  have heq : (⟨(j.1 / n) * n + (j.1 % n),
      mul_add_lt_mul (Nat.lt_succ_of_le hd) (mod_lt_of_lt_mul j.2)⟩ : Fin (n * (d + 1))) = j := by
    ext
    dsimp only
    rw [mul_comm (j.1 / n) n, Nat.div_add_mod]
  split_ifs
  dsimp only
  rw [heq]

lemma flatVec_sharpVec {n : ℕ} (d : ℕ) {h : Fin n → K[X]} (hh : vecDeg h ≤ d) :
    flatVec d (sharpVec d h) = h := by
  ext i k
  rw [coeff_flatVec]
  split_ifs with hk
  · rw [sharpVec_apply]
    have hdiv : (k * n + i.1) / n = k := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.zero_lt_of_lt i.2),
        Nat.div_eq_of_lt i.2, zero_add]
    have hmod : (k * n + i.1) % n = i.1 := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt i.2]
    simp only [hdiv, hmod, Fin.eta]
  · have hlt : (h i).natDegree < k :=
      lt_of_le_of_lt (le_trans (natDegree_le_vecDeg h i) hh) (Nat.lt_of_not_ge hk)
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt hlt).symm

end VecSharpFlat

/-- The `K`-submodule `K[t]^n_d` of polynomial vectors `v : Fin n → K[X]` with `vecDeg v ≤ d`. -/
def polyVecLe (K : Type*) [Field K] (n d : ℕ) : Submodule K (Fin n → K[X]) where
  carrier := { v : Fin n → K[X] | vecDeg v ≤ d }
  add_mem' {u v} hu hv := by
    rw [Set.mem_ofPred_eq, vecDeg_le_iff] at hu hv ⊢
    intro i
    exact le_trans (natDegree_add_le _ _) (max_le (hu i) (hv i))
  zero_mem' := by
    rw [Set.mem_ofPred_eq, vecDeg_zero]
    exact Nat.zero_le d
  smul_mem' c {v} hv := by
    rw [Set.mem_ofPred_eq, vecDeg_le_iff] at hv ⊢
    intro i
    change (c • v i).natDegree ≤ d
    rw [Polynomial.smul_eq_C_mul]
    exact le_trans (natDegree_C_mul_le c (v i)) (hv i)

@[simp]
lemma mem_polyVecLe {K : Type*} [Field K] (n d : ℕ) (v : Fin n → K[X]) :
    v ∈ polyVecLe K n d ↔ vecDeg v ≤ d := by
  change v ∈ ({ u : Fin n → K[X] | vecDeg u ≤ d } : Set (Fin n → K[X])) ↔ _
  rfl

/-- Explicit `K`-linear equivalence `K[t]^n_d ≃ₗ[K] K^{n(d+1)}` (`ssect-iso`). -/
def polyVecLeEquiv (K : Type*) [Field K] (n d : ℕ) :
    ↥(polyVecLe K n d) ≃ₗ[K] (Fin (n * (d + 1)) → K) where
  toFun v := sharpVec d v.1
  map_add' u v := by
    ext j
    simp only [sharpVec_apply, Submodule.coe_add, Pi.add_apply, coeff_add]
  map_smul' c v := by
    ext j
    simp only [sharpVec_apply, SetLike.val_smul, Pi.smul_apply, Polynomial.smul_eq_C_mul,
      coeff_C_mul, RingHom.id_apply, smul_eq_mul]
  invFun h := ⟨flatVec d h, (mem_polyVecLe n d _).mpr (vecDeg_flatVec_le d h)⟩
  left_inv v := Subtype.ext (flatVec_sharpVec d ((mem_polyVecLe n d v.1).mp v.2))
  right_inv h := sharpVec_flatVec d h

@[simp]
lemma polyVecLeEquiv_apply {K : Type*} [Field K] (n d : ℕ) (v : ↥(polyVecLe K n d)) :
    polyVecLeEquiv K n d v = sharpVec d v.1 := by
  unfold polyVecLeEquiv
  rfl

@[simp]
lemma polyVecLeEquiv_symm_apply {K : Type*} [Field K] (n d : ℕ) (h : Fin (n * (d + 1)) → K) :
    (polyVecLeEquiv K n d).symm h =
      ⟨flatVec d h, (mem_polyVecLe n d _).mpr (vecDeg_flatVec_le d h)⟩ := by
  unfold polyVecLeEquiv
  rfl

section LemAA

variable {K : Type*} [Field K]

/-- First identity of Lemma `lem-aA` (`eq-aA`): `⟨v, h^♭⟩ = (A h)^♭`. -/
theorem lem_aA_flat {n d : ℕ} [NeZero n] {v : Fin n → K[X]} (hv : vecDeg v ≤ d)
    (h : Fin (n * (d + 1)) → K) :
    vecDot v (flatVec d h) = flatScalar (2 * d) (sylvesterMatrix v d *ᵥ h) := by
  have hdeg_dot : (vecDot v (flatVec d h)).natDegree ≤ 2 * d := by
    rw [vecDot_def]
    refine le_trans (natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le (2 * d), fun r _ ↦ ?_⟩
    refine le_trans natDegree_mul_le ?_
    have hr1 : (v r).natDegree ≤ d := le_trans (natDegree_le_vecDeg v r) hv
    have hr2 : (flatVec d h r).natDegree ≤ d :=
      le_trans (natDegree_le_vecDeg (flatVec d h) r) (vecDeg_flatVec_le d h)
    omega
  ext k
  by_cases hk : k ≤ 2 * d
  · let k₀ : Fin (2 * d + 1) := ⟨k, Nat.lt_succ_of_le hk⟩
    have hleft : (vecDot v (flatVec d h)).coeff k =
        ∑ r : Fin n, ∑ m : Fin (d + 1),
          (if m.1 ≤ k then (v r).coeff (k - m.1) else 0) *
            h ⟨m.1 * n + r.1, mul_add_lt_mul m.2 r.2⟩ := by
      rw [vecDot_def, coeff_finset_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [flatVec_apply, Finset.mul_sum, coeff_finset_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      have hmul : v r * (C (h ⟨m.1 * n + r.1, mul_add_lt_mul m.2 r.2⟩) * X ^ m.1) =
          (C (h ⟨m.1 * n + r.1, mul_add_lt_mul m.2 r.2⟩) * v r) * X ^ m.1 := by ring
      rw [hmul, coeff_mul_X_pow']
      split_ifs with hmk
      · rw [coeff_C_mul, mul_comm]
      · rw [zero_mul]
    have hright : (flatScalar (2 * d) (sylvesterMatrix v d *ᵥ h)).coeff k =
        (sylvesterMatrix v d *ᵥ h) k₀ := by
      have heq := congrFun (sharpScalar_flatScalar (2 * d) (sylvesterMatrix v d *ᵥ h)) k₀
      simpa [sharpScalar_apply] using heq
    rw [hleft, hright, Matrix.mulVec, dotProduct]
    rw [← Fintype.sum_equiv (blockEquiv n d)
      (fun p ↦ sylvesterMatrix v d k₀ (blockEquiv n d p) * h (blockEquiv n d p))
      (fun j ↦ sylvesterMatrix v d k₀ j * h j) (fun _ ↦ rfl)]
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp [blockEquiv]
    rw [sylvesterMatrix_apply_block]
  · have hk1 : (vecDot v (flatVec d h)).natDegree < k :=
      lt_of_le_of_lt hdeg_dot (Nat.lt_of_not_ge hk)
    have hk2 : (flatScalar (2 * d) (sylvesterMatrix v d *ᵥ h)).natDegree < k := by
      rw [flatScalar_def]
      refine lt_of_le_of_lt (le_trans (natDegree_sum_le _ _) ?_) (Nat.lt_of_not_ge hk)
      rw [Finset.fold_max_le]
      refine ⟨Nat.zero_le (2 * d), fun i _ ↦ ?_⟩
      refine le_trans natDegree_mul_le ?_
      rw [natDegree_C, zero_add]
      exact le_trans (natDegree_X_pow_le i.1) (Nat.le_of_lt_succ i.2)
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk1,
      Polynomial.coeff_eq_zero_of_natDegree_lt hk2]

/-- Second identity of Lemma `lem-aA` (`eq-aA`): `⟨v, h⟩^♯ = A (h^♯)`. -/
theorem lem_aA_sharp {n d : ℕ} [NeZero n] {v : Fin n → K[X]} (hv : vecDeg v ≤ d)
    {h : Fin n → K[X]} (hh : vecDeg h ≤ d) :
    sharpScalar (2 * d) (vecDot v h) = sylvesterMatrix v d *ᵥ sharpVec d h := by
  have hflat := lem_aA_flat hv (sharpVec d h)
  rw [flatVec_sharpVec d hh] at hflat
  have hres := congrArg (sharpScalar (2 * d)) hflat
  simpa only [sharpScalar_flatScalar] using hres

/-- Lemma `lem-aA` (`eq-aA`): both flat and sharp compatibility identities for `sylvesterMatrix`. -/
theorem lem_aA {n d : ℕ} [NeZero n] {v : Fin n → K[X]} (hv : vecDeg v ≤ d)
    (h : Fin (n * (d + 1)) → K) (hh_poly : Fin n → K[X]) (hh : vecDeg hh_poly ≤ d) :
    vecDot v (flatVec d h) = flatScalar (2 * d) (sylvesterMatrix v d *ᵥ h) ∧
      sharpScalar (2 * d) (vecDot v hh_poly) = sylvesterMatrix v d *ᵥ sharpVec d hh_poly :=
  ⟨lem_aA_flat hv h, lem_aA_sharp hv hh⟩

end LemAA

end SharpFlatAndIso

section FullRank

variable {K : Type*} [Field K]

/-- If `vecDeg v = d` and `vecGcd v = 1`, then `(sylvesterMatrix v d).rank = 2 * d + 1`
(`lem-rank`). Direct proof in `K[X]`. -/
theorem lem_rank {n d : ℕ} [NeZero n] {v : Fin n → K[X]} (hdeg : vecDeg v = d)
    (hgcd : vecGcd v = 1) :
    (sylvesterMatrix v d).rank = 2 * d + 1 := by
  have hv0 : v ≠ 0 := by
    intro h0
    rw [(vecGcd_eq_zero_iff v).mpr h0] at hgcd
    exact zero_ne_one hgcd
  obtain ⟨i₀, hi₀_ne, hi₀_deg⟩ := exists_natDegree_eq_vecDeg_ne_zero hv0
  have hi₀_d : (v i₀).natDegree = d := hi₀_deg.trans hdeg
  have hspan : Ideal.span (Set.range v) = ⊤ := (vecGcd_eq_one_iff_span_eq_top v).mp hgcd
  suffices hsurj : (sylvesterMatrix v d).mulVec.Surjective from
    (Matrix.mulVec_surjective_iff_rank_eq_card.mp hsurj).trans (Fintype.card_fin (2 * d + 1))
  intro y
  let f : K[X] := flatScalar (2 * d) y
  have hf_deg : f.natDegree ≤ 2 * d := by
    dsimp [f]
    rw [flatScalar_def]
    refine le_trans (natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le (2 * d), fun j _ ↦ ?_⟩
    refine le_trans natDegree_mul_le ?_
    rw [natDegree_C, zero_add]
    exact le_trans (natDegree_X_pow_le j.1) (Nat.le_of_lt_succ j.2)
  have hf_mem : f ∈ Ideal.span (Set.range v) := by
    rw [hspan]
    trivial
  obtain ⟨q, hq⟩ := Ideal.mem_span_range_iff_exists_fun.mp hf_mem
  let r : Fin n → K[X] := fun i ↦
    if i = i₀ then q i₀ + ∑ j ∈ Finset.univ.erase i₀, v j * (q j / v i₀)
    else q i % v i₀
  have hdot : vecDot v r = f := by
    rw [vecDot_def, ← Finset.add_sum_erase Finset.univ (fun i ↦ v i * r i) (Finset.mem_univ i₀)]
    have hr_i₀ : r i₀ = q i₀ + ∑ j ∈ Finset.univ.erase i₀, v j * (q j / v i₀) := by simp [r]
    have hr_ne : ∑ i ∈ Finset.univ.erase i₀, v i * r i =
        ∑ i ∈ Finset.univ.erase i₀, v i * (q i % v i₀) := by
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      simp [r, hne]
    rw [hr_i₀, hr_ne, mul_add, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    have hcomb : ∑ i ∈ Finset.univ.erase i₀, (v i₀ * (v i * (q i / v i₀)) + v i * (q i % v i₀)) =
        ∑ i ∈ Finset.univ.erase i₀, q i * v i := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      calc
        v i₀ * (v i * (q i / v i₀)) + v i * (q i % v i₀)
            = v i * (v i₀ * (q i / v i₀) + q i % v i₀) := by ring
        _ = v i * q i := by rw [EuclideanDomain.div_add_mod]
        _ = q i * v i := mul_comm _ _
    rw [hcomb, mul_comm (v i₀) (q i₀),
      Finset.add_sum_erase Finset.univ (fun i ↦ q i * v i) (Finset.mem_univ i₀)]
    exact hq
  have hr_other_deg : ∀ i : Fin n, i ≠ i₀ → (r i).natDegree ≤ d := by
    intro i hne
    have hri : r i = q i % v i₀ := by simp [r, hne]
    rw [hri]
    have hlt := Polynomial.degree_mod_lt (q i) hi₀_ne
    by_cases hmod0 : q i % v i₀ = 0
    · simp [hmod0]
    · have hnat := Polynomial.natDegree_lt_natDegree hmod0 hlt
      omega
  have hvi₀_ri₀_deg : (v i₀ * r i₀).natDegree ≤ 2 * d := by
    have heq : v i₀ * r i₀ = f - ∑ i ∈ Finset.univ.erase i₀, v i * r i := by
      have h1 : vecDot v r = v i₀ * r i₀ + ∑ i ∈ Finset.univ.erase i₀, v i * r i := by
        rw [vecDot_def,
          ← Finset.add_sum_erase Finset.univ (fun i ↦ v i * r i) (Finset.mem_univ i₀)]
      exact eq_sub_of_add_eq (h1.symm.trans hdot)
    rw [heq]
    refine le_trans (natDegree_sub_le _ _) (max_le hf_deg ?_)
    refine le_trans (natDegree_sum_le _ _) ?_
    rw [Finset.fold_max_le]
    refine ⟨Nat.zero_le (2 * d), fun i hi ↦ ?_⟩
    have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
    have hvi : (v i).natDegree ≤ d := hdeg ▸ natDegree_le_vecDeg v i
    have hri : (r i).natDegree ≤ d := hr_other_deg i hne
    exact le_trans natDegree_mul_le (by omega)
  have hr_i₀_deg : (r i₀).natDegree ≤ d := by
    by_cases hri0 : r i₀ = 0
    · simp [hri0]
    · have hmul := Polynomial.natDegree_mul hi₀_ne hri0
      omega
  have hr_deg : vecDeg r ≤ d := by
    rw [vecDeg_le_iff]
    intro i
    by_cases hi : i = i₀
    · subst hi; exact hr_i₀_deg
    · exact hr_other_deg i hi
  refine ⟨sharpVec d r, ?_⟩
  rw [← lem_aA_sharp (le_of_eq hdeg) hr_deg, hdot]
  exact sharpScalar_flatScalar (2 * d) y

end FullRank

end

end Papers.arxiv_2402_06610
