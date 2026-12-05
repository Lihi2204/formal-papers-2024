module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Huy Pham, Hoang Ta, Hoa T. Vu,
   "Constructing Decision Trees from Data Streams", arXiv:2403.19867,
   https://arxiv.org/abs/2403.19867. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_19867.Classification
public import Papers.arxiv_2403_19867.Concentration
public import Papers.arxiv_2403_19867.Defs
public import Papers.arxiv_2403_19867.MonotoneSearch
public import Papers.arxiv_2403_19867.Regression
public import Papers.arxiv_2403_19867.RegressionAdditive
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Massively Parallel Computation (MPC) Decision-Tree Split Algorithms

This module formalizes Section 4 and Appendix A (Lemma `lem:mpc-utility`) of
"Constructing Decision Trees from Data Streams" (`arXiv:2403.19867`, `main.tex` lines 255–288,
867–924, 971–1001):

- **Lemma `lem:mpc-utility`** (`main.tex:878–880`, `971–1001`):
  Formal sorted machine ownership (`IsSortedPartition`), machine-to-split responsibility
  (`machineResponsible`), boundary vs. interior split classification (`isBoundaryPair`,
  `isInteriorPair`), proof that every interior split is owned by a unique machine
  (`mpc_interior_unique_machine`), boundary count `≤ 2 * P` (`mpc_boundary_pairs_card_le`),
  interior count `≤ k` (`mpc_interior_pairs_card_le`), total message count `≤ 2 * P + k`
  (`mpc_utility_total_messages_le`), fan-in `S` tree aggregation round bound
  `O(log_S P) = O(1 / β)` (`mpc_tree_aggregation_rounds`), and exact reconstruction of
  `regErrLeft`, `regErrRight`, `regLoss`, and `classLoss` from responsible-machine bucket
  summaries (`mpc_reconstruct_buckets`, `mpc_reconstruct_regErrLeft`,
  `mpc_reconstruct_regErrRight`, `mpc_reconstruct_classCounts`).
- **Theorem `mpc:regression` (1)–(2)** (`main.tex:884–909`):
  - `mpc_regression_additive`: `O(1)`-round MPC regression on `√m` machines with `Õ(√m)` memory
    achieving `L(j) ≤ OPT + 5 M² / √m` (`OPT + O(1 / √m)` for `M = O(1)`) with probability at
    least `1 - 2 / N`.
  - `mpc_regression_multiplicative`: `O(1 / β)`-round MPC `(1 + ε)`-approximation with
    `≤ m ^ β` queries per guess per round (`Õ(m^β / ε²)` memory unconditionally; `O(c / β)`
    rounds when `N ≤ m ^ c`).
- **Theorem 11 (MPC Classification, `main.tex:912–923`)**:
  - `mpc_classification_additive_const_rounds`: `O(1)`-round MPC classification on `√m` machines
    with `Õ(√m)` memory achieving `L(j) ≤ OPT + 1 / √m` with probability at least `1 - 2 / N`
    (matching Table 2 at `main.tex:276`).
  - `mpc_classification_additive_one_round_sampling`: 1-round uniform sampling (`p = C log N / √m`)
    achieving `L(j) ≤ OPT + m ^ (-1 / 4)` with probability at least `1 - 2 / N`.
  - `mpc_classification_multiplicative`: `O(1 / β)`-round MPC `(1 + ε)`-approximation for
    classification in `Õ(m^β / ε²)` memory.
-/

public section

namespace Papers.arxiv_2403_19867

open scoped unitInterval
open Finset

/-! ### Lemma `lem:mpc-utility`: Sorted MPC partition and message bounds (`main.tex:971–1001`) -/

/-- A distribution of `m` observations `(x_i, y_i)` across `P` machines (`owner : Fin m → Fin P`)
is sorted if every observation on a lower-indexed machine has feature value at most every
observation on a higher-indexed machine (`main.tex:972`). -/
def IsSortedPartition {m P : ℕ} (x : Fin m → ℕ) (owner : Fin m → Fin P) : Prop :=
  ∀ i₁ i₂ : Fin m, owner i₁ < owner i₂ → x i₁ ≤ x i₂

/-- Characterization of `IsSortedPartition`. -/
theorem isSortedPartition_iff {m P : ℕ} {x : Fin m → ℕ} {owner : Fin m → Fin P} :
    IsSortedPartition x owner ↔ ∀ i₁ i₂ : Fin m, owner i₁ < owner i₂ → x i₁ ≤ x i₂ := by rfl

/-- Machine `q : Fin P` is responsible for bucket `t : Fin (pts.length - 1)` — i.e., interval
`(pts[t], pts[t + 1]]` — if `q` holds at least one observation `x_i` in that bucket
(`main.tex:985`). -/
def machineResponsible {m P : ℕ} (x : Fin m → ℕ) (owner : Fin m → Fin P) (pts : List ℕ)
    (q : Fin P) (t : Fin (pts.length - 1)) : Prop :=
  ∃ i : Fin m, owner i = q ∧
    pts[t.val]'(Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)) < x i ∧
    x i ≤ pts[t.val + 1]'(by have := t.isLt; omega)

/-- Pair `(q, t)` is a boundary split for machine `q` if `q` is responsible for `t` and `t` is
either the minimum or the maximum bucket index for which `q` is responsible (`main.tex:986`). -/
def isBoundaryPair {m P : ℕ} (x : Fin m → ℕ) (owner : Fin m → Fin P) (pts : List ℕ)
    (q : Fin P) (t : Fin (pts.length - 1)) : Prop :=
  machineResponsible x owner pts q t ∧
    ((∀ t', machineResponsible x owner pts q t' → t ≤ t') ∨
     (∀ t', machineResponsible x owner pts q t' → t' ≤ t))

/-- Pair `(q, t)` is an interior (non-boundary) split for machine `q` if `q` is responsible for `t`
and also responsible for some strictly smaller bucket `t₁ < t` and some strictly larger bucket
`t₂ > t` (`main.tex:986`). -/
def isInteriorPair {m P : ℕ} (x : Fin m → ℕ) (owner : Fin m → Fin P) (pts : List ℕ)
    (q : Fin P) (t : Fin (pts.length - 1)) : Prop :=
  machineResponsible x owner pts q t ∧
    (∃ t₁, machineResponsible x owner pts q t₁ ∧ t₁ < t) ∧
    (∃ t₂, machineResponsible x owner pts q t₂ ∧ t < t₂)

private theorem list_strict_mono_of_adj {pts : List ℕ}
    (hinc : ∀ k (hk : k + 1 < pts.length), pts[k] < pts[k + 1])
    {a b : ℕ} (hab : a ≤ b) (hb : b < pts.length) :
    pts[a]'(Nat.lt_of_le_of_lt hab hb) ≤ pts[b] := by
  induction b with
  | zero =>
    have ha : a = 0 := by omega
    subst ha; exact le_rfl
  | succ b ih =>
    rcases eq_or_lt_of_le hab with rfl | hlt
    · exact le_rfl
    · have h1 := ih (by omega) (by omega)
      have h2 := hinc b hb
      omega

/-- Every responsible pair `(q, t)` is either a boundary pair or an interior pair. -/
theorem machineResponsible_iff_boundary_or_interior {m P : ℕ} (x : Fin m → ℕ)
    (owner : Fin m → Fin P) (pts : List ℕ) (q : Fin P) (t : Fin (pts.length - 1)) :
    machineResponsible x owner pts q t ↔
      isBoundaryPair x owner pts q t ∨ isInteriorPair x owner pts q t := by
  constructor
  · intro hr
    by_cases hmin : ∀ t', machineResponsible x owner pts q t' → t ≤ t'
    · exact Or.inl ⟨hr, Or.inl hmin⟩
    · by_cases hmax : ∀ t', machineResponsible x owner pts q t' → t' ≤ t
      · exact Or.inl ⟨hr, Or.inr hmax⟩
      · push Not at hmin hmax
        exact Or.inr ⟨hr, hmin, hmax⟩
  · rintro (hb | hi)
    · exact hb.1
    · exact hi.1

/-- **Key structural property of `lem:mpc-utility` (`main.tex:986–991`)**: under a sorted
partition across `P` machines and strictly increasing split list `pts`, any interior split `t` of
machine `q` cannot be responsible for by any other machine `q' ≠ q`. -/
theorem mpc_interior_unique_machine {m P : ℕ} {x : Fin m → ℕ} {owner : Fin m → Fin P}
    (hsort : IsSortedPartition x owner) {pts : List ℕ}
    (hinc : ∀ k (hk : k + 1 < pts.length), pts[k] < pts[k + 1])
    {q q' : Fin P} {t : Fin (pts.length - 1)}
    (hint : isInteriorPair x owner pts q t) (hresp' : machineResponsible x owner pts q' t) :
    q' = q := by
  obtain ⟨_, ⟨t₁, ⟨i₁, hown₁, _, hle₁⟩, ht₁⟩, ⟨t₂, ⟨i₂, hown₂, hgt₂, _⟩, ht₂⟩⟩ := hint
  obtain ⟨i', hown', hgt', hle'⟩ := hresp'
  have h1 : pts[t₁.val + 1]'(by have := t₁.isLt; omega) ≤
      pts[t.val]'(Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _)) :=
    list_strict_mono_of_adj hinc (by have : t₁.val < t.val := ht₁; omega) (by have := t.isLt; omega)
  have h2 : pts[t.val + 1]'(by have := t.isLt; omega) ≤
      pts[t₂.val]'(Nat.lt_of_lt_of_le t₂.isLt (Nat.sub_le _ _)) :=
    list_strict_mono_of_adj hinc (by have : t.val < t₂.val := ht₂; omega)
      (by have := t₂.isLt; omega)
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hle_x := hsort i' i₁ (by rw [hown', hown₁]; exact hlt)
    omega
  · have hle_x := hsort i₂ i' (by rw [hown₂, hown']; exact hgt)
    omega

/-- **Boundary split count (`main.tex:988`)**: each of the `P` machines has at most `2` boundary
splits, so there are at most `2 * P` boundary `(q, t)` pairs overall. -/
theorem mpc_boundary_pairs_card_le {m P : ℕ} (x : Fin m → ℕ) (owner : Fin m → Fin P)
    (pts : List ℕ) [DecidablePred fun p : Fin P × Fin (pts.length - 1) =>
      isBoundaryPair x owner pts p.1 p.2] :
    #{p : Fin P × Fin (pts.length - 1) | isBoundaryPair x owner pts p.1 p.2} ≤ 2 * P := by
  classical
  have hpart : #{p : Fin P × Fin (pts.length - 1) | isBoundaryPair x owner pts p.1 p.2} =
      ∑ q : Fin P, #{t : Fin (pts.length - 1) | isBoundaryPair x owner pts q t} := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun t _ => ?_
    by_cases h : isBoundaryPair x owner pts q t <;> simp [h]
  rw [hpart]
  have hper_q (q : Fin P) :
      #{t : Fin (pts.length - 1) | isBoundaryPair x owner pts q t} ≤ 2 := by
    set S := Finset.univ.filter fun t : Fin (pts.length - 1) =>
      isBoundaryPair x owner pts q t
    rcases S.eq_empty_or_nonempty with hempty | hne
    · simp [hempty]
    · set tmin := S.min' hne
      set tmax := S.max' hne
      have hsub : S ⊆ {tmin, tmax} := by
        intro t ht
        simp only [Finset.mem_insert, Finset.mem_singleton]
        have hbt := (Finset.mem_filter.mp ht).2
        have hmin_mem : machineResponsible x owner pts q tmin :=
          (Finset.mem_filter.mp (Finset.min'_mem S hne)).2.1
        have hmax_mem : machineResponsible x owner pts q tmax :=
          (Finset.mem_filter.mp (Finset.max'_mem S hne)).2.1
        rcases hbt.2 with hl | hr
        · left
          exact le_antisymm (hl tmin hmin_mem) (Finset.min'_le S t ht)
        · right
          exact le_antisymm (Finset.le_max' S t ht) (hr tmax hmax_mem)
      exact (Finset.card_le_card hsub).trans (Finset.card_le_two)
  calc ∑ q : Fin P, #{t : Fin (pts.length - 1) | isBoundaryPair x owner pts q t}
      ≤ ∑ _q : Fin P, 2 := Finset.sum_le_sum fun q _ => hper_q q
    _ = 2 * P := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_comm]

/-- **Interior split count (`main.tex:993`)**: each bucket `t` is an interior split of at most
one machine, so there are at most `pts.length - 1` interior `(q, t)` pairs overall. -/
theorem mpc_interior_pairs_card_le {m P : ℕ} {x : Fin m → ℕ} {owner : Fin m → Fin P}
    (hsort : IsSortedPartition x owner) {pts : List ℕ}
    (hinc : ∀ k (hk : k + 1 < pts.length), pts[k] < pts[k + 1])
    [DecidablePred fun p : Fin P × Fin (pts.length - 1) =>
      isInteriorPair x owner pts p.1 p.2] :
    #{p : Fin P × Fin (pts.length - 1) | isInteriorPair x owner pts p.1 p.2} ≤ pts.length - 1 := by
  classical
  have hpart : #{p : Fin P × Fin (pts.length - 1) | isInteriorPair x owner pts p.1 p.2} =
      ∑ t : Fin (pts.length - 1), #{q : Fin P | isInteriorPair x owner pts q t} := by
    rw [Finset.card_filter, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h : isInteriorPair x owner pts q t <;> simp [h]
  rw [hpart]
  have hper_t (t : Fin (pts.length - 1)) :
      #{q : Fin P | isInteriorPair x owner pts q t} ≤ 1 := by
    refine Finset.card_le_one.mpr fun q₁ hq₁ q₂ hq₂ => ?_
    have h1 := (Finset.mem_filter.mp hq₁).2
    have h2 := (Finset.mem_filter.mp hq₂).2
    exact mpc_interior_unique_machine hsort hinc h2 h1.1
  calc ∑ t : Fin (pts.length - 1), #{q : Fin P | isInteriorPair x owner pts q t}
      ≤ ∑ _t : Fin (pts.length - 1), 1 := Finset.sum_le_sum fun t _ => hper_t t
    _ = pts.length - 1 := by simp

/-- **Lemma `lem:mpc-utility` (total message bound, `main.tex:878–880`, `988–996`)**:
Across `P` sorted machines and `k = pts.length - 1` candidate-split buckets, the total number of
non-trivial `(machine, bucket)` summary messages is at most `2 * P + (pts.length - 1)`. -/
theorem mpc_utility_total_messages_le {m P : ℕ} {x : Fin m → ℕ} {owner : Fin m → Fin P}
    (hsort : IsSortedPartition x owner) {pts : List ℕ}
    (hinc : ∀ k (hk : k + 1 < pts.length), pts[k] < pts[k + 1])
    [DecidablePred fun p : Fin P × Fin (pts.length - 1) =>
      machineResponsible x owner pts p.1 p.2] :
    #{p : Fin P × Fin (pts.length - 1) | machineResponsible x owner pts p.1 p.2} ≤
      2 * P + (pts.length - 1) := by
  classical
  have hsub : (Finset.univ.filter fun p : Fin P × Fin (pts.length - 1) =>
        machineResponsible x owner pts p.1 p.2) ⊆
      (Finset.univ.filter fun p : Fin P × Fin (pts.length - 1) =>
        isBoundaryPair x owner pts p.1 p.2) ∪
      (Finset.univ.filter fun p : Fin P × Fin (pts.length - 1) =>
        isInteriorPair x owner pts p.1 p.2) := by
    intro p hp
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact (machineResponsible_iff_boundary_or_interior x owner pts p.1 p.2).mp hp
  exact (Finset.card_le_card hsub).trans
    ((Finset.card_union_le _ _).trans
      (Nat.add_le_add (mpc_boundary_pairs_card_le x owner pts)
        (mpc_interior_pairs_card_le hsort hinc)))

/-- Fan-in `S` aggregation tree round bound for general `P = m^{1-β}` machines with per-machine
memory `S ≥ m^β` (`S ≥ 2`): `rounds = ⌊1 / β⌋₊ + 1` rounds suffice to aggregate `P ≤ m` machines
with fan-in `S`, since `m ≤ S ^ (⌊1 / β⌋₊ + 1)`. -/
theorem mpc_tree_aggregation_rounds {m S : ℕ} {β : ℝ} (hm : 1 ≤ m) (hβ : 0 < β)
    (hS : (m : ℝ) ^ β ≤ (S : ℝ)) :
    m ≤ S ^ (⌊1 / β⌋₊ + 1) := by
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith
  have h1 : (1 : ℝ) ≤ β * ((⌊1 / β⌋₊ + 1 : ℕ) : ℝ) := by
    have hlt : 1 / β < ((⌊1 / β⌋₊ + 1 : ℕ) : ℝ) := by
      simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (1 / β)
    have := mul_lt_mul_of_pos_left hlt hβ
    have hmul : β * (1 / β) = 1 := mul_one_div_cancel hβ.ne'
    linarith
  have hpow : (m : ℝ) ≤ (S : ℝ) ^ (⌊1 / β⌋₊ + 1) := by
    calc (m : ℝ) = (m : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
      _ ≤ (m : ℝ) ^ (β * ((⌊1 / β⌋₊ + 1 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le hmR h1
      _ = ((m : ℝ) ^ β) ^ ((⌊1 / β⌋₊ + 1 : ℕ) : ℝ) := Real.rpow_mul hm_pos.le _ _
      _ = ((m : ℝ) ^ β) ^ (⌊1 / β⌋₊ + 1) := Real.rpow_natCast _ _
      _ ≤ (S : ℝ) ^ (⌊1 / β⌋₊ + 1) := pow_le_pow_left₀ (by positivity) hS _
  exact_mod_cast hpow

/-! ### Exact local-to-global bucket aggregation (`main.tex:975–1000`) -/

/-- Local observation count `A_{t, q}` held on machine `q` in bucket `(a, b]` (`main.tex:980`). -/
def mpcLocalCount {m P : ℕ} (x : Fin m → ℕ) (owner : Fin m → Fin P) (a b : ℕ) (q : Fin P) : ℕ :=
  #{i : Fin m | owner i = q ∧ a < x i ∧ x i ≤ b}

/-- Local linear label sum `B_{t, q}` held on machine `q` in bucket `(a, b]` (`main.tex:980`). -/
def mpcLocalSum {m P : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) (owner : Fin m → Fin P)
    (a b : ℕ) (q : Fin P) : ℝ :=
  ∑ i : Fin m, if owner i = q ∧ a < x i ∧ x i ≤ b then y i else 0

/-- Local quadratic label sum `C_{t, q}` held on machine `q` in bucket `(a, b]`
(`main.tex:980`). -/
def mpcLocalSqSum {m P : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ) (owner : Fin m → Fin P)
    (a b : ℕ) (q : Fin P) : ℝ :=
  ∑ i : Fin m, if owner i = q ∧ a < x i ∧ x i ≤ b then y i ^ 2 else 0

/-- Local classification label count held on machine `q` in bucket `(a, b]` with label `u`. -/
def mpcLocalClassCount {m P : ℕ} (x : Fin m → ℕ) (y : Fin m → Bool) (owner : Fin m → Fin P)
    (u : Bool) (a b : ℕ) (q : Fin P) : ℕ :=
  #{i : Fin m | owner i = q ∧ a < x i ∧ x i ≤ b ∧ y i = u}

/-- Summing a local bucket statistic over only the responsible machines for bucket `t` equals the
global bucket sum over all observations in `(pts[t], pts[t + 1]]`. -/
theorem mpc_sum_responsible_eq_bucket {m P : ℕ} (x : Fin m → ℕ) (owner : Fin m → Fin P)
    (f : Fin m → ℝ) (pts : List ℕ) (t : Fin (pts.length - 1))
    [DecidablePred fun q : Fin P => machineResponsible x owner pts q t] :
    let a := pts[t.val]'(Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _))
    let b := pts[t.val + 1]'(by have := t.isLt; omega)
    ∑ q ∈ Finset.univ.filter (fun q : Fin P => machineResponsible x owner pts q t),
        (∑ i : Fin m, if owner i = q ∧ a < x i ∧ x i ≤ b then f i else 0) =
      ∑ i : Fin m, if a < x i ∧ x i ≤ b then f i else 0 := by
  intro a b
  have hzero : ∀ q : Fin P, ¬machineResponsible x owner pts q t →
      (∑ i : Fin m, if owner i = q ∧ a < x i ∧ x i ≤ b then f i else 0) = 0 := by
    intro q hnr
    refine Finset.sum_eq_zero fun i _ => ?_
    have hnot : ¬(owner i = q ∧ a < x i ∧ x i ≤ b) := fun h => hnr ⟨i, h⟩
    simp [hnot]
  have hall :
      ∑ q ∈ Finset.univ.filter (fun q : Fin P => machineResponsible x owner pts q t),
          (∑ i : Fin m, if owner i = q ∧ a < x i ∧ x i ≤ b then f i else 0) =
        ∑ q : Fin P, ∑ i : Fin m, if owner i = q ∧ a < x i ∧ x i ≤ b then f i else 0 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases hr : machineResponsible x owner pts q t
    · simp [hr]
    · simp [hr, hzero q hr]
  rw [hall, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hmem : a < x i ∧ x i ≤ b
  · rw [ite_eq_left hmem, Finset.sum_eq_single (owner i)]
    · simp [hmem]
    · intro q _ hne
      simp [Ne.symm hne]
    · intro hnot; exact (hnot (Finset.mem_univ _)).elim
  · rw [ite_eq_right hmem]
    refine Finset.sum_eq_zero fun q _ => ?_
    simp [hmem]

/-- Exact reconstruction of global `bucketCount`, `bucketSum`, and `bucketSqSum` from
responsible-machine messages (`main.tex:983`). -/
theorem mpc_reconstruct_buckets {m P : ℕ} (x : Fin m → ℕ) (y : Fin m → ℝ)
    (owner : Fin m → Fin P) (pts : List ℕ) (t : Fin (pts.length - 1))
    [DecidablePred fun q : Fin P => machineResponsible x owner pts q t] :
    let a := pts[t.val]'(Nat.lt_of_lt_of_le t.isLt (Nat.sub_le _ _))
    let b := pts[t.val + 1]'(by have := t.isLt; omega)
    let R := Finset.univ.filter (fun q : Fin P => machineResponsible x owner pts q t)
    (∑ q ∈ R, mpcLocalCount x owner a b q) = bucketCount x a b ∧
    (∑ q ∈ R, mpcLocalSum x y owner a b q) = bucketSum x y a b ∧
    (∑ q ∈ R, mpcLocalSqSum x y owner a b q) = bucketSqSum x y a b := by
  intro a b R
  refine ⟨?_, ?_, ?_⟩
  · have hR := mpc_sum_responsible_eq_bucket x owner (fun _ => (1 : ℝ)) pts t
    have hcast : ((∑ q ∈ R, mpcLocalCount x owner a b q : ℕ) : ℝ) = (bucketCount x a b : ℝ) := by
      rw [Nat.cast_sum]
      have h1 : ∀ q ∈ R, (mpcLocalCount x owner a b q : ℝ) =
          ∑ i : Fin m, if owner i = q ∧ a < x i ∧ x i ≤ b then (1 : ℝ) else 0 := fun q _ => by
        simp only [mpcLocalCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
          Nat.cast_zero]
      have h2 : (bucketCount x a b : ℝ) =
          ∑ i : Fin m, if a < x i ∧ x i ≤ b then (1 : ℝ) else 0 := by
        rw [bucketCount_eq_card, Finset.card_filter]
        simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      rw [Finset.sum_congr rfl h1, h2]
      exact hR
    exact_mod_cast hcast
  · rw [bucketSum_eq_sum]
    exact mpc_sum_responsible_eq_bucket x owner y pts t
  · rw [bucketSqSum_eq_sum]
    exact mpc_sum_responsible_eq_bucket x owner (fun i => y i ^ 2) pts t

/-- Exact reconstruction of `regErrLeft x y (pts[t])` from aggregated bucket moments
`(A_l, B_l, C_l)` (`main.tex:998`). -/
theorem mpc_reconstruct_regErrLeft {N m : ℕ} (x : Fin m → ℕ) (hx : ∀ i, 1 ≤ x i ∧ x i ≤ N)
    (y : Fin m → ℝ) {pts : List ℕ} (hne : pts ≠ []) (hhead : pts.head hne = 0)
    (hinc : ∀ k (hk : k + 1 < pts.length), pts[k] < pts[k + 1])
    {t : ℕ} (ht : t < pts.length) :
    let AL : ℝ := ∑ l : Fin t,
      (bucketCount x (pts[l.val]'(lt_trans l.isLt ht))
        (pts[l.val + 1]'(Nat.succ_le_of_lt l.isLt |>.trans_lt ht)) : ℝ)
    let BL : ℝ := ∑ l : Fin t,
      bucketSum x y (pts[l.val]'(lt_trans l.isLt ht))
        (pts[l.val + 1]'(Nat.succ_le_of_lt l.isLt |>.trans_lt ht))
    let CL : ℝ := ∑ l : Fin t,
      bucketSqSum x y (pts[l.val]'(lt_trans l.isLt ht))
        (pts[l.val + 1]'(Nat.succ_le_of_lt l.isLt |>.trans_lt ht))
    let μL : ℝ := BL / AL
    regErrLeft x y pts[t] = CL + μL ^ 2 * AL - 2 * μL * BL := by
  intro AL BL CL μL
  have hA : ((leftIdx x pts[t]).card : ℝ) = AL := by
    have h1 := sum_leftIdx_eq_sum_buckets x hx (fun _ => (1 : ℝ)) hne hhead hinc ht
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [bucketCount_eq_card, Finset.card_filter]
    simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  have hB : ∑ i ∈ leftIdx x pts[t], y i = BL := by
    simp only [BL, bucketSum_eq_sum]
    exact sum_leftIdx_eq_sum_buckets x hx y hne hhead hinc ht
  have hC : ∑ i ∈ leftIdx x pts[t], y i ^ 2 = CL := by
    simp only [CL, bucketSqSum_eq_sum]
    exact sum_leftIdx_eq_sum_buckets x hx (fun i => y i ^ 2) hne hhead hinc ht
  have hμ : regMeanLeft x y pts[t] = μL := by
    rw [regMeanLeft_eq_setMean, setMean_eq_div, hA, hB]
  rw [regErrLeft_eq_sumSqDev, sumSqDev_eq_moments, ← regMeanLeft_eq_setMean, hμ, hA, hB, hC]

/-- Exact reconstruction of `regErrRight x y (pts[t])` from aggregated bucket moments
`(A_l, B_l, C_l)` (`main.tex:999`). -/
theorem mpc_reconstruct_regErrRight {N m : ℕ} (x : Fin m → ℕ) (hx : ∀ i, 1 ≤ x i ∧ x i ≤ N)
    (y : Fin m → ℝ) {pts : List ℕ} (hne : pts ≠ []) (hlast : pts.getLast hne = N)
    (hinc : ∀ k (hk : k + 1 < pts.length), pts[k] < pts[k + 1])
    {t : ℕ} (ht : t < pts.length) :
    let AR : ℝ := ∑ l ∈ (Finset.range (pts.length - 1)).filter (t ≤ ·),
      if hl : l + 1 < pts.length then
        (bucketCount x (pts[l]'(Nat.lt_of_succ_lt hl)) pts[l + 1] : ℝ) else 0
    let BR : ℝ := ∑ l ∈ (Finset.range (pts.length - 1)).filter (t ≤ ·),
      if hl : l + 1 < pts.length then
        bucketSum x y (pts[l]'(Nat.lt_of_succ_lt hl)) pts[l + 1] else 0
    let CR : ℝ := ∑ l ∈ (Finset.range (pts.length - 1)).filter (t ≤ ·),
      if hl : l + 1 < pts.length then
        bucketSqSum x y (pts[l]'(Nat.lt_of_succ_lt hl)) pts[l + 1] else 0
    let μR : ℝ := BR / AR
    regErrRight x y pts[t] = CR + μR ^ 2 * AR - 2 * μR * BR := by
  intro AR BR CR μR
  have hA : ((rightIdx x pts[t]).card : ℝ) = AR := by
    have h1 := sum_rightIdx_eq_sum_buckets x hx (fun _ => (1 : ℝ)) hne hlast hinc ht
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
    rw [h1]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · rw [bucketCount_eq_card, Finset.card_filter]
      simp only [Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
    · rfl
  have hB : ∑ i ∈ rightIdx x pts[t], y i = BR := by
    simp only [BR, bucketSum_eq_sum]
    exact sum_rightIdx_eq_sum_buckets x hx y hne hlast hinc ht
  have hC : ∑ i ∈ rightIdx x pts[t], y i ^ 2 = CR := by
    simp only [CR, bucketSqSum_eq_sum]
    exact sum_rightIdx_eq_sum_buckets x hx (fun i => y i ^ 2) hne hlast hinc ht
  have hμ : regMeanRight x y pts[t] = μR := by
    rw [regMeanRight_eq_setMean, setMean_eq_div, hA, hB]
  rw [regErrRight_eq_sumSqDev, sumSqDev_eq_moments, ← regMeanRight_eq_setMean, hμ, hA, hB, hC]

/-- Exact reconstruction of classification counts `classCountLeft` and `classCountRight` at
`pts[t]` from aggregated responsible-machine bucket label counts. -/
theorem mpc_reconstruct_classCounts {N m P : ℕ} (x : Fin m → ℕ) (hx : ∀ i, 1 ≤ x i ∧ x i ≤ N)
    (y : Fin m → Bool) (owner : Fin m → Fin P) {pts : List ℕ} (hne : pts ≠ [])
    (hhead : pts.head hne = 0) (hlast : pts.getLast hne = N)
    (hinc : ∀ k (hk : k + 1 < pts.length), pts[k] < pts[k + 1])
    {t : ℕ} (ht : t < pts.length) (u : Bool) :
    (classCountLeft x y u pts[t] : ℝ) =
      ∑ l : Fin t, ∑ q : Fin P,
        (mpcLocalClassCount x y owner u
          (pts[l.val]'(lt_trans l.isLt ht))
          (pts[l.val + 1]'(Nat.succ_le_of_lt l.isLt |>.trans_lt ht)) q : ℝ) ∧
    (classCountRight x y u pts[t] : ℝ) =
      ∑ l ∈ (Finset.range (pts.length - 1)).filter (t ≤ ·),
        if hl : l + 1 < pts.length then
          ∑ q : Fin P,
            (mpcLocalClassCount x y owner u (pts[l]'(Nat.lt_of_succ_lt hl)) pts[l + 1] q : ℝ)
        else 0 := by
  have hloc (a b : ℕ) :
      (∑ q : Fin P, (mpcLocalClassCount x y owner u a b q : ℝ)) =
        ∑ i : Fin m, if a < x i ∧ x i ≤ b then (if y i = u then (1 : ℝ) else 0) else 0 := by
    have h1 : ∀ q : Fin P, (mpcLocalClassCount x y owner u a b q : ℝ) =
        ∑ i : Fin m, if owner i = q ∧ a < x i ∧ x i ≤ b then
          (if y i = u then (1 : ℝ) else 0) else 0 := fun q => by
      simp only [mpcLocalClassCount, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one,
        Nat.cast_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : owner i = q <;> by_cases h2 : a < x i <;> by_cases h3 : x i ≤ b <;>
        by_cases h4 : y i = u <;> simp [h1, h2, h3, h4]
    rw [Finset.sum_congr rfl fun q _ => h1 q, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hmem : a < x i ∧ x i ≤ b
    · rw [ite_eq_left hmem, Finset.sum_eq_single (owner i)]
      · simp [hmem]
      · intro q _ hne'; simp [Ne.symm hne']
      · intro hnot; exact (hnot (Finset.mem_univ _)).elim
    · rw [ite_eq_right hmem]
      exact Finset.sum_eq_zero fun q _ => by simp [hmem]
  constructor
  · have hL := sum_leftIdx_eq_sum_buckets x hx (fun i => if y i = u then (1 : ℝ) else 0)
      hne hhead hinc ht
    have hcard : (classCountLeft x y u pts[t] : ℝ) =
        ∑ i ∈ leftIdx x pts[t], if y i = u then (1 : ℝ) else 0 := by
      rw [classCountLeft_eq_card, Finset.card_filter, Nat.cast_sum]
      have hLsum : (∑ i ∈ leftIdx x pts[t], if y i = u then (1 : ℝ) else 0) =
          ∑ i : Fin m, if x i ≤ pts[t] then (if y i = u then (1 : ℝ) else 0) else 0 := by
        have hset : leftIdx x pts[t] = Finset.univ.filter (fun i : Fin m => x i ≤ pts[t]) := by
          ext i; simp [mem_leftIdx]
        rw [hset, Finset.sum_filter]
      rw [hLsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : x i ≤ pts[t] <;> by_cases h2 : y i = u <;> simp [h1, h2]
    rw [hcard, hL]
    refine Finset.sum_congr rfl fun l _ => (hloc _ _).symm
  · have hR := sum_rightIdx_eq_sum_buckets x hx (fun i => if y i = u then (1 : ℝ) else 0)
      hne hlast hinc ht
    have hcard : (classCountRight x y u pts[t] : ℝ) =
        ∑ i ∈ rightIdx x pts[t], if y i = u then (1 : ℝ) else 0 := by
      rw [classCountRight_eq_card, Finset.card_filter, Nat.cast_sum]
      have hRsum : (∑ i ∈ rightIdx x pts[t], if y i = u then (1 : ℝ) else 0) =
          ∑ i : Fin m, if pts[t] < x i then (if y i = u then (1 : ℝ) else 0) else 0 := by
        have hset : rightIdx x pts[t] = Finset.univ.filter (fun i : Fin m => pts[t] < x i) := by
          ext i; simp [mem_rightIdx]
        rw [hset, Finset.sum_filter]
      rw [hRsum]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases h1 : pts[t] < x i <;> by_cases h2 : y i = u <;> simp [h1, h2]
    rw [hcard, hR]
    refine Finset.sum_congr rfl fun l _ => ?_
    split_ifs
    · exact (hloc _ _).symm
    · rfl

/-! ### Theorem `mpc:regression` (1)–(2) (`main.tex:884–909`) -/

/-- **Theorem `mpc:regression` (1) (`main.tex:887`, `893–899`)**:
With `√m` machines, `Õ(√m)` memory per machine, and `y_i ∈ [0, M]`, sampling each observation
with probability `p = min 1 (C log N / √m)` (`C ≥ 400`) sends at most
`2 * max (C √m log N) (3 log N) = Õ(√m)` samples to the central machine, generates at most
`⌊16 √m⌋₊ + 2 = O(√m)` candidate splits, evaluates exact `regLoss` on every candidate split in
`O(1)` MPC rounds via `lem:mpc-utility` (`≤ 2 √m + O(√m) = O(√m)` messages), and outputs
`jOut ∈ [1, N]` with `regLoss x y jOut ≤ regOpt N x y + 5 M² / √m` (i.e., `OPT + O(1 / √m)` for
`M = O(1)`) with probability at least `1 - 2 / N`. -/
theorem mpc_regression_additive {N m : ℕ} (hN : 2 ≤ N) (hm : 0 < m)
    (x : Fin m → ℕ) {y : Fin m → ℝ} {M C : ℝ} (hM : 0 < M) (hy : ∀ i, 0 ≤ y i ∧ y i ≤ M)
    (hC : 400 ≤ C) (p : I)
    (hp_eq : (p : ℝ) = min 1 (C * Real.log (N : ℝ) / Real.sqrt (m : ℝ))) :
    let ε := 5 * M ^ 2 / Real.sqrt (m : ℝ)
    let μ := max (C * Real.log (N : ℝ) * Real.sqrt (m : ℝ)) (3 * Real.log (N : ℝ))
    1 - 2 / (N : ℝ) ≤
      ((bernoulliSamplePMF m p).toOuterMeasure
        {ω |
          let est := fun a b => (sampledRangeCount x a b ω : ℝ) / (p : ℝ)
          let posSplits := (buildCandidateSplitsLoop N est (Real.sqrt (m : ℝ)) N 0).1
          let jOut := selectMinRegSplit x y posSplits
          posSplits.length ≤ ⌊16 * Real.sqrt (m : ℝ)⌋₊ + 2 ∧
          1 ≤ jOut ∧ jOut ≤ N ∧
          regLoss x y jOut ≤ regOpt N x y + ε ∧
          (totalSampled ω : ℝ) ≤ 2 * μ}).toReal := by
  intro ε μ
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsq : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  have hε_pos : 0 < ε := by positivity
  have hε'_eq : ε / (5 * M ^ 2) = 1 / Real.sqrt (m : ℝ) := by
    simp only [ε]; field_simp
  have hp_eq' : (p : ℝ) = min 1 (C * Real.log (N : ℝ) / (ε / (5 * M ^ 2) * (m : ℝ))) := by
    rw [hp_eq, hε'_eq]
    congr 2
    have hmul : 1 / Real.sqrt (m : ℝ) * (m : ℝ) = Real.sqrt (m : ℝ) := by
      rw [one_div_mul_eq_div, div_eq_iff hsq.ne', Real.mul_self_sqrt hmR.le]
    rw [hmul]
  have hreg :=
    regressionAdditive_highProb hN hm x hM hy hε_pos (by linarith : (8 : ℝ) ≤ C) p hp_eq'
  have h16 : 16 / (ε / (5 * M ^ 2)) = 16 * Real.sqrt (m : ℝ) := by
    rw [hε'_eq, one_div, div_inv_eq_mul]
  have hT : ε / (5 * M ^ 2) * (m : ℝ) = Real.sqrt (m : ℝ) := by
    rw [hε'_eq, one_div_mul_eq_div, div_eq_iff hsq.ne', Real.mul_self_sqrt hmR.le]
  have hμ_eq : max (C * Real.log (N : ℝ) / (ε / (5 * M ^ 2))) (3 * Real.log (N : ℝ)) = μ := by
    simp only [μ, hε'_eq, one_div, div_inv_eq_mul]
  simpa only [h16, hT, hμ_eq] using hreg

private theorem poly_lt_two_pow_batch_mul {N m c : ℕ} (hm : 0 < m) (hc : 1 ≤ c)
    (hN_poly : N ≤ m ^ c) {β : ℝ} (hβ0 : 0 < β) :
    N < 2 ^ ((c * batchRoundCount β) * batchStepSize m β) := by
  have h1 : m < 2 ^ (batchRoundCount β * batchStepSize m β) :=
    lt_two_pow_batchRoundCount_mul hm hβ0
  have h2 : m ^ c < (2 ^ (batchRoundCount β * batchStepSize m β)) ^ c :=
    Nat.pow_lt_pow_left h1 (by omega)
  rw [← pow_mul, show batchRoundCount β * batchStepSize m β * c =
      c * batchRoundCount β * batchStepSize m β by ring] at h2
  exact lt_of_le_of_lt hN_poly h2

/-- **Theorem `mpc:regression` (2) (`main.tex:888`, `903–909`)**:
Under the standing word discretization `y_i ∈ Δ ℤ ∩ [0, M]` (`Δ > 0`) and `N ≤ m ^ c` (`c ≥ 1`,
`N = poly(m)`), running `monotoneBatchGridOptimize` with `r = batchStepSize m β` (`≤ m ^ β`
queries per guess per round, fitting unconditionally in `Õ(m^β / ε²)` memory per machine) and
`rounds = c * batchRoundCount β = O(c / β)` rounds evaluates all batches via `lem:mpc-utility` and
outputs `jOut ∈ [1, N]` satisfying `regLoss x y jOut ≤ (1 + ε) * regOpt N x y`. -/
theorem mpc_regression_multiplicative {N m c : ℕ} (hN : 0 < N) (hm : 0 < m) (hc : 1 ≤ c)
    (hN_poly : N ≤ m ^ c) (x : Fin m → ℕ) {y : Fin m → ℝ} {M Δ ε β : ℝ}
    (hΔ : 0 < Δ) (hε : 0 < ε) (hβ0 : 0 < β)
    (hy : ∀ i, 0 ≤ y i ∧ y i ≤ M) (hgrid : ∀ i, ∃ k : ℤ, y i = (k : ℝ) * Δ) :
    let G := geomGrid (Δ ^ 2 / 2) ((m : ℝ) * M ^ 2) ε
    let r := batchStepSize m β
    let rounds := c * batchRoundCount β
    let jOut := monotoneBatchGridOptimize N (regErrLeft x y) (regErrRight x y) G r rounds
    (∀ jl jr, ((batchQueryPoints r jl jr).card : ℝ) ≤ (m : ℝ) ^ β) ∧
    1 ≤ jOut ∧ jOut ≤ N ∧ regLoss x y jOut ≤ (1 + ε) * regOpt N x y := by
  intro G r rounds jOut
  have hq : ∀ jl jr, ((batchQueryPoints r jl jr).card : ℝ) ≤ (m : ℝ) ^ β :=
    fun jl jr => batchQueryPoints_card_le_rpow hm hβ0 jl jr
  have hsteps : N < 2 ^ (rounds * r) := poly_lt_two_pow_batch_mul hm hc hN_poly hβ0
  obtain ⟨jStar, hj1, hjN, hopt⟩ := exists_regLoss_eq_regOpt hN x y
  have hcovL := exists_mem_geomGrid_approx (δmin := Δ ^ 2 / 2) (U := (m : ℝ) * M ^ 2) (ε := ε)
    (by positivity) hε (regErrLeft_nonneg x y jStar) (regErrLeft_le_mul_sq x hy jStar)
    (by
      rw [regErrLeft_eq_sumSqDev]
      exact sumSqDev_ge_of_grid (leftIdx x jStar) hΔ fun i _ => hgrid i)
  have hcovR := exists_mem_geomGrid_approx (δmin := Δ ^ 2 / 2) (U := (m : ℝ) * M ^ 2) (ε := ε)
    (by positivity) hε (regErrRight_nonneg x y jStar) (regErrRight_le_mul_sq x hy jStar)
    (by
      rw [regErrRight_eq_sumSqDev]
      exact sumSqDev_ge_of_grid (rightIdx x jStar) hΔ fun i _ => hgrid i)
  have hres := monotoneBatchGridOptimize_approx hN
    (fun a b _ hab _ => regErrLeft_mono x y hab)
    (fun a b _ hab _ => regErrRight_anti x y hab)
    hsteps hj1 hjN hcovL hcovR
  refine ⟨hq, hres.1, hres.2.1, ?_⟩
  rw [← hopt, regLoss_eq_div, regLoss_eq_div, mul_div_assoc']
  exact div_le_div_of_nonneg_right hres.2.2 (Nat.cast_nonneg m)

/-! ### Theorem 11 (MPC Classification, `main.tex:912–923`) -/

/-- **Theorem 11 (1) — Repaired `O(1)`-round MPC classification (`main.tex:276, 919`)**:
On `√m` machines with `Õ(√m)` memory, sampling with `p = min 1 (4 * C * log N / √m)` (`C ≥ 400`)
sends `Õ(√m)` samples to the central machine, builds at most `⌊64 √m⌋₊ + 2 = O(√m)` candidate
splits, evaluates exact `classLoss` on every candidate split in `O(1)` rounds via `lem:mpc-utility`,
and outputs `jOut ∈ [1, N]` with `classLoss x y jOut ≤ classOpt N x y + 1 / √m` with probability
at least `1 - 2 / N`. -/
theorem mpc_classification_additive_const_rounds {N m : ℕ} (hN : 2 ≤ N) (hm : 0 < m)
    (x : Fin m → ℕ) (y : Fin m → Bool) {C : ℝ} (hC : 400 ≤ C) (p : I)
    (hp_eq : (p : ℝ) = min 1 (4 * C * Real.log (N : ℝ) / Real.sqrt (m : ℝ))) :
    let μ := max (4 * C * Real.log (N : ℝ) * Real.sqrt (m : ℝ)) (3 * Real.log (N : ℝ))
    1 - 2 / (N : ℝ) ≤
      ((bernoulliSamplePMF m p).toOuterMeasure
        {ω |
          let est := fun a b => (sampledRangeCount x a b ω : ℝ) / (p : ℝ)
          let posSplits := (buildCandidateSplitsLoop N est (Real.sqrt (m : ℝ) / 4) N 0).1
          let jOut := selectMinClassSplit x y posSplits
          posSplits.length ≤ ⌊64 * Real.sqrt (m : ℝ)⌋₊ + 2 ∧
          1 ≤ jOut ∧ jOut ≤ N ∧
          classLoss x y jOut ≤ classOpt N x y + 1 / Real.sqrt (m : ℝ) ∧
          (totalSampled ω : ℝ) ≤ 2 * μ}).toReal := by
  intro μ
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsq : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hmR
  set ε : ℝ := 1 / Real.sqrt (m : ℝ)
  have hε_pos : 0 < ε := by positivity
  have hT : (ε / 4) * (m : ℝ) = Real.sqrt (m : ℝ) / 4 := by
    simp only [ε]
    rw [div_div, one_div_mul_eq_div, div_eq_div_iff (by positivity) (by norm_num)]
    nlinarith [Real.mul_self_sqrt hmR.le]
  have hp_eq' : (p : ℝ) = min 1 (C * Real.log (N : ℝ) / ((ε / 4) * (m : ℝ))) := by
    rw [hp_eq, hT]
    congr 1; field_simp
  have hcls := classificationAdditiveTwoPass_highProb hN hm x y hε_pos hC p hp_eq'
  have h64 : 16 / (ε / 4) = 64 * Real.sqrt (m : ℝ) := by
    simp only [ε]; field_simp; ring
  have hμ_eq : max (C * Real.log (N : ℝ) / (ε / 4)) (3 * Real.log (N : ℝ)) = μ := by
    simp only [μ, ε]
    congr 1; field_simp
  simpa only [h64, hT, hμ_eq] using hcls

/-- **Theorem 11 (1) — 1-round MPC classification sampling bound (`main.tex:912, 919`)**:
Running 1-round uniform sampling with `p = min 1 (C log N / √m)` (`C ≥ 408`, `N ≥ 8`) on `√m`
machines (`Õ(√m)` memory) achieves additive error `m ^ (-1 / 4)` with probability at least
`1 - 2 / N`. -/
theorem mpc_classification_additive_one_round_sampling {N m : ℕ} (hN : 8 ≤ N) (hm : 0 < m)
    (x : Fin m → ℕ) (y : Fin m → Bool) {C : ℝ} (hC : 408 ≤ C) (p : I)
    (hp_eq : (p : ℝ) = min 1 (C * Real.log (N : ℝ) / Real.sqrt (m : ℝ))) :
    let ε := (m : ℝ) ^ (-(1 / 4 : ℝ))
    let μ := max (C * Real.log (N : ℝ) * Real.sqrt (m : ℝ)) (3 * Real.log (N : ℝ))
    1 - 2 / (N : ℝ) ≤
      ((bernoulliSamplePMF m p).toOuterMeasure
        {ω | let jOut := alg4SelectSplit N x y (p : ℝ) ω
             1 ≤ jOut ∧ jOut ≤ N ∧
             classLoss x y jOut ≤ classOpt N x y + ε ∧
             (totalSampled ω : ℝ) ≤ 2 * μ}).toReal := by
  intro ε μ
  have hmR : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hε0 : 0 < ε := Real.rpow_pos_of_pos hmR _
  have hε1 : ε ≤ 1 := by
    calc ε = (m : ℝ) ^ (-(1 / 4 : ℝ)) := rfl
      _ ≤ (m : ℝ) ^ (0 : ℝ) := Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
      _ = 1 := Real.rpow_zero _
  have hε2 : ε ^ 2 = (Real.sqrt (m : ℝ))⁻¹ := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hmR.le]
    calc ε ^ 2 = ((m : ℝ) ^ (-(1 / 4 : ℝ))) ^ (2 : ℝ) := (Real.rpow_natCast _ 2).symm
      _ = (m : ℝ) ^ (-(1 / 4 : ℝ) * 2) := (Real.rpow_mul hmR.le _ _).symm
      _ = (m : ℝ) ^ (-(1 / 2 : ℝ)) := by norm_num
  have hε2m : ε ^ 2 * (m : ℝ) = Real.sqrt (m : ℝ) := by
    rw [hε2, inv_mul_eq_div, div_eq_iff (Real.sqrt_pos.mpr hmR).ne', Real.mul_self_sqrt hmR.le]
  have hp_eq' : (p : ℝ) = min 1 (C * Real.log (N : ℝ) / (ε ^ 2 * (m : ℝ))) := by
    rw [hp_eq, hε2m]
  have hcls := classificationAdditiveSampling_highProb hN hm x y hε0 hε1 hC p hp_eq'
  have hμ_eq : max (C * Real.log (N : ℝ) / ε ^ 2) (3 * Real.log (N : ℝ)) = μ := by
    simp only [μ, hε2, div_inv_eq_mul]
  simpa only [hμ_eq] using hcls

/-- **Theorem 11 (2) (`main.tex:920`)**:
For `N ≤ m ^ c` (`c ≥ 1`) and `β ∈ (0, 1)`, running `monotoneBatchGridOptimize` over
`intGeomGrid m ε` with `r = batchStepSize m β` (`≤ m ^ β` queries per guess per round, fitting in
`Õ(m^β / ε²)` memory per machine) and `rounds = c * batchRoundCount β = O(c / β)` rounds evaluates
all batches via `lem:mpc-utility` and outputs `jOut ∈ [1, N]` with
`classLoss x y jOut ≤ (1 + ε) * classOpt N x y`. -/
theorem mpc_classification_multiplicative {N m c : ℕ} (hN : 0 < N) (hm : 0 < m) (hc : 1 ≤ c)
    (hN_poly : N ≤ m ^ c) (x : Fin m → ℕ) (y : Fin m → Bool) {ε β : ℝ}
    (hε : 0 < ε) (hβ0 : 0 < β) :
    let G := intGeomGrid m ε
    let r := batchStepSize m β
    let rounds := c * batchRoundCount β
    let jOut := monotoneBatchGridOptimize N (fun j => (classErrLeft x y j : ℝ))
      (fun j => (classErrRight x y j : ℝ)) G r rounds
    (∀ jl jr, ((batchQueryPoints r jl jr).card : ℝ) ≤ (m : ℝ) ^ β) ∧
    1 ≤ jOut ∧ jOut ≤ N ∧ classLoss x y jOut ≤ (1 + ε) * classOpt N x y := by
  intro G r rounds jOut
  have hq : ∀ jl jr, ((batchQueryPoints r jl jr).card : ℝ) ≤ (m : ℝ) ^ β :=
    fun jl jr => batchQueryPoints_card_le_rpow hm hβ0 jl jr
  have hsteps : N < 2 ^ (rounds * r) := poly_lt_two_pow_batch_mul hm hc hN_poly hβ0
  obtain ⟨jStar, hj1, hjN, hopt⟩ := exists_classLoss_eq_classOpt hN x y
  have hcovL := exists_mem_intGeomGrid_approx hε (classErrLeft_le x y jStar)
  have hcovR := exists_mem_intGeomGrid_approx hε (classErrRight_le x y jStar)
  have hres := monotoneBatchGridOptimize_approx hN
    (errL := fun j => (classErrLeft x y j : ℝ)) (errR := fun j => (classErrRight x y j : ℝ))
    (fun a b _ hab _ => by exact_mod_cast classErrLeft_mono x y hab)
    (fun a b _ hab _ => by exact_mod_cast classErrRight_anti x y hab)
    hsteps hj1 hjN hcovL hcovR
  refine ⟨hq, hres.1, hres.2.1, ?_⟩
  rw [← hopt, classLoss_eq_div, classLoss_eq_div, mul_div_assoc']
  exact div_le_div_of_nonneg_right hres.2.2 (Nat.cast_nonneg m)

end Papers.arxiv_2403_19867
