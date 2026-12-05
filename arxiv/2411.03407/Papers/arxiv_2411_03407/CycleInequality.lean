module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jannik Irmai, Lucas Fabian Naumann, Bjoern
   Andres, "Chorded cycle facets of the clique partitioning polytope", arXiv:2411.03407 (v1),
   https://arxiv.org/abs/2411.03407. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.IntegerProgramming.ChvatalGomory
public import Mathlib.Data.ZMod.Basic
public import Papers.arxiv_2411_03407.Polytope

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Chorded Cycle Inequalities and Chvátal–Gomory Validity

Formalization of the $q$-chorded $k$-cycle inequalities for the clique partitioning polytope
$\mathrm{CP}_k$ and their derivation as Chvátal–Gomory cuts of the LP relaxation:

- **Cycle edges and $p$-chords**: `natCast_zmod_ne_zero_of_pos_of_lt`, `one_ne_zero_zmod`,
  `q_ne_zero_zmod`, `zmodFin`, `chordEdge`, `cycleEdge`, `chordEdge_one`, `chordEdge_symm`,
  `chordEdge_eq_iff`, `cycleEdge_injective_of_three_le`, and `exists_chordEdge_le_half`.
- **The $q$-chorded $k$-cycle inequality**: `qChordedCycleIntVec`, `qChordedCycleVec`,
  `qChordedCycleRHS`, `qChordedCycleVec_eq_intCast`, `qChordedCycleVec_dotProduct`,
  `qChordedCycleVec_cycleEdge`, `qChordedCycleVec_qChord`, `qChordedCycleVec_of_ne`,
  `qChordedCycleVec_chordEdge_of_ne`, and `qChordedCycleVec_ne_zero`.
- **Chvátal–Gomory cut derivation**: `lpRelaxation`, `cliquePartitionPolytope_subset_lpRelaxation`,
  `cycleInequality_of_mem_lpRelaxation`, `qChordedCycle_mem_elemCGClosure`, and
  `qChordedCycle_valid`.

## Source correspondence

- `sections/chorded-cycles.tex` (`arXiv:2411.03407v1`, Section 4):
  cycle edges $\{i, i+1\}$, $p$-chords $\{i, i+p\}$, and the $q$-chorded $k$-cycle inequality
  `\eqref{eq:q-chored-k-cycle}` (`lem:valid`).
- `sections/appendix.tex` (`arXiv:2411.03407v1`, Appendix A.1):
  derivation of the $q$-chorded $k$-cycle inequality as a Chvátal–Gomory cut from box and triangle
  inequalities.
-/

@[expose] public section

open Finset Set

namespace Papers.arxiv_2411_03407

/-! ### 1. Cycle $V_k = \mathbb{Z}_k$, cycle edges $\{i, i+1\}$, and $p$-chords $\{i, i+p\}$ -/

section CycleEdges

/-- Any natural number $m$ with $0 < m < k$ is nonzero in $\mathbb{Z}_k$. -/
theorem natCast_zmod_ne_zero_of_pos_of_lt {k m : ℕ} (hm0 : 0 < m) (hmk : m < k) :
    (m : ZMod k) ≠ 0 := fun h ↦ by
  have hle : k ≤ m := Nat.le_of_dvd hm0 ((ZMod.natCast_eq_zero_iff m k).mp h)
  omega

/-- For $k \ge 2$, the element $1 \in \mathbb{Z}_k$ is nonzero. -/
theorem one_ne_zero_zmod {k : ℕ} (hk : 2 ≤ k) : (1 : ZMod k) ≠ 0 := by
  simpa using natCast_zmod_ne_zero_of_pos_of_lt (k := k) (m := 1) (by omega) (by omega)

/-- For $2 \le q$ and $2q \le k$, the element $q \in \mathbb{Z}_k$ is nonzero. -/
theorem q_ne_zero_zmod {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k) : (q : ZMod k) ≠ 0 :=
  natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega)

/-- Canonical equivalence between $\mathbb{Z}_k$ and `Fin k` for $k \ge 2$. -/
def zmodFin {k : ℕ} (hk : 2 ≤ k) : ZMod k ≃ Fin k where
  toFun i := ⟨i.val, by let _ : NeZero k := ⟨by omega⟩; exact ZMod.val_lt i⟩
  invFun i := (i.val : ZMod k)
  left_inv i := by let _ : NeZero k := ⟨by omega⟩; exact ZMod.natCast_zmod_val i
  right_inv i := by ext; simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]

/-- The underlying natural-number value of `zmodFin hk i` equals `i.val`. -/
@[simp] theorem zmodFin_apply_val {k : ℕ} (hk : 2 ≤ k) (i : ZMod k) :
    (zmodFin hk i).val = i.val := rfl

/-- Applying `(zmodFin hk).symm` to `i : Fin k` casts `i.val` into $\mathbb{Z}_k$. -/
@[simp] theorem zmodFin_symm_apply {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    (zmodFin hk).symm i = (i.val : ZMod k) := rfl

/-- The underlying natural-number value of `(zmodFin hk).symm i` equals `i.val`. -/
theorem val_zmodFin_symm {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    ((zmodFin hk).symm i).val = i.val := by
  simp [ZMod.val_natCast, Nat.mod_eq_of_lt i.isLt]

/-- Round-trip identity for `zmodFin hk` after `(zmodFin hk).symm`. -/
theorem zmodFin_apply_symm {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    zmodFin hk ((zmodFin hk).symm i) = i := (zmodFin hk).apply_symm_apply i

/-- Round-trip identity for `(zmodFin hk).symm` after `zmodFin hk`. -/
theorem zmodFin_symm_apply_self {k : ℕ} (hk : 2 ≤ k) (i : ZMod k) :
    (zmodFin hk).symm (zmodFin hk i) = i := (zmodFin hk).symm_apply_apply i

/-- The map `zmodFin hk` is injective. -/
theorem zmodFin_injective {k : ℕ} (hk : 2 ≤ k) : Function.Injective (zmodFin hk) :=
  (zmodFin hk).injective

/-- The map `(zmodFin hk).symm` is injective. -/
theorem zmodFin_symm_injective {k : ℕ} (hk : 2 ≤ k) : Function.Injective (zmodFin hk).symm :=
  (zmodFin hk).symm.injective

/-- The $p$-chord $\{i, i + p\} \in E_k$ for $i, p \in \mathbb{Z}_k$ with $p \ne 0$. -/
def chordEdge {k : ℕ} (hk : 2 ≤ k) (i p : ZMod k) (hp : p ≠ 0) : CompleteEdge k :=
  edgePair (zmodFin hk i) (zmodFin hk (i + p))
    fun h ↦ hp (add_eq_left.mp ((zmodFin hk).injective h).symm)

/-- Definitional unfolding of `chordEdge`. -/
theorem chordEdge_def {k : ℕ} (hk : 2 ≤ k) (i p : ZMod k) (hp : p ≠ 0) :
    chordEdge hk i p hp =
      edgePair (zmodFin hk i) (zmodFin hk (i + p))
        fun h ↦ hp (add_eq_left.mp ((zmodFin hk).injective h).symm) := rfl

/-- The cycle edge $\{i, i + 1\} \in E_k$ for $i \in \mathbb{Z}_k$. -/
def cycleEdge {k : ℕ} (hk : 2 ≤ k) (i : ZMod k) : CompleteEdge k :=
  chordEdge hk i 1 (one_ne_zero_zmod hk)

/-- Definitional unfolding of `cycleEdge`. -/
theorem cycleEdge_def {k : ℕ} (hk : 2 ≤ k) (i : ZMod k) :
    cycleEdge hk i = chordEdge hk i 1 (one_ne_zero_zmod hk) := rfl

/-- A $1$-chord $\{i, i + 1\}$ coincides with `cycleEdge hk i`. -/
@[simp] theorem chordEdge_one {k : ℕ} (hk : 2 ≤ k) (i : ZMod k)
    (h1 : (1 : ZMod k) ≠ 0 := one_ne_zero_zmod hk) :
    chordEdge hk i 1 h1 = cycleEdge hk i := rfl

/-- Reversing a $p$-chord from $i + p$ by $-p$ yields the same undirected edge $\{i, i + p\}$. -/
theorem chordEdge_symm {k : ℕ} (hk : 2 ≤ k) (i p : ZMod k) (hp : p ≠ 0)
    (hnp : -p ≠ 0 := neg_ne_zero.mpr hp) :
    chordEdge hk (i + p) (-p) hnp = chordEdge hk i p hp := by
  simp only [chordEdge_def, add_neg_cancel_right]; exact edgePair_symm _ _ _

/-- Equality characterization for $p$-chords in $\mathbb{Z}_k$. -/
theorem chordEdge_eq_iff {k : ℕ} (hk : 2 ≤ k) {i j p r : ZMod k} (hp : p ≠ 0) (hr : r ≠ 0) :
    chordEdge hk i p hp = chordEdge hk j r hr ↔
      (i = j ∧ p = r) ∨ (i = j + r ∧ p = -r) := by
  rw [chordEdge_def, chordEdge_def, edgePair_eq_iff]
  simp only [(zmodFin hk).injective.eq_iff]
  constructor
  · rintro (⟨rfl, h⟩ | ⟨rfl, h⟩)
    · exact Or.inl ⟨rfl, add_left_cancel h⟩
    · refine Or.inr ⟨rfl, eq_neg_of_add_eq_zero_right ?_⟩; rwa [add_assoc, add_eq_left] at h
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr ⟨rfl, by simp⟩

/-- For $k \ge 3$, the map $i \mapsto \{i, i + 1\}$ from $\mathbb{Z}_k$ to $E_k$ is injective. -/
theorem cycleEdge_injective_of_three_le {k : ℕ} (hk : 3 ≤ k) :
    Function.Injective (cycleEdge (by omega : 2 ≤ k)) := fun i j hij ↦ by
  rw [cycleEdge_def, cycleEdge_def, chordEdge_eq_iff] at hij
  rcases hij with ⟨rfl, -⟩ | ⟨-, h1⟩
  · rfl
  · refine False.elim (natCast_zmod_ne_zero_of_pos_of_lt (k := k) (m := 2)
      (by omega) (by omega) ?_)
    calc ((2 : ℕ) : ZMod k) = (1 : ZMod k) + 1 := by norm_num
      _ = 0 := eq_neg_iff_add_eq_zero.mp h1

/-- Every edge of $K_k$ ($k \ge 2$) is a $p$-chord $\{i, i + p\}$ with $1 \le p \le k / 2$. -/
theorem exists_chordEdge_le_half {k : ℕ} (hk : 2 ≤ k) (e : CompleteEdge k) :
    ∃ (i : ZMod k) (p : ℕ) (hp1 : 1 ≤ p) (hpk : 2 * p ≤ k),
      e = chordEdge hk i (p : ZMod k)
        (natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega)) := by
  let _ : NeZero k := ⟨by omega⟩
  induction e using CompleteEdge.ind with
  | h u v huv =>
    let i₀ : ZMod k := (zmodFin hk).symm u
    let j₀ : ZMod k := (zmodFin hk).symm v
    have hij₀ : i₀ ≠ j₀ := fun h ↦ huv ((zmodFin hk).symm.injective h)
    let d : ℕ := (j₀ - i₀).val
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun hd0 ↦
      hij₀ (sub_eq_zero.mp ((ZMod.val_eq_zero (j₀ - i₀)).mp hd0)).symm
    have hd_lt : d < k := ZMod.val_lt (j₀ - i₀)
    have hjd : i₀ + (d : ZMod k) = j₀ := by
      dsimp [d]
      rw [ZMod.natCast_zmod_val, add_sub_cancel]
    by_cases hle : 2 * d ≤ k
    · refine ⟨i₀, d, hd_pos, hle, ?_⟩
      rw [chordEdge_def, edgePair_eq_iff]
      exact Or.inl ⟨(zmodFin_apply_symm hk u).symm,
        by rw [hjd]; exact (zmodFin_apply_symm hk v).symm⟩
    · let d' : ℕ := k - d
      have hd'_pos : 1 ≤ d' := by omega
      have hd'_le : 2 * d' ≤ k := by omega
      have hid' : j₀ + (d' : ZMod k) = i₀ := by
        dsimp [d']
        rw [Nat.cast_sub hd_lt.le, ZMod.natCast_self, zero_sub, ← hjd]
        ring
      refine ⟨j₀, d', hd'_pos, hd'_le, ?_⟩
      rw [chordEdge_def, edgePair_eq_iff]
      exact Or.inr ⟨by rw [hid']; exact (zmodFin_apply_symm hk u).symm,
        (zmodFin_apply_symm hk v).symm⟩

end CycleEdges

/-! ### 2. The $q$-chorded $k$-cycle inequality -/

section QChordedCycleDef

/-- The integer normal vector $a \in \mathbb{Z}^{E_k}$ of the $q$-chorded $k$-cycle inequality
for $2 \le q$ and $2q \le k$. -/
def qChordedCycleIntVec (k q : ℕ) (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k) : CompleteEdge k → ℤ :=
  let _ : NeZero k := ⟨by omega⟩
  let hk : 2 ≤ k := by omega
  let hq0 : (q : ZMod k) ≠ 0 := q_ne_zero_zmod hq2 hqk
  ∑ i : ZMod k,
    (Pi.single (cycleEdge hk i) (1 : ℤ) - Pi.single (chordEdge hk i (q : ZMod k) hq0) 1)

/-- Definitional unfolding of `qChordedCycleIntVec`. -/
theorem qChordedCycleIntVec_def (k q : ℕ) (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k) :
    qChordedCycleIntVec k q hq2 hqk =
      (let _ : NeZero k := ⟨by omega⟩
       let hk : 2 ≤ k := by omega
       let hq0 : (q : ZMod k) ≠ 0 := q_ne_zero_zmod hq2 hqk
       ∑ i : ZMod k,
         (Pi.single (cycleEdge hk i) (1 : ℤ) - Pi.single (chordEdge hk i (q : ZMod k) hq0) 1)) :=
  rfl

/-- The real normal vector $a \in \mathbb{R}^{E_k}$ of the $q$-chorded $k$-cycle inequality. -/
noncomputable def qChordedCycleVec (k q : ℕ) (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k) :
    CompleteEdge k → ℝ :=
  fun e ↦ (qChordedCycleIntVec k q hq2 hqk e : ℝ)

/-- Definitional unfolding of `qChordedCycleVec`. -/
theorem qChordedCycleVec_def (k q : ℕ) (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k) :
    qChordedCycleVec k q hq2 hqk = fun e ↦ (qChordedCycleIntVec k q hq2 hqk e : ℝ) := rfl

/-- Each coordinate of `qChordedCycleVec` is the integer cast of `qChordedCycleIntVec`. -/
theorem qChordedCycleVec_eq_intCast (k q : ℕ) (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (e : CompleteEdge k) :
    qChordedCycleVec k q hq2 hqk e = (qChordedCycleIntVec k q hq2 hqk e : ℝ) := rfl

/-- The right-hand side $k - \lceil k / q \rceil$ of the $q$-chorded $k$-cycle inequality. -/
noncomputable def qChordedCycleRHS (k q : ℕ) : ℝ :=
  (k : ℝ) - (Nat.ceil ((k : ℝ) / (q : ℝ)) : ℝ)

/-- Definitional unfolding of `qChordedCycleRHS`. -/
theorem qChordedCycleRHS_def (k q : ℕ) :
    qChordedCycleRHS k q = (k : ℝ) - (Nat.ceil ((k : ℝ) / (q : ℝ)) : ℝ) := rfl

/-- Inner-product expansion of the $q$-chorded $k$-cycle inequality:
$a^\top x = \sum_{i \in \mathbb{Z}_k} (x_{\{i, i+1\}} - x_{\{i, i+q\}})$. -/
theorem qChordedCycleVec_dotProduct {k q : ℕ} [NeZero k] (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (hk : 2 ≤ k := by omega) (hq0 : (q : ZMod k) ≠ 0 := q_ne_zero_zmod hq2 hqk)
    (x : CompleteEdge k → ℝ) :
    qChordedCycleVec k q hq2 hqk ⬝ᵥ x =
      ∑ i : ZMod k, (x (cycleEdge hk i) - x (chordEdge hk i (q : ZMod k) hq0)) := by
  rw [dotProduct]
  have hcoord : ∀ e : CompleteEdge k, qChordedCycleVec k q hq2 hqk e =
      ∑ i : ZMod k, ((if cycleEdge hk i = e then (1 : ℝ) else 0) -
        if chordEdge hk i (q : ZMod k) hq0 = e then 1 else 0) := fun e ↦ by
    simp only [qChordedCycleVec_def, qChordedCycleIntVec_def, Finset.sum_apply, Pi.sub_apply,
      Pi.single_apply, eq_comm (a := e), Int.cast_sum, Int.cast_sub, Int.cast_ite, Int.cast_one,
      Int.cast_zero]
  simp_rw [hcoord, Finset.sum_mul, sub_mul, ite_mul, one_mul, zero_mul, Finset.sum_sub_distrib]
  conv_lhs => arg 1; rw [Finset.sum_comm]
  conv_lhs => arg 2; rw [Finset.sum_comm]
  simp

/-- No cycle edge $\{i, i+1\}$ coincides with a $q$-chord $\{j, j+q\}$ when $2 \le q$ and
$2q \le k$. -/
theorem cycleEdge_ne_qChord {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (hk : 2 ≤ k := by omega) (hq0 : (q : ZMod k) ≠ 0 := q_ne_zero_zmod hq2 hqk)
    (i j : ZMod k) : cycleEdge hk i ≠ chordEdge hk j (q : ZMod k) hq0 := fun h ↦ by
  rw [cycleEdge_def, chordEdge_eq_iff] at h
  rcases h with ⟨-, h1q⟩ | ⟨-, h1nq⟩
  · exact natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega)
      (by rw [Nat.cast_sub (by omega), Nat.cast_one, ← h1q, sub_self] :
        ((q - 1 : ℕ) : ZMod k) = 0)
  · exact natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega)
      (by rw [Nat.cast_add, Nat.cast_one, h1nq, add_neg_cancel] :
        ((q + 1 : ℕ) : ZMod k) = 0)

private lemma qChord_eq_iff {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (hk : 2 ≤ k := by omega) (hq0 : (q : ZMod k) ≠ 0 := q_ne_zero_zmod hq2 hqk)
    (i j : ZMod k) :
    chordEdge hk j (q : ZMod k) hq0 = chordEdge hk i (q : ZMod k) hq0 ↔
      j = i ∨ (2 * q = k ∧ j = i + (q : ZMod k)) := by
  rw [chordEdge_eq_iff]
  have hneg : (q : ZMod k) = -(q : ZMod k) ↔ 2 * q = k := by
    rw [eq_neg_iff_add_eq_zero]
    have h2q : ((2 * q : ℕ) : ZMod k) = (q : ZMod k) + (q : ZMod k) := by push_cast; ring
    rw [← h2q, ZMod.natCast_eq_zero_iff]
    exact ⟨fun hd ↦ by have := Nat.le_of_dvd (by omega) hd; omega, fun heq ↦ heq ▸ dvd_refl k⟩
  constructor
  · rintro (⟨rfl, -⟩ | ⟨rfl, h⟩) <;> [exact Or.inl rfl; exact Or.inr ⟨hneg.mp h, rfl⟩]
  · rintro (rfl | ⟨h2q, rfl⟩) <;> [exact Or.inl ⟨rfl, rfl⟩; exact Or.inr ⟨rfl, hneg.mpr h2q⟩]

private lemma qChordedCycleVec_eq_card_sub {k q : ℕ} [NeZero k] (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (hk : 2 ≤ k := by omega) (hq0 : (q : ZMod k) ≠ 0 := q_ne_zero_zmod hq2 hqk)
    (e : CompleteEdge k) :
    qChordedCycleVec k q hq2 hqk e =
      ((Finset.univ.filter fun j : ZMod k ↦ cycleEdge hk j = e).card : ℝ) -
        ((Finset.univ.filter fun j : ZMod k ↦ chordEdge hk j (q : ZMod k) hq0 = e).card : ℝ) := by
  classical
  rw [qChordedCycleVec_def, qChordedCycleIntVec_def]
  simp only [Finset.sum_apply, Pi.sub_apply, Pi.single_apply, eq_comm (a := e), Finset.sum_boole,
    Finset.sum_sub_distrib, Int.cast_sub, Int.cast_natCast]

private lemma filter_univ_eq_empty {α : Type*} [Fintype α] (p : α → Prop) [DecidablePred p]
    (hp : ∀ a, ¬ p a) : (Finset.univ.filter p) = ∅ := by ext a; simp [hp a]

/-- On every cycle edge $\{i, i + 1\}$, `qChordedCycleVec` evaluates to `1`. -/
@[simp] theorem qChordedCycleVec_cycleEdge {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (hk : 2 ≤ k := by omega) (i : ZMod k) :
    qChordedCycleVec k q hq2 hqk (cycleEdge hk i) = 1 := by
  classical
  let _ : NeZero k := ⟨by omega⟩
  let hq0 : (q : ZMod k) ≠ 0 := q_ne_zero_zmod hq2 hqk
  rw [qChordedCycleVec_eq_card_sub hq2 hqk hk hq0,
    (by ext j; simp [(cycleEdge_injective_of_three_le (by omega : 3 ≤ k)).eq_iff] :
      (Finset.univ.filter fun j : ZMod k ↦ cycleEdge hk j = cycleEdge hk i) = {i}),
    filter_univ_eq_empty _ fun j ↦ (cycleEdge_ne_qChord hq2 hqk hk hq0 i j).symm,
    Finset.card_singleton, Finset.card_empty]
  norm_num

/-- On every $q$-chord $\{i, i + q\}$, `qChordedCycleVec` evaluates to `-2` if $2q = k$ and `-1`
otherwise. -/
@[simp] theorem qChordedCycleVec_qChord {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (hk : 2 ≤ k := by omega) (hq0 : (q : ZMod k) ≠ 0 := q_ne_zero_zmod hq2 hqk) (i : ZMod k) :
    qChordedCycleVec k q hq2 hqk (chordEdge hk i (q : ZMod k) hq0) =
      if 2 * q = k then -2 else -1 := by
  classical
  let _ : NeZero k := ⟨by omega⟩
  rw [qChordedCycleVec_eq_card_sub hq2 hqk hk hq0,
    filter_univ_eq_empty _ fun j ↦ cycleEdge_ne_qChord hq2 hqk hk hq0 j i,
    Finset.card_empty]
  by_cases h2q : 2 * q = k
  · rw [(by ext j; simp [qChord_eq_iff hq2 hqk hk hq0 i j, h2q] :
        (Finset.univ.filter fun j : ZMod k ↦
          chordEdge hk j (q : ZMod k) hq0 = chordEdge hk i (q : ZMod k) hq0) =
          {i, i + (q : ZMod k)}),
      Finset.card_pair fun h ↦ hq0 (add_eq_left.mp h.symm)]
    simp [h2q]
  · rw [(by ext j; simp [qChord_eq_iff hq2 hqk hk hq0 i j, h2q] :
        (Finset.univ.filter fun j : ZMod k ↦
          chordEdge hk j (q : ZMod k) hq0 = chordEdge hk i (q : ZMod k) hq0) = {i}),
      Finset.card_singleton]
    simp [h2q]

/-- On every edge $e \in E_k$ that is neither a cycle edge nor a $q$-chord, `qChordedCycleVec`
evaluates to `0`. -/
theorem qChordedCycleVec_of_ne {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (hk : 2 ≤ k := by omega) (hq0 : (q : ZMod k) ≠ 0 := q_ne_zero_zmod hq2 hqk)
    {e : CompleteEdge k} (hcyc : ∀ i : ZMod k, e ≠ cycleEdge hk i)
    (hchord : ∀ i : ZMod k, e ≠ chordEdge hk i (q : ZMod k) hq0) :
    qChordedCycleVec k q hq2 hqk e = 0 := by
  classical
  let _ : NeZero k := ⟨by omega⟩
  rw [qChordedCycleVec_eq_card_sub hq2 hqk hk hq0,
    filter_univ_eq_empty _ fun j ↦ (hcyc j).symm,
    filter_univ_eq_empty _ fun j ↦ (hchord j).symm, Finset.card_empty]
  norm_num

/-- On a $p$-chord with $1 \le p \le k / 2$ and $p \ne q$, `qChordedCycleVec` evaluates to `1`
if $p = 1$ and `0` otherwise. -/
theorem qChordedCycleVec_chordEdge_of_ne {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (hk : 2 ≤ k := by omega) (i : ZMod k) {p : ℕ} (hp1 : 1 ≤ p) (hpk : 2 * p ≤ k)
    (hpq : p ≠ q)
    (hp0 : (p : ZMod k) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega)) :
    qChordedCycleVec k q hq2 hqk (chordEdge hk i (p : ZMod k) hp0) =
      if p = 1 then 1 else 0 := by
  by_cases hp1_eq : p = 1
  · subst hp1_eq
    simp
  · simp only [hp1_eq, ↓reduceIte]
    refine qChordedCycleVec_of_ne hq2 hqk hk (q_ne_zero_zmod hq2 hqk) ?_ ?_
    · intro j h
      rw [cycleEdge_def, chordEdge_eq_iff] at h
      rcases h with ⟨-, hp1'⟩ | ⟨-, hpn1⟩
      · exact natCast_zmod_ne_zero_of_pos_of_lt (k := k) (m := p - 1) (by omega) (by omega)
          (by rw [Nat.cast_sub hp1, Nat.cast_one, hp1', sub_self])
      · exact natCast_zmod_ne_zero_of_pos_of_lt (k := k) (m := p + 1) (by omega) (by omega)
          (by rw [Nat.cast_add, Nat.cast_one, hpn1, neg_add_cancel])
    · intro j h
      rw [chordEdge_eq_iff] at h
      rcases h with ⟨-, hpq'⟩ | ⟨-, hpnq⟩
      · rcases lt_or_gt_of_ne hpq with hlt | hgt
        · exact natCast_zmod_ne_zero_of_pos_of_lt (k := k) (m := q - p) (by omega) (by omega)
            (by rw [Nat.cast_sub hlt.le, hpq', sub_self])
        · exact natCast_zmod_ne_zero_of_pos_of_lt (k := k) (m := p - q) (by omega) (by omega)
            (by rw [Nat.cast_sub hgt.le, hpq', sub_self])
      · exact natCast_zmod_ne_zero_of_pos_of_lt (k := k) (m := p + q) (by omega) (by omega)
          (by rw [Nat.cast_add, hpnq, neg_add_cancel])

/-- The normal vector `qChordedCycleVec k q hq2 hqk` is nonzero. -/
theorem qChordedCycleVec_ne_zero (k q : ℕ) (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k) :
    qChordedCycleVec k q hq2 hqk ≠ 0 := fun h0 ↦ by
  have h1 := congrFun h0 (cycleEdge (by omega) 0)
  rw [qChordedCycleVec_cycleEdge, Pi.zero_apply] at h1; norm_num at h1

end QChordedCycleDef

/-! ### 3. Chvátal–Gomory cut derivation (`lem:valid`, Appendix A.1) -/

section ValidChvatalGomory

/-- The LP relaxation of the clique partitioning polytope $\mathrm{CP}_k$, cut out by the box
inequalities $0 \le x_e \le 1$ and triangle inequalities. -/
def lpRelaxation (k : ℕ) : Set (CompleteEdge k → ℝ) :=
  {x | BoxInequalities x ∧ TriangleInequalities x}

/-- Definitional unfolding of `lpRelaxation`. -/
theorem lpRelaxation_def (k : ℕ) :
    lpRelaxation k = {x | BoxInequalities x ∧ TriangleInequalities x} := rfl

/-- Membership characterization for `lpRelaxation`. -/
@[simp, grind =] theorem mem_lpRelaxation_iff {k : ℕ} {x : CompleteEdge k → ℝ} :
    x ∈ lpRelaxation k ↔ BoxInequalities x ∧ TriangleInequalities x := Iff.rfl

/-- The clique partitioning polytope $\mathrm{CP}_k$ is contained in `lpRelaxation k`. -/
theorem cliquePartitionPolytope_subset_lpRelaxation (k : ℕ) :
    cliquePartitionPolytope k ⊆ lpRelaxation k :=
  fun _ hx ↦ ⟨boxInequalities_of_mem_cliquePartitionPolytope hx,
    triangleInequalities_of_mem_cliquePartitionPolytope hx⟩

private lemma cycleInequality_aux {k : ℕ} (hk : 2 ≤ k) {x : CompleteEdge k → ℝ}
    (htri : TriangleInequalities x) (i : ZMod k) (m : ℕ) (hm1 : 1 ≤ m) (hmk : m < k) :
    (∑ j ∈ Finset.range m, x (cycleEdge hk (i + (j : ZMod k)))) -
      x (chordEdge hk i (m : ZMod k) (natCast_zmod_ne_zero_of_pos_of_lt hm1 hmk)) ≤
      (m : ℝ) - 1 := by
  induction m with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hm1 with h1 | hm1'
    · injection h1 with hm0; subst hm0; simp
    · have hm0 : (m : ZMod k) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt (by omega) (by omega)
      have hm10 : ((m + 1 : ℕ) : ZMod k) ≠ 0 := natCast_zmod_ne_zero_of_pos_of_lt hm1 hmk
      have ih' := ih (by omega) (by omega)
      let u := zmodFin hk i
      let v := zmodFin hk (i + (m : ZMod k))
      let w := zmodFin hk (i + ((m + 1 : ℕ) : ZMod k))
      have huv : u ≠ v := fun h ↦ hm0 (add_eq_left.mp ((zmodFin hk).injective h).symm)
      have hvw : v ≠ w := fun h ↦ by
        have hij := (zmodFin hk).injective h
        rw [Nat.cast_add, Nat.cast_one, ← add_assoc] at hij
        exact one_ne_zero_zmod hk (add_eq_left.mp hij.symm)
      have huw : u ≠ w := fun h ↦ hm10 (add_eq_left.mp ((zmodFin hk).injective h).symm)
      have hstep : x (chordEdge hk i (m : ZMod k) hm0) + x (cycleEdge hk (i + (m : ZMod k))) -
          x (chordEdge hk i ((m + 1 : ℕ) : ZMod k) hm10) ≤ 1 := by
        simpa only [u, v, w, cycleEdge_def, chordEdge_def, Nat.cast_add, Nat.cast_one, add_assoc]
          using htri u v w huv hvw huw
      have hcast_m1 : ((m + 1 : ℕ) : ℝ) - 1 = (m : ℝ) := by push_cast; ring
      rw [Finset.sum_range_succ, hcast_m1]; linarith

/-- Every point $x$ in the LP relaxation satisfies the cycle inequality
$\sum_{j=0}^{q-1} x_{\{i+j, i+j+1\}} - x_{\{i, i+q\}} \le q - 1$ for every $i \in \mathbb{Z}_k$. -/
theorem cycleInequality_of_mem_lpRelaxation {k q : ℕ} (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k)
    (hk : 2 ≤ k := by omega) (hq0 : (q : ZMod k) ≠ 0 := q_ne_zero_zmod hq2 hqk)
    {x : CompleteEdge k → ℝ} (hx : x ∈ lpRelaxation k) (i : ZMod k) :
    (∑ j ∈ Finset.range q, x (cycleEdge hk (i + (j : ZMod k)))) -
      x (chordEdge hk i (q : ZMod k) hq0) ≤ (q - 1 : ℝ) :=
  cycleInequality_aux hk (mem_lpRelaxation_iff.mp hx).2 i q (by omega) (by omega)

/-- The $q$-chorded $k$-cycle inequality belongs to the elementary Chvátal–Gomory closure of
`lpRelaxation k`. -/
theorem qChordedCycle_mem_elemCGClosure (k q : ℕ) (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k) :
    elemCGClosure (lpRelaxation k) ⊆
      {x | qChordedCycleVec k q hq2 hqk ⬝ᵥ x ≤ qChordedCycleRHS k q} := by
  intro x hx; rw [Set.mem_ofPred_eq]
  rcases mem_elemCGClosure_iff.mp hx with ⟨_, hcut⟩
  let _ : NeZero k := ⟨by omega⟩
  let hk : 2 ≤ k := by omega
  let hq0 : (q : ZMod k) ≠ 0 := q_ne_zero_zmod hq2 hqk
  let β : ℝ := ((k : ℝ) * ((q : ℝ) - 1)) / (q : ℝ)
  have hvalid_β : ∀ y ∈ lpRelaxation k,
      (fun e ↦ (qChordedCycleIntVec k q hq2 hqk e : ℝ)) ⬝ᵥ y ≤ β := by
    intro y hy; change qChordedCycleVec k q hq2 hqk ⬝ᵥ y ≤ β
    rw [qChordedCycleVec_dotProduct hq2 hqk hk hq0 y]
    have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
    have h1q : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (by omega : 1 ≤ q)
    have hrel : ∀ i : ZMod k,
        (∑ j ∈ Finset.range q, y (cycleEdge hk (i + (j : ZMod k)))) -
          (q : ℝ) * y (chordEdge hk i (q : ZMod k) hq0) ≤ (q : ℝ) - 1 := fun i ↦ by
      have hcyc := cycleInequality_of_mem_lpRelaxation hq2 hqk hk hq0 hy i
      have hbox := ((mem_lpRelaxation_iff.mp hy).1 (chordEdge hk i (q : ZMod k) hq0)).1
      nlinarith
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ (Finset.univ : Finset (ZMod k))) ↦ hrel i
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul,
      ← Finset.mul_sum] at hsum
    have hshift :
        (∑ i : ZMod k, ∑ j ∈ Finset.range q, y (cycleEdge hk (i + (j : ZMod k)))) =
          (q : ℝ) * ∑ i : ZMod k, y (cycleEdge hk i) := by
      rw [Finset.sum_comm]
      have hinner : ∀ j ∈ Finset.range q,
          (∑ i : ZMod k, y (cycleEdge hk (i + (j : ZMod k)))) =
            ∑ i : ZMod k, y (cycleEdge hk i) :=
        fun j _ ↦ Fintype.sum_equiv (Equiv.addRight (j : ZMod k)) _ _ fun _ ↦ rfl
      rw [Finset.sum_congr rfl hinner, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    rw [hshift, ← mul_sub, ← Finset.sum_sub_distrib,
      (by ring : (k : ℝ) * (q : ℝ) - (k : ℝ) * 1 = (k : ℝ) * ((q : ℝ) - 1))] at hsum
    exact (le_div_iff₀' hq_pos).mpr hsum
  have hcut_x := hcut (qChordedCycleIntVec k q hq2 hqk) β hvalid_β
  have hfloor : ⌊β⌋ = (k : ℤ) - (Nat.ceil ((k : ℝ) / (q : ℝ)) : ℤ) := by
    have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [(by dsimp [β]; push_cast; field_simp; ring : β = ((k : ℤ) : ℝ) + -((k : ℝ) / (q : ℝ))),
      Int.floor_intCast_add, Int.floor_neg, ← Int.natCast_ceil_eq_ceil (by positivity),
      sub_eq_add_neg]
  change qChordedCycleVec k q hq2 hqk ⬝ᵥ x ≤ (⌊β⌋ : ℝ) at hcut_x
  rw [hfloor] at hcut_x; push_cast at hcut_x; exact hcut_x

/-- The $q$-chorded $k$-cycle inequality is valid for the clique partitioning polytope
$\mathrm{CP}_k$. -/
theorem qChordedCycle_valid (k q : ℕ) (hq2 : 2 ≤ q) (hqk : 2 * q ≤ k) :
    ValidInequality (qChordedCycleVec k q hq2 hqk) (qChordedCycleRHS k q) := by
  rw [validInequality_iff_forall_partition]; intro P
  exact qChordedCycle_mem_elemCGClosure k q hq2 hqk (inter_intPoints_subset_elemCGClosure
    ⟨⟨partitionVec_boxInequalities P, partitionVec_triangleInequalities P⟩,
      (funext (partitionVec_eq_intCast P) ▸ intCast_mem_intPoints (partitionIntVec P))⟩)

end ValidChvatalGomory

end Papers.arxiv_2411_03407
