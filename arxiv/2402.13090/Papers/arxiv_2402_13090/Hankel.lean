module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Schmitz, Manuel Schaller, Matthias
   Voigt, Karl Worthmann, "Fast and memory-efficient optimization for large-scale data-driven
   predictive control", arXiv:2402.13090 (v1), https://arxiv.org/abs/2402.13090. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.Control.Controllability.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Block Hankel Matrices and Persistency of Excitation

This module formalizes the finite-horizon linear time-invariant (LTI) trajectory model, block
Hankel-like data matrices, initial-state block selector, and persistency of excitation from
Section 2 (`main.tex`, lines 108–125, 140–143, and 170–179) of Philipp Schmitz, Manuel Schaller,
Matthias Voigt, and Karl Worthmann, *"Fast and memory-efficient optimization for large-scale
data-driven predictive control"* (`arXiv:2402.13090v1`):

1. **Finite-horizon LTI trajectories**: `IsLTITrajectory`, linearity, contiguous subwindow
   restriction, uniqueness from initial state and input (`eq_of_isLTITrajectory`), equivalence
   with `Matrix.controlTrajectory` (`isLTITrajectory_iff_exists_controlTrajectory`), and multi-step
   variation-of-constants rollout (`IsLTITrajectory.eq_pow_add_sum`,
   `IsLTITrajectory.eq_pow_add_sum_range`).
2. **Block Hankel-like matrices and initial-block selector**: `blockHankel`, linearity, flattened
   `Fin (L * d)` reindexing (`blockHankelFlat`) via `finProdFinEquiv`, and the initial-state block
   selector `initialBlockProj`.
3. **Persistency of excitation and signal-length bounds**: `IsPersistentlyExciting`, surjectivity
   characterization (`isPersistentlyExciting_iff_surjective_mulVec`), downward order monotonicity
   (`IsPersistentlyExciting.of_le`), and minimum data-length inequalities
   (`signal_length_ge_of_isPersistentlyExciting`).

## Main declarations

- `Papers.«arxiv-2402.13090».IsLTITrajectory`,
  `Papers.«arxiv-2402.13090».eq_of_isLTITrajectory`,
  `Papers.«arxiv-2402.13090».isLTITrajectory_iff_exists_controlTrajectory`,
  `Papers.«arxiv-2402.13090».IsLTITrajectory.eq_pow_add_sum`,
  `Papers.«arxiv-2402.13090».IsLTITrajectory.eq_pow_add_sum_range`.
- `Papers.«arxiv-2402.13090».blockHankel`, `Papers.«arxiv-2402.13090».blockHankelFlat`,
  `Papers.«arxiv-2402.13090».initialBlockProj`,
  `Papers.«arxiv-2402.13090».initialBlockProj_mul_blockHankel_mulVec`.
- `Papers.«arxiv-2402.13090».IsPersistentlyExciting`,
  `Papers.«arxiv-2402.13090».isPersistentlyExciting_iff_surjective_mulVec`,
  `Papers.«arxiv-2402.13090».IsPersistentlyExciting.of_le`,
  `Papers.«arxiv-2402.13090».signal_length_ge_of_isPersistentlyExciting`.

## Source correspondence

In `main.tex` (`arXiv:2402.13090v1`):
- `\label{eq:LTI}` (`main.tex:112–116`): `IsLTITrajectory`, `eq_of_isLTITrajectory`,
  `isLTITrajectory_iff_exists_controlTrajectory`, `IsLTITrajectory.eq_pow_add_sum`,
  `IsLTITrajectory.eq_pow_add_sum_range`.
- `H_L(u_N)` and `\mathcal{P}` (`main.tex:117–125, 170–173`): `blockHankel`, `blockHankelFlat`,
  `initialBlockProj`, `IsPersistentlyExciting`, `isPersistentlyExciting_iff_surjective_mulVec`,
  `IsPersistentlyExciting.of_le`.
- `\label{rm:length}` (`main.tex:140–143, 177–179`):
  `signal_length_ge_of_isPersistentlyExciting`.
-/

@[expose] public section

namespace Papers.arxiv_2402_13090

open Matrix

/-! ### 1. Finite-horizon discrete-time LTI trajectories -/

section LTITrajectory

/-- Finite-horizon discrete-time linear time-invariant trajectory condition
$x_{k+1} = A x_k + B u_k$ for all $k + 1 < K$. -/
def IsLTITrajectory {R : Type*} [CommRing R] {n m K : ℕ}
    (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (x : Fin K → Fin n → R) (u : Fin K → Fin m → R) : Prop :=
  ∀ k : ℕ, (hk : k + 1 < K) →
    x ⟨k + 1, hk⟩ = A *ᵥ x ⟨k, Nat.lt_of_succ_lt hk⟩ + B *ᵥ u ⟨k, Nat.lt_of_succ_lt hk⟩

variable {R : Type*} [CommRing R] {n m K : ℕ}

/-- Definitional characterization of `IsLTITrajectory`. -/
theorem isLTITrajectory_def (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (x : Fin K → Fin n → R) (u : Fin K → Fin m → R) :
    IsLTITrajectory A B x u =
      ∀ k : ℕ, (hk : k + 1 < K) →
        x ⟨k + 1, hk⟩ = A *ᵥ x ⟨k, Nat.lt_of_succ_lt hk⟩ + B *ᵥ u ⟨k, Nat.lt_of_succ_lt hk⟩ :=
  rfl

@[simp, grind =]
lemma isLTITrajectory_iff {A : Matrix (Fin n) (Fin n) R} {B : Matrix (Fin n) (Fin m) R}
    {x : Fin K → Fin n → R} {u : Fin K → Fin m → R} :
    IsLTITrajectory A B x u ↔
      ∀ k : ℕ, (hk : k + 1 < K) →
        x ⟨k + 1, hk⟩ = A *ᵥ x ⟨k, Nat.lt_of_succ_lt hk⟩ + B *ᵥ u ⟨k, Nat.lt_of_succ_lt hk⟩ :=
  Iff.rfl

/-- Any state-input pair of horizon $K \le 1$ vacuously satisfies `IsLTITrajectory`. -/
theorem isLTITrajectory_of_le_one (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R)
    (x : Fin K → Fin n → R) (u : Fin K → Fin m → R) (hK : K ≤ 1) :
    IsLTITrajectory A B x u :=
  fun _ hk ↦ absurd hk (by omega)

/-- The identically zero state-input pair satisfies `IsLTITrajectory`. -/
theorem isLTITrajectory_zero (A : Matrix (Fin n) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) :
    IsLTITrajectory A B (0 : Fin K → Fin n → R) (0 : Fin K → Fin m → R) := by
  intro k hk; simp

/-- Pointwise sum of two LTI trajectories of $(A, B)$ is an LTI trajectory of $(A, B)$. -/
theorem IsLTITrajectory.add {A : Matrix (Fin n) (Fin n) R} {B : Matrix (Fin n) (Fin m) R}
    {x₁ x₂ : Fin K → Fin n → R} {u₁ u₂ : Fin K → Fin m → R}
    (h₁ : IsLTITrajectory A B x₁ u₁) (h₂ : IsLTITrajectory A B x₂ u₂) :
    IsLTITrajectory A B (x₁ + x₂) (u₁ + u₂) := by
  intro k hk
  simp only [Pi.add_apply, h₁ k hk, h₂ k hk, mulVec_add]
  abel

/-- Scalar multiple of an LTI trajectory of $(A, B)$ is an LTI trajectory of $(A, B)$. -/
theorem IsLTITrajectory.smul {A : Matrix (Fin n) (Fin n) R} {B : Matrix (Fin n) (Fin m) R}
    {x : Fin K → Fin n → R} {u : Fin K → Fin m → R}
    (h : IsLTITrajectory A B x u) (c : R) :
    IsLTITrajectory A B (c • x) (c • u) := by
  intro k hk
  simp only [Pi.smul_apply, h k hk, mulVec_smul, smul_add]

/-- Negation of an LTI trajectory of $(A, B)$ is an LTI trajectory of $(A, B)$. -/
theorem IsLTITrajectory.neg {A : Matrix (Fin n) (Fin n) R} {B : Matrix (Fin n) (Fin m) R}
    {x : Fin K → Fin n → R} {u : Fin K → Fin m → R}
    (h : IsLTITrajectory A B x u) :
    IsLTITrajectory A B (-x) (-u) := by
  simpa using h.smul (-1 : R)

/-- Pointwise difference of two LTI trajectories of $(A, B)$ is an LTI trajectory of $(A, B)$. -/
theorem IsLTITrajectory.sub {A : Matrix (Fin n) (Fin n) R} {B : Matrix (Fin n) (Fin m) R}
    {x₁ x₂ : Fin K → Fin n → R} {u₁ u₂ : Fin K → Fin m → R}
    (h₁ : IsLTITrajectory A B x₁ u₁) (h₂ : IsLTITrajectory A B x₂ u₂) :
    IsLTITrajectory A B (x₁ - x₂) (u₁ - u₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact h₁.add h₂.neg

/-- Restricting an LTI trajectory of length $K$ to a contiguous window of length $L$ starting at
offset $t$ ($t + L \le K$) yields an LTI trajectory of length $L$. -/
theorem IsLTITrajectory.subwindow {A : Matrix (Fin n) (Fin n) R} {B : Matrix (Fin n) (Fin m) R}
    {x : Fin K → Fin n → R} {u : Fin K → Fin m → R}
    (htraj : IsLTITrajectory A B x u) (t L : ℕ) (htL : t + L ≤ K) :
    IsLTITrajectory A B
      (fun i : Fin L ↦ x ⟨t + i.val, by have := i.isLt; omega⟩)
      (fun i : Fin L ↦ u ⟨t + i.val, by have := i.isLt; omega⟩) := by
  intro k hk
  have htk : (t + k) + 1 < K := by omega
  have hidx : (⟨t + (k + 1), by omega⟩ : Fin K) = ⟨(t + k) + 1, htk⟩ :=
    Fin.ext (Nat.add_assoc t k 1).symm
  simpa [hidx] using htraj (t + k) htk

/-- Uniqueness of finite-horizon LTI state trajectories from initial state and control input:
for $1 \le K$, two trajectories of $(A, B)$ with identical initial state $x_0$ and identical
control sequence $u$ have identical state sequences. -/
theorem eq_of_isLTITrajectory {A : Matrix (Fin n) (Fin n) R} {B : Matrix (Fin n) (Fin m) R}
    {x₁ x₂ : Fin K → Fin n → R} {u₁ u₂ : Fin K → Fin m → R}
    (htraj₁ : IsLTITrajectory A B x₁ u₁) (htraj₂ : IsLTITrajectory A B x₂ u₂)
    (hK : 1 ≤ K) (hx₀ : x₁ ⟨0, hK⟩ = x₂ ⟨0, hK⟩) (hu : u₁ = u₂) :
    x₁ = x₂ := by
  funext ⟨k, hk⟩
  induction k with
  | zero => exact hx₀
  | succ k ih => rw [htraj₁ k hk, htraj₂ k hk, ih (Nat.lt_of_succ_lt hk), hu]

/-- Equivalence between finite-horizon `IsLTITrajectory` and restriction of an infinite-horizon
recursive `Matrix.controlTrajectory` from some initial state $x_0$ and extended control sequence
$u_{\mathrm{ext}} : \mathbb{N} \to R^m$. -/
theorem isLTITrajectory_iff_exists_controlTrajectory
    {A : Matrix (Fin n) (Fin n) R} {B : Matrix (Fin n) (Fin m) R}
    {x : Fin K → Fin n → R} {u : Fin K → Fin m → R} :
    IsLTITrajectory A B x u ↔
      ∃ (x₀ : Fin n → R) (uExt : ℕ → Fin m → R),
        (∀ k : Fin K, x k = Matrix.controlTrajectory A B x₀ uExt k.val) ∧
        (∀ k : Fin K, u k = uExt k.val) := by
  constructor
  · intro htraj
    by_cases hK : 1 ≤ K
    · let uExt : ℕ → Fin m → R := fun t ↦ if ht : t < K then u ⟨t, ht⟩ else 0
      refine ⟨x ⟨0, hK⟩, uExt, fun ⟨k, hk⟩ ↦ ?_, fun ⟨k, hk⟩ ↦ by simp [uExt, hk]⟩
      induction k with
      | zero => simp
      | succ k ih =>
        have hk' : k < K := Nat.lt_of_succ_lt hk
        rw [Matrix.controlTrajectory_succ, ← ih hk', htraj k hk]
        simp [uExt, hk']
    · refine ⟨0, 0, fun k ↦ ?_, fun k ↦ ?_⟩ <;> exact absurd k.isLt (by omega)
  · rintro ⟨x₀, uExt, hx, hu⟩ k hk
    have hk' : k < K := Nat.lt_of_succ_lt hk
    rw [hx ⟨k + 1, hk⟩, Matrix.controlTrajectory_succ, ← hx ⟨k, hk'⟩, ← hu ⟨k, hk'⟩]

/-- Multi-step variation-of-constants rollout for a finite-horizon LTI trajectory: for $k + s < K$,
$x_{k+s} = A^s x_k + \sum_{i=0}^{s-1} (A^{s - 1 - i} B) u_{k+i}$. -/
theorem IsLTITrajectory.eq_pow_add_sum
    {A : Matrix (Fin n) (Fin n) R} {B : Matrix (Fin n) (Fin m) R}
    {x : Fin K → Fin n → R} {u : Fin K → Fin m → R}
    (htraj : IsLTITrajectory A B x u) (k s : ℕ) (hks : k + s < K) :
    x ⟨k + s, hks⟩ =
      (A ^ s) *ᵥ x ⟨k, Nat.lt_of_le_of_lt (Nat.le_add_right k s) hks⟩ +
        ∑ i : Fin s,
          (A ^ (s - 1 - i.val) * B) *ᵥ
            u ⟨k + i.val, Nat.lt_trans (Nat.add_lt_add_left i.isLt k) hks⟩ := by
  obtain ⟨x₀, uExt, hx, hu⟩ := isLTITrajectory_iff_exists_controlTrajectory.mp htraj
  rw [hx ⟨k + s, hks⟩, hx ⟨k, Nat.lt_of_le_of_lt (Nat.le_add_right k s) hks⟩,
    Matrix.controlTrajectory_add_time, Matrix.controlTrajectory_eq_pow_add_sum,
    ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← hu ⟨k + i.val, Nat.lt_trans (Nat.add_lt_add_left i.isLt k) hks⟩]

/-- `Finset.range` version of the multi-step rollout for `IsLTITrajectory`. -/
theorem IsLTITrajectory.eq_pow_add_sum_range
    {A : Matrix (Fin n) (Fin n) R} {B : Matrix (Fin n) (Fin m) R}
    {x : Fin K → Fin n → R} {u : Fin K → Fin m → R}
    (htraj : IsLTITrajectory A B x u) (k s : ℕ) (hks : k + s < K) :
    x ⟨k + s, hks⟩ =
      (A ^ s) *ᵥ x ⟨k, Nat.lt_of_le_of_lt (Nat.le_add_right k s) hks⟩ +
        ∑ i ∈ Finset.range s,
          (A ^ (s - 1 - i) * B) *ᵥ (if hi : k + i < K then u ⟨k + i, hi⟩ else 0) := by
  rw [htraj.eq_pow_add_sum k s hks, ← Fin.sum_univ_eq_sum_range]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi : k + i.val < K := Nat.lt_trans (Nat.add_lt_add_left i.isLt k) hks
  simp [hi]

end LTITrajectory

/-! ### 2. Block Hankel-like matrices and initial-block selector -/

section BlockHankel

/-- Block Hankel-like matrix $H_L(w_N)$ of window length $L$ generated by a finite vector sequence
$w : \mathrm{Fin}\,N \to \mathrm{Fin}\,d \to R$, with rows indexed by $\mathrm{Fin}\,L \times
\mathrm{Fin}\,d$ and columns indexed by $\mathrm{Fin}\,(N - L + 1)$. -/
def blockHankel {R : Type*} [Zero R] {N d : ℕ} (L : ℕ) (w : Fin N → Fin d → R) :
    Matrix (Fin L × Fin d) (Fin (N - L + 1)) R :=
  Matrix.of fun (i, r) j ↦
    if h : i.val + j.val < N then w ⟨i.val + j.val, h⟩ r else 0

/-- Definitional characterization of `blockHankel`. -/
theorem blockHankel_def {R : Type*} [Zero R] {N d : ℕ} (L : ℕ) (w : Fin N → Fin d → R) :
    blockHankel L w = Matrix.of fun (i, r) j ↦
      if h : i.val + j.val < N then w ⟨i.val + j.val, h⟩ r else 0 :=
  rfl

@[simp, grind =]
lemma blockHankel_apply {R : Type*} [Zero R] {N d : ℕ} (L : ℕ) (w : Fin N → Fin d → R)
    (p : Fin L × Fin d) (j : Fin (N - L + 1)) :
    blockHankel L w p j =
      if h : p.1.val + j.val < N then w ⟨p.1.val + j.val, h⟩ p.2 else 0 :=
  rfl

/-- When the window length satisfies $L \le N$, every entry `(i, r), j` of `blockHankel L w` is
in-bounds and equals `w ⟨i.val + j.val, _⟩ r`. -/
theorem blockHankel_apply_of_le {R : Type*} [Zero R] {N d L : ℕ} (hLN : L ≤ N)
    (w : Fin N → Fin d → R) (i : Fin L) (r : Fin d) (j : Fin (N - L + 1)) :
    blockHankel L w (i, r) j =
      w ⟨i.val + j.val, by have := i.isLt; have := j.isLt; omega⟩ r := by
  have hij : i.val + j.val < N := by have := i.isLt; have := j.isLt; omega
  simp [hij]

@[simp]
lemma blockHankel_zero {R : Type*} [Zero R] {N d : ℕ} (L : ℕ) :
    blockHankel L (0 : Fin N → Fin d → R) = 0 := by
  ext p j; simp

/-- Additivity of `blockHankel` in the generating signal. -/
theorem blockHankel_add {R : Type*} [AddZeroClass R] {N d : ℕ} (L : ℕ)
    (w₁ w₂ : Fin N → Fin d → R) :
    blockHankel L (w₁ + w₂) = blockHankel L w₁ + blockHankel L w₂ := by
  ext p j
  simp only [blockHankel_apply, Pi.add_apply, Matrix.add_apply]
  split_ifs
  · rfl
  · exact (add_zero 0).symm

/-- Scalar homogeneity of `blockHankel` in the generating signal. -/
theorem blockHankel_smul {S R : Type*} [Zero R] [SMulZeroClass S R] {N d : ℕ} (L : ℕ)
    (c : S) (w : Fin N → Fin d → R) :
    blockHankel L (c • w) = c • blockHankel L w := by
  ext p j
  simp only [blockHankel_apply, Pi.smul_apply, Matrix.smul_apply]
  split_ifs
  · rfl
  · exact (smul_zero c).symm

/-- Flattened $L d \times (N - L + 1)$ representation of `blockHankel L w` obtained by reindexing
rows along `finProdFinEquiv : Fin L × Fin d ≃ Fin (L * d)`. -/
def blockHankelFlat {R : Type*} [Zero R] {N d : ℕ} (L : ℕ) (w : Fin N → Fin d → R) :
    Matrix (Fin (L * d)) (Fin (N - L + 1)) R :=
  (blockHankel L w).reindex finProdFinEquiv (Equiv.refl _)

/-- Definitional characterization of `blockHankelFlat`. -/
theorem blockHankelFlat_def {R : Type*} [Zero R] {N d : ℕ} (L : ℕ) (w : Fin N → Fin d → R) :
    blockHankelFlat L w = (blockHankel L w).reindex finProdFinEquiv (Equiv.refl _) :=
  rfl

@[simp, grind =]
lemma blockHankelFlat_apply {R : Type*} [Zero R] {N d : ℕ} (L : ℕ) (w : Fin N → Fin d → R)
    (q : Fin (L * d)) (j : Fin (N - L + 1)) :
    blockHankelFlat L w q j = blockHankel L w (finProdFinEquiv.symm q) j :=
  rfl

/-- Flattening row indices via `finProdFinEquiv` preserves matrix rank. -/
@[simp]
theorem rank_blockHankelFlat {R : Type*} [CommSemiring R] {N d : ℕ} (L : ℕ)
    (w : Fin N → Fin d → R) :
    (blockHankelFlat L w).rank = (blockHankel L w).rank :=
  rank_reindex finProdFinEquiv (Equiv.refl _) (blockHankel L w)

/-- Initial-block selector matrix $[I_n \;\; 0_{n \times n(L-1)}] \in \mathbb{R}^{n \times L n}$
extracting the time-$0$ block from a stacked length-$L$ vector in $\mathrm{Fin}\,L \times
\mathrm{Fin}\,n \to \mathbb{R}$. -/
def initialBlockProj (n L : ℕ) : Matrix (Fin n) (Fin L × Fin n) ℝ :=
  Matrix.of fun r (k, s) ↦ if k.val = 0 ∧ r = s then 1 else 0

/-- Definitional characterization of `initialBlockProj`. -/
theorem initialBlockProj_def (n L : ℕ) :
    initialBlockProj n L = Matrix.of fun r (k, s) ↦ if k.val = 0 ∧ r = s then 1 else 0 :=
  rfl

@[simp, grind =]
lemma initialBlockProj_apply (n L : ℕ) (r : Fin n) (p : Fin L × Fin n) :
    initialBlockProj n L r p = if p.1.val = 0 ∧ r = p.2 then 1 else 0 :=
  rfl

/-- Entrywise evaluation of `initialBlockProj n L * M` for $1 \le L$. -/
theorem initialBlockProj_mul_apply {n L : ℕ} {J : Type*} (hL : 1 ≤ L)
    (M : Matrix (Fin L × Fin n) J ℝ) (r : Fin n) (j : J) :
    (initialBlockProj n L * M) r j = M (⟨0, hL⟩, r) j := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single (⟨0, hL⟩, r)]
  · simp
  · intro p hp
    have hne : ¬(p.1.val = 0 ∧ r = p.2) := fun ⟨hp1, hp2⟩ ↦ hp (Prod.ext (Fin.ext hp1) hp2.symm)
    simp [hne]

/-- For $1 \le L$, multiplying a stacked vector $v : \mathrm{Fin}\,L \times \mathrm{Fin}\,n \to
\mathbb{R}$ by `initialBlockProj n L` extracts its initial block $r \mapsto v (0, r)$. -/
theorem initialBlockProj_mulVec {n L : ℕ} (hL : 1 ≤ L) (v : Fin L × Fin n → ℝ) :
    initialBlockProj n L *ᵥ v = fun r ↦ v (⟨0, hL⟩, r) := by
  ext r
  rw [mulVec, dotProduct, Fintype.sum_eq_single (⟨0, hL⟩, r)]
  · simp
  · intro p hp
    have hne : ¬(p.1.val = 0 ∧ r = p.2) := fun ⟨hp1, hp2⟩ ↦ hp (Prod.ext (Fin.ext hp1) hp2.symm)
    simp [hne]

/-- For $1 \le L$, applying $\mathcal{P} = [I_n \;\; 0] H_L(\tilde{x}_N)$ to a weight vector $z$
extracts the initial $n$-block of $H_L(\tilde{x}_N) z$. -/
theorem initialBlockProj_mul_blockHankel_mulVec {n N L : ℕ} (hL : 1 ≤ L)
    (xTilde : Fin N → Fin n → ℝ) (z : Fin (N - L + 1) → ℝ) :
    (initialBlockProj n L * blockHankel L xTilde) *ᵥ z =
      fun r ↦ (blockHankel L xTilde *ᵥ z) (⟨0, hL⟩, r) := by
  rw [← mulVec_mulVec, initialBlockProj_mulVec hL]

end BlockHankel

/-! ### 3. Persistency of excitation and signal-length bounds -/

section PersistencyOfExcitation

/-- A finite input sequence $u : \mathrm{Fin}\,N \to \mathrm{Fin}\,m \to \mathbb{R}$ is
persistently exciting of order $L$ ($1 \le L \le N$) if its block Hankel matrix $H_L(u)$ has full
row rank $m L$. -/
def IsPersistentlyExciting {N m : ℕ} (L : ℕ) (u : Fin N → Fin m → ℝ) : Prop :=
  1 ≤ L ∧ L ≤ N ∧ (blockHankel L u).rank = m * L

/-- Definitional characterization of `IsPersistentlyExciting`. -/
theorem isPersistentlyExciting_def {N m : ℕ} (L : ℕ) (u : Fin N → Fin m → ℝ) :
    IsPersistentlyExciting L u = (1 ≤ L ∧ L ≤ N ∧ (blockHankel L u).rank = m * L) :=
  rfl

@[simp, grind =]
lemma isPersistentlyExciting_iff {N m L : ℕ} {u : Fin N → Fin m → ℝ} :
    IsPersistentlyExciting L u ↔ 1 ≤ L ∧ L ≤ N ∧ (blockHankel L u).rank = m * L :=
  Iff.rfl

/-- Surjectivity characterization of `IsPersistentlyExciting`: $u$ is persistently exciting of
order $L$ if and only if $1 \le L \le N$ and `mulVec` of `blockHankel L u` is surjective. -/
theorem isPersistentlyExciting_iff_surjective_mulVec {N m L : ℕ} {u : Fin N → Fin m → ℝ} :
    IsPersistentlyExciting L u ↔
      1 ≤ L ∧ L ≤ N ∧ Function.Surjective (blockHankel L u).mulVec := by
  rw [isPersistentlyExciting_iff, mulVec_surjective_iff_rank_eq_card]
  simp [Fintype.card_prod, mul_comm]

/-- Downward order monotonicity of persistency of excitation: if $u$ is persistently exciting of
order $L_2$ and $1 \le L_1 \le L_2$, then $u$ is persistently exciting of order $L_1$. -/
theorem IsPersistentlyExciting.of_le {N m L₁ L₂ : ℕ} (hL₁ : 1 ≤ L₁) (hL₁₂ : L₁ ≤ L₂)
    {u : Fin N → Fin m → ℝ} (hpe : IsPersistentlyExciting L₂ u) :
    IsPersistentlyExciting L₁ u := by
  rw [isPersistentlyExciting_iff_surjective_mulVec] at hpe ⊢
  rcases hpe with ⟨_, hL₂N, hsurj⟩
  have hL₁N : L₁ ≤ N := hL₁₂.trans hL₂N
  refine ⟨hL₁, hL₁N, fun y ↦ ?_⟩
  let yExt : Fin L₂ × Fin m → ℝ := fun p ↦
    if hp : p.1.val < L₁ then y (⟨p.1.val, hp⟩, p.2) else 0
  obtain ⟨z₂, hz₂⟩ := hsurj yExt
  let z₁ : Fin (N - L₁ + 1) → ℝ := fun j ↦
    if hj : j.val < N - L₂ + 1 then z₂ ⟨j.val, hj⟩ else 0
  refine ⟨z₁, ?_⟩
  ext ⟨i, r⟩
  have hy : yExt (⟨i.val, Nat.lt_of_lt_of_le i.isLt hL₁₂⟩, r) = y (i, r) := by
    simp [yExt, i.isLt]
  rw [← hy, ← hz₂]
  change ∑ j : Fin (N - L₁ + 1), blockHankel L₁ u (i, r) j * z₁ j =
    ∑ j : Fin (N - L₂ + 1),
      blockHankel L₂ u (⟨i.val, Nat.lt_of_lt_of_le i.isLt hL₁₂⟩, r) j * z₂ j
  let emb : Fin (N - L₂ + 1) ↪ Fin (N - L₁ + 1) :=
    ⟨fun j ↦ ⟨j.val, by omega⟩, fun a b hab ↦ Fin.ext (Fin.mk.inj hab)⟩
  calc ∑ j : Fin (N - L₁ + 1), blockHankel L₁ u (i, r) j * z₁ j
      = ∑ j ∈ Finset.univ.map emb, blockHankel L₁ u (i, r) j * z₁ j := by
        symm
        refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj ↦ ?_
        have hj' : ¬ j.val < N - L₂ + 1 := fun hlt ↦
          hj (Finset.mem_map.mpr ⟨⟨j.val, hlt⟩, Finset.mem_univ _, rfl⟩)
        have hz : z₁ j = 0 := dite_eq_right hj'
        rw [hz, mul_zero]
    _ = ∑ j : Fin (N - L₂ + 1),
          blockHankel L₂ u (⟨i.val, Nat.lt_of_lt_of_le i.isLt hL₁₂⟩, r) j * z₂ j := by
        rw [Finset.sum_map]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hz : z₁ (emb j) = z₂ j := dite_eq_left j.isLt
        rw [hz, blockHankel_apply_of_le hL₁N, blockHankel_apply_of_le hL₂N]
        rfl

/-- Minimum signal-length inequalities implied by persistency of excitation of order $L + n$:
$(m + 1)(L + n) \le N + 1$, $(m + 1)(L + n) - 1 \le N$, and $(L + n) m + n \le N - L + 1$. -/
theorem signal_length_ge_of_isPersistentlyExciting {n m N L : ℕ}
    {uTilde : Fin N → Fin m → ℝ} (hpe : IsPersistentlyExciting (L + n) uTilde) :
    (m + 1) * (L + n) ≤ N + 1 ∧
      (m + 1) * (L + n) - 1 ≤ N ∧
      (L + n) * m + n ≤ N - L + 1 := by
  rcases hpe with ⟨_, hLN, hrank⟩
  have hw : (blockHankel (L + n) uTilde).rank ≤ N - (L + n) + 1 := by
    simpa using rank_le_card_width (blockHankel (L + n) uTilde)
  rw [hrank] at hw
  have h1 : (m + 1) * (L + n) ≤ N + 1 := by
    calc (m + 1) * (L + n) = m * (L + n) + (L + n) := add_one_mul m (L + n)
      _ ≤ (N - (L + n) + 1) + (L + n) := Nat.add_le_add_right hw (L + n)
      _ = N + 1 := by omega
  have h3 : (L + n) * m + n ≤ N - L + 1 := by
    have hmul : (L + n) * m + L + n = (m + 1) * (L + n) := by ring
    omega
  exact ⟨h1, by omega, h3⟩

end PersistencyOfExcitation

end Papers.arxiv_2402_13090
