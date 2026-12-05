module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Jacek Miȩkisz, "On
   non-stability of one-dimensional non-periodic ground states", arXiv:2401.11594 (v1),
   https://arxiv.org/abs/2401.11594. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Words.InfiniteWord
public import PaperLib.Dynamics.SymbolicDynamics.WordFrequency
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Definitions for One-Dimensional Non-Periodic Ground States and the Strict Boundary Condition

This module formalizes the foundational definitions of Głodkowski and Miękisz
(`arXiv:2401.11594v1`), Section 2:

* bi-infinite lattice-gas configurations `X : ℤ → Bool` (identifying `true` with particle presence
  `1` and `false` with particle absence `0`, or spin values `+1` and `-1` via `boolToSpin`),
* subwords $X(A)$ on finite segments $A = [a, a + L) \subset \mathbb{Z}$ via
  `InfiniteWord.biSlice X a L`,
* occurrence counts $n_w(X(A))$ of a finite word $w$ in $X(A)$ (`segmentWordCount`) and particle
  counts $n(X(A))$ (`segmentParticleCount`),
* symmetric window occurrence counts $\#\{\lvert n\rvert \le N \mid x_n\dots x_{n+\lvert w\rvert-1}
  = w\}$ (`symmWordCount`) and asymptotic word frequencies $\xi_w$ (`HasWordFrequency`),
* the strict boundary condition (`HasWordStrictBoundaryCondition`, `HasStrictBoundaryCondition`,
  and the one-body particle version `HasParticleStrictBoundaryCondition`),
* finite excitations (`IsFiniteExcitation`, `patchExcitation`), power-law distance decay
  $f(r) = 1 / r^\alpha$ (`powerLawDecay`), and relative Hamiltonians $H(Y \mid X)$ under a
  chemical potential perturbation $\mu$.

## Main declarations

* `Papers.arxiv_2401_11594.symmWordCount`
* `Papers.arxiv_2401_11594.HasWordFrequency`
* `Papers.arxiv_2401_11594.segmentWordCount`
* `Papers.arxiv_2401_11594.segmentParticleCount`
* `Papers.arxiv_2401_11594.HasWordStrictBoundaryCondition`
* `Papers.arxiv_2401_11594.HasStrictBoundaryCondition`
* `Papers.arxiv_2401_11594.HasParticleStrictBoundaryCondition`
* `Papers.arxiv_2401_11594.patchExcitation`
* `Papers.arxiv_2401_11594.patchWordCountDiff`
* `Papers.arxiv_2401_11594.powerLawDecay`
* `Papers.arxiv_2401_11594.relativeBoundaryHamiltonian`

## Source correspondence

* `main.tex`, lines 124–141 (Definition 2.1 and lattice-gas setup).
-/

public section

namespace Papers.arxiv_2401_11594

open Filter Topology InfiniteWord SymbolicDynamics.FullShift

/-- Maps a Boolean lattice-gas occupation value (`true` for particle `1`, `false` for empty `0`)
to its Ising spin representation in `{-1, 1} ⊂ ℤ`. -/
def boolToSpin (b : Bool) : ℤ :=
  if b then 1 else -1

theorem boolToSpin_def (b : Bool) : boolToSpin b = if b then 1 else -1 := by rfl

@[simp]
theorem boolToSpin_true : boolToSpin true = 1 := by rfl

@[simp]
theorem boolToSpin_false : boolToSpin false = -1 := by rfl

@[simp]
theorem boolToSpin_not (b : Bool) : boolToSpin (!b) = -boolToSpin b := by
  cases b <;> rfl

@[simp]
theorem boolToSpin_sq (b : Bool) : boolToSpin b ^ 2 = 1 := by
  cases b <;> rfl

/-- Number of occurrences of a finite word `w` starting at sites `n ∈ [-N, N]` in a bi-infinite
configuration `X : ℤ → Bool`, corresponding to
$\#\{\lvert n\rvert \le N \mid x_n \dots x_{n + \lvert w\rvert - 1} = w\}$. -/
def symmWordCount (X : ℤ → Bool) (w : List Bool) (N : ℕ) : ℕ :=
  ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ biSlice X n w.length = w)).card

theorem symmWordCount_def (X : ℤ → Bool) (w : List Bool) (N : ℕ) :
    symmWordCount X w N =
      ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ biSlice X n w.length = w)).card := by
  rfl

theorem symmWordCount_le (X : ℤ → Bool) (w : List Bool) (N : ℕ) :
    symmWordCount X w N ≤ 2 * N + 1 := by
  unfold symmWordCount
  calc ((Finset.Icc (-(N : ℤ)) (N : ℤ)).filter (fun n : ℤ ↦ biSlice X n w.length = w)).card
      ≤ (Finset.Icc (-(N : ℤ)) (N : ℤ)).card := Finset.card_filter_le _ _
    _ = 2 * N + 1 := by
      rw [Int.card_Icc]
      omega

/-- A bi-infinite configuration `X : ℤ → Bool` has asymptotic frequency `ξ` for the finite word `w`
(`main.tex:125–128`, Definition 2.1):
$\xi_w = \lim_{N \to \infty} \frac{\#\{\lvert n\rvert \le N \mid x_n\dots x_{n+\lvert w\rvert-1}
= w\}}{2N}$. -/
def HasWordFrequency (X : ℤ → Bool) (w : List Bool) (ξ : ℝ) : Prop :=
  Tendsto (fun N : ℕ ↦ (symmWordCount X w N : ℝ) / (2 * (N : ℝ))) atTop (𝓝 ξ)

theorem hasWordFrequency_def (X : ℤ → Bool) (w : List Bool) (ξ : ℝ) :
    HasWordFrequency X w ξ =
      Tendsto (fun N : ℕ ↦ (symmWordCount X w N : ℝ) / (2 * (N : ℝ))) atTop (𝓝 ξ) := by
  rfl

@[simp]
theorem hasWordFrequency_iff {X : ℤ → Bool} {w : List Bool} {ξ : ℝ} :
    HasWordFrequency X w ξ ↔
      Tendsto (fun N : ℕ ↦ (symmWordCount X w N : ℝ) / (2 * (N : ℝ))) atTop (𝓝 ξ) := by
  rfl

theorem HasWordFrequency.unique {X : ℤ → Bool} {w : List Bool} {ξ₁ ξ₂ : ℝ}
    (h₁ : HasWordFrequency X w ξ₁) (h₂ : HasWordFrequency X w ξ₂) : ξ₁ = ξ₂ :=
  tendsto_nhds_unique h₁ h₂

/-- Number of appearances $n_w(X(A))$ of a finite word `w` in the subword $X(A)$ on the segment
$A = [a, a + L) \subset \mathbb{Z}$ of length `L` starting at `a` (`main.tex:129–134`). -/
noncomputable def segmentWordCount (X : ℤ → Bool) (w : List Bool) (a : ℤ) (L : ℕ) : ℕ :=
  wordOccCountList w (biSlice X a L)

theorem segmentWordCount_def (X : ℤ → Bool) (w : List Bool) (a : ℤ) (L : ℕ) :
    segmentWordCount X w a L = wordOccCountList w (biSlice X a L) := by
  rfl

@[simp]
theorem segmentWordCount_zero (X : ℤ → Bool) (w : List Bool) (a : ℤ) :
    segmentWordCount X w a 0 = 0 := by
  unfold segmentWordCount
  rw [biSlice_zero]
  by_cases hw : w = []
  · subst hw
    simp [wordOccCountList_nil]
  · exact wordOccCountList_eq_zero_of_lt (List.length_pos_of_ne_nil hw)

theorem segmentWordCount_le (X : ℤ → Bool) (w : List Bool) (a : ℤ) (L : ℕ) :
    segmentWordCount X w a L ≤ L := by
  simpa [segmentWordCount, length_biSlice] using wordOccCountList_le_length w (biSlice X a L)

theorem segmentWordCount_shift (X : ℤ → Bool) (w : List Bool) (s a : ℤ) (L : ℕ) :
    segmentWordCount (shift s X) w a L = segmentWordCount X w (a + s) L := by
  unfold segmentWordCount
  congr 1
  ext j
  simp [biSlice_def, SymbolicDynamics.FullShift.shift_apply, add_assoc, add_comm]

/-- Number of particles (`true` / `1` sites) $n(X(A))$ in `X` on the segment
$A = [a, a + L) \subset \mathbb{Z}$ of length `L` starting at `a` (`main.tex:150`). -/
def segmentParticleCount (X : ℤ → Bool) (a : ℤ) (L : ℕ) : ℕ :=
  ((Finset.range L).filter (fun j : ℕ ↦ X (a + (j : ℤ)) = true)).card

theorem segmentParticleCount_def (X : ℤ → Bool) (a : ℤ) (L : ℕ) :
    segmentParticleCount X a L =
      ((Finset.range L).filter (fun j : ℕ ↦ X (a + (j : ℤ)) = true)).card := by
  rfl

@[simp]
theorem segmentParticleCount_zero (X : ℤ → Bool) (a : ℤ) :
    segmentParticleCount X a 0 = 0 := by
  simp [segmentParticleCount]

theorem segmentParticleCount_succ (X : ℤ → Bool) (a : ℤ) (L : ℕ) :
    segmentParticleCount X a (L + 1) =
      segmentParticleCount X a L + if X (a + (L : ℤ)) = true then 1 else 0 := by
  unfold segmentParticleCount
  rw [Finset.range_add_one, Finset.filter_insert]
  split_ifs with h
  · rw [Finset.card_insert_of_notMem (by simp)]
  · omega

theorem segmentParticleCount_add (X : ℤ → Bool) (a : ℤ) (L₁ L₂ : ℕ) :
    segmentParticleCount X a (L₁ + L₂) =
      segmentParticleCount X a L₁ + segmentParticleCount X (a + (L₁ : ℤ)) L₂ := by
  induction L₂ with
  | zero => simp
  | succ L₂ ih =>
    rw [← add_assoc, segmentParticleCount_succ, ih, segmentParticleCount_succ]
    push_cast
    rw [add_assoc, add_assoc]

theorem segmentParticleCount_le (X : ℤ → Bool) (a : ℤ) (L : ℕ) :
    segmentParticleCount X a L ≤ L := by
  unfold segmentParticleCount
  exact (Finset.card_filter_le _ _).trans (by simp)

theorem segmentParticleCount_shift (X : ℤ → Bool) (s a : ℤ) (L : ℕ) :
    segmentParticleCount (shift s X) a L = segmentParticleCount X (a + s) L := by
  unfold segmentParticleCount
  congr 1
  refine Finset.filter_congr fun j _ ↦ ?_
  rw [SymbolicDynamics.FullShift.shift_apply, add_comm s, add_right_comm]

/-- For the single-letter particle word `w = [true]`, `segmentWordCount X [true] a L` equals the
particle count `segmentParticleCount X a L`. -/
@[simp]
theorem segmentWordCount_singleton_true (X : ℤ → Bool) (a : ℤ) (L : ℕ) :
    segmentWordCount X [true] a L = segmentParticleCount X a L := by
  rw [segmentWordCount_def, wordOccCountList_eq_of_ne_nil (by simp), length_biSlice]
  simp only [List.length_singleton, Nat.add_sub_cancel, segmentParticleCount_def]
  congr 1
  ext j
  simp only [Finset.mem_filter, Finset.mem_range, and_congr_right_iff]
  intro hj
  rw [biSlice_def]
  constructor
  · intro h
    have h0 := congrArg (fun l : List Bool ↦ l[0]?) h
    simp only [List.getElem?_take, Nat.lt_one_iff, ↓reduceIte, List.getElem?_drop, add_zero,
      List.getElem?_ofFn, hj, dite_true, List.getElem?_cons_zero, Option.some.injEq] at h0
    exact h0
  · intro h
    apply List.ext_getElem?
    intro i
    rcases i with _ | i
    · simp [hj, h]
    · simp

/-- The strict boundary condition for a specific finite word `w` (`main.tex:130–135`,
Definition 2.1): there exist the frequency $\xi_w$ of `w` in `X` and a constant $C_w > 0$ depending
only on `w` such that for every segment $A = [a, a + L) \subset \mathbb{Z}$,
$\lvert n_w(X(A)) - \xi_w \lvert A\rvert\rvert < C_w$. -/
def HasWordStrictBoundaryCondition (X : ℤ → Bool) (w : List Bool) : Prop :=
  ∃ ξ : ℝ, HasWordFrequency X w ξ ∧
    ∃ C > (0 : ℝ), ∀ (a : ℤ) (L : ℕ), |(segmentWordCount X w a L : ℝ) - ξ * (L : ℝ)| < C

theorem hasWordStrictBoundaryCondition_def (X : ℤ → Bool) (w : List Bool) :
    HasWordStrictBoundaryCondition X w =
      (∃ ξ : ℝ, HasWordFrequency X w ξ ∧
        ∃ C > (0 : ℝ), ∀ (a : ℤ) (L : ℕ),
          |(segmentWordCount X w a L : ℝ) - ξ * (L : ℝ)| < C) := by
  rfl

@[simp]
theorem hasWordStrictBoundaryCondition_iff {X : ℤ → Bool} {w : List Bool} :
    HasWordStrictBoundaryCondition X w ↔
      ∃ ξ : ℝ, HasWordFrequency X w ξ ∧
        ∃ C > (0 : ℝ), ∀ (a : ℤ) (L : ℕ),
          |(segmentWordCount X w a L : ℝ) - ξ * (L : ℝ)| < C := by
  rfl

/-- The strict boundary condition (`main.tex:130–135`, Definition 2.1): `X` satisfies the strict
boundary condition for every nonempty finite word `w`. -/
def HasStrictBoundaryCondition (X : ℤ → Bool) : Prop :=
  ∀ w : List Bool, w ≠ [] → HasWordStrictBoundaryCondition X w

theorem hasStrictBoundaryCondition_def (X : ℤ → Bool) :
    HasStrictBoundaryCondition X =
      (∀ w : List Bool, w ≠ [] → HasWordStrictBoundaryCondition X w) := by
  rfl

@[simp]
theorem hasStrictBoundaryCondition_iff {X : ℤ → Bool} :
    HasStrictBoundaryCondition X ↔
      ∀ w : List Bool, w ≠ [] → HasWordStrictBoundaryCondition X w := by
  rfl

/-- The one-body particle strict boundary condition (`main.tex:130–135, 148–150`), i.e.,
`HasWordStrictBoundaryCondition X [true]` for the single-particle word `[true]`. -/
def HasParticleStrictBoundaryCondition (X : ℤ → Bool) : Prop :=
  HasWordStrictBoundaryCondition X [true]

theorem hasParticleStrictBoundaryCondition_def (X : ℤ → Bool) :
    HasParticleStrictBoundaryCondition X = HasWordStrictBoundaryCondition X [true] := by
  rfl

@[simp]
theorem hasParticleStrictBoundaryCondition_iff {X : ℤ → Bool} :
    HasParticleStrictBoundaryCondition X ↔
      ∃ ξ : ℝ, HasWordFrequency X [true] ξ ∧
        ∃ C > (0 : ℝ), ∀ (a : ℤ) (L : ℕ),
          |(segmentParticleCount X a L : ℝ) - ξ * (L : ℝ)| < C := by
  simp [HasParticleStrictBoundaryCondition]

theorem HasStrictBoundaryCondition.hasParticleStrictBoundaryCondition {X : ℤ → Bool}
    (h : HasStrictBoundaryCondition X) : HasParticleStrictBoundaryCondition X :=
  h [true] (by simp)

/-- If `X` satisfies `HasWordStrictBoundaryCondition X w`, then the occurrence counts of `w` on any
two segments $S_1 = [a_1, a_1 + L)$ and $S_2 = [a_2, a_2 + L)$ of the same length `L` differ by
less than $2 C_w$. -/
theorem HasWordStrictBoundaryCondition.exists_bound_diff {X : ℤ → Bool} {w : List Bool}
    (h : HasWordStrictBoundaryCondition X w) :
    ∃ C > (0 : ℝ), ∀ (a₁ a₂ : ℤ) (L : ℕ),
      (segmentWordCount X w a₂ L : ℝ) - (segmentWordCount X w a₁ L : ℝ) < C := by
  rcases h with ⟨ξ, _, C₀, hC₀, hbound⟩
  refine ⟨2 * C₀, by linarith, fun a₁ a₂ L ↦ ?_⟩
  have h1 := (abs_lt.mp (hbound a₁ L)).1
  have h2 := (abs_lt.mp (hbound a₂ L)).2
  linarith

/-- Contrapositive fluctuation criterion (`main.tex:148–150`): if for every $C > 0$ there exist two
segments $S_1, S_2 \subset \mathbb{Z}$ of equal length $L$ such that
$n_w(X(S_2)) - n_w(X(S_1)) > C$, then `X` does not satisfy `HasWordStrictBoundaryCondition X w`. -/
theorem not_hasWordStrictBoundaryCondition_of_unbounded_fluctuations {X : ℤ → Bool} {w : List Bool}
    (hfluc : ∀ C > (0 : ℝ), ∃ (a₁ a₂ : ℤ) (L : ℕ),
      C < (segmentWordCount X w a₂ L : ℝ) - (segmentWordCount X w a₁ L : ℝ)) :
    ¬ HasWordStrictBoundaryCondition X w := by
  intro h
  rcases h.exists_bound_diff with ⟨C, hC, hbound⟩
  rcases hfluc C hC with ⟨a₁, a₂, L, hlt⟩
  exact (hlt.not_ge (hbound a₁ a₂ L).le)

/-- A configuration `Y` is a finite excitation of `X` (`main.tex:151`) if `Y` differs from `X` only
on a finite set of lattice sites. -/
def IsFiniteExcitation (X Y : ℤ → Bool) : Prop :=
  {n : ℤ | Y n ≠ X n}.Finite

theorem isFiniteExcitation_def (X Y : ℤ → Bool) :
    IsFiniteExcitation X Y = {n : ℤ | Y n ≠ X n}.Finite := by
  rfl

@[simp]
theorem isFiniteExcitation_iff {X Y : ℤ → Bool} :
    IsFiniteExcitation X Y ↔ {n : ℤ | Y n ≠ X n}.Finite := by
  rfl

theorem isFiniteExcitation_refl (X : ℤ → Bool) : IsFiniteExcitation X X := by
  simp [IsFiniteExcitation]

/-- The local patch excitation `Y` of `X` (`main.tex:151–152`) obtained by keeping `Y = X` outside
the segment $S_1 = [a_1, a_1 + L)$ and copying $X(S_2)$ (with $S_2 = [a_2, a_2 + L)$) onto $S_1$. -/
def patchExcitation (X : ℤ → Bool) (a₁ a₂ : ℤ) (L : ℕ) (n : ℤ) : Bool :=
  if a₁ ≤ n ∧ n < a₁ + (L : ℤ) then X (a₂ + (n - a₁)) else X n

theorem patchExcitation_def (X : ℤ → Bool) (a₁ a₂ : ℤ) (L : ℕ) (n : ℤ) :
    patchExcitation X a₁ a₂ L n =
      if a₁ ≤ n ∧ n < a₁ + (L : ℤ) then X (a₂ + (n - a₁)) else X n := by
  rfl

@[simp]
theorem patchExcitation_of_mem (X : ℤ → Bool) (a₁ a₂ : ℤ) (L : ℕ) {n : ℤ}
    (h1 : a₁ ≤ n) (h2 : n < a₁ + (L : ℤ)) :
    patchExcitation X a₁ a₂ L n = X (a₂ + (n - a₁)) := by
  simp [patchExcitation, h1, h2]

@[simp]
theorem patchExcitation_of_not_mem (X : ℤ → Bool) (a₁ a₂ : ℤ) (L : ℕ) {n : ℤ}
    (h : ¬ (a₁ ≤ n ∧ n < a₁ + (L : ℤ))) :
    patchExcitation X a₁ a₂ L n = X n := by
  simp [patchExcitation, h]

@[simp]
theorem biSlice_patchExcitation_self (X : ℤ → Bool) (a₁ a₂ : ℤ) (L : ℕ) :
    biSlice (patchExcitation X a₁ a₂ L) a₁ L = biSlice X a₂ L := by
  apply List.ext_getElem
  · simp [length_biSlice]
  · intro j hj₁ hj₂
    rw [getElem_biSlice, getElem_biSlice]
    have h1 : a₁ ≤ a₁ + (j : ℤ) := by omega
    have h2 : a₁ + (j : ℤ) < a₁ + (L : ℤ) := by
      rw [length_biSlice] at hj₁
      omega
    rw [patchExcitation_of_mem X a₁ a₂ L h1 h2]
    congr 1
    ring

@[simp]
theorem segmentWordCount_patchExcitation_self (X : ℤ → Bool) (w : List Bool)
    (a₁ a₂ : ℤ) (L : ℕ) :
    segmentWordCount (patchExcitation X a₁ a₂ L) w a₁ L = segmentWordCount X w a₂ L := by
  simp [segmentWordCount]

@[simp]
theorem segmentParticleCount_patchExcitation_self (X : ℤ → Bool) (a₁ a₂ : ℤ) (L : ℕ) :
    segmentParticleCount (patchExcitation X a₁ a₂ L) a₁ L = segmentParticleCount X a₂ L := by
  rw [← segmentWordCount_singleton_true, segmentWordCount_patchExcitation_self,
    segmentWordCount_singleton_true]

theorem isFiniteExcitation_patchExcitation (X : ℤ → Bool) (a₁ a₂ : ℤ) (L : ℕ) :
    IsFiniteExcitation X (patchExcitation X a₁ a₂ L) := by
  rw [isFiniteExcitation_iff]
  apply (Set.finite_Ico a₁ (a₁ + (L : ℤ))).subset
  intro n hn
  by_contra hnot
  simp only [Set.mem_Ico] at hnot
  exact hn (patchExcitation_of_not_mem X a₁ a₂ L hnot)

/-- The one-dimensional power-law interaction decay $f(r) = 1 / r^\alpha$ for distance $r \ge 1$
(`main.tex:140`), set to `0` at $r = 0$. -/
noncomputable def powerLawDecay (α : ℝ) (r : ℕ) : ℝ :=
  if r = 0 then 0 else 1 / (r : ℝ) ^ α

theorem powerLawDecay_def (α : ℝ) (r : ℕ) :
    powerLawDecay α r = if r = 0 then 0 else 1 / (r : ℝ) ^ α := by
  rfl

@[simp]
theorem powerLawDecay_zero (α : ℝ) : powerLawDecay α 0 = 0 := by rfl

@[simp]
theorem powerLawDecay_of_pos (α : ℝ) {r : ℕ} (hr : 0 < r) :
    powerLawDecay α r = 1 / (r : ℝ) ^ α := by
  simp [powerLawDecay, hr.ne']

theorem powerLawDecay_nonneg (α : ℝ) (r : ℕ) : 0 ≤ powerLawDecay α r := by
  by_cases hr : r = 0
  · simp [hr]
  · have hpos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hr)
    simp [powerLawDecay, hr, Real.rpow_nonneg hpos.le]

/-- Upper bound $E_1(L, \alpha) = 2 \sum_{r=1}^L \frac{r}{r^\alpha}$ on the interaction energy
increase from particles at distance $r \le L$ across the boundary of a segment of length $L$
(`main.tex:159, 163`, equation (2.1)). -/
noncomputable def shortRangeBoundaryEnergy (α : ℝ) (L : ℕ) : ℝ :=
  2 * ∑ r ∈ Finset.Icc 1 L, (r : ℝ) / (r : ℝ) ^ α

theorem shortRangeBoundaryEnergy_def (α : ℝ) (L : ℕ) :
    shortRangeBoundaryEnergy α L = 2 * ∑ r ∈ Finset.Icc 1 L, (r : ℝ) / (r : ℝ) ^ α := by
  rfl

/-- Upper bound $E_2(L, \alpha) = 2 L \sum_{r=L}^\infty \frac{1}{r^\alpha}$ on the interaction
energy increase from particles at distance $r \ge L$ across a segment of length $L$
(`main.tex:159–160, 167`, equation (2.2)). -/
noncomputable def longRangeBoundaryEnergy (α : ℝ) (L : ℕ) : ℝ :=
  2 * (L : ℝ) * ∑' k : ℕ, 1 / ((L + k : ℕ) : ℝ) ^ α

theorem longRangeBoundaryEnergy_def (α : ℝ) (L : ℕ) :
    longRangeBoundaryEnergy α L = 2 * (L : ℝ) * ∑' k : ℕ, 1 / ((L + k : ℕ) : ℝ) ^ α := by
  rfl

/-- Outside the extended starting window $[a_1 - (\lvert w\rvert - 1), a_1 + L)$, every length-`k`
subword of `patchExcitation X a₁ a₂ L` coincides with that of `X`. -/
theorem biSlice_patchExcitation_eq_of_not_mem (X : ℤ → Bool) (a₁ a₂ : ℤ) (L k : ℕ) {n : ℤ}
    (hn : n ∉ Finset.Ico (a₁ - ((k - 1 : ℕ) : ℤ)) (a₁ + (L : ℤ))) :
    biSlice (patchExcitation X a₁ a₂ L) n k = biSlice X n k := by
  rw [Finset.mem_Ico] at hn
  apply List.ext_getElem
  · simp [length_biSlice]
  · intro j hj₁ hj₂
    rw [getElem_biSlice, getElem_biSlice]
    rw [length_biSlice] at hj₁
    have hnot : ¬ (a₁ ≤ n + (j : ℤ) ∧ n + (j : ℤ) < a₁ + (L : ℤ)) := by omega
    exact patchExcitation_of_not_mem X a₁ a₂ L hnot

/-- Exact $\mathbb{Z}$-wide change in the number of occurrences of a finite word `w` produced by
the finite patch excitation `Y = patchExcitation X a₁ a₂ L` relative to `X`, computed over the
full support window $[a_1 - (\lvert w\rvert - 1), a_1 + L)$ of starting sites whose length-`|w|`
subword can intersect $[a_1, a_1 + L)$. -/
def patchWordCountDiff (X : ℤ → Bool) (w : List Bool) (a₁ a₂ : ℤ) (L : ℕ) : ℤ :=
  let Y := patchExcitation X a₁ a₂ L
  let S := Finset.Ico (a₁ - ((w.length - 1 : ℕ) : ℤ)) (a₁ + (L : ℤ))
  ((S.filter (fun n : ℤ ↦ biSlice Y n w.length = w)).card : ℤ) -
    ((S.filter (fun n : ℤ ↦ biSlice X n w.length = w)).card : ℤ)

theorem patchWordCountDiff_def (X : ℤ → Bool) (w : List Bool) (a₁ a₂ : ℤ) (L : ℕ) :
    patchWordCountDiff X w a₁ a₂ L =
      (((Finset.Ico (a₁ - ((w.length - 1 : ℕ) : ℤ)) (a₁ + (L : ℤ))).filter
        (fun n : ℤ ↦ biSlice (patchExcitation X a₁ a₂ L) n w.length = w)).card : ℤ) -
      (((Finset.Ico (a₁ - ((w.length - 1 : ℕ) : ℤ)) (a₁ + (L : ℤ))).filter
        (fun n : ℤ ↦ biSlice X n w.length = w)).card : ℤ) := by
  rfl

/-- Total relative Hamiltonian upper bound $H(Y \mid X)$ for patching $X(S_2)$ into $S_1$ of length
$L$ under a chemical potential $\mu$ favoring the word $w$ (`main.tex:154–170`): the boundary
interaction energy $E_1 + E_2$ minus $\mu$ times the exact $\mathbb{Z}$-wide word-count difference
`patchWordCountDiff X w a₁ a₂ L` (including boundary-straddling occurrences when $|w| \ge 2$). -/
noncomputable def relativeBoundaryHamiltonian (X : ℤ → Bool) (w : List Bool)
    (α μ : ℝ) (a₁ a₂ : ℤ) (L : ℕ) : ℝ :=
  shortRangeBoundaryEnergy α L + longRangeBoundaryEnergy α L -
    μ * (patchWordCountDiff X w a₁ a₂ L : ℝ)

theorem relativeBoundaryHamiltonian_def (X : ℤ → Bool) (w : List Bool)
    (α μ : ℝ) (a₁ a₂ : ℤ) (L : ℕ) :
    relativeBoundaryHamiltonian X w α μ a₁ a₂ L =
      shortRangeBoundaryEnergy α L + longRangeBoundaryEnergy α L -
        μ * (patchWordCountDiff X w a₁ a₂ L : ℝ) := by
  rfl

end Papers.arxiv_2401_11594
