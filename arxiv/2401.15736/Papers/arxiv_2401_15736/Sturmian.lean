module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Damian Głodkowski, Jacek Miȩkisz, "Fast
   ergodicity of rotations on the circle and stability of one-dimensional non-periodic Sturmian
   ground states", arXiv:2401.15736, https://arxiv.org/abs/2401.15736. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.SymbolicDynamics.Sturmian
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.Real.Irrational

import Mathlib.Algebra.Order.Floor.Ring

/-!
# Sturmian Systems and Forbidden-Pattern Characterizations

This module formalizes Section 2 (mechanical Sturmian sequences, periodically Sturmian sequences,
and the forbidden-distance characterization on `(5/9, 1)`, together with the counterexample on
`(1/2, 5/9)`) of Głodkowski–Miȩkisz (2024) under standard Lean axioms, building on
`Dynamics.sturmianSeq`, `Dynamics.sturmianUpperSeq`, and `Dynamics.sturmianSubshift`.
-/

public section

open Set
open scoped BigOperators

namespace Papers.arxiv_2401_15736

private lemma fin_two_cases (a : Fin 2) : a = 0 ∨ a = 1 :=
  match a with | 0 => Or.inl rfl | 1 => Or.inr rfl

private lemma fract_eq_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x < 1) : Int.fract x = x :=
  Int.fract_eq_iff.mpr ⟨h0, h1, ⟨0, by simp⟩⟩

private lemma fract_add_fract_right (a b : ℝ) :
    Int.fract (a + Int.fract b) = Int.fract (a + b) := by
  have hb := Int.fract_add_floor b
  rw [show a + Int.fract b = (a + b) + ((-⌊b⌋ : ℤ) : ℝ) by push_cast; linarith,
    Int.fract_add_intCast]

private lemma fract_add_fract_left (a b : ℝ) : Int.fract (Int.fract a + b) = Int.fract (a + b) := by
  rw [add_comm, fract_add_fract_right, add_comm]

private lemma fract_shift_mul (x φ : ℝ) (n k : ℤ) :
    Int.fract (x + ((n + k : ℤ) : ℝ) * φ) =
      Int.fract (Int.fract (x + (n : ℝ) * φ) + Int.fract ((k : ℝ) * φ)) := by
  rw [fract_add_fract_left, fract_add_fract_right,
    show x + ((n + k : ℤ) : ℝ) * φ = (x + (n : ℝ) * φ) + (k : ℝ) * φ by push_cast; ring]

private lemma fract_shift_sub_one_sub {x φ : ℝ} {n k : ℤ} {y : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1)
    (hy : y = Int.fract (x + (n : ℝ) * φ) - (k : ℝ) * (1 - φ)) :
    Int.fract (x + ((n + k : ℤ) : ℝ) * φ) = y := by
  have hfl := Int.fract_add_floor (x + (n : ℝ) * φ)
  exact Int.fract_eq_iff.mpr ⟨hy0, hy1, ⟨⌊x + (n : ℝ) * φ⌋ + k, by push_cast; linarith⟩⟩

/-! ### 1. Sturmian Sequences on `ℤ → Fin 2` and Periodically Sturmian Sequences -/

/-- Lower mechanical Sturmian word on `ℤ → Fin 2` coding `[0, φ)` as `0` and `[φ, 1)` as `1`. -/
noncomputable def sturmianLowerWord (φ x : ℝ) : ℤ → Fin 2 :=
  fun n ↦ if Dynamics.sturmianSeq φ x n then 0 else 1

/-- Definitional expansion of `sturmianLowerWord`. -/
theorem sturmianLowerWord_def (φ x : ℝ) :
    sturmianLowerWord φ x = fun n ↦ if Dynamics.sturmianSeq φ x n then 0 else 1 := by rfl

/-- Evaluation of `sturmianLowerWord` at coordinate `n : ℤ`. -/
@[simp]
theorem sturmianLowerWord_apply (φ x : ℝ) (n : ℤ) :
    sturmianLowerWord φ x n = if Int.fract (x + (n : ℝ) * φ) < φ then 0 else 1 := by
  simp [sturmianLowerWord, Dynamics.sturmianSeq_apply]

/-- Shifting `sturmianLowerWord φ x` by `s : ℤ` shifts the phase by `s * φ`. -/
theorem sturmianLowerWord_shift (φ x : ℝ) (s : ℤ) :
    (fun n ↦ sturmianLowerWord φ x (n + s)) = sturmianLowerWord φ (x + (s : ℝ) * φ) := by
  funext n; simp only [sturmianLowerWord_apply, Int.cast_add]
  rw [show x + ((n : ℝ) + (s : ℝ)) * φ = x + (s : ℝ) * φ + (n : ℝ) * φ by ring]

/-- Upper mechanical Sturmian word coding `(0, φ]` as `0` and `{0} ∪ (φ, 1)` as `1`. -/
noncomputable def sturmianUpperWord (φ x : ℝ) : ℤ → Fin 2 :=
  fun n ↦ if Dynamics.sturmianUpperSeq φ x n then 0 else 1

/-- Definitional expansion of `sturmianUpperWord`. -/
theorem sturmianUpperWord_def (φ x : ℝ) :
    sturmianUpperWord φ x = fun n ↦ if Dynamics.sturmianUpperSeq φ x n then 0 else 1 := by rfl

/-- Evaluation of `sturmianUpperWord` at coordinate `n : ℤ`. -/
@[simp]
theorem sturmianUpperWord_apply (φ x : ℝ) (n : ℤ) :
    sturmianUpperWord φ x n =
      if 0 < Int.fract (x + (n : ℝ) * φ) ∧ Int.fract (x + (n : ℝ) * φ) ≤ φ then 0 else 1 := by
  simp [sturmianUpperWord, Dynamics.sturmianUpperSeq_apply]

/-- Shifting `sturmianUpperWord φ x` by `s : ℤ` shifts the phase by `s * φ`. -/
theorem sturmianUpperWord_shift (φ x : ℝ) (s : ℤ) :
    (fun n ↦ sturmianUpperWord φ x (n + s)) = sturmianUpperWord φ (x + (s : ℝ) * φ) := by
  funext n; simp only [sturmianUpperWord_apply, Int.cast_add]
  rw [show x + ((n : ℝ) + (s : ℝ)) * φ = x + (s : ℝ) * φ + (n : ℝ) * φ by ring]

private lemma lowerWord_eq_one_iff {φ x : ℝ} {n : ℤ} :
    sturmianLowerWord φ x n = 1 ↔ φ ≤ Int.fract (x + (n : ℝ) * φ) := by
  rw [sturmianLowerWord_apply]; split_ifs with h
  · exact ⟨fun h01 ↦ absurd h01 (by decide), fun hge ↦ absurd hge (not_le.mpr h)⟩
  · exact ⟨fun _ ↦ not_lt.mp h, fun _ ↦ rfl⟩

private lemma upperWord_eq_one_iff {φ x : ℝ} {n : ℤ} :
    sturmianUpperWord φ x n = 1 ↔
      Int.fract (x + (n : ℝ) * φ) = 0 ∨ φ < Int.fract (x + (n : ℝ) * φ) := by
  rw [sturmianUpperWord_apply]; split_ifs with h
  · exact ⟨fun h01 ↦ absurd h01 (by decide),
      fun hr ↦ by rcases hr with _ | _ <;> linarith [h.1, h.2]⟩
  · exact ⟨fun _ ↦ (eq_or_lt_of_le (Int.fract_nonneg _)).elim (fun h0 ↦ Or.inl h0.symm)
      (fun hpos ↦ Or.inr (lt_of_not_ge fun hle ↦ h ⟨hpos, hle⟩)), fun _ ↦ rfl⟩

/-- `X : ℤ → Fin 2` is generated by `φ` if it is a lower or upper Sturmian word of slope `φ`. -/
def IsGeneratedBy (φ : ℝ) (X : ℤ → Fin 2) : Prop :=
  ∃ x : ℝ, X = sturmianLowerWord φ x ∨ X = sturmianUpperWord φ x

/-- Definitional expansion of `IsGeneratedBy`. -/
theorem isGeneratedBy_def (φ : ℝ) (X : ℤ → Fin 2) :
    IsGeneratedBy φ X =
      (∃ x : ℝ, X = sturmianLowerWord φ x ∨ X = sturmianUpperWord φ x) := by rfl

/-- Characterization of `IsGeneratedBy`. -/
theorem isGeneratedBy_iff {φ : ℝ} {X : ℤ → Fin 2} :
    IsGeneratedBy φ X ↔
      ∃ x : ℝ, X = sturmianLowerWord φ x ∨ X = sturmianUpperWord φ x := by rfl

/-- Translation invariance of `IsGeneratedBy`. -/
theorem isGeneratedBy_shift {φ : ℝ} {X : ℤ → Fin 2} (hX : IsGeneratedBy φ X) (s : ℤ) :
    IsGeneratedBy φ (fun n ↦ X (n + s)) := by
  rcases hX with ⟨x, rfl | rfl⟩
  exacts [⟨x + (s : ℝ) * φ, Or.inl (sturmianLowerWord_shift φ x s)⟩,
    ⟨x + (s : ℝ) * φ, Or.inr (sturmianUpperWord_shift φ x s)⟩]

/-- Bridge between `IsGeneratedBy φ` and membership in `Dynamics.sturmianSubshift φ`. -/
theorem isGeneratedBy_iff_mem_sturmianSubshift {φ : ℝ} (hφ : φ ∈ Set.Ioo (0 : ℝ) 1)
    (hφ_irr : Irrational φ) {X : ℤ → Fin 2} :
    IsGeneratedBy φ X ↔ (fun n ↦ decide (X n = 0)) ∈ Dynamics.sturmianSubshift φ := by
  rw [← SetLike.mem_coe, Dynamics.sturmianSubshift_eq_range_union hφ hφ_irr,
    Set.mem_union, isGeneratedBy_iff]
  constructor
  · rintro ⟨x, rfl | rfl⟩
    · exact Or.inl ⟨(x : AddCircle (1 : ℝ)), by
        rw [Dynamics.sturmianCircleLower_coe]; funext n
        simp [sturmianLowerWord_apply, Dynamics.sturmianSeq_apply]⟩
    · exact Or.inr ⟨(x : AddCircle (1 : ℝ)), by
        rw [Dynamics.sturmianCircleUpper_coe]; funext n
        simp [sturmianUpperWord_apply, Dynamics.sturmianUpperSeq_apply]⟩
  · rintro (⟨t, ht⟩ | ⟨t, ht⟩) <;> rcases QuotientAddGroup.mk_surjective t with ⟨x, rfl⟩
    · rw [Dynamics.sturmianCircleLower_coe] at ht; refine ⟨x, Or.inl (funext fun n ↦ ?_)⟩
      rw [sturmianLowerWord_def]; dsimp only; rw [congrFun ht n]
      rcases fin_two_cases (X n) with h | h <;> simp [h]
    · rw [Dynamics.sturmianCircleUpper_coe] at ht; refine ⟨x, Or.inr (funext fun n ↦ ?_)⟩
      rw [sturmianUpperWord_def]; dsimp only; rw [congrFun ht n]
      rcases fin_two_cases (X n) with h | h <;> simp [h]

/-- Every Sturmian sequence generated by irrational `φ ∈ (0, 1)` is aperiodic. -/
theorem aperiodic_of_isGeneratedBy {φ : ℝ} (hφ : φ ∈ Set.Ioo (0 : ℝ) 1)
    (hφ_irr : Irrational φ) {X : ℤ → Fin 2} (hX : IsGeneratedBy φ X)
    {q : ℕ} (hq : 0 < q) : ∃ n : ℤ, X (n + (q : ℤ)) ≠ X n := by
  obtain ⟨n, hn⟩ := Dynamics.aperiodic_sturmianSubshift hφ hφ_irr
    (z := ⟨_, (isGeneratedBy_iff_mem_sturmianSubshift hφ hφ_irr).mp hX⟩) hq
  exact ⟨n, fun heq ↦ hn (by simp [heq])⟩

/-- Set `𝒫𝒮_φ` of periodically Sturmian words generated by `φ`. -/
def PeriodicallySturmian (φ : ℝ) : Set (ℤ → Fin 2) :=
  {Y : ℤ → Fin 2 | ∃ k : ℕ, 0 < k ∧ (∀ i : ℤ, Y (i + k) = Y i) ∧
    ∃ X : ℤ → Fin 2, IsGeneratedBy φ X ∧
      ∃ a b : ℤ, ∀ j : Fin k, Y (b + (j : ℤ)) = X (a + (j : ℤ))}

/-- Definitional expansion of `PeriodicallySturmian`. -/
theorem periodicallySturmian_def (φ : ℝ) :
    PeriodicallySturmian φ =
      {Y : ℤ → Fin 2 | ∃ k : ℕ, 0 < k ∧ (∀ i : ℤ, Y (i + k) = Y i) ∧
        ∃ X : ℤ → Fin 2, IsGeneratedBy φ X ∧
          ∃ a b : ℤ, ∀ j : Fin k, Y (b + (j : ℤ)) = X (a + (j : ℤ))} := by rfl

/-- Membership criterion for `PeriodicallySturmian`. -/
theorem mem_periodicallySturmian_iff {φ : ℝ} {Y : ℤ → Fin 2} :
    Y ∈ PeriodicallySturmian φ ↔
      ∃ k : ℕ, 0 < k ∧ (∀ i : ℤ, Y (i + k) = Y i) ∧
        ∃ X : ℤ → Fin 2, IsGeneratedBy φ X ∧
          ∃ a b : ℤ, ∀ j : Fin k, Y (b + (j : ℤ)) = X (a + (j : ℤ)) := by rfl

/-- `PeriodicallySturmian φ` is shift-invariant. -/
theorem shift_mem_periodicallySturmian {φ : ℝ} {Y : ℤ → Fin 2}
    (hY : Y ∈ PeriodicallySturmian φ) (s : ℤ) :
    (fun i ↦ Y (i + s)) ∈ PeriodicallySturmian φ := by
  rcases hY with ⟨k, hk, hper, X, hX, a, b, hmatch⟩
  refine ⟨k, hk, fun i ↦ ?_, X, hX, a, b - s, fun j ↦ ?_⟩
  · dsimp only; rw [add_assoc, add_comm (k : ℤ) s, ← add_assoc]; exact hper (i + s)
  · dsimp only; rw [show b - s + (j : ℤ) + s = b + (j : ℤ) by ring]; exact hmatch j

/-- No sequence generated by irrational `φ ∈ (0, 1)` belongs to `PeriodicallySturmian φ`. -/
theorem not_mem_periodicallySturmian_of_isGeneratedBy {φ : ℝ} (hφ : φ ∈ Set.Ioo (0 : ℝ) 1)
    (hφ_irr : Irrational φ) {X : ℤ → Fin 2} (hX : IsGeneratedBy φ X) :
    X ∉ PeriodicallySturmian φ := by
  rintro ⟨k, hk, hper, -⟩
  obtain ⟨n, hn⟩ := aperiodic_of_isGeneratedBy hφ hφ_irr hX hk; exact hn (hper n)

/-! ### 2. Forbidden Distances, `0`-Runs, and Subwindow `1`-Counts -/

/-- Upper bound `⌊1 / (1 - φ)⌋₊ + 1` on consecutive `0`'s plus one for `φ ∈ (1/2, 1)`. -/
noncomputable def zeroRunBound (φ : ℝ) : ℕ := ⌊1 / (1 - φ)⌋₊ + 1

/-- Definitional expansion of `zeroRunBound`. -/
theorem zeroRunBound_def (φ : ℝ) : zeroRunBound φ = ⌊1 / (1 - φ)⌋₊ + 1 := by rfl

/-- Set of forbidden distances `F_φ = {k > 0 | fract(kφ) ∈ [1 - φ, φ]}` between `1`'s. -/
def forbiddenDistances (φ : ℝ) : Set ℕ :=
  {k : ℕ | 0 < k ∧ Int.fract ((k : ℝ) * φ) ∈ Set.Icc (1 - φ) φ}

/-- Definitional expansion of `forbiddenDistances`. -/
theorem forbiddenDistances_def (φ : ℝ) :
    forbiddenDistances φ = {k : ℕ | 0 < k ∧ Int.fract ((k : ℝ) * φ) ∈ Set.Icc (1 - φ) φ} := by
  rfl

/-- Membership criterion for `forbiddenDistances`. -/
@[simp]
theorem mem_forbiddenDistances_iff {φ : ℝ} {k : ℕ} :
    k ∈ forbiddenDistances φ ↔ 0 < k ∧ Int.fract ((k : ℝ) * φ) ∈ Set.Icc (1 - φ) φ := by rfl

/-- Circle-rotation characterization of non-forbidden distances: `k` is not a forbidden
distance iff `[φ, 1)` intersects its translate by `-k * φ` modulo `1`. -/
theorem not_mem_forbiddenDistances_iff_exists {φ : ℝ} (hφ : φ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    {k : ℕ} (hk : 0 < k) :
    k ∉ forbiddenDistances φ ↔
      ∃ y ∈ Set.Ico φ 1, Int.fract (y + (k : ℝ) * φ) ∈ Set.Ico φ 1 := by
  let γ : ℝ := Int.fract ((k : ℝ) * φ)
  have hγ_nn : 0 ≤ γ := Int.fract_nonneg _; have hγ_lt1 : γ < 1 := Int.fract_lt_one _
  have hfr (y : ℝ) : Int.fract (y + (k : ℝ) * φ) = Int.fract (y + γ) :=
    (fract_add_fract_right y ((k : ℝ) * φ)).symm
  have hk_not : k ∉ forbiddenDistances φ ↔ γ < 1 - φ ∨ φ < γ := by
    rw [mem_forbiddenDistances_iff, Set.mem_Icc, not_and, not_and_or, not_le, not_le]
    exact ⟨fun h ↦ h hk, fun h _ ↦ h⟩
  rw [hk_not]; constructor
  · rintro (hlt | hgt)
    · refine ⟨φ, ⟨le_rfl, hφ.2⟩, ?_⟩
      rw [hfr, fract_eq_self (by linarith [hφ.1]) (by linarith)]; exact ⟨by linarith, by linarith⟩
    · let y : ℝ := 1 - (γ - φ) / 2
      have heq : Int.fract (y + γ) = (γ + φ) / 2 :=
        Int.fract_eq_iff.mpr ⟨by linarith [hφ.1], by linarith, ⟨1, by dsimp [y]; ring⟩⟩
      exact ⟨y, ⟨by dsimp [y]; linarith [hφ.1, hφ.2], by dsimp [y]; linarith⟩,
        by rw [hfr, heq]; exact ⟨by linarith, by linarith⟩⟩
  · rintro ⟨y, ⟨hy_lo, hy_hi⟩, hyk_lo, _⟩; by_contra hnot; push Not at hnot
    have heq : Int.fract (y + γ) = y + γ - 1 :=
      Int.fract_eq_iff.mpr ⟨by linarith [hnot.1], by linarith [hnot.2, hφ.2], ⟨1, by ring⟩⟩
    rw [hfr, heq] at hyk_lo; linarith [hnot.2]

/-- Positive distance `k` is forbidden iff no `φ`-Sturmian word has two `1`'s at distance `k`. -/
theorem mem_forbiddenDistances_iff_no_pair_one {φ : ℝ} (hφ : φ ∈ Set.Ioo (1 / 2 : ℝ) 1)
    {k : ℕ} (hk : 0 < k) :
    k ∈ forbiddenDistances φ ↔
      ∀ X : ℤ → Fin 2, IsGeneratedBy φ X → ∀ n : ℤ, ¬ (X n = 1 ∧ X (n + (k : ℤ)) = 1) := by
  constructor
  · intro hk_mem X hX n ⟨hn1, hnk1⟩
    let γ : ℝ := Int.fract ((k : ℝ) * φ)
    have hγ : 1 - φ ≤ γ ∧ γ ≤ φ := (mem_forbiddenDistances_iff.mp hk_mem).2
    rcases hX with ⟨x, rfl | rfl⟩
    · have hfr : Int.fract (Int.fract (x + (n : ℝ) * φ) + (k : ℝ) * φ) =
          Int.fract (x + ((n + (k : ℤ) : ℤ) : ℝ) * φ) := by
        rw [fract_add_fract_left, show x + (n : ℝ) * φ + (k : ℝ) * φ =
          x + ((n + (k : ℤ) : ℤ) : ℝ) * φ by push_cast; ring]
      exact (not_mem_forbiddenDistances_iff_exists hφ hk).mpr
        ⟨_, ⟨lowerWord_eq_one_iff.mp hn1, Int.fract_lt_one _⟩,
          ⟨by rw [hfr]; exact lowerWord_eq_one_iff.mp hnk1, Int.fract_lt_one _⟩⟩ hk_mem
    · let r : ℝ := Int.fract (x + (n : ℝ) * φ); have hr_lt1 : r < 1 := Int.fract_lt_one _
      have hrk : Int.fract (r + γ) = 0 ∨ φ < Int.fract (r + γ) := by
        dsimp only [r, γ]; rw [← Int.cast_natCast k, ← fract_shift_mul x φ n (k : ℤ)]
        simpa using upperWord_eq_one_iff.mp hnk1
      rcases upperWord_eq_one_iff.mp hn1 with hr0 | hr_gt
      · have hfr : Int.fract (r + γ) = γ := by
          rw [show r = 0 from hr0, zero_add]
          exact fract_eq_self (by linarith [hγ.1, hφ.2]) (Int.fract_lt_one _)
        rw [hfr] at hrk; rcases hrk with _ | _ <;> linarith [hγ.1, hγ.2, hφ.2]
      · have hfr : Int.fract (r + γ) = r + γ - 1 :=
          Int.fract_eq_iff.mpr ⟨by linarith [hγ.1], by linarith [hγ.2, hφ.2], ⟨1, by ring⟩⟩
        rw [hfr] at hrk; rcases hrk with _ | _ <;> linarith [hγ.1, hγ.2, hφ.2]
  · intro hall; by_contra hk_not
    obtain ⟨y, hy, hyk⟩ := (not_mem_forbiddenDistances_iff_exists hφ hk).mp hk_not
    have hy_fr : Int.fract y = y := fract_eq_self (by linarith [hy.1, hφ.1]) hy.2
    apply hall (sturmianLowerWord φ y) ⟨y, Or.inl rfl⟩ 0
    rw [lowerWord_eq_one_iff, lowerWord_eq_one_iff]
    exact ⟨by simpa [hy_fr] using hy.1, by simpa using hyk.1⟩

private lemma lowerWord_zero_ind_eq_floor_sub {φ : ℝ} (hφ : φ ∈ Set.Ioo (0 : ℝ) 1)
    (x : ℝ) (i : ℤ) :
    (if sturmianLowerWord φ x i = 0 then (1 : ℤ) else 0) =
      ⌊x + (i : ℝ) * φ⌋ - ⌊x + ((i - 1 : ℤ) : ℝ) * φ⌋ := by
  let u : ℝ := x + ((i - 1 : ℤ) : ℝ) * φ
  rw [sturmianLowerWord_apply, show x + (i : ℝ) * φ = u + φ by dsimp [u]; push_cast; ring]
  have hfl_u := Int.fract_add_floor u; have := Int.fract_nonneg u; have := Int.fract_lt_one u
  by_cases hlt : Int.fract u + φ < 1
  · have hfr : Int.fract (u + φ) = Int.fract u + φ :=
      Int.fract_eq_iff.mpr ⟨by linarith [hφ.1], hlt, ⟨⌊u⌋, by linarith⟩⟩
    have hfl : ⌊u + φ⌋ = ⌊u⌋ := Int.floor_eq_iff.mpr ⟨by linarith [hφ.1], by linarith⟩
    have hge : ¬ Int.fract (u + φ) < φ := by rw [hfr]; linarith [hφ.1]
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hge,
      ite_eq_right_iff.mpr (by decide), hfl, sub_self]
  · have hge1 := not_lt.mp hlt
    have hfr : Int.fract (u + φ) = Int.fract u + φ - 1 := Int.fract_eq_iff.mpr
      ⟨by linarith, by linarith [hφ.2], ⟨⌊u⌋ + 1, by push_cast; linarith⟩⟩
    have hfl : ⌊u + φ⌋ = ⌊u⌋ + 1 :=
      Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith [hφ.2]⟩
    have hltφ : Int.fract (u + φ) < φ := by rw [hfr]; linarith
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hltφ h]; simp only [↓reduceIte]; rw [hfl]
    change (1 : ℤ) = ⌊u⌋ + 1 - ⌊u⌋; ring

private lemma upperWord_zero_ind_eq_ceil_sub {φ : ℝ} (hφ : φ ∈ Set.Ioo (0 : ℝ) 1)
    (x : ℝ) (i : ℤ) :
    (if sturmianUpperWord φ x i = 0 then (1 : ℤ) else 0) =
      ⌈x + (i : ℝ) * φ⌉ - ⌈x + ((i - 1 : ℤ) : ℝ) * φ⌉ := by
  let u : ℝ := x + ((i - 1 : ℤ) : ℝ) * φ
  rw [sturmianUpperWord_apply, show x + (i : ℝ) * φ = u + φ by dsimp [u]; push_cast; ring]
  have hu_lo : (⌈u⌉ : ℝ) - 1 < u := by linarith [Int.ceil_lt_add_one u]
  have hu_hi : u ≤ (⌈u⌉ : ℝ) := Int.le_ceil u
  by_cases hle : u + φ ≤ (⌈u⌉ : ℝ)
  · have hcl : ⌈u + φ⌉ = ⌈u⌉ := Int.ceil_eq_iff.mpr ⟨by linarith [hφ.1], hle⟩
    have hnot : ¬ (0 < Int.fract (u + φ) ∧ Int.fract (u + φ) ≤ φ) := by
      rcases eq_or_lt_of_le hle with heq | hlt
      · rw [heq, Int.fract_intCast]; simp
      · have hfr : Int.fract (u + φ) = u + φ - ((⌈u⌉ - 1 : ℤ) : ℝ) := Int.fract_eq_iff.mpr
          ⟨by push_cast; linarith [hφ.1], by push_cast; linarith, ⟨⌈u⌉ - 1, by push_cast; ring⟩⟩
        rw [hfr]; intro ⟨_, hleφ⟩; push_cast at hleφ; linarith
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hnot,
      ite_eq_right_iff.mpr (by decide), hcl, sub_self]
  · have hgt := not_le.mp hle
    have hcl : ⌈u + φ⌉ = ⌈u⌉ + 1 :=
      Int.ceil_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith [hφ.2]⟩
    have hfr : Int.fract (u + φ) = u + φ - (⌈u⌉ : ℝ) :=
      Int.fract_eq_iff.mpr ⟨by linarith, by linarith [hφ.2], ⟨⌈u⌉, by ring⟩⟩
    have hcond : 0 < Int.fract (u + φ) ∧ Int.fract (u + φ) ≤ φ := by
      rw [hfr]; exact ⟨by linarith, by linarith⟩
    rw [ite_eq_left_iff.mpr fun h ↦ absurd hcond h]; simp only [↓reduceIte]; rw [hcl]
    change (1 : ℤ) = ⌈u⌉ + 1 - ⌈u⌉; ring

private lemma telescoping_zero_discrepancy {X : ℤ → Fin 2} {n : ℤ} {m : ℕ} {φ : ℝ} (f : ℕ → ℤ)
    (hstep : ∀ j : ℕ, (if X (n + (j : ℤ)) = 0 then (1 : ℤ) else 0) = f (j + 1) - f j)
    (hb : (m : ℝ) * φ - 1 < ((f m - f 0 : ℤ) : ℝ) ∧ ((f m - f 0 : ℤ) : ℝ) < (m : ℝ) * φ + 1) :
    |(∑ j : Fin m, if X (n + (j : ℤ)) = 0 then (1 : ℝ) else 0) - (m : ℝ) * φ| < 1 := by
  have heq : (∑ j : Fin m, if X (n + (j : ℤ)) = 0 then (1 : ℤ) else 0) = f m - f 0 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ ↦ if X (n + (j : ℤ)) = 0 then (1 : ℤ) else 0)]
    simp_rw [hstep]; exact Finset.sum_range_sub f m
  have hcast : (∑ j : Fin m, if X (n + (j : ℤ)) = 0 then (1 : ℝ) else 0) =
      ((f m - f 0 : ℤ) : ℝ) := by
    simpa [apply_ite (Int.cast (R := ℝ))] using congrArg (Int.cast (R := ℝ)) heq
  rw [hcast, abs_sub_lt_iff]; exact ⟨by linarith [hb.2], by linarith [hb.1]⟩

/-- Telescoping subwindow discrepancy bound on `1`-counts in any `m`-length subword. -/
theorem one_count_subwindow_discrepancy {φ : ℝ} (hφ : φ ∈ Set.Ioo (0 : ℝ) 1)
    {X : ℤ → Fin 2} (hX : IsGeneratedBy φ X) (n : ℤ) (m : ℕ) :
    |(∑ j : Fin m, if X (n + (j : ℤ)) = 1 then (1 : ℝ) else 0) -
        (m : ℝ) * (1 - φ)| < 1 := by
  have hzero_lt :
      |(∑ j : Fin m, if X (n + (j : ℤ)) = 0 then (1 : ℝ) else 0) - (m : ℝ) * φ| < 1 := by
    have harg (x : ℝ) : x + ((n + (m : ℤ) - 1 : ℤ) : ℝ) * φ =
        (x + ((n + ((0 : ℕ) : ℤ) - 1 : ℤ) : ℝ) * φ) + (m : ℝ) * φ := by push_cast; ring
    rcases hX with ⟨x, rfl | rfl⟩
    · refine telescoping_zero_discrepancy (fun j ↦ ⌊x + ((n + (j : ℤ) - 1 : ℤ) : ℝ) * φ⌋)
        (fun j ↦ by rw [lowerWord_zero_ind_eq_floor_sub hφ]; congr 3; push_cast; ring) ?_
      rw [harg x]; set u := x + ((n + ((0 : ℕ) : ℤ) - 1 : ℤ) : ℝ) * φ
      have := Int.lt_floor_add_one u; have := Int.floor_le u
      have := Int.lt_floor_add_one (u + (m : ℝ) * φ); have := Int.floor_le (u + (m : ℝ) * φ)
      push_cast; exact ⟨by linarith, by linarith⟩
    · refine telescoping_zero_discrepancy (fun j ↦ ⌈x + ((n + (j : ℤ) - 1 : ℤ) : ℝ) * φ⌉)
        (fun j ↦ by rw [upperWord_zero_ind_eq_ceil_sub hφ]; congr 3; push_cast; ring) ?_
      rw [harg x]; set u := x + ((n + ((0 : ℕ) : ℤ) - 1 : ℤ) : ℝ) * φ
      have := Int.le_ceil u; have := Int.ceil_lt_add_one u
      have := Int.le_ceil (u + (m : ℝ) * φ); have := Int.ceil_lt_add_one (u + (m : ℝ) * φ)
      push_cast; exact ⟨by linarith, by linarith⟩
  have hsum : (∑ j : Fin m, if X (n + (j : ℤ)) = 0 then (1 : ℝ) else 0) +
      (∑ j : Fin m, if X (n + (j : ℤ)) = 1 then (1 : ℝ) else 0) = (m : ℝ) := by
    rw [← Finset.sum_add_distrib]
    simp [fun j : Fin m ↦ show (if X (n + (j : ℤ)) = 0 then (1 : ℝ) else 0) +
      (if X (n + (j : ℤ)) = 1 then (1 : ℝ) else 0) = 1 by
        rcases fin_two_cases (X (n + (j : ℤ))) with h | h <;> simp [h]]
  rw [show (∑ j : Fin m, if X (n + (j : ℤ)) = 1 then (1 : ℝ) else 0) - (m : ℝ) * (1 - φ) =
      -((∑ j : Fin m, if X (n + (j : ℤ)) = 0 then (1 : ℝ) else 0) - (m : ℝ) * φ) by linarith,
    abs_neg]
  exact hzero_lt

/-- Lower bound on `1`'s in any length-`m` subword of a Sturmian sequence of slope `φ ∈ (0, 1)`. -/
theorem sum_one_subwindow_ge {φ : ℝ} (hφ : φ ∈ Set.Ioo (0 : ℝ) 1) {X : ℤ → Fin 2}
    (hX : IsGeneratedBy φ X) (n : ℤ) (m : ℕ) :
    (m : ℝ) * (1 - φ) - 1 < ∑ j : Fin m, if X (n + (j : ℤ)) = 1 then (1 : ℝ) else 0 :=
  sub_lt_of_abs_sub_lt_left (one_count_subwindow_discrepancy hφ hX n m)

/-- Every Sturmian sequence generated by `φ ∈ (1/2, 1)` avoids `zeroRunBound φ` consecutive `0`'s
and pairs of `1`'s at any distance in `forbiddenDistances φ`. -/
theorem isGeneratedBy_avoids_zeroRun_and_forbiddenDistances {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (1 / 2 : ℝ) 1) {X : ℤ → Fin 2} (hX : IsGeneratedBy φ X) :
    (∀ n : ℤ, ¬ ∀ j : Fin (zeroRunBound φ), X (n + (j : ℤ)) = 0) ∧
      (∀ (n : ℤ) (k : ℕ), k ∈ forbiddenDistances φ → ¬ (X n = 1 ∧ X (n + (k : ℤ)) = 1)) := by
  refine ⟨fun n hall ↦ ?_, fun n k hk ↦ (mem_forbiddenDistances_iff_no_pair_one hφ
      (mem_forbiddenDistances_iff.mp hk).1).mp hk X hX n⟩
  have h1 : 1 / (1 - φ) < (zeroRunBound φ : ℝ) := by
    rw [zeroRunBound_def]; exact_mod_cast Nat.lt_floor_add_one (1 / (1 - φ))
  have hmul : 1 < (zeroRunBound φ : ℝ) * (1 - φ) := (div_lt_iff₀ (by linarith [hφ.2])).mp h1
  have hsum_gt := sum_one_subwindow_ge ⟨by linarith [hφ.1], hφ.2⟩ hX n (zeroRunBound φ)
  have hsum0 : (∑ j : Fin (zeroRunBound φ), if X (n + (j : ℤ)) = 1 then (1 : ℝ) else 0) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by simp [hall j]
  linarith

/-! ### 3. Repaired Characterization on `(5/9, 1)` and Counterexample on `(1/2, 5/9)` -/

private lemma fract_sub_one_eq_zero_of_fract_eq {x φ : ℝ} {n : ℤ}
    (hfr : Int.fract (x + (n : ℝ) * φ) = φ) :
    Int.fract (x + ((n - 1 : ℤ) : ℝ) * φ) = 0 := by
  have h := Int.fract_add_floor (x + (n : ℝ) * φ)
  rw [show x + ((n - 1 : ℤ) : ℝ) * φ = (⌊x + (n : ℝ) * φ⌋ : ℤ) by push_cast; linarith,
    Int.fract_intCast]

private lemma eq_of_fract_eq_fract_irrational {φ x : ℝ} (hφ_irr : Irrational φ)
    {n₁ n₂ : ℤ} (h : Int.fract (x + (n₁ : ℝ) * φ) = Int.fract (x + (n₂ : ℝ) * φ)) :
    n₁ = n₂ := by
  by_contra hne
  have hsub : ((n₁ : ℝ) - (n₂ : ℝ)) * φ =
      ((⌊x + (n₁ : ℝ) * φ⌋ - ⌊x + (n₂ : ℝ) * φ⌋ : ℤ) : ℝ) := by
    have := Int.fract_add_floor (x + (n₁ : ℝ) * φ)
    have := Int.fract_add_floor (x + (n₂ : ℝ) * φ); push_cast; linarith
  refine hφ_irr ⟨(⌊x + (n₁ : ℝ) * φ⌋ - ⌊x + (n₂ : ℝ) * φ⌋ : ℤ) / (n₁ - n₂ : ℤ), ?_⟩
  push_cast at hsub ⊢
  rw [div_eq_iff (by exact_mod_cast sub_ne_zero.mpr hne), mul_comm φ _, hsub.symm]

private lemma zeroRunBound_le_of_mul_gt {φ : ℝ} {N : ℕ} (hφ : 0 < 1 - φ)
    (hN : 1 < (N : ℝ) * (1 - φ)) : zeroRunBound φ ≤ N := by
  have hM : ((zeroRunBound φ - 1 : ℕ) : ℝ) * (1 - φ) ≤ 1 := by
    rw [zeroRunBound_def, Nat.add_sub_cancel]
    exact (le_div_iff₀ hφ).mp (Nat.floor_le (by positivity))
  have hnat : zeroRunBound φ - 1 < N := by
    exact_mod_cast lt_of_mul_lt_mul_right (hM.trans_lt hN) hφ.le
  omega

private lemma exists_three_mul_mem_forbiddenDistances {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (1 / 2 : ℝ) 1) (hφ_irr : Irrational φ) :
    ∃ k : ℕ, 0 < k ∧ 3 * k ∈ forbiddenDistances φ := by
  have hlen : 0 < 2 * φ - 1 := by linarith [hφ.1]
  have h1φ : 0 < 1 - φ := by linarith [hφ.2]
  let N : ℕ := ⌊1 / (2 * φ - 1)⌋₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_gt : 1 / (2 * φ - 1) < (N : ℝ) := by
    exact_mod_cast Nat.lt_floor_add_one (1 / (2 * φ - 1))
  have hinvN : 1 / (N : ℝ) < 2 * φ - 1 := (div_lt_comm₀ hlen (Nat.cast_pos.mpr hN_pos)).mp hN_gt
  let bucket : Fin (N + 1) → Fin N := fun idx ↦
    ⟨⌊(N : ℝ) * Int.fract ((idx : ℝ) * (3 * φ))⌋₊, by
      have h0 : 0 ≤ (N : ℝ) * Int.fract ((idx : ℝ) * (3 * φ)) :=
        mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _)
      have hlt : (N : ℝ) * Int.fract ((idx : ℝ) * (3 * φ)) < (N : ℝ) := by
        simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one ((idx : ℝ) * (3 * φ)))
          (Nat.cast_pos.mpr hN_pos)
      exact (Nat.floor_lt h0).mpr hlt⟩
  obtain ⟨i, _, j, _, hne, hbeq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := (Finset.univ : Finset (Fin (N + 1)))) (t := (Finset.univ : Finset (Fin N)))
    (by simp) (fun idx _ ↦ Finset.mem_univ (bucket idx))
  wlog hij : (i : ℕ) < (j : ℕ) generalizing i j
  · exact this j (Finset.mem_univ _) i (Finset.mem_univ _) hne.symm hbeq.symm
      (lt_of_le_of_ne (not_lt.mp hij) fun heq ↦ hne (Fin.ext heq.symm))
  let k : ℕ := (j : ℕ) - (i : ℕ)
  have hk_pos : 0 < k := Nat.sub_pos_of_lt hij
  let fi : ℝ := Int.fract (((i : ℕ) : ℝ) * (3 * φ))
  let fj : ℝ := Int.fract (((j : ℕ) : ℝ) * (3 * φ))
  have hb_eq : ⌊(N : ℝ) * fi⌋₊ = ⌊(N : ℝ) * fj⌋₊ := congrArg Fin.val hbeq
  have hdiff_abs : |fj - fi| < 1 / (N : ℝ) := by
    have hlo_i : (⌊(N : ℝ) * fi⌋₊ : ℝ) ≤ (N : ℝ) * fi :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))
    have hhi_i : (N : ℝ) * fi < (⌊(N : ℝ) * fi⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hlo_j : (⌊(N : ℝ) * fj⌋₊ : ℝ) ≤ (N : ℝ) * fj :=
      Nat.floor_le (mul_nonneg (Nat.cast_nonneg _) (Int.fract_nonneg _))
    have hhi_j : (N : ℝ) * fj < (⌊(N : ℝ) * fj⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    rw [← hb_eq] at hlo_j hhi_j
    have hN_mul : (N : ℝ) * |fj - fi| < 1 := by
      rw [← abs_of_pos (Nat.cast_pos.mpr hN_pos : (0 : ℝ) < N), ← abs_mul, mul_sub]
      rw [abs_sub_lt_iff]; exact ⟨by linarith, by linarith⟩
    rwa [lt_div_iff₀ (Nat.cast_pos.mpr hN_pos), mul_comm]
  have hdiff_ne : fj - fi ≠ 0 := fun h0 ↦ by
    have heq : fi = fj := (sub_eq_zero.mp h0).symm
    have hmul := eq_of_fract_eq_fract_irrational hφ_irr (x := 0)
      (n₁ := 3 * ((i : ℕ) : ℤ)) (n₂ := 3 * ((j : ℕ) : ℤ)) (by
        simpa [fi, fj, mul_assoc, mul_left_comm] using heq)
    omega
  let mi : ℤ := ⌊((i : ℕ) : ℝ) * (3 * φ)⌋
  let mj : ℤ := ⌊((j : ℕ) : ℝ) * (3 * φ)⌋
  have hfl_i := Int.fract_add_floor (((i : ℕ) : ℝ) * (3 * φ))
  have hfl_j := Int.fract_add_floor (((j : ℕ) : ℝ) * (3 * φ))
  have hk_eq : (k : ℝ) * (3 * φ) = ((mj - mi : ℤ) : ℝ) + (fj - fi) := by
    have hki : (k : ℝ) = ((j : ℕ) : ℝ) - ((i : ℕ) : ℝ) := by
      dsimp [k]; rw [Nat.cast_sub hij.le]
    dsimp [fi, fj, mi, mj]; rw [hki]; push_cast; linarith
  rcases lt_or_gt_of_ne hdiff_ne with hneg | hpos
  · let γ : ℝ := fi - fj
    have hγ0 : 0 < γ := by dsimp [γ]; linarith
    have hγ_lt : γ < 2 * φ - 1 := by
      have habs : γ < 1 / (N : ℝ) := by
        simpa [γ, abs_of_neg hneg] using hdiff_abs
      linarith
    let m : ℕ := ⌈(1 - φ) / γ⌉₊
    have hm_pos : 0 < m := Nat.one_le_ceil_iff.mpr (div_pos h1φ hγ0)
    have hm_lo : 1 - φ ≤ (m : ℝ) * γ := (div_le_iff₀ hγ0).mp (Nat.le_ceil _)
    have hm_hi : (m : ℝ) * γ < φ := by
      have hsub : ((m - 1 : ℕ) : ℝ) < (1 - φ) / γ :=
        Nat.lt_ceil.mp (Nat.sub_lt hm_pos Nat.one_pos)
      have hsub' : ((m - 1 : ℕ) : ℝ) * γ < 1 - φ := (lt_div_iff₀ hγ0).mp hsub
      rw [Nat.cast_sub hm_pos, Nat.cast_one] at hsub'; linarith
    refine ⟨m * k, Nat.mul_pos hm_pos hk_pos, ?_⟩
    rw [mem_forbiddenDistances_iff]
    refine ⟨Nat.mul_pos (by decide) (Nat.mul_pos hm_pos hk_pos), ?_⟩
    have hfr : Int.fract (((3 * (m * k) : ℕ) : ℝ) * φ) = 1 - (m : ℝ) * γ := by
      refine Int.fract_eq_iff.mpr ⟨by linarith [hφ.2], by linarith,
        ⟨(m : ℤ) * (mj - mi) - 1, ?_⟩⟩
      have hmul : (((3 * (m * k) : ℕ) : ℝ) * φ) = (m : ℝ) * ((k : ℝ) * (3 * φ)) := by
        push_cast; ring
      rw [hmul, hk_eq]; dsimp [γ]; push_cast; ring
    rw [hfr]; exact ⟨by linarith, by linarith⟩
  · let δ : ℝ := fj - fi
    have hδ0 : 0 < δ := hpos
    have hδ_lt : δ < 2 * φ - 1 := by
      have habs : δ < 1 / (N : ℝ) := by
        simpa [δ, abs_of_pos hpos] using hdiff_abs
      linarith
    let m : ℕ := ⌈(1 - φ) / δ⌉₊
    have hm_pos : 0 < m := Nat.one_le_ceil_iff.mpr (div_pos h1φ hδ0)
    have hm_lo : 1 - φ ≤ (m : ℝ) * δ := (div_le_iff₀ hδ0).mp (Nat.le_ceil _)
    have hm_hi : (m : ℝ) * δ < φ := by
      have hsub : ((m - 1 : ℕ) : ℝ) < (1 - φ) / δ :=
        Nat.lt_ceil.mp (Nat.sub_lt hm_pos Nat.one_pos)
      have hsub' : ((m - 1 : ℕ) : ℝ) * δ < 1 - φ := (lt_div_iff₀ hδ0).mp hsub
      rw [Nat.cast_sub hm_pos, Nat.cast_one] at hsub'; linarith
    refine ⟨m * k, Nat.mul_pos hm_pos hk_pos, ?_⟩
    rw [mem_forbiddenDistances_iff]
    refine ⟨Nat.mul_pos (by decide) (Nat.mul_pos hm_pos hk_pos), ?_⟩
    have hfr : Int.fract (((3 * (m * k) : ℕ) : ℝ) * φ) = (m : ℝ) * δ := by
      refine Int.fract_eq_iff.mpr ⟨by linarith, by linarith [hφ.2],
        ⟨(m : ℤ) * (mj - mi), ?_⟩⟩
      have hmul : (((3 * (m * k) : ℕ) : ℝ) * φ) = (m : ℝ) * ((k : ℝ) * (3 * φ)) := by
        push_cast; ring
      rw [hmul, hk_eq]; dsimp [δ]; push_cast; ring
    rw [hfr]; exact ⟨hm_lo, hm_hi.le⟩

/-- For irrational `φ ∈ (5/9, 1)`, a binary sequence `X` is a Sturmian sequence generated by `φ`
iff it avoids `zeroRunBound φ` consecutive `0`'s and pairs of `1`'s separated by any distance in
`forbiddenDistances φ`. -/
theorem isGeneratedBy_iff_avoids_zeroRun_and_forbiddenDistances {φ : ℝ}
    (hφ : φ ∈ Set.Ioo (5 / 9 : ℝ) 1) (hφ_irr : Irrational φ) (X : ℤ → Fin 2) :
    IsGeneratedBy φ X ↔
      (∀ n : ℤ, ¬ ∀ j : Fin (zeroRunBound φ), X (n + (j : ℤ)) = 0) ∧
        (∀ (n : ℤ) (k : ℕ), k ∈ forbiddenDistances φ → ¬ (X n = 1 ∧ X (n + (k : ℤ)) = 1)) := by
  have hφ12 : φ ∈ Set.Ioo (1 / 2 : ℝ) 1 := ⟨by linarith [hφ.1], hφ.2⟩
  have hφ01 : φ ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hφ.1], hφ.2⟩
  refine ⟨isGeneratedBy_avoids_zeroRun_and_forbiddenDistances hφ12, ?_⟩
  rintro ⟨h0, h1⟩; let S : Set ℤ := {n : ℤ | X n = 1}
  obtain ⟨n₀, hn₀⟩ : S.Nonempty := by
    have hnot := h0 0; push Not at hnot; rcases hnot with ⟨j, hj⟩
    exact ⟨0 + (j : ℤ), (fin_two_cases (X (0 + (j : ℤ)))).elim (fun hz ↦ absurd hz hj) id⟩
  let t : ℤ → ℝ := fun n ↦
    let f := Int.fract ((n - n₀ : ℤ) * φ); if f < 1 / 2 then f else f - 1
  have ht_sub_int (n : ℤ) : ∃ m : ℤ, t n = ((n - n₀ : ℤ) : ℝ) * φ - m := by
    dsimp only [t]; have hf := Int.fract_add_floor (((n - n₀ : ℤ) : ℝ) * φ); split_ifs
    · exact ⟨⌊((n - n₀ : ℤ) : ℝ) * φ⌋, by linarith⟩
    · exact ⟨⌊((n - n₀ : ℤ) : ℝ) * φ⌋ + 1, by push_cast at hf ⊢; linarith⟩
  have h1φ_pos : 0 < 1 - φ := by linarith [hφ.2]
  have h_not_forb {a b : ℤ} (ha : a ∈ S) (hb : b ∈ S) (hab : a < b) :
      let k := (b - a).toNat
      Int.fract ((k : ℝ) * φ) < 1 - φ ∨ φ < Int.fract ((k : ℝ) * φ) := by
    intro k; have hXb : X b = 1 := hb
    have hb' : X (a + (k : ℤ)) = 1 := by simpa [show a + (k : ℤ) = b by omega] using hXb
    have := (not_and.mp (mt mem_forbiddenDistances_iff.mpr fun hm ↦ h1 a k hm ⟨ha, hb'⟩)) (by omega)
    rwa [Set.mem_Icc, not_and_or, not_le, not_le] at this
  have ht_bound : ∀ n ∈ S, t n ∈ Set.Ioo (-(1 - φ)) (1 - φ) := fun n hn ↦ by
    have h_if (f : ℝ) (hf0 : 0 ≤ f) (hf1 : f < 1) (hfc : f < 1 - φ ∨ φ < f) :
        (if f < 1 / 2 then f else f - 1) ∈ Set.Ioo (-(1 - φ)) (1 - φ) := by
      rcases hfc with hlt | hgt
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hφ.1]) h]; exact ⟨by linarith, hlt⟩
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (by linarith [hφ.1])]
        exact ⟨by linarith, by linarith⟩
    dsimp only [t]; refine h_if _ (Int.fract_nonneg _) (Int.fract_lt_one _) ?_
    rcases lt_trichotomy n n₀ with hlt | rfl | hgt
    · let k : ℕ := (n₀ - n).toNat
      have hk_c : (k : ℝ) = ((n₀ - n : ℤ) : ℝ) := by exact_mod_cast (by omega : (k : ℤ) = n₀ - n)
      have hpos_fr : Int.fract ((k : ℝ) * φ) ≠ 0 := fun hfr0 ↦ by
        have := eq_of_fract_eq_fract_irrational hφ_irr (x := 0) (n₁ := (k : ℤ)) (n₂ := 0)
          (by simpa using hfr0); omega
      rw [show ((n - n₀ : ℤ) : ℝ) * φ = -((k : ℝ) * φ) by rw [hk_c]; push_cast; ring,
        Int.fract_neg hpos_fr]
      rcases h_not_forb hn hn₀ hlt with _ | _ <;> [exact Or.inr (by linarith);
        exact Or.inl (by linarith)]
    · simp [h1φ_pos]
    · let k : ℕ := (n - n₀).toNat
      have hk_c : (k : ℝ) = ((n - n₀ : ℤ) : ℝ) := by exact_mod_cast (by omega : (k : ℤ) = n - n₀)
      rw [show ((n - n₀ : ℤ) : ℝ) * φ = (k : ℝ) * φ by rw [← hk_c]]; exact h_not_forb hn₀ hn hgt
  have ht_diff : ∀ n₁ ∈ S, ∀ n₂ ∈ S, |t n₁ - t n₂| < 1 - φ := by
    have h1f : (1 : ℕ) ∈ forbiddenDistances φ := by
      rw [mem_forbiddenDistances_iff, Nat.cast_one, one_mul, fract_eq_self hφ01.1.le hφ01.2]
      exact ⟨one_pos, by linarith [hφ.1], le_rfl⟩
    intro n₁ hn₁ n₂ hn₂; wlog hle : n₁ ≤ n₂ generalizing n₁ n₂
    · rw [abs_sub_comm]; exact this n₂ hn₂ n₁ hn₁ (le_of_not_ge hle)
    by_cases h23 : 2 / 3 < φ
    · rcases eq_or_lt_of_le hle with rfl | hlt; · simpa using h1φ_pos
      let k : ℕ := (n₂ - n₁).toNat; have hk_cases := h_not_forb hn₁ hn₂ hlt
      obtain ⟨m₁, hm₁⟩ := ht_sub_int n₁; obtain ⟨m₂, hm₂⟩ := ht_sub_int n₂
      have hb₁ := ht_bound n₁ hn₁; have hb₂ := ht_bound n₂ hn₂
      have hk_c : (k : ℝ) = ((n₂ - n₁ : ℤ) : ℝ) := by
        exact_mod_cast (by omega : (k : ℤ) = n₂ - n₁)
      have hdiff_eq : t n₂ - t n₁ = (k : ℝ) * φ - (m₂ : ℝ) + (m₁ : ℝ) := by
        rw [hm₁, hm₂, hk_c]; push_cast; ring
      have hsmall : |t n₂ - t n₁| < φ :=
        abs_sub_lt_iff.mpr ⟨by linarith [hb₁.1, hb₂.2, h23], by linarith [hb₁.2, hb₂.1, h23]⟩
      rw [abs_sub_lt_iff] at hsmall ⊢
      by_cases hnn : 0 ≤ t n₂ - t n₁
      · have hfr : Int.fract ((k : ℝ) * φ) = t n₂ - t n₁ := Int.fract_eq_iff.mpr
          ⟨hnn, by linarith [hsmall.1, hφ.2], ⟨m₂ - m₁, by push_cast; linarith [hdiff_eq]⟩⟩
        rcases hk_cases with _ | _ <;> [exact ⟨by linarith, by linarith⟩; (exfalso; linarith)]
      · have hfr : Int.fract ((k : ℝ) * φ) = 1 + (t n₂ - t n₁) := Int.fract_eq_iff.mpr
          ⟨by linarith [hsmall.2, hφ.2], by linarith [not_le.mp hnn],
            ⟨m₂ - m₁ - 1, by push_cast; linarith [hdiff_eq]⟩⟩
        rcases hk_cases with _ | _ <;> [(exfalso; linarith); exact ⟨by linarith, by linarith⟩]
    · push Not at h23
      have hφ_lt23 : φ < 2 / 3 := lt_of_le_of_ne h23 fun heq ↦
        hφ_irr ⟨(2 / 3 : ℚ), by simpa using heq.symm⟩
      have hz3 : zeroRunBound φ ≤ 3 := by
        rw [zeroRunBound_def]
        have hle2 : ⌊1 / (1 - φ)⌋₊ ≤ 2 := by
          by_contra hgt; push Not at hgt
          have h3 : (3 : ℝ) ≤ (⌊1 / (1 - φ)⌋₊ : ℝ) := by exact_mod_cast hgt
          have hmul := (le_div_iff₀ h1φ_pos).mp
            (h3.trans (Nat.floor_le (div_nonneg zero_le_one h1φ_pos.le)))
          linarith
        omega
      have hstep_from {u : ℤ} (hu : u ∈ S) :
          u + 2 ∈ S ∨ (u + 3 ∈ S ∧ u + 2 ∉ S) := by
        by_cases hu2 : u + 2 ∈ S
        · exact Or.inl hu2
        · refine Or.inr ⟨?_, hu2⟩
          have hx1 : X (u + 1) = 0 := (fin_two_cases (X (u + 1))).elim id fun h' ↦
            False.elim (h1 u 1 h1f ⟨hu, h'⟩)
          have hx2 : X (u + 2) = 0 := (fin_two_cases (X (u + 2))).elim id fun h' ↦
            False.elim (hu2 h')
          exact (fin_two_cases (X (u + 3))).elim (fun hx3 ↦ False.elim (by
            apply h0 (u + 1); intro j
            have hj_lt : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2 := by
              have := j.isLt; omega
            rcases hj_lt with hj0 | hj1 | hj2
            · simp [hj0, hx1]
            · simp [hj1, show u + 1 + 1 = u + 2 by ring, hx2]
            · simp [hj2, show u + 1 + 2 = u + 3 by ring, hx3])) id
      have hprev_from {v : ℤ} (hv : v ∈ S) :
          v - 2 ∈ S ∨ (v - 3 ∈ S ∧ v - 2 ∉ S) := by
        by_cases hv2 : v - 2 ∈ S
        · exact Or.inl hv2
        · refine Or.inr ⟨?_, hv2⟩
          have hv' : X v = 1 := hv
          have hx1 : X (v - 1) = 0 := (fin_two_cases (X (v - 1))).elim id fun h' ↦
            False.elim (h1 (v - 1) 1 h1f ⟨h', by simpa using hv'⟩)
          have hx2 : X (v - 2) = 0 := (fin_two_cases (X (v - 2))).elim id fun h' ↦
            False.elim (hv2 h')
          exact (fin_two_cases (X (v - 3))).elim (fun hx3 ↦ False.elim (by
            apply h0 (v - 3); intro j
            have hj_lt : (j : ℕ) = 0 ∨ (j : ℕ) = 1 ∨ (j : ℕ) = 2 := by
              have := j.isLt; omega
            rcases hj_lt with hj0 | hj1 | hj2
            · simp [hj0, hx3]
            · simp [hj1, show v - 3 + 1 = v - 2 by ring, hx2]
            · simp [hj2, show v - 3 + 2 = v - 1 by ring, hx1])) id
      have hstep2 {u : ℤ} (hu : u ∈ S) (hu2 : u + 2 ∈ S) :
          t (u + 2) - t u = 2 * φ - 1 := by
        have hba := ht_bound u hu; have hbb := ht_bound (u + 2) hu2
        obtain ⟨m₁, hm₁⟩ := ht_sub_int u; obtain ⟨m₂, hm₂⟩ := ht_sub_int (u + 2)
        have heq : ((m₂ - m₁ : ℤ) : ℝ) = 2 * φ - (t (u + 2) - t u) := by
          rw [hm₁, hm₂]; push_cast; ring
        have hlo : (0 : ℝ) < ((m₂ - m₁ : ℤ) : ℝ) := by linarith [hba.1, hbb.2, hφ.1]
        have hhi : ((m₂ - m₁ : ℤ) : ℝ) < 2 := by linarith [hba.2, hbb.1, hφ.2]
        have h1z : (0 : ℤ) < m₂ - m₁ := by exact_mod_cast hlo
        have h2z : m₂ - m₁ < 2 := by exact_mod_cast hhi
        have hm12 : m₂ - m₁ = 1 := by omega
        rw [hm12, Int.cast_one] at heq; linarith
      have hstep3_cases {u : ℤ} (hu : u ∈ S) (hu3 : u + 3 ∈ S) :
          t (u + 3) - t u = 3 * φ - 2 ∨ (φ ≤ 3 / 5 ∧ t (u + 3) - t u = 3 * φ - 1) := by
        have hba := ht_bound u hu; have hbb := ht_bound (u + 3) hu3
        obtain ⟨m₁, hm₁⟩ := ht_sub_int u; obtain ⟨m₂, hm₂⟩ := ht_sub_int (u + 3)
        have heq : ((m₂ - m₁ : ℤ) : ℝ) = 3 * φ - (t (u + 3) - t u) := by
          rw [hm₁, hm₂]; push_cast; ring
        have hlo : (0 : ℝ) < ((m₂ - m₁ : ℤ) : ℝ) := by linarith [hba.1, hbb.2, hφ.1]
        have hhi : ((m₂ - m₁ : ℤ) : ℝ) < 3 := by linarith [hba.2, hbb.1, hφ.2]
        have h0z : (0 : ℤ) < m₂ - m₁ := by exact_mod_cast hlo
        have h3z : m₂ - m₁ < 3 := by exact_mod_cast hhi
        have hcases : m₂ - m₁ = 1 ∨ m₂ - m₁ = 2 := by omega
        rcases hcases with hm1 | hm2
        · have h53 : φ ≤ 3 / 5 := by
            rw [hm1, Int.cast_one] at heq; linarith [hba.1, hbb.2]
          exact Or.inr ⟨h53, by rw [hm1, Int.cast_one] at heq; linarith⟩
        · exact Or.inl (by rw [hm2, Int.cast_ofNat] at heq; linarith)
      have hno_33_59 {m : ℤ} (h47 : φ ≤ 4 / 7) (hm : m ∈ S) (hm2 : m + 2 ∉ S)
          (hm3 : m + 3 ∈ S) (hm5 : m + 5 ∉ S) (hm6 : m + 6 ∈ S) : False := by
        have h8f : 8 ∈ forbiddenDistances φ := by
          rw [mem_forbiddenDistances_iff]
          have hfr8 : Int.fract ((8 : ℝ) * φ) = 8 * φ - 4 := Int.fract_eq_iff.mpr
            ⟨by linarith [hφ.1], by linarith, ⟨4, by ring⟩⟩
          exact ⟨by norm_num, hfr8 ▸ ⟨by linarith [hφ.1], by linarith⟩⟩
        have hstep_seq : ∀ n : ℕ,
            m + 3 * (n : ℤ) ∈ S ∧ m + 3 * (n : ℤ) + 2 ∉ S ∧
              m + 3 * ((n + 1 : ℕ) : ℤ) ∈ S ∧ m + 3 * ((n + 1 : ℕ) : ℤ) + 2 ∉ S := by
          intro n; induction n with
          | zero =>
            refine ⟨by simpa using hm, by simpa using hm2,
              by simpa using hm3, fun h5 ↦ hm5 (by simpa [show m + 3 + 2 = m + 5 by ring] using h5)⟩
          | succ n ih =>
            refine ⟨ih.2.2.1, ih.2.2.2, ?_, ?_⟩
            · rcases hstep_from ih.2.2.1 with h2' | ⟨h3', -⟩
              · exact False.elim (ih.2.2.2 h2')
              · simpa [Nat.cast_add, mul_add, add_assoc] using h3'
            · intro hbad5
              have hbad' : m + 3 * (n : ℤ) + 8 ∈ S := by
                have heq8 : m + 3 * (n : ℤ) + 8 = m + 3 * ((n + 1 + 1 : ℕ) : ℤ) + 2 := by
                  push_cast; ring
                rwa [heq8]
              have h0x : X (m + 3 * (n : ℤ)) = 1 := ih.1
              have h8x : X (m + 3 * (n : ℤ) + 8) = 1 := hbad'
              exact h1 (m + 3 * (n : ℤ)) 8 h8f ⟨h0x, h8x⟩
        obtain ⟨k3, hk3_pos, hk3f⟩ := exists_three_mul_mem_forbiddenDistances hφ12 hφ_irr
        have hk_mem : m + 3 * (k3 : ℤ) ∈ S := (hstep_seq k3).1
        have hmx : X m = 1 := hm
        have hkx : X (m + ((3 * k3 : ℕ) : ℤ)) = 1 := by
          have hk' : X (m + 3 * (k3 : ℤ)) = 1 := hk_mem
          rwa [show m + ((3 * k3 : ℕ) : ℤ) = m + 3 * (k3 : ℤ) by push_cast; ring]
        exact h1 m (3 * k3) hk3f ⟨hmx, hkx⟩
      have h3_neighbors {u : ℤ} (h35 : φ ≤ 3 / 5) (hu : u ∈ S) (hu2 : u + 2 ∉ S)
          (hu3 : u + 3 ∈ S) : u - 2 ∈ S ∧ u + 5 ∈ S := by
        refine ⟨?_, ?_⟩
        · by_contra hu_m2
          rcases hprev_from hu with hm2 | ⟨hu_m3, -⟩
          · exact hu_m2 hm2
          · by_cases h47 : φ ≤ 4 / 7
            · have hux : X u = 1 := hu
              have hu_m1 : u - 1 ∉ S := fun hu1 ↦
                h1 (u - 1) 1 h1f ⟨hu1, by simpa [show u - 1 + 1 = u by ring] using hux⟩
              exact hno_33_59 h47 hu_m3
                (by simpa [show u - 3 + 2 = u - 1 by ring] using hu_m1)
                (by simpa [show u - 3 + 3 = u by ring] using hu)
                (by simpa [show u - 3 + 5 = u + 2 by ring] using hu2)
                (by simpa [show u - 3 + 6 = u + 3 by ring] using hu3)
            · push Not at h47
              have h6f : 6 ∈ forbiddenDistances φ := by
                rw [mem_forbiddenDistances_iff]
                have hfr6 : Int.fract ((6 : ℝ) * φ) = 6 * φ - 3 := Int.fract_eq_iff.mpr
                  ⟨by linarith [hφ.1], by linarith, ⟨3, by ring⟩⟩
                exact ⟨by norm_num, hfr6 ▸ ⟨by linarith [h47], by linarith [h35]⟩⟩
              have hu3x : X (u + 3) = 1 := hu3
              exact h1 (u - 3) 6 h6f
                ⟨hu_m3, by simpa [show u - 3 + 6 = u + 3 by ring] using hu3x⟩
        · by_contra hu5
          rcases hstep_from hu3 with h32 | ⟨h33, -⟩
          · exact hu5 (by simpa [show u + 3 + 2 = u + 5 by ring] using h32)
          · have hu6 : u + 6 ∈ S := by simpa [show u + 3 + 3 = u + 6 by ring] using h33
            by_cases h47 : φ ≤ 4 / 7
            · exact hno_33_59 h47 hu hu2 hu3 hu5 hu6
            · push Not at h47
              have h6f : 6 ∈ forbiddenDistances φ := by
                rw [mem_forbiddenDistances_iff]
                have hfr6 : Int.fract ((6 : ℝ) * φ) = 6 * φ - 3 := Int.fract_eq_iff.mpr
                  ⟨by linarith [hφ.1], by linarith, ⟨3, by ring⟩⟩
                exact ⟨by norm_num, hfr6 ▸ ⟨by linarith [h47], by linarith [h35]⟩⟩
              exact h1 u 6 h6f ⟨hu, hu6⟩
      have hstep3 {u : ℤ} (hu : u ∈ S) (hu2 : u + 2 ∉ S) (hu3 : u + 3 ∈ S) :
          t (u + 3) - t u = 3 * φ - 2 := by
        rcases hstep3_cases hu hu3 with h_ok | ⟨h35, h_alt⟩
        · exact h_ok
        · exfalso
          obtain ⟨hm2, hp5⟩ := h3_neighbors h35 hu hu2 hu3
          have h2a : t u - t (u - 2) = 2 * φ - 1 := by
            simpa using hstep2 hm2 (by simpa [show u - 2 + 2 = u by ring] using hu)
          have h2b : t (u + 5) - t (u + 3) = 2 * φ - 1 := by
            simpa [show u + 3 + 2 = u + 5 by ring] using
              hstep2 hu3 (by simpa [show u + 3 + 2 = u + 5 by ring] using hp5)
          have hlo := (ht_bound (u - 2) hm2).1
          have hhi := (ht_bound (u + 5) hp5).2
          linarith [hφ.1, hlo, hhi, h2a, h2b, h_alt]
      by_contra hbad; push Not at hbad
      have hbase : ∃ a b : ℤ, a ∈ S ∧ b ∈ S ∧ a < b ∧ 1 - φ ≤ |t a - t b| :=
        ⟨n₁, n₂, hn₁, hn₂, lt_of_le_of_ne hle
          fun heq ↦ by rw [heq, sub_self, abs_zero] at hbad; linarith, hbad⟩
      have hmin : ∃ d : ℕ, 0 < d ∧ ∃ a b : ℤ, a ∈ S ∧ b ∈ S ∧ b - a = (d : ℤ) ∧
          1 - φ ≤ |t a - t b| ∧ ∀ d' < d, ∀ a' b' : ℤ,
            a' ∈ S → b' ∈ S → b' - a' = (d' : ℤ) → |t a' - t b'| < 1 - φ := by
        let P : ℕ → Prop := fun d ↦
          0 < d ∧ ∃ a b : ℤ, a ∈ S ∧ b ∈ S ∧ b - a = (d : ℤ) ∧ 1 - φ ≤ |t a - t b|
        have hex : ∃ d : ℕ, P d := by
          rcases hbase with ⟨a, b, ha, hb, hab, hge⟩
          exact ⟨(b - a).toNat, by omega, a, b, ha, hb, by omega, hge⟩
        classical
        let d := Nat.find hex
        have hd := Nat.find_spec hex
        rcases hd with ⟨hd0, a, b, ha, hb, hba, hge⟩
        refine ⟨d, hd0, a, b, ha, hb, hba, hge, fun d' hd' a' b' ha' hb' hba' ↦ ?_⟩
        by_cases hd'0 : d' = 0
        · subst hd'0; have : a' = b' := by omega
          subst this; simpa using h1φ_pos
        · have hnot := Nat.find_min hex hd'
          by_contra hge'
          exact hnot ⟨Nat.pos_of_ne_zero hd'0, a', b', ha', hb', hba', not_lt.mp hge'⟩
      rcases hmin with ⟨d, hd0, a, b, ha, hb, hba, hge, hmin_prop⟩
      have hlt_prev {a' b' : ℤ} (ha' : a' ∈ S) (hb' : b' ∈ S) (hle' : a' ≤ b')
          (hlt_diff : b' - a' < (d : ℤ)) : |t a' - t b'| < 1 - φ := by
        rcases eq_or_lt_of_le hle' with rfl | hlt'
        · simpa using h1φ_pos
        · exact hmin_prop (b' - a').toNat (by omega) a' b' ha' hb' (by omega)
      have hstep_b_exact :
          (b - 2 ∈ S ∧ t b - t (b - 2) = 2 * φ - 1) ∨
            (b - 3 ∈ S ∧ b - 2 ∉ S ∧ t b - t (b - 3) = 3 * φ - 2) := by
        rcases hprev_from hb with hb2 | ⟨hb3, hb2⟩
        · exact Or.inl ⟨hb2, by
            simpa using hstep2 hb2 (by simpa [show b - 2 + 2 = b by ring] using hb)⟩
        · have hbx : X b = 1 := hb
          have hb1 : b - 3 + 2 ∉ S := fun hb1' ↦ by
            have hb1x : X (b - 3 + 2) = 1 := hb1'
            rw [show b - 3 + 2 = b - 1 by ring] at hb1x
            exact h1 (b - 1) 1 h1f ⟨hb1x, by simpa using hbx⟩
          have h3x : t (b - 3 + 3) - t (b - 3) = 3 * φ - 2 :=
            hstep3 hb3 hb1 (by simpa [show b - 3 + 3 = b by ring] using hb)
          exact Or.inr ⟨hb3, hb2, by simpa [show b - 3 + 3 = b by ring] using h3x⟩
      have hba_ne1 : b - a ≠ 1 := fun hba1 ↦ by
        have hbx : X b = 1 := hb
        exact h1 a 1 h1f ⟨ha, by simpa [show a + 1 = b by omega] using hbx⟩
      have hba_ne2 : b - a ≠ 2 := fun hba2 ↦ by
        have hba_eq : a = b - 2 := by omega
        rcases hstep_b_exact with ⟨_, ht2⟩ | ⟨_, hb2, _⟩
        · have : |t a - t b| = 2 * φ - 1 := by
            rw [hba_eq, abs_sub_comm, ht2, abs_of_pos (by linarith [hφ.1])]
          linarith [hφ_lt23, hge]
        · exact hb2 (hba_eq ▸ ha)
      have hba_ne3 : b - a ≠ 3 := fun hba3 ↦ by
        have hba_eq : a = b - 3 := by omega
        rcases hstep_b_exact with ⟨hb2, _⟩ | ⟨_, _, ht3⟩
        · have hb2x : X (b - 2) = 1 := hb2
          exact h1 a 1 h1f ⟨ha, by simpa [show a + 1 = b - 2 by omega] using hb2x⟩
        · have : |t a - t b| = 2 - 3 * φ := by
            rw [hba_eq, abs_sub_comm, ht3, abs_of_nonpos (by linarith [h23])]; ring
          linarith [hφ.1, hge]
      have hsmall : |t b - t a| < φ := by
        rcases hstep_b_exact with ⟨hb2, ht2⟩ | ⟨hb3, hb2, ht3⟩
        · have hc2 := hlt_prev ha hb2 (by omega) (by omega)
          rw [abs_sub_lt_iff] at hc2
          rw [abs_sub_lt_iff]; exact ⟨by linarith [hc2.1, h23, ht2], by linarith [hc2.2, hφ.1, ht2]⟩
        · have hc3 := hlt_prev ha hb3 (by omega) (by omega)
          rw [abs_sub_lt_iff] at hc3
          have hup : t b - t a < φ := by linarith [hc3.1, h23, ht3]
          by_cases h35 : 3 / 5 < φ
          · rw [abs_sub_lt_iff]; exact ⟨hup, by linarith [hc3.2, h35, ht3]⟩
          · push Not at h35
            have hbx : X b = 1 := hb
            have hb1 : b - 3 + 2 ∉ S := fun hb1' ↦ by
              have hb1x : X (b - 3 + 2) = 1 := hb1'
              rw [show b - 3 + 2 = b - 1 by ring] at hb1x
              exact h1 (b - 1) 1 h1f ⟨hb1x, by simpa using hbx⟩
            have hb5 : b - 5 ∈ S := by
              simpa [show b - 3 - 2 = b - 5 by ring] using
                (h3_neighbors h35 hb3 hb1 (by simpa [show b - 3 + 3 = b by ring] using hb)).1
            have ht53 : t (b - 3) - t (b - 5) = 2 * φ - 1 := by
              simpa [show b - 5 + 2 = b - 3 by ring] using
                hstep2 hb5 (by simpa [show b - 5 + 2 = b - 3 by ring] using hb3)
            have ha_le5 : a ≤ b - 5 := by
              by_contra hlt5
              have hb3x : X (b - 3) = 1 := hb3
              have ha4 : a ≠ b - 4 := fun h4 ↦ h1 (b - 4) 1 h1f ⟨h4 ▸ ha,
                by simpa [show b - 4 + 1 = b - 3 by ring] using hb3x⟩
              have ha2 : a ≠ b - 2 := fun h2 ↦ hb2 (h2 ▸ ha)
              omega
            by_cases h47 : 4 / 7 < φ
            · have hc5 := hlt_prev ha hb5 ha_le5 (by omega)
              rw [abs_sub_lt_iff] at hc5
              rw [abs_sub_lt_iff]; exact ⟨hup, by linarith [hc5.2, h47, ht3, ht53]⟩
            · push Not at h47
              have h8f : 8 ∈ forbiddenDistances φ := by
                rw [mem_forbiddenDistances_iff]
                have hfr8 : Int.fract ((8 : ℝ) * φ) = 8 * φ - 4 := Int.fract_eq_iff.mpr
                  ⟨by linarith [hφ.1], by linarith, ⟨4, by ring⟩⟩
                exact ⟨by norm_num, hfr8 ▸ ⟨by linarith [hφ.1], by linarith⟩⟩
              have hb7 : b - 7 ∈ S := by
                rcases hprev_from hb5 with hb52 | ⟨hb53, -⟩
                · simpa [show b - 5 - 2 = b - 7 by ring] using hb52
                · have hb53x : X (b - 5 - 3) = 1 := hb53
                  rw [show b - 5 - 3 = b - 8 by ring] at hb53x
                  exact False.elim (h1 (b - 8) 8 h8f
                    ⟨hb53x, by simpa [show b - 8 + 8 = b by ring] using hbx⟩)
              have ht75 : t (b - 5) - t (b - 7) = 2 * φ - 1 := by
                simpa [show b - 7 + 2 = b - 5 by ring] using
                  hstep2 hb7 (by simpa [show b - 7 + 2 = b - 5 by ring] using hb5)
              have ha_le7 : a ≤ b - 7 := by
                by_contra hlt7
                have hb5x : X (b - 5) = 1 := hb5
                have ha6 : a ≠ b - 6 := fun h6 ↦ h1 (b - 6) 1 h1f ⟨h6 ▸ ha,
                  by simpa [show b - 6 + 1 = b - 5 by ring] using hb5x⟩
                have ha5 : a ≠ b - 5 := fun h5 ↦ by
                  have h53 : t b - t (b - 5) = 5 * φ - 3 := by linarith [ht3, ht53]
                  rw [h5, abs_sub_comm, h53, abs_of_nonpos (by linarith [h47])] at hge
                  linarith [hφ.1]
                omega
              have hc7 := hlt_prev ha hb7 ha_le7 (by omega)
              rw [abs_sub_lt_iff] at hc7
              rw [abs_sub_lt_iff]
              exact ⟨hup, by linarith [hc7.2, hφ.1, ht3, ht53, ht75]⟩
      have hk_cases := h_not_forb ha hb (by omega : a < b)
      obtain ⟨m₁, hm₁⟩ := ht_sub_int a; obtain ⟨m₂, hm₂⟩ := ht_sub_int b
      have hdiff_eq : t b - t a = ((d : ℕ) : ℝ) * φ - (m₂ : ℝ) + (m₁ : ℝ) := by
        rw [hm₁, hm₂, show ((d : ℕ) : ℝ) = ((b - a : ℤ) : ℝ) by exact_mod_cast hba.symm]
        push_cast; ring
      rw [abs_sub_lt_iff] at hsmall; rw [abs_sub_comm] at hge
      by_cases hnn : 0 ≤ t b - t a
      · have hfr : Int.fract ((d : ℝ) * φ) = t b - t a := Int.fract_eq_iff.mpr
          ⟨hnn, by linarith [hsmall.1, hφ.2], ⟨m₂ - m₁, by push_cast; linarith [hdiff_eq]⟩⟩
        rw [abs_of_nonneg hnn] at hge
        rcases hk_cases with hlt' | hgt'
        · rw [show ((b - a).toNat : ℝ) = (d : ℝ) by exact_mod_cast (by omega : (b - a).toNat = d),
            hfr] at hlt'; linarith
        · rw [show ((b - a).toNat : ℝ) = (d : ℝ) by exact_mod_cast (by omega : (b - a).toNat = d),
            hfr] at hgt'; linarith [hsmall.1]
      · have hfr : Int.fract ((d : ℝ) * φ) = 1 + (t b - t a) := Int.fract_eq_iff.mpr
          ⟨by linarith [hsmall.2, hφ.2], by linarith [not_le.mp hnn],
            ⟨m₂ - m₁ - 1, by push_cast; linarith [hdiff_eq]⟩⟩
        rw [abs_of_neg (not_le.mp hnn)] at hge
        rcases hk_cases with hlt' | hgt'
        · rw [show ((b - a).toNat : ℝ) = (d : ℝ) by exact_mod_cast (by omega : (b - a).toNat = d),
            hfr] at hlt'; linarith [hsmall.2]
        · rw [show ((b - a).toNat : ℝ) = (d : ℝ) by exact_mod_cast (by omega : (b - a).toNat = d),
            hfr] at hgt'; linarith
  let a : ℝ := sInf (t '' S); let b : ℝ := sSup (t '' S)
  have himg_ne : (t '' S).Nonempty := ⟨t n₀, n₀, hn₀, rfl⟩
  have ha_le (n : ℤ) (hn : n ∈ S) : a ≤ t n :=
    csInf_le ⟨-(1 - φ), by rintro _ ⟨m, hm, rfl⟩; exact (ht_bound m hm).1.le⟩ ⟨n, hn, rfl⟩
  have hle_b (n : ℤ) (hn : n ∈ S) : t n ≤ b :=
    le_csSup ⟨1 - φ, by rintro _ ⟨m, hm, rfl⟩; exact (ht_bound m hm).2.le⟩ ⟨n, hn, rfl⟩
  have hba_le : b - a ≤ 1 - φ := by
    have hb_le (n : ℤ) (hn : n ∈ S) : b ≤ t n + (1 - φ) := csSup_le himg_ne (by
      rintro _ ⟨n', hn', rfl⟩; linarith [(abs_sub_lt_iff.mp (ht_diff n' hn' n hn)).1])
    linarith [le_csInf himg_ne (show ∀ y ∈ t '' S, b - (1 - φ) ≤ y by
      rintro _ ⟨n, hn, rfl⟩; linarith [hb_le n hn])]
  let x : ℝ := φ - a - (n₀ : ℝ) * φ
  have h_lt_zero (n : ℤ) (hn_Ioo : Int.fract (x + (n : ℝ) * φ) ∈ Set.Ioo 0 φ) : X n = 0 := by
    rcases fin_two_cases (X n) with hz | hone; · exact hz
    exfalso; obtain ⟨m, hm⟩ := ht_sub_int n
    have heq : x + (n : ℝ) * φ = (φ + (t n - a)) + (m : ℝ) := by
      dsimp [x]; push_cast at hm; linarith
    rw [heq, Int.fract_add_intCast] at hn_Ioo
    rcases eq_or_lt_of_le (by linarith [hle_b n hone, hba_le] : φ + (t n - a) ≤ 1) with h1' | hlt1
    · rw [h1', Int.fract_one] at hn_Ioo; linarith [hn_Ioo.1]
    · rw [fract_eq_self (by linarith [ha_le n hone, hφ.1]) hlt1] at hn_Ioo
      linarith [ha_le n hone, hn_Ioo.2]
  have h_right_zero {nR : ℤ} {rR : ℝ} (hrR : Int.fract (x + (nR : ℝ) * φ) = rR)
      (hrR_Ico : rR ∈ Set.Ico φ 1) (k : ℕ) (hk1 : 1 ≤ k) (hk_lt : (k : ℝ) * (1 - φ) < rR) :
      X (nR + (k : ℤ)) = 0 := by
    have hk_ge : 1 - φ ≤ (k : ℝ) * (1 - φ) := by
      simpa using mul_le_mul_of_nonneg_right (by exact_mod_cast hk1 : (1 : ℝ) ≤ k) h1φ_pos.le
    have hy0 : 0 < rR - (k : ℝ) * (1 - φ) := by linarith
    have hyφ : rR - (k : ℝ) * (1 - φ) < φ := by linarith [hrR_Ico.2]
    refine h_lt_zero _ ?_
    rw [fract_shift_sub_one_sub hy0.le (hyφ.trans hφ01.2) (by rw [hrR]; push_cast; rfl)]
    exact ⟨hy0, hyφ⟩
  have hceil_lt {c : ℝ} {k : ℕ} (hc : 0 < c) (hk : k ≤ ⌈c / (1 - φ)⌉₊ - 1) :
      (k : ℝ) * (1 - φ) < c := by
    have : 1 ≤ ⌈c / (1 - φ)⌉₊ := Nat.one_le_ceil_iff.mpr (div_pos hc h1φ_pos)
    exact (lt_div_iff₀ h1φ_pos).mp (Nat.lt_ceil.mp (by omega))
  have hceil_ge (c : ℝ) : c ≤ (⌈c / (1 - φ)⌉₊ : ℝ) * (1 - φ) :=
    (div_le_iff₀ h1φ_pos).mp (Nat.le_ceil _)
  have h_gt_one (nstar : ℤ) (hnstar : Int.fract (x + (nstar : ℝ) * φ) ∈ Set.Ioo φ 1) :
      X nstar = 1 := by
    rcases fin_two_cases (X nstar) with hzero | hone; swap; · exact hone
    exfalso; let r : ℝ := Int.fract (x + (nstar : ℝ) * φ)
    have hr_pos : 0 < r := by linarith [hnstar.1, hφ01.1]
    let Kp : ℕ := ⌈r / (1 - φ)⌉₊ - 1; let Km : ℕ := ⌈(2 * φ - r) / (1 - φ)⌉₊
    have hKp_ge : r ≤ ((Kp + 1 : ℕ) : ℝ) * (1 - φ) := by
      rw [show Kp + 1 = ⌈r / (1 - φ)⌉₊ from
        Nat.sub_add_cancel (Nat.one_le_ceil_iff.mpr (div_pos hr_pos h1φ_pos))]; exact hceil_ge r
    have hlen_ge : zeroRunBound φ ≤ Km + 1 + Kp := zeroRunBound_le_of_mul_gt h1φ_pos
      (by push_cast at hKp_ge ⊢; linarith [hφ.1, hKp_ge, hceil_ge (2 * φ - r)])
    apply h0 (nstar - (Km : ℤ)); intro j; by_cases hj_lt : (j : ℕ) < Km
    · let m : ℕ := Km - (j : ℕ); have hm1 : 1 ≤ m := by omega
      rw [show nstar - (Km : ℤ) + (j : ℤ) = nstar - (m : ℤ) by omega]; refine h_lt_zero _ ?_
      have hfl_r := Int.fract_add_floor (x + (nstar : ℝ) * φ)
      have hnn : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) * (1 - φ) := by positivity
      have hm_lt : ((m - 1 : ℕ) : ℝ) * (1 - φ) < 2 * φ - r :=
        (lt_div_iff₀ h1φ_pos).mp (Nat.lt_ceil.mp (show m - 1 < Km by omega))
      have hfr : Int.fract (x + ((nstar - (m : ℤ) : ℤ) : ℝ) * φ) =
          (r - φ) + ((m - 1 : ℕ) : ℝ) * (1 - φ) := Int.fract_eq_iff.mpr
        ⟨by linarith [hnstar.1], by linarith [hφ.2], ⟨⌊x + (nstar : ℝ) * φ⌋ - (m : ℤ) + 1,
          by dsimp [r]; rw [Nat.cast_sub hm1, Nat.cast_one]; push_cast; linarith⟩⟩
      rw [hfr]; exact ⟨by linarith [hnstar.1], by linarith⟩
    · by_cases hj_eq : (j : ℕ) = Km
      · rwa [show nstar - (Km : ℤ) + (j : ℤ) = nstar by omega]
      · let k : ℕ := (j : ℕ) - Km; have hk2 : k ≤ Kp := by have := j.isLt; omega
        rw [show nstar - (Km : ℤ) + (j : ℤ) = nstar + (k : ℤ) by omega]
        exact h_right_zero rfl ⟨hnstar.1.le, hnstar.2⟩ k (by omega) (hceil_lt hr_pos hk2)
  have h_nonbdry (n : ℤ) (hr0 : Int.fract (x + (n : ℝ) * φ) ≠ 0)
      (hrφ : Int.fract (x + (n : ℝ) * φ) ≠ φ) :
      X n = sturmianLowerWord φ x n ∧ X n = sturmianUpperWord φ x n := by
    have hr_pos := lt_of_le_of_ne (Int.fract_nonneg (x + (n : ℝ) * φ)) (Ne.symm hr0)
    rcases lt_or_gt_of_ne hrφ with hlt | hgt
    · simp [h_lt_zero n ⟨hr_pos, hlt⟩, hlt, hr_pos, hlt.le]
    · simp [h_gt_one n ⟨hgt, Int.fract_lt_one _⟩, not_lt.mpr hgt.le, not_le.mpr hgt]
  by_cases hex0 : ∃ n₁ : ℤ, Int.fract (x + (n₁ : ℝ) * φ) = 0
  · obtain ⟨n₁, hn₁⟩ := hex0
    have huniq0 (n : ℤ) (hn : Int.fract (x + (n : ℝ) * φ) = 0) : n = n₁ :=
      eq_of_fract_eq_fract_irrational hφ_irr (hn.trans hn₁.symm)
    have huniqφ (n : ℤ) (hn : Int.fract (x + (n : ℝ) * φ) = φ) : n = n₁ + 1 := by
      have := huniq0 (n - 1) (fract_sub_one_eq_zero_of_fract_eq hn); omega
    have hfr_n1_plus : Int.fract (x + ((n₁ + 1 : ℤ) : ℝ) * φ) = φ := by
      have hfl := Int.fract_add_floor (x + (n₁ : ℝ) * φ); rw [hn₁, zero_add] at hfl
      exact Int.fract_eq_iff.mpr ⟨hφ01.1.le, hφ01.2, ⟨⌊x + (n₁ : ℝ) * φ⌋, by push_cast; linarith⟩⟩
    have hnot11 : ¬ (X n₁ = 1 ∧ X (n₁ + 1) = 1) := h1 n₁ 1 (by
      rw [mem_forbiddenDistances_iff, Nat.cast_one, one_mul, fract_eq_self hφ01.1.le hφ01.2]
      exact ⟨one_pos, by linarith [hφ.1], le_rfl⟩)
    have hnot00 : ¬ (X n₁ = 0 ∧ X (n₁ + 1) = 0) := by
      rintro ⟨hn1_0, hn2_0⟩; let Kp : ℕ := ⌈φ / (1 - φ)⌉₊ - 1
      have hKp_ge : φ ≤ ((Kp + 1 : ℕ) : ℝ) * (1 - φ) := by
        rw [show Kp + 1 = ⌈φ / (1 - φ)⌉₊ from
          Nat.sub_add_cancel (Nat.one_le_ceil_iff.mpr (div_pos hφ01.1 h1φ_pos))]; exact hceil_ge φ
      have hlen_ge : zeroRunBound φ ≤ Kp + 2 + Kp :=
        zeroRunBound_le_of_mul_gt h1φ_pos (by push_cast at hKp_ge ⊢; linarith [hφ.1, hKp_ge])
      apply h0 (n₁ - (Kp : ℤ)); intro j; by_cases hj_lt : (j : ℕ) < Kp
      · let m : ℕ := Kp - (j : ℕ); have hm1 : 1 ≤ m := by omega
        rw [show n₁ - (Kp : ℤ) + (j : ℤ) = n₁ + (-(m : ℤ)) by omega]; refine h_lt_zero _ ?_
        have hpos : 0 < (m : ℝ) * (1 - φ) := mul_pos (Nat.cast_pos.mpr hm1) h1φ_pos
        have hltφ := hceil_lt hφ01.1 (k := m) (by omega)
        rw [fract_shift_sub_one_sub hpos.le (hltφ.trans hφ01.2) (by rw [hn₁]; push_cast; ring)]
        exact ⟨hpos, hltφ⟩
      · by_cases hj_eq : (j : ℕ) = Kp
        · rwa [show n₁ - (Kp : ℤ) + (j : ℤ) = n₁ by omega]
        · by_cases hj_eq1 : (j : ℕ) = Kp + 1
          · rwa [show n₁ - (Kp : ℤ) + (j : ℤ) = n₁ + 1 by omega]
          · let k : ℕ := (j : ℕ) - (Kp + 1); have := j.isLt
            rw [show n₁ - (Kp : ℤ) + (j : ℤ) = (n₁ + 1 : ℤ) + (k : ℤ) by omega]
            exact h_right_zero hfr_n1_plus ⟨le_rfl, hφ01.2⟩ k (by omega)
              (hceil_lt hφ01.1 (by omega))
    rcases fin_two_cases (X n₁) with hX0 | hX1
    · have hX2 : X (n₁ + 1) = 1 :=
        (fin_two_cases (X (n₁ + 1))).elim (fun h0' ↦ absurd ⟨hX0, h0'⟩ hnot00) id
      refine ⟨x, Or.inl (funext fun n ↦ ?_)⟩
      by_cases h1eq : n = n₁
      · rw [h1eq, hX0, sturmianLowerWord_apply, hn₁, ite_eq_left_iff.mpr fun h ↦ absurd hφ01.1 h]
      · by_cases h2eq : n = n₁ + 1
        · rw [h2eq, hX2, sturmianLowerWord_apply, hfr_n1_plus,
            ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl φ)]
        · exact (h_nonbdry n (fun h ↦ h1eq (huniq0 n h)) (fun h ↦ h2eq (huniqφ n h))).1
    · have hX2 : X (n₁ + 1) = 0 :=
        (fin_two_cases (X (n₁ + 1))).elim id (fun h1' ↦ absurd ⟨hX1, h1'⟩ hnot11)
      refine ⟨x, Or.inr (funext fun n ↦ ?_)⟩
      by_cases h1eq : n = n₁
      · rw [h1eq, hX1, sturmianUpperWord_apply, hn₁]; simp
      · by_cases h2eq : n = n₁ + 1
        · rw [h2eq, hX2, sturmianUpperWord_apply, hfr_n1_plus]; simp [hφ01.1]
        · exact (h_nonbdry n (fun h ↦ h1eq (huniq0 n h)) (fun h ↦ h2eq (huniqφ n h))).2
  · exact ⟨x, Or.inl (funext fun n ↦ (h_nonbdry n (fun h ↦ hex0 ⟨n, h⟩)
      (fun h ↦ hex0 ⟨n - 1, fract_sub_one_eq_zero_of_fract_eq h⟩)).1)⟩

/-- Counterexample showing the forbidden-distance characterization fails on `(1/2, 5/9)`. -/
theorem forbidden_characterization_counterexample :
    let φ : ℝ := 1 / 4 + Real.sqrt 2 / 5
    φ ∈ Set.Ioo (1 / 2 : ℝ) (5 / 9 : ℝ) ∧ Irrational φ ∧
      ∃ Y : ℤ → Fin 2, ¬ IsGeneratedBy φ Y ∧
        ∀ (m : ℕ) (F : Set ℕ),
          (∀ X : ℤ → Fin 2, IsGeneratedBy φ X →
            (∀ n : ℤ, ¬ ∀ j : Fin m, X (n + (j : ℤ)) = 0) ∧
            (∀ (n : ℤ) (k : ℕ), k ∈ F → ¬ (X n = 1 ∧ X (n + (k : ℤ)) = 1))) →
          (∀ n : ℤ, ¬ ∀ j : Fin m, Y (n + (j : ℤ)) = 0) ∧
          (∀ (n : ℤ) (k : ℕ), k ∈ F → ¬ (Y n = 1 ∧ Y (n + (k : ℤ)) = 1)) := by
  dsimp only; let φ : ℝ := 1 / 4 + Real.sqrt 2 / 5
  have hsqrt_gt : (5 / 4 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 4)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hsqrt_lt : Real.sqrt 2 < (55 / 36 : ℝ) := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 55 / 36)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hφ_Ioo : φ ∈ Set.Ioo (1 / 2 : ℝ) (5 / 9 : ℝ) :=
    ⟨by dsimp [φ]; linarith, by dsimp [φ]; linarith⟩
  have hφ_irr : Irrational φ := by
    have h1 := irrational_sqrt_two.ratCast_mul (q := (1 / 5 : ℚ)) (by norm_num)
    simpa [φ, mul_comm, div_eq_mul_inv, add_comm] using h1.ratCast_add (q := (1 / 4 : ℚ))
  let ψ : ℝ := 3 * φ - 1; have hψ_def : ψ = 3 * φ - 1 := rfl
  have hψ_Ioo : ψ ∈ Set.Ioo (1 / 2 : ℝ) (2 / 3 : ℝ) :=
    ⟨by rw [hψ_def]; linarith [hφ_Ioo.1], by rw [hψ_def]; linarith [hφ_Ioo.2]⟩
  have hψ_irr : Irrational ψ := by
    simpa [hψ_def, sub_eq_neg_add] using
      (hφ_irr.ratCast_mul (q := (3 : ℚ)) (by norm_num)).ratCast_add (q := (-1 : ℚ))
  refine ⟨hφ_Ioo, hφ_irr, sturmianLowerWord ψ 0, fun hgen ↦ ?_, fun m F hall ↦ ?_⟩
  · obtain ⟨L, hL⟩ := exists_nat_gt (2 / (2 * φ - 1))
    have hL_gt : 2 < (L : ℝ) * (2 * φ - 1) := (div_lt_iff₀ (by linarith [hφ_Ioo.1])).mp hL
    have d1 := one_count_subwindow_discrepancy ⟨by linarith [hφ_Ioo.1], by linarith [hφ_Ioo.2]⟩
      hgen 0 L
    have d2 := one_count_subwindow_discrepancy (φ := ψ)
      ⟨by linarith [hψ_Ioo.1], by linarith [hψ_Ioo.2]⟩ ⟨0, Or.inl rfl⟩ 0 L
    let S1 := ∑ j : Fin L, if sturmianLowerWord ψ 0 (0 + (j : ℤ)) = 1 then (1 : ℝ) else 0
    have htri := abs_add_le ((L : ℝ) * (1 - φ) - S1) (S1 - (L : ℝ) * (1 - ψ))
    rw [abs_sub_comm ((L : ℝ) * (1 - φ)), show ((L : ℝ) * (1 - φ) - S1) + (S1 - (L : ℝ) * (1 - ψ))
        = (L : ℝ) * (2 * φ - 1) by rw [hψ_def]; ring,
      abs_of_nonneg (mul_nonneg (Nat.cast_nonneg L) (by linarith [hφ_Ioo.1]))] at htri
    linarith [d1, d2]
  · have hm_ge3 : 3 ≤ m := by
      by_contra hlt; push Not at hlt
      apply (hall (sturmianLowerWord φ (1 / 2)) ⟨1 / 2, Or.inl rfl⟩).1 0; intro j
      rcases (by have := j.isLt; omega : (j : ℕ) = 0 ∨ (j : ℕ) = 1) with hj0 | hj1
      · rw [sturmianLowerWord_apply, show ((0 + (j : ℤ) : ℤ) : ℝ) = 0 by simp [hj0], zero_mul,
          add_zero, fract_eq_self (by norm_num) (by norm_num)]
        exact ite_eq_left_iff.mpr fun h ↦ absurd hφ_Ioo.1 h
      · have hfr1 : Int.fract (1 / 2 + φ) = φ - 1 / 2 :=
          Int.fract_eq_iff.mpr ⟨by linarith [hφ_Ioo.1], by linarith [hφ_Ioo.2], ⟨1, by ring⟩⟩
        rw [sturmianLowerWord_apply, show ((0 + (j : ℤ) : ℤ) : ℝ) = 1 by simp [hj1], one_mul, hfr1]
        exact ite_eq_left_iff.mpr fun h ↦ absurd (by linarith [hφ_Ioo.2]) h
    have hF_sub : F ⊆ forbiddenDistances φ := fun k hkF ↦ by
      have hk_pos : 0 < k := by
        by_contra hk0; have hk0' : k = 0 := Nat.eq_zero_of_not_pos hk0; subst hk0'
        have hX0 : sturmianLowerWord φ φ 0 = 1 := by
          rw [sturmianLowerWord_apply, Int.cast_zero, zero_mul, add_zero,
            fract_eq_self (by linarith [hφ_Ioo.1]) (by linarith [hφ_Ioo.2])]
          exact ite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl φ)
        exact (hall (sturmianLowerWord φ φ) ⟨φ, Or.inl rfl⟩).2 0 0 hkF
          ⟨hX0, by rw [Nat.cast_zero, add_zero]; exact hX0⟩
      exact (mem_forbiddenDistances_iff_no_pair_one ⟨hφ_Ioo.1, by linarith [hφ_Ioo.2]⟩
        hk_pos).mpr fun X hX n ↦ (hall X hX).2 n k hkF
    have hψ_forb : forbiddenDistances φ ⊆ forbiddenDistances ψ := fun k hk_mem ↦ by
      rw [mem_forbiddenDistances_iff] at hk_mem ⊢; refine ⟨hk_mem.1, ?_⟩
      let r : ℝ := Int.fract ((k : ℝ) * φ); have hfl := Int.fract_add_floor ((k : ℝ) * φ)
      have hfrψ : Int.fract ((k : ℝ) * ψ) = 3 * r - 1 := Int.fract_eq_iff.mpr
        ⟨by linarith [hk_mem.2.1, hφ_Ioo.2], by linarith [hk_mem.2.2, hφ_Ioo.2],
          ⟨3 * ⌊(k : ℝ) * φ⌋ - (k : ℤ) + 1, by dsimp [r]; rw [hψ_def]; push_cast; linarith⟩⟩
      rw [hfrψ, hψ_def]; exact ⟨by linarith [hk_mem.2.1], by linarith [hk_mem.2.2]⟩
    have hY_avoids := isGeneratedBy_avoids_zeroRun_and_forbiddenDistances
      ⟨hψ_Ioo.1, by linarith [hψ_Ioo.2]⟩ ⟨0, Or.inl rfl⟩
    have hzero_le3 : zeroRunBound ψ ≤ 3 := by
      rw [zeroRunBound_def]; have h1ψ : 0 < 1 - ψ := by linarith [hψ_Ioo.2]
      have hlt3 : 1 / (1 - ψ) < 3 := (div_lt_iff₀ h1ψ).mpr (by linarith [hψ_Ioo.2])
      have hfl_le2 : ⌊1 / (1 - ψ)⌋₊ ≤ 2 := by
        by_contra hgt2; push Not at hgt2
        have h3 : (3 : ℝ) ≤ (⌊1 / (1 - ψ)⌋₊ : ℝ) := by exact_mod_cast hgt2
        linarith [Nat.floor_le (div_nonneg zero_le_one h1ψ.le)]
      omega
    exact ⟨fun n hall_m ↦ hY_avoids.1 n fun j ↦
        hall_m ⟨(j : ℕ), lt_of_lt_of_le j.isLt (hzero_le3.trans hm_ge3)⟩,
      fun n k hkF ↦ hY_avoids.2 n k (hψ_forb (hF_sub hkF))⟩

end Papers.arxiv_2401_15736
