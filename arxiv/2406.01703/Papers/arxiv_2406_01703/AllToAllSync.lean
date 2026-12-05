module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Conor Carty, Young-Pil Choi, Chiara
   Cicolani, Cristina Pignotti, "Asymptotic synchronization of Kuramoto oscillators with time
   delay and non-universal interaction", arXiv:2406.01703v1, https://arxiv.org/abs/2406.01703.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Digraph.Basic
public import Papers.arxiv_2406_01703.DigraphDepth
public import Papers.arxiv_2406_01703.PhaseBound
public import Papers.arxiv_2406_01703.PhaseBoundVel
public import Papers.arxiv_2406_01703.System
public import Papers.arxiv_2406_01703.VelTrapping

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Exponential Frequency Synchronization in the All-to-All Connected Case

This module formalizes Section 4 (`\label{sec_syn_all2}`) of Carty, Choi, Cicolani, and Pignotti
(`arXiv:2406.01703v1`), establishing exponential complete frequency synchronization for the
time-delayed Kuramoto oscillator system on an all-to-all connected digraph.

## Main declarations

* `Papers.«arxiv-2406.01703».dθStar`, `dωStar`, `allToAllMaxVel`, `allToAllMinVel`: shifted
  delay-window phase and velocity diameters `D_θ^*(n)`, `D_ω^*(n)` and extremal velocities
  `M_n^*`, `m_n^*` on `[t_* + (n - 1) τ, t_* + n τ]`.
* `Papers.«arxiv-2406.01703».lemma41_vel_trapping`: uniform backward-window velocity trapping
  on `[T - τ, ∞)` for any `T ≥ t_*`.
* `Papers.«arxiv-2406.01703».lemma42_vel_sub_le_dωStar`, `dωStar_succ_le`, `dωStar_le_of_le`:
  global tail pairwise bound `|ω_i(s) - ω_j(t)| ≤ D_ω^*(n)` for `s, t ≥ t_* + (n - 1) τ` and
  monotonicity of `D_ω^*`.
* `Papers.«arxiv-2406.01703».lemma43_vel_sub_exp`, `lemma43_vel_sub_two_tau`: one-step and
  two-delay exponential Grönwall estimates for velocity differences in the all-to-all case.
* `Papers.«arxiv-2406.01703».lemma44_dωStar_succ`: convex decay step bounding `D_ω^*(n + 1)` via
  `d_ω(t_* + n τ)` and `D_ω^*(n)`.
* `Papers.«arxiv-2406.01703».allToAllContraction`, `lemma45_dω_le_mul_dωStar`: strict contraction
  estimate `d_ω(t_* + n τ) ≤ C * D_ω^*(n - 2)` for `n ≥ 2` with `C ∈ (0, 1)`.
* `Papers.«arxiv-2406.01703».theorem_main1`: global exponential decay
  `d_ω(t) ≤ C * exp (-γ t)` on `[0, ∞)` and complete frequency synchronization.

## Source correspondence

* Section 4 (`\label{sec_syn_all2}`): `dθStar`, `dωStar`, `allToAllMaxVel`, `allToAllMinVel`.
* Section 4, Lemma 4.1 (`\label{3.1}`): `lemma41_vel_trapping`.
* Section 4, Lemma 4.2 (`\label{3.2}`) and Remark 4.1: `lemma42_vel_sub_le_dωStar`,
  `dωStar_succ_le`, `dωStar_le_of_le`.
* Section 4, Lemma 4.3 (`\label{3.3}`, `\eqref{l1}`, `\eqref{l2}`): `lemma43_vel_sub_exp`,
  `lemma43_vel_sub_two_tau`.
* Section 4, Lemma 4.4 (`\label{4.4}`): `lemma44_dωStar_succ`.
* Section 4, Lemma 4.5 (`\label{3.4}`): `allToAllContraction`, `lemma45_dω_le_mul_dωStar`.
* Section 4, Theorem 4.1 (`\label{theorem_main1}`): `theorem_main1`.
-/

@[expose] public section

namespace Papers.arxiv_2406_01703

open Filter Finset Metric Real Set
open scoped Topology

/-! ### Shifted Delay-Window Diameters and Extrema -/

private lemma shifted_pairSup_nonneg {N : ℕ} (f : Fin N → ℝ → ℝ) (tStar τ : ℝ) (n : ℕ) :
    0 ≤ if h : 0 < N then
      (Finset.univ : Finset (Fin N × Fin N)).sup' ⟨(⟨0, h⟩, ⟨0, h⟩), Finset.mem_univ _⟩ fun q ↦
        sSup ((fun p : ℝ × ℝ ↦ |f q.1 p.1 - f q.2 p.2|) ''
          (Set.Icc (tStar + ((n : ℝ) - 1) * τ) (tStar + (n : ℝ) * τ) ×ˢ
            Set.Icc (tStar + ((n : ℝ) - 1) * τ) (tStar + (n : ℝ) * τ)))
    else 0 := by
  by_cases hN : 0 < N
  · rw [dite_eq_left hN]
    let a := tStar + ((n : ℝ) - 1) * τ
    let b := tStar + (n : ℝ) * τ
    let g : Fin N × Fin N → ℝ := fun q ↦
      sSup ((fun p : ℝ × ℝ ↦ |f q.1 p.1 - f q.2 p.2|) '' (Set.Icc a b ×ˢ Set.Icc a b))
    let q₀ : Fin N × Fin N := (⟨0, hN⟩, ⟨0, hN⟩)
    exact (Real.sSup_nonneg <| Set.forall_mem_image.2 fun _ _ ↦ abs_nonneg _).trans
      (Finset.le_sup' g (Finset.mem_univ q₀))
  · rw [dite_eq_right hN]

private lemma abs_sub_le_shifted_pairSup {N : ℕ} {f : Fin N → ℝ → ℝ} {tStar τ : ℝ} {n : ℕ}
    (hf : ∀ k, ContinuousOn (f k) (Set.Icc (tStar + ((n : ℝ) - 1) * τ) (tStar + (n : ℝ) * τ)))
    (i j : Fin N) {s t : ℝ}
    (hs : s ∈ Set.Icc (tStar + ((n : ℝ) - 1) * τ) (tStar + (n : ℝ) * τ))
    (ht : t ∈ Set.Icc (tStar + ((n : ℝ) - 1) * τ) (tStar + (n : ℝ) * τ)) :
    |f i s - f j t| ≤
      (Finset.univ : Finset (Fin N × Fin N)).sup' ⟨(i, j), Finset.mem_univ _⟩ fun q ↦
        sSup ((fun p : ℝ × ℝ ↦ |f q.1 p.1 - f q.2 p.2|) ''
          (Set.Icc (tStar + ((n : ℝ) - 1) * τ) (tStar + (n : ℝ) * τ) ×ˢ
            Set.Icc (tStar + ((n : ℝ) - 1) * τ) (tStar + (n : ℝ) * τ))) := by
  let a := tStar + ((n : ℝ) - 1) * τ
  let b := tStar + (n : ℝ) * τ
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc a b
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ |f i p.1 - f j p.2|) K :=
    ((hf i).comp continuousOn_fst mapsTo_fst_prod).sub
      ((hf j).comp continuousOn_snd mapsTo_snd_prod) |>.abs
  let g : Fin N × Fin N → ℝ := fun q ↦
    sSup ((fun p : ℝ × ℝ ↦ |f q.1 p.1 - f q.2 p.2|) '' K)
  exact (le_csSup (hK_comp.bddAbove_image hg_cont) ⟨(s, t), ⟨hs, ht⟩, rfl⟩).trans
    (Finset.le_sup' g (Finset.mem_univ (i, j)))

private lemma exists_eq_shifted_pairSup {N : ℕ} [Nonempty (Fin N)] {f : Fin N → ℝ → ℝ}
    {tStar τ : ℝ} (hτ : 0 ≤ τ) {n : ℕ}
    (hf : ∀ k, ContinuousOn (f k) (Set.Icc (tStar + ((n : ℝ) - 1) * τ) (tStar + (n : ℝ) * τ))) :
    ∃ i j : Fin N,
      ∃ s ∈ Set.Icc (tStar + ((n : ℝ) - 1) * τ) (tStar + (n : ℝ) * τ),
      ∃ t ∈ Set.Icc (tStar + ((n : ℝ) - 1) * τ) (tStar + (n : ℝ) * τ),
        ((Finset.univ : Finset (Fin N × Fin N)).sup' Finset.univ_nonempty fun q ↦
          sSup ((fun p : ℝ × ℝ ↦ |f q.1 p.1 - f q.2 p.2|) ''
            (Set.Icc (tStar + ((n : ℝ) - 1) * τ) (tStar + (n : ℝ) * τ) ×ˢ
              Set.Icc (tStar + ((n : ℝ) - 1) * τ) (tStar + (n : ℝ) * τ)))) =
          |f i s - f j t| := by
  let a := tStar + ((n : ℝ) - 1) * τ
  let b := tStar + (n : ℝ) * τ
  have hab : a ≤ b := by dsimp only [a, b]; linarith
  let K : Set (ℝ × ℝ) := Set.Icc a b ×ˢ Set.Icc a b
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun q : Fin N × Fin N ↦ sSup ((fun p : ℝ × ℝ ↦ |f q.1 p.1 - f q.2 p.2|) '' K))
  have hK_comp : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hK_ne : K.Nonempty := ⟨(b, b), ⟨hab, le_rfl⟩, ⟨hab, le_rfl⟩⟩
  have hg_cont : ContinuousOn (fun p : ℝ × ℝ ↦ |f q.1 p.1 - f q.2 p.2|) K :=
    ((hf q.1).comp continuousOn_fst mapsTo_fst_prod).sub
      ((hf q.2).comp continuousOn_snd mapsTo_snd_prod) |>.abs
  obtain ⟨p, hpK, hpmax⟩ := hK_comp.exists_isMaxOn hK_ne hg_cont
  have hs_eq :
      sSup ((fun p : ℝ × ℝ ↦ |f q.1 p.1 - f q.2 p.2|) '' K) = |f q.1 p.1 - f q.2 p.2| :=
    le_antisymm
      (csSup_le (hK_ne.image _) (forall_mem_image.2 fun x hx ↦ hpmax hx))
      (le_csSup (hK_comp.bddAbove_image hg_cont) ⟨p, hpK, rfl⟩)
  exact ⟨q.1, q.2, p.1, hpK.1, p.2, hpK.2, hq.trans hs_eq⟩

/-- Shifted delay-window phase diameter
`D_θ^*(n) := max_{i, j} sup_{s, t ∈ [t_* + (n - 1) τ, t_* + n τ]} |θ_i(s) - θ_j(t)|`
(and `0` when `N = 0`). -/
noncomputable def dθStar {N : ℕ} (θ : Fin N → ℝ → ℝ) (tStar τ : ℝ) (n : ℕ) : ℝ :=
  if h : 0 < N then
    (Finset.univ : Finset (Fin N × Fin N)).sup' ⟨(⟨0, h⟩, ⟨0, h⟩), Finset.mem_univ _⟩ fun q ↦
      sSup ((fun p : ℝ × ℝ ↦ |θ q.1 p.1 - θ q.2 p.2|) ''
        (Set.Icc (tStar + ((n : ℝ) - 1) * τ) (tStar + (n : ℝ) * τ) ×ˢ
          Set.Icc (tStar + ((n : ℝ) - 1) * τ) (tStar + (n : ℝ) * τ)))
  else 0

/-- Supremum characterization of `dθStar` when `Fin N` is nonempty. -/
theorem dθStar_def {N : ℕ} [Nonempty (Fin N)] (θ : Fin N → ℝ → ℝ) (tStar τ : ℝ) (n : ℕ) :
    dθStar θ tStar τ n =
      (Finset.univ : Finset (Fin N × Fin N)).sup' Finset.univ_nonempty fun q ↦
        sSup ((fun p : ℝ × ℝ ↦ |θ q.1 p.1 - θ q.2 p.2|) ''
          (Set.Icc (tStar + ((n : ℝ) - 1) * τ) (tStar + (n : ℝ) * τ) ×ˢ
            Set.Icc (tStar + ((n : ℝ) - 1) * τ) (tStar + (n : ℝ) * τ))) := by
  have hN : 0 < N := Fin.pos_iff_nonempty.mpr ‹_›
  rw [dθStar, dite_eq_left hN]

/-- Nonnegativity of `dθStar θ tStar τ n`. -/
theorem dθStar_nonneg {N : ℕ} (θ : Fin N → ℝ → ℝ) (tStar τ : ℝ) (n : ℕ) :
    0 ≤ dθStar θ tStar τ n :=
  shifted_pairSup_nonneg θ tStar τ n

/-- Pairwise phase-difference bound on `[t_* + (n - 1) τ, t_* + n τ]` in terms of `dθStar`. -/
theorem abs_sub_le_dθStar {N : ℕ} {θ : Fin N → ℝ → ℝ} {tStar τ : ℝ} {n : ℕ}
    (hθ : ∀ k, ContinuousOn (θ k) (Set.Icc (tStar + ((n : ℝ) - 1) * τ) (tStar + (n : ℝ) * τ)))
    (i j : Fin N) {s t : ℝ}
    (hs : s ∈ Set.Icc (tStar + ((n : ℝ) - 1) * τ) (tStar + (n : ℝ) * τ))
    (ht : t ∈ Set.Icc (tStar + ((n : ℝ) - 1) * τ) (tStar + (n : ℝ) * τ)) :
    |θ i s - θ j t| ≤ dθStar θ tStar τ n := by
  rw [dθStar, dite_eq_left (Fin.pos i)]
  exact abs_sub_le_shifted_pairSup hθ i j hs ht

/-- Shifted delay-window velocity diameter
`D_ω^*(n) := max_{i, j} sup_{s, t ∈ [t_* + (n - 1) τ, t_* + n τ]} |ω_i(s) - ω_j(t)|`
(and `0` when `N = 0`). -/
noncomputable def dωStar {N : ℕ} (θ : Fin N → ℝ → ℝ) (tStar τ : ℝ) (n : ℕ) : ℝ :=
  if h : 0 < N then
    (Finset.univ : Finset (Fin N × Fin N)).sup' ⟨(⟨0, h⟩, ⟨0, h⟩), Finset.mem_univ _⟩ fun q ↦
      sSup ((fun p : ℝ × ℝ ↦ |kuramotoVel θ q.1 p.1 - kuramotoVel θ q.2 p.2|) ''
        (Set.Icc (tStar + ((n : ℝ) - 1) * τ) (tStar + (n : ℝ) * τ) ×ˢ
          Set.Icc (tStar + ((n : ℝ) - 1) * τ) (tStar + (n : ℝ) * τ)))
  else 0

/-- Supremum characterization of `dωStar` when `Fin N` is nonempty. -/
theorem dωStar_def {N : ℕ} [Nonempty (Fin N)] (θ : Fin N → ℝ → ℝ)
    (tStar τ : ℝ) (n : ℕ) :
    dωStar θ tStar τ n =
      (Finset.univ : Finset (Fin N × Fin N)).sup' Finset.univ_nonempty fun q ↦
        sSup ((fun p : ℝ × ℝ ↦ |kuramotoVel θ q.1 p.1 - kuramotoVel θ q.2 p.2|) ''
          (Set.Icc (tStar + ((n : ℝ) - 1) * τ) (tStar + (n : ℝ) * τ) ×ˢ
            Set.Icc (tStar + ((n : ℝ) - 1) * τ) (tStar + (n : ℝ) * τ))) := by
  have hN : 0 < N := Fin.pos_iff_nonempty.mpr ‹_›
  rw [dωStar, dite_eq_left hN]

/-- Nonnegativity of `dωStar θ tStar τ n`. -/
theorem dωStar_nonneg {N : ℕ} (θ : Fin N → ℝ → ℝ) (tStar τ : ℝ) (n : ℕ) :
    0 ≤ dωStar θ tStar τ n :=
  shifted_pairSup_nonneg (kuramotoVel θ) tStar τ n

private lemma continuousOn_vel_shifted_Icc {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ}
    {κ : ℝ} {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat)
    {θ₀ θ : Fin N → ℝ → ℝ} (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ)
    {tStar : ℝ} (htStar : maxDelay τMat < tStar) (n : ℕ) (k : Fin N) :
    ContinuousOn (kuramotoVel θ k)
      (Set.Icc (tStar + ((n : ℝ) - 1) * maxDelay τMat) (tStar + (n : ℝ) * maxDelay τMat)) := by
  refine (continuousOn_kuramotoVel_Ioi hτ hsol k).mono fun s hs ↦ ?_
  simp only [Set.mem_Icc, Set.mem_Ioi] at hs ⊢
  have hn : 0 ≤ (n : ℝ) * maxDelay τMat := mul_nonneg (Nat.cast_nonneg n) (maxDelay_nonneg hτ)
  linarith [hs.1]

/-- Pairwise velocity-difference bound on `[t_* + (n - 1) τ, t_* + n τ]` in terms of `dωStar`. -/
theorem abs_sub_le_dωStar {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) {tStar : ℝ}
    (htStar : maxDelay τMat < tStar) (n : ℕ) (i j : Fin N) {s t : ℝ}
    (hs : s ∈ Set.Icc (tStar + ((n : ℝ) - 1) * maxDelay τMat)
      (tStar + (n : ℝ) * maxDelay τMat))
    (ht : t ∈ Set.Icc (tStar + ((n : ℝ) - 1) * maxDelay τMat)
      (tStar + (n : ℝ) * maxDelay τMat)) :
    |kuramotoVel θ i s - kuramotoVel θ j t| ≤
      dωStar θ tStar (maxDelay τMat) n := by
  rw [dωStar, dite_eq_left (Fin.pos i)]
  exact abs_sub_le_shifted_pairSup (continuousOn_vel_shifted_Icc hτ hsol htStar n) i j hs ht

/-- Attainment of `dωStar`: when `Fin N` is nonempty and `maxDelay τMat < tStar`, there exist
`i, j : Fin N` and `s, t ∈ [t_* + (n - 1) τ, t_* + n τ]` achieving `dωStar`. -/
theorem exists_eq_dωStar {N : ℕ} [Nonempty (Fin N)] {G : Digraph (Fin N)} {Ω : Fin N → ℝ}
    {κ : ℝ} {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat)
    {θ₀ θ : Fin N → ℝ → ℝ} (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ)
    {tStar : ℝ} (htStar : maxDelay τMat < tStar) (n : ℕ) :
    ∃ i j : Fin N,
      ∃ s ∈ Set.Icc (tStar + ((n : ℝ) - 1) * maxDelay τMat) (tStar + (n : ℝ) * maxDelay τMat),
      ∃ t ∈ Set.Icc (tStar + ((n : ℝ) - 1) * maxDelay τMat) (tStar + (n : ℝ) * maxDelay τMat),
        dωStar θ tStar (maxDelay τMat) n =
          |kuramotoVel θ i s - kuramotoVel θ j t| := by
  rw [dωStar_def]
  exact exists_eq_shifted_pairSup (maxDelay_nonneg hτ)
    (continuousOn_vel_shifted_Icc hτ hsol htStar n)

/-- Maximum velocity `M_n^* := max_i max_{t ∈ [t_* + (n - 1) τ, t_* + n τ]} ω_i(t)` over the
`n`-th uniform delay window (and `0` when `N = 0`). -/
noncomputable def allToAllMaxVel {N : ℕ} (τMat : Fin N → Fin N → ℝ) (θ : Fin N → ℝ → ℝ)
    (tStar : ℝ) (n : ℕ) : ℝ :=
  windowMaxVel θ (fun _ ↦ maxDelay τMat) (tStar + (n : ℝ) * maxDelay τMat)

/-- Definitional unfolding of `allToAllMaxVel` in terms of `windowMaxVel`. -/
theorem allToAllMaxVel_def {N : ℕ} (τMat : Fin N → Fin N → ℝ) (θ : Fin N → ℝ → ℝ)
    (tStar : ℝ) (n : ℕ) :
    allToAllMaxVel τMat θ tStar n =
      windowMaxVel θ (fun _ ↦ maxDelay τMat) (tStar + (n : ℝ) * maxDelay τMat) :=
  rfl

/-- Minimum velocity `m_n^* := min_i min_{t ∈ [t_* + (n - 1) τ, t_* + n τ]} ω_i(t)` over the
`n`-th uniform delay window (and `0` when `N = 0`). -/
noncomputable def allToAllMinVel {N : ℕ} (τMat : Fin N → Fin N → ℝ) (θ : Fin N → ℝ → ℝ)
    (tStar : ℝ) (n : ℕ) : ℝ :=
  windowMinVel θ (fun _ ↦ maxDelay τMat) (tStar + (n : ℝ) * maxDelay τMat)

/-- Definitional unfolding of `allToAllMinVel` in terms of `windowMinVel`. -/
theorem allToAllMinVel_def {N : ℕ} (τMat : Fin N → Fin N → ℝ) (θ : Fin N → ℝ → ℝ)
    (tStar : ℝ) (n : ℕ) :
    allToAllMinVel τMat θ tStar n =
      windowMinVel θ (fun _ ↦ maxDelay τMat) (tStar + (n : ℝ) * maxDelay τMat) :=
  rfl

private lemma shifted_time_gt_maxDelay {N : ℕ} {τMat : Fin N → Fin N → ℝ}
    (hτ : IsNonnegDelayMatrix τMat) {tStar : ℝ} (htStar : maxDelay τMat < tStar) (n : ℕ) :
    maxDelay τMat < tStar + (n : ℝ) * maxDelay τMat := by
  have hn : 0 ≤ (n : ℝ) * maxDelay τMat := mul_nonneg (Nat.cast_nonneg n) (maxDelay_nonneg hτ)
  linarith

private lemma shifted_window_left_eq (tStar τ : ℝ) (n : ℕ) :
    tStar + (n : ℝ) * τ - τ = tStar + ((n : ℝ) - 1) * τ := by
  ring

/-- The spread `M_n^* - m_n^*` on `[t_* + (n - 1) τ, t_* + n τ]` is bounded above by
`dωStar θ tStar (maxDelay τMat) n`. -/
theorem allToAllMaxVel_sub_allToAllMinVel_le_dωStar {N : ℕ} {G : Digraph (Fin N)}
    {Ω : Fin N → ℝ} {κ : ℝ} {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat)
    {θ₀ θ : Fin N → ℝ → ℝ} (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ)
    {tStar : ℝ} (htStar : maxDelay τMat < tStar) (n : ℕ) :
    allToAllMaxVel τMat θ tStar n - allToAllMinVel τMat θ tStar n ≤
      dωStar θ tStar (maxDelay τMat) n := by
  by_cases hN : 0 < N
  · let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have hT := shifted_time_gt_maxDelay hτ htStar n
    obtain ⟨i_max, s_max, hs_max, hmax_eq⟩ := exists_eq_windowMaxVel hτ hsol hT
      (fun _ ↦ maxDelay_nonneg hτ) (fun _ ↦ le_rfl)
    obtain ⟨i_min, s_min, hs_min, hmin_eq⟩ := exists_eq_windowMinVel hτ hsol hT
      (fun _ ↦ maxDelay_nonneg hτ) (fun _ ↦ le_rfl)
    rw [allToAllMaxVel_def, allToAllMinVel_def, ← hmax_eq, ← hmin_eq]
    rw [shifted_window_left_eq] at hs_max hs_min
    exact (le_abs_self _).trans (abs_sub_le_dωStar hτ hsol htStar n i_max i_min hs_max hs_min)
  · have hN0 : N = 0 := by omega
    subst hN0
    have heq : allToAllMaxVel τMat θ tStar n = allToAllMinVel τMat θ tStar n := rfl
    rw [heq, sub_self]
    exact dωStar_nonneg θ tStar (maxDelay τMat) n

/-! ### Uniform Velocity Trapping and Monotonicity of `D_ω^*` -/

/-- Uniform delay-window velocity trapping: if `0 ≤ κ`, `maxDelay τMat < tStar`,
`dInf + R_ω τ < π / 2`, and `phaseDiam θ t ≤ dInf` for all `t ≥ tStar`, then for every
`T ≥ tStar`, every oscillator velocity `ω_i(t)` remains inside
`[windowMinVel θ (fun _ ↦ τ) T, windowMaxVel θ (fun _ ↦ τ) T]` for all `t ≥ T - τ`. -/
theorem lemma41_vel_trapping {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ)
    {dInf tStar : ℝ} (T : ℝ) (htStar : maxDelay τMat < tStar)
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hphase : ∀ t ≥ tStar, phaseDiam θ t ≤ dInf) (hT : tStar ≤ T) (i : Fin N) {t : ℝ}
    (ht : T - maxDelay τMat ≤ t) :
    windowMinVel θ (fun _ ↦ maxDelay τMat) T ≤ kuramotoVel θ i t ∧
      kuramotoVel θ i t ≤ windowMaxVel θ (fun _ ↦ maxDelay τMat) T := by
  have hT_gt : maxDelay τMat < T := lt_of_lt_of_le htStar hT
  refine vel_trapping_on_Icc hτ hsol hκ hT_gt (fun _ ↦ maxDelay_nonneg hτ)
    (fun _ ↦ le_rfl) (fun j k _ _ ↦ le_maxDelay τMat j k) (fun s hs a b ↦ ?_) i ht
  have hs_tau : maxDelay τMat ≤ s := hT_gt.le.trans hs
  have hs_star : tStar ≤ s := hT.trans hs
  exact (xiStar_pos Ω hκ hτ (phaseDiam_nonneg θ s |>.trans (hphase s hs_star)) hdelay).le.trans
    (xiStar_le_cos_delayed_sub hτ hsol hκ hdelay hs_tau (hphase s hs_star) b a a)

private lemma vel_mem_allToAll_bounds {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ)
    {dInf tStar : ℝ} (htStar : maxDelay τMat < tStar)
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hphase : ∀ t ≥ tStar, phaseDiam θ t ≤ dInf) (n : ℕ) (i : Fin N) {t : ℝ}
    (ht : tStar + ((n : ℝ) - 1) * maxDelay τMat ≤ t) :
    allToAllMinVel τMat θ tStar n ≤ kuramotoVel θ i t ∧
      kuramotoVel θ i t ≤ allToAllMaxVel τMat θ tStar n := by
  rw [allToAllMinVel_def, allToAllMaxVel_def]
  have hn : 0 ≤ (n : ℝ) * maxDelay τMat := mul_nonneg (Nat.cast_nonneg n) (maxDelay_nonneg hτ)
  refine lemma41_vel_trapping hτ hsol hκ (tStar + (n : ℝ) * maxDelay τMat) htStar hdelay
    hphase (by linarith) i ?_
  linarith [shifted_window_left_eq tStar (maxDelay τMat) n]

/-- Global tail pairwise velocity bound: for all `n : ℕ`, `i, j : Fin N`, and
`s, t ≥ t_* + (n - 1) τ`, `|ω_i(s) - ω_j(t)| ≤ dωStar θ tStar (maxDelay τMat) n`. -/
theorem lemma42_vel_sub_le_dωStar {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ)
    {dInf tStar : ℝ} (htStar : maxDelay τMat < tStar)
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hphase : ∀ t ≥ tStar, phaseDiam θ t ≤ dInf) (n : ℕ) (i j : Fin N) {s t : ℝ}
    (hs : tStar + ((n : ℝ) - 1) * maxDelay τMat ≤ s)
    (ht : tStar + ((n : ℝ) - 1) * maxDelay τMat ≤ t) :
    |kuramotoVel θ i s - kuramotoVel θ j t| ≤
      dωStar θ tStar (maxDelay τMat) n := by
  have hi := vel_mem_allToAll_bounds hτ hsol hκ htStar hdelay hphase n i hs
  have hj := vel_mem_allToAll_bounds hτ hsol hκ htStar hdelay hphase n j ht
  have hdiff : |kuramotoVel θ i s - kuramotoVel θ j t| ≤
      allToAllMaxVel τMat θ tStar n - allToAllMinVel τMat θ tStar n :=
    abs_le.mpr ⟨by linarith [hi.1, hj.2], by linarith [hi.2, hj.1]⟩
  exact hdiff.trans (allToAllMaxVel_sub_allToAllMinVel_le_dωStar hτ hsol htStar n)

/-- Stepwise monotonicity `D_ω^*(n + 1) ≤ D_ω^*(n)` across consecutive delay windows. -/
theorem dωStar_succ_le {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ)
    {dInf tStar : ℝ} (htStar : maxDelay τMat < tStar)
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hphase : ∀ t ≥ tStar, phaseDiam θ t ≤ dInf) (n : ℕ) :
    dωStar θ tStar (maxDelay τMat) (n + 1) ≤ dωStar θ tStar (maxDelay τMat) n := by
  by_cases hN : 0 < N
  · let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    obtain ⟨i, j, s, hs, t, ht, heq⟩ := exists_eq_dωStar hτ hsol htStar (n + 1)
    rw [heq]
    have hτ_nn : 0 ≤ maxDelay τMat := maxDelay_nonneg hτ
    have hle : tStar + ((n : ℝ) - 1) * maxDelay τMat ≤
        tStar + (((n + 1 : ℕ) : ℝ) - 1) * maxDelay τMat := by
      push_cast
      linarith
    exact lemma42_vel_sub_le_dωStar hτ hsol hκ htStar hdelay hphase n i j
      (hle.trans hs.1) (hle.trans ht.1)
  · have hN0 : N = 0 := by omega
    subst hN0
    simp only [dωStar, Nat.lt_irrefl, ↓reduceDIte, le_refl]

/-- Monotonicity `D_ω^*(n) ≤ D_ω^*(m)` whenever `m ≤ n`. -/
theorem dωStar_le_of_le {N : ℕ} {G : Digraph (Fin N)} {Ω : Fin N → ℝ} {κ : ℝ}
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ)
    {dInf tStar : ℝ} (htStar : maxDelay τMat < tStar)
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hphase : ∀ t ≥ tStar, phaseDiam θ t ≤ dInf) {m n : ℕ} (hmn : m ≤ n) :
    dωStar θ tStar (maxDelay τMat) n ≤ dωStar θ tStar (maxDelay τMat) m := by
  induction hmn with
  | refl => exact le_rfl
  | @step k _ ih =>
    exact (dωStar_succ_le hτ hsol hκ htStar hdelay hphase k).trans ih

/-! ### All-to-All Exponential Grönwall Estimates -/

private lemma adjIndicator_eq_one_of_isAllToAll {N : ℕ} {G : Digraph (Fin N)}
    (hG : IsAllToAll G) {i k : Fin N} (hne : k ≠ i) :
    adjIndicator G i k = 1 := by
  classical
  rw [adjIndicator_def, ite_eq_left (hG i k hne.symm)]

private lemma kuramotoVelDeriv_allToAll_eq {N : ℕ} {G : Digraph (Fin N)} (hG : IsAllToAll G)
    (κ : ℝ) (τMat : Fin N → Fin N → ℝ) (θ : Fin N → ℝ → ℝ) (i : Fin N) (t : ℝ) :
    kuramotoVelDeriv G κ τMat θ i t =
      (κ / ((N - 1 : ℕ) : ℝ)) *
        ∑ k ∈ Finset.univ.erase i,
          Real.cos (θ k (t - τMat i k) - θ i t) *
            (kuramotoVel θ k (t - τMat i k) - kuramotoVel θ i t) := by
  have hNm1 : (N : ℝ) - 1 = ((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (Fin.pos i), Nat.cast_one]
  rw [kuramotoVelDeriv_def, hNm1]
  congr 1
  rw [← Finset.sum_filter]
  refine Finset.sum_congr (by ext k; simp [Finset.mem_erase, and_comm]) fun k hk ↦ ?_
  rw [adjIndicator_eq_one_of_isAllToAll hG (Finset.mem_erase.mp hk).1, one_mul]

/-- Unified signed Grönwall bound on `σ * ω_i(t)` against any ceiling `B` on `σ * ω_k(r)` over
`[t_* + (n - 1) τ, ∞)`. Setting `σ = 1, B = M_n^*` gives the upper Grönwall bound and
`σ = -1, B = -m_n^*` gives the lower Grönwall bound. -/
private lemma signed_vel_gronwall_allToAll {N : ℕ} {G : Digraph (Fin N)} (hG : IsAllToAll G)
    {Ω : Fin N → ℝ} {κ : ℝ} {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat)
    {θ₀ θ : Fin N → ℝ → ℝ} (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ)
    {dInf tStar : ℝ} (htStar : maxDelay τMat < tStar)
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hphase : ∀ t ≥ tStar, phaseDiam θ t ≤ dInf) (n : ℕ) {σ B : ℝ}
    (hB : ∀ k : Fin N, ∀ r ≥ tStar + ((n : ℝ) - 1) * maxDelay τMat,
      σ * kuramotoVel θ k r ≤ B)
    (i : Fin N) {t₀ t : ℝ} (ht₀ : tStar + (n : ℝ) * maxDelay τMat ≤ t₀) (htt₀ : t₀ ≤ t) :
    σ * kuramotoVel θ i t ≤
      Real.exp (-κ * (t - t₀)) * (σ * kuramotoVel θ i t₀) +
        (1 - Real.exp (-κ * (t - t₀))) * B := by
  have ht₀_gt : maxDelay τMat < t₀ := (shifted_time_gt_maxDelay hτ htStar n).trans_le ht₀
  have hcont : ContinuousOn (fun s ↦ σ * kuramotoVel θ i s) (Set.Icc t₀ t) :=
    continuousOn_const.mul <| (continuousOn_kuramotoVel_Ioi hτ hsol i).mono fun s hs ↦ by
      simp only [Set.mem_Icc, Set.mem_Ioi] at hs ⊢
      linarith [maxDelay_nonneg hτ, hs.1]
  have hderiv : ∀ s ∈ Set.Ioo t₀ t,
      HasDerivAt (fun s ↦ σ * kuramotoVel θ i s)
        (σ * kuramotoVelDeriv G κ τMat θ i s) s := fun s hs ↦
    (hasDerivAt_kuramotoVel_of_maxDelay_lt hτ hsol i (ht₀_gt.trans hs.1)).const_mul σ
  refine exp_gronwall_upper hcont hderiv (fun s hs ↦ ?_) ⟨htt₀, le_rfl⟩
  have hs_ge_n : tStar + (n : ℝ) * maxDelay τMat ≤ s := ht₀.trans hs.1.le
  have hs_ge_prev : tStar + ((n : ℝ) - 1) * maxDelay τMat ≤ s := by
    linarith [maxDelay_nonneg hτ]
  have hs_star : tStar ≤ s := by
    have : 0 ≤ (n : ℝ) * maxDelay τMat := mul_nonneg (Nat.cast_nonneg n) (maxDelay_nonneg hτ)
    linarith
  have hs_tau : maxDelay τMat ≤ s := ht₀_gt.le.trans hs.1.le
  have hB_sub_nn : 0 ≤ B - σ * kuramotoVel θ i s := sub_nonneg.mpr (hB i s hs_ge_prev)
  have hsum_le :
      ∑ k ∈ Finset.univ.erase i,
        Real.cos (θ k (s - τMat i k) - θ i s) *
          (σ * kuramotoVel θ k (s - τMat i k) - σ * kuramotoVel θ i s) ≤
        ((N - 1 : ℕ) : ℝ) * (B - σ * kuramotoVel θ i s) := by
    calc
      ∑ k ∈ Finset.univ.erase i, _
          ≤ ∑ _k ∈ Finset.univ.erase i, (B - σ * kuramotoVel θ i s) := by
            refine Finset.sum_le_sum fun k _ ↦ ?_
            have hcos_nn : 0 ≤ Real.cos (θ k (s - τMat i k) - θ i s) :=
              (xiStar_pos Ω hκ hτ (phaseDiam_nonneg θ s |>.trans (hphase s hs_star))
                hdelay).le.trans
                (xiStar_le_cos_delayed_sub hτ hsol hκ hdelay hs_tau (hphase s hs_star) k i i)
            have hdel_ge : tStar + ((n : ℝ) - 1) * maxDelay τMat ≤ s - τMat i k := by
              linarith [le_maxDelay τMat i k, hs_ge_n]
            have hdiff : σ * kuramotoVel θ k (s - τMat i k) - σ * kuramotoVel θ i s ≤
                B - σ * kuramotoVel θ i s := sub_le_sub_right (hB k _ hdel_ge) _
            exact (mul_le_mul_of_nonneg_left hdiff hcos_nn).trans
              ((mul_le_mul_of_nonneg_right (Real.cos_le_one _) hB_sub_nn).trans_eq (one_mul _))
      _ = ((N - 1 : ℕ) : ℝ) * (B - σ * kuramotoVel θ i s) := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
              Finset.card_fin, nsmul_eq_mul]
  rw [kuramotoVelDeriv_allToAll_eq hG κ τMat θ i s]
  have hrewrite :
      σ * ((κ / ((N - 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.univ.erase i,
          Real.cos (θ k (s - τMat i k) - θ i s) *
            (kuramotoVel θ k (s - τMat i k) - kuramotoVel θ i s)) =
        (κ / ((N - 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.univ.erase i,
          Real.cos (θ k (s - τMat i k) - θ i s) *
            (σ * kuramotoVel θ k (s - τMat i k) - σ * kuramotoVel θ i s) := by
    rw [mul_left_comm, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hrewrite]
  calc
    (κ / ((N - 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.univ.erase i, _
        ≤ (κ / ((N - 1 : ℕ) : ℝ)) * (((N - 1 : ℕ) : ℝ) * (B - σ * kuramotoVel θ i s)) :=
          mul_le_mul_of_nonneg_left hsum_le (div_nonneg hκ (Nat.cast_nonneg _))
    _ ≤ κ * (B - σ * kuramotoVel θ i s) := by
          rcases eq_or_ne ((N - 1 : ℕ) : ℝ) 0 with hd | hd
          · rw [hd, div_zero, zero_mul]
            exact mul_nonneg hκ hB_sub_nn
          · rw [← mul_assoc, div_mul_cancel₀ _ hd]

private lemma vel_gronwall_upper_allToAll {N : ℕ} {G : Digraph (Fin N)} (hG : IsAllToAll G)
    {Ω : Fin N → ℝ} {κ : ℝ} {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat)
    {θ₀ θ : Fin N → ℝ → ℝ} (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ)
    {dInf tStar : ℝ} (htStar : maxDelay τMat < tStar)
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hphase : ∀ t ≥ tStar, phaseDiam θ t ≤ dInf) (n : ℕ) (i : Fin N) {t₀ t : ℝ}
    (ht₀ : tStar + (n : ℝ) * maxDelay τMat ≤ t₀) (htt₀ : t₀ ≤ t) :
    kuramotoVel θ i t ≤
      Real.exp (-κ * (t - t₀)) * kuramotoVel θ i t₀ +
        (1 - Real.exp (-κ * (t - t₀))) * allToAllMaxVel τMat θ tStar n := by
  have h := signed_vel_gronwall_allToAll hG hτ hsol hκ htStar hdelay hphase n
    (σ := 1) (B := allToAllMaxVel τMat θ tStar n)
    (fun k r hr ↦ by
      simpa using (vel_mem_allToAll_bounds hτ hsol hκ htStar hdelay hphase n k hr).2)
    i ht₀ htt₀
  linarith

private lemma vel_gronwall_lower_allToAll {N : ℕ} {G : Digraph (Fin N)} (hG : IsAllToAll G)
    {Ω : Fin N → ℝ} {κ : ℝ} {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat)
    {θ₀ θ : Fin N → ℝ → ℝ} (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ)
    {dInf tStar : ℝ} (htStar : maxDelay τMat < tStar)
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hphase : ∀ t ≥ tStar, phaseDiam θ t ≤ dInf) (n : ℕ) (i : Fin N) {t₀ t : ℝ}
    (ht₀ : tStar + (n : ℝ) * maxDelay τMat ≤ t₀) (htt₀ : t₀ ≤ t) :
    Real.exp (-κ * (t - t₀)) * kuramotoVel θ i t₀ +
        (1 - Real.exp (-κ * (t - t₀))) * allToAllMinVel τMat θ tStar n ≤
      kuramotoVel θ i t := by
  have h := signed_vel_gronwall_allToAll hG hτ hsol hκ htStar hdelay hphase n
    (σ := -1) (B := -allToAllMinVel τMat θ tStar n)
    (fun k r hr ↦ by
      linarith [(vel_mem_allToAll_bounds hτ hsol hκ htStar hdelay hphase n k hr).1])
    i ht₀ htt₀
  linarith

/-- Exponential velocity-difference estimate: in an all-to-all digraph, for all `n : ℕ`,
`i, j : Fin N`, and `t ≥ t₀ ≥ t_* + n τ`,
`ω_i(t) - ω_j(t) ≤ exp(-κ (t - t₀)) (ω_i(t₀) - ω_j(t₀)) + (1 - exp(-κ (t - t₀))) D_ω^*(n)`. -/
theorem lemma43_vel_sub_exp {N : ℕ} {G : Digraph (Fin N)} (hG : IsAllToAll G)
    {Ω : Fin N → ℝ} {κ : ℝ} {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat)
    {θ₀ θ : Fin N → ℝ → ℝ} (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ)
    {dInf tStar : ℝ} (htStar : maxDelay τMat < tStar)
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hphase : ∀ t ≥ tStar, phaseDiam θ t ≤ dInf) (n : ℕ) (i j : Fin N) {t₀ t : ℝ}
    (ht₀ : tStar + (n : ℝ) * maxDelay τMat ≤ t₀) (htt₀ : t₀ ≤ t) :
    kuramotoVel θ i t - kuramotoVel θ j t ≤
      Real.exp (-κ * (t - t₀)) * (kuramotoVel θ i t₀ - kuramotoVel θ j t₀) +
        (1 - Real.exp (-κ * (t - t₀))) * dωStar θ tStar (maxDelay τMat) n := by
  have hi := vel_gronwall_upper_allToAll hG hτ hsol hκ htStar hdelay hphase n i ht₀ htt₀
  have hj := vel_gronwall_lower_allToAll hG hτ hsol hκ htStar hdelay hphase n j ht₀ htt₀
  have hexp_le1 : Real.exp (-κ * (t - t₀)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith))
  have hmul := mul_le_mul_of_nonneg_left
    (allToAllMaxVel_sub_allToAllMinVel_le_dωStar hτ hsol htStar n) (sub_nonneg.mpr hexp_le1)
  linarith

private lemma exp_convex_mono_upper {κ a b w M : ℝ} (hκ : 0 ≤ κ) (hab : a ≤ b) (hw : w ≤ M) :
    Real.exp (-κ * a) * w + (1 - Real.exp (-κ * a)) * M ≤
      Real.exp (-κ * b) * w + (1 - Real.exp (-κ * b)) * M := by
  have hexp_le : Real.exp (-κ * b) ≤ Real.exp (-κ * a) := Real.exp_le_exp.mpr (by nlinarith)
  have hmul : (Real.exp (-κ * a) - Real.exp (-κ * b)) * (w - M) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hexp_le) (sub_nonpos.mpr hw)
  linarith

private lemma exp_convex_mono_lower {κ a b w m : ℝ} (hκ : 0 ≤ κ) (hab : a ≤ b) (hw : m ≤ w) :
    Real.exp (-κ * b) * w + (1 - Real.exp (-κ * b)) * m ≤
      Real.exp (-κ * a) * w + (1 - Real.exp (-κ * a)) * m := by
  have hexp_le : Real.exp (-κ * b) ≤ Real.exp (-κ * a) := Real.exp_le_exp.mpr (by nlinarith)
  have hmul : 0 ≤ (Real.exp (-κ * a) - Real.exp (-κ * b)) * (w - m) :=
    mul_nonneg (sub_nonneg.mpr hexp_le) (sub_nonneg.mpr hw)
  linarith

/-- Two-delay velocity-difference estimate: for all `n : ℕ`, `i, j : Fin N`, and
`s₀, t₀ ∈ [t_* + n τ, t_* + (n + 2) τ]`,
`ω_i(t_* + (n + 2) τ) - ω_j(t_* + (n + 2) τ) ≤`
`  exp(-2 κ τ) (ω_i(t₀) - ω_j(s₀)) + (1 - exp(-2 κ τ)) D_ω^*(n)`. -/
theorem lemma43_vel_sub_two_tau {N : ℕ} {G : Digraph (Fin N)} (hG : IsAllToAll G)
    {Ω : Fin N → ℝ} {κ : ℝ} {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat)
    {θ₀ θ : Fin N → ℝ → ℝ} (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ)
    {dInf tStar : ℝ} (htStar : maxDelay τMat < tStar)
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hphase : ∀ t ≥ tStar, phaseDiam θ t ≤ dInf) (n : ℕ) (i j : Fin N) {s₀ t₀ : ℝ}
    (hs₀ : s₀ ∈ Set.Icc (tStar + (n : ℝ) * maxDelay τMat)
      (tStar + ((n + 2 : ℕ) : ℝ) * maxDelay τMat))
    (ht₀ : t₀ ∈ Set.Icc (tStar + (n : ℝ) * maxDelay τMat)
      (tStar + ((n + 2 : ℕ) : ℝ) * maxDelay τMat)) :
    kuramotoVel θ i (tStar + ((n + 2 : ℕ) : ℝ) * maxDelay τMat) -
        kuramotoVel θ j (tStar + ((n + 2 : ℕ) : ℝ) * maxDelay τMat) ≤
      Real.exp (-2 * κ * maxDelay τMat) * (kuramotoVel θ i t₀ - kuramotoVel θ j s₀) +
        (1 - Real.exp (-2 * κ * maxDelay τMat)) * dωStar θ tStar (maxDelay τMat) n := by
  let τ := maxDelay τMat
  let T₂ := tStar + ((n + 2 : ℕ) : ℝ) * τ
  have hτ_nn : 0 ≤ τ := maxDelay_nonneg hτ
  have hi_gron := vel_gronwall_upper_allToAll hG hτ hsol hκ htStar hdelay hphase n i ht₀.1 ht₀.2
  have hj_gron := vel_gronwall_lower_allToAll hG hτ hsol hκ htStar hdelay hphase n j hs₀.1 hs₀.2
  have hi_le_M : kuramotoVel θ i t₀ ≤ allToAllMaxVel τMat θ tStar n :=
    (vel_mem_allToAll_bounds hτ hsol hκ htStar hdelay hphase n i (by linarith [ht₀.1])).2
  have hj_ge_m : allToAllMinVel τMat θ tStar n ≤ kuramotoVel θ j s₀ :=
    (vel_mem_allToAll_bounds hτ hsol hκ htStar hdelay hphase n j (by linarith [hs₀.1])).1
  have ht₀_len : T₂ - t₀ ≤ 2 * τ := by dsimp only [T₂, τ]; push_cast; linarith [ht₀.1]
  have hs₀_len : T₂ - s₀ ≤ 2 * τ := by dsimp only [T₂, τ]; push_cast; linarith [hs₀.1]
  have hi_step := hi_gron.trans (exp_convex_mono_upper hκ ht₀_len hi_le_M)
  have hj_step := (exp_convex_mono_lower hκ hs₀_len hj_ge_m).trans hj_gron
  have hexp_eq : Real.exp (-κ * (2 * τ)) = Real.exp (-2 * κ * τ) := by ring_nf
  rw [hexp_eq] at hi_step hj_step
  have hexp_le1 : Real.exp (-2 * κ * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hMm := mul_le_mul_of_nonneg_left
    (allToAllMaxVel_sub_allToAllMinVel_le_dωStar hτ hsol htStar n) (sub_nonneg.mpr hexp_le1)
  linarith

/-- One-window convex decay step for `D_ω^*`: for all `n : ℕ`,
`D_ω^*(n + 1) ≤ exp(-κ τ) d_ω(t_* + n τ) + (1 - exp(-κ τ)) D_ω^*(n)`. -/
theorem lemma44_dωStar_succ {N : ℕ} {G : Digraph (Fin N)} (hG : IsAllToAll G)
    {Ω : Fin N → ℝ} {κ : ℝ} {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat)
    {θ₀ θ : Fin N → ℝ → ℝ} (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) (hκ : 0 ≤ κ)
    {dInf tStar : ℝ} (htStar : maxDelay τMat < tStar)
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hphase : ∀ t ≥ tStar, phaseDiam θ t ≤ dInf) (n : ℕ) :
    dωStar θ tStar (maxDelay τMat) (n + 1) ≤
      Real.exp (-κ * maxDelay τMat) *
          velDiam (kuramotoVel θ) (tStar + (n : ℝ) * maxDelay τMat) +
        (1 - Real.exp (-κ * maxDelay τMat)) * dωStar θ tStar (maxDelay τMat) n := by
  let τ := maxDelay τMat
  let tₙ := tStar + (n : ℝ) * τ
  have hτ_nn : 0 ≤ τ := maxDelay_nonneg hτ
  have hexp_pos : 0 < Real.exp (-κ * τ) := Real.exp_pos _
  have hexp_le1 : Real.exp (-κ * τ) ≤ 1 :=
    Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) hτ_nn)
  by_cases hN : 0 < N
  · let _ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    obtain ⟨i₀, j₀, s₀, hs₀, t₀, ht₀, heq⟩ := exists_eq_dωStar hτ hsol htStar (n + 1)
    have h_pair : ∀ i j : Fin N, ∀ u v : ℝ,
        u ∈ Set.Icc (tStar + (((n + 1 : ℕ) : ℝ) - 1) * τ) (tStar + ((n + 1 : ℕ) : ℝ) * τ) →
        v ∈ Set.Icc (tStar + (((n + 1 : ℕ) : ℝ) - 1) * τ) (tStar + ((n + 1 : ℕ) : ℝ) * τ) →
        kuramotoVel θ i u - kuramotoVel θ j v ≤
          Real.exp (-κ * τ) * velDiam (kuramotoVel θ) tₙ +
            (1 - Real.exp (-κ * τ)) * dωStar θ tStar τ n := by
      intro i j u v hu hv
      have hu_ge : tₙ ≤ u := by dsimp only [tₙ, τ]; have h1 := hu.1; push_cast at h1; linarith
      have hv_ge : tₙ ≤ v := by dsimp only [tₙ, τ]; have h1 := hv.1; push_cast at h1; linarith
      have hu_len : u - tₙ ≤ τ := by dsimp only [tₙ, τ]; have h2 := hu.2; push_cast at h2; linarith
      have hv_len : v - tₙ ≤ τ := by dsimp only [tₙ, τ]; have h2 := hv.2; push_cast at h2; linarith
      have htₙ_prev : tStar + ((n : ℝ) - 1) * τ ≤ tₙ := by dsimp only [tₙ]; linarith
      have hi_le_M : kuramotoVel θ i tₙ ≤ allToAllMaxVel τMat θ tStar n :=
        (vel_mem_allToAll_bounds hτ hsol hκ htStar hdelay hphase n i htₙ_prev).2
      have hj_ge_m : allToAllMinVel τMat θ tStar n ≤ kuramotoVel θ j tₙ :=
        (vel_mem_allToAll_bounds hτ hsol hκ htStar hdelay hphase n j htₙ_prev).1
      have hi_step := (vel_gronwall_upper_allToAll hG hτ hsol hκ htStar hdelay hphase n i
        le_rfl hu_ge).trans (exp_convex_mono_upper hκ hu_len hi_le_M)
      have hj_step := (exp_convex_mono_lower hκ hv_len hj_ge_m).trans
        (vel_gronwall_lower_allToAll hG hτ hsol hκ htStar hdelay hphase n j le_rfl hv_ge)
      have hvd_mul := mul_le_mul_of_nonneg_left
        ((le_abs_self _).trans (abs_sub_le_velDiam (kuramotoVel θ) tₙ i j)) hexp_pos.le
      have hMm_mul := mul_le_mul_of_nonneg_left
        (allToAllMaxVel_sub_allToAllMinVel_le_dωStar hτ hsol htStar n) (sub_nonneg.mpr hexp_le1)
      linarith
    rw [heq]
    refine abs_le.mpr ⟨?_, h_pair i₀ j₀ s₀ t₀ hs₀ ht₀⟩
    linarith [h_pair j₀ i₀ t₀ s₀ ht₀ hs₀]
  · have hN0 : N = 0 := by omega
    subst hN0
    have hd1 : dωStar θ tStar (maxDelay τMat) (n + 1) = 0 := by
      rw [dωStar, dite_eq_right (Nat.lt_irrefl 0)]
    rw [hd1]
    exact add_nonneg (mul_nonneg hexp_pos.le (velDiam_nonneg _ _))
      (mul_nonneg (sub_nonneg.mpr hexp_le1) (dωStar_nonneg _ _ _ _))

/-! ### Strict Contraction Across Two Delay Windows -/

/-- Contraction factor
`C := max (1 - exp (-2 κ τ)) (1 - (ξ_* / (N - 1)) (1 - exp (-κ τ)))` governing two-window
velocity-diameter contraction in the all-to-all case. -/
noncomputable def allToAllContraction {N : ℕ} (Ω : Fin N → ℝ) (κ : ℝ)
    (τMat : Fin N → Fin N → ℝ) (dInf : ℝ) : ℝ :=
  let τ := maxDelay τMat
  max (1 - Real.exp (-2 * κ * τ))
    (1 - (xiStar Ω κ τMat dInf / ((N - 1 : ℕ) : ℝ)) * (1 - Real.exp (-κ * τ)))

/-- Definitional unfolding of `allToAllContraction`. -/
theorem allToAllContraction_def {N : ℕ} (Ω : Fin N → ℝ) (κ : ℝ) (τMat : Fin N → Fin N → ℝ)
    (dInf : ℝ) :
    allToAllContraction Ω κ τMat dInf =
      max (1 - Real.exp (-2 * κ * maxDelay τMat))
        (1 - (xiStar Ω κ τMat dInf / ((N - 1 : ℕ) : ℝ)) *
          (1 - Real.exp (-κ * maxDelay τMat))) :=
  rfl

/-- Strict `(0, 1)` membership of `allToAllContraction` when `2 ≤ N`, `0 < κ`, `0 < τ`,
`0 ≤ dInf`, and `dInf + R_ω τ < π / 2`. -/
theorem allToAllContraction_mem_Ioo {N : ℕ} (hN : 2 ≤ N) (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 < κ)
    {τMat : Fin N → Fin N → ℝ} (hτ : IsNonnegDelayMatrix τMat) (hτ_pos : 0 < maxDelay τMat)
    {dInf : ℝ} (hdInf : 0 ≤ dInf)
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2) :
    allToAllContraction Ω κ τMat dInf ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [allToAllContraction_def, Set.mem_Ioo]
  let τ := maxDelay τMat
  have hexp2_lt1 : Real.exp (-2 * κ * τ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hexp1_lt1 : Real.exp (-κ * τ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hxi_pos : 0 < xiStar Ω κ τMat dInf := xiStar_pos Ω hκ.le hτ hdInf hdelay
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  have hprod_pos :
      0 < (xiStar Ω κ τMat dInf / ((N - 1 : ℕ) : ℝ)) * (1 - Real.exp (-κ * τ)) :=
    mul_pos (div_pos hxi_pos hNm1_pos) (sub_pos.mpr hexp1_lt1)
  refine ⟨lt_of_lt_of_le (sub_pos.mpr hexp2_lt1) (le_max_left _ _), max_lt ?_ ?_⟩
  · linarith [Real.exp_pos (-2 * κ * τ)]
  · linarith

/-- Signed single-edge velocity-derivative bound: if `σ * ω_p(s) ≤ B`, `σ * ω_k(s - τ_{p k}) ≤ B`
for all `k`, and `q ≠ p`, then `σ * ω_p'(s)` is bounded above by
`(κ / (N - 1)) ξ_* (σ * ω_q(s - τ_{p q}) - B) + κ (B - σ * ω_p(s))`. -/
private lemma signed_velDeriv_single_edge_le {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    (hG : IsAllToAll G) {Ω : Fin N → ℝ} {κ : ℝ} (hκ : 0 < κ) {τMat : Fin N → Fin N → ℝ}
    (hτ : IsNonnegDelayMatrix τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) {dInf s : ℝ}
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hs_tau : maxDelay τMat ≤ s) (hphase_s : phaseDiam θ s ≤ dInf) {p q : Fin N} (hpq : q ≠ p)
    {σ B : ℝ} (hBp : σ * kuramotoVel θ p s ≤ B)
    (hBk : ∀ k : Fin N, σ * kuramotoVel θ k (s - τMat p k) ≤ B) :
    σ * kuramotoVelDeriv G κ τMat θ p s ≤
      (κ / ((N - 1 : ℕ) : ℝ)) * xiStar Ω κ τMat dInf *
          (σ * kuramotoVel θ q (s - τMat p q) - B) +
        κ * (B - σ * kuramotoVel θ p s) := by
  let ξs := xiStar Ω κ τMat dInf
  have hdInf_nn : 0 ≤ dInf := (phaseDiam_nonneg θ s).trans hphase_s
  have hxi_pos : 0 < ξs := xiStar_pos Ω hκ.le hτ hdInf_nn hdelay
  have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
  rw [kuramotoVelDeriv_allToAll_eq hG κ τMat θ p s]
  have hrewrite :
      σ * ((κ / ((N - 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.univ.erase p,
          Real.cos (θ k (s - τMat p k) - θ p s) *
            (kuramotoVel θ k (s - τMat p k) - kuramotoVel θ p s)) =
        (κ / ((N - 1 : ℕ) : ℝ)) * ∑ k ∈ Finset.univ.erase p,
          Real.cos (θ k (s - τMat p k) - θ p s) *
            (σ * kuramotoVel θ k (s - τMat p k) - σ * kuramotoVel θ p s) := by
    rw [mul_left_comm, Finset.mul_sum]
    exact congrArg _ (Finset.sum_congr rfl fun _ _ ↦ by ring)
  rw [hrewrite]
  have hterm : ∀ k ∈ Finset.univ.erase p,
      Real.cos (θ k (s - τMat p k) - θ p s) *
          (σ * kuramotoVel θ k (s - τMat p k) - σ * kuramotoVel θ p s) ≤
        ξs * (σ * kuramotoVel θ k (s - τMat p k) - B) +
          (B - σ * kuramotoVel θ p s) := by
    intro k _
    have hcos_ge : ξs ≤ Real.cos (θ k (s - τMat p k) - θ p s) :=
      xiStar_le_cos_delayed_sub hτ hsol hκ.le hdelay hs_tau hphase_s k p p
    have hsplit :
        Real.cos (θ k (s - τMat p k) - θ p s) *
            (σ * kuramotoVel θ k (s - τMat p k) - σ * kuramotoVel θ p s) =
          Real.cos (θ k (s - τMat p k) - θ p s) *
              (σ * kuramotoVel θ k (s - τMat p k) - B) +
            Real.cos (θ k (s - τMat p k) - θ p s) *
              (B - σ * kuramotoVel θ p s) := by ring
    rw [hsplit]
    exact add_le_add (mul_le_mul_of_nonpos_right hcos_ge (sub_nonpos.mpr (hBk k)))
      ((mul_le_mul_of_nonneg_right (Real.cos_le_one _) (sub_nonneg.mpr hBp)).trans_eq (one_mul _))
  have hsum := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_erase_of_mem (Finset.mem_univ p), Finset.card_fin, nsmul_eq_mul] at hsum
  have hq_mem : q ∈ Finset.univ.erase p := Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ q⟩
  have hdrop :
      ∑ k ∈ Finset.univ.erase p, (σ * kuramotoVel θ k (s - τMat p k) - B) ≤
        σ * kuramotoVel θ q (s - τMat p q) - B := by
    rw [← Finset.add_sum_erase _ _ hq_mem]
    have hrest : ∑ k ∈ (Finset.univ.erase p).erase q,
        (σ * kuramotoVel θ k (s - τMat p k) - B) ≤ 0 :=
      Finset.sum_nonpos fun k _ ↦ sub_nonpos.mpr (hBk k)
    linarith
  have hsum2 :
      ∑ k ∈ Finset.univ.erase p,
          Real.cos (θ k (s - τMat p k) - θ p s) *
            (σ * kuramotoVel θ k (s - τMat p k) - σ * kuramotoVel θ p s) ≤
        ξs * (σ * kuramotoVel θ q (s - τMat p q) - B) +
          ((N - 1 : ℕ) : ℝ) * (B - σ * kuramotoVel θ p s) :=
    hsum.trans (add_le_add_left (mul_le_mul_of_nonneg_left hdrop hxi_pos.le) _)
  have hmul := mul_le_mul_of_nonneg_left hsum2 (div_nonneg hκ.le hNm1_pos.le)
  have hrhs :
      (κ / ((N - 1 : ℕ) : ℝ)) *
          (ξs * (σ * kuramotoVel θ q (s - τMat p q) - B) +
            ((N - 1 : ℕ) : ℝ) * (B - σ * kuramotoVel θ p s)) =
        (κ / ((N - 1 : ℕ) : ℝ)) * ξs * (σ * kuramotoVel θ q (s - τMat p q) - B) +
          κ * (B - σ * kuramotoVel θ p s) := by
    field_simp [hNm1_pos.ne']
  exact hmul.trans_eq hrhs

/-- Strict two-delay contraction: for `2 ≤ N`, an all-to-all digraph `G`, `0 < κ`,
`0 < maxDelay τMat`, `0 ≤ dInf`, `maxDelay τMat < tStar`, `dInf + R_ω τ < π / 2`, and
`phaseDiam θ t ≤ dInf` for `t ≥ tStar`, the constant `C := allToAllContraction Ω κ τMat dInf` lies
in `(0, 1)` and satisfies `velDiam (kuramotoVel θ) (tStar + n * τ) ≤ C * dωStar θ tStar τ (n - 2)`
for all `n ≥ 2`. -/
theorem lemma45_dω_le_mul_dωStar {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)} (hG : IsAllToAll G)
    {Ω : Fin N → ℝ} {κ : ℝ} (hκ : 0 < κ) {τMat : Fin N → Fin N → ℝ}
    (hτ : IsNonnegDelayMatrix τMat) (hτ_pos : 0 < maxDelay τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) {dInf tStar : ℝ}
    (hdInf : 0 ≤ dInf) (htStar : maxDelay τMat < tStar)
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hphase : ∀ t ≥ tStar, phaseDiam θ t ≤ dInf) :
    allToAllContraction Ω κ τMat dInf ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ n : ℕ, 2 ≤ n →
        velDiam (kuramotoVel θ) (tStar + (n : ℝ) * maxDelay τMat) ≤
          allToAllContraction Ω κ τMat dInf *
            dωStar θ tStar (maxDelay τMat) (n - 2) := by
  have hC_mem := allToAllContraction_mem_Ioo hN Ω hκ hτ hτ_pos hdInf hdelay
  refine ⟨hC_mem, fun n hn ↦ ?_⟩
  let τ := maxDelay τMat
  let C := allToAllContraction Ω κ τMat dInf
  let m : ℕ := n - 2
  have hn_eq : n = m + 2 := by omega
  let Tₙ := tStar + (n : ℝ) * τ
  let Tₘ := tStar + (m : ℝ) * τ
  let Tₘ₁ := tStar + ((m + 1 : ℕ) : ℝ) * τ
  have hTₙ_eq : Tₙ = tStar + ((m + 2 : ℕ) : ℝ) * τ := by dsimp only [Tₙ]; rw [hn_eq]
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  by_cases hd0 : velDiam (kuramotoVel θ) Tₙ = 0
  · rw [hd0]
    exact mul_nonneg hC_mem.1.le (dωStar_nonneg _ _ _ _)
  · have hd_pos : 0 < velDiam (kuramotoVel θ) Tₙ :=
      lt_of_le_of_ne (velDiam_nonneg _ _) (Ne.symm hd0)
    obtain ⟨i₀, j₀, hij_abs⟩ := exists_eq_velDiam (kuramotoVel θ) Tₙ
    obtain ⟨i, j, hij_eq, hij_pos⟩ :
        ∃ i j : Fin N, velDiam (kuramotoVel θ) Tₙ =
          kuramotoVel θ i Tₙ - kuramotoVel θ j Tₙ ∧
          0 < kuramotoVel θ i Tₙ - kuramotoVel θ j Tₙ := by
      rcases le_or_gt (kuramotoVel θ j₀ Tₙ) (kuramotoVel θ i₀ Tₙ) with hle | hgt
      · have heq : velDiam (kuramotoVel θ) Tₙ =
            kuramotoVel θ i₀ Tₙ - kuramotoVel θ j₀ Tₙ := by
          rw [hij_abs, abs_of_nonneg (sub_nonneg.mpr hle)]
        exact ⟨i₀, j₀, heq, heq ▸ hd_pos⟩
      · have heq : velDiam (kuramotoVel θ) Tₙ =
            kuramotoVel θ j₀ Tₙ - kuramotoVel θ i₀ Tₙ := by
          rw [hij_abs, abs_sub_comm, abs_of_pos (sub_pos.mpr hgt)]
        exact ⟨j₀, i₀, heq, heq ▸ hd_pos⟩
    have hne_ij : i ≠ j := fun heq ↦ by subst heq; linarith
    by_cases hcase1 : ∃ t₀ ∈ Set.Icc Tₘ Tₙ, ∃ s₀ ∈ Set.Icc Tₘ Tₙ,
        kuramotoVel θ i t₀ - kuramotoVel θ j s₀ < 0
    · obtain ⟨t₀, ht₀, s₀, hs₀, hneg⟩ := hcase1
      have ht₀' : t₀ ∈ Set.Icc Tₘ (tStar + ((m + 2 : ℕ) : ℝ) * τ) := hTₙ_eq ▸ ht₀
      have hs₀' : s₀ ∈ Set.Icc Tₘ (tStar + ((m + 2 : ℕ) : ℝ) * τ) := hTₙ_eq ▸ hs₀
      have hl2 := lemma43_vel_sub_two_tau hG hτ hsol hκ.le htStar hdelay hphase m i j hs₀' ht₀'
      rw [← hTₙ_eq, ← hij_eq] at hl2
      have hexp_neg : Real.exp (-2 * κ * τ) * (kuramotoVel θ i t₀ - kuramotoVel θ j s₀) < 0 :=
        mul_neg_of_pos_of_neg (Real.exp_pos _) hneg
      have hle1 : velDiam (kuramotoVel θ) Tₙ ≤
          (1 - Real.exp (-2 * κ * τ)) * dωStar θ tStar τ m := by linarith
      have hmax1 : 1 - Real.exp (-2 * κ * τ) ≤ C := by
        rw [show C = allToAllContraction Ω κ τMat dInf from rfl, allToAllContraction_def]
        exact le_max_left _ _
      exact hle1.trans (mul_le_mul_of_nonneg_right hmax1 (dωStar_nonneg _ _ _ _))
    · push Not at hcase1
      let M₁ := allToAllMaxVel τMat θ tStar (m + 1)
      let m₁ := allToAllMinVel τMat θ tStar (m + 1)
      let ξs := xiStar Ω κ τMat dInf
      have hxi_pos : 0 < ξs := xiStar_pos Ω hκ.le hτ hdInf hdelay
      have hNm1_pos : (0 : ℝ) < ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N - 1)
      have hNm1_ge1 : (1 : ℝ) ≤ ((N - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ N - 1)
      have hxi_div_le1 : ξs / ((N - 1 : ℕ) : ℝ) ≤ 1 :=
        (div_le_one hNm1_pos).mpr ((xiStar_le_one Ω κ τMat dInf).trans hNm1_ge1)
      have hTₘ₁_gt : maxDelay τMat < Tₘ₁ := shifted_time_gt_maxDelay hτ htStar (m + 1)
      have hTₘ₁_le_Tₙ : Tₘ₁ ≤ Tₙ := by
        rw [hTₙ_eq]; dsimp only [Tₘ₁]; push_cast; linarith [hτ_pos.le]
      let g : ℝ → ℝ := fun s ↦ kuramotoVel θ i s - kuramotoVel θ j s
      let g' : ℝ → ℝ := fun s ↦
        kuramotoVelDeriv G κ τMat θ i s - kuramotoVelDeriv G κ τMat θ j s
      have hg_cont : ContinuousOn g (Set.Icc Tₘ₁ Tₙ) := by
        have hc : ∀ k, ContinuousOn (kuramotoVel θ k) (Set.Icc Tₘ₁ Tₙ) := fun k ↦
          (continuousOn_kuramotoVel_Ioi hτ hsol k).mono fun s hs ↦ by
            simp only [Set.mem_Icc, Set.mem_Ioi] at hs ⊢
            linarith [maxDelay_nonneg hτ, hs.1]
        exact (hc i).sub (hc j)
      have hg_deriv : ∀ s ∈ Set.Ioo Tₘ₁ Tₙ, HasDerivAt g (g' s) s := fun s hs ↦
        (hasDerivAt_kuramotoVel_of_maxDelay_lt hτ hsol i (hTₘ₁_gt.trans hs.1)).sub
          (hasDerivAt_kuramotoVel_of_maxDelay_lt hτ hsol j (hTₘ₁_gt.trans hs.1))
      have hg_ineq : ∀ s ∈ Set.Ioo Tₘ₁ Tₙ,
          g' s ≤ κ * ((1 - ξs / ((N - 1 : ℕ) : ℝ)) * (M₁ - m₁) - g s) := by
        intro s hs
        have hs_prev1 : tStar + (((m + 1 : ℕ) : ℝ) - 1) * τ ≤ s := by
          dsimp only [Tₘ₁] at hs; push_cast at hs ⊢; linarith [hs.1, hτ_pos.le]
        have hs_star : tStar ≤ s := by
          dsimp only [Tₘ₁] at hs
          have : 0 ≤ ((m + 1 : ℕ) : ℝ) * τ := mul_nonneg (Nat.cast_nonneg _) hτ_pos.le
          linarith [hs.1]
        have hs_tau : τ ≤ s := hTₘ₁_gt.le.trans hs.1.le
        have hdel_ge : ∀ a b : Fin N,
            tStar + (((m + 1 : ℕ) : ℝ) - 1) * τ ≤ s - τMat a b := fun a b ↦ by
          have h1 : Tₘ₁ ≤ s := hs.1.le
          dsimp only [Tₘ₁] at h1; push_cast at h1 ⊢; linarith [le_maxDelay τMat a b]
        have hdel_mem_Icc : ∀ a b : Fin N, s - τMat a b ∈ Set.Icc Tₘ Tₙ := fun a b ↦ by
          refine ⟨?_, by linarith [hs.2.le, hτ.2 a b]⟩
          have h1 := hdel_ge a b; dsimp only [Tₘ]; push_cast at h1; linarith
        have hS1 := signed_velDeriv_single_edge_le hN hG hκ hτ hsol hdelay hs_tau
          (hphase s hs_star) hne_ij.symm (σ := 1) (B := M₁)
          (by simpa using (vel_mem_allToAll_bounds hτ hsol hκ.le htStar hdelay hphase
            (m + 1) i hs_prev1).2)
          (fun k ↦ by simpa using (vel_mem_allToAll_bounds hτ hsol hκ.le htStar hdelay hphase
            (m + 1) k (hdel_ge i k)).2)
        have hS2 := signed_velDeriv_single_edge_le hN hG hκ hτ hsol hdelay hs_tau
          (hphase s hs_star) hne_ij (σ := -1) (B := -m₁)
          (by linarith [(vel_mem_allToAll_bounds hτ hsol hκ.le htStar hdelay hphase
            (m + 1) j hs_prev1).1])
          (fun k ↦ by linarith [(vel_mem_allToAll_bounds hτ hsol hκ.le htStar hdelay hphase
            (m + 1) k (hdel_ge j k)).1])
        have hcross_nonpos :
            kuramotoVel θ j (s - τMat i j) - kuramotoVel θ i (s - τMat j i) ≤ 0 := by
          linarith [hcase1 (s - τMat j i) (hdel_mem_Icc j i) (s - τMat i j) (hdel_mem_Icc i j)]
        have hc_pos : 0 ≤ (κ / ((N - 1 : ℕ) : ℝ)) * ξs := by positivity
        have hcross_step := mul_nonpos_of_nonneg_of_nonpos hc_pos hcross_nonpos
        dsimp only [g', g, ξs] at hS1 hS2 hcross_step ⊢
        have halg :
            (κ / ((N - 1 : ℕ) : ℝ)) * ξs * (1 * kuramotoVel θ j (s - τMat i j) - M₁) +
                κ * (M₁ - 1 * kuramotoVel θ i s) +
                ((κ / ((N - 1 : ℕ) : ℝ)) * ξs *
                    (-1 * kuramotoVel θ i (s - τMat j i) - -m₁) +
                  κ * (-m₁ - -1 * kuramotoVel θ j s)) =
              κ * ((1 - ξs / ((N - 1 : ℕ) : ℝ)) * (M₁ - m₁) -
                (kuramotoVel θ i s - kuramotoVel θ j s)) +
                (κ / ((N - 1 : ℕ) : ℝ)) * ξs *
                  (kuramotoVel θ j (s - τMat i j) - kuramotoVel θ i (s - τMat j i)) := by
          ring
        linarith
      have hgron := exp_gronwall_upper hg_cont hg_deriv hg_ineq ⟨hTₘ₁_le_Tₙ, le_rfl⟩
      have hlen : Tₙ - Tₘ₁ = τ := by rw [hTₙ_eq]; dsimp only [Tₘ₁]; push_cast; ring
      rw [hlen] at hgron
      have hexp_pos : 0 < Real.exp (-κ * τ) := Real.exp_pos _
      have hexp_le1 : Real.exp (-κ * τ) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hTₘ₁_prev : tStar + ((m : ℝ) - 1) * τ ≤ Tₘ₁ := by
        dsimp only [Tₘ₁]; push_cast; linarith [hτ_pos.le]
      have hg_Tₘ₁_le : g Tₘ₁ ≤ dωStar θ tStar τ m :=
        (le_abs_self _).trans
          (lemma42_vel_sub_le_dωStar hτ hsol hκ.le htStar hdelay hphase m i j
            hTₘ₁_prev hTₘ₁_prev)
      have hMm₁_le : M₁ - m₁ ≤ dωStar θ tStar τ m :=
        (allToAllMaxVel_sub_allToAllMinVel_le_dωStar hτ hsol htStar (m + 1)).trans
          (dωStar_succ_le hτ hsol hκ.le htStar hdelay hphase m)
      have hcoeff_nn : 0 ≤ (1 - Real.exp (-κ * τ)) * (1 - ξs / ((N - 1 : ℕ) : ℝ)) :=
        mul_nonneg (sub_nonneg.mpr hexp_le1) (sub_nonneg.mpr hxi_div_le1)
      have hterm1 := mul_le_mul_of_nonneg_left hg_Tₘ₁_le hexp_pos.le
      have hterm2 := mul_le_mul_of_nonneg_left hMm₁_le hcoeff_nn
      have hle2 : velDiam (kuramotoVel θ) Tₙ ≤
          (1 - (ξs / ((N - 1 : ℕ) : ℝ)) * (1 - Real.exp (-κ * τ))) *
            dωStar θ tStar τ m := by
        dsimp only [g] at hgron hterm1
        linarith [hij_eq]
      have hmax2 : 1 - (ξs / ((N - 1 : ℕ) : ℝ)) * (1 - Real.exp (-κ * τ)) ≤ C := by
        rw [show C = allToAllContraction Ω κ τMat dInf from rfl, allToAllContraction_def]
        exact le_max_right _ _
      exact hle2.trans (mul_le_mul_of_nonneg_right hmax2 (dωStar_nonneg _ _ _ _))

/-! ### Exponential Frequency Synchronization -/

private lemma velDiam_le_exp_of_ge_tStar_sub_tau {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)}
    {Ω : Fin N → ℝ} {κ : ℝ} (hκ : 0 < κ) {τMat : Fin N → Fin N → ℝ}
    (hτ : IsNonnegDelayMatrix τMat) (hτ_pos : 0 < maxDelay τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) {dInf tStar Ctilde : ℝ}
    (htStar : maxDelay τMat < tStar)
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hphase : ∀ t ≥ tStar, phaseDiam θ t ≤ dInf)
    (hCtilde_pos : 0 < Ctilde) (hCtilde_lt1 : Ctilde < 1)
    (hpow3 : ∀ k : ℕ, dωStar θ tStar (maxDelay τMat) (3 * k) ≤
      Ctilde ^ k * dωStar θ tStar (maxDelay τMat) 0) :
    let τ := maxDelay τMat
    let gamma := Real.log (1 / Ctilde) / (3 * τ)
    0 < gamma ∧
      ∀ t ≥ tStar - τ,
        velDiam (kuramotoVel θ) t ≤
          Real.exp (gamma * (tStar + 2 * τ)) * dωStar θ tStar τ 0 *
            Real.exp (-gamma * t) := by
  let τ := maxDelay τMat
  let gamma : ℝ := Real.log (1 / Ctilde) / (3 * τ)
  have h1div_gt1 : 1 < 1 / Ctilde := (one_lt_div hCtilde_pos).mpr hCtilde_lt1
  have hgamma_pos : 0 < gamma := div_pos (Real.log_pos h1div_gt1) (by positivity)
  have hCtilde_eq_exp : Ctilde = Real.exp (-3 * τ * gamma) := by
    have harg : -3 * τ * gamma = -Real.log (1 / Ctilde) := by
      dsimp only [gamma]
      have h3τ_ne : (3 * τ : ℝ) ≠ 0 := by positivity
      calc
        -3 * τ * (Real.log (1 / Ctilde) / (3 * τ))
            = -(3 * τ * (Real.log (1 / Ctilde) / (3 * τ))) := by ring
        _ = -Real.log (1 / Ctilde) := by rw [mul_div_cancel₀ _ h3τ_ne]
    rw [harg, Real.exp_neg, Real.exp_log (by positivity), one_div, inv_inv]
  have hpow_exp : ∀ k : ℕ, Ctilde ^ k = Real.exp (-3 * (k : ℝ) * τ * gamma) := fun k ↦ by
    rw [hCtilde_eq_exp, ← Real.exp_nat_mul]
    congr 1
    ring
  refine ⟨hgamma_pos, fun t ht ↦ ?_⟩
  let x : ℝ := (t - (tStar - τ)) / (3 * τ)
  have hx_nn : 0 ≤ x := div_nonneg (sub_nonneg.mpr ht) (by positivity)
  let k : ℕ := ⌊x⌋₊
  have hk_le : (k : ℝ) ≤ x := Nat.floor_le hx_nn
  have hx_lt : x < (k : ℝ) + 1 := Nat.lt_floor_add_one x
  have ht_lo : tStar + ((3 * k : ℕ) : ℝ) * τ - τ ≤ t := by
    have hmul : (k : ℝ) * (3 * τ) ≤ t - (tStar - τ) :=
      (le_div_iff₀ (by positivity : 0 < 3 * τ)).mp hk_le
    push_cast
    linarith
  have ht_hi : t ≤ tStar + ((3 * k : ℕ) : ℝ) * τ + 2 * τ := by
    have hmul : t - (tStar - τ) < ((k : ℝ) + 1) * (3 * τ) :=
      (div_lt_iff₀ (by positivity : 0 < 3 * τ)).mp hx_lt
    push_cast
    linarith
  let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
  obtain ⟨i, j, hij⟩ := exists_eq_velDiam (kuramotoVel θ) t
  have ht_prev : tStar + (((3 * k : ℕ) : ℝ) - 1) * τ ≤ t := by linarith
  have hij_le := lemma42_vel_sub_le_dωStar hτ hsol hκ.le htStar hdelay hphase
    (3 * k) i j ht_prev ht_prev
  have hd_le : velDiam (kuramotoVel θ) t ≤
      Real.exp (-3 * (k : ℝ) * τ * gamma) * dωStar θ tStar τ 0 := by
    rw [hij]
    exact hij_le.trans ((hpow3 k).trans_eq (by rw [hpow_exp]))
  have hexp_bound :
      Real.exp (-3 * (k : ℝ) * τ * gamma) ≤
        Real.exp (gamma * (tStar + 2 * τ)) * Real.exp (-gamma * t) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    have hlin : t - (tStar + 2 * τ) ≤ 3 * (k : ℝ) * τ := by
      push_cast at ht_hi
      linarith
    nlinarith
  calc
    velDiam (kuramotoVel θ) t
        ≤ Real.exp (-3 * (k : ℝ) * τ * gamma) * dωStar θ tStar τ 0 := hd_le
    _ ≤ (Real.exp (gamma * (tStar + 2 * τ)) * Real.exp (-gamma * t)) *
          dωStar θ tStar τ 0 :=
          mul_le_mul_of_nonneg_right hexp_bound (dωStar_nonneg _ _ _ _)
    _ = Real.exp (gamma * (tStar + 2 * τ)) * dωStar θ tStar τ 0 *
          Real.exp (-gamma * t) := by ring

/-- Exponential complete frequency synchronization in the all-to-all connected case: for `2 ≤ N`,
an all-to-all connected digraph `G`, positive coupling `κ > 0`, a valid Kuramoto delay matrix
`τMat`, and any global Kuramoto solution in the small-initial-diameter confinement regime, the
velocity diameter `velDiam (kuramotoVel θ)` decays exponentially fast on `[0, ∞)` and the system
achieves complete frequency synchronization. -/
theorem theorem_main1 {N : ℕ} (hN : 2 ≤ N) {G : Digraph (Fin N)} (hG : IsAllToAll G)
    (Ω : Fin N → ℝ) {κ : ℝ} (hκ : 0 < κ) {τMat : Fin N → Fin N → ℝ}
    (hτ : IsKuramotoDelayMatrix G τMat) {θ₀ θ : Fin N → ℝ → ℝ}
    (hsol : IsKuramotoSolution G Ω κ τMat θ₀ θ) {ζ ξ dInf η : ℝ}
    (hD0ζ : initPhaseDiam θ₀ (maxDelay τMat) < ζ) (hζξ : ζ < ξ) (hξ : ξ < Real.pi)
    (hdInf_pos : 0 < dInf) (hdInf_lt : dInf < min (Real.pi / 2) (phaseDiam θ 0))
    (hη :
      max (1 / Real.sin ξ)
        (max (1 / Real.cos (velBound Ω κ * maxDelay τMat)) (2 / (1 - ζ / ξ))) < η)
    (htan :
      Real.tan (velBound Ω κ * maxDelay τMat) <
        (1 - 2 / η) * dInf /
          ((1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) * 2 *
            ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ))
    (hdelay : dInf + velBound Ω κ * maxDelay τMat < Real.pi / 2)
    (hκ_low :
      (1 + ζ / (ζ - initPhaseDiam θ₀ (maxDelay τMat))) *
        ((natFreqDiam Ω + 2 * κ * Real.sin (velBound Ω κ * maxDelay τMat)) *
          ((N - 1 : ℕ) : ℝ) * kuramotoC N η ξ /
          (2 * Real.cos (velBound Ω κ * maxDelay τMat))) *
        (1 / ((1 - 2 / η) * dInf)) < κ) :
    ∃ C > 0, ∃ gamma > 0,
      (∀ t ≥ 0, velDiam (kuramotoVel θ) t ≤ C * Real.exp (-gamma * t)) ∧
      IsCompleteFreqSync (kuramotoVel θ) := by
  have hsc : G.IsStronglyConnected := hG.isStronglyConnected
  have hτ_nn_mat : IsNonnegDelayMatrix τMat := hτ.1
  have hτ_pos : 0 < maxDelay τMat := maxDelay_pos_of_isStronglyConnected hN hsc hτ
  let τ := maxDelay τMat
  obtain ⟨tStar, htStar_max, hphase⟩ := diam_phase_small hN hsc Ω hκ hτ_nn_mat hsol
    hD0ζ hζξ hξ hdInf_pos hdInf_lt hη htan hdelay hκ_low
  have htStar_2τ : 2 * τ < tStar := (le_max_right 1 (2 * τ)).trans_lt htStar_max
  have htStar_gt : τ < tStar := by linarith
  obtain ⟨hC₀_mem, hL45⟩ := lemma45_dω_le_mul_dωStar hN hG hκ hτ_nn_mat hτ_pos hsol
    hdInf_pos.le htStar_gt hdelay hphase
  let C₀ := allToAllContraction Ω κ τMat dInf
  let Ctilde : ℝ := 1 - Real.exp (-κ * τ) * (1 - C₀)
  have hexp_pos : 0 < Real.exp (-κ * τ) := Real.exp_pos _
  have hexp_lt1 : Real.exp (-κ * τ) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
  have hCtilde_pos : 0 < Ctilde := by
    have : Real.exp (-κ * τ) * (1 - C₀) < 1 * 1 :=
      mul_lt_mul'' hexp_lt1 (by linarith [hC₀_mem.1]) hexp_pos.le (by linarith [hC₀_mem.2])
    dsimp only [Ctilde]
    linarith
  have hCtilde_lt1 : Ctilde < 1 := by
    have : 0 < Real.exp (-κ * τ) * (1 - C₀) := mul_pos hexp_pos (by linarith [hC₀_mem.2])
    dsimp only [Ctilde]
    linarith
  have hpow3 : ∀ k : ℕ, dωStar θ tStar τ (3 * k) ≤ Ctilde ^ k * dωStar θ tStar τ 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h44 := lemma44_dωStar_succ hG hτ_nn_mat hsol hκ.le htStar_gt hdelay hphase
        (3 * k + 2)
      have h45 := hL45 (3 * k + 2) (by omega)
      have hmono := dωStar_le_of_le hτ_nn_mat hsol hκ.le htStar_gt hdelay hphase
        (by omega : 3 * k ≤ 3 * k + 2)
      have heq1 : 3 * k + 2 + 1 = 3 * (k + 1) := by omega
      have heq2 : 3 * k + 2 - 2 = 3 * k := by omega
      rw [heq1] at h44
      rw [heq2] at h45
      have hstep : dωStar θ tStar τ (3 * (k + 1)) ≤ Ctilde * dωStar θ tStar τ (3 * k) := by
        have h1 := mul_le_mul_of_nonneg_left h45 hexp_pos.le
        have h2 := mul_le_mul_of_nonneg_left hmono (sub_nonneg.mpr hexp_lt1.le)
        dsimp only [Ctilde, C₀, τ] at h44 h1 h2 ⊢
        linarith
      exact hstep.trans ((mul_le_mul_of_nonneg_left ih hCtilde_pos.le).trans_eq
        (by rw [pow_succ']; ring))
  obtain ⟨hgamma_pos, htail⟩ := velDiam_le_exp_of_ge_tStar_sub_tau hN hκ hτ_nn_mat hτ_pos
    hsol htStar_gt hdelay hphase hCtilde_pos hCtilde_lt1 hpow3
  let gamma : ℝ := Real.log (1 / Ctilde) / (3 * τ)
  let B_init : ℝ := max (velDiam (kuramotoVel θ) 0) (2 * velBound Ω κ)
  have hB_init_pos : 0 < B_init :=
    lt_of_lt_of_le (mul_pos two_pos (velBound_pos Ω hκ)) (le_max_right _ _)
  let C : ℝ := max (B_init * Real.exp (gamma * tStar))
    (Real.exp (gamma * (tStar + 2 * τ)) * dωStar θ tStar τ 0)
  have hC_pos : 0 < C :=
    lt_of_lt_of_le (mul_pos hB_init_pos (Real.exp_pos _)) (le_max_left _ _)
  have hbound_all : ∀ t ≥ 0, velDiam (kuramotoVel θ) t ≤ C * Real.exp (-gamma * t) := by
    intro t ht
    rcases lt_or_ge t (tStar - τ) with ht_early | ht_late
    · have hdiam_B : velDiam (kuramotoVel θ) t ≤ B_init := by
        rcases eq_or_lt_of_le ht with rfl | ht_pos
        · exact le_max_left _ _
        · let _ : Nonempty (Fin N) := ⟨⟨0, by omega⟩⟩
          obtain ⟨i, j, hij⟩ := exists_eq_velDiam (kuramotoVel θ) t
          have hi := abs_vel_le_velBound hsol hκ.le i ht_pos
          have hj := abs_vel_le_velBound hsol hκ.le j ht_pos
          rw [hij]
          exact ((abs_sub _ _).trans (by linarith)).trans (le_max_right _ _)
      have hexp_ge1 : 1 ≤ Real.exp (gamma * (tStar - t)) :=
        Real.one_le_exp (mul_nonneg hgamma_pos.le (sub_nonneg.mpr (by linarith)))
      have hsplit : Real.exp (gamma * (tStar - t)) =
          Real.exp (gamma * tStar) * Real.exp (-gamma * t) := by
        rw [← Real.exp_add]; congr 1; ring
      calc
        velDiam (kuramotoVel θ) t ≤ B_init * 1 :=
          (mul_one _).symm.trans_le (mul_le_mul_of_nonneg_right hdiam_B zero_le_one)
        _ ≤ B_init * Real.exp (gamma * (tStar - t)) :=
              mul_le_mul_of_nonneg_left hexp_ge1 hB_init_pos.le
        _ = (B_init * Real.exp (gamma * tStar)) * Real.exp (-gamma * t) := by
              rw [hsplit, mul_assoc]
        _ ≤ C * Real.exp (-gamma * t) :=
              mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    · exact (htail t ht_late).trans
        (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)
  refine ⟨C, hC_pos, gamma, hgamma_pos, hbound_all, ?_⟩
  rw [isCompleteFreqSync_iff]
  have hlim_exp : Tendsto (fun t : ℝ ↦ C * Real.exp (-gamma * t)) atTop (𝓝 0) := by
    have hexp0 : Tendsto (fun t : ℝ ↦ Real.exp (-gamma * t)) atTop (𝓝 0) :=
      Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id)
    simpa only [mul_zero] using tendsto_const_nhds.mul hexp0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim_exp
    (Eventually.of_forall fun t ↦ velDiam_nonneg _ t)
    (eventually_ge_atTop (0 : ℝ) |>.mono fun t ht ↦ hbound_all t ht)

end Papers.arxiv_2406_01703
