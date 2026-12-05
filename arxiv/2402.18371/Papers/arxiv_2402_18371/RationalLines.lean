module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Shigeki Akiyama, Paul Großkopf, Benoît Loridant,
and Wolfgang Steiner, "Intersecting the Twin dragon with rational lines", arXiv:2402.18371 (v1),
https://arxiv.org/abs/2402.18371v1. Original paper copyright (c) 2024 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Dynamics.IteratedFunctionSystem.HomogeneousGraphDirected.MauldinWilliams
public import Papers.arxiv_2402_18371.Boundary

import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Rational Line Intersections of the Knuth Twin Dragon and Boundary Hausdorff Dimension

This module formalizes Section 2 of Shigeki Akiyama, Paul Großkopf, Benoît Loridant, and Wolfgang
Steiner, *Intersecting the Twin dragon with rational lines* (`arXiv:2402.18371v1`): the Hausdorff
dimension of the Knuth Twin Dragon $\mathcal{K}$ and its boundary $\partial \mathcal{K}$, closure
of Büchi-recognizable $\omega$-languages under intersection when one automaton has all states
accepting, the finite-state base-$(-4)$ Büchi automaton (`NBA`) recognizing $\mathcal{K} \cap
\Delta_{p,q,r}$ for $p, q, r \in \mathbb{Z}$, the Mauldin–Williams compact piece invariance and
algebraic-integer dimension formula for $\partial \mathcal{K} \cap \Delta_{p,q,r}$, and the main
theorem that $\dim_H(\partial \mathcal{K} \cap \Delta_{p,q,r}) \neq \mathfrak{s} - 1$ for all
rational lines.

## Main declarations

All declarations reside in `namespace Papers.arxiv_2402_18371`:

* **Hausdorff dimension of $\mathcal{K}$ and $\partial \mathcal{K}$**:
  `negFourCoding_eq_homCodingMap`, `dimH_twinDragon`,
  `hasBoundedWalkHitMultiplicity_boundaryAutomatonNegFour`, `dimH_frontier_twinDragon`.
* **Intersection of Büchi-recognizable $\omega$-languages**:
  `isBuchiRecognizable_inter_of_accept_eq_univ`.
* **Rational-line Büchi automaton $\mathcal{A}_{p,q,r}$ (`NBA`)**:
  `lineBoundConst`, `lineBoundConst_nonneg`, `lineStateFinset`, `mem_lineStateFinset_iff`,
  `lineBuchiAutomaton`, `lineBuchiAutomaton_start`, `lineBuchiAutomaton_accept`,
  `mem_lineBuchiAutomaton_step_iff`, `hasDeterministicTransitions_lineBuchiAutomaton`,
  `mem_language_lineBuchiAutomaton_iff`, `twinDragon_inter_planarLine_eq_image_language`,
  `exists_buchiAutomaton_twinDragon_inter_planarLine`.
* **Boundary intersection pieces, Mauldin–Williams dimension, and non-equality to
  $\mathfrak{s} - 1$**:
  `frontier_twinDragon_inter_planarLine_eq_image_prod`, `lineBoundaryPiece`,
  `isCompact_lineBoundaryPiece`, `iUnion_image_lineBoundaryPiece_subset`,
  `hasBoundedWalkHitMultiplicity_prod_line_boundary`,
  `exists_isIntegral_dimH_frontier_twinDragon_inter_planarLine`,
  `dimH_frontier_twinDragon_inter_planarLine_ne`,
  `dimH_frontier_twinDragon_inter_planarLine_ne_sub_one`,
  `nonempty_frontier_twinDragon_inter_planarLine_zero`.

## Source correspondence

* `arXiv:2402.18371v1`, Section 1 (lines 53–57) and Section 2 (line 216):
  `dimH_twinDragon`, `dimH_frontier_twinDragon`.
* `arXiv:2402.18371v1`, Section 2, Lemma 2.3 (`\label{lem:intersecbuechi}`, lines 142–152):
  `isBuchiRecognizable_inter_of_accept_eq_univ`.
* `arXiv:2402.18371v1`, Section 2, Theorem 2.4 (`\label{thm:intersecbuechi}`,
  lines 156–188): `lineBoundConst`, `lineStateFinset`, `lineBuchiAutomaton`,
  `mem_language_lineBuchiAutomaton_iff`, `twinDragon_inter_planarLine_eq_image_language`,
  `exists_buchiAutomaton_twinDragon_inter_planarLine`.
* `arXiv:2402.18371v1`, Section 2, Theorem 2.5 (`\label{t:Hd}`, lines 190–217) and Remark 2.6
  (`\label{rem:MW}`, lines 219–233): `lineBoundaryPiece`, `isCompact_lineBoundaryPiece`,
  `iUnion_image_lineBoundaryPiece_subset`,
  `exists_isIntegral_dimH_frontier_twinDragon_inter_planarLine`,
  `dimH_frontier_twinDragon_inter_planarLine_ne`,
  `dimH_frontier_twinDragon_inter_planarLine_ne_sub_one`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2402_18371

open scoped Pointwise ENNReal NNReal Topology

/-! ### Section 1: Radix-$(-4)$ Coding Bridge and Boundary Dimension -/

private lemma norm_negFour_complex : ‖(-4 : ℂ)‖ = 4 := by norm_num

private lemma one_lt_norm_negFour_complex : (1 : ℝ) < ‖(-4 : ℂ)‖ := by
  rw [norm_negFour_complex]; norm_num

private lemma isContractingSimilarity_negFour (a : twinDragonDigits) :
    Dynamics.IsContractingSimilarity (1 / 4)
      (Dynamics.radixSimilarityBranch (-4 : ℂ) (fun b : twinDragonDigits ↦ (b : ℂ)) a) := by
  have h := Dynamics.isContractingSimilarity_radixSimilarityBranch
    one_lt_norm_negFour_complex (fun b : twinDragonDigits ↦ (b : ℂ)) a
  rwa [norm_negFour_complex, ← one_div] at h

/-- `negFourCoding` coincides with the homogeneous radix-$(-4)$ similarity coding map over
`twinDragonDigits`. -/
theorem negFourCoding_eq_homCodingMap :
    negFourCoding =
      Dynamics.homCodingMap
        (Dynamics.radixSimilarityBranch (-4 : ℂ) (fun b : twinDragonDigits ↦ (b : ℂ))) := by
  funext b
  rw [negFourCoding_def, negFourSeries_def,
    (Dynamics.homCodingMap_radixSimilarityBranch_eq_tsum one_lt_norm_negFour_complex
      (fun d : twinDragonDigits ↦ (d : ℂ)) b).2]

/-- The Knuth Twin Dragon $\mathcal{K} \subset \mathbb{C}$ has Hausdorff dimension $2$. -/
theorem dimH_twinDragon : dimH twinDragon = 2 := by
  rw [Real.dimH_of_nonempty_interior nonempty_interior_twinDragon, Complex.finrank_real_complex]
  norm_num

/-- The base-$(-4)$ boundary Büchi automaton `boundaryAutomatonNegFour` satisfies bounded walk-hit
multiplicity under the radix-$(-4)$ similarity system on $\mathcal{D}$. -/
theorem hasBoundedWalkHitMultiplicity_boundaryAutomatonNegFour :
    Dynamics.HasBoundedWalkHitMultiplicity
      (Dynamics.radixSimilarityBranch (-4 : ℂ) (fun b : twinDragonDigits ↦ (b : ℂ)))
      (1 / 4) boundaryAutomatonNegFour := by
  have h := Dynamics.hasBoundedWalkHitMultiplicity_complex_gaussian_coDet
    isCoDeterministic_boundaryAutomatonNegFour one_lt_norm_negFour_complex
    (fun b : twinDragonDigits ↦ (b : ℂ)) ⟨-4, 0, by simp⟩
    (fun d ↦ isGaussianInt_iff.mp (isGaussianInt_of_mem_twinDragonDigits d.prop))
    (fun m ↦ by simpa only [← levelNegFourSum_def] using injective_levelNegFourSum m)
  rwa [norm_negFour_complex, ← one_div] at h

/-- Exact Hausdorff dimension of the topological boundary $\partial \mathcal{K}$ of the Knuth Twin
Dragon: $\dim_H(\partial \mathcal{K}) = \mathfrak{s} = \frac{\log \lambda}{\log \sqrt{2}}$. -/
theorem dimH_frontier_twinDragon :
    dimH (frontier twinDragon) = ENNReal.ofReal twinDragonBoundaryDim := by
  borelize ℂ
  rw [frontier_twinDragon_eq_image_negFour, negFourCoding_eq_homCodingMap,
    Dynamics.dimH_language_eq_of_isIrreducible (by norm_num : (0 : ℝ) < 1 / 4)
      (by norm_num : (1 / 4 : ℝ) < 1) isContractingSimilarity_negFour
      boundaryAutomatonNegFour_accept (boundaryAutomatonNegFour_start ▸ Set.univ_nonempty)
      isIrreducible_adjacencyMatrix_boundaryAutomatonNegFour
      hasBoundedWalkHitMultiplicity_boundaryAutomatonNegFour,
    perronRoot_boundaryAutomatonNegFour, show (1 : ℝ) / (1 / 4) = 4 by norm_num,
    ← twinDragonBoundaryDim_eq_log_pow_four_div_log_four]

/-! ### Section 2: Intersection of Büchi-Recognizable $\omega$-Languages -/

/-- If two finite-state Büchi automata over the same alphabet satisfy that at least one has all
states accepting, then the intersection of their $\omega$-languages is Büchi-recognizable. -/
theorem isBuchiRecognizable_inter_of_accept_eq_univ {A Q₁ Q₂ : Type*}
    [Finite Q₁] [Finite Q₂] (A₁ : NBA A Q₁) (A₂ : NBA A Q₂)
    (h : A₁.accept = Set.univ ∨ A₂.accept = Set.univ) :
    NBA.IsBuchiRecognizable (A₁.language ∩ A₂.language) := by
  classical
  let _ : Fintype Q₁ := Fintype.ofFinite Q₁
  let _ : Fintype Q₂ := Fintype.ofFinite Q₂
  let e : Q₁ × Q₂ ≃ Fin (Fintype.card (Q₁ × Q₂)) := Fintype.equivFin (Q₁ × Q₂)
  let P := A₁.prod A₂
  let A' : NBA A (Fin (Fintype.card (Q₁ × Q₂))) :=
    { step := fun q a ↦ {q' | e.symm q' ∈ P.step (e.symm q) a}
      start := {q | e.symm q ∈ P.start}
      accept := {q | e.symm q ∈ P.accept} }
  have hlang : A'.language = P.language := by
    ext w
    simp only [NBA.mem_language_iff, NBA.accepts_def, NBA.acceptsFrom_def, NBA.isRunFrom_def,
      NBA.isAcceptingRun_def]
    constructor
    · rintro ⟨q, hq, r, ⟨hr0, hstep⟩, hacc⟩
      exact ⟨e.symm q, hq, fun n ↦ e.symm (r n), ⟨congrArg e.symm hr0, hstep⟩, hacc⟩
    · rintro ⟨q, hq, r, ⟨hr0, hstep⟩, hacc⟩
      refine ⟨e q, by simpa [A'] using hq, fun n ↦ e (r n),
        ⟨congrArg e hr0, fun k ↦ by simpa [A'] using hstep k⟩, fun i ↦ ?_⟩
      obtain ⟨j, hj, hmem⟩ := hacc i
      exact ⟨j, hj, by simpa [A'] using hmem⟩
  exact (NBA.isBuchiRecognizable_iff _).mpr
    ⟨Fin (Fintype.card (Q₁ × Q₂)), inferInstance, A',
      hlang.trans (NBA.language_prod_of_accept_eq_univ h)⟩

/-! ### Section 3: Rational-Line Büchi Automaton and Intersection Characterization -/

/-- The state-bound constant
$c(p, q) = \frac{1}{3} \max_{b \in \mathcal{D}} |p\,\mathrm{Re}(b) + q\,\mathrm{Im}(b)|$ for
integer line parameters $p, q \in \mathbb{Z}$. -/
noncomputable def lineBoundConst (p q : ℤ) : ℝ :=
  ((twinDragonDigits.image (fun b : ℂ ↦ |(p : ℝ) * b.re + (q : ℝ) * b.im|)).max'
    (by simp [twinDragonDigits_def])) / 3

theorem lineBoundConst_def (p q : ℤ) :
    lineBoundConst p q =
      ((twinDragonDigits.image (fun b : ℂ ↦ |(p : ℝ) * b.re + (q : ℝ) * b.im|)).max'
        (by simp [twinDragonDigits_def])) / 3 := rfl

/-- For all $p, q \in \mathbb{Z}$, the state-bound constant `lineBoundConst p q` is nonnegative. -/
theorem lineBoundConst_nonneg (p q : ℤ) : 0 ≤ lineBoundConst p q := by
  rw [lineBoundConst_def]
  refine div_nonneg ?_ (by norm_num)
  have hmem : (0 : ℂ) ∈ twinDragonDigits := by simp [twinDragonDigits_def]
  have hle := Finset.le_max' _ _
    (Finset.mem_image_of_mem (fun b : ℂ ↦ |(p : ℝ) * b.re + (q : ℝ) * b.im|) hmem)
  simpa using hle

private lemma abs_digit_lin_le_three_mul_lineBoundConst (p q : ℤ) (b : twinDragonDigits) :
    |(p : ℝ) * (b : ℂ).re + (q : ℝ) * (b : ℂ).im| ≤ 3 * lineBoundConst p q := by
  rw [lineBoundConst_def, mul_div_cancel₀ _ (by norm_num : (3 : ℝ) ≠ 0)]
  exact Finset.le_max' _ _
    (Finset.mem_image_of_mem (fun d : ℂ ↦ |(p : ℝ) * d.re + (q : ℝ) * d.im|) b.prop)

/-- The finite integer state set $Q = \{s \in \mathbb{Z} : |s| \le c(p, q)\} \cup \{-r\}$ of the
Büchi automaton recognizing $\mathcal{K} \cap \Delta_{p,q,r}$ in base $-4$. -/
noncomputable def lineStateFinset (p q r : ℤ) : Finset ℤ :=
  insert (-r) (Finset.Icc (-⌊lineBoundConst p q⌋) ⌊lineBoundConst p q⌋)

theorem lineStateFinset_def (p q r : ℤ) :
    lineStateFinset p q r =
      insert (-r) (Finset.Icc (-⌊lineBoundConst p q⌋) ⌊lineBoundConst p q⌋) := rfl

@[simp, grind =]
theorem mem_lineStateFinset_iff {p q r s : ℤ} :
    s ∈ lineStateFinset p q r ↔ |(s : ℝ)| ≤ lineBoundConst p q ∨ s = -r := by
  rw [lineStateFinset_def, Finset.mem_insert, Finset.mem_Icc, Or.comm]
  refine or_congr_left ?_
  rw [abs_le]
  constructor
  · rintro ⟨h1, h2⟩
    have hfl : (⌊lineBoundConst p q⌋ : ℝ) ≤ lineBoundConst p q := Int.floor_le _
    have h1' : -(⌊lineBoundConst p q⌋ : ℝ) ≤ (s : ℝ) := by exact_mod_cast h1
    have h2' : (s : ℝ) ≤ (⌊lineBoundConst p q⌋ : ℝ) := by exact_mod_cast h2
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h1, h2⟩
    have h1' : -s ≤ ⌊lineBoundConst p q⌋ :=
      Int.le_floor.mpr (by push_cast; linarith)
    exact ⟨by omega, Int.le_floor.mpr h2⟩

/-- The finite-state Büchi automaton over `twinDragonDigits` with state set
`lineStateFinset p q r`, initial state $-r$, all states accepting, and transitions
$s \xrightarrow{b} s'$ whenever $s' = p\,\mathrm{Re}(b) + q\,\mathrm{Im}(b) - 4s$. -/
noncomputable def lineBuchiAutomaton (p q r : ℤ) :
    NBA twinDragonDigits (lineStateFinset p q r) where
  step := fun st b ↦ {st' | ((st' : ℤ) : ℝ) =
    (p : ℝ) * (b : ℂ).re + (q : ℝ) * (b : ℂ).im - 4 * ((st : ℤ) : ℝ)}
  start := {⟨-r, mem_lineStateFinset_iff.mpr (Or.inr rfl)⟩}
  accept := Set.univ

theorem lineBuchiAutomaton_def (p q r : ℤ) :
    lineBuchiAutomaton p q r =
      { step := fun st b ↦ {st' | ((st' : ℤ) : ℝ) =
          (p : ℝ) * (b : ℂ).re + (q : ℝ) * (b : ℂ).im - 4 * ((st : ℤ) : ℝ)}
        start := {⟨-r, mem_lineStateFinset_iff.mpr (Or.inr rfl)⟩}
        accept := Set.univ } := rfl

@[simp]
theorem lineBuchiAutomaton_start (p q r : ℤ) :
    (lineBuchiAutomaton p q r).start =
      {⟨-r, mem_lineStateFinset_iff.mpr (Or.inr rfl)⟩} := rfl

@[simp]
theorem lineBuchiAutomaton_accept (p q r : ℤ) :
    (lineBuchiAutomaton p q r).accept = Set.univ := rfl

@[simp, grind =]
theorem mem_lineBuchiAutomaton_step_iff {p q r : ℤ}
    {st st' : lineStateFinset p q r} {b : twinDragonDigits} :
    st' ∈ (lineBuchiAutomaton p q r).step st b ↔
      ((st' : ℤ) : ℝ) =
        (p : ℝ) * (b : ℂ).re + (q : ℝ) * (b : ℂ).im - 4 * ((st : ℤ) : ℝ) := Iff.rfl

/-- For all $p, q, r \in \mathbb{Z}$, `lineBuchiAutomaton p q r` has deterministic transitions. -/
theorem hasDeterministicTransitions_lineBuchiAutomaton (p q r : ℤ) :
    (lineBuchiAutomaton p q r).HasDeterministicTransitions := by
  rw [NBA.hasDeterministicTransitions_def]
  intro s b s₁ h₁ s₂ h₂
  rw [mem_lineBuchiAutomaton_step_iff] at h₁ h₂
  exact Subtype.ext (Int.cast_injective (α := ℝ) (h₁.trans h₂.symm))

private noncomputable def digitLinInt (p q : ℤ) (d : twinDragonDigits) : ℤ :=
  p * ⌊(d : ℂ).re⌋ + q * ⌊(d : ℂ).im⌋

private lemma cast_digitLinInt (p q : ℤ) (d : twinDragonDigits) :
    ((digitLinInt p q d : ℤ) : ℝ) = (p : ℝ) * (d : ℂ).re + (q : ℝ) * (d : ℂ).im := by
  rcases isGaussianInt_iff.mp (isGaussianInt_of_mem_twinDragonDigits d.prop) with ⟨u, v, huv⟩
  have hre : (d : ℂ).re = (u : ℝ) := by simp [huv]
  have him : (d : ℂ).im = (v : ℝ) := by simp [huv]
  simp [digitLinInt, hre, him]

private noncomputable def lineSeqInt (p q r : ℤ) (b : ℕ → twinDragonDigits) : ℕ → ℤ
  | 0 => -r
  | n + 1 => digitLinInt p q (b n) - 4 * lineSeqInt p q r b n

private lemma lineSeqInt_div_pow (p q r : ℤ) (b : ℕ → twinDragonDigits) (n : ℕ) :
    ((lineSeqInt p q r b n : ℤ) : ℝ) / (-4 : ℝ) ^ n =
      -(r : ℝ) + ∑ k ∈ Finset.range n,
        ((p : ℝ) * (b k : ℂ).re + (q : ℝ) * (b k : ℂ).im) / (-4 : ℝ) ^ (k + 1) := by
  induction n with
  | zero => simp [lineSeqInt]
  | succ n ih =>
    have hstep : ((lineSeqInt p q r b (n + 1) : ℤ) : ℝ) =
        (p : ℝ) * (b n : ℂ).re + (q : ℝ) * (b n : ℂ).im -
          4 * ((lineSeqInt p q r b n : ℤ) : ℝ) := by
      simp [lineSeqInt, cast_digitLinInt]
    have hne : (-4 : ℝ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    rw [hstep, Finset.sum_range_succ, ← add_assoc, ← ih]
    rw [show (-4 : ℝ) ^ (n + 1) = (-4 : ℝ) * (-4 : ℝ) ^ n from pow_succ' (-4 : ℝ) n]
    field_simp [hne]
    ring

private lemma hasSum_digit_lin_negFourCoding (p q : ℝ) (b : ℕ → twinDragonDigits) :
    HasSum (fun k : ℕ ↦ (p * (b k : ℂ).re + q * (b k : ℂ).im) / (-4 : ℝ) ^ (k + 1))
      (p * (negFourCoding b).re + q * (negFourCoding b).im) := by
  have hsum : HasSum (fun k : ℕ ↦ (b k : ℂ) / (-4 : ℂ) ^ (k + 1)) (negFourCoding b) := by
    rw [negFourCoding_def, negFourSeries_def]
    exact (summable_negFourSeries fun k ↦ (b k).prop).hasSum
  have hcast : ∀ k : ℕ, (-4 : ℂ) ^ (k + 1) = (((-4 : ℝ) ^ (k + 1) : ℝ) : ℂ) := fun k ↦ by
    push_cast; rfl
  have hre : HasSum (fun k : ℕ ↦ (b k : ℂ).re / (-4 : ℝ) ^ (k + 1)) (negFourCoding b).re := by
    convert Complex.hasSum_re hsum using 1
    ext k; rw [hcast k, Complex.div_ofReal_re]
  have him : HasSum (fun k : ℕ ↦ (b k : ℂ).im / (-4 : ℝ) ^ (k + 1)) (negFourCoding b).im := by
    convert Complex.hasSum_im hsum using 1
    ext k; rw [hcast k, Complex.div_ofReal_im]
  convert (hre.mul_left p).add (him.mul_left q) using 1
  ext k; ring

private lemma three_mul_sum_quarter_pow (M : ℕ) :
    3 * (∑ i ∈ Finset.range M, (1 / 4 : ℝ) ^ (i + 1)) = 1 - (1 / 4 : ℝ) ^ M := by
  induction M with
  | zero => simp
  | succ M ih => rw [Finset.sum_range_succ, pow_succ]; linarith

/-- A base-$(-4)$ digit stream $b : \mathbb{N} \to \mathcal{D}$ belongs to the $\omega$-language of
`lineBuchiAutomaton p q r` if and only if its base-$(-4)$ evaluation lies on the rational line
$\Delta_{p,q,r}$. -/
theorem mem_language_lineBuchiAutomaton_iff (p q r : ℤ) (b : ℕ → twinDragonDigits) :
    b ∈ (lineBuchiAutomaton p q r).language ↔
      negFourCoding b ∈ planarLine (p : ℝ) (q : ℝ) (r : ℝ) := by
  let f : ℕ → ℝ := fun k ↦ ((p : ℝ) * (b k : ℂ).re + (q : ℝ) * (b k : ℂ).im) / (-4 : ℝ) ^ (k + 1)
  let S : ℝ := (p : ℝ) * (negFourCoding b).re + (q : ℝ) * (negFourCoding b).im
  have hf_sum : HasSum f S := hasSum_digit_lin_negFourCoding (p : ℝ) (q : ℝ) b
  have htend_seq : Filter.Tendsto
      (fun n : ℕ ↦ ((lineSeqInt p q r b n : ℤ) : ℝ) / (-4 : ℝ) ^ n)
      Filter.atTop (nhds (-(r : ℝ) + S)) := by
    have h1 := hf_sum.tendsto_sum_nat.const_add (-(r : ℝ))
    exact h1.congr fun n ↦ (lineSeqInt_div_pow p q r b n).symm
  rw [NBA.mem_language_iff_of_accept_eq_univ (lineBuchiAutomaton_accept p q r),
    mem_planarLine_iff]
  constructor
  · rintro ⟨R, hR0, hRpath⟩
    rw [lineBuchiAutomaton_start, Set.mem_singleton_iff] at hR0
    rw [NBA.isInfiniteRun_iff] at hRpath
    have hR_eq : ∀ n : ℕ, (R n : ℤ) = lineSeqInt p q r b n := fun n ↦ by
      induction n with
      | zero => exact congr_arg Subtype.val hR0
      | succ n ih =>
        have he := mem_lineBuchiAutomaton_step_iff.mp (hRpath n)
        rw [ih] at he
        have hcast_eq : ((R (n + 1) : ℤ) : ℝ) = ((lineSeqInt p q r b (n + 1) : ℤ) : ℝ) := by
          rw [he]; simp [lineSeqInt, cast_digitLinInt]
        exact Int.cast_injective hcast_eq
    let B : ℝ := max (lineBoundConst p q) |(r : ℝ)|
    have hB_nn : 0 ≤ B := le_max_of_le_right (abs_nonneg _)
    have hbdd : ∀ n : ℕ, |((lineSeqInt p q r b n : ℤ) : ℝ)| ≤ B := fun n ↦ by
      rw [← hR_eq n]
      rcases mem_lineStateFinset_iff.mp (R n).prop with hc | hr_eq
      · exact hc.trans (le_max_left _ _)
      · rw [hr_eq, Int.cast_neg, abs_neg]; exact le_max_right _ _
    have htend0 : Filter.Tendsto
        (fun n : ℕ ↦ ((lineSeqInt p q r b n : ℤ) : ℝ) / (-4 : ℝ) ^ n)
        Filter.atTop (nhds 0) := by
      refine squeeze_zero_norm' (a := fun n : ℕ ↦ B * (1 / 4 : ℝ) ^ n)
        (Filter.Eventually.of_forall fun n ↦ ?_) ?_
      · rw [Real.norm_eq_abs, abs_div, abs_pow, show |(-4 : ℝ)| = 4 by norm_num,
          div_eq_mul_inv, one_div, inv_pow]
        exact mul_le_mul_of_nonneg_right (hbdd n) (by positivity)
      · simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
          (by norm_num : (1 / 4 : ℝ) < 1)).const_mul B
    have hlim0 : -(r : ℝ) + S = 0 := tendsto_nhds_unique htend_seq htend0
    dsimp only [S] at hlim0
    linarith
  · intro hS_eq
    have htend0 : Filter.Tendsto
        (fun n : ℕ ↦ ((lineSeqInt p q r b n : ℤ) : ℝ) / (-4 : ℝ) ^ n)
        Filter.atTop (nhds 0) := by
      have h0 : -(r : ℝ) + S = 0 := by dsimp only [S]; linarith
      rwa [h0] at htend_seq
    have hmem_state : ∀ n : ℕ, lineSeqInt p q r b n ∈ lineStateFinset p q r := fun n ↦ by
      rw [mem_lineStateFinset_iff]
      left
      let a : ℝ := ((lineSeqInt p q r b n : ℤ) : ℝ) / (-4 : ℝ) ^ n
      have hdiff_le : ∀ M : ℕ,
          |a - ((lineSeqInt p q r b (n + M) : ℤ) : ℝ) / (-4 : ℝ) ^ (n + M)| ≤
            lineBoundConst p q / (4 : ℝ) ^ n := fun M ↦ by
        have hsub : a - ((lineSeqInt p q r b (n + M) : ℤ) : ℝ) / (-4 : ℝ) ^ (n + M) =
            -(∑ i ∈ Finset.range M, f (n + i)) := by
          dsimp only [a]
          rw [lineSeqInt_div_pow p q r b n, lineSeqInt_div_pow p q r b (n + M),
            Finset.sum_range_add]
          ring
        rw [hsub, abs_neg]
        calc |∑ i ∈ Finset.range M, f (n + i)|
            ≤ ∑ i ∈ Finset.range M, |f (n + i)| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ Finset.range M,
                (3 * lineBoundConst p q) / ((4 : ℝ) ^ n * (4 : ℝ) ^ (i + 1)) := by
              refine Finset.sum_le_sum fun i _ ↦ ?_
              dsimp only [f]
              rw [abs_div, abs_pow, show |(-4 : ℝ)| = 4 by norm_num,
                show n + i + 1 = n + (i + 1) by omega, pow_add]
              exact div_le_div_of_nonneg_right
                (abs_digit_lin_le_three_mul_lineBoundConst p q (b (n + i))) (by positivity)
          _ = (lineBoundConst p q / (4 : ℝ) ^ n) *
                (3 * ∑ i ∈ Finset.range M, (1 / 4 : ℝ) ^ (i + 1)) := by
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [one_div, inv_pow, div_eq_mul_inv, div_eq_mul_inv, mul_inv]
              ring
          _ ≤ (lineBoundConst p q / (4 : ℝ) ^ n) * 1 := by
              refine mul_le_mul_of_nonneg_left ?_
                (div_nonneg (lineBoundConst_nonneg p q) (by positivity))
              rw [three_mul_sum_quarter_pow M]
              linarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4) M]
          _ = lineBoundConst p q / (4 : ℝ) ^ n := mul_one _
      have htend_abs : Filter.Tendsto
          (fun M : ℕ ↦ |a - ((lineSeqInt p q r b (n + M) : ℤ) : ℝ) / (-4 : ℝ) ^ (n + M)|)
          Filter.atTop (nhds |a|) := by
        have hshift : Filter.Tendsto
            (fun M : ℕ ↦ ((lineSeqInt p q r b (n + M) : ℤ) : ℝ) / (-4 : ℝ) ^ (n + M))
            Filter.atTop (nhds 0) :=
          (htend0.comp (Filter.tendsto_add_atTop_nat n)).congr fun M ↦ by
            dsimp only [Function.comp_apply]; rw [Nat.add_comm]
        simpa using (tendsto_const_nhds.sub hshift).abs
      have ha_le : |a| ≤ lineBoundConst p q / (4 : ℝ) ^ n :=
        le_of_tendsto' htend_abs hdiff_le
      have ha_abs : |a| = |((lineSeqInt p q r b n : ℤ) : ℝ)| / (4 : ℝ) ^ n := by
        dsimp only [a]
        rw [abs_div, abs_pow, show |(-4 : ℝ)| = 4 by norm_num]
      rw [ha_abs, div_le_div_iff_of_pos_right (pow_pos (by norm_num : (0 : ℝ) < 4) n)] at ha_le
      exact ha_le
    let R : ℕ → lineStateFinset p q r := fun n ↦ ⟨lineSeqInt p q r b n, hmem_state n⟩
    refine ⟨R, ?_, ?_⟩
    · rw [lineBuchiAutomaton_start, Set.mem_singleton_iff]
      exact Subtype.ext rfl
    · rw [NBA.isInfiniteRun_iff]
      intro k
      rw [mem_lineBuchiAutomaton_step_iff]
      dsimp only [R]
      simp [lineSeqInt, cast_digitLinInt]

/-- For all $p, q, r \in \mathbb{Z}$, the intersection $\mathcal{K} \cap \Delta_{p,q,r}$ equals the
image under `negFourCoding` of `(lineBuchiAutomaton p q r).language`. -/
theorem twinDragon_inter_planarLine_eq_image_language (p q r : ℤ) :
    twinDragon ∩ planarLine (p : ℝ) (q : ℝ) (r : ℝ) =
      negFourCoding '' (lineBuchiAutomaton p q r).language := by
  ext z
  constructor
  · rintro ⟨hzK, hzL⟩
    rw [← range_negFourCoding] at hzK
    rcases hzK with ⟨b, rfl⟩
    exact ⟨b, (mem_language_lineBuchiAutomaton_iff p q r b).mpr hzL, rfl⟩
  · rintro ⟨b, hb, rfl⟩
    refine ⟨?_, (mem_language_lineBuchiAutomaton_iff p q r b).mp hb⟩
    rw [← range_negFourCoding]
    exact ⟨b, rfl⟩

/-- For every integer triple $p, q, r \in \mathbb{Z}$, there exists a finite-state Büchi automaton
over $\mathcal{D}$ whose $\omega$-language projects onto $\mathcal{K} \cap \Delta_{p,q,r}$ under
`negFourCoding`. -/
theorem exists_buchiAutomaton_twinDragon_inter_planarLine (p q r : ℤ) :
    ∃ (Q : Type) (_ : Fintype Q) (A : NBA twinDragonDigits Q),
      twinDragon ∩ planarLine (p : ℝ) (q : ℝ) (r : ℝ) = negFourCoding '' A.language :=
  ⟨lineStateFinset p q r, inferInstance, lineBuchiAutomaton p q r,
    twinDragon_inter_planarLine_eq_image_language p q r⟩

/-! ### Section 4: Boundary Pieces and Mauldin–Williams Dimension -/

/-- For all $p, q, r \in \mathbb{Z}$, the boundary intersection
$\partial \mathcal{K} \cap \Delta_{p,q,r}$ equals the image under `negFourCoding` of the
synchronous product automaton `(lineBuchiAutomaton p q r).prod boundaryAutomatonNegFour`. -/
theorem frontier_twinDragon_inter_planarLine_eq_image_prod (p q r : ℤ) :
    frontier twinDragon ∩ planarLine (p : ℝ) (q : ℝ) (r : ℝ) =
      negFourCoding ''
        ((lineBuchiAutomaton p q r).prod boundaryAutomatonNegFour).language := by
  rw [NBA.language_prod_of_accept_eq_univ
    (Or.inl (lineBuchiAutomaton_accept p q r))]
  ext z
  constructor
  · rintro ⟨hzF, hzL⟩
    rw [frontier_twinDragon_eq_image_negFour] at hzF
    rcases hzF with ⟨b, hbG, rfl⟩
    exact ⟨b, ⟨(mem_language_lineBuchiAutomaton_iff p q r b).mpr hzL, hbG⟩, rfl⟩
  · rintro ⟨b, ⟨hbA, hbG⟩, rfl⟩
    refine ⟨?_, (mem_language_lineBuchiAutomaton_iff p q r b).mp hbA⟩
    rw [frontier_twinDragon_eq_image_negFour]
    exact ⟨b, hbG, rfl⟩

/-- The compact Mauldin–Williams piece
$K_{s,g} = \Delta_{p,q,-s} \cap (\mathcal{K} \cap (\mathcal{K} + \{g\}))$ associated to an integer
line state $s \in \mathbb{Z}$ and neighbor index $g \in \mathrm{Fin}\, 6$. -/
noncomputable def lineBoundaryPiece (p q s : ℤ) (g : Fin 6) : Set ℂ :=
  planarLine (p : ℝ) (q : ℝ) (-(s : ℝ)) ∩
    (twinDragon ∩ (twinDragon + ({boundaryOffset g} : Set ℂ)))

theorem lineBoundaryPiece_def (p q s : ℤ) (g : Fin 6) :
    lineBoundaryPiece p q s g =
      planarLine (p : ℝ) (q : ℝ) (-(s : ℝ)) ∩
        (twinDragon ∩ (twinDragon + ({boundaryOffset g} : Set ℂ))) := rfl

@[simp, grind =]
theorem mem_lineBoundaryPiece_iff {p q s : ℤ} {g : Fin 6} {z : ℂ} :
    z ∈ lineBoundaryPiece p q s g ↔
      z ∈ planarLine (p : ℝ) (q : ℝ) (-(s : ℝ)) ∧
        z ∈ twinDragon ∧ z ∈ twinDragon + ({boundaryOffset g} : Set ℂ) := Iff.rfl

/-- Every piece `lineBoundaryPiece p q s g` is compact in $\mathbb{C}$. -/
theorem isCompact_lineBoundaryPiece (p q s : ℤ) (g : Fin 6) :
    IsCompact (lineBoundaryPiece p q s g) := by
  refine IsCompact.of_isClosed_subset isCompact_twinDragon ?_ fun _ h ↦ h.2.1
  rw [lineBoundaryPiece_def]
  refine (isClosed_planarLine _ _ _).inter (isClosed_twinDragon.inter ?_)
  rw [Set.add_singleton]
  exact (isCompact_twinDragon.image (continuous_id.add continuous_const)).isClosed

private def prependFour {α : Type*} (x₀ x₁ x₂ x₃ : α) (f : ℕ → α) : ℕ → α
  | 0 => x₀
  | 1 => x₁
  | 2 => x₂
  | 3 => x₃
  | k + 4 => f k

private lemma alphaCoding_prependFour (w : Fin 4 → Fin 2) (d' : ℕ → Fin 2) :
    alphaCoding (prependFour (w 0) (w 1) (w 2) (w 3) d') =
      (alphaCoding d' + blockDigit w) / (-4 : ℂ) := by
  have hα : twinDragonBase ≠ 0 := twinDragonBase_ne_zero
  have h0 := alphaCoding_cons (prependFour (w 0) (w 1) (w 2) (w 3) d')
  have h1 := alphaCoding_cons (fun k ↦ prependFour (w 0) (w 1) (w 2) (w 3) d' (k + 1))
  have h2 := alphaCoding_cons (fun k ↦ prependFour (w 0) (w 1) (w 2) (w 3) d' (k + 2))
  have h3 := alphaCoding_cons (fun k ↦ prependFour (w 0) (w 1) (w 2) (w 3) d' (k + 3))
  have htail : (fun k ↦ prependFour (w 0) (w 1) (w 2) (w 3) d' (k + 3 + 1)) = d' := rfl
  rw [htail] at h3
  have step1 : (fun k ↦ prependFour (w 0) (w 1) (w 2) (w 3) d' (k + 1 + 1)) =
      (fun k ↦ prependFour (w 0) (w 1) (w 2) (w 3) d' (k + 2)) := rfl
  have step2 : (fun k ↦ prependFour (w 0) (w 1) (w 2) (w 3) d' (k + 2 + 1)) =
      (fun k ↦ prependFour (w 0) (w 1) (w 2) (w 3) d' (k + 3)) := rfl
  rw [step1] at h1
  rw [step2] at h2
  rw [h0, h1, h2, h3]
  dsimp only [prependFour]
  rw [← twinDragonBase_pow_four, blockDigit_def]
  field_simp [hα]
  ring

/-- Graph-directed contraction inclusion for the pieces `lineBoundaryPiece` along the edges of
`(lineBuchiAutomaton p q r).prod boundaryAutomatonNegFour`. -/
theorem iUnion_image_lineBoundaryPiece_subset (p q r : ℤ)
    (st : lineStateFinset p q r × Fin 6) :
    lineBoundaryPiece p q (st.1 : ℤ) st.2 ⊇
      ⋃ (st' : lineStateFinset p q r × Fin 6)
        (b : {d : twinDragonDigits //
          st' ∈ ((lineBuchiAutomaton p q r).prod boundaryAutomatonNegFour).step st d}),
        (fun z : ℂ ↦ (z + (b.1 : ℂ)) / (-4 : ℂ)) '' lineBoundaryPiece p q (st'.1 : ℤ) st'.2 := by
  refine Set.iUnion₂_subset fun st' ⟨d, hd⟩ ↦ ?_
  rintro _ ⟨z, hz, rfl⟩
  rw [NBA.prod_step, Set.mem_prod] at hd
  obtain ⟨hL_step, hG_step⟩ := hd
  rw [mem_lineBuchiAutomaton_step_iff] at hL_step
  rw [boundaryAutomatonNegFour_def, NBA.mem_blockAutomaton_step_iff] at hG_step
  rcases hG_step with ⟨w, hw_eq, hw_path⟩
  obtain ⟨hz_line, hz_K, hz_tr⟩ := mem_lineBoundaryPiece_iff.mp hz
  rw [mem_lineBoundaryPiece_iff]
  refine ⟨?_, ?_⟩
  · rw [mem_planarLine_iff] at hz_line ⊢
    have hdiv : ∀ c : ℂ, (c / (-4 : ℂ)).re = c.re / (-4 : ℝ) ∧
        (c / (-4 : ℂ)).im = c.im / (-4 : ℝ) := fun c ↦ by
      rw [show (-4 : ℂ) = ((-4 : ℝ) : ℂ) by norm_num]
      exact ⟨Complex.div_ofReal_re c (-4), Complex.div_ofReal_im c (-4)⟩
    rw [(hdiv _).1, (hdiv _).2]
    simp only [Complex.add_re, Complex.add_im]
    linarith
  · change (z + (d : ℂ)) / (-4 : ℂ) ∈
      twinDragon ∩ (twinDragon + ({boundaryOffset st.2} : Set ℂ))
    have hz_mem : z ∈ twinDragon ∩ (twinDragon + ({boundaryOffset st'.2} : Set ℂ)) :=
      ⟨hz_K, hz_tr⟩
    rw [twinDragon_inter_add_boundaryOffset] at hz_mem ⊢
    rcases hz_mem with ⟨d', r', hr'0, hr'_path, hd'_cod⟩
    have hlist : List.ofFn w = [w 0, w 1, w 2, w 3] := by
      simp [List.ofFn_succ]
    simp only [hlist, NBA.hasFiniteRun_cons, NBA.hasFiniteRun_nil] at hw_path
    rcases hw_path with ⟨q₁, he₀, q₂, he₁, q₃, he₂, q₄, he₃, rfl⟩
    let d_full := prependFour (w 0) (w 1) (w 2) (w 3) d'
    let r_full := prependFour st.2 q₁ q₂ q₃ r'
    refine ⟨d_full, r_full, rfl, ?_, ?_⟩
    · rw [NBA.isInfiniteRun_iff] at hr'_path ⊢
      intro k
      match k with
      | 0 => exact he₀
      | 1 => exact he₁
      | 2 => exact he₂
      | 3 =>
        change r' 0 ∈ boundaryAutomatonAlpha.step q₃ (w 3)
        rwa [hr'0]
      | m + 4 => exact hr'_path m
    · rw [alphaCoding_prependFour, hd'_cod, ← coe_blockDigitEquiv, hw_eq]

/-- For all $p, q, r \in \mathbb{Z}$, the synchronous product automaton
`(lineBuchiAutomaton p q r).prod boundaryAutomatonNegFour` satisfies bounded walk-hit multiplicity
under the radix-$(-4)$ similarity system on $\mathcal{D}$. -/
theorem hasBoundedWalkHitMultiplicity_prod_line_boundary (p q r : ℤ) :
    Dynamics.HasBoundedWalkHitMultiplicity
      (Dynamics.radixSimilarityBranch (-4 : ℂ) (fun b : twinDragonDigits ↦ (b : ℂ)))
      (1 / 4) ((lineBuchiAutomaton p q r).prod boundaryAutomatonNegFour) := by
  have h := Dynamics.hasBoundedWalkHitMultiplicity_complex_gaussian_det_prod_coDet
    (hasDeterministicTransitions_lineBuchiAutomaton p q r)
    isCoDeterministic_boundaryAutomatonNegFour one_lt_norm_negFour_complex
    (fun b : twinDragonDigits ↦ (b : ℂ)) ⟨-4, 0, by simp⟩
    (fun d ↦ isGaussianInt_iff.mp (isGaussianInt_of_mem_twinDragonDigits d.prop))
    (fun m ↦ by simpa only [← levelNegFourSum_def] using injective_levelNegFourSum m)
  rwa [norm_negFour_complex, ← one_div] at h

/-- For every integer triple $p, q, r \in \mathbb{Z}$, there exists an algebraic integer
$\beta \ge 1$ over $\mathbb{Z}$ such that
$\dim_H(\partial \mathcal{K} \cap \Delta_{p,q,r}) = \frac{\log \beta}{\log 4}$. -/
theorem exists_isIntegral_dimH_frontier_twinDragon_inter_planarLine (p q r : ℤ) :
    ∃ β : ℝ, 1 ≤ β ∧ IsIntegral ℤ β ∧
      dimH (frontier twinDragon ∩ planarLine (p : ℝ) (q : ℝ) (r : ℝ)) =
        ENNReal.ofReal (Real.log β / Real.log 4) := by
  borelize ℂ
  obtain ⟨β, hβ1, hβ_int, hdim⟩ := Dynamics.exists_isIntegral_dimH_language_eq
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) < 1)
    isContractingSimilarity_negFour
    (B := (lineBuchiAutomaton p q r).prod boundaryAutomatonNegFour)
    (by simp) (hasBoundedWalkHitMultiplicity_prod_line_boundary p q r)
  refine ⟨β, hβ1, hβ_int, ?_⟩
  rw [frontier_twinDragon_inter_planarLine_eq_image_prod, negFourCoding_eq_homCodingMap, hdim,
    show (1 : ℝ) / (1 / 4) = 4 by norm_num]

/-- For every integer triple $p, q, r \in \mathbb{Z}$, the Hausdorff dimension of
$\partial \mathcal{K} \cap \Delta_{p,q,r}$ is never equal to $\mathfrak{s} - 1$. -/
theorem dimH_frontier_twinDragon_inter_planarLine_ne (p q r : ℤ) :
    dimH (frontier twinDragon ∩ planarLine (p : ℝ) (q : ℝ) (r : ℝ)) ≠
      ENNReal.ofReal (twinDragonBoundaryDim - 1) := by
  obtain ⟨β, hβ1, hβ_int, hdim⟩ :=
    exists_isIntegral_dimH_frontier_twinDragon_inter_planarLine p q r
  intro heq
  rw [hdim] at heq
  have hlog4_pos : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hnn_lhs : 0 ≤ Real.log β / Real.log 4 :=
    div_nonneg (Real.log_nonneg hβ1) hlog4_pos.le
  have hnn_rhs : 0 ≤ twinDragonBoundaryDim - 1 := twinDragonBoundaryDim_sub_one_pos.le
  have hreal_eq : Real.log β / Real.log 4 = twinDragonBoundaryDim - 1 :=
    (ENNReal.ofReal_eq_ofReal_iff hnn_lhs hnn_rhs).mp heq
  rw [twinDragonBoundaryDim_sub_one_eq, div_left_inj₀ hlog4_pos.ne'] at hreal_eq
  have hβ_pos : 0 < β := lt_of_lt_of_le zero_lt_one hβ1
  have hlam_pos : 0 < twinDragonLambda ^ 4 / 4 :=
    div_pos (pow_pos twinDragonLambda_pos 4) (by norm_num)
  have hβ_eq : β = twinDragonLambda ^ 4 / 4 :=
    Real.log_injOn_pos hβ_pos hlam_pos hreal_eq
  rw [hβ_eq] at hβ_int
  exact not_isIntegral_int_twinDragonLambda_pow_four_div_four hβ_int

/-- Intrinsic Hausdorff-dimension formulation: for all $p, q, r \in \mathbb{Z}$,
$\dim_H(\partial \mathcal{K} \cap \Delta_{p,q,r}) \neq \dim_H(\partial \mathcal{K}) - 1$. -/
theorem dimH_frontier_twinDragon_inter_planarLine_ne_sub_one (p q r : ℤ) :
    dimH (frontier twinDragon ∩ planarLine (p : ℝ) (q : ℝ) (r : ℝ)) ≠
      dimH (frontier twinDragon) - 1 := by
  rw [dimH_frontier_twinDragon, ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ zero_le_one]
  exact dimH_frontier_twinDragon_inter_planarLine_ne p q r

/-- Non-vacuity witness: the vertical coordinate axis $\Delta_{1,0,0} = \{z \in \mathbb{C} :
\mathrm{Re}(z) = 0\}$ intersects $\partial \mathcal{K}$ nontrivially. -/
theorem nonempty_frontier_twinDragon_inter_planarLine_zero :
    (frontier twinDragon ∩ planarLine (1 : ℝ) (0 : ℝ) (0 : ℝ)).Nonempty := by
  let f : ℝ → ℂ := fun y ↦ (y : ℂ) * Complex.I
  have hf_cont : Continuous f := Complex.continuous_ofReal.mul continuous_const
  let S : Set ℝ := f ⁻¹' twinDragon
  have hS_closed : IsClosed S := isClosed_twinDragon.preimage hf_cont
  have h0S : (0 : ℝ) ∈ S := by simpa [S, f] using zero_mem_twinDragon
  have hS_bdd : BddAbove S := ⟨2, fun y hy ↦ by
    have hnorm : ‖f y‖ ≤ 2 := norm_le_two_of_mem_twinDragon hy
    have habs : |y| ≤ 2 := by simpa [f, norm_mul, Complex.norm_real] using hnorm
    exact (le_abs_self y).trans habs⟩
  let y₀ : ℝ := sSup S
  have hy₀_mem : y₀ ∈ S := hS_closed.csSup_mem ⟨0, h0S⟩ hS_bdd
  refine ⟨f y₀, ?_, by simp [planarLine_def, f]⟩
  rw [isClosed_twinDragon.frontier_eq]
  refine ⟨hy₀_mem, fun hint ↦ ?_⟩
  have hopen : IsOpen (f ⁻¹' interior twinDragon) := isOpen_interior.preimage hf_cont
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hopen y₀ hint
  have hmem_plus : y₀ + ε / 2 ∈ S := by
    change f (y₀ + ε / 2) ∈ twinDragon
    refine interior_subset (hball ?_)
    rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hε)]
    exact half_lt_self hε
  linarith [le_csSup hS_bdd hmem_plus]

end Papers.arxiv_2402_18371
