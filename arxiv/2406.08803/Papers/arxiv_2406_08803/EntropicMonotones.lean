module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ananya Chakraborty, Sahil Gopalkrishna
   Naik, Samrat Sen, Ram Krishna Patra, Pratik Ghosal, Mir Alimuddin, Manik Banik, "Asymptotic
   Birkhoff-Violation in Operational Theories: Thermodynamic Implications and Information
   Processing", arXiv:2406.08803 (v1), https://arxiv.org/abs/2406.08803. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import PaperLib.Analysis.Convex.Majorization
public import PaperLib.Analysis.Convex.SchurConcave
public import PaperLib.InformationTheory.Entropy.Tsallis
public import Papers.arxiv_2406_08803.StateTransformations

/-!
# Entropic Monotones, Operational Purity, and Measurement Entropy of the Square-Bit

This module formalizes the entropic monotones, operational purity characterization, and
Short-Wehner measurement entropy coincidence for the square-bit operational theory:

1. Majorization characterizations (`TauCeti.MajorizedBy`) for the two-outcome vector
   `(η, 1 - η)` and the four-outcome probability vector `(η, δ, 1 - δ, 1 - η) / 2` in `[1/2, 1]²`,
   Schur-concavity (`TauCeti.IsSchurConcaveOn`) of `InformationTheory.finiteShannonEntropy` on
   `[0, ∞)^n`, and the resulting entropic inequalities `H(η) ≤ H(η')` and
   `H(p) + H(q) ≤ H(p') + H(q')`.
2. State-coordinate definitions of `squareBitVNEntropy` (`S_vN`) and `squareBitTotEntropy`
   (`S_tot`), their monotonicity under `BiSto_□` and `RaRe_□` (including failure of `S_tot`
   monotonicity under `BiSto_□`), and an explicit boundary counterexample showing why the
   unguarded formula `H(max p q)` fails outside `[1/2, 1]²`.
3. Complete characterization of ray-extreme effects of `squareBitGPT`, equivalence between
   operational purity (`GPT.IsPureState`), boundary states (`max |ω₀| |ω₁| = 1`), and vanishing of
   `squareBitVNEntropy`, strict containment of geometric extreme points inside operationally pure
   states, and exact coincidence `squareBitGPT.measurementEntropy ω = squareBitVNEntropy ω` across
   all `ω ∈ squareBitStates`.

## Main declarations

- `Papers.«arxiv-2406.08803».binaryProbVec`, `majorizedBy_binaryProbVec_iff`, `raReProbVec`,
  `majorizedBy_raReProbVec_iff`: majorization characterizations for `BiSto_□` and `RaRe_□`.
- `Papers.«arxiv-2406.08803».isSchurConcaveOn_finiteShannonEntropy`,
  `finiteShannonEntropy_binaryProbVec`, `finiteShannonEntropy_raReProbVec`,
  `binEntropy_le_of_firstQuadrant_majorized`, `binEntropy_sum_le_of_raRe_majorized`: Schur-concave
  derivations via `InformationTheory.finiteShannonEntropy`.
- `Papers.«arxiv-2406.08803».squareBitVNEntropy`, `squareBitTotEntropy`,
  `squareBitVNEntropy_monotone_biSto`, `squareBitVNEntropy_monotone_raRe`,
  `squareBitTotEntropy_monotone_raRe`, `not_squareBitTotEntropy_monotone_biSto`: entropic
  monotones and strict monotone separation.
- `Papers.«arxiv-2406.08803».squareBitGPT_isRayExtreme_iff`, `squareBit_isPureState_iff_boundary`,
  `squareBitStates_extremePoints_ssubset_pureStates`, `squareBitVNEntropy_eq_zero_iff_isPureState`,
  `literal_vnEntropy_false_on_boundary_and_not_monotone`,
  `squareBit_measurementEntropy_eq_vnEntropy`: operational purity, boundary zero-entropy, and
  Short-Wehner measurement entropy coincidence.

## Source correspondence

- `Manuscript.tex` (`arXiv:2406.08803v1`), Section "Thermodynamic
  Implications" (Equations (1)--(2), lines 224--235), Section "Entropy of a GPT State"
  (lines 237--242), and Appendix E, Subsection E.3 (lines 1522--1551).
-/

public noncomputable section

namespace Papers.arxiv_2406_08803

/-! ### Majorization of Auxiliary Probability Vectors and Schur-Concavity of Shannon Entropy -/

/-- Two-outcome probability vector `(ξ, 1 - ξ)` in `ℝ²`. -/
def binaryProbVec (ξ : ℝ) : Fin 2 → ℝ := ![ξ, 1 - ξ]

/-- Unfolding equation for `binaryProbVec`. -/
theorem binaryProbVec_def (ξ : ℝ) : binaryProbVec ξ = ![ξ, 1 - ξ] := by rfl

@[simp] lemma binaryProbVec_zero (ξ : ℝ) : binaryProbVec ξ 0 = ξ := by rfl
@[simp] lemma binaryProbVec_one (ξ : ℝ) : binaryProbVec ξ 1 = 1 - ξ := by rfl

lemma binaryProbVec_nonneg {ξ : ℝ} (hξ : ξ ∈ Set.Icc (0 : ℝ) 1) (i : Fin 2) :
    0 ≤ binaryProbVec ξ i := by
  fin_cases i <;> simp <;> linarith [hξ.1, hξ.2]

/-- For `η, η' ∈ [1/2, 1]`, `(η', 1 - η')` is majorized by `(η, 1 - η)` iff `η' ≤ η`. -/
theorem majorizedBy_binaryProbVec_iff {η η' : ℝ}
    (hη : η ∈ Set.Icc (1 / 2 : ℝ) 1) (hη' : η' ∈ Set.Icc (1 / 2 : ℝ) 1) :
    TauCeti.MajorizedBy (binaryProbVec η') (binaryProbVec η) ↔ η' ≤ η := by
  rw [binaryProbVec_def, binaryProbVec_def, TauCeti.majorizedBy_fin2_iff,
    min_eq_right (by linarith [hη.1]), min_eq_right (by linarith [hη'.1])]
  exact ⟨fun h ↦ by linarith [h.1], fun h ↦ ⟨by linarith, by ring⟩⟩

/-- Four-outcome auxiliary probability vector
`((max p q) / 2, (min p q) / 2, (1 - min p q) / 2, (1 - max p q) / 2)` for `RaRe_□`. -/
def raReProbVec (p q : ℝ) : Fin 4 → ℝ :=
  ![(max p q) / 2, (min p q) / 2, (1 - min p q) / 2, (1 - max p q) / 2]

@[simp] lemma raReProbVec_zero (p q : ℝ) : raReProbVec p q 0 = (max p q) / 2 := by rfl
@[simp] lemma raReProbVec_one (p q : ℝ) : raReProbVec p q 1 = (min p q) / 2 := by rfl
@[simp] lemma raReProbVec_two (p q : ℝ) : raReProbVec p q 2 = (1 - min p q) / 2 := by rfl
@[simp] lemma raReProbVec_three (p q : ℝ) : raReProbVec p q 3 = (1 - max p q) / 2 := by rfl

lemma raReProbVec_nonneg {p q : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (i : Fin 4) : 0 ≤ raReProbVec p q i := by
  have hmin : 0 ≤ min p q := le_min hp.1 hq.1
  have hmax : max p q ≤ 1 := max_le hp.2 hq.2
  have hle : min p q ≤ max p q := min_le_max
  fin_cases i <;> simp <;> linarith

lemma raReProbVec_antitone {p q : ℝ} (hp : 1 / 2 ≤ p) (hq : 1 / 2 ≤ q) :
    Antitone (raReProbVec p q) := by
  have hmin : 1 / 2 ≤ min p q := le_min hp hq
  have hle : min p q ≤ max p q := min_le_max
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp at hij ⊢ <;> linarith

lemma sum_raReProbVec (p q : ℝ) : ∑ i : Fin 4, raReProbVec p q i = 1 := by
  rw [Fin.sum_univ_four]; simp; ring

private lemma sum_Iic_fin4 (v : Fin 4 → ℝ) :
    (∑ i ∈ Finset.Iic (0 : Fin 4), v i = v 0) ∧
    (∑ i ∈ Finset.Iic (1 : Fin 4), v i = v 0 + v 1) ∧
    (∑ i ∈ Finset.Iic (2 : Fin 4), v i = v 0 + v 1 + v 2) ∧
    (∑ i ∈ Finset.Iic (3 : Fin 4), v i = v 0 + v 1 + v 2 + v 3) := by
  have h0 : Finset.Iic (0 : Fin 4) = {0} := by decide
  have h1 : Finset.Iic (1 : Fin 4) = {0, 1} := by decide
  have h2 : Finset.Iic (2 : Fin 4) = {0, 1, 2} := by decide
  have h3 : Finset.Iic (3 : Fin 4) = Finset.univ := by decide
  refine ⟨by rw [h0, Finset.sum_singleton], ?_, ?_, ?_⟩
  · rw [h1, Finset.sum_pair (by decide)]
  · rw [h2, Finset.sum_insert (by decide), Finset.sum_pair (by decide), add_assoc]
  · rw [h3, Fin.sum_univ_four]

/-- For `p, q, p', q' ∈ [1/2, 1]`, `raReProbVec p' q'` is majorized by `raReProbVec p q` iff
`max p' q' ≤ max p q` and `p' + q' ≤ p + q`. -/
theorem majorizedBy_raReProbVec_iff {p q p' q' : ℝ}
    (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) (hq : q ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hp' : p' ∈ Set.Icc (1 / 2 : ℝ) 1) (hq' : q' ∈ Set.Icc (1 / 2 : ℝ) 1) :
    TauCeti.MajorizedBy (raReProbVec p' q') (raReProbVec p q) ↔
      max p' q' ≤ max p q ∧ p' + q' ≤ p + q := by
  rw [TauCeti.majorizedBy_iff_weaklySubmajorizedBy_and_sum_eq,
    TauCeti.weaklySubmajorizedBy_iff_forall_fin,
    TauCeti.decSort_eq_self_of_antitone (raReProbVec_antitone hp'.1 hq'.1),
    TauCeti.decSort_eq_self_of_antitone (raReProbVec_antitone hp.1 hq.1),
    sum_raReProbVec, sum_raReProbVec]
  have hs := sum_Iic_fin4 (raReProbVec p q)
  have hs' := sum_Iic_fin4 (raReProbVec p' q')
  have hmpq : max p q + min p q = p + q := max_add_min p q
  have hmpq' : max p' q' + min p' q' = p' + q' := max_add_min p' q'
  constructor
  · rintro ⟨hall, -⟩
    have h0 := hall 0; rw [hs'.1, hs.1] at h0
    have h1 := hall 1; rw [hs'.2.1, hs.2.1] at h1
    simp only [raReProbVec_zero, raReProbVec_one] at h0 h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨hmax, hsum⟩
    refine ⟨fun k ↦ ?_, rfl⟩
    fin_cases k
    · dsimp; rw [hs'.1, hs.1]; simp; linarith
    · dsimp; rw [hs'.2.1, hs.2.1]; simp; linarith
    · dsimp; rw [hs'.2.2.1, hs.2.2.1]; simp; linarith
    · dsimp; rw [hs'.2.2.2, hs.2.2.2]; simp; linarith

/-- Finite Shannon entropy is Schur-concave on the nonnegative orthant `[0, ∞)^n`. -/
theorem isSchurConcaveOn_finiteShannonEntropy (n : ℕ) :
    TauCeti.IsSchurConcaveOn {v : Fin n → ℝ | ∀ i, 0 ≤ v i}
      (InformationTheory.finiteShannonEntropy (X := Fin n)) := by
  have h := ConcaveOn.isSchurConcaveOn_sum (n := n) Real.concaveOn_negMulLog
  have heq : (fun x : Fin n → ℝ ↦ ∑ i, Real.negMulLog (x i)) =
      InformationTheory.finiteShannonEntropy :=
    funext fun v ↦ (InformationTheory.finiteShannonEntropy_eq_sum_negMulLog v).symm
  simpa [Set.mem_Ici, heq] using h

/-- On `binaryProbVec ξ = (ξ, 1 - ξ)`, `finiteShannonEntropy` coincides with `Real.binEntropy ξ`. -/
theorem finiteShannonEntropy_binaryProbVec (ξ : ℝ) :
    InformationTheory.finiteShannonEntropy (binaryProbVec ξ) = Real.binEntropy ξ := by
  rw [InformationTheory.finiteShannonEntropy_eq_sum_negMulLog, Fin.sum_univ_two,
    binaryProbVec_zero, binaryProbVec_one, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]

private lemma negMulLog_half_mul (x : ℝ) :
    Real.negMulLog (x / 2) = (Real.negMulLog x + x * Real.log 2) / 2 := by
  have h1 : x / 2 = (2 : ℝ)⁻¹ * x := by ring
  have h2 : Real.negMulLog (2 : ℝ)⁻¹ = Real.log 2 / 2 := by
    rw [Real.negMulLog_def]; simp [Real.log_inv]; ring
  rw [h1, Real.negMulLog_mul, h2]; ring

/-- On `raReProbVec p q`, `finiteShannonEntropy` evaluates to
`(binEntropy p + binEntropy q) / 2 + log 2`. -/
theorem finiteShannonEntropy_raReProbVec (p q : ℝ) :
    InformationTheory.finiteShannonEntropy (raReProbVec p q) =
      (Real.binEntropy p + Real.binEntropy q) / 2 + Real.log 2 := by
  rw [InformationTheory.finiteShannonEntropy_eq_sum_negMulLog, Fin.sum_univ_four,
    raReProbVec_zero, raReProbVec_one, raReProbVec_two, raReProbVec_three,
    negMulLog_half_mul, negMulLog_half_mul, negMulLog_half_mul, negMulLog_half_mul]
  have hbin_max : Real.negMulLog (max p q) + Real.negMulLog (1 - max p q) =
      Real.binEntropy (max p q) :=
    (Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub (max p q)).symm
  have hbin_min : Real.negMulLog (min p q) + Real.negMulLog (1 - min p q) =
      Real.binEntropy (min p q) :=
    (Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub (min p q)).symm
  have hsum_bin : Real.binEntropy (max p q) + Real.binEntropy (min p q) =
      Real.binEntropy p + Real.binEntropy q := by
    rcases le_total p q with h | h
    · rw [max_eq_right h, min_eq_left h, add_comm]
    · rw [max_eq_left h, min_eq_right h]
  linarith

/-- Majorization-and-Schur-concavity proof that `η' ≤ η` in `[1/2, 1]` implies
`binEntropy η ≤ binEntropy η'`. -/
theorem binEntropy_le_of_firstQuadrant_majorized {η η' : ℝ}
    (hη : η ∈ Set.Icc (1 / 2 : ℝ) 1) (hη' : η' ∈ Set.Icc (1 / 2 : ℝ) 1) (hle : η' ≤ η) :
    Real.binEntropy η ≤ Real.binEntropy η' := by
  have hsub : Set.Icc (1 / 2 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_left (by norm_num)
  have hmaj := (majorizedBy_binaryProbVec_iff hη hη').mpr hle
  have hsc := TauCeti.isSchurConcaveOn_iff.mp (isSchurConcaveOn_finiteShannonEntropy 2)
    (binaryProbVec_nonneg (hsub hη')) (binaryProbVec_nonneg (hsub hη)) hmaj
  simpa [finiteShannonEntropy_binaryProbVec] using hsc

/-- Majorization-and-Schur-concavity proof that `max p' q' ≤ max p q` and `p' + q' ≤ p + q` in
`[1/2, 1]²` imply `binEntropy p + binEntropy q ≤ binEntropy p' + binEntropy q'`. -/
theorem binEntropy_sum_le_of_raRe_majorized {p q p' q' : ℝ}
    (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) (hq : q ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hp' : p' ∈ Set.Icc (1 / 2 : ℝ) 1) (hq' : q' ∈ Set.Icc (1 / 2 : ℝ) 1)
    (hmax : max p' q' ≤ max p q) (hsum : p' + q' ≤ p + q) :
    Real.binEntropy p + Real.binEntropy q ≤ Real.binEntropy p' + Real.binEntropy q' := by
  have hsub : Set.Icc (1 / 2 : ℝ) 1 ⊆ Set.Icc (0 : ℝ) 1 := Set.Icc_subset_Icc_left (by norm_num)
  have hmaj := (majorizedBy_raReProbVec_iff hp hq hp' hq').mpr ⟨hmax, hsum⟩
  have hsc := TauCeti.isSchurConcaveOn_iff.mp (isSchurConcaveOn_finiteShannonEntropy 4)
    (raReProbVec_nonneg (hsub hp') (hsub hq')) (raReProbVec_nonneg (hsub hp) (hsub hq)) hmaj
  rw [finiteShannonEntropy_raReProbVec, finiteShannonEntropy_raReProbVec] at hsc
  linarith

/-! ### Square-Bit Entropic Monotones `S_vN` and `S_tot` -/

/-- Thermodynamic / von Neumann-type entropy `S_vN(ω) := binEntropy ((1 + max |ω₀| |ω₁|) / 2)` of
a square-bit state `ω`. -/
def squareBitVNEntropy (ω : Fin 3 → ℝ) : ℝ :=
  Real.binEntropy ((1 + max |ω 0| |ω 1|) / 2)

/-- Unfolding equation for `squareBitVNEntropy`. -/
theorem squareBitVNEntropy_def (ω : Fin 3 → ℝ) :
    squareBitVNEntropy ω = Real.binEntropy ((1 + max |ω 0| |ω 1|) / 2) := by rfl

/-- Total fiducial entropy `S_tot(ω) := binEntropy ((1 + ω₀) / 2) + binEntropy ((1 + ω₁) / 2)` of
a square-bit state `ω`. -/
def squareBitTotEntropy (ω : Fin 3 → ℝ) : ℝ :=
  Real.binEntropy ((1 + ω 0) / 2) + Real.binEntropy ((1 + ω 1) / 2)

/-- Unfolding equation for `squareBitTotEntropy`. -/
theorem squareBitTotEntropy_def (ω : Fin 3 → ℝ) :
    squareBitTotEntropy ω = Real.binEntropy ((1 + ω 0) / 2) + Real.binEntropy ((1 + ω 1) / 2) := by
  rfl

lemma binEntropy_quadrantFold (p : ℝ) : Real.binEntropy (quadrantFold p) = Real.binEntropy p := by
  rw [quadrantFold_def]
  rcases le_total p (1 - p) with h | h
  · rw [max_eq_right h, Real.binEntropy_one_sub]
  · rw [max_eq_left h]

/-- On `squareBitState p q`, `squareBitVNEntropy` evaluates to
`Real.binEntropy (max (quadrantFold p) (quadrantFold q))`. -/
theorem squareBitVNEntropy_squareBitState (p q : ℝ) :
    squareBitVNEntropy (squareBitState p q) =
      Real.binEntropy (max (quadrantFold p) (quadrantFold q)) := by
  rw [squareBitVNEntropy_def, max_abs_squareBitState]
  congr 1
  ring

/-- In the first quadrant `p, q ∈ [1/2, 1]`, `squareBitVNEntropy (squareBitState p q)` coincides
with `Real.binEntropy (max p q)`. -/
theorem squareBitVNEntropy_firstQuadrant {p q : ℝ}
    (hp : p ∈ Set.Icc (1 / 2 : ℝ) 1) (hq : q ∈ Set.Icc (1 / 2 : ℝ) 1) :
    squareBitVNEntropy (squareBitState p q) = Real.binEntropy (max p q) := by
  rw [squareBitVNEntropy_squareBitState, quadrantFold_eq_self hp.1, quadrantFold_eq_self hq.1]

/-- For all `p, q ∈ [0, 1]`, `squareBitVNEntropy (squareBitState p q)` equals
`min (Real.binEntropy p) (Real.binEntropy q)`. -/
theorem squareBitVNEntropy_squareBitState_eq_min {p q : ℝ}
    (hp : p ∈ Set.Icc (0 : ℝ) 1) (hq : q ∈ Set.Icc (0 : ℝ) 1) :
    squareBitVNEntropy (squareBitState p q) = min (Real.binEntropy p) (Real.binEntropy q) := by
  rw [squareBitVNEntropy_squareBitState]
  have hfp := quadrantFold_mem_Icc hp
  have hfq := quadrantFold_mem_Icc hq
  have h2 : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
  have hfp' : quadrantFold p ∈ Set.Icc (2⁻¹ : ℝ) 1 := by rwa [← h2]
  have hfq' : quadrantFold q ∈ Set.Icc (2⁻¹ : ℝ) 1 := by rwa [← h2]
  have hanti := Real.binEntropy_strictAntiOn.antitoneOn
  rcases le_total (quadrantFold p) (quadrantFold q) with hle | hle
  · have hge := hanti hfp' hfq' hle
    rw [max_eq_right hle, ← binEntropy_quadrantFold p, ← binEntropy_quadrantFold q,
      min_eq_right hge]
  · have hge := hanti hfq' hfp' hle
    rw [max_eq_left hle, ← binEntropy_quadrantFold p, ← binEntropy_quadrantFold q,
      min_eq_left hge]

/-- On `squareBitState p q`, `squareBitTotEntropy` evaluates to
`Real.binEntropy p + Real.binEntropy q` across all `p, q ∈ ℝ`. -/
theorem squareBitTotEntropy_squareBitState (p q : ℝ) :
    squareBitTotEntropy (squareBitState p q) = Real.binEntropy p + Real.binEntropy q := by
  rw [squareBitTotEntropy_def, squareBitState_zero, squareBitState_one]
  congr 1 <;> ring_nf

private lemma max_mem_Icc {a b l u : ℝ} (ha : a ∈ Set.Icc l u) (hb : b ∈ Set.Icc l u) :
    max a b ∈ Set.Icc l u :=
  ⟨le_trans ha.1 (le_max_left a b), max_le ha.2 hb.2⟩

/-- `squareBitVNEntropy` is a non-decreasing monotone under bistochastic channels `BiSto_□`. -/
theorem squareBitVNEntropy_monotone_biSto :
    squareBitGPT.IsNonDecreasingMonotone (squareBitGPT.biStoChannels squareBitMixedState)
      squareBitVNEntropy := by
  rw [GPT.isNonDecreasingMonotone_iff, squareBitGPT_states]
  intro ω hω ω' hω' htrans
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_squareBitStates_iff_exists_prob.mp hω
  obtain ⟨p', hp', q', hq', rfl⟩ := mem_squareBitStates_iff_exists_prob.mp hω'
  rw [squareBit_biSto_transform_iff hp hq hp' hq'] at htrans
  rw [squareBitVNEntropy_squareBitState, squareBitVNEntropy_squareBitState]
  exact binEntropy_le_of_firstQuadrant_majorized
    (max_mem_Icc (quadrantFold_mem_Icc hp) (quadrantFold_mem_Icc hq))
    (max_mem_Icc (quadrantFold_mem_Icc hp') (quadrantFold_mem_Icc hq')) htrans

/-- `squareBitVNEntropy` is a non-decreasing monotone under random reversible channels `RaRe_□`. -/
theorem squareBitVNEntropy_monotone_raRe :
    squareBitGPT.IsNonDecreasingMonotone squareBitGPT.raReChannels squareBitVNEntropy := by
  rw [GPT.isNonDecreasingMonotone_iff]
  intro ω hω ω' hω' ⟨T, hT, hTω⟩
  exact (GPT.isNonDecreasingMonotone_iff _).mp squareBitVNEntropy_monotone_biSto ω hω ω' hω'
    ⟨T, squareBit_raRe_ssubset_biSto.1.1 hT, hTω⟩

/-- `squareBitTotEntropy` is a non-decreasing monotone under random reversible channels `RaRe_□`. -/
theorem squareBitTotEntropy_monotone_raRe :
    squareBitGPT.IsNonDecreasingMonotone squareBitGPT.raReChannels squareBitTotEntropy := by
  rw [GPT.isNonDecreasingMonotone_iff, squareBitGPT_states]
  intro ω hω ω' hω' htrans
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_squareBitStates_iff_exists_prob.mp hω
  obtain ⟨p', hp', q', hq', rfl⟩ := mem_squareBitStates_iff_exists_prob.mp hω'
  obtain ⟨hmax, hsum⟩ := (squareBit_raRe_transform_iff hp hq hp' hq').mp htrans
  have hineq := binEntropy_sum_le_of_raRe_majorized (quadrantFold_mem_Icc hp)
    (quadrantFold_mem_Icc hq) (quadrantFold_mem_Icc hp') (quadrantFold_mem_Icc hq') hmax hsum
  simpa [squareBitTotEntropy_squareBitState, binEntropy_quadrantFold] using hineq

/-- `squareBitTotEntropy` is NOT a non-decreasing monotone under bistochastic channels `BiSto_□`:
`squareBitState (1/2) 1` transforms under `BiSto_□` to `squareBitState 1 1`, decreasing `S_tot`
from `log 2` to `0`. -/
theorem not_squareBitTotEntropy_monotone_biSto :
    ¬ squareBitGPT.IsNonDecreasingMonotone (squareBitGPT.biStoChannels squareBitMixedState)
      squareBitTotEntropy := by
  rw [GPT.isNonDecreasingMonotone_iff, squareBitGPT_states]
  intro hmono
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h12' : (1 / 2 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 := by norm_num
  have h1' : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 1 := by norm_num
  have htr : ∃ T ∈ squareBitGPT.biStoChannels squareBitMixedState,
      T (squareBitState (1 / 2) 1) = squareBitState 1 1 := by
    rw [squareBit_biSto_transform_iff_firstQuadrant h12' h1' h1' h1']
    norm_num
  have hle := hmono _ (squareBitState_mem_states h12 h1) _ (squareBitState_mem_states h1 h1) htr
  have h2inv : (1 / 2 : ℝ) = 2⁻¹ := by norm_num
  rw [squareBitTotEntropy_squareBitState, squareBitTotEntropy_squareBitState, h2inv,
    Real.binEntropy_two_inv, Real.binEntropy_one] at hle
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

/-! ### Operational Purity, Ray-Extreme Effects, and Short-Wehner Measurement Entropy -/

private lemma extremeEffect_mem_effectCone (j : Fin 6) {r : ℝ} (hr : 0 ≤ r) :
    r • squareBitExtremeEffect j ∈ squareBitGPT.effectCone := by
  rw [GPT.mem_effectCone_iff, squareBitGPT_effects, squareBitEffects_def]
  exact ⟨r, hr, squareBitExtremeEffect j, subset_convexHull ℝ _ ⟨j, rfl⟩, rfl⟩

private lemma dotEffect_decomp_four {v : Fin 3 → ℝ} (hv : dotEffect v ∈ squareBitEffects) :
    ∃ β : Fin 6 → ℝ, (∀ j, 0 ≤ β j) ∧ β 0 = 0 ∧ β 5 = 0 ∧
      dotEffect v = ∑ j : Fin 6, β j • squareBitExtremeEffect j := by
  have hall := mem_squareBitEffects_iff.mp hv
  have h0 := hall _ (squareBitVertex_mem_states 0); rw [dotEffect_vertex_zero] at h0
  have h1 := hall _ (squareBitVertex_mem_states 1); rw [dotEffect_vertex_one] at h1
  have h2 := hall _ (squareBitVertex_mem_states 2); rw [dotEffect_vertex_two] at h2
  have h3 := hall _ (squareBitVertex_mem_states 3); rw [dotEffect_vertex_three] at h3
  have hlo : |v 0| + |v 1| ≤ v 2 := by
    rcases le_total 0 (v 0) with ha | ha <;> rcases le_total 0 (v 1) with hb | hb
    · rw [abs_of_nonneg ha, abs_of_nonneg hb]; linarith [h2.1]
    · rw [abs_of_nonneg ha, abs_of_nonpos hb]; linarith [h3.1]
    · rw [abs_of_nonpos ha, abs_of_nonneg hb]; linarith [h1.1]
    · rw [abs_of_nonpos ha, abs_of_nonpos hb]; linarith [h0.1]
  let β : Fin 6 → ℝ := fun
    | 0 => 0
    | 1 => 2 * max (v 1) 0 + (v 2 - |v 0| - |v 1|)
    | 2 => 2 * max (v 0) 0
    | 3 => 2 * max (-v 1) 0 + (v 2 - |v 0| - |v 1|)
    | 4 => 2 * max (-v 0) 0
    | 5 => 0
  have hβ_nn : ∀ j : Fin 6, 0 ≤ β j := fun j ↦ by
    have hrem : 0 ≤ v 2 - |v 0| - |v 1| := by linarith
    fin_cases j <;> dsimp [β] <;> positivity
  have h_add : ∀ x : ℝ, max x 0 + max (-x) 0 = |x| := fun x ↦ by
    rcases le_total 0 x with h | h
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonneg h]; ring
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonpos h]; ring
  have h_sub : ∀ x : ℝ, max x 0 - max (-x) 0 = x := fun x ↦ by
    rcases le_total 0 x with h | h
    · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · rw [max_eq_right h, max_eq_left (by linarith)]; ring
  refine ⟨β, hβ_nn, rfl, rfl, ?_⟩
  apply LinearMap.ext; intro ω
  have hsum_app : (∑ j : Fin 6, β j • squareBitExtremeEffect j) ω =
      ∑ j : Fin 6, β j * squareBitExtremeEffect j ω := by simp
  rw [hsum_app, Fin.sum_univ_six]
  simp only [β, squareBitExtremeEffect_zero_apply, squareBitExtremeEffect_one_apply,
    squareBitExtremeEffect_two_apply, squareBitExtremeEffect_three_apply,
    squareBitExtremeEffect_four_apply, squareBitExtremeEffect_five_apply, dotEffect_apply,
    dotProduct, Fin.sum_univ_three]
  linarith [congrArg (ω 0 * ·) (h_sub (v 0)), congrArg (ω 1 * ·) (h_sub (v 1)),
    congrArg (ω 2 * ·) (h_add (v 0)), congrArg (ω 2 * ·) (h_add (v 1))]

private lemma mem_four_iff {j : Fin 6} :
    j ∈ ({1, 2, 3, 4} : Finset (Fin 6)) ↔ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by
  fin_cases j <;> decide

private lemma dualEffectCone_proportional_of_edge_zero {f : Module.Dual ℝ (Fin 3 → ℝ)}
    (hf : f ∈ squareBitGPT.dualEffectCone) {j : Fin 6}
    (hj : j ∈ ({1, 2, 3, 4} : Finset (Fin 6)))
    (hker : ∀ k : Fin 4, squareBitExtremeEffect j (squareBitVertex k) = 0 →
      f (squareBitVertex k) = 0) :
    ∃ r : ℝ, 0 ≤ r ∧ f = r • squareBitExtremeEffect j := by
  rw [GPT.mem_dualEffectCone_iff, squareBitGPT_states] at hf
  let u := dualFin3Equiv.symm f
  have hf_eq : f = dotEffect u :=
    (dualFin3Equiv.apply_symm_apply f).symm.trans (dualFin3Equiv_apply u)
  have hv : ∀ k : Fin 4, 0 ≤ dotEffect u (squareBitVertex k) := fun k ↦ by
    rw [← hf_eq]; exact hf _ (squareBitVertex_mem_states k)
  have hk : ∀ k : Fin 4, squareBitExtremeEffect j (squareBitVertex k) = 0 →
      dotEffect u (squareBitVertex k) = 0 := fun k h0 ↦ by rw [← hf_eq]; exact hker k h0
  rcases mem_four_iff.mp hj with rfl | rfl | rfl | rfl
  · have h1 : u 0 - u 1 + u 2 = 0 := (dotEffect_vertex_one u).symm.trans (hk 1 (by simp))
    have h2 : -u 0 - u 1 + u 2 = 0 := (dotEffect_vertex_two u).symm.trans (hk 2 (by simp))
    have h0 := hv 0; rw [dotEffect_vertex_zero] at h0
    have hu : u 0 = 0 ∧ u 2 = u 1 := ⟨by linarith, by linarith⟩
    refine ⟨2 * u 1, by linarith, LinearMap.ext fun ω ↦ ?_⟩
    rw [hf_eq]; simp only [dotEffect_apply, LinearMap.smul_apply, smul_eq_mul,
      squareBitExtremeEffect_one_apply, dotProduct, Fin.sum_univ_three, hu.1, hu.2]; ring
  · have h2 : -u 0 - u 1 + u 2 = 0 := (dotEffect_vertex_two u).symm.trans (hk 2 (by simp))
    have h3 : -u 0 + u 1 + u 2 = 0 := (dotEffect_vertex_three u).symm.trans (hk 3 (by simp))
    have h0 := hv 0; rw [dotEffect_vertex_zero] at h0
    have hu : u 1 = 0 ∧ u 2 = u 0 := ⟨by linarith, by linarith⟩
    refine ⟨2 * u 0, by linarith, LinearMap.ext fun ω ↦ ?_⟩
    rw [hf_eq]; simp only [dotEffect_apply, LinearMap.smul_apply, smul_eq_mul,
      squareBitExtremeEffect_two_apply, dotProduct, Fin.sum_univ_three, hu.1, hu.2]; ring
  · have h0 : u 0 + u 1 + u 2 = 0 := (dotEffect_vertex_zero u).symm.trans (hk 0 (by simp))
    have h3 : -u 0 + u 1 + u 2 = 0 := (dotEffect_vertex_three u).symm.trans (hk 3 (by simp))
    have h1 := hv 1; rw [dotEffect_vertex_one] at h1
    have hu : u 0 = 0 ∧ u 2 = -u 1 := ⟨by linarith, by linarith⟩
    refine ⟨-2 * u 1, by linarith, LinearMap.ext fun ω ↦ ?_⟩
    rw [hf_eq]; simp only [dotEffect_apply, LinearMap.smul_apply, smul_eq_mul,
      squareBitExtremeEffect_three_apply, dotProduct, Fin.sum_univ_three, hu.1, hu.2]; ring
  · have h0 : u 0 + u 1 + u 2 = 0 := (dotEffect_vertex_zero u).symm.trans (hk 0 (by simp))
    have h1 : u 0 - u 1 + u 2 = 0 := (dotEffect_vertex_one u).symm.trans (hk 1 (by simp))
    have h2 := hv 2; rw [dotEffect_vertex_two] at h2
    have hu : u 1 = 0 ∧ u 2 = -u 0 := ⟨by linarith, by linarith⟩
    refine ⟨-2 * u 0, by linarith, LinearMap.ext fun ω ↦ ?_⟩
    rw [hf_eq]; simp only [dotEffect_apply, LinearMap.smul_apply, smul_eq_mul,
      squareBitExtremeEffect_four_apply, dotProduct, Fin.sum_univ_three, hu.1, hu.2]; ring

private lemma exists_vertex_eval_one_of_mem_four {j : Fin 6}
    (hj : j ∈ ({1, 2, 3, 4} : Finset (Fin 6))) :
    ∃ m : Fin 4, squareBitExtremeEffect j (squareBitVertex m) = 1 := by
  rcases mem_four_iff.mp hj with rfl | rfl | rfl | rfl
  · exact ⟨0, by simp; norm_num⟩
  · exact ⟨0, by simp; norm_num⟩
  · exact ⟨1, by simp; norm_num⟩
  · exact ⟨3, by simp; norm_num⟩

/-- Characterization of ray-extreme effects in `squareBitGPT`: an effect is ray-extreme if and
only if it has the form `c • squareBitExtremeEffect j` for `j ∈ {1, 2, 3, 4}` and `c ∈ (0, 1]`. -/
theorem squareBitGPT_isRayExtreme_iff {e : Module.Dual ℝ (Fin 3 → ℝ)} :
    squareBitGPT.IsRayExtreme e ↔
      ∃ j ∈ ({1, 2, 3, 4} : Finset (Fin 6)), ∃ c ∈ Set.Ioc (0 : ℝ) 1,
        e = c • squareBitExtremeEffect j := by
  rw [GPT.isRayExtreme_iff, squareBitGPT_effects]
  constructor
  · rintro ⟨he, hne, hray⟩
    let v := dualFin3Equiv.symm e
    have he_eq : e = dotEffect v :=
      (dualFin3Equiv.apply_symm_apply e).symm.trans (dualFin3Equiv_apply v)
    obtain ⟨β, hβ_nn, hβ0, hβ5, hv_sum⟩ := dotEffect_decomp_four (he_eq ▸ he)
    rw [← he_eq] at hv_sum
    have hex_pos : ∃ j : Fin 6, 0 < β j := by
      by_contra hall; push Not at hall
      have hzero : ∀ j : Fin 6, β j = 0 := fun j ↦ le_antisymm (hall j) (hβ_nn j)
      exact hne (hv_sum.trans (Finset.sum_eq_zero fun j _ ↦ by simp [hzero j]))
    rcases hex_pos with ⟨j, hj_pos⟩
    have hj_mem : j ∈ ({1, 2, 3, 4} : Finset (Fin 6)) := by fin_cases j <;> simp_all
    have hsplit : e = β j • squareBitExtremeEffect j +
        ∑ k ∈ Finset.univ.erase j, β k • squareBitExtremeEffect k := by
      rw [hv_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    have hc1 := extremeEffect_mem_effectCone j (hβ_nn j)
    have hc2 : ∑ k ∈ Finset.univ.erase j, β k • squareBitExtremeEffect k ∈
        squareBitGPT.effectCone :=
      squareBitGPT.effectCone_sum_mem _ _ fun k _ ↦ extremeEffect_mem_effectCone k (hβ_nn k)
    obtain ⟨⟨d, hd_nn, hde⟩, -⟩ := hray _ hc1 _ hc2 hsplit
    obtain ⟨m, hej_m⟩ := exists_vertex_eval_one_of_mem_four hj_mem
    have hd_ne : d ≠ 0 := by
      rintro rfl
      have := LinearMap.congr_fun hde (squareBitVertex m)
      simp only [LinearMap.smul_apply, smul_eq_mul, hej_m, mul_one, zero_smul,
        LinearMap.zero_apply] at this
      linarith
    have hd_pos : 0 < d := lt_of_le_of_ne hd_nn (Ne.symm hd_ne)
    let c := β j / d
    have he_c : e = c • squareBitExtremeEffect j := by
      apply LinearMap.ext; intro ω
      have := LinearMap.congr_fun hde ω
      simp only [LinearMap.smul_apply, smul_eq_mul, c] at this ⊢
      field_simp [ne_of_gt hd_pos]; linarith
    have hc_le : c ≤ 1 := by
      have hm_le := (mem_squareBitEffects_iff.mp he _ (squareBitVertex_mem_states m)).2
      rw [he_c] at hm_le; simpa [hej_m] using hm_le
    exact ⟨j, hj_mem, c, ⟨div_pos hj_pos hd_pos, hc_le⟩, he_c⟩
  · rintro ⟨j, hj_mem, c, ⟨hc0, hc1⟩, rfl⟩
    have hc_eff : c • squareBitExtremeEffect j ∈ squareBitEffects := by
      rw [mem_squareBitEffects_iff]
      intro ω hω
      have hj_eff : squareBitExtremeEffect j ∈ squareBitEffects := by
        rw [squareBitEffects_def]; exact subset_convexHull ℝ _ ⟨j, rfl⟩
      have h := mem_squareBitEffects_iff.mp hj_eff ω hω
      dsimp; exact ⟨mul_nonneg (le_of_lt hc0) h.1, by nlinarith [h.1, h.2]⟩
    obtain ⟨m, hej_m⟩ := exists_vertex_eval_one_of_mem_four hj_mem
    have hc_ne : c • squareBitExtremeEffect j ≠ 0 := by
      intro h0
      have := LinearMap.congr_fun h0 (squareBitVertex m)
      simp only [LinearMap.smul_apply, smul_eq_mul, hej_m, mul_one, LinearMap.zero_apply] at this
      linarith
    refine ⟨hc_eff, hc_ne, fun f hf g hg hsum ↦ ?_⟩
    have hf_dual := squareBitGPT.effectCone_subset_dualEffectCone hf
    have hg_dual := squareBitGPT.effectCone_subset_dualEffectCone hg
    have hker_fg : ∀ k : Fin 4, squareBitExtremeEffect j (squareBitVertex k) = 0 →
        f (squareBitVertex k) = 0 ∧ g (squareBitVertex k) = 0 := by
      intro k hk
      have hf_nn := (GPT.mem_dualEffectCone_iff squareBitGPT).mp hf_dual _
        (by rw [squareBitGPT_states]; exact squareBitVertex_mem_states k)
      have hg_nn := (GPT.mem_dualEffectCone_iff squareBitGPT).mp hg_dual _
        (by rw [squareBitGPT_states]; exact squareBitVertex_mem_states k)
      have hfg := LinearMap.congr_fun hsum (squareBitVertex k)
      simp only [LinearMap.smul_apply, smul_eq_mul, hk, mul_zero, LinearMap.add_apply] at hfg
      exact ⟨by linarith, by linarith⟩
    obtain ⟨rf, hrf, rfl⟩ :=
      dualEffectCone_proportional_of_edge_zero hf_dual hj_mem fun k hk ↦ (hker_fg k hk).1
    obtain ⟨rg, hrg, rfl⟩ :=
      dualEffectCone_proportional_of_edge_zero hg_dual hj_mem fun k hk ↦ (hker_fg k hk).2
    refine ⟨⟨rf / c, div_nonneg hrf (le_of_lt hc0), ?_⟩,
      ⟨rg / c, div_nonneg hrg (le_of_lt hc0), ?_⟩⟩ <;>
      (rw [smul_smul]; congr 1; field_simp [ne_of_gt hc0])

lemma squareBitM13_isFineGrained : squareBitGPT.IsFineGrained squareBitM13 := by
  rw [GPT.isFineGrained_iff_all_rayExtreme squareBitGPT squareBitGPT_isNoRestriction]
  refine ⟨squareBitM13_isMeasurement, fun i ↦ ?_⟩
  rw [squareBitGPT_isRayExtreme_iff]; fin_cases i
  · exact ⟨1, by decide, 1, ⟨zero_lt_one, le_rfl⟩, by simp⟩
  · exact ⟨3, by decide, 1, ⟨zero_lt_one, le_rfl⟩, by simp⟩

lemma squareBitM24_isFineGrained : squareBitGPT.IsFineGrained squareBitM24 := by
  rw [GPT.isFineGrained_iff_all_rayExtreme squareBitGPT squareBitGPT_isNoRestriction]
  refine ⟨squareBitM24_isMeasurement, fun i ↦ ?_⟩
  rw [squareBitGPT_isRayExtreme_iff]; fin_cases i
  · exact ⟨2, by decide, 1, ⟨zero_lt_one, le_rfl⟩, by simp⟩
  · exact ⟨4, by decide, 1, ⟨zero_lt_one, le_rfl⟩, by simp⟩

/-- Operational purity in `squareBitGPT` coincides with the topological boundary of `S_□`:
`squareBitGPT.IsPureState ω` holds iff `ω ∈ squareBitStates` and `max |ω 0| |ω 1| = 1`. -/
theorem squareBit_isPureState_iff_boundary {ω : Fin 3 → ℝ} :
    squareBitGPT.IsPureState ω ↔ ω ∈ squareBitStates ∧ max |ω 0| |ω 1| = 1 := by
  rw [GPT.isPureState_iff, squareBitGPT_states]
  constructor
  · rintro ⟨hω, k, M, hfg, i, hi⟩
    refine ⟨hω, ?_⟩
    obtain ⟨⟨hx0, hx1⟩, ⟨hy0, hy1⟩, hz⟩ := mem_squareBitStates_iff.mp hω
    have hray := ((GPT.isFineGrained_iff_all_rayExtreme squareBitGPT
      squareBitGPT_isNoRestriction).mp hfg).2 i
    obtain ⟨j, hj_mem, c, ⟨hc0, hc1⟩, hMi⟩ := squareBitGPT_isRayExtreme_iff.mp hray
    rw [hMi, LinearMap.smul_apply, smul_eq_mul] at hi
    have hj_eff : squareBitExtremeEffect j ∈ squareBitEffects := by
      rw [squareBitEffects_def]; exact subset_convexHull ℝ _ ⟨j, rfl⟩
    have hej_mem := mem_squareBitEffects_iff.mp hj_eff ω hω
    have hej_eq_one : squareBitExtremeEffect j ω = 1 := by nlinarith [hej_mem.1, hej_mem.2]
    have hm_le : max |ω 0| |ω 1| ≤ 1 := max_le (abs_le.mpr ⟨hx0, hx1⟩) (abs_le.mpr ⟨hy0, hy1⟩)
    apply le_antisymm hm_le
    rcases mem_four_iff.mp hj_mem with rfl | rfl | rfl | rfl
    · simp only [squareBitExtremeEffect_one_apply, hz] at hej_eq_one
      exact le_max_of_le_right (le_trans (by linarith) (le_abs_self _))
    · simp only [squareBitExtremeEffect_two_apply, hz] at hej_eq_one
      exact le_max_of_le_left (le_trans (by linarith) (le_abs_self _))
    · simp only [squareBitExtremeEffect_three_apply, hz] at hej_eq_one
      exact le_max_of_le_right (le_trans (by linarith) (neg_le_abs _))
    · simp only [squareBitExtremeEffect_four_apply, hz] at hej_eq_one
      exact le_max_of_le_left (le_trans (by linarith) (neg_le_abs _))
  · rintro ⟨hω, hmax⟩
    obtain ⟨_, _, hz⟩ := mem_squareBitStates_iff.mp hω
    refine ⟨hω, ?_⟩
    rcases max_choice |ω 0| |ω 1| with h0 | h1
    · rw [h0] at hmax
      rcases eq_or_eq_neg_of_abs_eq hmax with hx | hx
      · exact ⟨2, squareBitM24, squareBitM24_isFineGrained, 0, by simp [hx, hz]; norm_num⟩
      · exact ⟨2, squareBitM24, squareBitM24_isFineGrained, 1, by simp [hx, hz]; norm_num⟩
    · rw [h1] at hmax
      rcases eq_or_eq_neg_of_abs_eq hmax with hy | hy
      · exact ⟨2, squareBitM13, squareBitM13_isFineGrained, 0, by simp [hy, hz]; norm_num⟩
      · exact ⟨2, squareBitM13, squareBitM13_isFineGrained, 1, by simp [hy, hz]; norm_num⟩

/-- The geometric extreme points of `squareBitStates` form a strict subset of its operationally
pure states (for instance, the edge midpoint `(-1, 0, 1)` is operationally pure but not an extreme
point). -/
theorem squareBitStates_extremePoints_ssubset_pureStates :
    squareBitStates.extremePoints ℝ ⊂ {ω | squareBitGPT.IsPureState ω} := by
  rw [squareBitStates_extremePoints]
  refine ⟨?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    rw [Set.mem_ofPred_eq, squareBit_isPureState_iff_boundary]
    exact ⟨squareBitVertex_mem_states i, by fin_cases i <;> simp⟩
  · intro hsub
    have hpure : ![-1, 0, 1] ∈ {ω : Fin 3 → ℝ | squareBitGPT.IsPureState ω} := by
      rw [Set.mem_ofPred_eq, squareBit_isPureState_iff_boundary, mem_squareBitStates_iff]; simp
    obtain ⟨i, hi⟩ := hsub hpure
    have h1 := congrFun hi 1
    fin_cases i <;> simp at h1

/-- On `squareBitStates`, `squareBitVNEntropy ω = 0` holds iff `ω` is operationally pure. -/
theorem squareBitVNEntropy_eq_zero_iff_isPureState {ω : Fin 3 → ℝ} (hω : ω ∈ squareBitStates) :
    squareBitVNEntropy ω = 0 ↔ squareBitGPT.IsPureState ω := by
  rw [squareBitVNEntropy_def, Real.binEntropy_eq_zero, squareBit_isPureState_iff_boundary]
  have hm_nn : 0 ≤ max |ω 0| |ω 1| := le_trans (abs_nonneg _) (le_max_left _ _)
  exact ⟨fun h ↦ h.elim (fun h0 ↦ by linarith) (fun h1 ↦ ⟨hω, by linarith⟩),
    fun h ↦ Or.inr (by linarith [h.2])⟩

/-- Boundary counterexample to the unguarded formula `fun p q ↦ binEntropy (max p q)` on `S_□`:
at the operationally pure boundary state `squareBitState 0 (1/2) = (-1, 0, 1)`, `binEntropy
(max 0 (1/2)) = log 2 > 0`, and a reversible `90°` rotation maps it to `squareBitState (1/2) 1`,
where `binEntropy (max (1/2) 1) = 0`. -/
theorem literal_vnEntropy_false_on_boundary_and_not_monotone :
    (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧ (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
    (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 ∧
    squareBitGPT.IsPureState (squareBitState 0 (1 / 2)) ∧
    Real.binEntropy (max (0 : ℝ) (1 / 2)) = Real.log 2 ∧ 0 < Real.log 2 ∧
    (∃ R ∈ squareBitGPT.reversibleChannels,
      R (squareBitState 0 (1 / 2)) = squareBitState (1 / 2) 1) ∧
    Real.binEntropy (max (1 / 2 : ℝ) 1) = 0 := by
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h12 : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hpure : squareBitGPT.IsPureState (squareBitState 0 (1 / 2)) := by
    rw [squareBit_isPureState_iff_boundary]
    exact ⟨squareBitState_mem_states h0 h12, by simp⟩
  have hmax1 : max (0 : ℝ) (1 / 2) = 2⁻¹ := by norm_num
  have hmax2 : max (1 / 2 : ℝ) 1 = 1 := by norm_num
  refine ⟨h0, h12, h1, hpure, by rw [hmax1, Real.binEntropy_two_inv],
    Real.log_pos (by norm_num), ?_, by rw [hmax2, Real.binEntropy_one]⟩
  refine ⟨squareBitExtremeChannel ((1, true), (0, false)), ?_, ?_⟩
  · rw [squareBit_reversibleChannels_eq]
    exact ⟨((1, true), (0, false)), by simp, rfl⟩
  · rw [squareBitExtremeChannel_def]
    ext j; fin_cases j <;> simp [dotProduct]; norm_num

private lemma sum_by_effect_idx {M : Type*} [AddCommMonoid M] {k : ℕ}
    (j : Fin k → Fin 6) (f : Fin k → M) :
    ∑ a : Fin k, f a = ∑ r : Fin 6, ∑ a ∈ Finset.univ.filter (fun a ↦ j a = r), f a := by
  have hpoint : ∀ a : Fin k, f a = ∑ r : Fin 6, if j a = r then f a else 0 := fun a ↦ by simp
  conv_lhs => arg 2; ext a; rw [hpoint a]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_filter]

/-- Short-Wehner operational measurement entropy coincides with `squareBitVNEntropy` on all
normalized square-bit states `ω ∈ squareBitStates`. -/
theorem squareBit_measurementEntropy_eq_vnEntropy {ω : Fin 3 → ℝ} (hω : ω ∈ squareBitStates) :
    squareBitGPT.measurementEntropy ω = squareBitVNEntropy ω := by
  have hω_gpt : ω ∈ squareBitGPT.states := by rwa [squareBitGPT_states]
  obtain ⟨p, hp, q, hq, rfl⟩ := mem_squareBitStates_iff_exists_prob.mp hω
  rw [squareBitVNEntropy_squareBitState_eq_min hp hq, GPT.measurementEntropy_def]
  have hm13_ent : Real.binEntropy q ∈
      squareBitGPT.fineGrainedOutcomeEntropies (squareBitState p q) := by
    rw [GPT.mem_fineGrainedOutcomeEntropies_iff]
    refine ⟨2, squareBitM13, squareBitM13_isFineGrained, ?_⟩
    rw [Fin.sum_univ_two, squareBitM13_zero, squareBitM13_one, squareBitExtremeEffect_one_apply,
      squareBitExtremeEffect_three_apply, squareBitState_one, squareBitState_two,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    congr 1 <;> ring_nf
  have hm24_ent : Real.binEntropy p ∈
      squareBitGPT.fineGrainedOutcomeEntropies (squareBitState p q) := by
    rw [GPT.mem_fineGrainedOutcomeEntropies_iff]
    refine ⟨2, squareBitM24, squareBitM24_isFineGrained, ?_⟩
    rw [Fin.sum_univ_two, squareBitM24_zero, squareBitM24_one, squareBitExtremeEffect_two_apply,
      squareBitExtremeEffect_four_apply, squareBitState_zero, squareBitState_two,
      Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub]
    congr 1 <;> ring_nf
  have hbdd := squareBitGPT.bddBelow_fineGrainedOutcomeEntropies hω_gpt
  apply le_antisymm
  · exact le_min (csInf_le hbdd hm24_ent) (csInf_le hbdd hm13_ent)
  · refine le_csInf ⟨Real.binEntropy q, hm13_ent⟩ ?_
    rintro s hs
    rw [GPT.mem_fineGrainedOutcomeEntropies_iff] at hs
    rcases hs with ⟨k, M, hfg, rfl⟩
    obtain ⟨hM_meas, hM_ray⟩ := (GPT.isFineGrained_iff_all_rayExtreme squareBitGPT
      squareBitGPT_isNoRestriction).mp hfg
    rw [GPT.isMeasurement_iff, squareBitGPT_unitEffect] at hM_meas
    have hex : ∀ a : Fin k, ∃ j ∈ ({1, 2, 3, 4} : Finset (Fin 6)),
        ∃ c ∈ Set.Ioc (0 : ℝ) 1, M a = c • squareBitExtremeEffect j :=
      fun a ↦ squareBitGPT_isRayExtreme_iff.mp (hM_ray a)
    choose j hj_mem c hc_mem hM_eq using hex
    let W : Fin 6 → ℝ := fun r ↦ ∑ a ∈ Finset.univ.filter (fun a ↦ j a = r), c a
    have hW_nn : ∀ r : Fin 6, 0 ≤ W r := fun r ↦
      Finset.sum_nonneg fun a _ ↦ le_of_lt (hc_mem a).1
    have hW0 : W 0 = 0 := Finset.sum_eq_zero fun a ha ↦ by
      have := hj_mem a; rw [(Finset.mem_filter.mp ha).2] at this; simp at this
    have hW5 : W 5 = 0 := Finset.sum_eq_zero fun a ha ↦ by
      have := hj_mem a; rw [(Finset.mem_filter.mp ha).2] at this; simp at this
    have hunit_sum : ∑ r : Fin 6, W r • squareBitExtremeEffect r = squareBitUnitEffect := by
      rw [← hM_meas.2, sum_by_effect_idx j M]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      dsimp [W]; rw [Finset.sum_smul]
      exact Finset.sum_congr rfl fun a ha ↦ by rw [hM_eq a, (Finset.mem_filter.mp ha).2]
    have hu0 := LinearMap.congr_fun hunit_sum (Pi.single 0 1)
    have hu1 := LinearMap.congr_fun hunit_sum (Pi.single 1 1)
    have hu2 := LinearMap.congr_fun hunit_sum (Pi.single 2 1)
    have hsum_eval : ∀ ω₀ : Fin 3 → ℝ,
        (∑ r : Fin 6, W r • squareBitExtremeEffect r) ω₀ =
          ∑ r : Fin 6, W r * squareBitExtremeEffect r ω₀ := fun ω₀ ↦ by simp
    rw [hsum_eval, Fin.sum_univ_six, hW0, hW5] at hu0 hu1 hu2
    simp only [squareBitExtremeEffect_zero_apply, squareBitExtremeEffect_one_apply,
      squareBitExtremeEffect_two_apply, squareBitExtremeEffect_three_apply,
      squareBitExtremeEffect_four_apply, squareBitExtremeEffect_five_apply,
      squareBitUnitEffect_apply, Pi.single_eq_same, Pi.single_eq_of_ne, Ne,
      Fin.reduceEq, not_false_eq_true] at hu0 hu1 hu2
    have hW3 : W 3 = W 1 := by linarith
    have hW4 : W 4 = W 2 := by linarith
    have hW12 : W 1 + W 2 = 1 := by linarith
    have hterm_ge : ∀ a : Fin k,
        c a * Real.negMulLog (squareBitExtremeEffect (j a) (squareBitState p q)) ≤
          Real.negMulLog (M a (squareBitState p q)) := by
      intro a
      rw [hM_eq a, LinearMap.smul_apply, smul_eq_mul, Real.negMulLog_mul]
      have hj_eff : squareBitExtremeEffect (j a) ∈ squareBitEffects := by
        rw [squareBitEffects_def]; exact subset_convexHull ℝ _ ⟨j a, rfl⟩
      have he_nn := (mem_squareBitEffects_iff.mp hj_eff _ (squareBitState_mem_states hp hq)).1
      have hc_nml := Real.negMulLog_nonneg (le_of_lt (hc_mem a).1) (hc_mem a).2
      linarith [mul_nonneg he_nn hc_nml]
    have hsum_ge : ∑ a : Fin k,
        c a * Real.negMulLog (squareBitExtremeEffect (j a) (squareBitState p q)) ≤
          ∑ a : Fin k, Real.negMulLog (M a (squareBitState p q)) :=
      Finset.sum_le_sum fun a _ ↦ hterm_ge a
    have hgroup : ∑ a : Fin k,
        c a * Real.negMulLog (squareBitExtremeEffect (j a) (squareBitState p q)) =
          W 1 * Real.binEntropy q + W 2 * Real.binEntropy p := by
      rw [sum_by_effect_idx j]
      have hfib : ∀ r : Fin 6,
          ∑ a ∈ Finset.univ.filter (fun a ↦ j a = r),
              c a * Real.negMulLog (squareBitExtremeEffect (j a) (squareBitState p q)) =
            W r * Real.negMulLog (squareBitExtremeEffect r (squareBitState p q)) := fun r ↦ by
        dsimp [W]; rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun a ha ↦ by rw [(Finset.mem_filter.mp ha).2]
      simp only [hfib]
      rw [Fin.sum_univ_six, hW0, hW5, hW3, hW4]
      have he1 : squareBitExtremeEffect 1 (squareBitState p q) = q := by simp; ring
      have he2 : squareBitExtremeEffect 2 (squareBitState p q) = p := by simp; ring
      have he3 : squareBitExtremeEffect 3 (squareBitState p q) = 1 - q := by simp; ring
      have he4 : squareBitExtremeEffect 4 (squareBitState p q) = 1 - p := by simp; ring
      rw [he1, he2, he3, he4, Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub p,
        Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub q]
      ring
    have hmin_le : min (Real.binEntropy p) (Real.binEntropy q) ≤
        W 1 * Real.binEntropy q + W 2 * Real.binEntropy p := by
      have h1 := mul_le_mul_of_nonneg_left (min_le_right (Real.binEntropy p) (Real.binEntropy q))
        (hW_nn 1)
      have h2 := mul_le_mul_of_nonneg_left (min_le_left (Real.binEntropy p) (Real.binEntropy q))
        (hW_nn 2)
      calc min (Real.binEntropy p) (Real.binEntropy q)
          = (W 1 + W 2) * min (Real.binEntropy p) (Real.binEntropy q) := by rw [hW12, one_mul]
        _ = W 1 * min (Real.binEntropy p) (Real.binEntropy q) +
            W 2 * min (Real.binEntropy p) (Real.binEntropy q) := by ring
        _ ≤ W 1 * Real.binEntropy q + W 2 * Real.binEntropy p := add_le_add h1 h2
    linarith

end Papers.arxiv_2406_08803
