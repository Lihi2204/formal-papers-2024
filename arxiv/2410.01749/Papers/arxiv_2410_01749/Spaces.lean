module

public import Mathlib.Analysis.InnerProductSpace.ProdL2
public import Mathlib.Probability.Process.Filtration

import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-!
# Adapted $L^2$ Spaces and Shifted Filtration (`arXiv:2410.01749`)

This module formalizes the discrete-time filtered probability spaces, unit-variance martingale
difference sequences, adapted $L^2$ and $L^\infty$ spaces, deterministic slice-zero isometries,
monotone slice inclusions, and path inner-product telescoping identities for Section 2 of
Zhipeng Niu, Qingxin Meng, Xun Li, and Maoning Tang,
*Fully Coupled Nonlinear FBS$\Delta$Es: Solvability and LQ Control Insights* (`arXiv:2410.01749`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2410_01749.shiftedFiltration`: shifted filtration
  $\mathcal{G}_k = \mathcal{F}_{k-1}$ with $\mathcal{G}_0 = \mathcal{F}_{-1} = \bot$.
* `Papers.arxiv_2410_01749.IsMartingaleDiffSeq`: unit-variance martingale difference sequence
  predicate.
* `Papers.arxiv_2410_01749.SliceL2`, `Papers.arxiv_2410_01749.TerminalL2`,
  `Papers.arxiv_2410_01749.AdaptedStepL2`, `Papers.arxiv_2410_01749.AdaptedPathL2`,
  `Papers.arxiv_2410_01749.AdmissibleControlL2`, `Papers.arxiv_2410_01749.CoupledPathL2`,
  `Papers.arxiv_2410_01749.DriverTupleL2`, `Papers.arxiv_2410_01749.PerturbationSpace`:
  adapted $L^2$ spaces and product spaces.
* `Papers.arxiv_2410_01749.IsTerminalEssBounded`,
  `Papers.arxiv_2410_01749.IsAdaptedEssBounded`: essential boundedness predicates for terminal
  and adapted matrix/vector processes.
* `Papers.arxiv_2410_01749.constSliceL2`, `Papers.arxiv_2410_01749.sliceZeroIso`,
  `Papers.arxiv_2410_01749.castSliceL2`: deterministic slice-zero isometry and monotone slice
  inclusions.
* `Papers.arxiv_2410_01749.inner_adaptedPathL2_last_sub_zero`: discrete telescoping identity for
  adapted $L^2$ paths.

## Source correspondence

* Section 2: filtration $\mathcal{F}_{k-1}$ (`shiftedFiltration`),
  unit-variance martingale difference condition (`IsMartingaleDiffSeq`), spaces
  $L^2_{\mathcal{F}_{N-1}}(\Omega; \mathbb{H})$, $L^\infty_{\mathcal{F}_{N-1}}(\Omega; \mathbb{H})$,
  $L^2_{\mathbb{F}}(\mathbb{T}; \mathbb{H})$, $L^\infty_{\mathbb{F}}(\mathbb{T}; \mathbb{H})$,
  $\mathbb{U}$, $N^2(\overline{\mathbb{T}}; \mathbb{R}^{2n})$,
  $\mathcal{N}^2(\mathbb{T}; \mathbb{R}^{3n})$, and $\mathcal{H}(\overline{\mathbb{T}})$.
* Note on indexing convention: Section 2's introductory display writes
  $w_{k+1} \mid \mathcal{F}_k$ and $(w_{k+1})^\top$, whereas throughout Section 1 and all
  recursions and proofs in Sections 2–4, $w_k$ ($k \in \mathbb{T}$) is $\mathbb{R}$-valued,
  $\mathcal{F}_k$-measurable, and conditioned on $\mathcal{F}_{k-1}$
  ($\mathcal{F}_{-1} = \{\emptyset, \Omega\}$), formalized in `IsMartingaleDiffSeq`.

## Formalization Notes

None.
-/

public section

open MeasureTheory Filter ProbabilityTheory

open scoped ENNReal NNReal Topology InnerProductSpace BigOperators

namespace Papers.arxiv_2410_01749

/-! ### 1. Shifted Filtration -/

section ShiftedFiltration

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}

/-- Shifted filtration $\mathcal{G}_k = \mathcal{F}_{k-1}$ on `Fin (N + 1)` with
$\mathcal{G}_0 = \bot$ representing $\mathcal{F}_{-1} = \{\emptyset, \Omega\}$. -/
def shiftedFiltration (ℱ : Filtration (Fin N) mΩ) : Filtration (Fin (N + 1)) mΩ where
  seq := Fin.cases ⊥ (fun k ↦ ℱ k)
  mono' i j hij := by
    induction i using Fin.cases with
    | zero => exact bot_le
    | succ i' =>
      induction j using Fin.cases with
      | zero => exact absurd hij (Fin.succ_pos i').not_ge
      | succ j' =>
        simp only [Fin.cases_succ]
        exact ℱ.mono (Fin.succ_le_succ_iff.mp hij)
  le' i := by
    induction i using Fin.cases with
    | zero => exact bot_le
    | succ k => exact ℱ.le k

/-- Definitional unfolding of `shiftedFiltration` at an index `k : Fin (N + 1)`. -/
theorem shiftedFiltration_def (ℱ : Filtration (Fin N) mΩ) (k : Fin (N + 1)) :
    shiftedFiltration ℱ k = Fin.cases (⊥ : MeasurableSpace Ω) (fun j ↦ ℱ j) k := by
  rfl

@[simp, grind =]
theorem shiftedFiltration_zero (ℱ : Filtration (Fin N) mΩ) :
    shiftedFiltration ℱ 0 = ⊥ := by
  rfl

@[simp, grind =]
theorem shiftedFiltration_succ (ℱ : Filtration (Fin N) mΩ) (k : Fin N) :
    shiftedFiltration ℱ k.succ = ℱ k := by
  rfl

@[simp, grind =]
theorem shiftedFiltration_last (ℱ : Filtration (Fin N) mΩ) (hN : 0 < N) :
    shiftedFiltration ℱ (Fin.last N) = ℱ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
  have hlast : Fin.last N = Fin.succ ⟨N - 1, Nat.sub_lt hN Nat.one_pos⟩ := by
    ext
    simp [Nat.sub_add_cancel hN]
  rw [hlast, shiftedFiltration_succ]

/-- `Fact` instance providing `shiftedFiltration ℱ k ≤ mΩ` for completeness of `lpMeas`. -/
instance instFactShiftedFiltrationLe (ℱ : Filtration (Fin N) mΩ) (k : Fin (N + 1)) :
    Fact (shiftedFiltration ℱ k ≤ mΩ) :=
  ⟨(shiftedFiltration ℱ).le k⟩

end ShiftedFiltration

/-! ### 2. Unit-Variance Martingale Difference Sequence -/

section MartingaleDiffSeq

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}

/-- A sequence `w : Fin N → Ω → ℝ` is a unit-variance martingale difference sequence with
respect to `ℱ` and `P` if each `w k` is `ℱ k`-strongly measurable, square-integrable, and
satisfies $\mathbb{E}[w_k \mid \mathcal{F}_{k-1}] = 0$ and
$\mathbb{E}[w_k^2 \mid \mathcal{F}_{k-1}] = 1$ almost surely. -/
def IsMartingaleDiffSeq (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (w : Fin N → Ω → ℝ) : Prop :=
  (∀ k : Fin N, StronglyMeasurable[ℱ k] (w k)) ∧
  (∀ k : Fin N, MemLp (w k) 2 P) ∧
  (∀ k : Fin N, P[w k | shiftedFiltration ℱ k.castSucc] =ᵐ[P] 0) ∧
  (∀ k : Fin N, P[fun ω ↦ (w k ω) ^ 2 | shiftedFiltration ℱ k.castSucc] =ᵐ[P] 1)

/-- Definitional equality for `IsMartingaleDiffSeq`. -/
theorem isMartingaleDiffSeq_def (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (w : Fin N → Ω → ℝ) :
    IsMartingaleDiffSeq ℱ P w =
      ((∀ k : Fin N, StronglyMeasurable[ℱ k] (w k)) ∧
       (∀ k : Fin N, MemLp (w k) 2 P) ∧
       (∀ k : Fin N, P[w k | shiftedFiltration ℱ k.castSucc] =ᵐ[P] 0) ∧
       (∀ k : Fin N, P[fun ω ↦ (w k ω) ^ 2 | shiftedFiltration ℱ k.castSucc] =ᵐ[P] 1)) := by
  rfl

@[simp, grind =]
theorem isMartingaleDiffSeq_iff (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (w : Fin N → Ω → ℝ) :
    IsMartingaleDiffSeq ℱ P w ↔
      (∀ k : Fin N, StronglyMeasurable[ℱ k] (w k)) ∧
      (∀ k : Fin N, MemLp (w k) 2 P) ∧
      (∀ k : Fin N, P[w k | shiftedFiltration ℱ k.castSucc] =ᵐ[P] 0) ∧
      (∀ k : Fin N, P[fun ω ↦ (w k ω) ^ 2 | shiftedFiltration ℱ k.castSucc] =ᵐ[P] 1) := by
  rfl

/-- Strong measurability of each component of a martingale difference sequence. -/
theorem IsMartingaleDiffSeq.stronglyMeasurable {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}
    {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w) (k : Fin N) :
    StronglyMeasurable[ℱ k] (w k) :=
  hw.1 k

/-- Square-integrability of each component of a martingale difference sequence. -/
theorem IsMartingaleDiffSeq.memLp_two {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}
    {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w) (k : Fin N) :
    MemLp (w k) 2 P :=
  hw.2.1 k

/-- Conditional mean-zero property of a martingale difference sequence. -/
theorem IsMartingaleDiffSeq.condExp_eq_zero {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}
    {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w) (k : Fin N) :
    P[w k | shiftedFiltration ℱ k.castSucc] =ᵐ[P] 0 :=
  hw.2.2.1 k

/-- Conditional unit-variance property of a martingale difference sequence. -/
theorem IsMartingaleDiffSeq.condExp_sq_eq_one {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}
    {w : Fin N → Ω → ℝ} (hw : IsMartingaleDiffSeq ℱ P w) (k : Fin N) :
    P[fun ω ↦ (w k ω) ^ 2 | shiftedFiltration ℱ k.castSucc] =ᵐ[P] 1 :=
  hw.2.2.2 k

end MartingaleDiffSeq

/-! ### 3. Adapted $L^2$ Spaces and Essential Boundedness Predicates -/

section AdaptedSpaces

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}

/-- Adapted $L^2$ slice at time index `k : Fin (N + 1)` with respect to `shiftedFiltration ℱ k`. -/
abbrev SliceL2 (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) (k : Fin (N + 1))
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] : Type _ :=
  ↥(MeasureTheory.lpMeas H ℝ (shiftedFiltration ℱ k) 2 P)

/-- Terminal $L^2_{\mathcal{F}_{N-1}}(\Omega; \mathbb{H})$ space at `Fin.last N`. -/
abbrev TerminalL2 (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] : Type _ :=
  SliceL2 ℱ P (Fin.last N) H

/-- Adapted step $L^2_{\mathbb{F}}(\mathbb{T}; \mathbb{H})$ process space over `Fin N`. -/
abbrev AdaptedStepL2 (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] : Type _ :=
  PiLp 2 (fun k : Fin N ↦ SliceL2 ℱ P k.castSucc H)

/-- Adapted path $L^2_{\mathbb{F}}(\overline{\mathbb{T}}; \mathbb{H})$ process space over
`Fin (N + 1)`. -/
abbrev AdaptedPathL2 (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (H : Type*) [NormedAddCommGroup H] [NormedSpace ℝ H] : Type _ :=
  PiLp 2 (fun k : Fin (N + 1) ↦ SliceL2 ℱ P k H)

/-- Admissible control space $\mathbb{U} = L^2_{\mathbb{F}}(\mathbb{T}; \mathbb{R}^m)$. -/
abbrev AdmissibleControlL2 (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) (m : ℕ) : Type _ :=
  AdaptedStepL2 ℱ P (EuclideanSpace ℝ (Fin m))

/-- Coupled path space $N^2(\overline{\mathbb{T}}; \mathbb{R}^{2n})$. -/
abbrev CoupledPathL2 (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) (n : ℕ) : Type _ :=
  WithLp 2 (AdaptedPathL2 ℱ P (EuclideanSpace ℝ (Fin n)) ×
    AdaptedPathL2 ℱ P (EuclideanSpace ℝ (Fin n)))

/-- Driver tuple space $\mathcal{N}^2(\mathbb{T}; \mathbb{R}^{3n})$. -/
abbrev DriverTupleL2 (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) (n : ℕ) : Type _ :=
  WithLp 2 (AdaptedStepL2 ℱ P (EuclideanSpace ℝ (Fin n)) ×
    WithLp 2 (AdaptedStepL2 ℱ P (EuclideanSpace ℝ (Fin n)) ×
      AdaptedStepL2 ℱ P (EuclideanSpace ℝ (Fin n))))

/-- Perturbation data space $\mathcal{H}(\overline{\mathbb{T}})$. -/
abbrev PerturbationSpace (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) (n : ℕ) : Type _ :=
  WithLp 2 (EuclideanSpace ℝ (Fin n) ×
    WithLp 2 (TerminalL2 ℱ P (EuclideanSpace ℝ (Fin n)) × DriverTupleL2 ℱ P n))

section NormIdentities

private lemma integrable_sq_norm_lp {P : Measure Ω} {H : Type*} [NormedAddCommGroup H]
    {f : MeasureTheory.Lp H 2 P} :
    Integrable (fun ω ↦ ‖(f : Ω → H) ω‖ ^ 2) P :=
  (memLp_two_iff_integrable_sq_norm (Lp.aestronglyMeasurable f)).mp (Lp.memLp f)

section Normed

variable {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω} {H : Type*}
  [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Squared norm of a `SliceL2` element as a Bochner integral. -/
theorem norm_sliceL2_sq {k : Fin (N + 1)} (u : SliceL2 ℱ P k H) :
    ‖u‖ ^ 2 = ∫ ω, ‖((u : MeasureTheory.Lp H 2 P) : Ω → H) ω‖ ^ 2 ∂P := by
  have hf : Integrable (fun ω ↦ ‖((u : MeasureTheory.Lp H 2 P) : Ω → H) ω‖ ^ 2) P :=
    integrable_sq_norm_lp
  have h2 : (2 : ℝ≥0∞).toReal = 2 := by simp
  change ‖(u : MeasureTheory.Lp H 2 P)‖ ^ 2 = _
  rw [Lp.norm_def, ← ENNReal.toReal_pow,
    eLpNorm_eq_eLpNorm' two_ne_zero ENNReal.ofNat_ne_top (Lp.aestronglyMeasurable _), eLpNorm',
    ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, one_div, h2, Nat.cast_ofNat,
    inv_mul_cancel₀ two_ne_zero, ENNReal.rpow_one,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all P fun _ ↦ sq_nonneg _) hf.1]
  congr 1
  refine lintegral_congr_ae (ae_of_all P fun ω ↦ ?_)
  dsimp only
  rw [← ofReal_norm, ← Real.rpow_two, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two]

/-- Squared norm of an `AdaptedStepL2` element as a sum of slice norms squared. -/
theorem norm_adaptedStepL2_sq (u : AdaptedStepL2 ℱ P H) :
    ‖u‖ ^ 2 = ∑ k : Fin N, ‖u k‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ u

/-- Squared norm of an `AdaptedStepL2` element as an expectation of the sum of squared norms. -/
theorem norm_adaptedStepL2_sq_eq_integral (u : AdaptedStepL2 ℱ P H) :
    ‖u‖ ^ 2 =
      ∫ ω, ∑ k : Fin N, ‖((u k : MeasureTheory.Lp H 2 P) : Ω → H) ω‖ ^ 2 ∂P := by
  rw [norm_adaptedStepL2_sq]
  simp_rw [norm_sliceL2_sq]
  rw [← integral_finsetSum _ fun _ _ ↦ integrable_sq_norm_lp]

/-- Squared norm of an `AdaptedPathL2` element as a sum of slice norms squared. -/
theorem norm_adaptedPathL2_sq (x : AdaptedPathL2 ℱ P H) :
    ‖x‖ ^ 2 = ∑ k : Fin (N + 1), ‖x k‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ x

/-- Squared norm of an `AdaptedPathL2` element as an expectation of the sum of squared norms. -/
theorem norm_adaptedPathL2_sq_eq_integral (x : AdaptedPathL2 ℱ P H) :
    ‖x‖ ^ 2 =
      ∫ ω, ∑ k : Fin (N + 1), ‖((x k : MeasureTheory.Lp H 2 P) : Ω → H) ω‖ ^ 2 ∂P := by
  rw [norm_adaptedPathL2_sq]
  simp_rw [norm_sliceL2_sq]
  rw [← integral_finsetSum _ fun _ _ ↦ integrable_sq_norm_lp]

/-- Squared norm of a `CoupledPathL2` element as a sum of component slice norms squared. -/
theorem norm_coupledPathL2_sq {n : ℕ} (z : CoupledPathL2 ℱ P n) :
    ‖z‖ ^ 2 = ∑ k : Fin (N + 1), ‖z.fst k‖ ^ 2 + ∑ k : Fin (N + 1), ‖z.snd k‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, norm_adaptedPathL2_sq, norm_adaptedPathL2_sq]

/-- Squared norm of a `CoupledPathL2` element as a Bochner integral. -/
theorem norm_coupledPathL2_sq_eq_integral {n : ℕ}
    (z : CoupledPathL2 ℱ P n) :
    ‖z‖ ^ 2 = ∫ ω,
      (∑ k : Fin (N + 1),
        ‖((z.fst k : MeasureTheory.Lp (EuclideanSpace ℝ (Fin n)) 2 P) :
          Ω → EuclideanSpace ℝ (Fin n)) ω‖ ^ 2 +
       ∑ k : Fin (N + 1),
        ‖((z.snd k : MeasureTheory.Lp (EuclideanSpace ℝ (Fin n)) 2 P) :
          Ω → EuclideanSpace ℝ (Fin n)) ω‖ ^ 2) ∂P := by
  rw [WithLp.prod_norm_sq_eq_of_L2, norm_adaptedPathL2_sq_eq_integral,
    norm_adaptedPathL2_sq_eq_integral]
  exact (integral_add
    (integrable_finsetSum Finset.univ fun _ _ ↦ integrable_sq_norm_lp)
    (integrable_finsetSum Finset.univ fun _ _ ↦ integrable_sq_norm_lp)).symm

/-- Squared norm of a `DriverTupleL2` element as a sum of component slice norms squared. -/
theorem norm_driverTupleL2_sq {n : ℕ} (ρ : DriverTupleL2 ℱ P n) :
    ‖ρ‖ ^ 2 =
      ∑ k : Fin N, ‖ρ.fst k‖ ^ 2 + ∑ k : Fin N, ‖ρ.snd.fst k‖ ^ 2 +
        ∑ k : Fin N, ‖ρ.snd.snd k‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
    norm_adaptedStepL2_sq, norm_adaptedStepL2_sq, norm_adaptedStepL2_sq, add_assoc]

/-- Squared norm of a `DriverTupleL2` element as a Bochner integral. -/
theorem norm_driverTupleL2_sq_eq_integral {n : ℕ}
    (ρ : DriverTupleL2 ℱ P n) :
    ‖ρ‖ ^ 2 = ∫ ω,
      (∑ k : Fin N,
        ‖((ρ.fst k : MeasureTheory.Lp (EuclideanSpace ℝ (Fin n)) 2 P) :
          Ω → EuclideanSpace ℝ (Fin n)) ω‖ ^ 2 +
       ∑ k : Fin N,
        ‖((ρ.snd.fst k : MeasureTheory.Lp (EuclideanSpace ℝ (Fin n)) 2 P) :
          Ω → EuclideanSpace ℝ (Fin n)) ω‖ ^ 2 +
       ∑ k : Fin N,
        ‖((ρ.snd.snd k : MeasureTheory.Lp (EuclideanSpace ℝ (Fin n)) 2 P) :
          Ω → EuclideanSpace ℝ (Fin n)) ω‖ ^ 2) ∂P := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2,
    norm_adaptedStepL2_sq_eq_integral, norm_adaptedStepL2_sq_eq_integral,
    norm_adaptedStepL2_sq_eq_integral]
  have hsum : ∀ u : AdaptedStepL2 ℱ P (EuclideanSpace ℝ (Fin n)),
      Integrable (fun ω ↦ ∑ k : Fin N,
        ‖((u k : MeasureTheory.Lp (EuclideanSpace ℝ (Fin n)) 2 P) :
          Ω → EuclideanSpace ℝ (Fin n)) ω‖ ^ 2) P :=
    fun _ ↦ integrable_finsetSum Finset.univ fun _ _ ↦ integrable_sq_norm_lp
  have hbc : ∫ ω,
      ∑ k : Fin N, ‖((ρ.snd.fst k : MeasureTheory.Lp (EuclideanSpace ℝ (Fin n)) 2 P) :
        Ω → EuclideanSpace ℝ (Fin n)) ω‖ ^ 2 ∂P +
      ∫ ω, ∑ k : Fin N, ‖((ρ.snd.snd k : MeasureTheory.Lp (EuclideanSpace ℝ (Fin n)) 2 P) :
        Ω → EuclideanSpace ℝ (Fin n)) ω‖ ^ 2 ∂P =
      ∫ ω, ∑ k : Fin N, ‖((ρ.snd.fst k : MeasureTheory.Lp (EuclideanSpace ℝ (Fin n)) 2 P) :
        Ω → EuclideanSpace ℝ (Fin n)) ω‖ ^ 2 +
        ∑ k : Fin N, ‖((ρ.snd.snd k : MeasureTheory.Lp (EuclideanSpace ℝ (Fin n)) 2 P) :
          Ω → EuclideanSpace ℝ (Fin n)) ω‖ ^ 2 ∂P :=
    (integral_add (hsum ρ.snd.fst) (hsum ρ.snd.snd)).symm
  have hadd : Integrable (fun ω ↦
      ∑ k : Fin N, ‖((ρ.snd.fst k : MeasureTheory.Lp (EuclideanSpace ℝ (Fin n)) 2 P) :
        Ω → EuclideanSpace ℝ (Fin n)) ω‖ ^ 2 +
      ∑ k : Fin N, ‖((ρ.snd.snd k : MeasureTheory.Lp (EuclideanSpace ℝ (Fin n)) 2 P) :
        Ω → EuclideanSpace ℝ (Fin n)) ω‖ ^ 2) P :=
    (hsum ρ.snd.fst).add (hsum ρ.snd.snd)
  rw [hbc, ← integral_add (hsum ρ.fst) hadd]
  refine integral_congr_ae (ae_of_all P fun ω ↦ ?_)
  dsimp only [Pi.add_apply]
  ring

/-- Squared norm of a `PerturbationSpace` element. -/
theorem norm_perturbationSpace_sq {n : ℕ} (p : PerturbationSpace ℱ P n) :
    ‖p‖ ^ 2 = ‖p.fst‖ ^ 2 + ‖p.snd.fst‖ ^ 2 + ‖p.snd.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, WithLp.prod_norm_sq_eq_of_L2, add_assoc]

end Normed

section Inner

variable {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω} {H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Inner product of two `SliceL2` elements as a Bochner integral. -/
theorem inner_sliceL2_eq_integral {k : Fin (N + 1)} (u v : SliceL2 ℱ P k H) :
    inner ℝ u v =
      ∫ ω, inner ℝ (((u : MeasureTheory.Lp H 2 P) : Ω → H) ω)
        (((v : MeasureTheory.Lp H 2 P) : Ω → H) ω) ∂P :=
  L2.inner_def (u : MeasureTheory.Lp H 2 P) (v : MeasureTheory.Lp H 2 P)

private lemma fin_last_sub_zero :
    ∀ {M : ℕ} (f : Fin (M + 1) → ℝ),
      f (Fin.last M) - f 0 = ∑ k : Fin M, (f k.succ - f k.castSucc)
  | 0, f => by simp
  | m + 1, f => by
    rw [Fin.sum_univ_castSucc]
    have hstep := fin_last_sub_zero (f ∘ Fin.castSucc)
    simp only [Function.comp_apply, Fin.castSucc_zero] at hstep
    have hcast : ∀ k : Fin m, k.succ.castSucc = k.castSucc.succ := fun k ↦ by
      ext; rfl
    simp_rw [hcast] at hstep
    have hlast : (Fin.last m).succ = Fin.last (m + 1) := rfl
    rw [hlast]
    linarith [hstep]

/-- Discrete telescoping identity for the slicewise inner product of two `AdaptedPathL2`
processes between `0` and `Fin.last N`. -/
theorem inner_adaptedPathL2_last_sub_zero (x y : AdaptedPathL2 ℱ P H) :
    inner ℝ (x (Fin.last N)) (y (Fin.last N)) - inner ℝ (x 0) (y 0) =
      ∑ k : Fin N, (inner ℝ (x k.succ) (y k.succ) - inner ℝ (x k.castSucc) (y k.castSucc)) :=
  fin_last_sub_zero fun k ↦ inner ℝ (x k) (y k)

end Inner

end NormIdentities

section EssBounded

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω} [NormedAddCommGroup E] {N : ℕ}

/-- Essential boundedness predicate for terminal $\mathcal{F}_{N-1}$-measurable random
variables in $L^\infty_{\mathcal{F}_{N-1}}(\Omega; E)$. -/
def IsTerminalEssBounded (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) (G : Ω → E) : Prop :=
  AEStronglyMeasurable[shiftedFiltration ℱ (Fin.last N)] G P ∧ MemLp G ∞ P

/-- Definitional equality for `IsTerminalEssBounded`. -/
theorem isTerminalEssBounded_def (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) (G : Ω → E) :
    IsTerminalEssBounded ℱ P G =
      (AEStronglyMeasurable[shiftedFiltration ℱ (Fin.last N)] G P ∧ MemLp G ∞ P) := by
  rfl

@[simp, grind =]
theorem isTerminalEssBounded_iff (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω) (G : Ω → E) :
    IsTerminalEssBounded ℱ P G ↔
      AEStronglyMeasurable[shiftedFiltration ℱ (Fin.last N)] G P ∧ MemLp G ∞ P := by
  rfl

/-- An essentially bounded terminal random variable admits a finite a.e. uniform norm bound. -/
theorem IsTerminalEssBounded.exists_ae_norm_le {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}
    {G : Ω → E} (hG : IsTerminalEssBounded ℱ P G) :
    ∃ C ≥ 0, ∀ᵐ ω ∂P, ‖G ω‖ ≤ C := by
  have hlt : eLpNormEssSup G P < ⊤ :=
    (eLpNorm_exponent_top hG.2.aestronglyMeasurable).symm ▸ hG.2.eLpNorm_lt_top
  obtain ⟨C, hC⟩ := eLpNormEssSup_lt_top_iff_isBoundedUnder.mp hlt
  exact ⟨C, C.coe_nonneg, hC⟩

/-- Essential boundedness predicate for adapted processes in
$L^\infty_{\mathbb{F}}(\mathbb{T}; E)$. -/
def IsAdaptedEssBounded (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (A : Fin N → Ω → E) : Prop :=
  ∀ k : Fin N,
    AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (A k) P ∧ MemLp (A k) ∞ P

/-- Definitional equality for `IsAdaptedEssBounded`. -/
theorem isAdaptedEssBounded_def (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (A : Fin N → Ω → E) :
    IsAdaptedEssBounded ℱ P A =
      (∀ k : Fin N,
        AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (A k) P ∧ MemLp (A k) ∞ P) := by
  rfl

@[simp, grind =]
theorem isAdaptedEssBounded_iff (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    (A : Fin N → Ω → E) :
    IsAdaptedEssBounded ℱ P A ↔
      ∀ k : Fin N,
        AEStronglyMeasurable[shiftedFiltration ℱ k.castSucc] (A k) P ∧ MemLp (A k) ∞ P := by
  rfl

/-- An adapted essentially bounded process admits a uniform a.e. norm bound across all steps. -/
theorem IsAdaptedEssBounded.exists_ae_norm_le {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}
    {A : Fin N → Ω → E} (hA : IsAdaptedEssBounded ℱ P A) :
    ∃ C ≥ 0, ∀ k : Fin N, ∀ᵐ ω ∂P, ‖A k ω‖ ≤ C := by
  have hbound : ∀ k : Fin N, ∃ C : ℝ≥0, ∀ᵐ ω ∂P, ‖A k ω‖₊ ≤ C := fun k ↦
    eLpNormEssSup_lt_top_iff_isBoundedUnder.mp
      ((eLpNorm_exponent_top (hA k).2.aestronglyMeasurable).symm ▸ (hA k).2.eLpNorm_lt_top)
  choose C hC using hbound
  refine ⟨(Finset.univ.sup C : ℝ≥0), NNReal.coe_nonneg _, fun k ↦ ?_⟩
  filter_upwards [hC k] with ω hω
  exact le_trans hω (NNReal.coe_mono (Finset.le_sup (Finset.mem_univ k)))

end EssBounded

end AdaptedSpaces

/-! ### 4. Deterministic Slice-Zero Isomorphism and Monotone Slice Inclusion -/

section SliceZeroAndInclusion

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {N : ℕ}
  {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]

/-- Monotone inclusion between adapted $L^2$ slices `SliceL2 ℱ P i H →ₗᵢ[ℝ] SliceL2 ℱ P j H`
for `i ≤ j`. -/
noncomputable def castSliceL2 (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    {i j : Fin (N + 1)} (hij : i ≤ j) :
    SliceL2 ℱ P i H →ₗᵢ[ℝ] SliceL2 ℱ P j H where
  toFun u :=
    ⟨(u : MeasureTheory.Lp H 2 P),
      mem_lpMeas_iff_aestronglyMeasurable.mpr
        ((lpMeas.aestronglyMeasurable u).mono ((shiftedFiltration ℱ).mono hij))⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

@[simp]
theorem coe_castSliceL2 (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    {i j : Fin (N + 1)} (hij : i ≤ j) (u : SliceL2 ℱ P i H) :
    ((castSliceL2 ℱ P hij u : SliceL2 ℱ P j H) : MeasureTheory.Lp H 2 P) =
      (u : MeasureTheory.Lp H 2 P) := by
  rfl

/-- Constant random variable in `SliceL2 ℱ P k H` on a finite-measure space. -/
noncomputable def constSliceL2 (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (k : Fin (N + 1)) (c : H) : SliceL2 ℱ P k H :=
  ⟨(memLp_const c).toLp (fun _ ↦ c),
    mem_lpMeas_iff_aestronglyMeasurable.mpr
      (stronglyMeasurable_const.aestronglyMeasurable.congr (memLp_const c).coeFn_toLp.symm)⟩

/-- Almost-everywhere evaluation of `constSliceL2`. -/
theorem coeFn_constSliceL2 (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    [IsFiniteMeasure P] (k : Fin (N + 1)) (c : H) :
    ((constSliceL2 ℱ P k c : MeasureTheory.Lp H 2 P) : Ω → H) =ᵐ[P] fun _ ↦ c :=
  (memLp_const c).coeFn_toLp

/-- On a probability space, the norm of `constSliceL2 ℱ P k c` equals `‖c‖`. -/
theorem norm_constSliceL2 (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] (k : Fin (N + 1)) (c : H) :
    ‖constSliceL2 ℱ P k c‖ = ‖c‖ := by
  change ‖(memLp_const c).toLp (fun _ : Ω ↦ c)‖ = ‖c‖
  rw [Lp.norm_toLp (fun _ : Ω ↦ c) (memLp_const c),
    eLpNorm_const (μ := P) c two_ne_zero (IsProbabilityMeasure.ne_zero P)]
  simp

private lemma sliceL2_integrable {ℱ : Filtration (Fin N) mΩ} {P : Measure Ω}
    [IsFiniteMeasure P] {k : Fin (N + 1)} (v : SliceL2 ℱ P k H) :
    Integrable ((v : MeasureTheory.Lp H 2 P) : Ω → H) P :=
  (Lp.memLp (v : MeasureTheory.Lp H 2 P)).integrable one_le_two

private lemma sliceL2_zero_ae_eq_integral [CompleteSpace H] {ℱ : Filtration (Fin N) mΩ}
    {P : Measure Ω} [IsProbabilityMeasure P] (v : SliceL2 ℱ P 0 H) :
    ((v : MeasureTheory.Lp H 2 P) : Ω → H) =ᵐ[P]
      fun _ ↦ ∫ ω, ((v : MeasureTheory.Lp H 2 P) : Ω → H) ω ∂P := by
  have hv_meas : AEStronglyMeasurable[⊥] ((v : MeasureTheory.Lp H 2 P) : Ω → H) P :=
    shiftedFiltration_zero ℱ ▸ lpMeas.aestronglyMeasurable v
  have hbot := condExp_of_aestronglyMeasurable' (μ := P) bot_le hv_meas (sliceL2_integrable v)
  rw [condExp_bot] at hbot
  exact hbot.symm

/-- Linear isometric equivalence between `SliceL2 ℱ P 0 H` and `H` on a probability space
(since `shiftedFiltration ℱ 0 = ⊥`). -/
noncomputable def sliceZeroIso [CompleteSpace H] (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] :
    SliceL2 ℱ P 0 H ≃ₗᵢ[ℝ] H where
  toFun v := ∫ ω, ((v : MeasureTheory.Lp H 2 P) : Ω → H) ω ∂P
  invFun c := constSliceL2 ℱ P 0 c
  map_add' u v := by
    rw [← integral_add (sliceL2_integrable u) (sliceL2_integrable v)]
    exact integral_congr_ae (Lp.coeFn_add (u : MeasureTheory.Lp H 2 P) (v : MeasureTheory.Lp H 2 P))
  map_smul' r v := by
    simp only [RingHom.id_apply]
    rw [← integral_smul]
    exact integral_congr_ae (Lp.coeFn_smul r (v : MeasureTheory.Lp H 2 P))
  left_inv v := by
    ext1; apply Lp.ext
    exact (coeFn_constSliceL2 ℱ P 0 _).trans (sliceL2_zero_ae_eq_integral v).symm
  right_inv c := by
    dsimp only
    rw [integral_congr_ae (coeFn_constSliceL2 ℱ P 0 c)]
    simp
  norm_map' v := by
    have hleft : constSliceL2 ℱ P 0 (∫ ω, ((v : MeasureTheory.Lp H 2 P) : Ω → H) ω ∂P) = v := by
      ext1; apply Lp.ext
      exact (coeFn_constSliceL2 ℱ P 0 _).trans (sliceL2_zero_ae_eq_integral v).symm
    conv_rhs => rw [← hleft]
    exact (norm_constSliceL2 ℱ P 0 _).symm

@[simp, grind =]
theorem sliceZeroIso_apply [CompleteSpace H] (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] (v : SliceL2 ℱ P 0 H) :
    sliceZeroIso ℱ P v = ∫ ω, ((v : MeasureTheory.Lp H 2 P) : Ω → H) ω ∂P := by
  rfl

@[simp, grind =]
theorem sliceZeroIso_symm_apply [CompleteSpace H] (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] (c : H) :
    (sliceZeroIso ℱ P).symm c = constSliceL2 ℱ P 0 c := by
  rfl

/-- An element of `SliceL2 ℱ P 0 H` is a.e. equal to the constant `sliceZeroIso ℱ P v`. -/
theorem coeFn_eq_sliceZeroIso [CompleteSpace H] (ℱ : Filtration (Fin N) mΩ) (P : Measure Ω)
    [IsProbabilityMeasure P] (v : SliceL2 ℱ P 0 H) :
    ((v : MeasureTheory.Lp H 2 P) : Ω → H) =ᵐ[P] fun _ ↦ sliceZeroIso ℱ P v :=
  sliceL2_zero_ae_eq_integral v

end SliceZeroAndInclusion

end Papers.arxiv_2410_01749
