module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sam Chow, Han Yu, "Simultaneous and
   multiplicative Diophantine approximation on missing-digit fractals", arXiv:2412.12070,
   https://arxiv.org/abs/2412.12070. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2412_12070.Defs
public import Papers.arxiv_2412_12070.FourierDim
public import Papers.arxiv_2412_12070.FourierDimension

import PaperLib.MeasureTheory.Constructions.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi

/-!
# Appendix A Fourier $\ell^1$ Dimension Bridges, Product Measures, and Non-Vacuity Witnesses

This module connects the multi-scale Fourier estimates of `FourierDimension` with the Fourier
$\ell^1$ dimension `fourierL1Dim` of `FourierDim`, formalizing Appendix A of Chow–Yu,
*Simultaneous and multiplicative Diophantine approximation on missing-digit fractals*
(`arXiv:2412.12070`), proved in Lean with standard axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Multi-scale $\ell^1$ dimension lower bound**: `digitBlockL1LowerBound_le_fourierL1Dim` and
   its Cantor–Lebesgue specialization `digitBlockL1LowerBound_le_fourierL1Dim_cantor`.
2. **Cantor–Lebesgue $\ell^1$ dimension bounds for large and box alphabets**:
   - Quantitative large-alphabet lower bound `fourierL1Dim_cantorLebesgueMeasure_of_card_ge`,
     explicit $\varepsilon$-$B$ threshold `exists_base_forall_fourierL1Dim_gt`, asymptotic
     $\liminf$ identity `liminf_inf_fourierL1Dim_cantorLebesgueMeasure`, and single-omitted-digit
     corollary `exists_base_forall_fourierL1Dim_gt_of_card_eq_sub_one`.
   - Cartesian box lower bounds `fourierL1Dim_cantorLebesgueMeasure_box_ge` and
     `fourierL1Dim_cantorLebesgueMeasure_box_ge_dimH`.
3. **Split (product) measure Fourier factorization and $\ell^1$ dimension**:
   $1$-dimensional lift `lift1D` and dimension `fourierL1Dim1D`, multiplicative Fourier
   factorization `measureFourierCoeff_pi`, super-additivity
   `sum_fourierL1Dim1D_le_fourierL1Dim_pi`, and exact unit-cube dimension
   `fourierL1Dim_unitCubeLebesgue`.
4. **Concrete proper missing-digit non-vacuity witnesses**:
   `exists_properMissingDigit_weakAssumption`, `exists_properMissingDigit_mainAssumption`, and
   `exists_properSplitMissingDigit_mainAndSplit`.

## Main declarations

- `Papers.arxiv_2412_12070.digitBlockL1LowerBound_le_fourierL1Dim`,
  `Papers.arxiv_2412_12070.digitBlockL1LowerBound_le_fourierL1Dim_cantor`.
- `Papers.arxiv_2412_12070.fourierL1Dim_cantorLebesgueMeasure_of_card_ge`,
  `Papers.arxiv_2412_12070.exists_base_forall_fourierL1Dim_gt`,
  `Papers.arxiv_2412_12070.liminf_inf_fourierL1Dim_cantorLebesgueMeasure`,
  `Papers.arxiv_2412_12070.exists_base_forall_fourierL1Dim_gt_of_card_eq_sub_one`,
  `Papers.arxiv_2412_12070.fourierL1Dim_cantorLebesgueMeasure_box_ge`,
  `Papers.arxiv_2412_12070.fourierL1Dim_cantorLebesgueMeasure_box_ge_dimH`.
- `Papers.arxiv_2412_12070.lift1D`, `Papers.arxiv_2412_12070.fourierL1Dim1D`,
  `Papers.arxiv_2412_12070.measureFourierCoeff_pi`,
  `Papers.arxiv_2412_12070.sum_fourierL1Dim1D_le_fourierL1Dim_pi`,
  `Papers.arxiv_2412_12070.fourierL1Dim_unitCubeLebesgue`.
- `Papers.arxiv_2412_12070.exists_properMissingDigit_weakAssumption`,
  `Papers.arxiv_2412_12070.exists_properMissingDigit_mainAssumption`,
  `Papers.arxiv_2412_12070.exists_properSplitMissingDigit_mainAndSplit`.

## Source correspondence

Corresponds to Appendix A (lines 1993–2106) of `GallagherOnFractals.tex` (`arXiv:2412.12070v2`):
- §A.1: Theorem A.1 part (a)
  (`fourierL1Dim_cantorLebesgueMeasure_of_card_ge`, `exists_base_forall_fourierL1Dim_gt`,
  `liminf_inf_fourierL1Dim_cantorLebesgueMeasure`,
  `exists_base_forall_fourierL1Dim_gt_of_card_eq_sub_one`) and part (b)
  (`fourierL1Dim_cantorLebesgueMeasure_box_ge`, `fourierL1Dim_cantorLebesgueMeasure_box_ge_dimH`).
- §A.2: Theorem A.2
  (`digitBlockL1LowerBound_le_fourierL1Dim`, `digitBlockL1LowerBound_le_fourierL1Dim_cantor`).
-/

public section

open Filter Function MeasureTheory Measure Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2412_12070

open DiophantineApproximation

/-! ### Multi-scale $\ell^1$ dimension lower bound -/

private lemma missingDigitMeasure_Icc_eq_one {k b : ℕ} (P : Measure (Fin k → Fin b))
    [IsProbabilityMeasure P] :
    missingDigitMeasure P (Set.Icc (0 : Fin k → ℝ) 1) = 1 :=
  (prob_compl_eq_zero_iff isClosed_Icc.measurableSet).mp (missingDigitMeasure_compl_Icc_eq_zero P)

private lemma norm_measureFourierCoeff_missingDigitMeasure_eq {k b : ℕ}
    (P : Measure (Fin k → Fin b)) (ξ : Fin k → ℤ) :
    ‖measureFourierCoeff (missingDigitMeasure P) ξ‖ =
      ‖∫ z, Complex.exp (-2 * Real.pi * Complex.I * ∑ r : Fin k, (ξ r : ℝ) * z r)
        ∂(missingDigitMeasure P)‖ := by
  rw [measureFourierCoeff_eq_integral (missingDigitMeasure_compl_Icc_eq_zero P)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [stdAddChar_eq_exp, dotIntReal_def]
  congr 1
  push_cast
  ring

/-- **Multi-scale $\ell^1$ dimension lower bound**: for every base $b \ge 2$, block length
$L \ge 1$, and single-digit probability measure $\mathbb{P}$ on $\{0,\dots,b-1\}^k$, the
missing-digit measure $\mu = \mu_{b,\mathbb{P}}$ satisfies
$\dim_{\ell^1}(\mu) \ge -\log(\mathrm{digitBlockGridSup}(\mathbb{P}, L)) / \log(b^L)$. -/
theorem digitBlockL1LowerBound_le_fourierL1Dim {k b L : ℕ} (hb : 2 ≤ b) (hL : 1 ≤ L)
    (P : Measure (Fin k → Fin b)) [IsProbabilityMeasure P] :
    digitBlockL1LowerBound P L ≤ fourierL1Dim (missingDigitMeasure P) := by
  have hμ_pos : 0 < missingDigitMeasure P (Set.Icc (0 : Fin k → ℝ) 1) := by
    rw [missingDigitMeasure_Icc_eq_one]
    exact zero_lt_one
  obtain ⟨C, hC, hbound⟩ := sum_Icc_norm_integral_exp_missingDigitMeasure_le hb hL P
  rw [fourierL1Dim_def]
  refine le_fourierLtDim_of_nat_bound (missingDigitMeasure P) hμ_pos
    (digitBlockL1LowerBound_nonneg hb hL P) ⟨C, hC, fun Q hQ ↦ ?_⟩
  have hQ_real : (1 : ℝ) ≤ (Q : ℝ) := Nat.one_le_cast.mpr hQ
  have hbox : freqBox k (Q : ℝ) =
      Fintype.piFinset fun _ : Fin k ↦ Finset.Icc (-(⌊(Q : ℝ)⌋₊ : ℤ)) (⌊(Q : ℝ)⌋₊ : ℤ) := by
    simp [freqBox_def, show 0 ≤ (Q : ℝ) by positivity]
  rw [hbox]
  simp_rw [Real.rpow_one, norm_measureFourierCoeff_missingDigitMeasure_eq]
  exact hbound (Q : ℝ) hQ_real

/-- **Multi-scale $\ell^1$ dimension lower bound for Cantor–Lebesgue measures**: for every base
$b \ge 2$, block length $L \ge 1$, and nonempty digit set
$\mathcal{D} \subseteq \{0,\dots,b-1\}^k$,
$\dim_{\ell^1}(\mu_{b,\mathcal{D}}) \ge
\mathrm{digitBlockL1LowerBound}(\mathbb{U}_{\mathcal{D}}, L)$. -/
theorem digitBlockL1LowerBound_le_fourierL1Dim_cantor {k b L : ℕ} (hb : 2 ≤ b) (hL : 1 ≤ L)
    {D : Finset (Fin k → Fin b)} (hD : D.Nonempty) :
    digitBlockL1LowerBound (uniformDigitMeasure D) L ≤
      fourierL1Dim (cantorLebesgueMeasure D) := by
  let _ : IsProbabilityMeasure (uniformDigitMeasure D) :=
    isProbabilityMeasure_uniformDigitMeasure hD
  rw [cantorLebesgueMeasure_def]
  exact digitBlockL1LowerBound_le_fourierL1Dim hb hL (uniformDigitMeasure D)

/-! ### Cantor–Lebesgue $\ell^1$ dimension bounds for large and box alphabets -/

/-- **Large-alphabet $\ell^1$ dimension lower bound**: for $b \ge 4$, $t < b^k$, and
$\mathcal{D} \subseteq \{0,\dots,b-1\}^k$ with $\#\mathcal{D} \ge b^k - t$,
$\dim_{\ell^1}(\mu_{b,\mathcal{D}}) \ge (\log(b^k - t) - \log((2\log b)^k + t)) / \log b$. -/
theorem fourierL1Dim_cantorLebesgueMeasure_of_card_ge {k b t : ℕ} (hb : 4 ≤ b) (ht : t < b ^ k)
    {D : Finset (Fin k → Fin b)} (hcard : b ^ k - t ≤ D.card) :
    (Real.log ((b : ℝ) ^ k - (t : ℝ)) - Real.log ((2 * Real.log (b : ℝ)) ^ k + (t : ℝ))) /
        Real.log (b : ℝ) ≤
      fourierL1Dim (cantorLebesgueMeasure D) := by
  have hD : D.Nonempty := Finset.card_pos.mp (by omega)
  exact (digitBlockL1LowerBound_of_card_ge hb ht hcard).trans
    (digitBlockL1LowerBound_le_fourierL1Dim_cantor (by omega) le_rfl hD)

/-- **Asymptotic full $\ell^1$ dimension for large alphabets**: for $k \ge 1$, $t \in \mathbb{N}$,
and $\varepsilon > 0$, there exists $B \ge 4$ such that for every base $b \ge B$ and every digit
set $\mathcal{D} \subseteq \{0,\dots,b-1\}^k$ with $\#\mathcal{D} \ge b^k - t$,
$\dim_{\ell^1}(\mu_{b,\mathcal{D}}) > k - \varepsilon$. -/
theorem exists_base_forall_fourierL1Dim_gt {k : ℕ} (hk : 1 ≤ k) (t : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ, 4 ≤ B ∧ ∀ b : ℕ, B ≤ b → ∀ D : Finset (Fin k → Fin b),
      b ^ k - t ≤ D.card → (k : ℝ) - ε < fourierL1Dim (cantorLebesgueMeasure D) := by
  obtain ⟨B₀, hB₀⟩ := ((tendsto_order.mp (tendsto_largeCardLowerTerm_atTop hk t)).1
    ((k : ℝ) - ε) (by linarith)).exists_forall_of_atTop
  refine ⟨max 4 (max B₀ (t + 2)), le_max_left _ _, fun b hb D hcard ↦ ?_⟩
  have hb4 : 4 ≤ b := (le_max_left _ _).trans hb
  have hbB₀ : B₀ ≤ b := ((le_max_left _ _).trans (le_max_right _ _)).trans hb
  have hbt : t + 2 ≤ b := ((le_max_right _ _).trans (le_max_right _ _)).trans hb
  have ht : t < b ^ k := lt_of_lt_of_le (by omega) (Nat.le_self_pow (by omega) b)
  exact (hB₀ b hbB₀).trans_le (fourierL1Dim_cantorLebesgueMeasure_of_card_ge hb4 ht hcard)

/-- **Asymptotic `liminf` identity for large alphabets**: for $k \ge 1$ and $t \in \mathbb{N}$,
$\liminf_{b \to \infty} \inf_{\#\mathcal{D} \ge b^k - t} \dim_{\ell^1}(\mu_{b,\mathcal{D}}) = k$.
-/
theorem liminf_inf_fourierL1Dim_cantorLebesgueMeasure {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    Filter.liminf
      (fun b : ℕ ↦ sInf {s : ℝ | ∃ D : Finset (Fin k → Fin b),
        b ^ k - t ≤ D.card ∧ s = fourierL1Dim (cantorLebesgueMeasure D)})
      Filter.atTop = (k : ℝ) := by
  let S (b : ℕ) : Set ℝ :=
    {s : ℝ | ∃ D : Finset (Fin k → Fin b),
      b ^ k - t ≤ D.card ∧ s = fourierL1Dim (cantorLebesgueMeasure D)}
  have hne : ∀ b : ℕ, (S b).Nonempty := fun b ↦
    ⟨fourierL1Dim (cantorLebesgueMeasure (Finset.univ : Finset (Fin k → Fin b))),
      Finset.univ, by simp, rfl⟩
  have hbdd : ∀ b : ℕ, t + 2 ≤ b → BddBelow (S b) := fun b hb ↦ by
    refine ⟨0, ?_⟩
    rintro s ⟨D, hcard, rfl⟩
    have hbk : t + 2 ≤ b ^ k := le_trans hb (Nat.le_self_pow (by omega) b)
    have hD : D.Nonempty := Finset.card_pos.mp (by omega)
    let _ : IsProbabilityMeasure (uniformDigitMeasure D) :=
      isProbabilityMeasure_uniformDigitMeasure hD
    let _ : IsProbabilityMeasure (cantorLebesgueMeasure D) :=
      isProbabilityMeasure_cantorLebesgueMeasure hD
    rw [fourierL1Dim_def]
    refine fourierLtDim_nonneg zero_le_one _ ?_
    rw [cantorLebesgueMeasure_def, missingDigitMeasure_Icc_eq_one]
    exact zero_lt_one
  have htend : Tendsto (fun b : ℕ ↦ sInf (S b)) atTop (𝓝 (k : ℝ)) := by
    rw [tendsto_order]
    refine ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
    · obtain ⟨B, _, hB⟩ := exists_base_forall_fourierL1Dim_gt hk t
        (half_pos (sub_pos.mpr ha))
      refine (eventually_ge_atTop (max B (t + 2))).mono fun b hb ↦ ?_
      have hle : (k : ℝ) - ((k : ℝ) - a) / 2 ≤ sInf (S b) := by
        refine le_csInf (hne b) ?_
        rintro s ⟨D, hcard, rfl⟩
        exact (hB b ((le_max_left _ _).trans hb) D hcard).le
      linarith
    · refine (eventually_ge_atTop (t + 2)).mono fun b hb ↦ ?_
      have huniv_ne : (Finset.univ : Finset (Fin k → Fin b)).Nonempty :=
        ⟨fun _ ↦ ⟨0, by omega⟩, Finset.mem_univ _⟩
      let _ : IsProbabilityMeasure
          (uniformDigitMeasure (Finset.univ : Finset (Fin k → Fin b))) :=
        isProbabilityMeasure_uniformDigitMeasure huniv_ne
      let _ : IsProbabilityMeasure
          (cantorLebesgueMeasure (Finset.univ : Finset (Fin k → Fin b))) :=
        isProbabilityMeasure_cantorLebesgueMeasure huniv_ne
      have hle_univ : sInf (S b) ≤
          fourierL1Dim (cantorLebesgueMeasure (Finset.univ : Finset (Fin k → Fin b))) :=
        csInf_le (hbdd b hb) ⟨Finset.univ, by simp, rfl⟩
      have hle_k :
          fourierL1Dim (cantorLebesgueMeasure (Finset.univ : Finset (Fin k → Fin b))) ≤
            (k : ℝ) := by
        rw [fourierL1Dim_def]
        refine fourierLtDim_le_dim zero_le_one _ ?_
        rw [cantorLebesgueMeasure_def, missingDigitMeasure_Icc_eq_one]
        exact zero_lt_one
      exact (hle_univ.trans hle_k).trans_lt ha
  exact htend.liminf_eq

/-- **Asymptotic full $\ell^1$ dimension for single-omitted-digit fractals**: for $k \ge 1$ and
$\varepsilon > 0$, for all sufficiently large bases $b$ and every digit set
$\mathcal{D} \subseteq \{0,\dots,b-1\}^k$ of cardinality $b^k - 1$,
$\dim_{\ell^1}(\mu_{b,\mathcal{D}}) > k - \varepsilon$. -/
theorem exists_base_forall_fourierL1Dim_gt_of_card_eq_sub_one {k : ℕ} (hk : 1 ≤ k)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B : ℕ, ∀ b : ℕ, B ≤ b → ∀ D : Finset (Fin k → Fin b),
      D.card = b ^ k - 1 → (k : ℝ) - ε < fourierL1Dim (cantorLebesgueMeasure D) := by
  obtain ⟨B, _, hB⟩ := exists_base_forall_fourierL1Dim_gt hk 1 hε
  exact ⟨B, fun b hb D hcard ↦ hB b hb D (by omega)⟩

/-- **Cartesian box $\ell^1$ dimension lower bound**: for $b \ge 4$ and any nonempty box digit
set $\mathcal{D} = \prod_{r=1}^k [a_r, c_r] \cap \{0,\dots,b-1\}^k$,
$\dim_{\ell^1}(\mu_{b,\mathcal{D}}) \ge
\mathrm{missingDigitDim}(b, \mathcal{D}) - k \log(2 \log b) / \log b$. -/
theorem fourierL1Dim_cantorLebesgueMeasure_box_ge {k b : ℕ} (hb : 4 ≤ b) (a c : Fin k → ℝ)
    {D : Finset (Fin k → Fin b)} (hD_ne : D.Nonempty)
    (hD : D = Finset.univ.filter fun d : Fin k → Fin b ↦
      ∀ r : Fin k, a r ≤ ((d r : ℕ) : ℝ) ∧ ((d r : ℕ) : ℝ) ≤ c r) :
    missingDigitDim b D - (k : ℝ) * Real.log (2 * Real.log (b : ℝ)) / Real.log (b : ℝ) ≤
      fourierL1Dim (cantorLebesgueMeasure D) := by
  rw [missingDigitDim_def]
  exact (digitBlockL1LowerBound_box_ge hb a c hD_ne hD).trans
    (digitBlockL1LowerBound_le_fourierL1Dim_cantor (by omega) le_rfl hD_ne)

/-- **Hausdorff-dimension form of the Cartesian box lower bound**: for $b \ge 4$ and any nonempty
box digit set $\mathcal{D} = \prod_{r=1}^k [a_r, c_r] \cap \{0,\dots,b-1\}^k$,
$\dim_{\ell^1}(\mu_{b,\mathcal{D}}) \ge
\dim_{\mathrm{H}}(\mathcal{K}_{b,\mathcal{D}}) - k \log(2 \log b) / \log b$. -/
theorem fourierL1Dim_cantorLebesgueMeasure_box_ge_dimH {k b : ℕ} (hb : 4 ≤ b) (a c : Fin k → ℝ)
    {D : Finset (Fin k → Fin b)} (hD_ne : D.Nonempty)
    (hD : D = Finset.univ.filter fun d : Fin k → Fin b ↦
      ∀ r : Fin k, a r ≤ ((d r : ℕ) : ℝ) ∧ ((d r : ℕ) : ℝ) ≤ c r) :
    (dimH (missingDigitFractal D)).toReal -
        (k : ℝ) * Real.log (2 * Real.log (b : ℝ)) / Real.log (b : ℝ) ≤
      fourierL1Dim (cantorLebesgueMeasure D) := by
  rw [dimH_missingDigitFractal (by omega) hD_ne,
    ENNReal.toReal_ofReal (missingDigitDim_nonneg (by omega) hD_ne)]
  exact fourierL1Dim_cantorLebesgueMeasure_box_ge hb a c hD_ne hD

/-! ### Split (product) measure Fourier factorization and $\ell^1$ dimension -/

/-- Lift a $1$-dimensional Borel measure $\nu$ on $\mathbb{R}$ to a Borel measure on
$\mathbb{R}^1$ (`Fin 1 → ℝ`) via $x \mapsto (j \mapsto x)$. -/
noncomputable def lift1D (ν : Measure ℝ) : Measure (Fin 1 → ℝ) :=
  ν.map (fun x (_ : Fin 1) ↦ x)

/-- Definitional expansion of `lift1D`. -/
theorem lift1D_def (ν : Measure ℝ) :
    lift1D ν = ν.map (fun x (_ : Fin 1) ↦ x) := by
  rw [lift1D]

/-- Fourier $\ell^1$ dimension of a $1$-dimensional Borel measure $\nu$ on $\mathbb{R}$, defined as
$\dim_{\ell^1}(\mathrm{lift1D}(\nu))$. -/
noncomputable def fourierL1Dim1D (ν : Measure ℝ) : ℝ :=
  fourierL1Dim (lift1D ν)

/-- Definitional expansion of `fourierL1Dim1D`. -/
theorem fourierL1Dim1D_def (ν : Measure ℝ) :
    fourierL1Dim1D ν = fourierL1Dim (lift1D ν) := by
  rw [fourierL1Dim1D]

private lemma measurable_lift1D : Measurable (fun x : ℝ ↦ fun _ : Fin 1 ↦ x) :=
  measurable_pi_iff.mpr fun _ ↦ measurable_id

private lemma isProbabilityMeasure_map_of_measurable {α β : Type*} [MeasurableSpace α]
    [MeasurableSpace β] (μ : Measure α) [IsProbabilityMeasure μ] {f : α → β} (hf : Measurable f) :
    IsProbabilityMeasure (μ.map f) where
  measure_univ := by
    rw [Measure.map_apply hf MeasurableSet.univ, Set.preimage_univ, measure_univ]

private lemma isProbabilityMeasure_lift1D (ν : Measure ℝ) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (lift1D ν) :=
  isProbabilityMeasure_map_of_measurable ν measurable_lift1D

private lemma Icc_pi_eq_univ_pi (k : ℕ) :
    Set.Icc (0 : Fin k → ℝ) 1 = Set.univ.pi (fun _ : Fin k ↦ Set.Icc (0 : ℝ) 1) := by
  ext x
  simp [Set.mem_Icc, Pi.le_def]

private lemma stdAddChar_sum_eq_prod {k : ℕ} (f : Fin k → ℝ) :
    stdAddChar (∑ j : Fin k, f j) = ∏ j : Fin k, stdAddChar (f j) := by
  induction (Finset.univ : Finset (Fin k)) using Finset.cons_induction with
  | empty => simp
  | cons j s hjs ih => rw [Finset.sum_cons, Finset.prod_cons, stdAddChar_add, ih]

private lemma measureFourierCoeff_lift1D_eq (ν : Measure ℝ) (m : ℤ) :
    measureFourierCoeff (lift1D ν) (fun _ : Fin 1 ↦ m) =
      ∫ x in Set.Icc (0 : ℝ) 1, stdAddChar (-((m : ℝ) * x)) ∂ν := by
  have hrest : (lift1D ν).restrict (Set.Icc (0 : Fin 1 → ℝ) 1) =
      (ν.restrict (Set.Icc (0 : ℝ) 1)).map (fun x (_ : Fin 1) ↦ x) := by
    ext s hs
    rw [Measure.restrict_apply hs, lift1D_def,
      Measure.map_apply measurable_lift1D (hs.inter isClosed_Icc.measurableSet),
      Measure.map_apply measurable_lift1D hs, Measure.restrict_apply (measurable_lift1D hs)]
    congr 1
    ext x
    simp [Set.mem_Icc, Pi.le_def]
  have hcont : Continuous (fun y : Fin 1 → ℝ ↦ stdAddChar (-dotIntReal (fun _ ↦ m) y)) := by
    simp_rw [dotIntReal_def]
    fun_prop
  rw [measureFourierCoeff_def, hrest,
    integral_map measurable_lift1D.aemeasurable hcont.aestronglyMeasurable]
  simp [dotIntReal_def]

/-- **Product-measure Fourier factorization**: for probability measures $\nu_1, \dots, \nu_k$ on
$\mathbb{R}$ and any frequency $\boldsymbol{\xi} \in \mathbb{Z}^k$,
$\widehat{\bigotimes_{j=1}^k \nu_j}(\boldsymbol{\xi}) = \prod_{j=1}^k \hat{\nu}_j(\xi_j)$. -/
theorem measureFourierCoeff_pi {k : ℕ} (ν : Fin k → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (ξ : Fin k → ℤ) :
    measureFourierCoeff (Measure.pi ν) ξ =
      ∏ j : Fin k, measureFourierCoeff (lift1D (ν j)) (fun _ : Fin 1 ↦ ξ j) := by
  have hrest : (Measure.pi ν).restrict (Set.Icc (0 : Fin k → ℝ) 1) =
      Measure.pi (fun j : Fin k ↦ (ν j).restrict (Set.Icc (0 : ℝ) 1)) := by
    rw [Icc_pi_eq_univ_pi, Measure.restrict_pi_pi]
  rw [measureFourierCoeff_def, hrest]
  have hprod_fn : (fun x : Fin k → ℝ ↦ stdAddChar (-dotIntReal ξ x)) =
      fun x : Fin k → ℝ ↦ ∏ j : Fin k, stdAddChar (-((ξ j : ℝ) * x j)) := by
    ext x
    rw [dotIntReal_def, ← Finset.sum_neg_distrib, stdAddChar_sum_eq_prod]
  rw [hprod_fn, MeasureTheory.integral_fintype_prod_eq_prod
    (fun j (x : ℝ) ↦ stdAddChar (-((ξ j : ℝ) * x)))]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [measureFourierCoeff_lift1D_eq]

/-- **Super-additivity of $\ell^1$ Fourier dimension under products**: for Borel probability
measures $\nu_1, \dots, \nu_k$ on $\mathbb{R}$ supported on $[0, 1]$,
$\sum_{j=1}^k \dim_{\ell^1}(\nu_j) \le \dim_{\ell^1}(\bigotimes_{j=1}^k \nu_j)$. -/
theorem sum_fourierL1Dim1D_le_fourierL1Dim_pi {k : ℕ} (ν : Fin k → Measure ℝ)
    [∀ j, IsProbabilityMeasure (ν j)] (hν : ∀ j : Fin k, ν j (Set.Icc (0 : ℝ) 1)ᶜ = 0) :
    ∑ j : Fin k, fourierL1Dim1D (ν j) ≤ fourierL1Dim (Measure.pi ν) := by
  have hν_Icc : ∀ j : Fin k, ν j (Set.Icc (0 : ℝ) 1) = 1 := fun j ↦
    (prob_compl_eq_zero_iff isClosed_Icc.measurableSet).mp (hν j)
  have hpi_Icc : Measure.pi ν (Set.Icc (0 : Fin k → ℝ) 1) = 1 := by
    rw [Icc_pi_eq_univ_pi, Measure.pi_pi]
    simp [hν_Icc]
  have hpi_nonneg : 0 ≤ fourierL1Dim (Measure.pi ν) := by
    rw [fourierL1Dim_def]
    exact fourierLtDim_nonneg zero_le_one (Measure.pi ν) (by rw [hpi_Icc]; exact zero_lt_one)
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simpa using hpi_nonneg
  · refine le_of_forall_sub_le fun ε hε ↦ ?_
    set S : ℝ := ∑ j : Fin k, fourierL1Dim1D (ν j)
    by_cases hS : S - ε < 0
    · exact hS.le.trans hpi_nonneg
    · push Not at hS
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      let δ : ℝ := ε / (k : ℝ)
      have hδ_pos : 0 < δ := div_pos hε hk_pos
      have hterm : ∀ j : Fin k, ∃ C > (0 : ℝ), ∀ Q : ℝ, 1 ≤ Q →
          (∑ m ∈ freqBox 1 Q, ‖measureFourierCoeff (lift1D (ν j)) m‖ ^ (1 : ℝ)) ≤
            C * Q ^ ((1 : ℝ) - (fourierL1Dim1D (ν j) - δ)) := fun j ↦ by
        let _ : IsProbabilityMeasure (lift1D (ν j)) := isProbabilityMeasure_lift1D (ν j)
        have hlt : fourierL1Dim1D (ν j) - δ < fourierLtDim 1 (lift1D (ν j)) := by
          rw [← fourierL1Dim_def, ← fourierL1Dim1D_def]
          linarith
        simpa using sum_freqBox_le_of_lt_fourierLtDim zero_le_one hlt
      choose C hC_pos hC_bound using hterm
      rw [fourierL1Dim_def, fourierLtDim_def]
      refine le_csSup (bddAbove_fourierLtGrowthSet 1 (Measure.pi ν)
        (by rw [hpi_Icc]; exact zero_lt_one)) ?_
      rw [fourierLtGrowthSet_def]
      refine ⟨hS, ∏ j : Fin k, C j, Finset.prod_pos fun j _ ↦ hC_pos j, fun Q hQ ↦ ?_⟩
      have hQ_nn : 0 ≤ Q := zero_le_one.trans hQ
      have hQ_pos : 0 < Q := zero_lt_one.trans_le hQ
      let I : Finset ℤ := Finset.Icc (-⌊Q⌋) ⌊Q⌋
      have hbox_k : freqBox k Q = Fintype.piFinset (fun _ : Fin k ↦ I) := by
        simp [freqBox_def, hQ_nn, I]
      have hbox_1 : ∀ j : Fin k,
          (∑ m ∈ freqBox 1 Q, ‖measureFourierCoeff (lift1D (ν j)) m‖ ^ (1 : ℝ)) =
            ∑ z ∈ I, ‖measureFourierCoeff (lift1D (ν j)) (fun _ : Fin 1 ↦ z)‖ := fun j ↦ by
        have hbox1_eq : freqBox 1 Q = Fintype.piFinset (fun _ : Fin 1 ↦ I) := by
          simp [freqBox_def, hQ_nn, I]
        rw [hbox1_eq]
        let e : ℤ ≃ (Fin 1 → ℤ) :=
          { toFun := fun z _ ↦ z
            invFun := fun m ↦ m 0
            left_inv := fun _ ↦ rfl
            right_inv := fun m ↦ by ext i; fin_cases i; rfl }
        refine (Finset.sum_equiv e (fun z ↦ ?_) (fun z _ ↦ ?_)).symm
        · simp [e]
        · simp [e, Real.rpow_one]
      have hsum_prod :
          (∑ ξ ∈ freqBox k Q, ‖measureFourierCoeff (Measure.pi ν) ξ‖ ^ (1 : ℝ)) =
            ∏ j : Fin k,
              ∑ m ∈ freqBox 1 Q, ‖measureFourierCoeff (lift1D (ν j)) m‖ ^ (1 : ℝ) := by
        rw [hbox_k]
        simp_rw [Real.rpow_one, measureFourierCoeff_pi, norm_prod]
        rw [← Finset.prod_univ_sum (fun _ : Fin k ↦ I) (fun (j : Fin k) (z : ℤ) ↦
          ‖measureFourierCoeff (lift1D (ν j)) (fun _ : Fin 1 ↦ z)‖)]
        simp_rw [Real.rpow_one] at hbox_1
        simp_rw [← hbox_1]
      have hprod_le :
          (∏ j : Fin k, ∑ m ∈ freqBox 1 Q, ‖measureFourierCoeff (lift1D (ν j)) m‖ ^ (1 : ℝ)) ≤
            ∏ j : Fin k, (C j * Q ^ ((1 : ℝ) - (fourierL1Dim1D (ν j) - δ))) := by
        gcongr with j
        exact hC_bound j Q hQ
      have hprod_eq :
          (∏ j : Fin k, (C j * Q ^ ((1 : ℝ) - (fourierL1Dim1D (ν j) - δ)))) =
            (∏ j : Fin k, C j) * Q ^ ((k : ℝ) - (S - ε)) := by
        rw [Finset.prod_mul_distrib, ← Real.rpow_sum_of_pos hQ_pos]
        congr 2
        simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_one, S, δ]
        have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
        field_simp
      exact (hsum_prod.trans_le hprod_le).trans_eq hprod_eq

private lemma oscillatory_integral_unit_eq_zero {m : ℤ} (hm : m ≠ 0) :
    ∫ x in Set.Icc (0 : ℝ) 1, stdAddChar (-((m : ℝ) * x)) ∂volume = 0 := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one]
  let c : ℂ := -2 * Real.pi * Complex.I * (m : ℂ)
  have hm_ne : (m : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hm
  have hc : c ≠ 0 := by
    dsimp only [c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) hm_ne
  have hexp_eq : ∀ t : ℝ, stdAddChar (-((m : ℝ) * t)) = Complex.exp (c * (t : ℂ)) := fun t ↦ by
    rw [stdAddChar_eq_exp]
    dsimp only [c]
    push_cast
    ring_nf
  simp_rw [hexp_eq]
  let F : ℝ → ℂ := fun x ↦ Complex.exp (c * (x : ℂ)) / c
  have hderiv : ∀ x : ℝ, HasDerivAt F (Complex.exp (c * (x : ℂ))) x := fun x ↦ by
    have h1 := ((Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c).cexp
    simpa [F, mul_div_cancel_right₀ _ hc] using h1.div_const c
  have hint : IntervalIntegrable (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) volume 0 1 :=
    (by fun_prop : Continuous fun x : ℝ ↦ Complex.exp (c * (x : ℂ))).intervalIntegrable 0 1
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x) hint]
  dsimp only [F]
  have h1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
    rw [← hexp_eq 1, show -((m : ℝ) * 1) = ((-m : ℤ) : ℝ) by push_cast; ring, stdAddChar_def,
      CircleMethod.stdExp_intCast]
  have h0 : Complex.exp (c * ((0 : ℝ) : ℂ)) = 1 := by simp
  rw [h1, h0, sub_self]

/-- **Fourier $\ell^1$ dimension of unit-cube Lebesgue measure**: for every dimension
$k \in \mathbb{N}$, $\dim_{\ell^1}(\lambda_k) = k$. -/
theorem fourierL1Dim_unitCubeLebesgue (k : ℕ) :
    fourierL1Dim (unitCubeLebesgue k) = (k : ℝ) := by
  have hIcc : 0 < unitCubeLebesgue k (Set.Icc (0 : Fin k → ℝ) 1) := by
    rw [unitCubeLebesgue_Icc]
    exact zero_lt_one
  refine le_antisymm ?_ ?_
  · rw [fourierL1Dim_def]
    exact fourierLtDim_le_dim zero_le_one (unitCubeLebesgue k) hIcc
  · let ν₁ : Measure ℝ := (volume : Measure ℝ).restrict (Set.Icc (0 : ℝ) 1)
    have hν₁_prob : IsProbabilityMeasure ν₁ := ⟨by
      rw [Measure.restrict_apply_univ, Real.volume_Icc]
      simp⟩
    have hcube_pi : unitCubeLebesgue k = Measure.pi (fun _ : Fin k ↦ ν₁) := by
      rw [unitCubeLebesgue_def, Icc_pi_eq_univ_pi, volume_pi, Measure.restrict_pi_pi]
    have hcoeff_zero : ∀ ξ : Fin k → ℤ, ξ ≠ 0 →
        measureFourierCoeff (unitCubeLebesgue k) ξ = 0 := fun ξ hξ ↦ by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hξ
      rw [hcube_pi, measureFourierCoeff_pi]
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [measureFourierCoeff_lift1D_eq]
      dsimp only [ν₁]
      rw [Measure.restrict_restrict isClosed_Icc.measurableSet, Set.inter_self]
      exact oscillatory_integral_unit_eq_zero hj
    rw [fourierL1Dim_def, fourierLtDim_def]
    refine le_csSup (bddAbove_fourierLtGrowthSet 1 (unitCubeLebesgue k) hIcc) ?_
    rw [fourierLtGrowthSet_def]
    refine ⟨Nat.cast_nonneg k, 1, zero_lt_one, fun Q hQ ↦ ?_⟩
    have hsum :
        (∑ ξ ∈ freqBox k Q, ‖measureFourierCoeff (unitCubeLebesgue k) ξ‖ ^ (1 : ℝ)) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp [unitCubeLebesgue_Icc]
      · intro ξ _ hξ
        rw [hcoeff_zero ξ hξ, norm_zero, Real.zero_rpow one_ne_zero]
      · intro h0
        exact absurd (zero_mem_freqBox (zero_le_one.trans hQ)) h0
    simp_rw [Real.rpow_one] at hsum
    simp [hsum]

/-! ### Concrete proper missing-digit non-vacuity witnesses -/

/-- **Non-vacuity witness for the weak $\ell^1$ Fourier dimension assumption**: for every
dimension $k \ge 1$, there exist a base $b \ge 2$ and a digit alphabet
$\mathcal{D} \subseteq \{0,\dots,b-1\}^k$ such that $\mathcal{K}_{b,\mathcal{D}}$ is a proper
missing-digit fractal and $\dim_{\ell^1}(\mu_{b,\mathcal{D}}) > k - \frac{k}{k + 1}$. -/
theorem exists_properMissingDigit_weakAssumption {k : ℕ} (hk : 1 ≤ k) :
    ∃ (b : ℕ) (_ : 2 ≤ b) (D : Finset (Fin k → Fin b)),
      IsProperMissingDigitFractal (missingDigitFractal D) ∧
      (k : ℝ) - (k : ℝ) / ((k : ℝ) + 1) < fourierL1Dim (cantorLebesgueMeasure D) := by
  have hε : 0 < (k : ℝ) / ((k : ℝ) + 1) := by positivity
  obtain ⟨B, hB4, hB⟩ := exists_base_forall_fourierL1Dim_gt hk 1 hε
  let z₀ : Fin k → Fin B := fun _ ↦ ⟨0, by omega⟩
  let D : Finset (Fin k → Fin B) := Finset.univ.erase z₀
  have hD_card : D.card = B ^ k - 1 := by
    simp [D, Fintype.card_fin]
  have hBk : 4 ≤ B ^ k := le_trans hB4 (Nat.le_self_pow (by omega) B)
  refine ⟨B, by omega, D, ?_, hB B le_rfl D (by omega)⟩
  rw [isProperMissingDigitFractal_missingDigitFractal_iff_card (by omega)]
  omega

/-- **Non-vacuity witness for the main $\ell^1$ Fourier dimension assumption**: for every
dimension $k \ge 2$, there exist a base $b \ge 2$ and a digit alphabet
$\mathcal{D} \subseteq \{0,\dots,b-1\}^k$ such that $\mathcal{K}_{b,\mathcal{D}}$ is a proper
missing-digit fractal and $\dim_{\ell^1}(\mu_{b,\mathcal{D}}) > k - \frac{k - 1}{k + 1}$. -/
theorem exists_properMissingDigit_mainAssumption {k : ℕ} (hk : 2 ≤ k) :
    ∃ (b : ℕ) (_ : 2 ≤ b) (D : Finset (Fin k → Fin b)),
      IsProperMissingDigitFractal (missingDigitFractal D) ∧
      (k : ℝ) - ((k : ℝ) - 1) / ((k : ℝ) + 1) < fourierL1Dim (cantorLebesgueMeasure D) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have hk_sub : (0 : ℝ) < (k : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hε : 0 < ((k : ℝ) - 1) / ((k : ℝ) + 1) := div_pos hk_sub hk_pos
  obtain ⟨B, hB4, hB⟩ := exists_base_forall_fourierL1Dim_gt (by omega : 1 ≤ k) 1 hε
  let z₀ : Fin k → Fin B := fun _ ↦ ⟨0, by omega⟩
  let D : Finset (Fin k → Fin B) := Finset.univ.erase z₀
  have hD_card : D.card = B ^ k - 1 := by
    simp [D, Fintype.card_fin]
  have hBk : 4 ≤ B ^ k := le_trans hB4 (Nat.le_self_pow (by omega) B)
  refine ⟨B, by omega, D, ?_, hB B le_rfl D (by omega)⟩
  rw [isProperMissingDigitFractal_missingDigitFractal_iff_card (by omega)]
  omega

private lemma fin1_fun_ext {b : ℕ} {c₁ c₂ : Fin 1 → Fin b} (h : c₁ 0 = c₂ 0) : c₁ = c₂ := by
  ext i
  fin_cases i
  dsimp only
  exact congrArg Fin.val h

private lemma infinitePi_map_transpose_wordCylinder {k b : ℕ}
    {D₁ : Finset (Fin 1 → Fin b)} (hD₁ : D₁.Nonempty) (w : Fin k → List (Fin 1 → Fin b)) :
    let D₀ : Finset (Fin b) := D₁.image (fun c : Fin 1 → Fin b ↦ c 0)
    let D : Finset (Fin k → Fin b) := Fintype.piFinset fun _ : Fin k ↦ D₀
    let μ := Measure.infinitePi fun _ : ℕ ↦ uniformDigitMeasure D
    let μ₁ := Measure.infinitePi fun _ : ℕ ↦ uniformDigitMeasure D₁
    let φ : (ℕ → Fin k → Fin b) → (Fin k → ℕ → Fin 1 → Fin b) := fun ω j m _ ↦ ω m j
    μ (φ ⁻¹' (Set.univ.pi fun j : Fin k ↦ PiNat.wordCylinder (w j))) =
      ∏ j : Fin k, μ₁ (PiNat.wordCylinder (w j)) := by
  intro D₀ D μ μ₁ φ
  have hD₀ : D₀.Nonempty := hD₁.image _
  have hD : D.Nonempty := by
    obtain ⟨d₀, hd₀⟩ := hD₀
    exact ⟨fun _ ↦ d₀, Fintype.mem_piFinset.mpr fun _ ↦ hd₀⟩
  let _ : IsProbabilityMeasure (uniformDigitMeasure D₁) :=
    isProbabilityMeasure_uniformDigitMeasure hD₁
  let _ : IsProbabilityMeasure (uniformDigitMeasure D) :=
    isProbabilityMeasure_uniformDigitMeasure hD
  let N : ℕ := Finset.univ.sup fun j : Fin k ↦ (w j).length
  let S (j : Fin k) (m : ℕ) : Set (Fin 1 → Fin b) :=
    if h : m < (w j).length then {(w j)[m]'h} else Set.univ
  have hcyl_eq : ∀ j : Fin k, PiNat.wordCylinder (w j) = (Finset.range N : Set ℕ).pi (S j) :=
    fun j ↦ by
      ext η
      simp only [PiNat.mem_wordCylinder_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_range, S]
      refine ⟨fun h m _ ↦ ?_, fun h i hi ↦ ?_⟩
      · split_ifs with hm
        · exact h m hm
        · trivial
      · have hiN : i < N := lt_of_lt_of_le hi
          (Finset.le_sup (f := fun j ↦ (w j).length) (Finset.mem_univ j))
        simpa [hi] using h i hiN
  let B (j : Fin k) (m : ℕ) : Finset (Fin b) :=
    if h : m < (w j).length then {((w j)[m]'h) 0} else Finset.univ
  let T (m : ℕ) : Set (Fin k → Fin b) := (Fintype.piFinset (fun j : Fin k ↦ B j m) : Set _)
  have hpre_eq : (φ ⁻¹' (Set.univ.pi fun j : Fin k ↦ PiNat.wordCylinder (w j))) =
      (Finset.range N : Set ℕ).pi T := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left, hcyl_eq,
      Finset.mem_coe, Finset.mem_range, T, Fintype.mem_piFinset, S, B, φ]
    refine ⟨fun h m hm j ↦ ?_, fun h j m hm ↦ ?_⟩
    · have hjm := h j m hm
      split_ifs at hjm ⊢ with hlen
      · rw [Set.mem_singleton_iff] at hjm
        exact Finset.mem_singleton.mpr (congrFun hjm 0)
      · exact Finset.mem_univ _
    · have hmj := h m hm j
      split_ifs at hmj ⊢ with hlen
      · rw [Finset.mem_singleton] at hmj
        exact Set.mem_singleton_iff.mpr (fin1_fun_ext hmj)
      · trivial
  have hstep : ∀ m : ℕ, (uniformDigitMeasure D) (T m) =
      ∏ j : Fin k, (uniformDigitMeasure D₁) (S j m) := fun m ↦ by
    let A (j : Fin k) : Finset (Fin 1 → Fin b) :=
      if h : m < (w j).length then {(w j)[m]'h} else Finset.univ
    have hSA : ∀ j : Fin k, S j m = (A j : Set (Fin 1 → Fin b)) := fun j ↦ by
      dsimp only [S, A]; split_ifs <;> simp
    have hB_eq : ∀ j : Fin k, B j m = (A j).image (fun c : Fin 1 → Fin b ↦ c 0) := fun j ↦ by
      dsimp only [B, A]; split_ifs with hlen
      · simp
      · ext d; simp only [Finset.mem_univ, Finset.mem_image, true_iff]
        exact ⟨fun _ ↦ d, trivial, rfl⟩
    have hinter_card : (D ∩ Fintype.piFinset (fun j : Fin k ↦ B j m)).card =
        ∏ j : Fin k, (D₁ ∩ A j).card := by
      have hinter_eq : D ∩ Fintype.piFinset (fun j : Fin k ↦ B j m) =
          Fintype.piFinset (fun j : Fin k ↦ (D₁ ∩ A j).image (fun c : Fin 1 → Fin b ↦ c 0)) := by
        ext d
        simp only [Finset.mem_inter, Fintype.mem_piFinset, D, D₀, hB_eq, Finset.mem_image]
        refine ⟨fun ⟨hd1, hd2⟩ j ↦ ?_, fun h ↦ ⟨fun j ↦ ?_, fun j ↦ ?_⟩⟩
        · obtain ⟨c₁, hc₁, hcd₁⟩ := hd1 j
          obtain ⟨c₂, hc₂, hcd₂⟩ := hd2 j
          have hc_eq : c₁ = c₂ := fin1_fun_ext (hcd₁.trans hcd₂.symm)
          exact ⟨c₁, ⟨hc₁, hc_eq ▸ hc₂⟩, hcd₁⟩
        · obtain ⟨c, hc, hcd⟩ := h j
          exact ⟨c, hc.1, hcd⟩
        · obtain ⟨c, hc, hcd⟩ := h j
          exact ⟨c, hc.2, hcd⟩
      rw [hinter_eq, Fintype.card_piFinset]
      exact Finset.prod_congr rfl fun j _ ↦ Finset.card_image_of_injective _ fun _ _ ↦ fin1_fun_ext
    have hD_card : D.card = D₁.card ^ k := by
      rw [Fintype.card_piFinset_const,
        Finset.card_image_of_injective _ fun _ _ ↦ fin1_fun_ext]
    have hP_eval : (uniformDigitMeasure D) (T m) =
        ((D.card : ℝ≥0∞)⁻¹) * ((D ∩ Fintype.piFinset (fun j : Fin k ↦ B j m)).card : ℝ≥0∞) := by
      classical
      rw [uniformDigitMeasure_of_nonempty hD]
      simp only [T, smul_apply, _root_.sum_apply, Measure.dirac_apply' _ (Finset.measurableSet _),
        Finset.mem_coe, Set.indicator_apply, Pi.one_apply, smul_eq_mul, Finset.sum_boole,
        Finset.filter_mem_eq_inter]
    have hP1_eval : ∀ j : Fin k, (uniformDigitMeasure D₁) (S j m) =
        ((D₁.card : ℝ≥0∞)⁻¹) * ((D₁ ∩ A j).card : ℝ≥0∞) := fun j ↦ by
      classical
      rw [hSA j, uniformDigitMeasure_of_nonempty hD₁]
      simp only [smul_apply, _root_.sum_apply, Measure.dirac_apply' _ (Finset.measurableSet _),
        Finset.mem_coe, Set.indicator_apply, Pi.one_apply, smul_eq_mul, Finset.sum_boole,
        Finset.filter_mem_eq_inter]
    have hprod_inv : ((D₁.card : ℝ≥0∞)⁻¹) ^ k = ∏ _ : Fin k, (D₁.card : ℝ≥0∞)⁻¹ := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [hP_eval, hinter_card, hD_card, Nat.cast_pow, ENNReal.inv_pow, hprod_inv,
      Finset.prod_congr rfl (fun j _ ↦ hP1_eval j), Nat.cast_prod, ← Finset.prod_mul_distrib]
  have hμ₁_cyl : ∀ j : Fin k,
      μ₁ (PiNat.wordCylinder (w j)) = ∏ m ∈ Finset.range N, (uniformDigitMeasure D₁) (S j m) :=
    fun j ↦ by
      rw [hcyl_eq]
      exact Measure.infinitePi_pi _ (fun m _ ↦ by dsimp only [S]; split_ifs <;> simp)
  rw [hpre_eq, Measure.infinitePi_pi _ (fun _ _ ↦ Finset.measurableSet _),
    Finset.prod_congr rfl (fun m _ ↦ hstep m), Finset.prod_congr rfl (fun j _ ↦ hμ₁_cyl j)]
  exact Finset.prod_comm

private lemma cantorLebesgueMeasure_pi_eq_box {k b : ℕ}
    {D₁ : Finset (Fin 1 → Fin b)} (hD₁ : D₁.Nonempty) :
    let D₀ : Finset (Fin b) := D₁.image (fun c : Fin 1 → Fin b ↦ c 0)
    let D : Finset (Fin k → Fin b) := Fintype.piFinset fun _ : Fin k ↦ D₀
    let ν₁ : Measure ℝ := (cantorLebesgueMeasure D₁).map (fun x : Fin 1 → ℝ ↦ x 0)
    Measure.pi (fun _ : Fin k ↦ ν₁) = cantorLebesgueMeasure D := by
  intro D₀ D ν₁
  have hD₀ : D₀.Nonempty := hD₁.image _
  have hD : D.Nonempty := by
    obtain ⟨d₀, hd₀⟩ := hD₀
    exact ⟨fun _ ↦ d₀, Fintype.mem_piFinset.mpr fun _ ↦ hd₀⟩
  let P₁ := uniformDigitMeasure D₁
  let P := uniformDigitMeasure D
  let _ : IsProbabilityMeasure P₁ := isProbabilityMeasure_uniformDigitMeasure hD₁
  let _ : IsProbabilityMeasure P := isProbabilityMeasure_uniformDigitMeasure hD
  let μ₁ := Measure.infinitePi fun _ : ℕ ↦ P₁
  let μ := Measure.infinitePi fun _ : ℕ ↦ P
  let φ : (ℕ → Fin k → Fin b) → (Fin k → ℕ → Fin 1 → Fin b) := fun ω j m _ ↦ ω m j
  have hφ_meas : Measurable φ :=
    measurable_pi_iff.mpr fun j ↦ measurable_pi_iff.mpr fun m ↦
      measurable_pi_iff.mpr fun _ ↦ (measurable_pi_apply j).comp (measurable_pi_apply m)
  let _ : IsProbabilityMeasure (μ.map φ) := isProbabilityMeasure_map_of_measurable μ hφ_meas
  have hind : ∀ (I : Finset (Fin k)) (s : Fin k → Set (ℕ → Fin 1 → Fin b))
      (_ : ∀ j ∈ I, MeasurableSet (s j)) (w : Fin k → List (Fin 1 → Fin b)),
      (μ.map φ) (Set.pi (↑I : Set (Fin k)) s ∩
        Set.pi (↑Iᶜ : Set (Fin k)) (fun j ↦ PiNat.wordCylinder (w j))) =
      (∏ j ∈ I, μ₁ (s j)) * (∏ j ∈ Iᶜ, μ₁ (PiNat.wordCylinder (w j))) := by
    intro I
    induction I using Finset.induction_on with
    | empty =>
      intro s _ w
      simp only [Finset.coe_empty, Set.empty_pi, Set.univ_inter, Finset.compl_empty,
        Finset.coe_univ, Finset.prod_empty, one_mul, Measure.map_apply hφ_meas
          (MeasurableSet.univ_pi fun j ↦ PiNat.measurableSet_wordCylinder (w j))]
      exact infinitePi_map_transpose_wordCylinder hD₁ w
    | @insert j₀ I hj₀ ih =>
      intro s hs w
      let rest : Set (Fin k → ℕ → Fin 1 → Fin b) :=
        Set.pi (↑I : Set (Fin k)) s ∩
          Set.pi (↑(insert j₀ I)ᶜ : Set (Fin k)) (fun j ↦ PiNat.wordCylinder (w j))
      have hrest_meas : MeasurableSet rest :=
        (MeasurableSet.pi I.countable_toSet fun j hj ↦ hs j (Finset.mem_insert_of_mem hj)).inter
          (MeasurableSet.pi (insert j₀ I)ᶜ.countable_toSet fun j _ ↦
            PiNat.measurableSet_wordCylinder (w j))
      let M₁ : Measure (ℕ → Fin 1 → Fin b) := ((μ.map φ).restrict rest).map (fun η ↦ η j₀)
      let c : ℝ≥0∞ := (∏ j ∈ I, μ₁ (s j)) *
        (∏ j ∈ (insert j₀ I)ᶜ, μ₁ (PiNat.wordCylinder (w j)))
      let M₂ : Measure (ℕ → Fin 1 → Fin b) := c • μ₁
      have hM₁_fin : IsFiniteMeasure M₁ := by
        dsimp only [M₁]
        infer_instance
      have hM_ext : M₁ = M₂ := by
        refine MeasureTheory.measure_ext_of_wordCylinder fun u ↦ ?_
        have hu_meas := PiNat.measurableSet_wordCylinder u
        dsimp only [M₁, M₂]
        rw [Measure.map_apply (measurable_pi_apply j₀) hu_meas,
          Measure.restrict_apply ((measurable_pi_apply j₀) hu_meas), smul_apply, smul_eq_mul]
        have hset_eq : (fun η : Fin k → ℕ → Fin 1 → Fin b ↦ η j₀) ⁻¹' PiNat.wordCylinder u ∩
            rest = Set.pi (↑I : Set (Fin k)) s ∩
              Set.pi (↑Iᶜ : Set (Fin k))
                (fun j ↦ PiNat.wordCylinder (Function.update w j₀ u j)) := by
          ext η
          simp only [Set.mem_inter_iff, Set.mem_preimage, rest, Set.mem_pi, Finset.mem_coe,
            Finset.mem_compl, Finset.mem_insert, not_or]
          refine ⟨fun ⟨hu, hI, hIc⟩ ↦ ⟨hI, fun j hj ↦ ?_⟩,
            fun ⟨hI, hIc⟩ ↦ ⟨?_, hI, fun j ⟨hj0, hjI⟩ ↦ ?_⟩⟩
          · by_cases hjj : j = j₀
            · subst hjj; simpa using hu
            · rw [Function.update_of_ne hjj]; exact hIc j ⟨hjj, hj⟩
          · simpa using hIc j₀ hj₀
          · have hupd := hIc j hjI
            rwa [Function.update_of_ne hj0] at hupd
        rw [hset_eq, ih s (fun j hj ↦ hs j (Finset.mem_insert_of_mem hj))
          (Function.update w j₀ u)]
        have hcompl_eq : Iᶜ = insert j₀ (insert j₀ I)ᶜ := by
          ext j; simp only [Finset.mem_compl, Finset.mem_insert, not_or]; grind
        have hj₀_not_compl : j₀ ∉ (insert j₀ I)ᶜ := by simp
        rw [hcompl_eq, Finset.prod_insert hj₀_not_compl, Function.update_self]
        have hprod_congr : (∏ j ∈ (insert j₀ I)ᶜ,
            μ₁ (PiNat.wordCylinder (Function.update w j₀ u j))) =
            ∏ j ∈ (insert j₀ I)ᶜ, μ₁ (PiNat.wordCylinder (w j)) :=
          Finset.prod_congr rfl fun j hj ↦ by
            have hne : j ≠ j₀ := fun h ↦ hj₀_not_compl (h ▸ hj)
            rw [Function.update_of_ne hne]
        rw [hprod_congr]
        dsimp only [c]
        ac_rfl
      have hset_target : Set.pi (↑(insert j₀ I) : Set (Fin k)) s ∩
          Set.pi (↑(insert j₀ I)ᶜ : Set (Fin k)) (fun j ↦ PiNat.wordCylinder (w j)) =
          (fun η : Fin k → ℕ → Fin 1 → Fin b ↦ η j₀) ⁻¹' (s j₀) ∩ rest := by
        ext η
        simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_insert,
          forall_eq_or_imp, Set.mem_preimage, rest]
        grind
      have hsj₀ : MeasurableSet (s j₀) := hs j₀ (Finset.mem_insert_self j₀ I)
      have heval := congrArg (fun M : Measure (ℕ → Fin 1 → Fin b) ↦ M (s j₀)) hM_ext
      dsimp only [M₁, M₂] at heval
      rw [Measure.map_apply (measurable_pi_apply j₀) hsj₀,
        Measure.restrict_apply ((measurable_pi_apply j₀) hsj₀), smul_apply, smul_eq_mul] at heval
      rw [hset_target, heval, Finset.prod_insert hj₀]
      dsimp only [c]
      ac_rfl
  have hpi_eq : Measure.pi (fun _ : Fin k ↦ μ₁) = μ.map φ := by
    refine Measure.pi_eq fun s hs ↦ ?_
    have h := hind Finset.univ s (fun j _ ↦ hs j) (fun _ ↦ [])
    simp only [Finset.coe_univ, Finset.compl_univ, Finset.coe_empty, Set.empty_pi,
      Set.inter_univ, Finset.prod_empty, mul_one] at h
    exact h
  let eval1 : (ℕ → Fin 1 → Fin b) → ℝ := fun η₁ ↦ missingDigitEval 1 b η₁ 0
  have heval1_meas : Measurable eval1 :=
    (measurable_pi_apply 0).comp (measurable_missingDigitEval 1 b)
  have hν₁_eq : μ₁.map eval1 = ν₁ := by
    dsimp only [ν₁, eval1]
    rw [cantorLebesgueMeasure_def, missingDigitMeasure_def,
      Measure.map_map (measurable_pi_apply 0) (measurable_missingDigitEval 1 b)]
    rfl
  have hcomp_meas : Measurable (fun η : Fin k → ℕ → Fin 1 → Fin b ↦ fun j : Fin k ↦ eval1 (η j)) :=
    measurable_pi_iff.mpr fun j ↦ heval1_meas.comp (measurable_pi_apply j)
  rw [← hν₁_eq, ← Measure.pi_map_pi (fun _ ↦ heval1_meas.aemeasurable), hpi_eq,
    Measure.map_map hcomp_meas hφ_meas, cantorLebesgueMeasure_def, missingDigitMeasure_def]
  dsimp only [μ, P]
  congr 1
  ext ω j
  simp [eval1, φ, missingDigitEval_apply]

/-- **Non-vacuity witness for split product missing-digit measures**: for every dimension
$k \ge 2$, there exist $1$-dimensional Borel probability measures $\nu_1, \dots, \nu_k$ on
$\mathbb{R}$ supported on $[0, 1]$ such that $\mu = \bigotimes_{j=1}^k \nu_j$ is a proper
missing-digit measure on $\mathbb{R}^k$ satisfying both
$\dim_{\ell^1}(\mu) > k - \frac{k - 1}{k + 1}$ and
$\dim_{\ell^1}(\nu_j) > 1 - \frac{1}{k + 1}$ for every $j$. -/
theorem exists_properSplitMissingDigit_mainAndSplit {k : ℕ} (hk : 2 ≤ k) :
    ∃ ν : Fin k → Measure ℝ,
      (∀ j : Fin k, IsProbabilityMeasure (ν j)) ∧
      (∀ j : Fin k, ν j (Set.Icc (0 : ℝ) 1)ᶜ = 0) ∧
      IsProperMissingDigitMeasure (Measure.pi ν) ∧
      (k : ℝ) - ((k : ℝ) - 1) / ((k : ℝ) + 1) < fourierL1Dim (Measure.pi ν) ∧
      ∀ j : Fin k, 1 - 1 / ((k : ℝ) + 1) < fourierL1Dim1D (ν j) := by
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_sub : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hk_den : (0 : ℝ) < (k : ℝ) * ((k : ℝ) + 1) := by positivity
  let ε₁ : ℝ := ((k : ℝ) - 1) / ((k : ℝ) * ((k : ℝ) + 1))
  have hε₁_pos : 0 < ε₁ := div_pos hk_sub hk_den
  have hε₁_lt : ε₁ < 1 / ((k : ℝ) + 1) := by
    dsimp only [ε₁]
    rw [div_lt_div_iff₀ hk_den (by positivity)]
    nlinarith
  obtain ⟨B, hB4, hB⟩ := exists_base_forall_fourierL1Dim_gt (k := 1) le_rfl 1 hε₁_pos
  let z₁ : Fin 1 → Fin B := fun _ ↦ ⟨0, by omega⟩
  let D₁ : Finset (Fin 1 → Fin B) := Finset.univ.erase z₁
  have hD₁_card : D₁.card = B - 1 := by
    simp [D₁, Fintype.card_fin]
  have hD₁_ne : D₁.Nonempty := Finset.card_pos.mp (by omega)
  let _ : IsProbabilityMeasure (cantorLebesgueMeasure D₁) :=
    isProbabilityMeasure_cantorLebesgueMeasure hD₁_ne
  let ν₀ : Measure ℝ := (cantorLebesgueMeasure D₁).map (fun x : Fin 1 → ℝ ↦ x 0)
  have hν₀_prob : IsProbabilityMeasure ν₀ :=
    isProbabilityMeasure_map_of_measurable _ (measurable_pi_apply 0)
  have hν₀_supp : ν₀ (Set.Icc (0 : ℝ) 1)ᶜ = 0 := by
    dsimp only [ν₀]
    rw [Measure.map_apply (measurable_pi_apply 0) isClosed_Icc.isOpen_compl.measurableSet]
    have hpre : (fun x : Fin 1 → ℝ ↦ x 0) ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ =
        (Set.Icc (0 : Fin 1 → ℝ) 1)ᶜ := by
      ext x; simp [Set.mem_Icc, Pi.le_def]
    rw [hpre, cantorLebesgueMeasure_def, missingDigitMeasure_compl_Icc_eq_zero]
  have hlift_eq : lift1D ν₀ = cantorLebesgueMeasure D₁ := by
    dsimp only [lift1D, ν₀]
    rw [Measure.map_map measurable_lift1D (measurable_pi_apply 0)]
    have hid : ((fun x (_ : Fin 1) ↦ x) ∘ fun x : Fin 1 → ℝ ↦ x 0) = id := by
      ext x i; fin_cases i; rfl
    rw [hid, Measure.map_id]
  have hdim1D : 1 - ε₁ < fourierL1Dim1D ν₀ := by
    rw [fourierL1Dim1D_def, hlift_eq]
    simpa using hB B le_rfl D₁ (by simp [hD₁_card])
  let D₀ : Finset (Fin B) := D₁.image (fun c : Fin 1 → Fin B ↦ c 0)
  let D : Finset (Fin k → Fin B) := Fintype.piFinset fun _ : Fin k ↦ D₀
  have hD₀_card : D₀.card = B - 1 := by
    rw [Finset.card_image_of_injective _ (fun _ _ ↦ fin1_fun_ext), hD₁_card]
  have hD_card : D.card = (B - 1) ^ k := by
    rw [Fintype.card_piFinset_const, hD₀_card]
  have hD_ne : D.Nonempty := Finset.card_pos.mp (by
    have h1 : 1 ≤ (B - 1) ^ k := Nat.one_le_pow k (B - 1) (by omega)
    omega)
  have hpi_eq : Measure.pi (fun _ : Fin k ↦ ν₀) = cantorLebesgueMeasure D :=
    cantorLebesgueMeasure_pi_eq_box hD₁_ne
  refine ⟨fun _ ↦ ν₀, fun _ ↦ hν₀_prob, fun _ ↦ hν₀_supp, ?_, ?_, fun _ ↦ by linarith⟩
  · rw [hpi_eq, isProperMissingDigitMeasure_cantorLebesgueMeasure_iff (by omega) hD_ne, hD_card]
    refine ⟨?_, Nat.pow_lt_pow_left (by omega) (by omega)⟩
    have h2 : 2 ≤ (B - 1) ^ 2 := by
      have : 3 ≤ B - 1 := by omega
      nlinarith
    exact h2.trans (Nat.pow_le_pow_right (by omega) hk)
  · have hsum_le := sum_fourierL1Dim1D_le_fourierL1Dim_pi (fun _ : Fin k ↦ ν₀) (fun _ ↦ hν₀_supp)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hsum_le
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hmul_gt : (k : ℝ) * (1 - ε₁) < (k : ℝ) * fourierL1Dim1D ν₀ :=
      mul_lt_mul_of_pos_left hdim1D hk_pos
    have hmul_eq : (k : ℝ) * (1 - ε₁) = (k : ℝ) - ((k : ℝ) - 1) / ((k : ℝ) + 1) := by
      dsimp only [ε₁]
      field_simp
    linarith

end Papers.arxiv_2412_12070
