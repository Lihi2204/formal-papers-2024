module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabrizio Colombo, Elodie Pozzi, Irene
   Sabadini, Brett D. Wick, "Aharonov-Bohm effect and superoscillations", arXiv:2404.17828,
   https://arxiv.org/abs/2404.17828, DOI: https://doi.org/10.1063/5.0276713. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.ExponentialTypeSpace

import PaperLib.Analysis.SpecialFunctions.GammaHolder
import Mathlib.Analysis.Complex.Liouville

/-!
# Preliminaries on Superoscillations, Supershifts, and Exponential-Type Spaces

Formalizes Section 2 of Fabrizio Colombo, Elodie Pozzi, Irene Sabadini, and Brett D. Wick,
*Aharonov-Bohm effect and superoscillations* (`arXiv:2404.17828`,
`main.tex`), together with the convergence properties of the
archetypal 1D superoscillating sequence and the 2D superoscillatory initial datum built from entire
frequency maps.

## Main declarations

All declarations live in `namespace Papers.arxiv_2404_17828`:

* `generalizedFourierSeq`, `IsSuperoscillationSet`, `IsSuperoscillatingSeq`,
  `isSuperoscillatingSeq_superoscCoeff`, `isSuperoscillatingSeq_superoscCoeff_iff`: 1D
  generalized Fourier sequences, superoscillation sets, superoscillating sequences, and exact
  characterization `1 < |a|` for the archetypal weak-value sequence `Complex.superoscFn`.
* `supershiftSeq`, `AdmitsSupershift`, `admitsSupershift_ofReal_iff`,
  `tendsto_supershiftSeq_of_isContinuousOnExpType`, `admitsSupershift_of_isContinuousOnExpType`,
  `admitsSupershift_exp`: polymorphic and 1D supershift sequences, real-valued lifting
  equivalence, and general supershift criterion via continuous operators on $A_1$.
* `generalizedFourierSeqMulti`, `IsSuperoscillationSetMulti`, `IsSuperoscillatingSeqMulti`,
  `isSuperoscillatingSeqMulti_superoscCoeff`, `superoscInitialDatum`,
  `tendstoLocallyUniformlyOn_superoscInitialDatum`,
  `tendstoUniformlyOn_superoscInitialDatum_of_isCompact`, `tendsto_superoscInitialDatum`:
  multivariate generalized Fourier and superoscillating sequences ($d \ge 2$), non-vacuity in every
  dimension $d \ge 2$, and locally uniform / pointwise convergence of the 2D superoscillatory
  initial datum $Y_n(x, y, a)$.
* `expTypeSubalgebra`, `mem_A1_iff_taylorCoeff_bound`, `mem_A1_iff_taylorCoeff_factorial_bound`,
  `gamma_div_add_one_le_factorial_rpow`: the complex algebra $A_1$ of entire functions of
  exponential type, its power-series coefficient characterization, and the scaled Gamma Hölder
  factorial bound.

## Source correspondence

In `main.tex` (`\label{s:Prelims}` and `\label{RKsuporfunc}`):

* Equations `\eqref{FNEXP}`–`\eqref{CICONJN}` (`lines 190–201`) and Definition `\label{SUPOSONE}`
  (`lines 325–340`): `generalizedFourierSeq`, `IsSuperoscillationSet`, `IsSuperoscillatingSeq`,
  `generalizedFourierSeq_superoscCoeff`, `isSuperoscillationSet_superoscFn`,
  `isSuperoscillatingSeq_superoscCoeff`, `isSuperoscillatingSeq_superoscCoeff_iff`.
* Definition `\label{Super-shift}` (`lines 342–364`, `\eqref{psisuprform}`): `supershiftSeq`,
  `AdmitsSupershift`, `admitsSupershift_iff`, `admitsSupershift_ofReal_iff`,
  `tendsto_supershiftSeq_of_isContinuousOnExpType`, `admitsSupershift_of_isContinuousOnExpType`,
  `admitsSupershift_exp`.
* Multivariate generalized Fourier sequences (`lines 380–389`, `\eqref{basic_sequence_sev}`) and
  Definition `\label{superoscill}` (`lines 393–401`): `generalizedFourierSeqMulti`,
  `IsSuperoscillationSetMulti`, `IsSuperoscillatingSeqMulti`,
  `isSuperoscillatingSeqMulti_superoscCoeff`.
* Equation `\eqref{YN}` (`line 285`) and Remark `\label{RKsuporfunc}` (`lines 826–840`,
  `\eqref{YNNN}`): `superoscInitialDatum`, `tendstoLocallyUniformlyOn_superoscInitialDatum`,
  `tendstoUniformlyOn_superoscInitialDatum_of_isCompact`, `tendsto_superoscInitialDatum`.
* Definition `\label{sect2-def1}` (`lines 418–455`, `\eqref{1B}`, `\eqref{contA1}`):
  `expTypeSubalgebra`, `mem_expTypeSubalgebra_iff`,
  `mem_expTypeSubalgebra_iff_exists_hasExpTypeBound` (building on `Complex.IsExponentialType1`,
  `Complex.ExpTypeSpace`, `Complex.expTypeNorm`, `Complex.HasExpTypeBound`,
  `Complex.TendstoInExpType`, and `Complex.IsContinuousOnExpType`).
* Lemma `\label{BETOA1}` (`lines 437–447`): `mem_A1_iff_taylorCoeff_bound`,
  `mem_A1_iff_taylorCoeff_factorial_bound`.
* Lemma `\label{ESTM_GAMMA}` (`lines 458–479`): `gamma_div_add_one_le_factorial_rpow`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_17828

open Filter Metric Set Topology

/-! ### Generalized Fourier Sequences and 1D Superoscillations -/

section OneDimensional

/-- A 1D generalized Fourier sequence
$$f_n(x) = \sum_{j=0}^{n} Z_j(n, a) e^{i h_j(n) x}$$
indexed by `n : ℕ` at real parameter `a : ℝ` and spatial coordinate `x : ℝ`, with complex
coefficients `Z n a j` and real frequencies `h n j`. -/
noncomputable def generalizedFourierSeq (Z : ℕ → ℝ → ℕ → ℂ) (h : ℕ → ℕ → ℝ)
    (a : ℝ) (n : ℕ) (x : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), Z n a j * Complex.exp (Complex.I * (h n j : ℂ) * (x : ℂ))

/-- Definitional unfolding of `generalizedFourierSeq`. -/
theorem generalizedFourierSeq_def (Z : ℕ → ℝ → ℕ → ℂ) (h : ℕ → ℕ → ℝ)
    (a : ℝ) (n : ℕ) (x : ℝ) :
    generalizedFourierSeq Z h a n x =
      ∑ j ∈ Finset.range (n + 1),
        Z n a j * Complex.exp (Complex.I * (h n j : ℂ) * (x : ℂ)) := by
  rw [generalizedFourierSeq]

@[simp, grind =]
theorem generalizedFourierSeq_zero (Z : ℕ → ℝ → ℕ → ℂ) (h : ℕ → ℕ → ℝ) (a x : ℝ) :
    generalizedFourierSeq Z h a 0 x =
      Z 0 a 0 * Complex.exp (Complex.I * (h 0 0 : ℂ) * (x : ℂ)) := by
  simp [generalizedFourierSeq_def]

/-- Evaluating `generalizedFourierSeq Z h a n` at `x = 0` sums the coefficients `Z n a j`. -/
theorem generalizedFourierSeq_eval_zero (Z : ℕ → ℝ → ℕ → ℂ) (h : ℕ → ℕ → ℝ) (a : ℝ) (n : ℕ) :
    generalizedFourierSeq Z h a n 0 = ∑ j ∈ Finset.range (n + 1), Z n a j := by
  simp [generalizedFourierSeq_def]

/-- A nonempty open subset `U ⊆ ℝ` is a superoscillation set for `f : ℕ → ℝ → ℂ` with respect to
frequency map `g : ℝ → ℝ` at `a : ℝ` if `f n` converges locally uniformly on `U` to the plane wave
`x ↦ exp(i g(a) x)`. -/
def IsSuperoscillationSet (f : ℕ → ℝ → ℂ) (g : ℝ → ℝ) (a : ℝ) (U : Set ℝ) : Prop :=
  IsOpen U ∧ U.Nonempty ∧
    TendstoLocallyUniformlyOn f
      (fun x : ℝ ↦ Complex.exp (Complex.I * (g a : ℂ) * (x : ℂ))) Filter.atTop U

/-- Definitional unfolding of `IsSuperoscillationSet`. -/
theorem isSuperoscillationSet_def (f : ℕ → ℝ → ℂ) (g : ℝ → ℝ) (a : ℝ) (U : Set ℝ) :
    IsSuperoscillationSet f g a U ↔
      IsOpen U ∧ U.Nonempty ∧
        TendstoLocallyUniformlyOn f
          (fun x : ℝ ↦ Complex.exp (Complex.I * (g a : ℂ) * (x : ℂ))) Filter.atTop U := by
  rw [IsSuperoscillationSet]

/-- Every superoscillation set is open. -/
theorem IsSuperoscillationSet.isOpen {f : ℕ → ℝ → ℂ} {g : ℝ → ℝ} {a : ℝ} {U : Set ℝ}
    (hU : IsSuperoscillationSet f g a U) : IsOpen U := hU.1

/-- Every superoscillation set is nonempty. -/
theorem IsSuperoscillationSet.nonempty {f : ℕ → ℝ → ℂ} {g : ℝ → ℝ} {a : ℝ} {U : Set ℝ}
    (hU : IsSuperoscillationSet f g a U) : U.Nonempty := hU.2.1

/-- Locally uniform convergence on a superoscillation set `U`. -/
theorem IsSuperoscillationSet.tendstoLocallyUniformlyOn {f : ℕ → ℝ → ℂ} {g : ℝ → ℝ} {a : ℝ}
    {U : Set ℝ} (hU : IsSuperoscillationSet f g a U) :
    TendstoLocallyUniformlyOn f
      (fun x : ℝ ↦ Complex.exp (Complex.I * (g a : ℂ) * (x : ℂ))) Filter.atTop U := hU.2.2

/-- Any nonempty open subset of a superoscillation set is again a superoscillation set. -/
theorem IsSuperoscillationSet.mono {f : ℕ → ℝ → ℂ} {g : ℝ → ℝ} {a : ℝ} {U U' : Set ℝ}
    (hU : IsSuperoscillationSet f g a U) (hsub : U' ⊆ U) (ho : IsOpen U') (hne : U'.Nonempty) :
    IsSuperoscillationSet f g a U' :=
  ⟨ho, hne, hU.tendstoLocallyUniformlyOn.mono hsub⟩

/-- A generalized Fourier sequence `generalizedFourierSeq Z h a` is a superoscillating sequence at
`a : ℝ` if its frequencies satisfy `|h n j| ≤ 1` for all `j ≤ n` and there exist a nonempty open
set `U ⊆ ℝ` and a real-valued map `g : ℝ → ℝ`, continuous on an open neighborhood `V` of `a` with
`1 < |g a|`, such that `generalizedFourierSeq Z h a` converges locally uniformly on `U` to
`x ↦ exp(i g(a) x)`. -/
def IsSuperoscillatingSeq (Z : ℕ → ℝ → ℕ → ℂ) (h : ℕ → ℕ → ℝ) (a : ℝ) : Prop :=
  (∀ n j, j ≤ n → |h n j| ≤ 1) ∧
    ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧
      ∃ g : ℝ → ℝ, ∃ V : Set ℝ, IsOpen V ∧ a ∈ V ∧ ContinuousOn g V ∧ 1 < |g a| ∧
        TendstoLocallyUniformlyOn (generalizedFourierSeq Z h a)
          (fun x : ℝ ↦ Complex.exp (Complex.I * (g a : ℂ) * (x : ℂ))) Filter.atTop U

/-- Definitional unfolding of `IsSuperoscillatingSeq`. -/
theorem isSuperoscillatingSeq_def (Z : ℕ → ℝ → ℕ → ℂ) (h : ℕ → ℕ → ℝ) (a : ℝ) :
    IsSuperoscillatingSeq Z h a ↔
      (∀ n j, j ≤ n → |h n j| ≤ 1) ∧
        ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧
          ∃ g : ℝ → ℝ, ∃ V : Set ℝ, IsOpen V ∧ a ∈ V ∧ ContinuousOn g V ∧ 1 < |g a| ∧
            TendstoLocallyUniformlyOn (generalizedFourierSeq Z h a)
              (fun x : ℝ ↦ Complex.exp (Complex.I * (g a : ℂ) * (x : ℂ))) Filter.atTop U := by
  rw [IsSuperoscillatingSeq]

/-- Characterization of `IsSuperoscillatingSeq` in terms of `IsSuperoscillationSet`. -/
theorem isSuperoscillatingSeq_iff (Z : ℕ → ℝ → ℕ → ℂ) (h : ℕ → ℕ → ℝ) (a : ℝ) :
    IsSuperoscillatingSeq Z h a ↔
      (∀ n j, j ≤ n → |h n j| ≤ 1) ∧
        ∃ U : Set ℝ, ∃ g : ℝ → ℝ, ∃ V : Set ℝ,
          IsOpen V ∧ a ∈ V ∧ ContinuousOn g V ∧ 1 < |g a| ∧
            IsSuperoscillationSet (generalizedFourierSeq Z h a) g a U := by
  rw [isSuperoscillatingSeq_def]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨U, hoU, hneU, g, V, hoV, haV, hcg, hga, htend⟩
    exact ⟨U, g, V, hoV, haV, hcg, hga, hoU, hneU, htend⟩
  · rintro ⟨U, g, V, hoV, haV, hcg, hga, hoU, hneU, htend⟩
    exact ⟨U, hoU, hneU, g, V, hoV, haV, hcg, hga, htend⟩

/-- Sequential convergence in $A_1$ (`Complex.TendstoInExpType`) implies locally uniform
convergence on `ℝ`. -/
theorem tendstoLocallyUniformlyOn_of_tendstoInExpType {f : ℕ → ℂ → ℂ} {g : ℂ → ℂ}
    (hfg : Complex.TendstoInExpType f g) :
    TendstoLocallyUniformlyOn (fun n (x : ℝ) ↦ f n (x : ℂ)) (fun x : ℝ ↦ g (x : ℂ))
      Filter.atTop Set.univ := by
  obtain ⟨B, hB, hg, hf, htend⟩ := (Complex.tendstoInExpType_def f g).mp hfg
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε x _
  let K : ℝ := Real.exp (B * (|x| + 1))
  have hK : 0 < K := Real.exp_pos _
  refine ⟨Metric.ball x 1, nhdsWithin_le_nhds (Metric.ball_mem_nhds x zero_lt_one), ?_⟩
  have hlt : ∀ᶠ n in Filter.atTop, Complex.expTypeNorm B (f n - g) < ε / K :=
    (Metric.tendsto_nhds.mp htend (ε / K) (div_pos hε hK)).mono fun n hn ↦ by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Complex.expTypeNorm_nonneg B _)] at hn
  refine hlt.mono fun n hn y hy ↦ ?_
  have hy_abs : |y| ≤ |x| + 1 := by
    have hxy : |y - x| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    have htri : |y| ≤ |y - x| + |x| := by
      simpa only [sub_add_cancel] using abs_add_le (y - x) x
    linarith
  have hexp : Real.exp (B * ‖(y : ℂ)‖) ≤ K := by
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hy_abs hB.le)
  calc dist (g (y : ℂ)) (f n (y : ℂ))
      = ‖(f n - g) (y : ℂ)‖ := by rw [dist_comm, dist_eq_norm]; rfl
    _ ≤ Complex.expTypeNorm B (f n - g) * Real.exp (B * ‖(y : ℂ)‖) :=
        Complex.norm_le_expTypeNorm_mul_exp ((hf n).sub hg) (y : ℂ)
    _ ≤ Complex.expTypeNorm B (f n - g) * K :=
        mul_le_mul_of_nonneg_left hexp (Complex.expTypeNorm_nonneg B _)
    _ < (ε / K) * K := mul_lt_mul_of_pos_right hn hK
    _ = ε := div_mul_cancel₀ ε hK.ne'

/-- The generalized Fourier sequence with weak-value coefficients `Complex.superoscCoeff` and
equispaced frequencies `1 - 2j/n` agrees on `ℝ` with `Complex.superoscFn`. -/
theorem generalizedFourierSeq_superoscCoeff (a : ℝ) (n : ℕ) (x : ℝ) :
    generalizedFourierSeq (fun n a j ↦ Complex.superoscCoeff n j (a : ℂ))
      (fun n j ↦ 1 - 2 * (j : ℝ) / (n : ℝ)) a n x =
    Complex.superoscFn n (a : ℂ) (x : ℂ) := by
  rw [generalizedFourierSeq_def, Complex.superoscFn_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  rfl

/-- For all `n, j : ℕ` with `j ≤ n` (including `n = 0, j = 0`), the equispaced frequency
`1 - 2 * (j : ℝ) / (n : ℝ)` lies in `[-1, 1]`. -/
theorem abs_one_sub_two_mul_div_le_one {n j : ℕ} (hj : j ≤ n) :
    |1 - 2 * (j : ℝ) / (n : ℝ)| ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    have hj_le : (j : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hj
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    rw [abs_le]
    constructor
    · have hle : 2 * (j : ℝ) / (n : ℝ) ≤ 2 := by
        rw [div_le_iff₀ hn_pos]; linarith
      linarith
    · have hnn : 0 ≤ 2 * (j : ℝ) / (n : ℝ) := by positivity
      linarith

/-- The entire real line `Set.univ` is a superoscillation set for the archetypal sequence
`x ↦ Complex.superoscFn n (a : ℂ) (x : ℂ)` with frequency map `id` at any `a : ℝ`. -/
theorem isSuperoscillationSet_superoscFn (a : ℝ) :
    IsSuperoscillationSet (fun n (x : ℝ) ↦ Complex.superoscFn n (a : ℂ) (x : ℂ))
      id a Set.univ :=
  ⟨isOpen_univ, Set.univ_nonempty,
    tendstoLocallyUniformlyOn_of_tendstoInExpType (Complex.tendstoInExpType_superoscFn (a : ℂ))⟩

/-- **Archetypal superoscillating sequence**: for every `a : ℝ` with `1 < |a|`, the weak-value
sequence `F_n(x, a)` with coefficients `Complex.superoscCoeff` and frequencies `1 - 2j/n` satisfies
`IsSuperoscillatingSeq`. -/
theorem isSuperoscillatingSeq_superoscCoeff {a : ℝ} (ha : 1 < |a|) :
    IsSuperoscillatingSeq (fun n a j ↦ Complex.superoscCoeff n j (a : ℂ))
      (fun n j ↦ 1 - 2 * (j : ℝ) / (n : ℝ)) a := by
  rw [isSuperoscillatingSeq_iff]
  refine ⟨fun _ _ hj ↦ abs_one_sub_two_mul_div_le_one hj, Set.univ, id, Set.univ, isOpen_univ,
    Set.mem_univ a, continuousOn_id, ha, ?_⟩
  have hfun : generalizedFourierSeq (fun n a j ↦ Complex.superoscCoeff n j (a : ℂ))
      (fun n j ↦ 1 - 2 * (j : ℝ) / (n : ℝ)) a =
      fun n (x : ℝ) ↦ Complex.superoscFn n (a : ℂ) (x : ℂ) := by
    ext n x; exact generalizedFourierSeq_superoscCoeff a n x
  rw [hfun]
  exact isSuperoscillationSet_superoscFn a

private lemma hasDerivAt_exp_I_mul_real (c x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Complex.exp (Complex.I * (c : ℂ) * (t : ℂ)))
      (Complex.I * (c : ℂ) * Complex.exp (Complex.I * (c : ℂ) * (x : ℂ))) x := by
  have hlin : HasDerivAt (fun t : ℝ ↦ Complex.I * (c : ℂ) * (t : ℂ))
      (Complex.I * (c : ℂ)) x := by
    simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * (c : ℂ))
  convert hlin.cexp using 1
  ring

/-- **Exact superoscillation threshold for the archetypal sequence**: `F_n(x, a)` is a
superoscillating sequence if and only if `1 < |a|`. -/
theorem isSuperoscillatingSeq_superoscCoeff_iff (a : ℝ) :
    IsSuperoscillatingSeq (fun n a j ↦ Complex.superoscCoeff n j (a : ℂ))
      (fun n j ↦ 1 - 2 * (j : ℝ) / (n : ℝ)) a ↔ 1 < |a| := by
  refine ⟨fun h ↦ ?_, isSuperoscillatingSeq_superoscCoeff⟩
  obtain ⟨_, U, hoU, ⟨x₀, hx₀⟩, g, _, _, _, _, hga, htend⟩ :=
    (isSuperoscillatingSeq_def _ _ a).mp h
  have heq : ∀ x ∈ U, Complex.exp (Complex.I * (g a : ℂ) * (x : ℂ)) =
      Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)) := fun x hx ↦ by
    have h1 := htend.tendsto_at hx
    have h2 : Tendsto (fun n ↦ generalizedFourierSeq
        (fun n a j ↦ Complex.superoscCoeff n j (a : ℂ))
        (fun n j ↦ 1 - 2 * (j : ℝ) / (n : ℝ)) a n x)
        Filter.atTop (𝓝 (Complex.exp (Complex.I * (a : ℂ) * (x : ℂ)))) := by
      simp_rw [generalizedFourierSeq_superoscCoeff]
      exact (Complex.tendstoInExpType_superoscFn (a : ℂ)).tendsto_eval (x : ℂ)
    exact tendsto_nhds_unique h1 h2
  have hev : (fun t : ℝ ↦ Complex.exp (Complex.I * (g a : ℂ) * (t : ℂ))) =ᶠ[𝓝 x₀]
      (fun t : ℝ ↦ Complex.exp (Complex.I * (a : ℂ) * (t : ℂ))) :=
    Filter.eventuallyEq_of_mem (hoU.mem_nhds hx₀) heq
  have hd1 := (hasDerivAt_exp_I_mul_real (g a) x₀).deriv
  have hd2 := (hasDerivAt_exp_I_mul_real a x₀).deriv
  have hderiv_eq : Complex.I * (g a : ℂ) * Complex.exp (Complex.I * (g a : ℂ) * (x₀ : ℂ)) =
      Complex.I * (a : ℂ) * Complex.exp (Complex.I * (a : ℂ) * (x₀ : ℂ)) := by
    rw [← hd1, ← hd2]; exact hev.deriv_eq
  rw [heq x₀ hx₀] at hderiv_eq
  have hmul : Complex.I * (g a : ℂ) = Complex.I * (a : ℂ) :=
    mul_right_cancel₀ (Complex.exp_ne_zero _) hderiv_eq
  have hga_eq : g a = a :=
    Complex.ofReal_injective (mul_left_cancel₀ Complex.I_ne_zero hmul)
  rwa [hga_eq] at hga

end OneDimensional

/-! ### Supershift Sequences and Continuous Operators on $A_1$ -/

section Supershift

/-- The supershift sequence
$$\psi_n(x) = \sum_{j=0}^{n} c_j(n) \varphi_{h_j(n)}(x)$$
associated to a parameter-indexed family `φ : ℝ → α → ℂ`, complex weights `c : ℕ → ℕ → ℂ`, and
sampling points `h : ℕ → ℕ → ℝ` over an arbitrary spatial or phase domain `α`. -/
noncomputable def supershiftSeq {α : Type*} (φ : ℝ → α → ℂ) (c : ℕ → ℕ → ℂ)
    (h : ℕ → ℕ → ℝ) (n : ℕ) (x : α) : ℂ :=
  ∑ j ∈ Finset.range (n + 1), c n j * φ (h n j) x

/-- Definitional unfolding of `supershiftSeq`. -/
theorem supershiftSeq_def {α : Type*} (φ : ℝ → α → ℂ) (c : ℕ → ℕ → ℂ)
    (h : ℕ → ℕ → ℝ) (n : ℕ) (x : α) :
    supershiftSeq φ c h n x = ∑ j ∈ Finset.range (n + 1), c n j * φ (h n j) x := by
  rw [supershiftSeq]

@[simp, grind =]
theorem supershiftSeq_zero {α : Type*} (φ : ℝ → α → ℂ) (c : ℕ → ℕ → ℂ)
    (h : ℕ → ℕ → ℝ) (x : α) :
    supershiftSeq φ c h 0 x = c 0 0 * φ (h 0 0) x := by
  simp [supershiftSeq_def]

/-- A parameter-indexed family `φ : ℝ → α → ℂ` with complex weights `c : ℕ → ℕ → ℂ` and sampling
points `h : ℕ → ℕ → ℝ` admits a supershift on `I : Set ℝ` if `[-1, 1] ⊆ I`, `s ↦ φ s x` is
continuous on `I` for every `x : α`, every sample point `h n j` (`j ≤ n`) lies in `[-1, 1]`, and
there exists `a ∈ I` with `1 < |a|` such that `supershiftSeq φ c h n x → φ a x` pointwise for all
`x : α`. -/
def AdmitsSupershift {α : Type*} (I : Set ℝ) (φ : ℝ → α → ℂ) (c : ℕ → ℕ → ℂ)
    (h : ℕ → ℕ → ℝ) : Prop :=
  Set.Icc (-1 : ℝ) 1 ⊆ I ∧
    (∀ x, ContinuousOn (fun s ↦ φ s x) I) ∧
    (∀ n j, j ≤ n → h n j ∈ Set.Icc (-1 : ℝ) 1) ∧
    ∃ a ∈ I, 1 < |a| ∧
      ∀ x, Filter.Tendsto (fun n ↦ supershiftSeq φ c h n x) Filter.atTop (nhds (φ a x))

/-- Definitional unfolding of `AdmitsSupershift`. -/
theorem admitsSupershift_def {α : Type*} (I : Set ℝ) (φ : ℝ → α → ℂ) (c : ℕ → ℕ → ℂ)
    (h : ℕ → ℕ → ℝ) :
    AdmitsSupershift I φ c h ↔
      Set.Icc (-1 : ℝ) 1 ⊆ I ∧
        (∀ x, ContinuousOn (fun s ↦ φ s x) I) ∧
        (∀ n j, j ≤ n → h n j ∈ Set.Icc (-1 : ℝ) 1) ∧
        ∃ a ∈ I, 1 < |a| ∧
          ∀ x, Filter.Tendsto (fun n ↦ supershiftSeq φ c h n x) Filter.atTop (nhds (φ a x)) := by
  rw [AdmitsSupershift]

/-- Explicit sum-and-norm characterization of `AdmitsSupershift`. -/
theorem admitsSupershift_iff {α : Type*} (I : Set ℝ) (φ : ℝ → α → ℂ) (c : ℕ → ℕ → ℂ)
    (h : ℕ → ℕ → ℝ) :
    AdmitsSupershift I φ c h ↔
      Set.Icc (-1 : ℝ) 1 ⊆ I ∧
        (∀ x, ContinuousOn (fun s ↦ φ s x) I) ∧
        (∀ n j, j ≤ n → |h n j| ≤ 1) ∧
        ∃ a ∈ I, 1 < |a| ∧
          ∀ x, Filter.Tendsto (fun n ↦ ∑ j ∈ Finset.range (n + 1), c n j * φ (h n j) x)
            Filter.atTop (nhds (φ a x)) := by
  rw [admitsSupershift_def]
  simp only [Set.mem_Icc, abs_le, supershiftSeq_def]

/-- **Real-valued supershift lifting equivalence**: a real-valued family `φ : ℝ → α → ℝ` (in
particular `φ : ℝ → ℝ → ℝ`) admits a supershift when coerced via `Complex.ofReal` if and only if
`s ↦ φ s x` is continuous on `I ⊇ [-1, 1]`, `h n j ∈ [-1, 1]` for `j ≤ n`, and
`∑ j ∈ range (n + 1), c n j * (φ (h n j) x : ℂ)` converges to `(φ a x : ℂ)` at some `a ∈ I` with
`1 < |a|`. -/
theorem admitsSupershift_ofReal_iff {α : Type*} (I : Set ℝ) (φ : ℝ → α → ℝ)
    (c : ℕ → ℕ → ℂ) (h : ℕ → ℕ → ℝ) :
    AdmitsSupershift I (fun s x ↦ (φ s x : ℂ)) c h ↔
      Set.Icc (-1 : ℝ) 1 ⊆ I ∧
        (∀ x, ContinuousOn (fun s ↦ φ s x) I) ∧
        (∀ n j, j ≤ n → h n j ∈ Set.Icc (-1 : ℝ) 1) ∧
        ∃ a ∈ I, 1 < |a| ∧
          ∀ x, Filter.Tendsto (fun n ↦ ∑ j ∈ Finset.range (n + 1), c n j * (φ (h n j) x : ℂ))
            Filter.atTop (nhds (φ a x : ℂ)) := by
  rw [admitsSupershift_def]
  have hcont (x : α) :
      ContinuousOn (fun s ↦ (φ s x : ℂ)) I ↔ ContinuousOn (fun s ↦ φ s x) I :=
    ⟨fun hc ↦ Complex.continuous_re.comp_continuousOn hc,
      fun hc ↦ Complex.continuous_ofReal.comp_continuousOn hc⟩
  simp only [hcont, supershiftSeq_def]

private lemma isExponentialType1_zero : Complex.IsExponentialType1 (0 : ℂ → ℂ) :=
  (Complex.HasExpTypeBound.zero 1).isExponentialType1 zero_lt_one

private lemma isExponentialType1_add {f g : ℂ → ℂ} (hf : Complex.IsExponentialType1 f)
    (hg : Complex.IsExponentialType1 g) : Complex.IsExponentialType1 (f + g) := by
  obtain ⟨B₁, hB₁, hfB⟩ := (Complex.isExponentialType1_iff_exists_hasExpTypeBound f).mp hf
  obtain ⟨B₂, _, hgB⟩ := (Complex.isExponentialType1_iff_exists_hasExpTypeBound g).mp hg
  exact ((hfB.mono (le_max_left B₁ B₂)).add (hgB.mono (le_max_right B₁ B₂))).isExponentialType1
    (hB₁.trans_le (le_max_left B₁ B₂))

private lemma isExponentialType1_smul (c : ℂ) {f : ℂ → ℂ} (hf : Complex.IsExponentialType1 f) :
    Complex.IsExponentialType1 (c • f) := by
  obtain ⟨B, hB, hfB⟩ := (Complex.isExponentialType1_iff_exists_hasExpTypeBound f).mp hf
  exact (hfB.smul c).isExponentialType1 hB

private lemma isExponentialType1_finset_sum {ι : Type*} (s : Finset ι) (c : ι → ℂ)
    (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, Complex.IsExponentialType1 (f i)) :
    Complex.IsExponentialType1 (fun w ↦ ∑ i ∈ s, c i * f i w) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    rw [show (fun _ : ℂ ↦ (0 : ℂ)) = (0 : ℂ → ℂ) from rfl]
    exact isExponentialType1_zero
  | insert i₀ s hi₀ ih =>
    have hsplit : (fun w ↦ ∑ i ∈ insert i₀ s, c i * f i w) =
        c i₀ • f i₀ + (fun w ↦ ∑ i ∈ s, c i * f i w) := by
      ext w; simp [Finset.sum_insert hi₀]
    rw [hsplit]
    exact isExponentialType1_add (isExponentialType1_smul (c i₀)
      (hf i₀ (Finset.mem_insert_self i₀ s)))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isExponentialType1_exp_I_mul (a : ℂ) :
    Complex.IsExponentialType1 (fun w : ℂ ↦ Complex.exp (Complex.I * a * w)) :=
  (Complex.hasExpTypeBound_exp_mul (B := max 1 ‖Complex.I * a‖)
    (le_max_right 1 _)).isExponentialType1 (zero_lt_one.trans_le (le_max_left 1 _))

/-- Linearity of any continuous operator `U` on $A_1$ (`Complex.IsContinuousOnExpType U`) across
finite `ℂ`-linear combinations in $A_1$. -/
theorem isContinuousOnExpType_map_sum {ι : Type*} {U : (ℂ → ℂ) → (ℂ → ℂ)}
    (hU : Complex.IsContinuousOnExpType U) (s : Finset ι) (c : ι → ℂ)
    (f : ι → ℂ → ℂ) (hf : ∀ i ∈ s, Complex.IsExponentialType1 (f i)) :
    U (fun w ↦ ∑ i ∈ s, c i * f i w) = fun w ↦ ∑ i ∈ s, c i * U (f i) w := by
  classical
  obtain ⟨hadd, hsmul, _⟩ := (Complex.isContinuousOnExpType_def U).mp hU
  induction s using Finset.induction_on with
  | empty =>
    have h0 : U 0 = 0 := by
      have h := hsmul 0 0 isExponentialType1_zero
      simpa using h
    simp only [Finset.sum_empty]
    rw [show (fun _ : ℂ ↦ (0 : ℂ)) = (0 : ℂ → ℂ) from rfl]
    exact h0
  | insert i₀ s hi₀ ih =>
    have hf₀ : Complex.IsExponentialType1 (c i₀ • f i₀) :=
      isExponentialType1_smul (c i₀) (hf i₀ (Finset.mem_insert_self i₀ s))
    have hfs : Complex.IsExponentialType1 (fun w ↦ ∑ i ∈ s, c i * f i w) :=
      isExponentialType1_finset_sum s c f fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsplit : (fun w ↦ ∑ i ∈ insert i₀ s, c i * f i w) =
        c i₀ • f i₀ + (fun w ↦ ∑ i ∈ s, c i * f i w) := by
      ext w; simp [Finset.sum_insert hi₀]
    rw [hsplit, hadd _ _ hf₀ hfs, hsmul (c i₀) (f i₀) (hf i₀ (Finset.mem_insert_self i₀ s)),
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]
    ext w; simp [Finset.sum_insert hi₀]

/-- **General supershift limit theorem via continuous operators on $A_1$**: if for each `x : α`,
`U x` is a continuous linear operator on $A_1$ mapping every real-frequency plane wave
`w ↦ exp(i s w)` (`s : ℝ`) to a function taking value `φ s x` at `w = 0`, then the weak-value
supershift sequence `supershiftSeq φ (fun n j ↦ Complex.superoscCoeff n j a) (fun n j ↦ 1 - 2j/n)`
converges pointwise to `φ a x` for every `a : ℝ` and `x : α`. -/
theorem tendsto_supershiftSeq_of_isContinuousOnExpType {α : Type*}
    {U : α → (ℂ → ℂ) → (ℂ → ℂ)} {φ : ℝ → α → ℂ}
    (hU : ∀ x, Complex.IsContinuousOnExpType (U x))
    (heval : ∀ (s : ℝ) (x : α),
      U x (fun w ↦ Complex.exp (Complex.I * (s : ℂ) * w)) 0 = φ s x)
    (a : ℝ) (x : α) :
    Filter.Tendsto
      (fun n ↦ supershiftSeq φ (fun n j ↦ Complex.superoscCoeff n j (a : ℂ))
        (fun n j ↦ 1 - 2 * (j : ℝ) / (n : ℝ)) n x)
      Filter.atTop (nhds (φ a x)) := by
  have htend :=
    ((hU x).tendstoInExpType (Complex.tendstoInExpType_superoscFn (a : ℂ))).tendsto_eval 0
  rw [heval a x] at htend
  refine htend.congr fun n ↦ ?_
  rw [Complex.superoscFn_def, isContinuousOnExpType_map_sum (hU x) (Finset.range (n + 1))
    (fun j ↦ Complex.superoscCoeff n j (a : ℂ))
    (fun j w ↦ Complex.exp (Complex.I * (1 - 2 * (j : ℂ) / (n : ℂ)) * w))
    (fun j _ ↦ isExponentialType1_exp_I_mul _), supershiftSeq_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hcast : (1 - 2 * (j : ℂ) / (n : ℂ)) = ((1 - 2 * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  rw [hcast, heval]

/-- **General supershift criterion via continuous operators on $A_1$**: under the hypotheses of
`tendsto_supershiftSeq_of_isContinuousOnExpType`, if `[-1, 1] ⊆ I`, `s ↦ φ s x` is continuous on
`I` for each `x : α`, and there exists `a ∈ I` with `1 < |a|`, then `φ` admits a supershift on `I`
with weak-value coefficients `Complex.superoscCoeff n j a` and sampling points `1 - 2j/n`. -/
theorem admitsSupershift_of_isContinuousOnExpType {α : Type*} {I : Set ℝ}
    {U : α → (ℂ → ℂ) → (ℂ → ℂ)} {φ : ℝ → α → ℂ} {a : ℝ}
    (hI : Set.Icc (-1 : ℝ) 1 ⊆ I) (haI : a ∈ I) (ha : 1 < |a|)
    (hcont : ∀ x, ContinuousOn (fun s ↦ φ s x) I)
    (hU : ∀ x, Complex.IsContinuousOnExpType (U x))
    (heval : ∀ (s : ℝ) (x : α),
      U x (fun w ↦ Complex.exp (Complex.I * (s : ℂ) * w)) 0 = φ s x) :
    AdmitsSupershift I φ (fun n j ↦ Complex.superoscCoeff n j (a : ℂ))
      (fun n j ↦ 1 - 2 * (j : ℝ) / (n : ℝ)) := by
  rw [admitsSupershift_iff]
  exact ⟨hI, hcont, fun _ _ hj ↦ abs_one_sub_two_mul_div_le_one hj, a, haI, ha, fun x ↦ by
    simpa only [supershiftSeq_def] using
      tendsto_supershiftSeq_of_isContinuousOnExpType hU heval a x⟩

/-- **Supershift encompasses 1D superoscillations**: for every `a : ℝ` with `1 < |a|`, the plane
wave family `φ s x = exp(i s x)` (`s, x ∈ ℝ`) admits a supershift on `Set.univ`. -/
theorem admitsSupershift_exp {a : ℝ} (ha : 1 < |a|) :
    AdmitsSupershift Set.univ
      (fun (s : ℝ) (x : ℝ) ↦ Complex.exp (Complex.I * (s : ℂ) * (x : ℂ)))
      (fun n j ↦ Complex.superoscCoeff n j (a : ℂ))
      (fun n j ↦ 1 - 2 * (j : ℝ) / (n : ℝ)) := by
  have hshift : ∀ x : ℝ, Complex.IsContinuousOnExpType
      (Complex.infOrderDiffOp (fun z : ℂ ↦ Complex.exp (Complex.I * z * (x : ℂ)))) := fun x ↦
    Complex.isContinuousOnExpType_infOrderDiffOp
      (((differentiable_const Complex.I).mul differentiable_id).mul
        (differentiable_const (x : ℂ))).cexp
  refine admitsSupershift_of_isContinuousOnExpType (Set.subset_univ _) (Set.mem_univ a) ha
    (fun x ↦ (((continuous_const.mul Complex.continuous_ofReal).mul
      continuous_const).cexp).continuousOn) hshift fun s x ↦ ?_
  have hdiff : Differentiable ℂ (fun z : ℂ ↦ Complex.exp (Complex.I * z * (x : ℂ))) :=
    (((differentiable_const Complex.I).mul differentiable_id).mul
      (differentiable_const (x : ℂ))).cexp
  have heig := congr_fun (Complex.infOrderDiffOp_exp_mul hdiff (s : ℂ)) 0
  simpa using heig

end Supershift

/-! ### Multivariate Generalized Fourier Sequences and 2D Superoscillatory Datum -/

section Multivariate

/-- A generalized Fourier sequence in `d` real variables:
$$F_n(x_1, \dots, x_d) = \sum_{j=0}^{n} c_j(n) \prod_{\ell=1}^{d} e^{i x_\ell h_{j,\ell}(n)}.$$ -/
noncomputable def generalizedFourierSeqMulti {d : ℕ} (c : ℕ → ℕ → ℂ)
    (h : ℕ → ℕ → Fin d → ℝ) (n : ℕ) (x : Fin d → ℝ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1),
    c n j * ∏ ℓ : Fin d, Complex.exp (Complex.I * (x ℓ : ℂ) * (h n j ℓ : ℂ))

/-- Definitional unfolding of `generalizedFourierSeqMulti`. -/
theorem generalizedFourierSeqMulti_def {d : ℕ} (c : ℕ → ℕ → ℂ)
    (h : ℕ → ℕ → Fin d → ℝ) (n : ℕ) (x : Fin d → ℝ) :
    generalizedFourierSeqMulti c h n x =
      ∑ j ∈ Finset.range (n + 1),
        c n j * ∏ ℓ : Fin d, Complex.exp (Complex.I * (x ℓ : ℂ) * (h n j ℓ : ℂ)) := by
  rw [generalizedFourierSeqMulti]

@[simp, grind =]
theorem generalizedFourierSeqMulti_zero {d : ℕ} (c : ℕ → ℕ → ℂ)
    (h : ℕ → ℕ → Fin d → ℝ) (x : Fin d → ℝ) :
    generalizedFourierSeqMulti c h 0 x =
      c 0 0 * ∏ ℓ : Fin d, Complex.exp (Complex.I * (x ℓ : ℂ) * (h 0 0 ℓ : ℂ)) := by
  simp [generalizedFourierSeqMulti_def]

/-- Equivalent single-exponential form of `generalizedFourierSeqMulti`. -/
theorem generalizedFourierSeqMulti_eq_sum_exp {d : ℕ} (c : ℕ → ℕ → ℂ)
    (h : ℕ → ℕ → Fin d → ℝ) (n : ℕ) (x : Fin d → ℝ) :
    generalizedFourierSeqMulti c h n x =
      ∑ j ∈ Finset.range (n + 1),
        c n j * Complex.exp (∑ ℓ : Fin d, Complex.I * (x ℓ : ℂ) * (h n j ℓ : ℂ)) := by
  rw [generalizedFourierSeqMulti_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Complex.exp_sum]

/-- A nonempty open subset `W ⊆ (Fin d → ℝ)` is a multivariate superoscillation set for
`F : ℕ → (Fin d → ℝ) → ℂ` with respect to frequency maps `g : Fin d → ℝ → ℝ` at `a : ℝ` if `F n`
converges locally uniformly on `W` to `x ↦ ∏ ℓ, exp(i x_ℓ g_ℓ(a))`. -/
def IsSuperoscillationSetMulti {d : ℕ} (F : ℕ → (Fin d → ℝ) → ℂ)
    (g : Fin d → ℝ → ℝ) (a : ℝ) (W : Set (Fin d → ℝ)) : Prop :=
  IsOpen W ∧ W.Nonempty ∧
    TendstoLocallyUniformlyOn F
      (fun x : Fin d → ℝ ↦
        ∏ ℓ : Fin d, Complex.exp (Complex.I * (x ℓ : ℂ) * (g ℓ a : ℂ)))
      Filter.atTop W

/-- Definitional unfolding of `IsSuperoscillationSetMulti`. -/
theorem isSuperoscillationSetMulti_def {d : ℕ} (F : ℕ → (Fin d → ℝ) → ℂ)
    (g : Fin d → ℝ → ℝ) (a : ℝ) (W : Set (Fin d → ℝ)) :
    IsSuperoscillationSetMulti F g a W ↔
      IsOpen W ∧ W.Nonempty ∧
        TendstoLocallyUniformlyOn F
          (fun x : Fin d → ℝ ↦
            ∏ ℓ : Fin d, Complex.exp (Complex.I * (x ℓ : ℂ) * (g ℓ a : ℂ)))
          Filter.atTop W := by
  rw [IsSuperoscillationSetMulti]

/-- A multivariate generalized Fourier sequence `generalizedFourierSeqMulti c h` in `d ≥ 2`
variables is a superoscillating sequence if `|h n j ℓ| ≤ 1` for all `j ≤ n` and `ℓ : Fin d`, and
there exist a nonempty open set `W ⊆ (Fin d → ℝ)`, a nonempty open set `U ⊆ ℝ`, continuous real
frequency maps `g : Fin d → ℝ → ℝ` on `U` satisfying `1 < |g ℓ b|` for all `b ∈ U` and `ℓ : Fin d`,
and `a ∈ U` such that `generalizedFourierSeqMulti c h` converges locally uniformly on `W` to
`x ↦ ∏ ℓ, exp(i x_ℓ g_ℓ(a))`. -/
def IsSuperoscillatingSeqMulti {d : ℕ} (c : ℕ → ℕ → ℂ) (h : ℕ → ℕ → Fin d → ℝ) : Prop :=
  2 ≤ d ∧
    (∀ n j ℓ, j ≤ n → |h n j ℓ| ≤ 1) ∧
    ∃ W : Set (Fin d → ℝ), IsOpen W ∧ W.Nonempty ∧
      ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧
        ∃ g : Fin d → ℝ → ℝ, (∀ ℓ, ContinuousOn (g ℓ) U) ∧
          (∀ b ∈ U, ∀ ℓ, 1 < |g ℓ b|) ∧
          ∃ a ∈ U, TendstoLocallyUniformlyOn (generalizedFourierSeqMulti c h)
            (fun x : Fin d → ℝ ↦
              ∏ ℓ : Fin d, Complex.exp (Complex.I * (x ℓ : ℂ) * (g ℓ a : ℂ)))
            Filter.atTop W

/-- Definitional unfolding of `IsSuperoscillatingSeqMulti`. -/
theorem isSuperoscillatingSeqMulti_def {d : ℕ} (c : ℕ → ℕ → ℂ)
    (h : ℕ → ℕ → Fin d → ℝ) :
    IsSuperoscillatingSeqMulti c h ↔
      2 ≤ d ∧
        (∀ n j ℓ, j ≤ n → |h n j ℓ| ≤ 1) ∧
        ∃ W : Set (Fin d → ℝ), IsOpen W ∧ W.Nonempty ∧
          ∃ U : Set ℝ, IsOpen U ∧ U.Nonempty ∧
            ∃ g : Fin d → ℝ → ℝ, (∀ ℓ, ContinuousOn (g ℓ) U) ∧
              (∀ b ∈ U, ∀ ℓ, 1 < |g ℓ b|) ∧
              ∃ a ∈ U, TendstoLocallyUniformlyOn (generalizedFourierSeqMulti c h)
                (fun x : Fin d → ℝ ↦
                  ∏ ℓ : Fin d, Complex.exp (Complex.I * (x ℓ : ℂ) * (g ℓ a : ℂ)))
                Filter.atTop W := by
  rw [IsSuperoscillatingSeqMulti]

/-- Characterization of `IsSuperoscillatingSeqMulti` via `IsSuperoscillationSetMulti`. -/
theorem isSuperoscillatingSeqMulti_iff {d : ℕ} (c : ℕ → ℕ → ℂ)
    (h : ℕ → ℕ → Fin d → ℝ) :
    IsSuperoscillatingSeqMulti c h ↔
      2 ≤ d ∧
        (∀ n j ℓ, j ≤ n → |h n j ℓ| ≤ 1) ∧
        ∃ W : Set (Fin d → ℝ), ∃ U : Set ℝ, IsOpen U ∧
          ∃ g : Fin d → ℝ → ℝ, (∀ ℓ, ContinuousOn (g ℓ) U) ∧
            (∀ b ∈ U, ∀ ℓ, 1 < |g ℓ b|) ∧
            ∃ a ∈ U, IsSuperoscillationSetMulti (generalizedFourierSeqMulti c h) g a W := by
  rw [isSuperoscillatingSeqMulti_def]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨W, hoW, hneW, U, hoU, _, g, hcg, hgb, a, haU, htend⟩
    exact ⟨W, U, hoU, g, hcg, hgb, a, haU, hoW, hneW, htend⟩
  · rintro ⟨W, U, hoU, g, hcg, hgb, a, haU, hoW, hneW, htend⟩
    exact ⟨W, hoW, hneW, U, hoU, ⟨a, haU⟩, g, hcg, hgb, a, haU, htend⟩

/-- **Multivariate superoscillation witness in every dimension `d ≥ 2`**: for any `a : ℝ` with
`1 < |a|`, the generalized Fourier sequence with coefficients `Complex.superoscCoeff n j a` and
diagonal equispaced frequencies `1 - 2j/n` satisfies `IsSuperoscillatingSeqMulti`. -/
theorem isSuperoscillatingSeqMulti_superoscCoeff {d : ℕ} (hd : 2 ≤ d) {a : ℝ} (ha : 1 < |a|) :
    IsSuperoscillatingSeqMulti (d := d) (fun n j ↦ Complex.superoscCoeff n j (a : ℂ))
      (fun n j _ ↦ 1 - 2 * (j : ℝ) / (n : ℝ)) := by
  rw [isSuperoscillatingSeqMulti_iff]
  refine ⟨hd, fun _ _ _ hj ↦ abs_one_sub_two_mul_div_le_one hj, Set.univ,
    {b : ℝ | 1 < |b|}, isOpen_lt continuous_const continuous_abs, fun _ ↦ id,
    fun _ ↦ continuousOn_id, fun b hb _ ↦ hb, a, ha, isOpen_univ, Set.univ_nonempty, ?_⟩
  have h1d := tendstoLocallyUniformlyOn_of_tendstoInExpType
    (Complex.tendstoInExpType_superoscFn (a : ℂ))
  have hS : Continuous (fun x : Fin d → ℝ ↦ ∑ ℓ : Fin d, x ℓ) := by fun_prop
  have hcomp := h1d.comp (t := Set.univ) (fun x : Fin d → ℝ ↦ ∑ ℓ : Fin d, x ℓ)
    (mapsTo_univ _ _) hS.continuousOn
  have hF : generalizedFourierSeqMulti (d := d) (fun n j ↦ Complex.superoscCoeff n j (a : ℂ))
      (fun n j _ ↦ 1 - 2 * (j : ℝ) / (n : ℝ)) =
      fun n (x : Fin d → ℝ) ↦ Complex.superoscFn n (a : ℂ) ((∑ ℓ : Fin d, x ℓ : ℝ) : ℂ) := by
    ext n x
    rw [generalizedFourierSeqMulti_eq_sum_exp, Complex.superoscFn_def]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    congr 2
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  have hlim : (fun x : Fin d → ℝ ↦
      ∏ ℓ : Fin d, Complex.exp (Complex.I * (x ℓ : ℂ) *
        (((fun _ : Fin d ↦ (id : ℝ → ℝ)) ℓ a : ℝ) : ℂ))) =
      fun x : Fin d → ℝ ↦
        Complex.exp (Complex.I * (a : ℂ) * ((∑ ℓ : Fin d, x ℓ : ℝ) : ℂ)) := by
    ext x
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by dsimp; ring
  rw [hF, hlim]
  exact hcomp

/-- The 2D superoscillatory initial datum
$$Y_n(x, y, a) = \sum_{j=0}^{n} C_j(n, a) e^{i g(1 - 2j/n) x} e^{i h(1 - 2j/n) y}$$
associated to frequency functions `g, h : ℂ → ℂ`, weak-value parameter `a : ℝ`, and spatial
coordinates `x, y : ℝ`. -/
noncomputable def superoscInitialDatum (g h : ℂ → ℂ) (n : ℕ) (a x y : ℝ) : ℂ :=
  ∑ j ∈ Finset.range (n + 1),
    Complex.superoscCoeff n j (a : ℂ) *
      Complex.exp (Complex.I * g ((1 - 2 * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) * (x : ℂ)) *
      Complex.exp (Complex.I * h ((1 - 2 * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) * (y : ℂ))

/-- Definitional unfolding of `superoscInitialDatum`. -/
theorem superoscInitialDatum_def (g h : ℂ → ℂ) (n : ℕ) (a x y : ℝ) :
    superoscInitialDatum g h n a x y =
      ∑ j ∈ Finset.range (n + 1),
        Complex.superoscCoeff n j (a : ℂ) *
          Complex.exp (Complex.I * g ((1 - 2 * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) * (x : ℂ)) *
          Complex.exp (Complex.I * h ((1 - 2 * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) * (y : ℂ)) := by
  rw [superoscInitialDatum]

@[simp, grind =]
theorem superoscInitialDatum_zero (g h : ℂ → ℂ) (a x y : ℝ) :
    superoscInitialDatum g h 0 a x y =
      Complex.exp (Complex.I * g 1 * (x : ℂ)) * Complex.exp (Complex.I * h 1 * (y : ℂ)) := by
  simp [superoscInitialDatum_def, Complex.superoscCoeff_def]

private lemma entireTaylorMajorant_le_two_mul_of_sphere_bound {Φ : ℂ → ℂ} {b M : ℝ}
    (hΦ : Differentiable ℂ Φ) (hb : 0 < b)
    (hsph : ∀ z ∈ Metric.sphere (0 : ℂ) (2 * b), ‖Φ z‖ ≤ M) :
    Complex.entireTaylorMajorant Φ b ≤ 2 * M := by
  have h2b : 0 < 2 * b := by positivity
  have hterm (u : ℕ) :
      ‖iteratedDeriv u Φ 0 / (u.factorial : ℂ)‖ * b ^ u ≤ M * (1 / 2 : ℝ) ^ u := by
    have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le
      u h2b hΦ.diffContOnCl hsph
    have hfac_pos : (0 : ℝ) < (u.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos u)
    rw [norm_div, Complex.norm_natCast]
    calc (‖iteratedDeriv u Φ 0‖ / (u.factorial : ℝ)) * b ^ u
        ≤ ((u.factorial : ℝ) * M / (2 * b) ^ u / (u.factorial : ℝ)) * b ^ u := by gcongr
      _ = M * (1 / 2 : ℝ) ^ u := by
          rw [mul_pow, div_pow, one_pow]
          field_simp [hfac_pos.ne', hb.ne']
  have hgeom : Summable (fun u : ℕ ↦ M * (1 / 2 : ℝ) ^ u) :=
    (summable_geometric_two).mul_left M
  rw [Complex.entireTaylorMajorant_def]
  calc ∑' u : ℕ, ‖iteratedDeriv u Φ 0 / (u.factorial : ℂ)‖ * b ^ u
      ≤ ∑' u : ℕ, M * (1 / 2 : ℝ) ^ u :=
        (Complex.summable_entireTaylorMajorant hΦ b).tsum_le_tsum hterm hgeom
    _ = 2 * M := by rw [tsum_mul_left, tsum_geometric_two]; ring

private lemma norm_infOrderDiffOp_eval_zero_le {Φ f : ℂ → ℂ} {B : ℝ}
    (hΦ : Differentiable ℂ Φ) (hB : 0 < B) (hf : Complex.HasExpTypeBound B f) :
    ‖Complex.infOrderDiffOp Φ f 0‖ ≤
      Complex.entireTaylorMajorant Φ (Real.exp 1 * B) * Complex.expTypeNorm B f := by
  let B' : ℝ := Real.exp 1 * B
  have hB' : 0 < B' := mul_pos (Real.exp_pos 1) hB
  have hfin := Complex.hasFiniteDerivTypeNorm1_of_hasExpTypeBound hB hf
  have hfinU := Complex.hasFiniteDerivTypeNorm1_infOrderDiffOp hΦ hB' hfin
  have hbU := Complex.hasExpTypeBound_of_hasFiniteDerivTypeNorm1 hB' hfinU
  calc ‖Complex.infOrderDiffOp Φ f 0‖
      ≤ Complex.expTypeNorm B' (Complex.infOrderDiffOp Φ f) := by
        simpa using Complex.norm_le_expTypeNorm_mul_exp hbU 0
    _ ≤ Complex.derivTypeNorm1 B' (Complex.infOrderDiffOp Φ f) :=
        Complex.expTypeNorm_le_derivTypeNorm1 hB' hfinU
    _ ≤ Complex.entireTaylorMajorant Φ B' * Complex.derivTypeNorm1 B' f :=
        Complex.derivTypeNorm1_infOrderDiffOp_le hΦ hB' hfin
    _ ≤ Complex.entireTaylorMajorant Φ B' * Complex.expTypeNorm B f :=
        mul_le_mul_of_nonneg_left (Complex.derivTypeNorm1_le_expTypeNorm hB hf)
          (Complex.entireTaylorMajorant_nonneg Φ hB'.le)

private lemma infOrderDiffOp_planeWave_superoscFn {g h : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hh : Differentiable ℂ h) (n : ℕ) (a x y : ℝ) :
    Complex.infOrderDiffOp
      (fun z ↦ Complex.exp (Complex.I * g z * (x : ℂ)) *
        Complex.exp (Complex.I * h z * (y : ℂ)))
      (Complex.superoscFn n (a : ℂ)) 0 = superoscInitialDatum g h n a x y := by
  let Φ : ℂ → ℂ := fun z ↦
    Complex.exp (Complex.I * g z * (x : ℂ)) * Complex.exp (Complex.I * h z * (y : ℂ))
  have hΦ : Differentiable ℂ Φ :=
    (((differentiable_const Complex.I).mul hg).mul (differentiable_const (x : ℂ))).cexp.mul
      (((differentiable_const Complex.I).mul hh).mul (differentiable_const (y : ℂ))).cexp
  have hcont := Complex.isContinuousOnExpType_infOrderDiffOp hΦ
  rw [Complex.superoscFn_def, isContinuousOnExpType_map_sum hcont (Finset.range (n + 1))
    (fun j ↦ Complex.superoscCoeff n j (a : ℂ))
    (fun j w ↦ Complex.exp (Complex.I * (1 - 2 * (j : ℂ) / (n : ℂ)) * w))
    (fun j _ ↦ isExponentialType1_exp_I_mul _), superoscInitialDatum_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have heig := congr_fun (Complex.infOrderDiffOp_exp_mul hΦ (1 - 2 * (j : ℂ) / (n : ℂ))) 0
  have hcast : (1 - 2 * (j : ℂ) / (n : ℂ)) = ((1 - 2 * (j : ℝ) / (n : ℝ) : ℝ) : ℂ) := by
    push_cast; rfl
  simp only [Φ, mul_zero, Complex.exp_zero, mul_one] at heig
  rw [heig, hcast]
  ring

/-- **Locally uniform convergence of the 2D superoscillatory initial datum**: for any entire
functions `g, h : ℂ → ℂ` and any `a : ℝ`, `Y_n(x, y, a)` converges locally uniformly on `ℝ × ℝ`
to `(x, y) ↦ exp(i g(a) x) * exp(i h(a) y)`. -/
theorem tendstoLocallyUniformlyOn_superoscInitialDatum {g h : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hh : Differentiable ℂ h) (a : ℝ) :
    TendstoLocallyUniformlyOn
      (fun n (p : ℝ × ℝ) ↦ superoscInitialDatum g h n a p.1 p.2)
      (fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * g (a : ℂ) * (p.1 : ℂ)) *
          Complex.exp (Complex.I * h (a : ℂ) * (p.2 : ℂ)))
      Filter.atTop Set.univ := by
  obtain ⟨B, hB, hgB, hfB, htend⟩ :=
    (Complex.tendstoInExpType_def _ _).mp (Complex.tendstoInExpType_superoscFn (a : ℂ))
  let B' : ℝ := Real.exp 1 * B
  have hB' : 0 < B' := mul_pos (Real.exp_pos 1) hB
  have hbdd : BddAbove ((fun z : ℂ ↦ ‖g z‖ + ‖h z‖) '' Metric.sphere (0 : ℂ) (2 * B')) :=
    (isCompact_sphere (0 : ℂ) (2 * B')).bddAbove_image
      ((hg.continuous.norm).add (hh.continuous.norm)).continuousOn
  obtain ⟨K₀, hK₀⟩ := hbdd
  let K : ℝ := max K₀ 0
  have hK_nn : 0 ≤ K := le_max_right K₀ 0
  rw [Metric.tendstoLocallyUniformlyOn_iff]
  intro ε hε p₀ _
  let R : ℝ := ‖p₀‖ + 1
  have hR_nn : 0 ≤ R := by dsimp [R]; positivity
  let M : ℝ := 2 * Real.exp (K * R)
  have hM_pos : 0 < M := by dsimp [M]; positivity
  refine ⟨Metric.ball p₀ 1, nhdsWithin_le_nhds (Metric.ball_mem_nhds p₀ zero_lt_one), ?_⟩
  have hlt : ∀ᶠ n in Filter.atTop,
      Complex.expTypeNorm B
        (Complex.superoscFn n (a : ℂ) - fun w ↦ Complex.exp (Complex.I * (a : ℂ) * w)) <
      ε / M :=
    (Metric.tendsto_nhds.mp htend (ε / M) (div_pos hε hM_pos)).mono fun n hn ↦ by
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (Complex.expTypeNorm_nonneg B _)] at hn
  refine hlt.mono fun n hn p hp ↦ ?_
  have hp_norm : ‖p‖ ≤ R := by
    have hdist : ‖p - p₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hp
    have htri : ‖p‖ ≤ ‖p - p₀‖ + ‖p₀‖ := by
      simpa only [sub_add_cancel] using norm_add_le (p - p₀) p₀
    dsimp [R]; linarith
  have hxR : |p.1| ≤ R := (Real.norm_eq_abs p.1 ▸ norm_fst_le p).trans hp_norm
  have hyR : |p.2| ≤ R := (Real.norm_eq_abs p.2 ▸ norm_snd_le p).trans hp_norm
  let Φ : ℂ → ℂ := fun z ↦
    Complex.exp (Complex.I * g z * (p.1 : ℂ)) * Complex.exp (Complex.I * h z * (p.2 : ℂ))
  have hΦ : Differentiable ℂ Φ :=
    (((differentiable_const Complex.I).mul hg).mul (differentiable_const (p.1 : ℂ))).cexp.mul
      (((differentiable_const Complex.I).mul hh).mul (differentiable_const (p.2 : ℂ))).cexp
  have hsph : ∀ z ∈ Metric.sphere (0 : ℂ) (2 * B'), ‖Φ z‖ ≤ Real.exp (K * R) := fun z hz ↦ by
    have hgz_hz : ‖g z‖ + ‖h z‖ ≤ K := (hK₀ ⟨z, hz, rfl⟩).trans (le_max_left K₀ 0)
    dsimp [Φ]
    rw [← Complex.exp_add, Complex.norm_exp, Real.exp_le_exp]
    calc (Complex.I * g z * (p.1 : ℂ) + Complex.I * h z * (p.2 : ℂ)).re
        ≤ ‖Complex.I * g z * (p.1 : ℂ) + Complex.I * h z * (p.2 : ℂ)‖ := Complex.re_le_norm _
      _ ≤ ‖Complex.I * g z * (p.1 : ℂ)‖ + ‖Complex.I * h z * (p.2 : ℂ)‖ := norm_add_le _ _
      _ = ‖g z‖ * |p.1| + ‖h z‖ * |p.2| := by simp [Complex.norm_I]
      _ ≤ ‖g z‖ * R + ‖h z‖ * R := by gcongr
      _ = (‖g z‖ + ‖h z‖) * R := (add_mul _ _ _).symm
      _ ≤ K * R := mul_le_mul_of_nonneg_right hgz_hz hR_nn
  have hmaj : Complex.entireTaylorMajorant Φ B' ≤ M :=
    entireTaylorMajorant_le_two_mul_of_sphere_bound hΦ hB' hsph
  have hcont := Complex.isContinuousOnExpType_infOrderDiffOp hΦ
  have hsub_eval : superoscInitialDatum g h n a p.1 p.2 - Φ (a : ℂ) =
      Complex.infOrderDiffOp Φ
        (Complex.superoscFn n (a : ℂ) - fun w ↦ Complex.exp (Complex.I * (a : ℂ) * w)) 0 := by
    rw [hcont.map_sub ((hfB n).isExponentialType1 hB) (hgB.isExponentialType1 hB), Pi.sub_apply,
      infOrderDiffOp_planeWave_superoscFn hg hh n a p.1 p.2]
    have heig := congr_fun (Complex.infOrderDiffOp_exp_mul hΦ (a : ℂ)) 0
    simp only [mul_zero, Complex.exp_zero, mul_one] at heig
    rw [heig]
  calc dist (Φ (a : ℂ)) (superoscInitialDatum g h n a p.1 p.2)
      = ‖superoscInitialDatum g h n a p.1 p.2 - Φ (a : ℂ)‖ := by rw [dist_comm, dist_eq_norm]
    _ = ‖Complex.infOrderDiffOp Φ
          (Complex.superoscFn n (a : ℂ) - fun w ↦ Complex.exp (Complex.I * (a : ℂ) * w)) 0‖ := by
        rw [hsub_eval]
    _ ≤ Complex.entireTaylorMajorant Φ B' *
          Complex.expTypeNorm B
            (Complex.superoscFn n (a : ℂ) - fun w ↦ Complex.exp (Complex.I * (a : ℂ) * w)) :=
        norm_infOrderDiffOp_eval_zero_le hΦ hB ((hfB n).sub hgB)
    _ ≤ M * Complex.expTypeNorm B
          (Complex.superoscFn n (a : ℂ) - fun w ↦ Complex.exp (Complex.I * (a : ℂ) * w)) :=
        mul_le_mul_of_nonneg_right hmaj (Complex.expTypeNorm_nonneg B _)
    _ < M * (ε / M) := mul_lt_mul_of_pos_left hn hM_pos
    _ = ε := mul_div_cancel₀ ε hM_pos.ne'

/-- **Uniform convergence of `Y_n(x, y, a)` on compact subsets of `ℝ × ℝ`**: for any entire
functions `g, h : ℂ → ℂ`, any `a : ℝ`, and any compact set `K ⊆ ℝ × ℝ`, `Y_n(x, y, a)` converges
uniformly on `K` to `(x, y) ↦ exp(i g(a) x) * exp(i h(a) y)`. -/
theorem tendstoUniformlyOn_superoscInitialDatum_of_isCompact {g h : ℂ → ℂ}
    (hg : Differentiable ℂ g) (hh : Differentiable ℂ h) (a : ℝ) {K : Set (ℝ × ℝ)}
    (hK : IsCompact K) :
    TendstoUniformlyOn
      (fun n (p : ℝ × ℝ) ↦ superoscInitialDatum g h n a p.1 p.2)
      (fun p : ℝ × ℝ ↦
        Complex.exp (Complex.I * g (a : ℂ) * (p.1 : ℂ)) *
          Complex.exp (Complex.I * h (a : ℂ) * (p.2 : ℂ)))
      Filter.atTop K :=
  (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hK).mp
    ((tendstoLocallyUniformlyOn_superoscInitialDatum hg hh a).mono (Set.subset_univ K))

/-- **Pointwise convergence of the 2D superoscillatory initial datum**: for any entire functions
`g, h : ℂ → ℂ` and any `a, x, y : ℝ`,
$$\lim_{n \to \infty} Y_n(x, y, a) = e^{i g(a) x} e^{i h(a) y}.$$ -/
theorem tendsto_superoscInitialDatum {g h : ℂ → ℂ} (hg : Differentiable ℂ g)
    (hh : Differentiable ℂ h) (a x y : ℝ) :
    Filter.Tendsto (fun n ↦ superoscInitialDatum g h n a x y) Filter.atTop
      (nhds (Complex.exp (Complex.I * g (a : ℂ) * (x : ℂ)) *
        Complex.exp (Complex.I * h (a : ℂ) * (y : ℂ)))) :=
  (tendstoLocallyUniformlyOn_superoscInitialDatum hg hh a).tendsto_at (Set.mem_univ (x, y))

end Multivariate

/-! ### The Complex Algebra $A_1$, Power-Series Characterization, and Gamma Estimate -/

section ExponentialTypeAndGamma

private lemma isExponentialType1_one : Complex.IsExponentialType1 (1 : ℂ → ℂ) := by
  have h1 : (1 : ℂ → ℂ) = fun w ↦ Complex.exp ((0 : ℂ) * w) := by ext w; simp
  rw [h1]
  exact (Complex.hasExpTypeBound_exp_mul (B := 1) (by simp)).isExponentialType1 zero_lt_one

private lemma isExponentialType1_mul {f g : ℂ → ℂ} (hf : Complex.IsExponentialType1 f)
    (hg : Complex.IsExponentialType1 g) : Complex.IsExponentialType1 (f * g) := by
  obtain ⟨B₁, hB₁, hfB⟩ := (Complex.isExponentialType1_iff_exists_hasExpTypeBound f).mp hf
  obtain ⟨B₂, hB₂, hgB⟩ := (Complex.isExponentialType1_iff_exists_hasExpTypeBound g).mp hg
  exact (hfB.mul hgB).isExponentialType1 (add_pos hB₁ hB₂)

/-- The complex algebra $A_1 \subseteq (\mathbb{C} \to \mathbb{C})$ of entire functions of
exponential type (`Complex.IsExponentialType1`). -/
noncomputable def expTypeSubalgebra : Subalgebra ℂ (ℂ → ℂ) where
  carrier := {f : ℂ → ℂ | Complex.IsExponentialType1 f}
  mul_mem' hf hg := isExponentialType1_mul hf hg
  add_mem' hf hg := isExponentialType1_add hf hg
  algebraMap_mem' c := by
    have hc : algebraMap ℂ (ℂ → ℂ) c = c • (1 : ℂ → ℂ) := by ext w; simp
    rw [hc]
    exact isExponentialType1_smul c isExponentialType1_one

/-- Definitional carrier of `expTypeSubalgebra`. -/
theorem expTypeSubalgebra_def :
    (expTypeSubalgebra : Set (ℂ → ℂ)) = {f : ℂ → ℂ | Complex.IsExponentialType1 f} := by
  rw [expTypeSubalgebra]; rfl

@[simp, grind =]
theorem mem_expTypeSubalgebra_iff {f : ℂ → ℂ} :
    f ∈ expTypeSubalgebra ↔ Complex.IsExponentialType1 f := by
  rw [← SetLike.mem_coe, expTypeSubalgebra_def]; rfl

/-- Weighted supremum-norm characterization of membership in `expTypeSubalgebra`:
`f ∈ expTypeSubalgebra` if and only if `f` belongs to $A_{1,B}$ (`Complex.HasExpTypeBound B f`)
for some `B > 0`. -/
theorem mem_expTypeSubalgebra_iff_exists_hasExpTypeBound (f : ℂ → ℂ) :
    f ∈ expTypeSubalgebra ↔ ∃ B > 0, Complex.HasExpTypeBound B f :=
  Complex.isExponentialType1_iff_exists_hasExpTypeBound f

/-- **Power-series characterization of $A_1$ (Gamma form)**: a function `f : ℂ → ℂ` represented
everywhere on `ℂ` by the power series `∑ j, c j * z ^ j` belongs to $A_1$
(`Complex.IsExponentialType1 f`) if and only if there exist `C > 0` and `b > 0` such that
`‖c j‖ ≤ C * b ^ j / Γ(j + 1)` for all `j : ℕ`. -/
theorem mem_A1_iff_taylorCoeff_bound {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hc : ∀ z : ℂ, HasSum (fun j : ℕ ↦ c j * z ^ j) (f z)) :
    Complex.IsExponentialType1 f ↔
      ∃ C > 0, ∃ b > 0, ∀ j : ℕ, ‖c j‖ ≤ C * b ^ j / Real.Gamma ((j : ℝ) + 1) :=
  Complex.isExponentialType1_iff_exists_powerSeries_bound hc

/-- **Power-series characterization of $A_1$ (factorial form)**: a function `f : ℂ → ℂ`
represented everywhere on `ℂ` by the power series `∑ j, c j * z ^ j` belongs to $A_1$
(`Complex.IsExponentialType1 f`) if and only if there exist `C > 0` and `b > 0` such that
`‖c j‖ ≤ C * b ^ j / j!` for all `j : ℕ`. -/
theorem mem_A1_iff_taylorCoeff_factorial_bound {f : ℂ → ℂ} {c : ℕ → ℂ}
    (hc : ∀ z : ℂ, HasSum (fun j : ℕ ↦ c j * z ^ j) (f z)) :
    Complex.IsExponentialType1 f ↔
      ∃ C > 0, ∃ b > 0, ∀ j : ℕ, ‖c j‖ ≤ C * b ^ j / (j.factorial : ℝ) := by
  rw [mem_A1_iff_taylorCoeff_bound hc]
  simp_rw [Real.Gamma_nat_eq_factorial]

/-- **Scaled Gamma Hölder estimate**: for every `q ≥ 1` and `n : ℕ`,
$$\Gamma\left(\frac{n}{q} + 1\right) \leq (n!)^{1/q}.$$ -/
theorem gamma_div_add_one_le_factorial_rpow {q : ℝ} (hq : 1 ≤ q) (n : ℕ) :
    Real.Gamma ((n : ℝ) / q + 1) ≤ (n.factorial : ℝ) ^ (1 / q) :=
  Real.Gamma_natCast_div_add_one_le n hq

end ExponentialTypeAndGamma

end Papers.arxiv_2404_17828
