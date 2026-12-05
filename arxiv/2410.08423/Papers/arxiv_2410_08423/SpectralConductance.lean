module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Youngwoo Kwon, Qian Qin, Guanyang Wang,
   Yuchen Wei, "A phase transition in sampling from Restricted Boltzmann Machines",
   arXiv:2410.08423, https://arxiv.org/abs/2410.08423, DOI: https://doi.org/10.1214/25-aap2265.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.CheegerMixing
public import Papers.arxiv_2410_08423.Defs

/-!
# Spectral Gap, Conductance, and Three-Set Isoperimetric Tools for `K_{c,n}^2`

This module formalizes the reversible Markov-chain, spectral-gap, Lawler–Sokal conductance, and
three-set isoperimetric conductance tools for `gibbsKernel c n` (`K_{c,n}`) and
`gibbsStationary c n` (`π_{c,n}`) on `OmegaState n` (`Ω_n`) for arbitrary real `c` and `0 < n`,
proved under standard Lean axioms:

1. **`L^2(π_{c,n})` and `L_0^2(π_{c,n})` Operator Theory**: `l2Norm`, `MemL2Zero`,
   self-adjointness of `gibbsKernel c n`, invariance of `MemL2Zero`, positive semidefiniteness of
   `gibbsKernel c n ^ 2`, and `spectralGapSq c n` (`G(K_{c,n}^2) ∈ [0, 1]`), bridged to
   `(gibbsKernel c n ^ 2).spectralGap (gibbsStationary c n)`.
2. **`L^2`-to-Total-Variation Mixing Bound**: `densityRatio c n μ` (`dμ / dπ_{c,n}`),
   `probTvDist_comp_gibbsKernel_pow_le`, and point-mass `probTvDist_gibbsKernel_pow_le`.
3. **Lawler–Sokal Conductance `Φ(K_{c,n}^2)` and Cheeger's Inequality**: `conductanceSq c n`,
   comparison with `(gibbsKernel c n ^ 2).bottleneckRatio (gibbsStationary c n)`, and
   `cheeger_gibbsKernel_sq` (`Φ(K_{c,n}^2)^2 / 8 ≤ G(K_{c,n}^2) ≤ Φ(K_{c,n}^2)`).
4. **Close Coupling and Three-Set Isoperimetry to Conductance**: `IsThreePartition` and
   `conductanceSq_ge_of_close_coupling_and_isoperimetry`.

## Main declarations

- `Papers.arxiv_2410_08423.l2Norm`, `MemL2Zero`, `stationaryInner_markovStepOp_gibbsKernel`,
  `stationaryInner_gibbsKernel_sq_eq_self`, `stationaryInner_gibbsKernel_sq_nonneg`,
  `spectralGapSq`, `spectralGapSq_eq_kernel_spectralGap`, `spectralGapSq_mem_Icc`
- `Papers.arxiv_2410_08423.densityRatio`, `probTvDist_comp_gibbsKernel_pow_le`,
  `probTvDist_gibbsKernel_pow_le`
- `Papers.arxiv_2410_08423.conductanceSq`, `bottleneckRatio_gibbsKernel_sq_le_conductanceSq`,
  `conductanceSq_le_two_mul_bottleneckRatio_gibbsKernel_sq`, `cheeger_gibbsKernel_sq`
- `Papers.arxiv_2410_08423.IsThreePartition`,
  `conductanceSq_ge_of_close_coupling_and_isoperimetry`

## Source correspondence

- `RBMv0.tex` (`arXiv:2410.08423`, Section 5.2.1
  `\label{sssec:tools}`, lines 672–736):
  - `L^2(π_{c,n})`, `L_0^2(π_{c,n})`, self-adjointness of `K_{c,n}`, positive semidefiniteness of
    `K_{c,n}^2`, and `G(K_{c,n}^2) ∈ [0, 1]` (lines 677–690): `l2Norm`, `MemL2Zero`,
    `stationaryInner_markovStepOp_gibbsKernel`, `MemL2Zero.markovStepOp_gibbsKernel`,
    `stationaryInner_gibbsKernel_sq_eq_self`, `stationaryInner_gibbsKernel_sq_nonneg`,
    `spectralGapSq`, `spectralGapSq_eq_kernel_spectralGap`, `spectralGapSq_mem_Icc`.
  - `\label{lem:critical-bound}` (lines 691–698, 900–911): `densityRatio`,
    `comp_gibbsKernel_pow_real_apply`, `probTvDist_comp_gibbsKernel_pow_le`,
    `sq_l2Norm_densityRatio_dirac_sub_one`, `probTvDist_gibbsKernel_pow_le`.
  - `Φ(K_{c,n}^2)` and `\label{lem:cheeger}` (lines 701–709): `conductanceSq`,
    `bottleneckRatio_gibbsKernel_sq_le_conductanceSq`,
    `conductanceSq_le_two_mul_bottleneckRatio_gibbsKernel_sq`, `cheeger_gibbsKernel_sq`.
  - `\label{lem:iso-conductance}` (lines 718–733): `IsThreePartition`,
    `conductanceSq_ge_of_close_coupling_and_isoperimetry`.

## Formalization notes

All definitions and statements hold verbatim as printed in `RBMv0.tex`.
-/

public section

namespace Papers.arxiv_2410_08423

open Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal ProbabilityTheory

/-! ### 1. `L^2(π_{c,n})`, `L_0^2(π_{c,n})`, self-adjointness, and spectral gap `G(K_{c,n}^2)` -/

private lemma isBoundedMeasurable_omegaState {n : ℕ} (f : OmegaState n → ℝ) :
    IsBoundedMeasurable f :=
  ⟨measurable_of_finite f, Finset.univ.sup' Finset.univ_nonempty fun y ↦ |f y|,
    fun y ↦ Finset.le_sup' (fun z : OmegaState n ↦ |f z|) (Finset.mem_univ y)⟩

/-- Stationary `L^2(π_{c,n})` norm `‖f‖ = √⟨f, f⟩_{π_{c,n}}` on `OmegaState n`. -/
noncomputable def l2Norm (c : ℝ) (n : ℕ) (f : OmegaState n → ℝ) : ℝ :=
  Real.sqrt (Kernel.stationaryInner (gibbsStationary c n) f f)

lemma l2Norm_def (c : ℝ) (n : ℕ) (f : OmegaState n → ℝ) :
    l2Norm c n f = Real.sqrt (Kernel.stationaryInner (gibbsStationary c n) f f) := (rfl)

@[simp, grind =]
lemma l2Norm_zero (c : ℝ) (n : ℕ) : l2Norm c n 0 = 0 := by simp [l2Norm_def]

lemma l2Norm_nonneg (c : ℝ) (n : ℕ) (f : OmegaState n → ℝ) : 0 ≤ l2Norm c n f :=
  Real.sqrt_nonneg _

lemma sq_l2Norm (c : ℝ) (n : ℕ) (f : OmegaState n → ℝ) :
    l2Norm c n f ^ 2 = Kernel.stationaryInner (gibbsStationary c n) f f :=
  Real.sq_sqrt (Kernel.stationaryInner_self_nonneg (gibbsStationary c n) f)

/-- For `0 < n`, `⟨f, f⟩_{π_{c,n}} = 0` if and only if `f = 0`. -/
theorem stationaryInner_self_eq_zero_iff {n : ℕ} (hn : 0 < n) (c : ℝ) {f : OmegaState n → ℝ} :
    Kernel.stationaryInner (gibbsStationary c n) f f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl; simp⟩
  rw [Kernel.stationaryInner_self_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦
    mul_nonneg measureReal_nonneg (sq_nonneg _)] at h
  ext x; rcases mul_eq_zero.mp (h x (Finset.mem_univ x)) with hπ | hfx
  · exact absurd hπ (gibbsStationary_real_singleton_pos hn c x).ne'
  · exact sq_eq_zero_iff.mp hfx

/-- For `0 < n`, `0 < ⟨f, f⟩_{π_{c,n}}` if and only if `f ≠ 0`. -/
theorem stationaryInner_self_pos_iff {n : ℕ} (hn : 0 < n) (c : ℝ) {f : OmegaState n → ℝ} :
    0 < Kernel.stationaryInner (gibbsStationary c n) f f ↔ f ≠ 0 := by
  rw [lt_iff_le_and_ne, and_iff_right (Kernel.stationaryInner_self_nonneg _ f), ne_comm,
    Ne, stationaryInner_self_eq_zero_iff hn c]

/-- For `0 < n`, `l2Norm c n f = 0` if and only if `f = 0`. -/
theorem l2Norm_eq_zero_iff {n : ℕ} (hn : 0 < n) (c : ℝ) {f : OmegaState n → ℝ} :
    l2Norm c n f = 0 ↔ f = 0 := by
  rw [l2Norm_def, Real.sqrt_eq_zero (Kernel.stationaryInner_self_nonneg _ f),
    stationaryInner_self_eq_zero_iff hn c]

/-- Membership predicate `f ∈ L_0^2(π_{c,n})`, defined by `⟨f, 1⟩_{π_{c,n}} = 0`. -/
def MemL2Zero (c : ℝ) (n : ℕ) (f : OmegaState n → ℝ) : Prop :=
  Kernel.stationaryInner (gibbsStationary c n) f (fun _ ↦ 1) = 0

@[simp, grind =]
lemma memL2Zero_iff (c : ℝ) (n : ℕ) (f : OmegaState n → ℝ) :
    MemL2Zero c n f ↔ Kernel.stationaryInner (gibbsStationary c n) f (fun _ ↦ 1) = 0 := Iff.rfl

/-- `MemL2Zero c n f` holds if and only if `f` has zero `π_{c,n}`-expectation. -/
lemma memL2Zero_iff_stationaryMean_eq_zero (c : ℝ) (n : ℕ) (f : OmegaState n → ℝ) :
    MemL2Zero c n f ↔ Kernel.stationaryMean (gibbsStationary c n) f = 0 := by
  simp [memL2Zero_iff, Kernel.stationaryInner_def, Kernel.stationaryMean_def]

/-- On `L_0^2(π_{c,n})`, the stationary variance coincides with `⟨f, f⟩_{π_{c,n}}`. -/
lemma MemL2Zero.stationaryVar_eq_stationaryInner {c : ℝ} {n : ℕ} {f : OmegaState n → ℝ}
    (hf : MemL2Zero c n f) :
    Kernel.stationaryVar (gibbsStationary c n) f =
      Kernel.stationaryInner (gibbsStationary c n) f f := by
  rw [Kernel.stationaryVar_eq_sub_sq_mean,
    (memL2Zero_iff_stationaryMean_eq_zero c n f).mp hf, sq, mul_zero, sub_zero]

/-- Self-adjointness of `markovStepOp (gibbsKernel c n)` with respect to `⟨·, ·⟩_{π_{c,n}}`. -/
theorem stationaryInner_markovStepOp_gibbsKernel (c : ℝ) (n : ℕ) (f g : OmegaState n → ℝ) :
    Kernel.stationaryInner (gibbsStationary c n) f (markovStepOp (gibbsKernel c n) g) =
      Kernel.stationaryInner (gibbsStationary c n) (markovStepOp (gibbsKernel c n) f) g :=
  ((gibbsKernel_isReversible c n).stationaryInner_markovStepOp f g).symm

/-- `markovStepOp (gibbsKernel c n)` maps `L_0^2(π_{c,n})` into `L_0^2(π_{c,n})`. -/
theorem MemL2Zero.markovStepOp_gibbsKernel {c : ℝ} {n : ℕ} {f : OmegaState n → ℝ}
    (hf : MemL2Zero c n f) : MemL2Zero c n (markovStepOp (gibbsKernel c n) f) := by
  rw [memL2Zero_iff_stationaryMean_eq_zero,
    (gibbsKernel_invariant c n).stationaryMean_markovStepOp]
  exact (memL2Zero_iff_stationaryMean_eq_zero c n f).mp hf

/-- Every iterate `(markovStepOp (gibbsKernel c n))^[t]` preserves `L_0^2(π_{c,n})`. -/
theorem MemL2Zero.iterate_markovStepOp_gibbsKernel {c : ℝ} {n : ℕ} {f : OmegaState n → ℝ}
    (hf : MemL2Zero c n f) (t : ℕ) :
    MemL2Zero c n ((markovStepOp (gibbsKernel c n))^[t] f) := by
  induction t with
  | zero => exact hf
  | succ _ ih => rw [Function.iterate_succ_apply']; exact ih.markovStepOp_gibbsKernel

/-- Action of `gibbsKernel c n ^ t` equals `(markovStepOp (gibbsKernel c n))^[t]`. -/
theorem markovStepOp_gibbsKernel_pow (c : ℝ) (n t : ℕ) (f : OmegaState n → ℝ) :
    markovStepOp (gibbsKernel c n ^ t) f = (markovStepOp (gibbsKernel c n))^[t] f := by
  ext x; rw [markovStepOp_apply,
    ← markovStepOp_iterate_eq_integral_pow (gibbsKernel c n) t (isBoundedMeasurable_omegaState f)]

/-- Action of `gibbsKernel c n ^ 2` equals composing `markovStepOp (gibbsKernel c n)` twice. -/
theorem markovStepOp_gibbsKernel_sq (c : ℝ) (n : ℕ) (f : OmegaState n → ℝ) :
    markovStepOp (gibbsKernel c n ^ 2) f =
      markovStepOp (gibbsKernel c n) (markovStepOp (gibbsKernel c n) f) :=
  markovStepOp_gibbsKernel_pow c n 2 f

/-- Quadratic-form identity `⟨f, K_{c,n}^2 f⟩_{π_{c,n}} = ⟨K_{c,n} f, K_{c,n} f⟩_{π_{c,n}}`. -/
theorem stationaryInner_gibbsKernel_sq_eq_self (c : ℝ) (n : ℕ) (f : OmegaState n → ℝ) :
    Kernel.stationaryInner (gibbsStationary c n) f (markovStepOp (gibbsKernel c n ^ 2) f) =
      Kernel.stationaryInner (gibbsStationary c n)
        (markovStepOp (gibbsKernel c n) f) (markovStepOp (gibbsKernel c n) f) := by
  rw [markovStepOp_gibbsKernel_sq, stationaryInner_markovStepOp_gibbsKernel]

/-- Positive semidefiniteness of `gibbsKernel c n ^ 2` on `L^2(π_{c,n})`. -/
theorem stationaryInner_gibbsKernel_sq_nonneg (c : ℝ) (n : ℕ) (f : OmegaState n → ℝ) :
    0 ≤ Kernel.stationaryInner (gibbsStationary c n) f
      (markovStepOp (gibbsKernel c n ^ 2) f) := by
  rw [stationaryInner_gibbsKernel_sq_eq_self]
  exact Kernel.stationaryInner_self_nonneg (gibbsStationary c n) _

/-- Detailed balance (`IsReversible`) of `gibbsKernel c n ^ t` under `gibbsStationary c n`. -/
theorem gibbsKernel_pow_isReversible (c : ℝ) (n t : ℕ) :
    (gibbsKernel c n ^ t).IsReversible (gibbsStationary c n) := by
  classical
  have hiter_sa : ∀ (k : ℕ) (f g : OmegaState n → ℝ),
      Kernel.stationaryInner (gibbsStationary c n) f ((markovStepOp (gibbsKernel c n))^[k] g) =
        Kernel.stationaryInner (gibbsStationary c n)
          ((markovStepOp (gibbsKernel c n))^[k] f) g := by
    intro k; induction k with
    | zero => intro _ _; rfl
    | succ _ ih =>
      intro f g; rw [Function.iterate_succ_apply', stationaryInner_markovStepOp_gibbsKernel, ih,
        ← Function.iterate_succ_apply]
  have hind : ∀ x y : OmegaState n,
      Kernel.stationaryInner (gibbsStationary c n) (({x} : Set (OmegaState n)).indicator 1)
          ((markovStepOp (gibbsKernel c n))^[t] (({y} : Set (OmegaState n)).indicator 1)) =
        (gibbsStationary c n).real {x} * ((gibbsKernel c n ^ t) x).real {y} := fun x y ↦ by
    rw [← markovStepOp_gibbsKernel_pow, Kernel.stationaryInner_def,
      Finset.sum_eq_single x (fun z _ hzx ↦ by simp [hzx])
        (fun hx ↦ False.elim (hx (Finset.mem_univ x)))]
    simp only [Set.mem_singleton_iff, Set.indicator_of_mem, Pi.one_apply, mul_one]
    rw [Kernel.markovStepOp_eq_sum,
      Finset.sum_eq_single y (fun z _ hzy ↦ by simp [hzy])
        (fun hy ↦ False.elim (hy (Finset.mem_univ y)))]; simp
  rw [Kernel.isReversible_iff_singleton]; intro x y
  have hreal : (gibbsStationary c n).real {x} * ((gibbsKernel c n ^ t) x).real {y} =
      (gibbsStationary c n).real {y} * ((gibbsKernel c n ^ t) y).real {x} := by
    rw [← hind x y, hiter_sa, Kernel.stationaryInner_comm, hind y x]
  rw [← ENNReal.toReal_eq_toReal_iff'
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
    (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))]
  simpa [Measure.real, ENNReal.toReal_mul] using hreal

/-- Stationarity (`Invariant`) of `gibbsStationary c n` under `gibbsKernel c n ^ t`. -/
theorem gibbsKernel_pow_invariant (c : ℝ) (n t : ℕ) :
    (gibbsKernel c n ^ t).Invariant (gibbsStationary c n) :=
  (gibbsKernel_pow_isReversible c n t).invariant

/-- Variational spectral gap
`G(K_{c,n}^2) = 1 - sup_{f ∈ L_0^2(π_{c,n}), f ≠ 0} ⟨f, K_{c,n}^2 f⟩ / ‖f‖^2`. -/
noncomputable def spectralGapSq (c : ℝ) (n : ℕ) : ℝ :=
  1 - sSup {r : ℝ | ∃ f : OmegaState n → ℝ, MemL2Zero c n f ∧ f ≠ 0 ∧
    r = Kernel.stationaryInner (gibbsStationary c n) f
          (markovStepOp (gibbsKernel c n ^ 2) f) /
        Kernel.stationaryInner (gibbsStationary c n) f f}

lemma spectralGapSq_def (c : ℝ) (n : ℕ) :
    spectralGapSq c n =
      1 - sSup {r : ℝ | ∃ f : OmegaState n → ℝ, MemL2Zero c n f ∧ f ≠ 0 ∧
        r = Kernel.stationaryInner (gibbsStationary c n) f
              (markovStepOp (gibbsKernel c n ^ 2) f) /
            Kernel.stationaryInner (gibbsStationary c n) f f} := (rfl)

/-- For `0 < n`, there exists `A ⊆ OmegaState n` with `0 < π_{c,n}(A) ≤ 1 / 2`. -/
theorem nonempty_half_cut_gibbsStationary {n : ℕ} (hn : 0 < n) (c : ℝ) :
    {A : Set (OmegaState n) |
      0 < (gibbsStationary c n).real A ∧ (gibbsStationary c n).real A ≤ 1 / 2}.Nonempty := by
  classical
  let x₀ : OmegaState n := ofFinGrid n 0
  let x₁ : OmegaState n := ofFinGrid n ⟨1, Nat.succ_lt_succ hn⟩
  have hne : x₀ ≠ x₁ := fun h ↦ by have := Fin.ext_iff.mp (ofFinGrid_injective hn h); simp at this
  have hx₀ := gibbsStationary_real_singleton_pos hn c x₀
  have hx₁ := gibbsStationary_real_singleton_pos hn c x₁
  by_cases hle : (gibbsStationary c n).real {x₀} ≤ 1 / 2
  · exact ⟨{x₀}, hx₀, hle⟩
  · have hsum : ∑ z ∈ ({x₀, x₁} : Finset (OmegaState n)), (gibbsStationary c n).real {z} ≤
        ∑ z : OmegaState n, (gibbsStationary c n).real {z} :=
      Finset.sum_le_univ_sum_of_nonneg fun _ ↦ measureReal_nonneg
    rw [Finset.sum_pair hne, MeasureTheory.sum_measureReal_singleton, Finset.coe_univ,
      probReal_univ] at hsum
    exact ⟨{x₁}, hx₁, by linarith⟩

/-- For `0 < n`, there exists a nontrivial cut `A ⊆ OmegaState n` with `0 < π_{c,n}(A) < 1`. -/
theorem nonempty_cut_gibbsStationary {n : ℕ} (hn : 0 < n) (c : ℝ) :
    {A : Set (OmegaState n) |
      0 < (gibbsStationary c n).real A ∧ (gibbsStationary c n).real A < 1}.Nonempty := by
  obtain ⟨A, hA₀, hA₁⟩ := nonempty_half_cut_gibbsStationary hn c; exact ⟨A, hA₀, by linarith⟩

/-- For `0 < n`, `{f ∈ L_0^2(π_{c,n}) : f ≠ 0}` is nonempty. -/
theorem nonempty_memL2Zero_ne_zero {n : ℕ} (hn : 0 < n) (c : ℝ) :
    {f : OmegaState n → ℝ | MemL2Zero c n f ∧ f ≠ 0}.Nonempty := by
  obtain ⟨g, hg_pos⟩ :=
    (Kernel.exists_stationaryVar_pos_iff_nonempty_cut (gibbsStationary c n)).mpr
      (nonempty_half_cut_gibbsStationary hn c)
  obtain ⟨hf_mean, hvar_eq, -, -⟩ :=
    (gibbsKernel_invariant c n).center_stationaryVar_and_energy g
  refine ⟨fun x ↦ g x - Kernel.stationaryMean (gibbsStationary c n) g,
    (memL2Zero_iff_stationaryMean_eq_zero c n _).mpr hf_mean,
    (stationaryInner_self_pos_iff hn c).mp (hvar_eq ▸ hg_pos)⟩

private lemma bddAbove_rayleighQuotientSq {n : ℕ} (hn : 0 < n) (c : ℝ) :
    BddAbove {r : ℝ | ∃ f : OmegaState n → ℝ, MemL2Zero c n f ∧ f ≠ 0 ∧
      r = Kernel.stationaryInner (gibbsStationary c n) f
            (markovStepOp (gibbsKernel c n ^ 2) f) /
          Kernel.stationaryInner (gibbsStationary c n) f f} := by
  refine ⟨1, ?_⟩; rintro _ ⟨f, -, hf_ne, rfl⟩
  rw [div_le_one ((stationaryInner_self_pos_iff hn c).mpr hf_ne),
    stationaryInner_gibbsKernel_sq_eq_self]
  exact (gibbsKernel_invariant c n).stationaryInner_markovStepOp_self_le f

/-- Rayleigh inequality `⟨f, K_{c,n}^2 f⟩_{π_{c,n}} ≤ (1 - G(K_{c,n}^2)) ⟨f, f⟩_{π_{c,n}}` on
`L_0^2(π_{c,n})` when `0 < n`. -/
theorem stationaryInner_gibbsKernel_sq_le_one_sub_spectralGapSq {n : ℕ} (hn : 0 < n) (c : ℝ)
    {f : OmegaState n → ℝ} (hf : MemL2Zero c n f) :
    Kernel.stationaryInner (gibbsStationary c n) f (markovStepOp (gibbsKernel c n ^ 2) f) ≤
      (1 - spectralGapSq c n) * Kernel.stationaryInner (gibbsStationary c n) f f := by
  by_cases hf0 : f = 0
  · subst hf0; simp
  · refine (div_le_iff₀ ((stationaryInner_self_pos_iff hn c).mpr hf0)).mp ?_
    rw [spectralGapSq_def, sub_sub_cancel]
    exact le_csSup (bddAbove_rayleighQuotientSq hn c) ⟨f, hf, hf0, rfl⟩

/-- For `0 < n`, `spectralGapSq c n` equals
`(gibbsKernel c n ^ 2).spectralGap (gibbsStationary c n)`. -/
theorem spectralGapSq_eq_kernel_spectralGap {n : ℕ} (hn : 0 < n) (c : ℝ) :
    spectralGapSq c n = (gibbsKernel c n ^ 2).spectralGap (gibbsStationary c n) := by
  have hK2_inv := gibbsKernel_pow_invariant c n 2
  have hex := (Kernel.exists_stationaryVar_pos_iff_nonempty_cut (gibbsStationary c n)).mpr
    (nonempty_half_cut_gibbsStationary hn c)
  apply le_antisymm
  · rw [hK2_inv.le_spectralGap_iff_isPoincareConstant hex, Kernel.isPoincareConstant_iff]
    intro g; obtain ⟨hf_mean, hvar_eq, -, hE_eq⟩ := hK2_inv.center_stationaryVar_and_energy g
    set f : OmegaState n → ℝ := fun x ↦ g x - Kernel.stationaryMean (gibbsStationary c n) g
    have hray := stationaryInner_gibbsKernel_sq_le_one_sub_spectralGapSq hn c
      ((memL2Zero_iff_stationaryMean_eq_zero c n f).mpr hf_mean)
    rw [Kernel.stationaryInner_comm (gibbsStationary c n)
      (markovStepOp (gibbsKernel c n ^ 2) f) f] at hE_eq
    rw [hvar_eq, hE_eq]; rw [sub_mul, one_mul] at hray; linarith
  · obtain ⟨f₀, hf₀_mem, hf₀_ne⟩ := nonempty_memL2Zero_ne_zero hn c
    have hsup_le : sSup {r : ℝ | ∃ f : OmegaState n → ℝ, MemL2Zero c n f ∧ f ≠ 0 ∧
        r = Kernel.stationaryInner (gibbsStationary c n) f
              (markovStepOp (gibbsKernel c n ^ 2) f) /
            Kernel.stationaryInner (gibbsStationary c n) f f} ≤
          1 - (gibbsKernel c n ^ 2).spectralGap (gibbsStationary c n) := by
      refine csSup_le ⟨_, f₀, hf₀_mem, hf₀_ne, rfl⟩ ?_
      rintro _ ⟨f, hf_mem, hf_ne, rfl⟩
      have hpoinc := hK2_inv.isPoincareConstant_spectralGap f
      rw [hf_mem.stationaryVar_eq_stationaryInner, Kernel.dirichletEnergy_def,
        Kernel.dirichletForm_def] at hpoinc
      change (gibbsKernel c n ^ 2).spectralGap (gibbsStationary c n) *
          Kernel.stationaryInner (gibbsStationary c n) f f ≤
        Kernel.stationaryInner (gibbsStationary c n)
          (f - markovStepOp (gibbsKernel c n ^ 2) f) f at hpoinc
      rw [Kernel.stationaryInner_sub_left,
        Kernel.stationaryInner_comm (gibbsStationary c n)
          (markovStepOp (gibbsKernel c n ^ 2) f) f] at hpoinc
      exact (div_le_iff₀ ((stationaryInner_self_pos_iff hn c).mpr hf_ne)).mpr (by linarith)
    rw [spectralGapSq_def]; linarith

/-- For `0 < n` and any `c : ℝ`, `spectralGapSq c n ∈ [0, 1]`. -/
theorem spectralGapSq_mem_Icc {n : ℕ} (hn : 0 < n) (c : ℝ) :
    spectralGapSq c n ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, ?_⟩
  · rw [spectralGapSq_eq_kernel_spectralGap hn c]
    exact (gibbsKernel_pow_invariant c n 2).spectralGap_nonneg
  · obtain ⟨f, hf_mem, hf_ne⟩ := nonempty_memL2Zero_ne_zero hn c
    have h0 : 0 ≤ Kernel.stationaryInner (gibbsStationary c n) f
          (markovStepOp (gibbsKernel c n ^ 2) f) /
        Kernel.stationaryInner (gibbsStationary c n) f f :=
      div_nonneg (stationaryInner_gibbsKernel_sq_nonneg c n f)
        ((stationaryInner_self_pos_iff hn c).mpr hf_ne).le
    have hsup := h0.trans (le_csSup (bddAbove_rayleighQuotientSq hn c) ⟨f, hf_mem, hf_ne, rfl⟩)
    rw [spectralGapSq_def]; linarith

/-! ### 2. Density ratio and `L^2`-to-TV spectral mixing bound -/

/-- Radon–Nikodym density ratio `(dμ / dπ_{c,n})(x) = μ({x}) / π_{c,n}({x})` on `OmegaState n`. -/
noncomputable def densityRatio (c : ℝ) (n : ℕ) (μ : Measure (OmegaState n))
    (x : OmegaState n) : ℝ :=
  μ.real {x} / (gibbsStationary c n).real {x}

lemma densityRatio_def (c : ℝ) (n : ℕ) (μ : Measure (OmegaState n)) :
    densityRatio c n μ = fun x ↦ μ.real {x} / (gibbsStationary c n).real {x} := (rfl)

@[simp, grind =]
lemma densityRatio_apply (c : ℝ) (n : ℕ) (μ : Measure (OmegaState n)) (x : OmegaState n) :
    densityRatio c n μ x = μ.real {x} / (gibbsStationary c n).real {x} := (rfl)

/-- Finite-sum formula `(μ K_{c,n}^t)(A) = ∑_{x ∈ Ω_n} μ({x}) K_{c,n}^t(x, A)`. -/
theorem comp_gibbsKernel_pow_real_apply (c : ℝ) (n t : ℕ) (μ : Measure (OmegaState n))
    [IsFiniteMeasure μ] (A : Set (OmegaState n)) :
    ((gibbsKernel c n ^ t) ∘ₘ μ).real A =
      ∑ x : OmegaState n, μ.real {x} * ((gibbsKernel c n ^ t) x).real A := by
  have hA : MeasurableSet A := (Set.toFinite A).measurableSet
  rw [Measure.real, Measure.bind_apply hA (Kernel.aemeasurable _), lintegral_fintype,
    ENNReal.toReal_sum fun _ _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    rw [ENNReal.toReal_mul, Measure.real, Measure.real, mul_comm]

/-- For `0 < n` and any probability measure `μ`, `dμ / dπ_{c,n} - 1 ∈ L_0^2(π_{c,n})`. -/
theorem memL2Zero_densityRatio_sub_one {n : ℕ} (hn : 0 < n) (c : ℝ)
    (μ : Measure (OmegaState n)) [IsProbabilityMeasure μ] :
    MemL2Zero c n (fun x ↦ densityRatio c n μ x - 1) := by
  rw [memL2Zero_iff_stationaryMean_eq_zero, Kernel.stationaryMean_def]
  have hterm : ∀ x : OmegaState n,
      (gibbsStationary c n).real {x} * (densityRatio c n μ x - 1) =
        μ.real {x} - (gibbsStationary c n).real {x} := fun x ↦ by
    have hpos := (gibbsStationary_real_singleton_pos hn c x).ne'
    rw [densityRatio_apply]; field_simp [hpos]
  simp_rw [hterm, Finset.sum_sub_distrib, MeasureTheory.sum_measureReal_singleton,
    Finset.coe_univ, probReal_univ, sub_self]

/-- Spectral `L^2(π_{c,n})` contraction `‖K_{c,n}^t f‖ ≤ (1 - G(K_{c,n}^2))^{⌊t/2⌋} ‖f‖` on
`L_0^2(π_{c,n})` when `0 < n`. -/
theorem l2Norm_iterate_markovStepOp_gibbsKernel_le {n : ℕ} (hn : 0 < n) (c : ℝ)
    {f : OmegaState n → ℝ} (hf : MemL2Zero c n f) (t : ℕ) :
    l2Norm c n ((markovStepOp (gibbsKernel c n))^[t] f) ≤
      (1 - spectralGapSq c n) ^ (t / 2) * l2Norm c n f := by
  have h1_nn : 0 ≤ 1 - spectralGapSq c n := by linarith [(spectralGapSq_mem_Icc hn c).2]
  have hstep1 : ∀ g : OmegaState n → ℝ,
      l2Norm c n (markovStepOp (gibbsKernel c n) g) ≤ l2Norm c n g := fun g ↦
    Real.sqrt_le_sqrt ((gibbsKernel_invariant c n).stationaryInner_markovStepOp_self_le g)
  have hstep_sq : ∀ {g : OmegaState n → ℝ}, MemL2Zero c n g →
      l2Norm c n (markovStepOp (gibbsKernel c n) g) ^ 2 ≤
        (1 - spectralGapSq c n) * l2Norm c n g ^ 2 := fun hg ↦ by
    rw [sq_l2Norm, sq_l2Norm, ← stationaryInner_gibbsKernel_sq_eq_self]
    exact stationaryInner_gibbsKernel_sq_le_one_sub_spectralGapSq hn c hg
  have hstep2 : ∀ {g : OmegaState n → ℝ}, MemL2Zero c n g →
      l2Norm c n ((markovStepOp (gibbsKernel c n))^[2] g) ≤
        (1 - spectralGapSq c n) * l2Norm c n g := fun {g} hg ↦ by
    refine le_of_sq_le_sq ?_ (mul_nonneg h1_nn (l2Norm_nonneg c n g))
    calc l2Norm c n (markovStepOp (gibbsKernel c n) (markovStepOp (gibbsKernel c n) g)) ^ 2
        ≤ (1 - spectralGapSq c n) * l2Norm c n (markovStepOp (gibbsKernel c n) g) ^ 2 :=
          hstep_sq hg.markovStepOp_gibbsKernel
      _ ≤ (1 - spectralGapSq c n) * ((1 - spectralGapSq c n) * l2Norm c n g ^ 2) :=
          mul_le_mul_of_nonneg_left (hstep_sq hg) h1_nn
      _ = ((1 - spectralGapSq c n) * l2Norm c n g) ^ 2 := by ring
  have heven : ∀ (m : ℕ) {g : OmegaState n → ℝ}, MemL2Zero c n g →
      l2Norm c n ((markovStepOp (gibbsKernel c n))^[2 * m] g) ≤
        (1 - spectralGapSq c n) ^ m * l2Norm c n g := by
    intro m; induction m with
    | zero => intro _ _; simp
    | succ k ih =>
      intro g hg; rw [show 2 * (k + 1) = 2 + 2 * k by omega, Function.iterate_add_apply]
      exact (hstep2 (hg.iterate_markovStepOp_gibbsKernel (2 * k))).trans
        ((mul_le_mul_of_nonneg_left (ih hg) h1_nn).trans_eq
          (by rw [← mul_assoc, ← _root_.pow_succ']))
  conv_lhs => rw [show t = t % 2 + 2 * (t / 2) by omega, Function.iterate_add_apply]
  rcases Nat.mod_two_eq_zero_or_one t with hmod | hmod
  · rw [hmod, Function.iterate_zero_apply]; exact heven (t / 2) hf
  · rw [hmod, Function.iterate_one]; exact (hstep1 _).trans (heven (t / 2) hf)

/-- Total-variation upper bound via `L^2(π_{c,n})` chi-squared distance and `spectralGapSq`
(`Lemma 12`):
`‖μ K_{c,n}^t - π_{c,n}‖_{TV} ≤ (1 / 2) ‖dμ / dπ_{c,n} - 1‖ (1 - G(K_{c,n}^2))^{⌊t/2⌋}`. -/
theorem probTvDist_comp_gibbsKernel_pow_le {n : ℕ} (hn : 0 < n) (c : ℝ)
    (μ : Measure (OmegaState n)) [IsProbabilityMeasure μ] (t : ℕ) :
    probTvDist ((gibbsKernel c n ^ t) ∘ₘ μ) (gibbsStationary c n) ≤
      (1 / 2) * l2Norm c n (fun x ↦ densityRatio c n μ x - 1) *
        (1 - spectralGapSq c n) ^ (t / 2) := by
  set π := gibbsStationary c n
  set Kt := gibbsKernel c n ^ t
  set h : OmegaState n → ℝ := fun x ↦ densityRatio c n μ x - 1
  set u : OmegaState n → ℝ := (markovStepOp (gibbsKernel c n))^[t] h
  have hdiff : ∀ y : OmegaState n,
      (Kt ∘ₘ μ).real {y} - π.real {y} = π.real {y} * u y := fun y ↦ by
    have hsum : (Kt ∘ₘ μ).real {y} = π.real {y} * markovStepOp Kt (densityRatio c n μ) y := by
      rw [comp_gibbsKernel_pow_real_apply, Kernel.markovStepOp_eq_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hx_pos : π.real {x} ≠ 0 := (gibbsStationary_real_singleton_pos hn c x).ne'
      have hrev_xy : π.real {x} * (Kt x).real {y} = π.real {y} * (Kt y).real {x} := by
        simpa only [Measure.real_def, ENNReal.toReal_mul] using congrArg ENNReal.toReal
          (Kernel.isReversible_iff_singleton.mp (gibbsKernel_pow_isReversible c n t) x y)
      have hμx := (div_mul_cancel₀ (μ.real {x}) hx_pos).symm
      rw [densityRatio_apply]
      calc μ.real {x} * (Kt x).real {y}
          = (μ.real {x} / π.real {x}) * (π.real {x} * (Kt x).real {y}) := by
            conv_lhs => rw [hμx]
            ring
        _ = π.real {y} * ((Kt y).real {x} * (μ.real {x} / π.real {x})) := by rw [hrev_xy]; ring
    have hu_eq : u y = markovStepOp Kt (densityRatio c n μ) y - 1 := by
      change (markovStepOp (gibbsKernel c n))^[t] h y = _
      rw [← markovStepOp_gibbsKernel_pow]
      change markovStepOp Kt (densityRatio c n μ - fun _ ↦ 1) y = _
      rw [markovStepOp_sub Kt Integrable.of_finite Integrable.of_finite, markovStepOp_const]
    rw [hsum, hu_eq]; ring
  have htv_sq : tvDist (Kt ∘ₘ μ) π ^ 2 ≤ l2Norm c n u ^ 2 := by
    rw [tvDist_eq_tsum_abs_singleton, tsum_fintype, sq_l2Norm,
      Kernel.stationaryInner_self_eq_sum_sq]
    simpa [MeasureTheory.sum_measureReal_singleton] using
      Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
        (r := fun y : OmegaState n ↦ |(Kt ∘ₘ μ).real {y} - π.real {y}|)
        (f := fun y : OmegaState n ↦ π.real {y})
        (g := fun y : OmegaState n ↦ π.real {y} * u y ^ 2)
        (fun _ _ ↦ measureReal_nonneg) (fun _ _ ↦ mul_nonneg measureReal_nonneg (sq_nonneg _))
        (fun y _ ↦ le_of_eq (by rw [hdiff y, sq_abs]; ring))
  have htv := le_of_sq_le_sq htv_sq (l2Norm_nonneg c n u)
  have hcontr := l2Norm_iterate_markovStepOp_gibbsKernel_le hn c
    (memL2Zero_densityRatio_sub_one hn c μ) t
  rw [probTvDist_def]
  linarith [mul_le_mul_of_nonneg_left (htv.trans hcontr) (by norm_num : (0 : ℝ) ≤ 1 / 2)]

/-- Exact squared `L^2(π_{c,n})` chi-squared norm for a point mass `Measure.dirac x`:
`‖dδ_x / dπ_{c,n} - 1‖^2 = π_{c,n}({x})⁻¹ - 1`. -/
theorem sq_l2Norm_densityRatio_dirac_sub_one {n : ℕ} (hn : 0 < n) (c : ℝ) (x : OmegaState n) :
    l2Norm c n (fun x' ↦ densityRatio c n (Measure.dirac x) x' - 1) ^ 2 =
      ((gibbsStationary c n).real {x})⁻¹ - 1 := by
  classical
  set h : OmegaState n → ℝ := fun x' ↦ densityRatio c n (Measure.dirac x) x' - 1
  have hmean : Kernel.stationaryMean (gibbsStationary c n) h = 0 :=
    (memL2Zero_iff_stationaryMean_eq_zero c n h).mp
      (memL2Zero_densityRatio_sub_one hn c (Measure.dirac x))
  have hmean_d : Kernel.stationaryMean (gibbsStationary c n)
      (densityRatio c n (Measure.dirac x)) = 1 := by
    have hs : Kernel.stationaryMean (gibbsStationary c n) h =
        Kernel.stationaryMean (gibbsStationary c n) (densityRatio c n (Measure.dirac x)) - 1 := by
      change Kernel.stationaryMean (gibbsStationary c n)
        (densityRatio c n (Measure.dirac x) - fun _ ↦ 1) = _
      rw [Kernel.stationaryMean_sub, Kernel.stationaryMean_const]
    linarith
  have hinner_d : Kernel.stationaryInner (gibbsStationary c n)
      (densityRatio c n (Measure.dirac x)) (densityRatio c n (Measure.dirac x)) =
        ((gibbsStationary c n).real {x})⁻¹ := by
    have hx_pos := (gibbsStationary_real_singleton_pos hn c x).ne'
    rw [Kernel.stationaryInner_def, Finset.sum_eq_single x
      (fun y _ hyx ↦ by simp [densityRatio_apply, Measure.real, hyx])
      (fun hx ↦ False.elim (hx (Finset.mem_univ x)))]
    have hdir_self : (Measure.dirac x).real {x} = 1 := by simp [Measure.real]
    rw [densityRatio_apply, hdir_self]; field_simp [hx_pos]
  rw [sq_l2Norm,
    ← (memL2Zero_densityRatio_sub_one hn c (Measure.dirac x)).stationaryVar_eq_stationaryInner,
    Kernel.stationaryVar_sub_const (gibbsStationary c n) (densityRatio c n (Measure.dirac x)) 1,
    Kernel.stationaryVar_eq_sub_sq_mean, hinner_d, hmean_d]; ring

/-- Point-mass spectral mixing bound starting from `x ∈ OmegaState n`:
`‖K_{c,n}^t(x, ·) - π_{c,n}‖_{TV} ≤ (1 / 2) √(π_{c,n}({x})⁻¹ - 1) (1 - G(K_{c,n}^2))^{⌊t/2⌋}`. -/
theorem probTvDist_gibbsKernel_pow_le {n : ℕ} (hn : 0 < n) (c : ℝ) (x : OmegaState n) (t : ℕ) :
    probTvDist ((gibbsKernel c n ^ t) x) (gibbsStationary c n) ≤
      (1 / 2) * Real.sqrt (((gibbsStationary c n).real {x})⁻¹ - 1) *
        (1 - spectralGapSq c n) ^ (t / 2) := by
  have htv_eq : probTvDist ((gibbsKernel c n ^ t) ∘ₘ Measure.dirac x) (gibbsStationary c n) =
      probTvDist ((gibbsKernel c n ^ t) x) (gibbsStationary c n) := by
    classical
    simp only [probTvDist_def, tvDist_eq_tsum_abs_singleton, tsum_fintype]
    congr 1; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [comp_gibbsKernel_pow_real_apply, Finset.sum_eq_single x
      (fun z _ hzx ↦ by simp [Measure.real, hzx])
      (fun hx ↦ False.elim (hx (Finset.mem_univ x)))]; simp [Measure.real]
  have hnorm : l2Norm c n (fun x' ↦ densityRatio c n (Measure.dirac x) x' - 1) =
      Real.sqrt (((gibbsStationary c n).real {x})⁻¹ - 1) := by
    rw [← Real.sqrt_sq (l2Norm_nonneg c n _), sq_l2Norm_densityRatio_dirac_sub_one hn c x]
  simpa only [htv_eq, hnorm] using probTvDist_comp_gibbsKernel_pow_le hn c (Measure.dirac x) t

/-! ### 3. Lawler–Sokal conductance `Φ(K_{c,n}^2)` and Cheeger's inequality -/

private lemma measureReal_eq_sum_filter {n : ℕ} (μ : Measure (OmegaState n)) [IsFiniteMeasure μ]
    (B : Set (OmegaState n)) [DecidablePred (· ∈ B)] :
    μ.real B = ∑ x ∈ Finset.univ.filter (· ∈ B), μ.real {x} := by
  classical
  conv_lhs => rw [← Set.coe_toFinset B, ← MeasureTheory.sum_measureReal_singleton]
  congr 1; ext x; simp

private lemma edgeFlow_eq_sum_filter {n : ℕ} (κ : Kernel (OmegaState n) (OmegaState n))
    [IsFiniteKernel κ] (π : Measure (OmegaState n)) (A B : Set (OmegaState n))
    [DecidablePred (· ∈ A)] :
    κ.edgeFlow π A B = ∑ x ∈ Finset.univ.filter (· ∈ A), π.real {x} * (κ x).real B := by
  classical
  rw [Kernel.edgeFlow_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  by_cases hx : x ∈ A
  · simp only [hx, ↓reduceIte]
    rw [measureReal_eq_sum_filter (κ x) B, Finset.mul_sum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun y _ ↦ by by_cases hy : y ∈ B <;> simp [hx, hy]
  · simp [hx]

/-- Normalized Lawler–Sokal conductance
`Φ(K_{c,n}^2) = inf { ∑_{x ∈ A} π_{c,n}({x}) K_{c,n}^2(x, Aᶜ) / (π_{c,n}(A) π_{c,n}(Aᶜ)) :
0 < π_{c,n}(A) < 1 }` of `gibbsKernel c n ^ 2`. -/
noncomputable def conductanceSq (c : ℝ) (n : ℕ) : ℝ := by
  classical
  exact sInf {r : ℝ | ∃ A : Set (OmegaState n),
    0 < (gibbsStationary c n).real A ∧ (gibbsStationary c n).real A < 1 ∧
    r = (∑ x ∈ Finset.univ.filter (· ∈ A),
          (gibbsStationary c n).real {x} * ((gibbsKernel c n ^ 2) x).real Aᶜ) /
        ((gibbsStationary c n).real A * (gibbsStationary c n).real Aᶜ)}

/-- Rewriting `conductanceSq` via `Kernel.edgeFlow`. -/
theorem conductanceSq_eq_sInf_edgeFlow (c : ℝ) (n : ℕ) :
    conductanceSq c n =
      sInf {r : ℝ | ∃ A : Set (OmegaState n),
        0 < (gibbsStationary c n).real A ∧ (gibbsStationary c n).real A < 1 ∧
        r = (gibbsKernel c n ^ 2).edgeFlow (gibbsStationary c n) A Aᶜ /
            ((gibbsStationary c n).real A * (gibbsStationary c n).real Aᶜ)} := by
  classical
  dsimp only [conductanceSq]; congr 1; ext r; simp_rw [edgeFlow_eq_sum_filter]

private lemma bddBelow_conductanceSqSet (c : ℝ) (n : ℕ) :
    BddBelow {r : ℝ | ∃ A : Set (OmegaState n),
      0 < (gibbsStationary c n).real A ∧ (gibbsStationary c n).real A < 1 ∧
      r = (gibbsKernel c n ^ 2).edgeFlow (gibbsStationary c n) A Aᶜ /
          ((gibbsStationary c n).real A * (gibbsStationary c n).real Aᶜ)} := by
  refine ⟨0, ?_⟩; rintro _ ⟨A, _, _, rfl⟩
  exact div_nonneg (Kernel.edgeFlow_nonneg _ _ A Aᶜ)
    (mul_nonneg measureReal_nonneg measureReal_nonneg)

/-- Cut upper bound `conductanceSq c n ≤ Q(A, Aᶜ) / (π_{c,n}(A) π_{c,n}(Aᶜ))`. -/
theorem conductanceSq_le_edgeFlow_div (c : ℝ) (n : ℕ) {A : Set (OmegaState n)}
    (hA₀ : 0 < (gibbsStationary c n).real A) (hA₁ : (gibbsStationary c n).real A < 1) :
    conductanceSq c n ≤
      (gibbsKernel c n ^ 2).edgeFlow (gibbsStationary c n) A Aᶜ /
        ((gibbsStationary c n).real A * (gibbsStationary c n).real Aᶜ) := by
  rw [conductanceSq_eq_sInf_edgeFlow]
  exact csInf_le (bddBelow_conductanceSqSet c n) ⟨A, hA₀, hA₁, rfl⟩

/-- Lower bound `Φ_*(K_{c,n}^2, π_{c,n}) ≤ Φ(K_{c,n}^2)` when `0 < n`. -/
theorem bottleneckRatio_gibbsKernel_sq_le_conductanceSq {n : ℕ} (hn : 0 < n) (c : ℝ) :
    (gibbsKernel c n ^ 2).bottleneckRatio (gibbsStationary c n) ≤ conductanceSq c n := by
  let π := gibbsStationary c n; let K2 := gibbsKernel c n ^ 2
  obtain ⟨A₀, hA₀_pos, hA₀_lt⟩ := nonempty_cut_gibbsStationary hn c
  rw [conductanceSq_eq_sInf_edgeFlow]; refine le_csInf ⟨_, A₀, hA₀_pos, hA₀_lt, rfl⟩ ?_
  rintro _ ⟨A, hA_pos, hA_lt, rfl⟩
  have hAc_eq := probReal_compl_eq_one_sub (μ := π) (Set.toFinite A).measurableSet
  have hAc_pos : 0 < π.real Aᶜ := by linarith
  by_cases hhalf : π.real A ≤ 1 / 2
  · refine (Kernel.bottleneckRatio_le_conductanceRatio K2 π hA_pos hhalf).trans ?_
    rw [Kernel.conductanceRatio_def]
    exact div_le_div_of_nonneg_left (Kernel.edgeFlow_nonneg K2 π A Aᶜ)
      (mul_pos hA_pos hAc_pos) (by nlinarith)
  · refine (Kernel.bottleneckRatio_le_conductanceRatio K2 π hAc_pos (by linarith)).trans ?_
    rw [Kernel.conductanceRatio_def, compl_compl,
      ← (gibbsKernel_pow_invariant c n 2).edgeFlow_compl_eq A]
    exact div_le_div_of_nonneg_left (Kernel.edgeFlow_nonneg K2 π A Aᶜ)
      (mul_pos hA_pos hAc_pos) (by nlinarith)

/-- Upper bound `Φ(K_{c,n}^2) ≤ 2 Φ_*(K_{c,n}^2, π_{c,n})` when `0 < n`. -/
theorem conductanceSq_le_two_mul_bottleneckRatio_gibbsKernel_sq {n : ℕ} (hn : 0 < n) (c : ℝ) :
    conductanceSq c n ≤ 2 * (gibbsKernel c n ^ 2).bottleneckRatio (gibbsStationary c n) := by
  let π := gibbsStationary c n; let K2 := gibbsKernel c n ^ 2
  obtain ⟨A, ⟨hA_pos, hA_half⟩, hEq⟩ :=
    Kernel.exists_mem_conductanceRatio_eq_bottleneckRatio K2 π
      (nonempty_half_cut_gibbsStationary hn c)
  have hAc_eq := probReal_compl_eq_one_sub (μ := π) (Set.toFinite A).measurableSet
  refine (conductanceSq_le_edgeFlow_div c n hA_pos (by linarith)).trans ?_
  rw [← hEq, Kernel.conductanceRatio_def,
    show 2 * (K2.edgeFlow π A Aᶜ / π.real A) = K2.edgeFlow π A Aᶜ / ((1 / 2) * π.real A) by ring]
  exact div_le_div_of_nonneg_left (Kernel.edgeFlow_nonneg K2 π A Aᶜ)
    (by positivity) (by nlinarith)

/-- Nonnegativity of `conductanceSq c n` for `0 < n`. -/
theorem conductanceSq_nonneg {n : ℕ} (hn : 0 < n) (c : ℝ) : 0 ≤ conductanceSq c n :=
  ((gibbsKernel_pow_invariant c n 2).bottleneckRatio_nonneg).trans
    (bottleneckRatio_gibbsKernel_sq_le_conductanceSq hn c)

/-- Discrete Cheeger bounds `Φ(K_{c,n}^2)^2 / 8 ≤ G(K_{c,n}^2) ≤ Φ(K_{c,n}^2)` when `0 < n`
(`Lemma 13`). -/
theorem cheeger_gibbsKernel_sq {n : ℕ} (hn : 0 < n) (c : ℝ) :
    conductanceSq c n ^ 2 / 8 ≤ spectralGapSq c n ∧
      spectralGapSq c n ≤ conductanceSq c n := by
  classical
  let π := gibbsStationary c n; let K2 := gibbsKernel c n ^ 2
  have hK2_rev := gibbsKernel_pow_isReversible c n 2
  have hK2_inv := hK2_rev.invariant
  refine ⟨?_, ?_⟩
  · have hhalf_le : conductanceSq c n / 2 ≤ K2.bottleneckRatio π := by
      linarith [conductanceSq_le_two_mul_bottleneckRatio_gibbsKernel_sq hn c]
    have hsq_le := pow_le_pow_left₀ (div_nonneg (conductanceSq_nonneg hn c) (by norm_num))
      hhalf_le 2
    rw [spectralGapSq_eq_kernel_spectralGap hn c]
    linarith [hK2_rev.half_sq_bottleneckRatio_le_spectralGap]
  · obtain ⟨A₀, hA₀_pos, hA₀_lt⟩ := nonempty_cut_gibbsStationary hn c
    rw [spectralGapSq_eq_kernel_spectralGap hn c, conductanceSq_eq_sInf_edgeFlow]
    refine le_csInf ⟨_, A₀, hA₀_pos, hA₀_lt, rfl⟩ ?_
    rintro _ ⟨A, hA_pos, hA_lt, rfl⟩
    have hAc_eq := probReal_compl_eq_one_sub (μ := π) (Set.toFinite A).measurableSet
    have hpoinc := hK2_inv.isPoincareConstant_spectralGap (A.indicator 1)
    rw [hK2_inv.dirichletEnergy_indicator A, Kernel.stationaryVar_indicator π A,
      ← hAc_eq] at hpoinc
    exact (le_div_iff₀ (mul_pos hA_pos (by linarith))).mpr hpoinc

/-! ### 4. Close coupling and three-set isoperimetry to conductance -/

/-- Three subsets `S₁, S₂, S₃` form a partition of `α` when they are pairwise disjoint and cover
`Set.univ`. -/
def IsThreePartition {α : Type*} (S₁ S₂ S₃ : Set α) : Prop :=
  Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₂ S₃ ∧ S₁ ∪ S₂ ∪ S₃ = Set.univ

@[simp, grind =]
lemma isThreePartition_iff {α : Type*} (S₁ S₂ S₃ : Set α) :
    IsThreePartition S₁ S₂ S₃ ↔
      Disjoint S₁ S₂ ∧ Disjoint S₁ S₃ ∧ Disjoint S₂ S₃ ∧ S₁ ∪ S₂ ∪ S₃ = Set.univ := Iff.rfl

/-- Conductance lower bound from two-step total-variation close coupling and a three-set
isoperimetric inequality on `OmegaState n` (`Lemma 14`, valid for
arbitrary real `δ`, in particular `0 < δ`): for every `a ∈ (0, 1)`,
`ε * min ((1 - a) / 2) (a ^ 2 * κ / 4) ≤ conductanceSq c n`. -/
theorem conductanceSq_ge_of_close_coupling_and_isoperimetry {n : ℕ} (hn : 0 < n) (c : ℝ)
    {δ ε κ : ℝ} (hε : ε ∈ Set.Ioc (0 : ℝ) 1) (hκ : 0 < κ)
    (hclose : ∀ x x' : OmegaState n, |(x : ℝ) - (x' : ℝ)| < δ →
      probTvDist ((gibbsKernel c n ^ 2) x) ((gibbsKernel c n ^ 2) x') ≤ 1 - ε)
    (hiso : ∀ S₁ S₂ S₃ : Set (OmegaState n), IsThreePartition S₁ S₂ S₃ →
      (∀ x ∈ S₁, ∀ x' ∈ S₂, δ ≤ |(x : ℝ) - (x' : ℝ)|) →
      κ * (gibbsStationary c n).real S₁ * (gibbsStationary c n).real S₂ ≤
        (gibbsStationary c n).real S₃)
    {a : ℝ} (ha : a ∈ Set.Ioo (0 : ℝ) 1) :
    ε * min ((1 - a) / 2) (a ^ 2 * κ / 4) ≤ conductanceSq c n := by
  classical
  let π := gibbsStationary c n; let K2 := gibbsKernel c n ^ 2
  obtain ⟨A₀, hA₀_pos, hA₀_lt⟩ := nonempty_cut_gibbsStationary hn c
  rw [conductanceSq_eq_sInf_edgeFlow]; refine le_csInf ⟨_, A₀, hA₀_pos, hA₀_lt, rfl⟩ ?_
  rintro _ ⟨A, hA_pos, hA_lt, rfl⟩
  have hA_meas : MeasurableSet A := (Set.toFinite A).measurableSet
  have hAc_eq : π.real Aᶜ = 1 - π.real A := probReal_compl_eq_one_sub hA_meas
  have hAc_pos : 0 < π.real Aᶜ := by linarith
  let S₁ : Set (OmegaState n) := {x ∈ A | (K2 x).real Aᶜ < ε / 2}
  let S₂ : Set (OmegaState n) := {y ∈ Aᶜ | (K2 y).real A < ε / 2}
  let S₃ : Set (OmegaState n) := (S₁ ∪ S₂)ᶜ
  have hS₁_sub : S₁ ⊆ A := fun _ hx ↦ hx.1
  have hS₂_sub : S₂ ⊆ Aᶜ := fun _ hy ↦ hy.1
  have hpart : IsThreePartition S₁ S₂ S₃ :=
    ⟨disjoint_compl_right.mono hS₁_sub hS₂_sub,
      disjoint_compl_right.mono_left Set.subset_union_left,
      disjoint_compl_right.mono_left Set.subset_union_right, Set.union_compl_self (S₁ ∪ S₂)⟩
  have hsep : ∀ x ∈ S₁, ∀ y ∈ S₂, δ ≤ |(x : ℝ) - (y : ℝ)| := fun x hx y hy ↦ by
    by_contra! hlt
    have htv_ge : (K2 x).real A - (K2 y).real A ≤ probTvDist (K2 x) (K2 y) :=
      (le_abs_self _).trans (abs_measureReal_sub_le_probTvDist (K2 x) (K2 y) hA_meas)
    have hKxA := probReal_compl_eq_one_sub (μ := K2 x) hA_meas
    linarith [hclose x y hlt, hx.2, hy.2]
  have hflow_left : (ε / 2) * π.real (A \ S₁) ≤ K2.edgeFlow π A Aᶜ := by
    rw [edgeFlow_eq_sum_filter, measureReal_eq_sum_filter π (A \ S₁), Finset.mul_sum]
    refine (Finset.sum_le_sum fun x hx ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun x hx ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2.1⟩)
      fun _ _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
    have hx_diff := (Finset.mem_filter.mp hx).2
    have hge : ε / 2 ≤ (K2 x).real Aᶜ := not_lt.mp fun hlt ↦ hx_diff.2 ⟨hx_diff.1, hlt⟩
    exact (mul_comm (ε / 2) (π.real {x})).trans_le
      (mul_le_mul_of_nonneg_left hge measureReal_nonneg)
  have hflow_right : (ε / 2) * π.real (Aᶜ \ S₂) ≤ K2.edgeFlow π A Aᶜ := by
    rw [(gibbsKernel_pow_invariant c n 2).edgeFlow_compl_eq A, edgeFlow_eq_sum_filter,
      measureReal_eq_sum_filter π (Aᶜ \ S₂), Finset.mul_sum]
    refine (Finset.sum_le_sum fun y hy ↦ ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg
      (fun y hy ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ y, (Finset.mem_filter.mp hy).2.1⟩)
      fun _ _ _ ↦ mul_nonneg measureReal_nonneg measureReal_nonneg)
    have hy_diff := (Finset.mem_filter.mp hy).2
    have hge : ε / 2 ≤ (K2 y).real A := not_lt.mp fun hlt ↦ hy_diff.2 ⟨hy_diff.1, hlt⟩
    exact (mul_comm (ε / 2) (π.real {y})).trans_le
      (mul_le_mul_of_nonneg_left hge measureReal_nonneg)
  have hS₃_union : (A \ S₁) ∪ (Aᶜ \ S₂) = S₃ := by
    ext z; simp only [S₃, Set.mem_union, Set.mem_sdiff, Set.mem_compl_iff]
    by_cases hz : z ∈ A
    · simp [hz, show z ∉ S₂ from fun h2 ↦ hS₂_sub h2 hz]
    · simp [hz, show z ∉ S₁ from fun h1 ↦ hz (hS₁_sub h1)]
  have hS₃_real : π.real S₃ = π.real (A \ S₁) + π.real (Aᶜ \ S₂) := by
    rw [← hS₃_union, measureReal_union
      (disjoint_compl_right.mono Set.sdiff_subset Set.sdiff_subset)
      (Set.toFinite (Aᶜ \ S₂)).measurableSet]
  have hflow_S₃ : (ε / 4) * π.real S₃ ≤ K2.edgeFlow π A Aᶜ := by
    have hident : (ε / 4) * π.real S₃ =
        (1 / 2) * ((ε / 2) * π.real (A \ S₁) + (ε / 2) * π.real (Aᶜ \ S₂)) := by
      rw [hS₃_real]; ring
    linarith [hflow_left, hflow_right, hident]
  have hdiff_S₁ := measureReal_sdiff (μ := π) hS₁_sub (Set.toFinite S₁).measurableSet
  have hdiff_S₂ := measureReal_sdiff (μ := π) hS₂_sub (Set.toFinite S₂).measurableSet
  rw [le_div_iff₀ (mul_pos hA_pos hAc_pos)]
  have hε_nn : 0 ≤ ε := hε.1.le
  have h1a_nn : 0 ≤ (1 - a) / 2 := by linarith [ha.2]
  by_cases h1 : π.real S₁ < a * π.real A
  · have hmin := mul_le_mul_of_nonneg_left (min_le_left ((1 - a) / 2) (a ^ 2 * κ / 4)) hε_nn
    calc ε * min ((1 - a) / 2) (a ^ 2 * κ / 4) * (π.real A * π.real Aᶜ)
        ≤ ε * ((1 - a) / 2) * π.real A :=
          (mul_le_mul_of_nonneg_right hmin (by positivity)).trans
            (mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hε_nn h1a_nn))
      _ = (ε / 2) * ((1 - a) * π.real A) := by ring
      _ ≤ (ε / 2) * π.real (A \ S₁) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ K2.edgeFlow π A Aᶜ := hflow_left
  · by_cases h2 : π.real S₂ < a * π.real Aᶜ
    · have hmin := mul_le_mul_of_nonneg_left (min_le_left ((1 - a) / 2) (a ^ 2 * κ / 4)) hε_nn
      calc ε * min ((1 - a) / 2) (a ^ 2 * κ / 4) * (π.real A * π.real Aᶜ)
          ≤ ε * ((1 - a) / 2) * π.real Aᶜ :=
            (mul_le_mul_of_nonneg_right hmin (by positivity)).trans
              (mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hε_nn h1a_nn))
        _ = (ε / 2) * ((1 - a) * π.real Aᶜ) := by ring
        _ ≤ (ε / 2) * π.real (Aᶜ \ S₂) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        _ ≤ K2.edgeFlow π A Aᶜ := hflow_right
    · push Not at h1 h2
      have hmin := mul_le_mul_of_nonneg_left (min_le_right ((1 - a) / 2) (a ^ 2 * κ / 4)) hε_nn
      have hprod_S : (a * π.real A) * (a * π.real Aᶜ) ≤ π.real S₁ * π.real S₂ :=
        mul_le_mul h1 h2 (mul_nonneg ha.1.le hAc_pos.le) measureReal_nonneg
      have hiso_S : κ * (a * π.real A * (a * π.real Aᶜ)) ≤ π.real S₃ :=
        (mul_le_mul_of_nonneg_left hprod_S hκ.le).trans
          ((by ring_nf : κ * (π.real S₁ * π.real S₂) = κ * π.real S₁ * π.real S₂).le.trans
            (hiso S₁ S₂ S₃ hpart hsep))
      calc ε * min ((1 - a) / 2) (a ^ 2 * κ / 4) * (π.real A * π.real Aᶜ)
          ≤ ε * (a ^ 2 * κ / 4) * (π.real A * π.real Aᶜ) :=
            mul_le_mul_of_nonneg_right hmin (by positivity)
        _ = (ε / 4) * (κ * (a * π.real A * (a * π.real Aᶜ))) := by ring
        _ ≤ (ε / 4) * π.real S₃ := mul_le_mul_of_nonneg_left hiso_S (by positivity)
        _ ≤ K2.edgeFlow π A Aᶜ := hflow_S₃

end Papers.arxiv_2410_08423
