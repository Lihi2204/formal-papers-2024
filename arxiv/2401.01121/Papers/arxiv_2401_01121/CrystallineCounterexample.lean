module

public import Papers.arxiv_2401_01121.UnboundedConvolution
public import Papers.arxiv_2401_01121.SpectralGapGrid

/-!
# A Crystalline Measure That Is Not a Fourier Quasicrystal

Main construction and theorem from S. Yu. Favorov, *"The crystalline measure that is not a
Fourier Quasicrystal"* (`arXiv:2401.01121`, `main.tex`
lines 245–327):

* `counterexampleTerm` and `counterexampleDistribution`: the tempered distribution
  `μ = ∑' n, τ_n^{-2/3} (σ_{M_n}^{h_n + τ_n} - σ_{M_n}^{h_n})` constructed from the
  Meyer–Kolountzakis period grids `σ_{M_n}` (`M_n = 32^{n+1}`) and spectral-gap shifts `h_n`.
* `isCrystallineMeasure_counterexampleDistribution`: proof that both `μ` and `𝓕 μ` have locally
  finite (ball-finite) support and order zero, hence `μ` is a crystalline measure.
* `counterexampleDistribution_local_dipole`: proof that `μ` restricts on each window
  `(λ_n - 1/(2λ_n), λ_n + 1/(2λ_n))` to the dipole `τ_n^{-2/3}(δ_{λ_n + τ_n} - δ_{λ_n})`.
* `not_isFourierQuasicrystal_counterexampleDistribution` and
  `exists_crystallineMeasure_not_fourierQuasicrystal`: proof of Theorem 1
  (`main.tex` lines 106–108), combining Lemmas 1 and 2 to show `μ` is a crystalline measure
  that is not a Fourier quasicrystal.
* `fourier_counterexample_crystalline_unbounded_conv`: formalization of the concluding Remark
  (`main.tex` lines 324–327), showing `𝓕 μ` is a crystalline measure whose convolution with a
  Schwartz function is unbounded on `ℝ` (hence not Bohr almost periodic).

Standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2401_01121.counterexampleTerm`
* `Papers.arxiv_2401_01121.counterexampleDistribution`
* `Papers.arxiv_2401_01121.counterexampleDistribution_apply`
* `Papers.arxiv_2401_01121.isCrystallineMeasure_counterexampleDistribution`
* `Papers.arxiv_2401_01121.counterexampleDistribution_local_dipole`
* `Papers.arxiv_2401_01121.not_isFourierQuasicrystal_counterexampleDistribution`
* `Papers.arxiv_2401_01121.exists_crystallineMeasure_not_fourierQuasicrystal`
* `Papers.arxiv_2401_01121.fourier_counterexample_crystalline_unbounded_conv`

## Source correspondence

* `main.tex` (`arXiv:2401.01121`):
  * Equation `(6)` (line 251): `counterexampleTerm`, `counterexampleDistribution`,
    `counterexampleDistribution_apply`.
  * Crystalline property (lines 262–263): `isCrystallineMeasure_counterexampleDistribution`.
  * Equations `\eqref{i}`–`\eqref{i1}` (lines 266–272, 318–319):
    `counterexampleDistribution_local_dipole`.
  * Theorem 1 (`main.tex` lines 106–108, 320–321):
    `not_isFourierQuasicrystal_counterexampleDistribution`,
    `exists_crystallineMeasure_not_fourierQuasicrystal`.
  * Remark (`main.tex` lines 324–327): `fourier_counterexample_crystalline_unbounded_conv`.
-/

namespace Papers.arxiv_2401_01121

public section

noncomputable section

open Complex Filter Finset MeasureTheory Set Topology
open scoped FourierTransform RealInnerProductSpace SchwartzMap Topology

/-! ### Section 1: Tempered convergence of the dipole-grid series -/

/-- The `n`-th dipole-grid summand `τ_n^{-2/3} (σ_{M_n}^{h_n + τ_n} - σ_{M_n}^{h_n})` from
`main.tex` equation `(6)` (line 251). Since `mkGrid n` satisfies Lemma 3 at scale
`M_n = 32^{n+1} ≥ 32` for every `n : ℕ`, the series begins at `n = 0`. -/
def counterexampleTerm (n : ℕ) : 𝓢'(ℝ, ℂ) :=
  ((tauSeq n) ^ (-(2 / 3 : ℝ)) : ℝ) •
    ((mkGrid n).translate (shiftSeq n + tauSeq n) - (mkGrid n).translate (shiftSeq n))

private lemma norm_counterexampleTerm_le (n : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    ‖counterexampleTerm n φ‖ ≤
      6 * ((tauSeq n) ^ (1 / 3 : ℝ) * (scaleSeq n : ℝ) ^ 2) *
        SchwartzMap.weightedSeminorm 2 1 φ := by
  have hM : 2 < scaleSeq n := lt_of_lt_of_le (by norm_num) (thirtyTwo_le_scaleSeq n)
  have hh : |shiftSeq n| < (scaleSeq n : ℝ) / 3 := by
    have hM_pos : (0 : ℝ) < (scaleSeq n : ℝ) := by
      exact_mod_cast (by linarith [thirtyTwo_le_scaleSeq n])
    linarith [shiftSeq_abs_lt n]
  have hdiff := period_grid_shift_sub_bound hM (mkCoeff n) hh (tauSeq_pos n) (tauSeq_lt_one n) φ
  have hsup_le :
      (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by positivity⟩⟩)
        fun j ↦ ‖mkCoeff n j‖) ≤ 1 :=
    Finset.sup'_le _ _ fun j _ ↦ mkCoeff_norm_le_one n j
  have hdiff_le :
      ‖((mkGrid n).translate (shiftSeq n + tauSeq n) - (mkGrid n).translate (shiftSeq n)) φ‖ ≤
        6 * (scaleSeq n : ℝ) ^ 2 * SchwartzMap.weightedSeminorm 2 1 φ * tauSeq n := by
    have hmul :
        6 * (scaleSeq n : ℝ) ^ 2 * SchwartzMap.weightedSeminorm 2 1 φ *
            (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by positivity⟩⟩)
              fun j ↦ ‖mkCoeff n j‖) * tauSeq n ≤
          6 * (scaleSeq n : ℝ) ^ 2 * SchwartzMap.weightedSeminorm 2 1 φ * 1 * tauSeq n := by
      have hwn := SchwartzMap.weightedSeminorm_nonneg 2 1 φ
      have htau := (tauSeq_pos n).le
      gcongr
    rw [mkGrid_def]
    calc ‖((SchwartzMap.periodGridTemperedDistribution (scaleSeq n) (mkCoeff n)).translate
              (shiftSeq n + tauSeq n) -
            (SchwartzMap.periodGridTemperedDistribution (scaleSeq n) (mkCoeff n)).translate
              (shiftSeq n)) φ‖
        ≤ 6 * (scaleSeq n : ℝ) ^ 2 * SchwartzMap.weightedSeminorm 2 1 φ *
            (Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, by positivity⟩⟩)
              fun j ↦ ‖mkCoeff n j‖) * tauSeq n := hdiff
      _ ≤ 6 * (scaleSeq n : ℝ) ^ 2 * SchwartzMap.weightedSeminorm 2 1 φ * 1 * tauSeq n := hmul
      _ = 6 * (scaleSeq n : ℝ) ^ 2 * SchwartzMap.weightedSeminorm 2 1 φ * tauSeq n := by ring
  have htau_rpow :
      |(tauSeq n) ^ (-(2 / 3 : ℝ))| * tauSeq n = (tauSeq n) ^ (1 / 3 : ℝ) := by
    have hpos := tauSeq_pos n
    rw [abs_of_pos (Real.rpow_pos_of_pos hpos _)]
    calc (tauSeq n) ^ (-(2 / 3 : ℝ)) * tauSeq n
        = (tauSeq n) ^ (-(2 / 3 : ℝ)) * (tauSeq n) ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = (tauSeq n) ^ (-(2 / 3 : ℝ) + 1) := (Real.rpow_add hpos _ _).symm
      _ = (tauSeq n) ^ (1 / 3 : ℝ) := by norm_num
  rw [counterexampleTerm, smul_apply, norm_smul, Real.norm_eq_abs]
  calc |(tauSeq n) ^ (-(2 / 3 : ℝ))| *
        ‖((mkGrid n).translate (shiftSeq n + tauSeq n) - (mkGrid n).translate (shiftSeq n)) φ‖
      ≤ |(tauSeq n) ^ (-(2 / 3 : ℝ))| *
          (6 * (scaleSeq n : ℝ) ^ 2 * SchwartzMap.weightedSeminorm 2 1 φ * tauSeq n) :=
        mul_le_mul_of_nonneg_left hdiff_le (abs_nonneg _)
    _ = 6 * ((|(tauSeq n) ^ (-(2 / 3 : ℝ))| * tauSeq n) * (scaleSeq n : ℝ) ^ 2) *
          SchwartzMap.weightedSeminorm 2 1 φ := by ring
    _ = 6 * ((tauSeq n) ^ (1 / 3 : ℝ) * (scaleSeq n : ℝ) ^ 2) *
          SchwartzMap.weightedSeminorm 2 1 φ := by rw [htau_rpow]

private lemma summable_counterexampleTerm_apply (φ : 𝓢(ℝ, ℂ)) :
    Summable (fun n : ℕ ↦ counterexampleTerm n φ) := by
  refine Summable.of_norm_bounded
    (g := fun n : ℕ ↦
      (6 * SchwartzMap.weightedSeminorm 2 1 φ) *
        ((tauSeq n) ^ (1 / 3 : ℝ) * (scaleSeq n : ℝ) ^ 2))
    (summable_tauSeq_rpow_mul_scaleSeq_sq.mul_left _) fun n ↦ ?_
  calc ‖counterexampleTerm n φ‖
      ≤ 6 * ((tauSeq n) ^ (1 / 3 : ℝ) * (scaleSeq n : ℝ) ^ 2) *
          SchwartzMap.weightedSeminorm 2 1 φ := norm_counterexampleTerm_le n φ
    _ = (6 * SchwartzMap.weightedSeminorm 2 1 φ) *
          ((tauSeq n) ^ (1 / 3 : ℝ) * (scaleSeq n : ℝ) ^ 2) := by ring

/-- Favorov's counterexample tempered distribution
`μ = ∑' n, τ_n^{-2/3} (σ_{M_n}^{h_n + τ_n} - σ_{M_n}^{h_n})` (`main.tex` equation `(6)`,
lines 250–260). -/
def counterexampleDistribution : 𝓢'(ℝ, ℂ) :=
  SchwartzMap.mkTemperedDistributionOfWeightedBound
    (fun φ : 𝓢(ℝ, ℂ) ↦ ∑' n : ℕ, counterexampleTerm n φ)
    (fun φ ψ ↦ by
      simp_rw [map_add]
      exact (summable_counterexampleTerm_apply φ).tsum_add
        (summable_counterexampleTerm_apply ψ))
    (fun a φ ↦ by
      simp_rw [map_smul]
      exact (summable_counterexampleTerm_apply φ).tsum_const_smul a)
    (C := 6 * ∑' n : ℕ, (tauSeq n) ^ (1 / 3 : ℝ) * (scaleSeq n : ℝ) ^ 2)
    (n := 2) (m := 1)
    (mul_nonneg (by norm_num) (tsum_nonneg fun n ↦
      mul_nonneg (Real.rpow_nonneg (tauSeq_pos n).le _) (sq_nonneg _)))
    (fun φ ↦ by
      calc ‖∑' n : ℕ, counterexampleTerm n φ‖
          ≤ ∑' n : ℕ, ‖counterexampleTerm n φ‖ :=
            norm_tsum_le_tsum_norm (summable_counterexampleTerm_apply φ).norm
        _ ≤ ∑' n : ℕ, (6 * SchwartzMap.weightedSeminorm 2 1 φ) *
              ((tauSeq n) ^ (1 / 3 : ℝ) * (scaleSeq n : ℝ) ^ 2) :=
            Summable.tsum_le_tsum (fun n ↦ by
              calc ‖counterexampleTerm n φ‖
                  ≤ 6 * ((tauSeq n) ^ (1 / 3 : ℝ) * (scaleSeq n : ℝ) ^ 2) *
                      SchwartzMap.weightedSeminorm 2 1 φ := norm_counterexampleTerm_le n φ
                _ = (6 * SchwartzMap.weightedSeminorm 2 1 φ) *
                      ((tauSeq n) ^ (1 / 3 : ℝ) * (scaleSeq n : ℝ) ^ 2) := by ring)
              (summable_counterexampleTerm_apply φ).norm
              (summable_tauSeq_rpow_mul_scaleSeq_sq.mul_left _)
        _ = (6 * ∑' n : ℕ, (tauSeq n) ^ (1 / 3 : ℝ) * (scaleSeq n : ℝ) ^ 2) *
              SchwartzMap.weightedSeminorm 2 1 φ := by
            rw [tsum_mul_left]
            ring)

/-- Pointwise evaluation of `counterexampleDistribution` as the convergent series
`∑' n, counterexampleTerm n φ`. -/
@[simp, grind =]
theorem counterexampleDistribution_apply (φ : 𝓢(ℝ, ℂ)) :
    counterexampleDistribution φ = ∑' n : ℕ, counterexampleTerm n φ :=
  SchwartzMap.mkTemperedDistributionOfWeightedBound_apply _ _ _ _ _ φ

/-! ### Section 2: Proof that `μ` is a crystalline measure (`main.tex` lines 262–263) -/

private lemma isDiscreteMeasure_of_local_agree {u : 𝓢'(ℝ, ℂ)}
    (hlocal : ∀ R : ℝ, 0 < R → ∃ v : 𝓢'(ℝ, ℂ), v.IsDiscreteMeasure ∧
      ∀ ψ : 𝓢(ℝ, ℂ), tsupport (ψ : ℝ → ℂ) ⊆ Set.Ioo (-R) R → u ψ = v ψ) :
    u.IsDiscreteMeasure := by
  rw [TemperedDistribution.isDiscreteMeasure_iff, TemperedDistribution.isOrderZero_iff,
    Set.ballFinite_iff]
  refine ⟨fun K hK ↦ ?_, fun x r ↦ ?_⟩
  · obtain ⟨r₀, hr₀⟩ := hK.isBounded.subset_ball (0 : ℝ)
    set R : ℝ := max r₀ 1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    have hK_sub : K ⊆ Set.Ioo (-R) R := by
      intro y hy
      have hb := hr₀ hy
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hb
      have hr_le : r₀ ≤ R := le_max_left _ _
      exact ⟨by linarith, by linarith⟩
    obtain ⟨v, hv, heq⟩ := hlocal R hR
    rw [TemperedDistribution.isDiscreteMeasure_iff, TemperedDistribution.isOrderZero_iff] at hv
    obtain ⟨C, hC, hbd⟩ := hv.1 K hK
    refine ⟨C, hC, fun ψ M hM hsupp hψM ↦ ?_⟩
    rw [heq ψ (hsupp.trans hK_sub)]
    exact hbd ψ M hM hsupp hψM
  · set R : ℝ := |x| + |r| + 1
    have hR : 0 < R := by positivity
    obtain ⟨v, hv, heq⟩ := hlocal R hR
    rw [TemperedDistribution.isDiscreteMeasure_iff, Set.ballFinite_iff] at hv
    have hball_sub : Metric.ball x r ⊆ Set.Ioo (-R) R := by
      intro y hy
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
      have hx_le : -|x| ≤ x ∧ x ≤ |x| := ⟨neg_abs_le x, le_abs_self x⟩
      have hr_le : r ≤ |r| := le_abs_self r
      exact ⟨by linarith, by linarith⟩
    have hsupp_sub : u.distSupport ∩ Metric.ball x r ⊆ v.distSupport ∩ Metric.ball x r := by
      rintro y ⟨hyu, hyb⟩
      refine ⟨?_, hyb⟩
      by_contra hyv
      rw [TemperedDistribution.mem_distSupport_iff] at hyu hyv
      push Not at hyv
      obtain ⟨U, hUo, hyU, hvanU⟩ := hyv
      have hWo : IsOpen (U ∩ Set.Ioo (-R) R) := hUo.inter isOpen_Ioo
      have hyW : y ∈ U ∩ Set.Ioo (-R) R := ⟨hyU, hball_sub hyb⟩
      obtain ⟨ψ, hψW, hψne⟩ := hyu (U ∩ Set.Ioo (-R) R) hWo hyW
      apply hψne
      rw [heq ψ (hψW.trans Set.inter_subset_right)]
      exact hvanU ψ (hψW.trans Set.inter_subset_left)
    exact (hv.2 x r).subset hsupp_sub

private lemma isDiscreteMeasure_zero : (0 : 𝓢'(ℝ, ℂ)).IsDiscreteMeasure := by
  rw [TemperedDistribution.isDiscreteMeasure_iff, Set.ballFinite_iff]
  refine ⟨TemperedDistribution.isOrderZero_zero, fun x r ↦ ?_⟩
  have hsupp : (0 : 𝓢'(ℝ, ℂ)).distSupport = ∅ :=
    (TemperedDistribution.distSupport_eq_empty_iff 0).mpr rfl
  simp [hsupp]

private lemma isDiscreteMeasure_add {u v : 𝓢'(ℝ, ℂ)}
    (hu : u.IsDiscreteMeasure) (hv : v.IsDiscreteMeasure) :
    (u + v).IsDiscreteMeasure := by
  rw [TemperedDistribution.isDiscreteMeasure_iff] at hu hv ⊢
  refine ⟨hu.1.add hv.1, (hu.2.union hv.2).subset fun x hx ↦ ?_⟩
  by_contra hnot
  rw [Set.mem_union, not_or] at hnot
  simp only [TemperedDistribution.distSupport_def, Distribution.notMem_dsupport_iff] at hnot
  obtain ⟨U, huU, hUo, hxU⟩ := hnot.1
  obtain ⟨V, hvV, hVo, hxV⟩ := hnot.2
  have hx_not : x ∉ (u + v).distSupport := by
    simp only [TemperedDistribution.distSupport_def, Distribution.notMem_dsupport_iff]
    refine ⟨U ∩ V, fun ψ hψ ↦ ?_, hUo.inter hVo, ⟨hxU, hxV⟩⟩
    rw [add_apply, huU ψ (hψ.trans Set.inter_subset_left),
      hvV ψ (hψ.trans Set.inter_subset_right), add_zero]
  exact hx_not hx

private lemma isDiscreteMeasure_smul (c : ℂ) {u : 𝓢'(ℝ, ℂ)} (hu : u.IsDiscreteMeasure) :
    (c • u).IsDiscreteMeasure := by
  rw [TemperedDistribution.isDiscreteMeasure_iff] at hu ⊢
  refine ⟨hu.1.smul c, hu.2.subset fun x hx ↦ ?_⟩
  by_contra hnot
  simp only [TemperedDistribution.distSupport_def, Distribution.notMem_dsupport_iff] at hnot
  obtain ⟨U, huU, hUo, hxU⟩ := hnot
  have hx_not : x ∉ (c • u).distSupport := by
    simp only [TemperedDistribution.distSupport_def, Distribution.notMem_dsupport_iff]
    refine ⟨U, fun ψ hψ ↦ ?_, hUo, hxU⟩
    rw [smul_apply, huU ψ hψ, smul_zero]
  exact hx_not hx

private lemma isDiscreteMeasure_finset_sum {ι : Type*} (s : Finset ι) (f : ι → 𝓢'(ℝ, ℂ))
    (hf : ∀ i ∈ s, (f i).IsDiscreteMeasure) :
    (∑ i ∈ s, f i).IsDiscreteMeasure := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isDiscreteMeasure_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isDiscreteMeasure_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma ballFinite_rationalGrid (M : ℕ) [NeZero M] :
    {x : ℝ | ∃ m : ℤ, x = (m : ℝ) / (M : ℝ)}.BallFinite := by
  rw [Set.ballFinite_iff]
  intro x r
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  refine (((Finset.Icc ⌊(x - r) * (M : ℝ)⌋ ⌈(x + r) * (M : ℝ)⌉).finite_toSet).image
    fun m : ℤ ↦ (m : ℝ) / (M : ℝ)).subset ?_
  rintro y ⟨⟨m, rfl⟩, hy⟩
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hy
  refine ⟨m, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨?_, ?_⟩), rfl⟩
  · rw [Int.floor_le_iff]
    have h1 := (lt_div_iff₀ hM_pos).mp (by linarith : x - r < (m : ℝ) / (M : ℝ))
    linarith
  · rw [Int.le_ceil_iff]
    have h2 := (div_lt_iff₀ hM_pos).mp (by linarith : (m : ℝ) / (M : ℝ) < x + r)
    linarith

private lemma isDiscreteMeasure_periodGridTemperedDistribution (M : ℕ) [NeZero M]
    (c : Fin (M ^ 2) → ℂ) :
    (SchwartzMap.periodGridTemperedDistribution M c).IsDiscreteMeasure := by
  rw [TemperedDistribution.isDiscreteMeasure_iff, TemperedDistribution.isOrderZero_iff]
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (NeZero.pos M)
  refine ⟨fun K hK ↦ ?_, (ballFinite_rationalGrid M).subset ?_⟩
  · obtain ⟨r₀, hr₀⟩ := hK.isBounded.subset_ball (0 : ℝ)
    set R : ℝ := max r₀ 1
    have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    set K₀ : ℤ := ⌈R / (M : ℝ)⌉ + 1
    refine ⟨∑ k ∈ Finset.Icc (-K₀) K₀, ∑ j : Fin (M ^ 2), ‖c j‖,
      Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
      fun ψ Msup _ hsupp hψM ↦ ?_⟩
    rw [SchwartzMap.periodGridTemperedDistribution_apply]
    have hvan : ∀ k : ℤ, k ∉ Finset.Icc (-K₀) K₀ →
        (∑ j : Fin (M ^ 2), c j * ψ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ))) = 0 := by
      intro k hk
      rw [Finset.mem_Icc, not_and_or, not_le, not_le] at hk
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hj0 : (0 : ℝ) ≤ (j : ℝ) / (M : ℝ) := div_nonneg (Nat.cast_nonneg _) hM_pos.le
      have hjM : (j : ℝ) / (M : ℝ) < (M : ℝ) := by
        rw [div_lt_iff₀ hM_pos]
        simpa [sq] using (Nat.cast_lt.mpr j.2 : (j : ℝ) < ((M ^ 2 : ℕ) : ℝ))
      have hout : (k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) ∉ K := by
        intro hmem
        have hb := hr₀ hmem
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hb
        have hr_le : r₀ ≤ R := le_max_left _ _
        rcases hk with hlt | hgt
        · have hk_le : k ≤ -K₀ - 1 := by omega
          have hk_real : (k : ℝ) ≤ -(⌈R / (M : ℝ)⌉ : ℝ) - 2 := by
            have : (k : ℝ) ≤ ((-K₀ - 1 : ℤ) : ℝ) := Int.cast_le.mpr hk_le
            dsimp only [K₀] at this
            push_cast at this
            linarith
          have hceil : R / (M : ℝ) ≤ (⌈R / (M : ℝ)⌉ : ℝ) := Int.le_ceil _
          have hkM : (k : ℝ) * (M : ℝ) ≤ -R - 2 * (M : ℝ) := by
            have h1 := (div_le_iff₀ hM_pos).mp hceil
            nlinarith
          linarith
        · have hk_ge : K₀ + 1 ≤ k := by omega
          have hk_real : (⌈R / (M : ℝ)⌉ : ℝ) + 2 ≤ (k : ℝ) := by
            have : ((K₀ + 1 : ℤ) : ℝ) ≤ (k : ℝ) := Int.cast_le.mpr hk_ge
            dsimp only [K₀] at this
            push_cast at this
            linarith
          have hceil : R / (M : ℝ) ≤ (⌈R / (M : ℝ)⌉ : ℝ) := Int.le_ceil _
          have hkM : R + 2 * (M : ℝ) ≤ (k : ℝ) * (M : ℝ) := by
            have h1 := (div_le_iff₀ hM_pos).mp hceil
            nlinarith
          linarith
      have hnot_supp : (k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ) ∉ tsupport (ψ : ℝ → ℂ) :=
        fun ht ↦ hout (hsupp ht)
      rw [image_eq_zero_of_notMem_tsupport hnot_supp, mul_zero]
    rw [tsum_eq_sum hvan]
    calc ‖∑ k ∈ Finset.Icc (-K₀) K₀,
            ∑ j : Fin (M ^ 2), c j * ψ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ))‖
        ≤ ∑ k ∈ Finset.Icc (-K₀) K₀,
            ‖∑ j : Fin (M ^ 2), c j * ψ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc (-K₀) K₀,
            ∑ j : Fin (M ^ 2), ‖c j * ψ ((k : ℝ) * (M : ℝ) + (j : ℝ) / (M : ℝ))‖ :=
          Finset.sum_le_sum fun _ _ ↦ norm_sum_le _ _
      _ ≤ ∑ k ∈ Finset.Icc (-K₀) K₀, ∑ j : Fin (M ^ 2), ‖c j‖ * Msup :=
          Finset.sum_le_sum fun k _ ↦ Finset.sum_le_sum fun j _ ↦ by
            rw [norm_mul]
            exact mul_le_mul_of_nonneg_left (hψM _) (norm_nonneg _)
      _ = (∑ k ∈ Finset.Icc (-K₀) K₀, ∑ j : Fin (M ^ 2), ‖c j‖) * Msup := by
          simp_rw [← Finset.sum_mul]
  · rw [TemperedDistribution.distSupport_def,
      SchwartzMap.dsupport_periodGridTemperedDistribution]
    rintro _ ⟨k, j, _, rfl⟩
    refine ⟨k * ((M ^ 2 : ℕ) : ℤ) + (j.1 : ℤ), ?_⟩
    push_cast
    field_simp [hM_pos.ne']

private lemma isDiscreteMeasure_translate {u : 𝓢'(ℝ, ℂ)} (hu : u.IsDiscreteMeasure) (a : ℝ) :
    (u.translate a).IsDiscreteMeasure := by
  rw [TemperedDistribution.isDiscreteMeasure_iff, TemperedDistribution.isOrderZero_iff] at hu ⊢
  refine ⟨fun K hK ↦ ?_, ?_⟩
  · obtain ⟨C, hC, hbd⟩ := hu.1 ((fun x : ℝ ↦ x - a) '' K)
      (hK.image (continuous_id.sub continuous_const))
    refine ⟨C, hC, fun ψ M hM hsupp hψM ↦ ?_⟩
    rw [TemperedDistribution.translate_apply]
    refine hbd (ψ.compSubConstCLM ℂ (-a)) M hM ?_ fun x ↦ ?_
    · refine closure_minimal ?_ ((hK.image (continuous_id.sub continuous_const)).isClosed)
      rintro y hy
      rw [Function.mem_support, SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add] at hy
      exact ⟨y + a, hsupp (subset_tsupport _ hy), add_sub_cancel_right y a⟩
    · rw [SchwartzMap.compSubConstCLM_apply, sub_neg_eq_add]
      exact hψM (x + a)
  · rw [Set.ballFinite_iff]
    intro x r
    rw [TemperedDistribution.distSupport_def, TemperedDistribution.dsupport_translate]
    have heq : ((fun y : ℝ ↦ y + a) '' Distribution.dsupport u) ∩ Metric.ball x r =
        (fun y : ℝ ↦ y + a) '' (Distribution.dsupport u ∩ Metric.ball (x - a) r) := by
      ext z
      simp only [Set.mem_inter_iff, Set.mem_image, Metric.mem_ball, Real.dist_eq]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨y, hy, rfl⟩, hd⟩
        exact ⟨y, ⟨hy, by rwa [show y - (x - a) = y + a - x by ring]⟩, rfl⟩
      · rintro ⟨y, ⟨hy, hd⟩, rfl⟩
        exact ⟨⟨y, hy, rfl⟩, by rwa [show y + a - x = y - (x - a) by ring]⟩
    rw [heq]
    have hbf := hu.2
    rw [Set.ballFinite_iff, TemperedDistribution.distSupport_def] at hbf
    exact (hbf (x - a) r).image _

private lemma isDiscreteMeasure_fourier_translate {u : 𝓢'(ℝ, ℂ)}
    (hFu : (𝓕 u).IsDiscreteMeasure) (a : ℝ) :
    (𝓕 (u.translate a)).IsDiscreteMeasure := by
  rw [TemperedDistribution.fourier_translate]
  rw [TemperedDistribution.isDiscreteMeasure_iff, TemperedDistribution.isOrderZero_iff] at hFu ⊢
  refine ⟨fun K hK ↦ ?_, ?_⟩
  · obtain ⟨C, hC, hbd⟩ := hFu.1 K hK
    refine ⟨C, hC, fun ψ M hM hsupp hψM ↦ ?_⟩
    rw [TemperedDistribution.smulLeftCLM_apply_apply]
    set g : ℝ → ℂ := fun ξ : ℝ ↦ (Real.fourierChar (-inner ℝ a ξ) : ℂ)
    have hg : g.HasTemperateGrowth := by
      have hcos : Function.HasTemperateGrowth (fun t : ℝ ↦ (Real.cos (2 * Real.pi * t) : ℂ)) :=
        Complex.hasTemperateGrowth_ofReal.comp
          (Real.hasTemperateGrowth_cos.comp
            ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth)
      have hsin :
          Function.HasTemperateGrowth
            (fun t : ℝ ↦ (Real.sin (2 * Real.pi * t) : ℂ) * Complex.I) :=
        (Complex.hasTemperateGrowth_ofReal.comp
          (Real.hasTemperateGrowth_sin.comp
            ((2 * Real.pi) • ContinuousLinearMap.id ℝ ℝ).hasTemperateGrowth)).mul
          (Function.HasTemperateGrowth.const Complex.I)
      have hchar : Function.HasTemperateGrowth (fun t : ℝ ↦ (Real.fourierChar t : ℂ)) := by
        have heq : (fun t : ℝ ↦ (Real.fourierChar t : ℂ)) =
            fun t : ℝ ↦ (Real.cos (2 * Real.pi * t) : ℂ) +
              (Real.sin (2 * Real.pi * t) : ℂ) * Complex.I := by
          ext t
          rw [Real.fourierChar_apply, Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
        rw [heq]
        exact hcos.add hsin
      exact hchar.comp (-innerSL ℝ a).hasTemperateGrowth
    refine hbd (SchwartzMap.smulLeftCLM ℂ g ψ) M hM ?_ fun x ↦ ?_
    · refine (closure_minimal (fun x hx ↦ ?_) (isClosed_tsupport (ψ : ℝ → ℂ))).trans hsupp
      rw [Function.mem_support, SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul,
        mul_ne_zero_iff] at hx
      exact subset_tsupport _ hx.2
    · rw [SchwartzMap.smulLeftCLM_apply_apply hg, smul_eq_mul, norm_mul]
      have hgn : ‖g x‖ = 1 := Circle.norm_coe _
      rw [hgn, one_mul]
      exact hψM x
  · have hsupp_eq : (𝓕 (u.translate a)).distSupport = (𝓕 u).distSupport := by
      simp only [TemperedDistribution.distSupport_def]
      exact TemperedDistribution.dsupport_fourier_translate a u
    rw [← TemperedDistribution.fourier_translate, hsupp_eq]
    exact hFu.2

private lemma isDiscreteMeasure_counterexampleTerm (n : ℕ) :
    (counterexampleTerm n).IsDiscreteMeasure := by
  have : NeZero (scaleSeq n) := ⟨by linarith [thirtyTwo_le_scaleSeq n]⟩
  have hgrid : (mkGrid n).IsDiscreteMeasure := by
    rw [mkGrid_def]
    exact isDiscreteMeasure_periodGridTemperedDistribution (scaleSeq n) (mkCoeff n)
  unfold counterexampleTerm
  rw [sub_eq_add_neg, ← neg_one_smul ℂ ((mkGrid n).translate (shiftSeq n))]
  exact isDiscreteMeasure_smul _ (isDiscreteMeasure_add
    (isDiscreteMeasure_translate hgrid (shiftSeq n + tauSeq n))
    (isDiscreteMeasure_smul (-1) (isDiscreteMeasure_translate hgrid (shiftSeq n))))

private lemma isDiscreteMeasure_fourier_counterexampleTerm (n : ℕ) :
    (𝓕 (counterexampleTerm n)).IsDiscreteMeasure := by
  have : NeZero (scaleSeq n) := ⟨by linarith [thirtyTwo_le_scaleSeq n]⟩
  have hFgrid : (𝓕 (mkGrid n)).IsDiscreteMeasure := by
    rw [mkGrid_def, SchwartzMap.fourier_periodGridTemperedDistribution]
    exact isDiscreteMeasure_periodGridTemperedDistribution (scaleSeq n)
      (SchwartzMap.discreteDualCoeff (scaleSeq n) (mkCoeff n))
  have hF_eq :
      𝓕 (counterexampleTerm n) =
        ((tauSeq n) ^ (-(2 / 3 : ℝ)) : ℝ) •
          (𝓕 ((mkGrid n).translate (shiftSeq n + tauSeq n)) +
            (-1 : ℂ) • 𝓕 ((mkGrid n).translate (shiftSeq n))) := by
    ext φ
    rw [TemperedDistribution.fourier_apply, counterexampleTerm, smul_apply, sub_apply,
      ← TemperedDistribution.fourier_apply, ← TemperedDistribution.fourier_apply,
      smul_apply, add_apply, smul_apply, neg_one_smul, sub_eq_add_neg]
  rw [hF_eq]
  exact isDiscreteMeasure_smul _ (isDiscreteMeasure_add
    (isDiscreteMeasure_fourier_translate hFgrid (shiftSeq n + tauSeq n))
    (isDiscreteMeasure_smul (-1) (isDiscreteMeasure_fourier_translate hFgrid (shiftSeq n))))

private lemma counterexampleTerm_apply_eq_zero_of_large {R : ℝ} {n : ℕ}
    (hR : R ≤ (scaleSeq n : ℝ) / 16) {ψ : 𝓢(ℝ, ℂ)}
    (hsupp : tsupport (ψ : ℝ → ℂ) ⊆ Set.Ioo (-R) R) :
    counterexampleTerm n ψ = 0 := by
  have hdisj : Disjoint (counterexampleTerm n).distSupport (Set.Ioo (-R) R) := by
    rw [Set.disjoint_left]
    intro x hx_supp hx_Ioo
    rw [Set.mem_Ioo] at hx_Ioo
    have hnot : x ∉ (counterexampleTerm n).distSupport := by
      simp only [TemperedDistribution.distSupport_def, Distribution.notMem_dsupport_iff]
      refine ⟨Set.Ioo (-R) R, fun φ hφ ↦ ?_, isOpen_Ioo, hx_Ioo⟩
      unfold counterexampleTerm
      rw [smul_apply, sub_apply]
      have hvan1 : ((mkGrid n).translate (shiftSeq n + tauSeq n)) φ = 0 := by
        refine TemperedDistribution.apply_eq_zero_of_disjoint_dsupport (Set.disjoint_left.mpr ?_)
        intro y hy_φ hy_supp
        rw [TemperedDistribution.dsupport_translate] at hy_supp
        obtain ⟨z, hz, rfl⟩ := hy_supp
        have hz' : z ∈ (mkGrid n).distSupport := by
          simpa only [TemperedDistribution.distSupport_def] using hz
        have hgap := (dsupport_mkGrid_subset n hz').2
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hgap
        have habs := shiftSeq_add_tauSeq_abs_lt n
        rw [abs_lt] at habs
        have hy_Ioo := hφ hy_φ
        rw [Set.mem_Ioo] at hy_Ioo
        rcases hgap with hneg | hpos <;> linarith
      have hvan0 : ((mkGrid n).translate (shiftSeq n)) φ = 0 := by
        refine TemperedDistribution.apply_eq_zero_of_disjoint_dsupport (Set.disjoint_left.mpr ?_)
        intro y hy_φ hy_supp
        rw [TemperedDistribution.dsupport_translate] at hy_supp
        obtain ⟨z, hz, rfl⟩ := hy_supp
        have hz' : z ∈ (mkGrid n).distSupport := by
          simpa only [TemperedDistribution.distSupport_def] using hz
        have hgap := (dsupport_mkGrid_subset n hz').2
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hgap
        have habs := shiftSeq_abs_lt n
        rw [abs_lt] at habs
        have hy_Ioo := hφ hy_φ
        rw [Set.mem_Ioo] at hy_Ioo
        rcases hgap with hneg | hpos <;> linarith
      rw [hvan1, hvan0, sub_zero, smul_zero]
    exact hnot hx_supp
  rw [TemperedDistribution.distSupport_def] at hdisj
  exact TemperedDistribution.apply_eq_zero_of_disjoint_dsupport
    (hdisj.mono_right hsupp).symm

private lemma fourier_counterexampleTerm_apply_eq_zero_of_large {R : ℝ} {n : ℕ}
    (hR : R ≤ (scaleSeq n : ℝ) / 8) {ψ : 𝓢(ℝ, ℂ)}
    (hsupp : tsupport (ψ : ℝ → ℂ) ⊆ Set.Ioo (-R) R) :
    (𝓕 (counterexampleTerm n)) ψ = 0 := by
  have hdisj : Disjoint (𝓕 (counterexampleTerm n)).distSupport (Set.Ioo (-R) R) := by
    rw [Set.disjoint_left]
    intro x hx_supp hx_Ioo
    rw [Set.mem_Ioo] at hx_Ioo
    have hnot : x ∉ (𝓕 (counterexampleTerm n)).distSupport := by
      simp only [TemperedDistribution.distSupport_def, Distribution.notMem_dsupport_iff]
      refine ⟨Set.Ioo (-R) R, fun φ hφ ↦ ?_, isOpen_Ioo, hx_Ioo⟩
      rw [TemperedDistribution.fourier_apply, counterexampleTerm, smul_apply, sub_apply,
        ← TemperedDistribution.fourier_apply, ← TemperedDistribution.fourier_apply]
      have hvan1 : (𝓕 ((mkGrid n).translate (shiftSeq n + tauSeq n))) φ = 0 := by
        refine TemperedDistribution.apply_eq_zero_of_disjoint_dsupport (Set.disjoint_left.mpr ?_)
        intro y hy_φ hy_supp
        rw [TemperedDistribution.dsupport_fourier_translate] at hy_supp
        have hy' : y ∈ (𝓕 (mkGrid n)).distSupport := by
          simpa only [TemperedDistribution.distSupport_def] using hy_supp
        have hgap := (dsupport_fourier_mkGrid_subset n hy').2
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hgap
        have hy_Ioo := hφ hy_φ
        rw [Set.mem_Ioo] at hy_Ioo
        rcases hgap with hneg | hpos <;> linarith
      have hvan0 : (𝓕 ((mkGrid n).translate (shiftSeq n))) φ = 0 := by
        refine TemperedDistribution.apply_eq_zero_of_disjoint_dsupport (Set.disjoint_left.mpr ?_)
        intro y hy_φ hy_supp
        rw [TemperedDistribution.dsupport_fourier_translate] at hy_supp
        have hy' : y ∈ (𝓕 (mkGrid n)).distSupport := by
          simpa only [TemperedDistribution.distSupport_def] using hy_supp
        have hgap := (dsupport_fourier_mkGrid_subset n hy').2
        rw [Set.mem_Icc, not_and_or, not_le, not_le] at hgap
        have hy_Ioo := hφ hy_φ
        rw [Set.mem_Ioo] at hy_Ioo
        rcases hgap with hneg | hpos <;> linarith
      rw [hvan1, hvan0, sub_zero, smul_zero]
    exact hnot hx_supp
  rw [TemperedDistribution.distSupport_def] at hdisj
  exact TemperedDistribution.apply_eq_zero_of_disjoint_dsupport
    (hdisj.mono_right hsupp).symm

private lemma exists_nat_le_scaleSeq_div_sixteen (R : ℝ) :
    ∃ N : ℕ, R ≤ (scaleSeq N : ℝ) / 16 := by
  obtain ⟨N, hN⟩ := exists_nat_ge (max (16 * R) 0)
  refine ⟨N, ?_⟩
  have h16R : 16 * R ≤ (N : ℝ) := (le_max_left _ _).trans hN
  have hN_le : (N : ℝ) ≤ (scaleSeq N : ℝ) := by
    have hnat : ∀ m : ℕ, m ≤ scaleSeq m := fun m ↦ by
      induction m with
      | zero => linarith [thirtyTwo_le_scaleSeq 0]
      | succ k ih =>
        rw [scaleSeq_succ]
        have hk := thirtyTwo_le_scaleSeq k
        linarith
    exact_mod_cast hnat N
  linarith

/-- Both `counterexampleDistribution` and its Fourier transform are discrete measures; hence
`counterexampleDistribution` is a crystalline measure (`main.tex` lines 262–263). -/
theorem isCrystallineMeasure_counterexampleDistribution :
    counterexampleDistribution.IsCrystallineMeasure := by
  rw [TemperedDistribution.isCrystallineMeasure_iff]
  refine ⟨?_, ?_⟩
  · refine isDiscreteMeasure_of_local_agree fun R _ ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_le_scaleSeq_div_sixteen R
    refine ⟨∑ n ∈ Finset.range N, counterexampleTerm n,
      isDiscreteMeasure_finset_sum _ _ fun n _ ↦ isDiscreteMeasure_counterexampleTerm n,
      fun ψ hsupp ↦ ?_⟩
    rw [counterexampleDistribution_apply, sum_apply]
    refine tsum_eq_sum fun n hn ↦ ?_
    rw [Finset.mem_range, not_lt] at hn
    have hM_le : (scaleSeq N : ℝ) ≤ (scaleSeq n : ℝ) := by
      rcases eq_or_lt_of_le hn with rfl | hlt
      · exact le_rfl
      · have h32 := thirtyTwo_mul_scaleSeq_le hlt
        have h32_real : (32 : ℝ) * (scaleSeq N : ℝ) ≤ (scaleSeq n : ℝ) := by exact_mod_cast h32
        have hpos : (0 : ℝ) ≤ (scaleSeq N : ℝ) := Nat.cast_nonneg _
        linarith
    exact counterexampleTerm_apply_eq_zero_of_large (by linarith) hsupp
  · refine isDiscreteMeasure_of_local_agree fun R _ ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_le_scaleSeq_div_sixteen R
    refine ⟨∑ n ∈ Finset.range N, 𝓕 (counterexampleTerm n),
      isDiscreteMeasure_finset_sum _ _ fun n _ ↦ isDiscreteMeasure_fourier_counterexampleTerm n,
      fun ψ hsupp ↦ ?_⟩
    rw [TemperedDistribution.fourier_apply, counterexampleDistribution_apply, sum_apply]
    have hsum_comm :
        (∑' n : ℕ, counterexampleTerm n (𝓕 ψ)) =
          ∑ n ∈ Finset.range N, (𝓕 (counterexampleTerm n)) ψ := by
      simp_rw [← TemperedDistribution.fourier_apply]
      refine tsum_eq_sum fun n hn ↦ ?_
      rw [Finset.mem_range, not_lt] at hn
      have hM_le : (scaleSeq N : ℝ) ≤ (scaleSeq n : ℝ) := by
        rcases eq_or_lt_of_le hn with rfl | hlt
        · exact le_rfl
        · have h32 := thirtyTwo_mul_scaleSeq_le hlt
          have h32_real : (32 : ℝ) * (scaleSeq N : ℝ) ≤ (scaleSeq n : ℝ) := by exact_mod_cast h32
          have hpos : (0 : ℝ) ≤ (scaleSeq N : ℝ) := Nat.cast_nonneg _
          linarith
      exact fourier_counterexampleTerm_apply_eq_zero_of_large (by linarith) hsupp
    exact hsum_comm

/-! ### Section 3: Local dipole restriction and main theorem (`main.tex` lines 266–327) -/

/-- On every local dipole window `(λ_n - 1/(2λ_n), λ_n + 1/(2λ_n))`, the distribution `μ`
restricts to `τ_n^{-2/3}(δ_{λ_n + τ_n} - δ_{λ_n})` (`main.tex` equations `\eqref{i}`–`\eqref{i1}`,
lines 266–272 and 318–319). -/
theorem counterexampleDistribution_local_dipole (n : ℕ) (ψ : 𝓢(ℝ, ℂ))
    (hsupp : tsupport (ψ : ℝ → ℂ) ⊆
      Set.Ioo (centerSeq n - 1 / (2 * centerSeq n)) (centerSeq n + 1 / (2 * centerSeq n))) :
    counterexampleDistribution ψ =
      ((tauSeq n) ^ (-(2 / 3 : ℝ)) : ℝ) •
        (ψ (centerSeq n + tauSeq n) - ψ (centerSeq n)) := by
  rw [counterexampleDistribution_apply, tsum_eq_single n]
  · rw [counterexampleTerm, smul_apply, shifted_mkGrid_local_dipole n ψ hsupp]
  · intro p hpn
    have hdisj := disjoint_shifted_mkGrid_of_ne hpn
    rw [TemperedDistribution.distSupport_def] at hdisj
    rw [counterexampleTerm, smul_apply,
      TemperedDistribution.apply_eq_zero_of_disjoint_dsupport (hdisj.mono_right hsupp).symm,
      smul_zero]

/-- The crystalline measure `counterexampleDistribution` is not a Fourier quasicrystal
(`main.tex` Theorem 1, lines 106–108 and 320–321). -/
theorem not_isFourierQuasicrystal_counterexampleDistribution :
    ¬ counterexampleDistribution.IsFourierQuasicrystal := by
  intro hfq
  rw [TemperedDistribution.isFourierQuasicrystal_iff] at hfq
  have : counterexampleDistribution.variationMeasure.HasTemperateGrowth := hfq.2.1
  have hcryst := isCrystallineMeasure_counterexampleDistribution
  rw [TemperedDistribution.isCrystallineMeasure_iff] at hcryst
  obtain ⟨φ, hunbdd⟩ := unbounded_fourier_conv_of_dipole_seq
    tauSeq_pos tauSeq_tendsto_zero centerSeq_tendsto_atTop
    log_tauSeq_div_log_centerSeq_tendsto_atBot
    counterexampleDistribution_local_dipole
  exact hunbdd (bounded_fourier_conv_of_discrete_temperate hcryst.1 φ)

/-- **Main Theorem (`main.tex` lines 106–108)**: there exists a crystalline measure on `ℝ`
that is not a Fourier quasicrystal. -/
theorem exists_crystallineMeasure_not_fourierQuasicrystal :
    ∃ μ : 𝓢'(ℝ, ℂ), μ.IsCrystallineMeasure ∧ ¬ μ.IsFourierQuasicrystal :=
  ⟨counterexampleDistribution, isCrystallineMeasure_counterexampleDistribution,
    not_isFourierQuasicrystal_counterexampleDistribution⟩

/-- **Remark (`main.tex` lines 324–327)**: `𝓕 counterexampleDistribution` is a crystalline
measure admitting a Schwartz function `φ : 𝓢(ℝ, ℂ)` for which `t ↦ ((𝓕 μ) * φ)(t)` is
unbounded on `ℝ` (hence not Bohr almost periodic). -/
theorem fourier_counterexample_crystalline_unbounded_conv :
    (𝓕 counterexampleDistribution).IsCrystallineMeasure ∧
      ∃ φ : 𝓢(ℝ, ℂ),
        ¬ BddAbove (Set.range fun t : ℝ ↦
          ‖TemperedDistribution.schwartzConv (𝓕 counterexampleDistribution) φ t‖) :=
  ⟨isCrystallineMeasure_counterexampleDistribution.fourier,
    unbounded_fourier_conv_of_dipole_seq
      tauSeq_pos tauSeq_tendsto_zero centerSeq_tendsto_atTop
      log_tauSeq_div_log_centerSeq_tendsto_atBot
      counterexampleDistribution_local_dipole⟩

end

end

end Papers.arxiv_2401_01121
