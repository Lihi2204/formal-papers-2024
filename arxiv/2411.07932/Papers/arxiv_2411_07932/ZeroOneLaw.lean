module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seongmin Kim, "Inhomogeneous
   Khintchine–Groshev theorem without monotonicity", arXiv:2411.07932,
   https://arxiv.org/abs/2411.07932, DOI: https://doi.org/10.1112/blms.70114. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import PaperLib.Dynamics.ToralMixing.KatznelsonDiophantine
public import PaperLib.NumberTheory.DiophantineApproximation.Metric.Inhomogeneous

/-!
# Zero-One Law for Inhomogeneous Metric Diophantine Approximation with Rational Shift

This module establishes the a priori zero-one law for multivariate and univariate inhomogeneous
Khintchine–Groshev sets with a rational inhomogeneous parameter
`y ∈ ℚ^m` (Section 4.2, Theorem 6 of `KG.tex`), using:

1. **Canonical reduced common-denominator normalization** (`exists_reduced_rat_vec`): any rational
   vector `y : Fin m → ℚ` admits `a : Fin m → ℤ` and `b : ℕ` with `0 < b`,
   `Nat.gcd (Int.vecGcd a) b = 1`, and `(y j : ℝ) = (a j : ℝ) / (b : ℝ)` for all `j`.
2. **Ergodicity of integer dilation on the torus** (`ergodic_scalar_matrixEndomorphism`): for every
   `l ≥ 2`, multiplication by `l` on `UnitAddTorus (Fin n × Fin m)` is ergodic with respect to Haar
   `volume`, deduced from `UnitAddTorus.ergodic_matrixEndomorphism_iff_no_periodic_dual`.
3. **Zero-one law for rational inhomogeneous shifts**
   (`volume_inhomApproximableSetMultivariate_eq_zero_or_one_of_div`,
   `volume_inhomApproximableSetMultivariate_eq_zero_or_one_of_rat`,
   `volume_inhomApproximableSet_eq_zero_or_one_of_rat`): for every `n : ℕ`, `0 < m`, rational target
   `y`, and nonnegative multivariate approximating function `Ψ : (Fin n → ℤ) → ℝ`, the Lebesgue
   measure of `DiophantineApproximation.inhomApproximableSetMultivariate n m y Ψ` is `0` or `1`.

## Main declarations

- `Papers.«arxiv-2411.07932».exists_reduced_rat_vec`
- `Papers.«arxiv-2411.07932».ergodic_scalar_matrixEndomorphism`
- `Papers.«arxiv-2411.07932».prob_eq_zero_or_one_of_subset_preimage`
- `Papers.«arxiv-2411.07932».volume_inhomApproximableSetMultivariate_eq_zero_or_one_of_div`
- `Papers.«arxiv-2411.07932».volume_inhomApproximableSetMultivariate_eq_zero_or_one_of_rat`
- `Papers.«arxiv-2411.07932».volume_inhomApproximableSet_eq_zero_or_one_of_rat`

## Source correspondence

Corresponds to Section 4.2 of `KG.tex`:
- `\label{thm6}`:
  `Papers.«arxiv-2411.07932».volume_inhomApproximableSetMultivariate_eq_zero_or_one_of_div`,
  `Papers.«arxiv-2411.07932».volume_inhomApproximableSetMultivariate_eq_zero_or_one_of_rat`,
  `Papers.«arxiv-2411.07932».volume_inhomApproximableSet_eq_zero_or_one_of_rat`.
-/

@[expose] public section

open Matrix MeasureTheory Set

namespace Papers.arxiv_2411_07932

open DiophantineApproximation

/-! ### 1. Canonical Reduced Common-Denominator Form for Rational Vectors -/

/-- Every rational vector `y : Fin m → ℚ` can be written with a common positive denominator `b` and
numerator vector `a : Fin m → ℤ` satisfying `Nat.gcd (Int.vecGcd a) b = 1` and
`(y j : ℝ) = (a j : ℝ) / (b : ℝ)` for every `j : Fin m`. -/
theorem exists_reduced_rat_vec {m : ℕ} (y : Fin m → ℚ) :
    ∃ (a : Fin m → ℤ) (b : ℕ), 0 < b ∧ Nat.gcd (Int.vecGcd a) b = 1 ∧
      ∀ j : Fin m, (y j : ℝ) = (a j : ℝ) / (b : ℝ) := by
  let B : ℕ := ∏ j : Fin m, (y j).den
  have hB_pos : 0 < B := Finset.prod_pos fun j _ ↦ (y j).den_pos
  have hdvdB (j : Fin m) : (y j).den ∣ B := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
  let A : Fin m → ℤ := fun j ↦ (y j).num * ((B / (y j).den : ℕ) : ℤ)
  let g : ℕ := Nat.gcd (Int.vecGcd A) B
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ hB_pos
  have hg_dvd_B : g ∣ B := Nat.gcd_dvd_right _ _
  have hg_dvd_A (j : Fin m) : (g : ℤ) ∣ A j :=
    (Int.ofNat_dvd.mpr (Nat.gcd_dvd_left _ _)).trans (Int.vecGcd_dvd_apply A j)
  let a : Fin m → ℤ := fun j ↦ A j / (g : ℤ)
  let b : ℕ := B / g
  have hb_pos : 0 < b := Nat.div_pos (Nat.le_of_dvd hB_pos hg_dvd_B) hg_pos
  have hga : g • a = A := funext fun j ↦ by
    simpa only [Pi.smul_apply, nsmul_eq_mul, a] using Int.mul_ediv_cancel' (hg_dvd_A j)
  have hvec : g * Int.vecGcd a = Int.vecGcd A := by
    rw [← Int.vecGcd_smul_nat, hga]
  have hcop : Nat.gcd (Int.vecGcd a) b = 1 := by
    have hmul : g * Nat.gcd (Int.vecGcd a) b = g := by
      rw [← Nat.gcd_mul_left, hvec, Nat.mul_div_cancel' hg_dvd_B]
    exact Nat.eq_of_mul_eq_mul_left hg_pos (hmul.trans (mul_one g).symm)
  refine ⟨a, b, hb_pos, hcop, fun j ↦ ?_⟩
  have hden_ne : ((y j).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (y j).den_nz
  have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
  have hg_ne : (g : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hg_pos.ne'
  have hA_eq : (A j : ℝ) = (g : ℝ) * (a j : ℝ) := by
    have := congrFun hga j
    simp only [Pi.smul_apply, nsmul_eq_mul] at this
    exact_mod_cast this.symm
  have hB_eq : (B : ℝ) = (g : ℝ) * (b : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' hg_dvd_B).symm
  have hBj_eq : (B : ℝ) = ((y j).den : ℝ) * ((B / (y j).den : ℕ) : ℝ) := by
    exact_mod_cast (Nat.mul_div_cancel' (hdvdB j)).symm
  rw [Rat.cast_def]
  have hAB : ((y j).num : ℝ) / ((y j).den : ℝ) = (A j : ℝ) / (B : ℝ) := by
    rw [div_eq_div_iff hden_ne hB_ne]
    simp only [A, Int.cast_mul, Int.cast_natCast]
    rw [hBj_eq]
    ring
  rw [hAB, hA_eq, hB_eq, mul_div_mul_left _ _ hg_ne]

/-! ### 2. Ergodicity of Integer Scalar Dilation on the Unit Torus -/

/-- Multiplication by an integer `l ≥ 2` on `UnitAddTorus (Fin n × Fin m)` is ergodic with respect
to Haar `volume`. -/
theorem ergodic_scalar_matrixEndomorphism {n m l : ℕ} (hl : 2 ≤ l) :
    Ergodic
      (UnitAddTorus.matrixEndomorphism
        ((l : ℤ) • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℤ)))
      (volume : Measure (UnitAddTorus (Fin n × Fin m))) := by
  set T : Matrix (Fin n × Fin m) (Fin n × Fin m) ℤ := (l : ℤ) • 1
  have hl_pos : (1 : ℤ) < (l : ℤ) := by omega
  have hdet : T.det ≠ 0 := by
    simp only [T, Matrix.det_smul, Matrix.det_one, mul_one]
    exact pow_ne_zero _ (by omega)
  rw [UnitAddTorus.ergodic_matrixEndomorphism_iff_no_periodic_dual hdet]
  intro k hk r hr hfix
  obtain ⟨ij, hij⟩ : ∃ ij : Fin n × Fin m, k ij ≠ 0 := by
    by_contra hall
    push Not at hall
    exact hk (funext hall)
  have hpow : Tᵀ ^ r = ((l : ℤ) ^ r) • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℤ) := by
    simp only [T, Matrix.transpose_smul, Matrix.transpose_one, smul_pow, one_pow]
  have hcoord : (l : ℤ) ^ r * k ij = k ij := by
    have := congrFun hfix ij
    simpa only [hpow, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] using this
  have hlr : (1 : ℤ) < (l : ℤ) ^ r := one_lt_pow₀ hl_pos hr.ne'
  have h1 : (l : ℤ) ^ r = 1 := mul_right_cancel₀ hij (by simpa using hcoord)
  omega

/-- On a probability space, a measurable set `S` satisfying `S ⊆ T ⁻¹' S` for an ergodic map `T`
has measure `0` or `1`. -/
theorem prob_eq_zero_or_one_of_subset_preimage {α : Type*} [MeasurableSpace α]
    {T : α → α} {μ : Measure α} [IsProbabilityMeasure μ] (hT : Ergodic T μ)
    {S : Set α} (hS : MeasurableSet S) (hsub : S ⊆ T ⁻¹' S) :
    μ S = 0 ∨ μ S = 1 := by
  have hpre_eq : μ (T ⁻¹' S) = μ S := hT.measure_preimage hS.nullMeasurableSet
  have hae : S =ᵐ[μ] T ⁻¹' S :=
    ae_eq_of_subset_of_measure_ge hsub hpre_eq.le hS.nullMeasurableSet (measure_ne_top μ (T ⁻¹' S))
  exact hT.prob_eq_zero_or_one hS.nullMeasurableSet hae.symm

/-! ### 3. Zero-One Law for Rational Inhomogeneous Parameter -/

private lemma isProbabilityMeasure_volume_unitAddTorus (ι : Type*) [Fintype ι] :
    IsProbabilityMeasure (volume : Measure (UnitAddTorus ι)) := by
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  infer_instance

private lemma norm_nsmul_unitAddCircle_le (l : ℕ) (x : UnitAddCircle) :
    ‖l • x‖ ≤ (l : ℝ) * ‖x‖ := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [succ_nsmul, Nat.cast_succ, add_mul, one_mul]
    exact (norm_add_le _ _).trans (add_le_add ih le_rfl)

private lemma matrixEndomorphism_scalar_apply {n m : ℕ} (l : ℕ)
    (z : UnitAddTorus (Fin n × Fin m)) (ij : Fin n × Fin m) :
    UnitAddTorus.matrixEndomorphism
        ((l : ℤ) • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℤ)) z ij =
      l • z ij := by
  rw [UnitAddTorus.matrixEndomorphism_apply]
  have hterm (p : Fin n × Fin m) :
      (((l : ℤ) • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℤ)) ij p) • z p =
        if ij = p then l • z ij else 0 := by
    by_cases h : ij = p
    · subst h
      simp [Matrix.smul_apply, natCast_zsmul]
    · simp [Matrix.smul_apply, Matrix.one_apply_ne h, h]
  simp_rw [hterm]
  simp

private lemma torusLinearForm_scalar_matrixEndomorphism {n m : ℕ} (l : ℕ) (q : Fin n → ℤ)
    (z : UnitAddTorus (Fin n × Fin m)) (j : Fin m) :
    torusLinearForm q
        (UnitAddTorus.matrixEndomorphism
          ((l : ℤ) • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℤ)) z) j =
      l • torusLinearForm q z j := by
  rw [torusLinearForm_apply, torusLinearForm_apply, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [matrixEndomorphism_scalar_apply, smul_comm]

private lemma nsmul_rat_unitAddCircle_eq (a : ℤ) {b : ℕ} (hb : 0 < b) :
    (b + 1) • (((a : ℝ) / (b : ℝ) : ℝ) : UnitAddCircle) =
      (((a : ℝ) / (b : ℝ) : ℝ) : UnitAddCircle) := by
  have hb_ne : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hb.ne'
  rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
  have hsplit : ((b + 1 : ℕ) : ℝ) * ((a : ℝ) / (b : ℝ)) = (a : ℝ) / (b : ℝ) + (a : ℝ) := by
    push_cast
    field_simp [hb_ne]
    ring
  rw [hsplit, QuotientAddGroup.mk_add]
  have ha0 : ((a : ℝ) : UnitAddCircle) = 0 := by
    have : (a : ℝ) = a • (1 : ℝ) := by simp
    rw [this, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, smul_zero]
  rw [ha0, add_zero]

private lemma dist_torusLinearForm_scalar_le {n m : ℕ} (a : Fin m → ℤ) {b : ℕ} (hb : 0 < b)
    (q : Fin n → ℤ) (z : UnitAddTorus (Fin n × Fin m)) (j : Fin m) :
    dist (torusLinearForm q
        (UnitAddTorus.matrixEndomorphism
          (((b + 1 : ℕ) : ℤ) • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℤ)) z) j)
        (((a j : ℝ) / (b : ℝ) : ℝ) : UnitAddCircle) ≤
      ((b + 1 : ℕ) : ℝ) *
        dist (torusLinearForm q z j) (((a j : ℝ) / (b : ℝ) : ℝ) : UnitAddCircle) := by
  rw [torusLinearForm_scalar_matrixEndomorphism]
  conv_lhs => rw [← nsmul_rat_unitAddCircle_eq (a j) hb]
  rw [dist_eq_norm, dist_eq_norm, ← smul_sub]
  exact norm_nsmul_unitAddCircle_le (b + 1) _

private lemma volume_eq_one_of_infinite_half_lt {n m : ℕ} (y : Fin m → ℝ)
    {Ψ : (Fin n → ℤ) → ℝ} (hinf : {q : Fin n → ℤ | q ≠ 0 ∧ (1 / 2 : ℝ) < Ψ q}.Infinite) :
    volume (inhomApproximableSetMultivariate n m y Ψ) = 1 := by
  have heq : inhomApproximableSetMultivariate n m y Ψ =
      unitCube (Fin n × Fin m) := by
    refine Subset.antisymm (inhomApproximableSetMultivariate_subset_unitCube n m y Ψ) ?_
    rw [inhomApproximableSetMultivariate_eq_shellLimsup]
    intro x hx
    rw [ProbabilityTheory.mem_shellLimsup]
    intro Q
    let B : Finset (Fin n → ℤ) := (Finset.range (Q + 1)).biUnion (Int.shellFinset (Fin n))
    obtain ⟨q, ⟨_, hq_half⟩, hq_notB⟩ := (hinf.sdiff B.finite_toSet).nonempty
    have hge : Q + 1 ≤ Int.supNorm q := by
      by_contra hlt
      exact hq_notB (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr
        ⟨Int.supNorm q, Finset.mem_range.mpr (by omega), Int.mem_shellFinset.mpr rfl⟩))
    refine ⟨Int.supNorm q, hge, q, Int.mem_shellFinset.mpr rfl, ?_⟩
    rwa [inhomLinearFormSet_eq_unitCube_of_half_lt y q hq_half]
  rw [heq, volume_unitCube]

private lemma tendsto_div_supNorm_of_finite_half_lt {n : ℕ} {Ψ : (Fin n → ℤ) → ℝ}
    (hfin : {q : Fin n → ℤ | q ≠ 0 ∧ (1 / 2 : ℝ) < Ψ q}.Finite) :
    ∀ ε > 0, ∃ Q : ℕ, ∀ q : Fin n → ℤ, Q ≤ Int.supNorm q → Ψ q / (Int.supNorm q : ℝ) < ε := by
  intro ε hε
  let M : ℕ := hfin.toFinset.sup Int.supNorm
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / (2 * ε))
  refine ⟨max (M + 1) (max N 1), fun q hq ↦ ?_⟩
  have hqM : M < Int.supNorm q := by omega
  have hqN : N ≤ Int.supNorm q := by omega
  have hq1 : 1 ≤ Int.supNorm q := by omega
  have hq0 : q ≠ 0 := fun h0 ↦ by rw [h0, Int.supNorm_zero] at hq1; omega
  have hΨ_le : Ψ q ≤ 1 / 2 := by
    by_contra hgt
    push Not at hgt
    have hle : Int.supNorm q ≤ M :=
      Finset.le_sup (f := Int.supNorm) (hfin.mem_toFinset.mpr ⟨hq0, hgt⟩)
    omega
  have hsup_pos : (0 : ℝ) < (Int.supNorm q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hlt_sup : 1 / (2 * ε) < (Int.supNorm q : ℝ) :=
    hN.trans_le (by exact_mod_cast hqN)
  have hhalf_lt : (1 / 2 : ℝ) < ε * (Int.supNorm q : ℝ) := by
    have h1 := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * ε)).mp hlt_sup
    linarith
  exact (div_lt_iff₀ hsup_pos).mpr (hΨ_le.trans_lt (by linarith))

/-- **Zero-one law for multivariate inhomogeneous approximation with rational target**: for
`0 < m`, numerator vector `a : Fin m → ℤ`, positive denominator `b : ℕ`, and nonnegative
multivariate approximation function `Ψ : (Fin n → ℤ) → ℝ`, the Lebesgue measure of
`DiophantineApproximation.inhomApproximableSetMultivariate n m (fun j ↦ (a j : ℝ) / (b : ℝ)) Ψ` is
`0` or `1`. -/
theorem volume_inhomApproximableSetMultivariate_eq_zero_or_one_of_div {n m : ℕ} (hm : 0 < m)
    (a : Fin m → ℤ) {b : ℕ} (hb : 0 < b) {Ψ : (Fin n → ℤ) → ℝ}
    (hΨ_nonneg : ∀ q, q ≠ 0 → 0 ≤ Ψ q) :
    volume (inhomApproximableSetMultivariate n m (fun j ↦ (a j : ℝ) / (b : ℝ)) Ψ) = 0 ∨
      volume (inhomApproximableSetMultivariate n m (fun j ↦ (a j : ℝ) / (b : ℝ)) Ψ) =
        1 := by
  let y : Fin m → ℝ := fun j ↦ (a j : ℝ) / (b : ℝ)
  by_cases hinf : {q : Fin n → ℤ | q ≠ 0 ∧ (1 / 2 : ℝ) < Ψ q}.Infinite
  · exact Or.inr (volume_eq_one_of_infinite_half_lt y hinf)
  · have hfin : {q : Fin n → ℤ | q ≠ 0 ∧ (1 / 2 : ℝ) < Ψ q}.Finite := Set.not_infinite.mp hinf
    have htendsto := tendsto_div_supNorm_of_finite_half_lt hfin
    let F : Set (Fin n × Fin m → ℝ) :=
      ⋃ k : ℕ, inhomApproximableSetMultivariate n m y (fun q ↦ ((k + 1 : ℕ) : ℝ) * Ψ q)
    have hvolF : volume F = volume (inhomApproximableSetMultivariate n m y Ψ) :=
      volume_iUnion_natCast_mul_inhomApproximableSetMultivariate_eq hm y hΨ_nonneg htendsto
    let torBall (q : Fin n → ℤ) (δ : ℝ) : Set (UnitAddTorus (Fin n × Fin m)) :=
      torusLinearForm q ⁻¹'
        Set.univ.pi (fun j : Fin m ↦ Metric.ball (y j : UnitAddCircle) δ)
    let FT : Set (UnitAddTorus (Fin n × Fin m)) :=
      ⋃ k : ℕ, ProbabilityTheory.shellLimsup (Int.shellFinset (Fin n))
        (fun q ↦ torBall q (((k + 1 : ℕ) : ℝ) * Ψ q))
    have htorBall_meas (q : Fin n → ℤ) (δ : ℝ) : MeasurableSet (torBall q δ) :=
      (MeasurableSet.univ_pi fun _ ↦ Metric.isOpen_ball.measurableSet).preimage
        (measurable_torusLinearForm q)
    have hFT_meas : MeasurableSet FT :=
      MeasurableSet.iUnion fun k ↦
        ProbabilityTheory.measurableSet_shellLimsup fun _ _ q _ ↦ htorBall_meas q _
    have hF_eq : F = toUnitAddTorus (Fin n × Fin m) ⁻¹' FT ∩
        unitCube (Fin n × Fin m) := by
      ext x
      simp only [F, FT, mem_iUnion, mem_inter_iff, mem_preimage]
      simp_rw [inhomApproximableSetMultivariate_eq_shellLimsup,
        ProbabilityTheory.mem_shellLimsup, inhomLinearFormSet_eq_preimage_torusBall]
      constructor
      · rintro ⟨k, hk⟩
        obtain ⟨_, _, _, _, hx_cube, _⟩ := hk 0
        refine ⟨⟨k, fun Q ↦ ?_⟩, hx_cube⟩
        obtain ⟨r, hr, q, hq, _, hball⟩ := hk Q
        refine ⟨r, hr, q, hq, ?_⟩
        simpa only [torBall, mem_preimage, toUnitAddTorus_realLinearForm] using hball
      · rintro ⟨⟨k, hk⟩, hx_cube⟩
        refine ⟨k, fun Q ↦ ?_⟩
        obtain ⟨r, hr, q, hq, hball⟩ := hk Q
        refine ⟨r, hr, q, hq, hx_cube, ?_⟩
        simpa only [torBall, mem_preimage, toUnitAddTorus_realLinearForm] using hball
    have hvol_eq : volume F = (volume : Measure (UnitAddTorus (Fin n × Fin m))) FT := by
      rw [hF_eq, ← Measure.restrict_apply (hFT_meas.preimage (measurable_toUnitAddTorus _)),
        (measurePreserving_toUnitAddTorus_unitCube (Fin n × Fin m)).measure_preimage
          hFT_meas.nullMeasurableSet]
    let l : ℕ := b + 1
    let Tl : UnitAddTorus (Fin n × Fin m) → UnitAddTorus (Fin n × Fin m) :=
      UnitAddTorus.matrixEndomorphism ((l : ℤ) • (1 : Matrix (Fin n × Fin m) (Fin n × Fin m) ℤ))
    have hsub : FT ⊆ Tl ⁻¹' FT := by
      intro z hz
      simp only [FT, mem_preimage, mem_iUnion, ProbabilityTheory.mem_shellLimsup] at hz ⊢
      obtain ⟨k, hk⟩ := hz
      refine ⟨(k + 1) * l - 1, fun Q ↦ ?_⟩
      obtain ⟨r, hr, q, hq, hball⟩ := hk Q
      refine ⟨r, hr, q, hq, ?_⟩
      simp only [torBall, mem_preimage, mem_univ_pi, Metric.mem_ball] at hball ⊢
      intro j
      have hpos : 0 < (k + 1) * l := Nat.mul_pos (Nat.succ_pos k) (Nat.succ_pos b)
      have hcast : (((k + 1) * l - 1 + 1 : ℕ) : ℝ) = ((l : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) := by
        rw [Nat.sub_add_cancel hpos, Nat.cast_mul, mul_comm]
      rw [hcast, mul_assoc]
      exact (dist_torusLinearForm_scalar_le a hb q z j).trans_lt
        (mul_lt_mul_of_pos_left (hball j) (Nat.cast_pos.mpr (Nat.succ_pos b)))
    have : IsProbabilityMeasure (volume : Measure (UnitAddTorus (Fin n × Fin m))) :=
      isProbabilityMeasure_volume_unitAddTorus (Fin n × Fin m)
    have herg : Ergodic Tl (volume : Measure (UnitAddTorus (Fin n × Fin m))) :=
      ergodic_scalar_matrixEndomorphism (by omega : 2 ≤ l)
    rw [← hvolF, hvol_eq]
    exact prob_eq_zero_or_one_of_subset_preimage herg hFT_meas hsub

/-- **Zero-one law for multivariate inhomogeneous approximation with a rational shift**: for
`0 < m`, any rational vector `y : Fin m → ℚ`, and any nonnegative `Ψ : (Fin n → ℤ) → ℝ`, the
Lebesgue measure of
`DiophantineApproximation.inhomApproximableSetMultivariate n m (fun j ↦ (y j : ℝ)) Ψ` is `0` or
`1`. -/
theorem volume_inhomApproximableSetMultivariate_eq_zero_or_one_of_rat {n m : ℕ} (hm : 0 < m)
    (y : Fin m → ℚ) {Ψ : (Fin n → ℤ) → ℝ} (hΨ_nonneg : ∀ q, q ≠ 0 → 0 ≤ Ψ q) :
    volume (inhomApproximableSetMultivariate n m (fun j ↦ (y j : ℝ)) Ψ) = 0 ∨
      volume (inhomApproximableSetMultivariate n m (fun j ↦ (y j : ℝ)) Ψ) = 1 := by
  obtain ⟨a, b, hb, _, hy⟩ := exists_reduced_rat_vec y
  have hy_fun : (fun j : Fin m ↦ (y j : ℝ)) = fun j ↦ (a j : ℝ) / (b : ℝ) := funext hy
  rw [hy_fun]
  exact volume_inhomApproximableSetMultivariate_eq_zero_or_one_of_div hm a hb hΨ_nonneg

/-- **Univariate zero-one law for rational inhomogeneous shifts**: for `0 < m`, any rational
vector `y : Fin m → ℚ`, and any `ψ : ℕ → ℝ` nonnegative on positive integers, the Lebesgue measure
of `DiophantineApproximation.inhomApproximableSet n m (fun j ↦ (y j : ℝ)) ψ` is `0` or `1`. -/
theorem volume_inhomApproximableSet_eq_zero_or_one_of_rat {n m : ℕ} (hm : 0 < m)
    (y : Fin m → ℚ) {ψ : ℕ → ℝ} (hψ_nonneg : ∀ q, 1 ≤ q → 0 ≤ ψ q) :
    volume (inhomApproximableSet n m (fun j ↦ (y j : ℝ)) ψ) = 0 ∨
      volume (inhomApproximableSet n m (fun j ↦ (y j : ℝ)) ψ) = 1 := by
  rw [inhomApproximableSet_def]
  exact volume_inhomApproximableSetMultivariate_eq_zero_or_one_of_rat hm y
    fun q hq ↦ hψ_nonneg _ (Int.supNorm_pos_of_ne_zero hq)

end Papers.arxiv_2411_07932
