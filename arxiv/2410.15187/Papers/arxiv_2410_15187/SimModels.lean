module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dhrubajyoti Ghosh, Tucker McElroy,
   Soumendra Lahiri, "Polyspectral Mean Estimation of General Nonlinear Processes",
   arXiv:2410.15187 (v1, arXiv:2410.15187v1), https://arxiv.org/abs/2410.15187. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/
public import Papers.arxiv_2410_15187.SimInnovations
public import PaperLib.Statistics.TimeSeries.ARMAFilter

import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Sections 5.1 & 5.2 AR(2) and ARMA(2,1) Simulation Models (`arXiv:2410.15187v1`)

Formalizes the linear simulation processes from Sections 5.1 and 5.2 of `arXiv:2410.15187v1`
under standard Lean axioms:
- `ar2Poly`, `arma21MAPoly`, `ar2Filter`, `arma21Filter`, Lyapunov stability of `ar2Companion`,
  exact difference equations (`ar2_difference_ae`, `arma21_difference_ae`), transfer functions
  and nonvanishing on `ℝ`, `HasAssumptionA`, spectral/bispectral/trispectral densities for
  `Exp(1) - 1` and `χ²_4 - 4` innovations, and `κ_4 = 6 ≠ 9` at `θ = 0`
  (`ar2_trispectrum_zero_ne_nine`, `arma21_trispectrum_zero_ne_nine`).
-/

@[expose] public section
namespace Papers.arxiv_2410_15187
open Complex Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Nat Topology
open TauCeti.Probability

/-! ### Sections 5.1 & 5.2: AR(2) and ARMA(2,1) Processes -/
section AR2AndARMA21

/-- Autoregressive polynomial `ϕ(z) = 1 - z + 0.9 z^2` of Sections 5.1 and 5.2. -/
noncomputable def ar2Poly : Polynomial ℝ := 1 - Polynomial.X + (9 / 10 : ℝ) • Polynomial.X ^ 2
theorem ar2Poly_def : ar2Poly = 1 - Polynomial.X + (9 / 10 : ℝ) • Polynomial.X ^ 2 := rfl

/-- Moving-average polynomial `θ(z) = 1 + 0.8 z` of Section 5.2. -/
noncomputable def arma21MAPoly : Polynomial ℝ := 1 + (4 / 5 : ℝ) • Polynomial.X
theorem arma21MAPoly_def : arma21MAPoly = 1 + (4 / 5 : ℝ) • Polynomial.X := rfl

/-- Causal linear filter `ψ_j` of the AR(2) process `X_t - X_{t-1} + 0.9 X_{t-2} = ε_t`. -/
noncomputable def ar2Filter (j : ℤ) : ℝ :=
  if 0 ≤ j then armaTransferCoeff ar2Poly 1 j.toNat else 0
theorem ar2Filter_def :
    ar2Filter = fun j : ℤ ↦ if 0 ≤ j then armaTransferCoeff ar2Poly 1 j.toNat else 0 := rfl
theorem ar2Filter_apply (j : ℤ) :
    ar2Filter j = if 0 ≤ j then armaTransferCoeff ar2Poly 1 j.toNat else 0 := rfl

/-- Causal linear filter `ψ_j` of the ARMA(2,1) process
`X_t - X_{t-1} + 0.9 X_{t-2} = ε_t + 0.8 ε_{t-1}`. -/
noncomputable def arma21Filter (j : ℤ) : ℝ :=
  if 0 ≤ j then armaTransferCoeff ar2Poly arma21MAPoly j.toNat else 0
theorem arma21Filter_def :
    arma21Filter = fun j : ℤ ↦
      if 0 ≤ j then armaTransferCoeff ar2Poly arma21MAPoly j.toNat else 0 := rfl
theorem arma21Filter_apply (j : ℤ) :
    arma21Filter j = if 0 ≤ j then armaTransferCoeff ar2Poly arma21MAPoly j.toNat else 0 := rfl

/-- `2 × 2` companion matrix `H = [[1, -9/10], [1, 0]]` for `ϕ(z) = 1 - z + 0.9 z^2`. -/
noncomputable def ar2Companion : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then 1 else (-9 / 10 : ℝ)) else (if j = 0 then 1 else 0)
theorem ar2Companion_def :
    ar2Companion = Matrix.of fun i j : Fin 2 ↦
      if i = 0 then (if j = 0 then 1 else (-9 / 10 : ℝ)) else (if j = 0 then 1 else 0) := rfl
theorem ar2Companion_apply (i j : Fin 2) :
    ar2Companion i j =
      if i = 0 then (if j = 0 then 1 else (-9 / 10 : ℝ)) else (if j = 0 then 1 else 0) := rfl

/-- Exact Lyapunov quadratic form `Q(u, v) = u^2 - u v + (9/10) v^2` for `ar2Companion`. -/
noncomputable def ar2Lyapunov (u v : ℝ) : ℝ := u ^ 2 - u * v + (9 / 10 : ℝ) * v ^ 2
theorem ar2Lyapunov_def :
    ar2Lyapunov = fun u v : ℝ ↦ u ^ 2 - u * v + (9 / 10 : ℝ) * v ^ 2 := rfl
theorem ar2Lyapunov_apply (u v : ℝ) :
    ar2Lyapunov u v = u ^ 2 - u * v + (9 / 10 : ℝ) * v ^ 2 := rfl

private lemma ar2Companion_mulVec_zero (x : Fin 2 → ℝ) :
    ar2Companion.mulVec x 0 = x 0 - (9 / 10 : ℝ) * x 1 := by
  simp only [ar2Companion_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
  norm_num; ring

private lemma ar2Companion_mulVec_one (x : Fin 2 → ℝ) : ar2Companion.mulVec x 1 = x 0 := by
  simp only [ar2Companion_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply]
  norm_num

theorem ar2Lyapunov_mulVec (x : Fin 2 → ℝ) :
    ar2Lyapunov (ar2Companion.mulVec x 0) (ar2Companion.mulVec x 1) =
      (9 / 10 : ℝ) * ar2Lyapunov (x 0) (x 1) := by
  rw [ar2Lyapunov_apply, ar2Lyapunov_apply, ar2Companion_mulVec_zero, ar2Companion_mulVec_one]; ring

theorem ar2Lyapunov_bounds (u v : ℝ) :
    (1 / 4 : ℝ) * (u ^ 2 + v ^ 2) ≤ ar2Lyapunov u v ∧
      ar2Lyapunov u v ≤ 2 * (u ^ 2 + v ^ 2) := by
  rw [ar2Lyapunov_apply]
  exact ⟨by nlinarith [sq_nonneg (3 * u - 2 * v)], by nlinarith [sq_nonneg (2 * u + v)]⟩

theorem isExpStableMatrix_ar2Companion : IsExpStableMatrix ar2Companion := by
  rw [isExpStableMatrix_def]
  refine ⟨3, by norm_num, 19 / 20, ⟨by norm_num, by norm_num⟩, fun k i j ↦ ?_⟩
  let e : Fin 2 → Fin 2 → ℝ := fun col l ↦ if l = col then 1 else 0
  have hlyap : ∀ m : ℕ,
      ar2Lyapunov (((ar2Companion ^ m).mulVec (e j)) 0) (((ar2Companion ^ m).mulVec (e j)) 1) =
        (9 / 10 : ℝ) ^ m * ar2Lyapunov (e j 0) (e j 1) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ar2Lyapunov_mulVec, ih, pow_succ']; ring
  have he_norm : e j 0 ^ 2 + e j 1 ^ 2 = 1 := by fin_cases j <;> norm_num [e]
  have he_ij : ((ar2Companion ^ k).mulVec (e j)) i = (ar2Companion ^ k) i j := by
    fin_cases i <;> fin_cases j <;> simp [e, Matrix.mulVec, dotProduct]
  have h1 := (ar2Lyapunov_bounds (((ar2Companion ^ k).mulVec (e j)) 0)
    (((ar2Companion ^ k).mulVec (e j)) 1)).1
  have h2 := (ar2Lyapunov_bounds (e j 0) (e j 1)).2; rw [he_norm] at h2
  have h3 := hlyap k; have hp : (0 : ℝ) ≤ (9 / 10 : ℝ) ^ k := by positivity
  have hij2 : ((ar2Companion ^ k) i j) ^ 2 ≤
      (((ar2Companion ^ k).mulVec (e j)) 0) ^ 2 + (((ar2Companion ^ k).mulVec (e j)) 1) ^ 2 := by
    rw [← he_ij]; fin_cases i <;> simp [sq_nonneg]
  have hgeom : (9 / 10 : ℝ) ^ k ≤ ((19 / 20 : ℝ) ^ k) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  exact abs_le.mpr (abs_le_of_sq_le_sq' (by nlinarith) (by positivity))

private lemma ar2Poly_coeff :
    ar2Poly.coeff 0 = 1 ∧ ar2Poly.coeff 1 = -1 ∧ ar2Poly.coeff 2 = (9 / 10 : ℝ) ∧
      ∀ k : ℕ, 3 ≤ k → ar2Poly.coeff k = 0 :=
  ⟨by simp [ar2Poly_def, Polynomial.coeff_X, Polynomial.coeff_X_pow],
   by simp [ar2Poly_def, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow],
   by simp [ar2Poly_def, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow],
   fun k hk ↦ by
     simp [ar2Poly_def, Polynomial.coeff_one, Polynomial.coeff_X, Polynomial.coeff_X_pow,
       show k ≠ 0 by omega, show (1 : ℕ) ≠ k by omega, show k ≠ 2 by omega]⟩

private lemma ar2Poly_support_subset : ar2Poly.support ⊆ {0, 1, 2} := by
  intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton]
  by_contra h; push Not at h
  exact Polynomial.mem_support_iff.mp hk (ar2Poly_coeff.2.2.2 k (by omega))

private lemma arma21MAPoly_coeff :
    arma21MAPoly.coeff 0 = 1 ∧ arma21MAPoly.coeff 1 = (4 / 5 : ℝ) ∧
      ∀ k : ℕ, 2 ≤ k → arma21MAPoly.coeff k = 0 :=
  ⟨by simp [arma21MAPoly_def, Polynomial.coeff_X],
   by simp [arma21MAPoly_def, Polynomial.coeff_one, Polynomial.coeff_X],
   fun k hk ↦ by simp [arma21MAPoly_def, Polynomial.coeff_one, Polynomial.coeff_X,
     show k ≠ 0 by omega, show (1 : ℕ) ≠ k by omega]⟩

private lemma arma21MAPoly_support_subset : arma21MAPoly.support ⊆ {0, 1} := by
  intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton]
  by_contra h; push Not at h
  exact Polynomial.mem_support_iff.mp hk (arma21MAPoly_coeff.2.2 k (by omega))

private lemma armaTransferCoeff_ar2Poly_recurrence (D : Polynomial ℝ) (m : ℕ) :
    armaTransferCoeff ar2Poly D (m + 2) - armaTransferCoeff ar2Poly D (m + 1) +
      (9 / 10 : ℝ) * armaTransferCoeff ar2Poly D m = D.coeff (m + 2) := by
  obtain ⟨hc0, hc1, hc2, hcge3⟩ := ar2Poly_coeff
  have hconv := sum_coeff_mul_armaTransferCoeff (hc0 ▸ one_ne_zero) D (m + 2)
  have hsum3 :
      ∑ j ∈ Finset.range (m + 3), ar2Poly.coeff j * armaTransferCoeff ar2Poly D (m + 2 - j) =
        ar2Poly.coeff 0 * armaTransferCoeff ar2Poly D (m + 2) +
          ar2Poly.coeff 1 * armaTransferCoeff ar2Poly D (m + 1) +
          ar2Poly.coeff 2 * armaTransferCoeff ar2Poly D m := by
    rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 3),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m + 3),
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 2 < m + 3),
      Finset.sum_eq_zero fun j hj ↦ by rw [hcge3 j (Finset.mem_Ico.mp hj).1, zero_mul],
      add_zero, Nat.sub_zero, show m + 2 - 1 = m + 1 by omega, show m + 2 - 2 = m by omega]; ring
  rw [hsum3, hc0, hc1, hc2] at hconv; linarith

private lemma summable_int_pow_mul_abs_ar2Poly {D : Polynomial ℝ}
    (hD0 : D.coeff 0 = 1) (hDge2 : ∀ k : ℕ, 2 ≤ k → D.coeff k = 0) (r : ℕ) :
    Summable fun j : ℤ ↦ |(j : ℝ)| ^ r *
      |if 0 ≤ j then armaTransferCoeff ar2Poly D j.toNat else 0| := by
  obtain ⟨hc0, hc1, _, _⟩ := ar2Poly_coeff
  have hvec : ∀ m : ℕ,
      ((ar2Companion ^ m).mulVec ![1 + D.coeff 1, 1]) 0 = armaTransferCoeff ar2Poly D (m + 1) ∧
      ((ar2Companion ^ m).mulVec ![1 + D.coeff 1, 1]) 1 = armaTransferCoeff ar2Poly D m := by
    intro m; induction m with
    | zero =>
      have h0 : armaTransferCoeff ar2Poly D 0 = 1 := by rw [armaTransferCoeff_zero hc0, hD0]
      have hconv := sum_coeff_mul_armaTransferCoeff (hc0 ▸ one_ne_zero) D 1
      rw [Finset.sum_range_succ, Finset.sum_range_one, hc0, hc1, Nat.sub_zero, Nat.sub_self,
        h0] at hconv
      exact ⟨by simp; linarith, by simp [h0]⟩
    | succ m ih =>
      rw [pow_succ', ← Matrix.mulVec_mulVec, ar2Companion_mulVec_zero, ar2Companion_mulVec_one,
        ih.1, ih.2]
      have hrec := armaTransferCoeff_ar2Poly_recurrence D m
      rw [hDge2 (m + 2) (by omega)] at hrec; exact ⟨by linarith, rfl⟩
  have heq : ∀ k : ℕ, armaTransferCoeff ar2Poly D k =
      stateSpaceMarkov ar2Companion ![1 + D.coeff 1, 1] ![1, 0] k := by
    intro k; cases k with
    | zero => rw [armaTransferCoeff_zero hc0, hD0, stateSpaceMarkov_zero]
    | succ m =>
      rw [stateSpaceMarkov_succ]; simp only [dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero]
      exact (hvec m).1.symm
  obtain ⟨M, _, ρ, ⟨hρ0, hρ1⟩, hb⟩ :=
    isExpStableMatrix_ar2Companion.exists_stateSpaceMarkov_bound ![1 + D.coeff 1, 1] ![1, 0]
  have hgeom : Summable fun k : ℕ ↦ M * ((k : ℝ) ^ r * ρ ^ k) :=
    (summable_pow_mul_geometric_of_norm_lt_one r
      (by rwa [Real.norm_eq_abs, abs_of_pos hρ0])).mul_left M
  have hnat : Summable fun k : ℕ ↦ (k : ℝ) ^ r * |armaTransferCoeff ar2Poly D k| :=
    Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun k ↦
      mul_le_mul_of_nonneg_left ((heq k).symm ▸ hb k) (by positivity) |>.trans_eq (by ring)) hgeom
  rw [summable_int_iff_summable_nat_and_neg]
  refine ⟨by simpa [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _ : (0 : ℝ) ≤ _)] using hnat,
    ?_⟩
  rw [← summable_nat_add_iff 1]
  exact (summable_zero (α := ℝ)).congr fun n ↦ by
    rw [ite_eq_right (by omega : ¬ (0 ≤ -((n + 1 : ℕ) : ℤ)))]; simp

theorem summable_int_pow_mul_abs_ar2Filter (r : ℕ) :
    Summable fun j : ℤ ↦ |(j : ℝ)| ^ r * |ar2Filter j| := by
  simpa only [ar2Filter_def] using summable_int_pow_mul_abs_ar2Poly (D := 1)
    (by simp) (fun k hk ↦ by simp [Polynomial.coeff_one, show k ≠ 0 by omega]) r

theorem summable_abs_ar2Filter : Summable fun j : ℤ ↦ |ar2Filter j| := by
  simpa using summable_int_pow_mul_abs_ar2Filter 0

theorem summable_int_pow_mul_abs_arma21Filter (r : ℕ) :
    Summable fun j : ℤ ↦ |(j : ℝ)| ^ r * |arma21Filter j| := by
  simpa only [arma21Filter_def] using summable_int_pow_mul_abs_ar2Poly (D := arma21MAPoly)
    arma21MAPoly_coeff.1 arma21MAPoly_coeff.2.2 r

theorem summable_abs_arma21Filter : Summable fun j : ℤ ↦ |arma21Filter j| := by
  simpa using summable_int_pow_mul_abs_arma21Filter 0

private lemma polyLagFilter_ar2Poly_apply {Ω : Type*} (X : ℤ → Ω → ℝ) (t : ℤ) (ω : Ω) :
    polyLagFilter ar2Poly X t ω =
      X t ω - X (t - 1) ω + (9 / 10 : ℝ) * X (t - 2) ω := by
  rw [polyLagFilter_fun_apply, polyLagFilter_eq_sum_of_subset ar2Poly_support_subset]
  simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
    Finset.sum_pair (by decide : (1 : ℕ) ≠ 2), ar2Poly_coeff.1, ar2Poly_coeff.2.1,
    ar2Poly_coeff.2.2.1, Nat.cast_zero, sub_zero, Nat.cast_one, Nat.cast_ofNat, smul_eq_mul]
  ring

private lemma arma_difference_ae_aux {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (D : Polynomial ℝ)
    (hh : Summable fun j : ℤ ↦ |if 0 ≤ j then armaTransferCoeff ar2Poly D j.toNat else 0|)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (hεLp : MemLp (ε 0) 1 P) (t : ℤ) :
    ∀ᵐ ω ∂P,
      polyLagFilter ar2Poly
        (twoSidedLinearProcess
          (fun j : ℤ ↦ if 0 ≤ j then armaTransferCoeff ar2Poly D j.toNat else 0) ε) t ω =
        polyLagFilter D ε t ω := by
  have hh' : Summable fun j : ℕ ↦ |armaTransferCoeff ar2Poly D j| := by
    simpa using (summable_int_iff_summable_nat_and_neg.mp hh).1
  have hmeas : ∀ s : ℤ, AEStronglyMeasurable (ε s) P := fun s ↦
    (hε.identDistrib s).symm.aestronglyMeasurable_snd hεLp.aestronglyMeasurable
  have hae := polyLagFilter_causalLinearProcess_armaTransferCoeff_ae_of_eLpNorm_le le_rfl
    hεLp.eLpNorm_lt_top.ne (ar2Poly_coeff.1 ▸ one_ne_zero) (D := D) hh' hmeas
    (fun s ↦ ((hε.identDistrib s).eLpNorm_eq 1).le) t
  have hproc : twoSidedLinearProcess
      (fun j : ℤ ↦ if 0 ≤ j then armaTransferCoeff ar2Poly D j.toNat else 0) ε =
      causalLinearProcess (armaTransferCoeff ar2Poly D) ε := by
    ext s ω
    rw [twoSidedLinearProcess_eq_causalLinearProcess (fun j hj ↦ ite_eq_right (not_le.mpr hj))]
    simp
  rwa [hproc]

/-- Almost-sure AR(2) difference equation `X_t = X_{t-1} - 0.9 X_{t-2} + ε_t` (Section 5.1). -/
theorem ar2_difference_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (hεLp : MemLp (ε 0) 1 P)
    (t : ℤ) :
    ∀ᵐ ω ∂P, twoSidedLinearProcess ar2Filter ε t ω =
      twoSidedLinearProcess ar2Filter ε (t - 1) ω -
        (9 / 10 : ℝ) * twoSidedLinearProcess ar2Filter ε (t - 2) ω + ε t ω := by
  have hae := arma_difference_ae_aux 1 (by simpa [ar2Filter_def] using summable_abs_ar2Filter)
    hε hεLp t
  filter_upwards [hae] with ω hω
  rw [← ar2Filter_def, polyLagFilter_ar2Poly_apply, polyLagFilter_one] at hω; linarith

/-- Almost-sure ARMA(2,1) difference equation
`X_t - X_{t-1} + 0.9 X_{t-2} = ε_t + 0.8 ε_{t-1}` (Section 5.2). -/
theorem arma21_difference_ae {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (hεLp : MemLp (ε 0) 1 P)
    (t : ℤ) :
    ∀ᵐ ω ∂P, twoSidedLinearProcess arma21Filter ε t ω -
        twoSidedLinearProcess arma21Filter ε (t - 1) ω +
        (9 / 10 : ℝ) * twoSidedLinearProcess arma21Filter ε (t - 2) ω =
      ε t ω + (4 / 5 : ℝ) * ε (t - 1) ω := by
  have hae := arma_difference_ae_aux arma21MAPoly
    (by simpa [arma21Filter_def] using summable_abs_arma21Filter) hε hεLp t
  filter_upwards [hae] with ω hω
  rw [← arma21Filter_def, polyLagFilter_ar2Poly_apply, polyLagFilter_fun_apply,
    polyLagFilter_eq_sum_of_subset arma21MAPoly_support_subset] at hω
  simp only [Finset.sum_pair (by decide : (0 : ℕ) ≠ 1), arma21MAPoly_coeff.1,
    arma21MAPoly_coeff.2.1, Nat.cast_zero, sub_zero, Nat.cast_one, smul_eq_mul] at hω
  linarith

/-- Characteristic AR(2) trigonometric factor `ϕ(e^{-iξ}) = 1 - e^{-iξ} + 0.9 e^{-2iξ}`. -/
noncomputable def ar2CharTrig (ξ : ℝ) : ℂ :=
  1 - cexp (-I * (ξ : ℂ)) + (9 / 10 : ℂ) * cexp (-2 * I * (ξ : ℂ))
theorem ar2CharTrig_def :
    ar2CharTrig = fun ξ : ℝ ↦
      1 - cexp (-I * (ξ : ℂ)) + (9 / 10 : ℂ) * cexp (-2 * I * (ξ : ℂ)) := rfl
theorem ar2CharTrig_apply (ξ : ℝ) :
    ar2CharTrig ξ = 1 - cexp (-I * (ξ : ℂ)) + (9 / 10 : ℂ) * cexp (-2 * I * (ξ : ℂ)) := rfl

/-- MA(1) numerator trigonometric factor `θ(e^{-iξ}) = 1 + 0.8 e^{-iξ}` of Section 5.2. -/
noncomputable def arma21MATrig (ξ : ℝ) : ℂ := 1 + (4 / 5 : ℂ) * cexp (-I * (ξ : ℂ))
theorem arma21MATrig_def : arma21MATrig = fun ξ : ℝ ↦ 1 + (4 / 5 : ℂ) * cexp (-I * (ξ : ℂ)) := rfl
theorem arma21MATrig_apply (ξ : ℝ) : arma21MATrig ξ = 1 + (4 / 5 : ℂ) * cexp (-I * (ξ : ℂ)) := rfl

private lemma cexp_neg_I_mul_real (x : ℝ) :
    cexp (-I * (x : ℂ)) = (Real.cos x : ℂ) - (Real.sin x : ℂ) * I := by
  rw [show -I * (x : ℂ) = ((-x : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  ring

theorem normSq_ar2CharTrig (ξ : ℝ) :
    Complex.normSq (ar2CharTrig ξ) =
      281 / 100 - (19 / 5) * Real.cos ξ + (9 / 5) * Real.cos (2 * ξ) := by
  have h2 : cexp (-2 * I * (ξ : ℂ)) = cexp (-I * ((2 * ξ : ℝ) : ℂ)) := by
    congr 1; push_cast; ring
  have hre : (ar2CharTrig ξ).re = 1 - Real.cos ξ + (9 / 10) * Real.cos (2 * ξ) := by
    rw [ar2CharTrig_apply, h2, cexp_neg_I_mul_real, cexp_neg_I_mul_real]
    simp only [add_re, sub_re, one_re, ofReal_re, mul_re, I_re, mul_zero, ofReal_im, I_im,
      mul_one, sub_zero, show (9 / 10 : ℂ).re = 9 / 10 by norm_num,
      show (9 / 10 : ℂ).im = 0 by norm_num, zero_mul]
  have him : (ar2CharTrig ξ).im = Real.sin ξ - (9 / 10) * Real.sin (2 * ξ) := by
    rw [ar2CharTrig_apply, h2, cexp_neg_I_mul_real, cexp_neg_I_mul_real]
    simp only [add_im, sub_im, one_im, ofReal_im, mul_im, I_re, mul_zero, ofReal_re, I_im,
      mul_one, show (9 / 10 : ℂ).re = 9 / 10 by norm_num,
      show (9 / 10 : ℂ).im = 0 by norm_num, zero_mul]
    ring
  rw [Complex.normSq_apply, hre, him, Real.cos_two_mul, Real.sin_two_mul]
  have hpyth := Real.sin_sq_add_cos_sq ξ
  linear_combination (1 - 18 / 5 * Real.cos ξ + 81 / 25 * Real.cos ξ ^ 2) * hpyth

theorem normSq_ar2CharTrig_ge (ξ : ℝ) : (13 / 1800 : ℝ) ≤ Complex.normSq (ar2CharTrig ξ) := by
  rw [normSq_ar2CharTrig, Real.cos_two_mul]; nlinarith [sq_nonneg (36 * Real.cos ξ - 19)]

theorem ar2CharTrig_ne_zero (ξ : ℝ) : ar2CharTrig ξ ≠ 0 := by
  intro h; have h0 := congrArg Complex.normSq h; rw [Complex.normSq_zero] at h0
  linarith [normSq_ar2CharTrig_ge ξ]

theorem arma21MATrig_ne_zero (ξ : ℝ) : arma21MATrig ξ ≠ 0 := by
  intro h; rw [arma21MATrig_apply, add_eq_zero_iff_eq_neg] at h
  have hn := congrArg norm h
  rw [norm_one, norm_neg, norm_mul, Complex.norm_div, Complex.norm_ofNat, Complex.norm_ofNat,
    show -I * (ξ : ℂ) = ((-ξ : ℝ) : ℂ) * I by push_cast; ring, Complex.norm_exp_ofReal_mul_I,
    mul_one] at hn
  norm_num at hn

private lemma tsum_ar2_poly_eq (h : ℕ → ℝ) (z : ℂ) (h0 : h 0 = 1)
    (hrec : ∀ m : ℕ, h (m + 2) - h (m + 1) + (9 / 10 : ℝ) * h m = 0)
    (hsum : Summable fun k : ℕ ↦ (h k : ℂ) * z ^ k) :
    (1 - z + (9 / 10 : ℂ) * z ^ 2) * (∑' k : ℕ, (h k : ℂ) * z ^ k) =
      1 + ((h 1 - 1 : ℝ) : ℂ) * z := by
  have hs2 : Summable fun m : ℕ ↦ (h (m + 2) : ℂ) * z ^ (m + 2) :=
    hsum.comp_injective (add_left_injective 2)
  have hs1_nat : Summable fun m : ℕ ↦ (h (m + 1) : ℂ) * z ^ (m + 1) :=
    hsum.comp_injective (add_left_injective 1)
  have hs1 : Summable fun m : ℕ ↦ (h (m + 1) : ℂ) * z ^ (m + 2) :=
    (hs1_nat.mul_left z).congr fun m ↦ by rw [pow_succ']; ring
  have hs0 : Summable fun m : ℕ ↦ (h m : ℂ) * z ^ (m + 2) :=
    (hsum.mul_left (z ^ 2)).congr fun m ↦ by rw [pow_add]; ring
  have hS0 : (∑' k : ℕ, (h k : ℂ) * z ^ k) =
      (h 0 : ℂ) + (h 1 : ℂ) * z + ∑' m : ℕ, (h (m + 2) : ℂ) * z ^ (m + 2) := by
    rw [hsum.tsum_eq_zero_add, hs1_nat.tsum_eq_zero_add]; simp [add_assoc]
  have hS1 : z * (∑' k : ℕ, (h k : ℂ) * z ^ k) =
      (h 0 : ℂ) * z + ∑' m : ℕ, (h (m + 1) : ℂ) * z ^ (m + 2) := by
    rw [hsum.tsum_eq_zero_add, mul_add, ← tsum_mul_left]; congr 1
    · ring
    · exact tsum_congr fun m ↦ by rw [pow_succ']; ring
  have hS2 : z ^ 2 * (∑' k : ℕ, (h k : ℂ) * z ^ k) = ∑' m : ℕ, (h m : ℂ) * z ^ (m + 2) := by
    rw [← tsum_mul_left]; exact tsum_congr fun m ↦ by rw [pow_add]; ring
  have htail : (∑' m : ℕ, (h (m + 2) : ℂ) * z ^ (m + 2)) -
      (∑' m : ℕ, (h (m + 1) : ℂ) * z ^ (m + 2)) +
      (9 / 10 : ℂ) * (∑' m : ℕ, (h m : ℂ) * z ^ (m + 2)) = 0 := by
    rw [← hs2.tsum_sub hs1, ← tsum_mul_left, ← (hs2.sub hs1).tsum_add (hs0.mul_left _)]
    have h0fn : ∀ m : ℕ, (h (m + 2) : ℂ) * z ^ (m + 2) - (h (m + 1) : ℂ) * z ^ (m + 2) +
        (9 / 10 : ℂ) * ((h m : ℂ) * z ^ (m + 2)) = 0 := by
      intro m
      have hrecC : ((h (m + 2) - h (m + 1) + (9 / 10 : ℝ) * h m : ℝ) : ℂ) = 0 := by
        exact_mod_cast hrec m
      push_cast at hrecC; linear_combination z ^ (m + 2) * hrecC
    simp only [h0fn, tsum_zero]
  calc (1 - z + (9 / 10 : ℂ) * z ^ 2) * (∑' k : ℕ, (h k : ℂ) * z ^ k)
      = (∑' k : ℕ, (h k : ℂ) * z ^ k) - z * (∑' k : ℕ, (h k : ℂ) * z ^ k) +
          (9 / 10 : ℂ) * (z ^ 2 * (∑' k : ℕ, (h k : ℂ) * z ^ k)) := by ring
    _ = ((h 0 : ℂ) + ((h 1 : ℂ) - (h 0 : ℂ)) * z) +
          ((∑' m : ℕ, (h (m + 2) : ℂ) * z ^ (m + 2)) -
            (∑' m : ℕ, (h (m + 1) : ℂ) * z ^ (m + 2)) +
            (9 / 10 : ℂ) * (∑' m : ℕ, (h m : ℂ) * z ^ (m + 2))) := by
          rw [hS1, hS2]; rw [hS0]; ring
    _ = 1 + ((h 1 - 1 : ℝ) : ℂ) * z := by rw [htail, add_zero, h0]; push_cast; ring

private lemma filterTransferFun_ar2Poly_relation {D : Polynomial ℝ}
    (hD0 : D.coeff 0 = 1) (hDge2 : ∀ k : ℕ, 2 ≤ k → D.coeff k = 0)
    (hh : Summable fun j : ℤ ↦ |if 0 ≤ j then armaTransferCoeff ar2Poly D j.toNat else 0|)
    (ξ : ℝ) :
    ar2CharTrig ξ *
        filterTransferFun (fun j : ℤ ↦ if 0 ≤ j then armaTransferCoeff ar2Poly D j.toNat else 0) ξ =
      1 + (D.coeff 1 : ℂ) * cexp (-I * (ξ : ℂ)) := by
  have h0 : armaTransferCoeff ar2Poly D 0 = 1 := by
    rw [armaTransferCoeff_zero ar2Poly_coeff.1, hD0]
  have h1 : armaTransferCoeff ar2Poly D 1 - 1 = D.coeff 1 := by
    have hconv := sum_coeff_mul_armaTransferCoeff (ar2Poly_coeff.1 ▸ one_ne_zero) D 1
    rw [Finset.sum_range_succ, Finset.sum_range_one, ar2Poly_coeff.1, ar2Poly_coeff.2.1,
      Nat.sub_zero, Nat.sub_self, h0] at hconv; linarith
  have hz_pow (k : ℕ) : cexp (-I * (k : ℂ) * (ξ : ℂ)) = cexp (-I * (ξ : ℂ)) ^ k := by
    rw [← Complex.exp_nat_mul]; congr 1; ring
  have hnorm_term (j : ℤ) :
      ‖((if 0 ≤ j then armaTransferCoeff ar2Poly D j.toNat else 0 : ℝ) : ℂ) *
        cexp (-I * (j : ℂ) * (ξ : ℂ))‖ =
        |if 0 ≤ j then armaTransferCoeff ar2Poly D j.toNat else 0| := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      show -I * (j : ℂ) * (ξ : ℂ) = ((-(j : ℝ) * ξ : ℝ) : ℂ) * I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  have hite (k : ℕ) :
      (if 0 ≤ (k : ℤ) then armaTransferCoeff ar2Poly D (k : ℤ).toNat else 0) =
        armaTransferCoeff ar2Poly D k := by simp [Nat.cast_nonneg k]
  have hsum_nat :
      Summable fun k : ℕ ↦ (armaTransferCoeff ar2Poly D k : ℂ) * cexp (-I * (ξ : ℂ)) ^ k := by
    have hsum_int : Summable fun j : ℤ ↦
        ((if 0 ≤ j then armaTransferCoeff ar2Poly D j.toNat else 0 : ℝ) : ℂ) *
          cexp (-I * (j : ℂ) * (ξ : ℂ)) :=
      Summable.of_norm (by simpa only [hnorm_term] using hh)
    exact (summable_int_iff_summable_nat_and_neg.mp hsum_int).1.congr fun k ↦ by
      rw [hite k, Int.cast_natCast, hz_pow]
  have htf :
      filterTransferFun (fun j : ℤ ↦ if 0 ≤ j then armaTransferCoeff ar2Poly D j.toNat else 0) ξ =
        ∑' k : ℕ, (armaTransferCoeff ar2Poly D k : ℂ) * cexp (-I * (ξ : ℂ)) ^ k := by
    rw [filterTransferFun_def]
    refine (Nat.cast_injective.tsum_eq fun j hj ↦ ?_).symm.trans (tsum_congr fun k ↦ ?_)
    · rw [Function.mem_support, ne_eq, mul_eq_zero, not_or] at hj
      refine ⟨j.toNat, Int.toNat_of_nonneg (not_lt.mp fun hlt ↦ hj.1 ?_)⟩
      simp [ite_eq_right (not_le.mpr hlt)]
    · rw [Int.cast_natCast, hite k, hz_pow]
  have hz2 : cexp (-2 * I * (ξ : ℂ)) = cexp (-I * (ξ : ℂ)) ^ 2 := by
    rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
  have hrec : ∀ m : ℕ, armaTransferCoeff ar2Poly D (m + 2) -
      armaTransferCoeff ar2Poly D (m + 1) + (9 / 10 : ℝ) * armaTransferCoeff ar2Poly D m = 0 := by
    intro m; have r := armaTransferCoeff_ar2Poly_recurrence D m
    rwa [hDge2 (m + 2) (by omega)] at r
  rw [htf, ar2CharTrig_apply, hz2,
    tsum_ar2_poly_eq (armaTransferCoeff ar2Poly D) (cexp (-I * (ξ : ℂ))) h0 hrec hsum_nat, h1]

theorem filterTransferFun_ar2Filter (ξ : ℝ) :
    filterTransferFun ar2Filter ξ = (ar2CharTrig ξ)⁻¹ := by
  have hrel := filterTransferFun_ar2Poly_relation (D := 1) (by simp)
    (fun k hk ↦ by simp [Polynomial.coeff_one, show k ≠ 0 by omega])
    (by simpa [ar2Filter_def] using summable_abs_ar2Filter) ξ
  rw [Polynomial.coeff_one, ite_eq_right one_ne_zero, Complex.ofReal_zero, zero_mul, add_zero,
    ← ar2Filter_def] at hrel
  exact eq_inv_of_mul_eq_one_right hrel

theorem filterTransferFun_ar2Filter_ne_zero (ξ : ℝ) : filterTransferFun ar2Filter ξ ≠ 0 := by
  rw [filterTransferFun_ar2Filter]; exact inv_ne_zero (ar2CharTrig_ne_zero ξ)

theorem filterTransferFun_arma21Filter (ξ : ℝ) :
    filterTransferFun arma21Filter ξ = arma21MATrig ξ / ar2CharTrig ξ := by
  have hrel := filterTransferFun_ar2Poly_relation (D := arma21MAPoly)
    arma21MAPoly_coeff.1 arma21MAPoly_coeff.2.2
    (by simpa [arma21Filter_def] using summable_abs_arma21Filter) ξ
  rw [arma21MAPoly_coeff.2.1, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_ofNat,
    ← arma21MATrig_apply, ← arma21Filter_def, mul_comm] at hrel
  exact eq_div_of_mul_eq (ar2CharTrig_ne_zero ξ) hrel

theorem filterTransferFun_arma21Filter_ne_zero (ξ : ℝ) :
    filterTransferFun arma21Filter ξ ≠ 0 := by
  rw [filterTransferFun_arma21Filter]
  exact div_ne_zero (arma21MATrig_ne_zero ξ) (ar2CharTrig_ne_zero ξ)

private lemma linearProcess_standing_assumptions {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℤ → ℝ}
    (hψ1 : Summable fun j : ℤ ↦ |(j : ℝ)| ^ 1 * |ψ j|)
    {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P) (hmean : ∫ ω, ε 0 ω ∂P = 0)
    {r : ℕ} (hr : 1 ≤ r) (hεLp : MemLp (ε 0) (r : ℝ≥0∞) P) :
    IsZeroMean (twoSidedLinearProcess ψ ε) P ∧
      IsMomentStationaryUpTo r (twoSidedLinearProcess ψ ε) P ∧
      HasAssumptionA r (twoSidedLinearProcess ψ ε) P := by
  have hψ1' : Summable fun j : ℤ ↦ |(j : ℝ)| * |ψ j| := by simpa using hψ1
  have hψ : Summable fun j : ℤ ↦ |ψ j| := summable_abs_of_summable_int_abs_mul hψ1'
  have hstat := isMomentStationaryUpTo_twoSidedLinearProcess hr hε hεLp hψ
  have hzm : IsZeroMean (twoSidedLinearProcess ψ ε) P :=
    IsZeroMean.of_isMomentStationaryUpTo hr hstat
      (by rw [integral_twoSidedLinearProcess hε (hεLp.mono_exponent (by exact_mod_cast hr))
        hψ, hmean, zero_mul])
  obtain ⟨m, rfl⟩ : ∃ m, r = m + 1 := ⟨r - 1, by omega⟩
  rw [hasAssumptionA_succ_iff]
  exact ⟨hzm, hstat, hasCumulantFirstMoment_twoSidedLinearProcess hε hεLp hψ1'⟩

/-- Standing regularity conditions (`IsZeroMean`, `IsMomentStationaryUpTo r`, `HasAssumptionA r`)
for `twoSidedLinearProcess ar2Filter ε` with centered `L^r` i.i.d. innovations. -/
theorem ar2_standing_assumptions {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hmean : ∫ ω, ε 0 ω ∂P = 0) {r : ℕ} (hr : 1 ≤ r) (hεLp : MemLp (ε 0) (r : ℝ≥0∞) P) :
    IsZeroMean (twoSidedLinearProcess ar2Filter ε) P ∧
      IsMomentStationaryUpTo r (twoSidedLinearProcess ar2Filter ε) P ∧
      HasAssumptionA r (twoSidedLinearProcess ar2Filter ε) P :=
  linearProcess_standing_assumptions (summable_int_pow_mul_abs_ar2Filter 1) hε hmean hr hεLp

/-- Standing regularity conditions for `twoSidedLinearProcess arma21Filter ε`. -/
theorem arma21_standing_assumptions {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hmean : ∫ ω, ε 0 ω ∂P = 0) {r : ℕ} (hr : 1 ≤ r) (hεLp : MemLp (ε 0) (r : ℝ≥0∞) P) :
    IsZeroMean (twoSidedLinearProcess arma21Filter ε) P ∧
      IsMomentStationaryUpTo r (twoSidedLinearProcess arma21Filter ε) P ∧
      HasAssumptionA r (twoSidedLinearProcess arma21Filter ε) P :=
  linearProcess_standing_assumptions (summable_int_pow_mul_abs_arma21Filter 1) hε hmean hr hεLp

private lemma polyspectralDensities_linearProcess {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ψ : ℤ → ℝ}
    (hψ : Summable fun j : ℤ ↦ |ψ j|) {μ : Measure ℝ} {κ₂ κ₃ κ₄ : ℝ}
    (hk₂ : diagCumulant 2 id μ = κ₂) (hk₃ : diagCumulant 3 id μ = κ₃)
    (hk₄ : diagCumulant 4 id μ = κ₄) {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hlaw : IdentDistrib (ε 0) id P μ) (hεLp : MemLp (ε 0) 4 P) :
    (∀ ξ : ℝ, polyspectralDensity (twoSidedLinearProcess ψ ε) P ![ξ] =
      (κ₂ : ℂ) * ((‖filterTransferFun ψ ξ‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ ξ₁ ξ₂ : ℝ, polyspectralDensity (twoSidedLinearProcess ψ ε) P ![ξ₁, ξ₂] =
      (κ₃ : ℂ) * filterTransferFun ψ (-(ξ₁ + ξ₂)) *
        filterTransferFun ψ ξ₁ * filterTransferFun ψ ξ₂) ∧
    (∀ ξ₁ ξ₂ ξ₃ : ℝ, polyspectralDensity (twoSidedLinearProcess ψ ε) P ![ξ₁, ξ₂, ξ₃] =
      (κ₄ : ℂ) * filterTransferFun ψ (-(ξ₁ + ξ₂ + ξ₃)) *
        filterTransferFun ψ ξ₁ * filterTransferFun ψ ξ₂ * filterTransferFun ψ ξ₃) := by
  refine ⟨fun ξ ↦ ?_, fun ξ₁ ξ₂ ↦ ?_, fun ξ₁ ξ₂ ξ₃ ↦ ?_⟩
  · rw [polyspectralDensity_twoSidedLinearProcess hε (hεLp.mono_exponent (by norm_num)) hψ,
      diagCumulant_eq_of_identDistrib hlaw 2, hk₂, Fin.sum_univ_one, Fin.prod_univ_one,
      show (![ξ] : Fin 1 → ℝ) 0 = ξ from rfl, ← conj_filterTransferFun, mul_assoc,
      mul_comm ((starRingEnd ℂ) _), Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_pow]
  · rw [polyspectralDensity_twoSidedLinearProcess hε (hεLp.mono_exponent (by norm_num)) hψ,
      diagCumulant_eq_of_identDistrib hlaw 3, hk₃, Fin.sum_univ_two, Fin.prod_univ_two,
      show (![ξ₁, ξ₂] : Fin 2 → ℝ) 0 = ξ₁ from rfl,
      show (![ξ₁, ξ₂] : Fin 2 → ℝ) 1 = ξ₂ from rfl]
    ring
  · rw [polyspectralDensity_twoSidedLinearProcess hε hεLp hψ,
      diagCumulant_eq_of_identDistrib hlaw 4, hk₄, Fin.sum_univ_three, Fin.prod_univ_three,
      show (![ξ₁, ξ₂, ξ₃] : Fin 3 → ℝ) 0 = ξ₁ from rfl,
      show (![ξ₁, ξ₂, ξ₃] : Fin 3 → ℝ) 1 = ξ₂ from rfl,
      show (![ξ₁, ξ₂, ξ₃] : Fin 3 → ℝ) 2 = ξ₃ from rfl]
    ring

private lemma ar2_polyspectralDensities_of_cumulants {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {μ : Measure ℝ} {κ₂ κ₃ κ₄ : ℝ}
    (hk₂ : diagCumulant 2 id μ = κ₂) (hk₃ : diagCumulant 3 id μ = κ₃)
    (hk₄ : diagCumulant 4 id μ = κ₄) {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hlaw : IdentDistrib (ε 0) id P μ) (hμ4 : MemLp id 4 μ) :
    (∀ ξ : ℝ, polyspectralDensity (twoSidedLinearProcess ar2Filter ε) P ![ξ] =
      (κ₂ : ℂ) * ((281 / 100 - (19 / 5) * Real.cos ξ +
        (9 / 5) * Real.cos (2 * ξ) : ℝ) : ℂ)⁻¹) ∧
    (∀ ξ₁ ξ₂ : ℝ, polyspectralDensity (twoSidedLinearProcess ar2Filter ε) P ![ξ₁, ξ₂] =
      (κ₃ : ℂ) * (ar2CharTrig (-(ξ₁ + ξ₂)) * ar2CharTrig ξ₁ * ar2CharTrig ξ₂)⁻¹) ∧
    (∀ ξ₁ ξ₂ ξ₃ : ℝ,
      polyspectralDensity (twoSidedLinearProcess ar2Filter ε) P ![ξ₁, ξ₂, ξ₃] =
        (κ₄ : ℂ) * (ar2CharTrig (-(ξ₁ + ξ₂ + ξ₃)) *
          ar2CharTrig ξ₁ * ar2CharTrig ξ₂ * ar2CharTrig ξ₃)⁻¹) := by
  obtain ⟨h1, h2, h3⟩ := polyspectralDensities_linearProcess summable_abs_ar2Filter
    hk₂ hk₃ hk₄ hε hlaw (hlaw.symm.memLp_snd hμ4)
  refine ⟨fun ξ ↦ ?_, fun ξ₁ ξ₂ ↦ ?_, fun ξ₁ ξ₂ ξ₃ ↦ ?_⟩
  · have hsq : ((‖filterTransferFun ar2Filter ξ‖ ^ 2 : ℝ) : ℂ) =
        (Complex.normSq (filterTransferFun ar2Filter ξ) : ℂ) := by
      rw [Complex.normSq_eq_norm_sq]
    rw [h1, hsq, filterTransferFun_ar2Filter, Complex.normSq_inv, Complex.ofReal_inv,
      normSq_ar2CharTrig]
  · rw [h2, filterTransferFun_ar2Filter, filterTransferFun_ar2Filter,
      filterTransferFun_ar2Filter]; simp only [mul_inv]; ring
  · rw [h3, filterTransferFun_ar2Filter, filterTransferFun_ar2Filter,
      filterTransferFun_ar2Filter, filterTransferFun_ar2Filter]; simp only [mul_inv]; ring

/-- Spectral density (`k = 1`) of the Section 5.1 AR(2) process with `Exp(1) - 1` innovations:
`f(ξ) = (2.81 - 3.8 cos ξ + 1.8 cos(2ξ))⁻¹`. -/
theorem ar2_spectralDensity_expCentered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hlaw : IdentDistrib (ε 0) id P expCenteredMeasure) (ξ : ℝ) :
    polyspectralDensity (twoSidedLinearProcess ar2Filter ε) P ![ξ] =
      ((281 / 100 - (19 / 5) * Real.cos ξ + (9 / 5) * Real.cos (2 * ξ) : ℝ) : ℂ)⁻¹ := by
  have h := (ar2_polyspectralDensities_of_cumulants diagCumulant_two_id_expCenteredMeasure
    diagCumulant_three_id_expCenteredMeasure diagCumulant_four_id_expCenteredMeasure
    hε hlaw (memLp_id_expCenteredMeasure 4)).1 ξ
  rw [Complex.ofReal_one, one_mul] at h; exact h

/-- Bispectral density (`k = 2`) of the Section 5.1 AR(2) process with `Exp(1) - 1` innovations. -/
theorem ar2_bispectralDensity_expCentered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hlaw : IdentDistrib (ε 0) id P expCenteredMeasure) (ξ₁ ξ₂ : ℝ) :
    polyspectralDensity (twoSidedLinearProcess ar2Filter ε) P ![ξ₁, ξ₂] =
      2 * (ar2CharTrig (-(ξ₁ + ξ₂)) * ar2CharTrig ξ₁ * ar2CharTrig ξ₂)⁻¹ := by
  have h := (ar2_polyspectralDensities_of_cumulants diagCumulant_two_id_expCenteredMeasure
    diagCumulant_three_id_expCenteredMeasure diagCumulant_four_id_expCenteredMeasure
    hε hlaw (memLp_id_expCenteredMeasure 4)).2.1 ξ₁ ξ₂
  rw [Complex.ofReal_ofNat] at h; exact h

/-- Trispectral density (`k = 3`) of the Section 5.1 AR(2) process with `Exp(1) - 1` innovations
(with fourth cumulant `κ_4 = 6`). -/
theorem ar2_trispectralDensity_expCentered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hlaw : IdentDistrib (ε 0) id P expCenteredMeasure) (ξ₁ ξ₂ ξ₃ : ℝ) :
    polyspectralDensity (twoSidedLinearProcess ar2Filter ε) P ![ξ₁, ξ₂, ξ₃] =
      6 * (ar2CharTrig (-(ξ₁ + ξ₂ + ξ₃)) *
        ar2CharTrig ξ₁ * ar2CharTrig ξ₂ * ar2CharTrig ξ₃)⁻¹ := by
  have h := (ar2_polyspectralDensities_of_cumulants diagCumulant_two_id_expCenteredMeasure
    diagCumulant_three_id_expCenteredMeasure diagCumulant_four_id_expCenteredMeasure
    hε hlaw (memLp_id_expCenteredMeasure 4)).2.2 ξ₁ ξ₂ ξ₃
  rw [Complex.ofReal_ofNat] at h; exact h

/-- At `θ = 0`, the AR(2) trispectral density under `Exp(1) - 1` equals `6 / (9/10)^4`
(using `κ_4 = 6`) rather than `9 / (9/10)^4` (using raw fourth moment `μ_4 = 9`). -/
theorem ar2_trispectrum_zero_ne_nine {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hlaw : IdentDistrib (ε 0) id P expCenteredMeasure) :
    polyspectralDensity (twoSidedLinearProcess ar2Filter ε) P (0 : Fin 3 → ℝ) =
      6 / (9 / 10 : ℂ) ^ 4 ∧
    polyspectralDensity (twoSidedLinearProcess ar2Filter ε) P (0 : Fin 3 → ℝ) ≠
      9 / (9 / 10 : ℂ) ^ 4 := by
  have h0 : (0 : Fin 3 → ℝ) = ![0, 0, 0] := by ext i; fin_cases i <;> rfl
  have htrig0 : ar2CharTrig 0 = (9 / 10 : ℂ) := by rw [ar2CharTrig_apply]; simp
  have heq : polyspectralDensity (twoSidedLinearProcess ar2Filter ε) P (0 : Fin 3 → ℝ) =
      6 / (9 / 10 : ℂ) ^ 4 := by
    rw [h0, ar2_trispectralDensity_expCentered hε hlaw 0 0 0]
    simp only [add_zero, neg_zero, htrig0, div_eq_mul_inv]; ring
  refine ⟨heq, fun hne ↦ ?_⟩
  rw [heq] at hne
  have h1 : (6 : ℂ) = 9 := (div_left_inj₀ (by norm_num)).mp hne
  norm_num at h1

/-- Polyspectral densities (`k = 1, 2, 3`) of the Section 5.1 AR(2) process with `χ²_4 - 4`
innovations (`κ_2 = 8`, `κ_3 = 32`, `κ_4 = 192`). -/
theorem ar2_polyspectralDensities_chiSq4Centered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hlaw : IdentDistrib (ε 0) id P chiSq4CenteredMeasure) :
    (∀ ξ : ℝ, polyspectralDensity (twoSidedLinearProcess ar2Filter ε) P ![ξ] =
      8 * ((281 / 100 - (19 / 5) * Real.cos ξ + (9 / 5) * Real.cos (2 * ξ) : ℝ) : ℂ)⁻¹) ∧
    (∀ ξ₁ ξ₂ : ℝ, polyspectralDensity (twoSidedLinearProcess ar2Filter ε) P ![ξ₁, ξ₂] =
      32 * (ar2CharTrig (-(ξ₁ + ξ₂)) * ar2CharTrig ξ₁ * ar2CharTrig ξ₂)⁻¹) ∧
    (∀ ξ₁ ξ₂ ξ₃ : ℝ, polyspectralDensity (twoSidedLinearProcess ar2Filter ε) P ![ξ₁, ξ₂, ξ₃] =
      192 * (ar2CharTrig (-(ξ₁ + ξ₂ + ξ₃)) *
        ar2CharTrig ξ₁ * ar2CharTrig ξ₂ * ar2CharTrig ξ₃)⁻¹) := by
  obtain ⟨h1, h2, h3⟩ := ar2_polyspectralDensities_of_cumulants
    diagCumulant_two_id_chiSq4CenteredMeasure diagCumulant_three_id_chiSq4CenteredMeasure
    diagCumulant_four_id_chiSq4CenteredMeasure hε hlaw (memLp_id_chiSq4CenteredMeasure 4)
  exact ⟨fun ξ ↦ by have h := h1 ξ; rw [Complex.ofReal_ofNat] at h; exact h,
    fun ξ₁ ξ₂ ↦ by have h := h2 ξ₁ ξ₂; rw [Complex.ofReal_ofNat] at h; exact h,
    fun ξ₁ ξ₂ ξ₃ ↦ by have h := h3 ξ₁ ξ₂ ξ₃; rw [Complex.ofReal_ofNat] at h; exact h⟩

/-- Polyspectral densities (`k = 1, 2, 3`) of the Section 5.2 ARMA(2,1) process with `Exp(1) - 1`
innovations (`κ_2 = 1`, `κ_3 = 2`, `κ_4 = 6`). -/
theorem arma21_polyspectralDensities_expCentered {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hlaw : IdentDistrib (ε 0) id P expCenteredMeasure) :
    (∀ ξ : ℝ, polyspectralDensity (twoSidedLinearProcess arma21Filter ε) P ![ξ] =
      ((‖filterTransferFun arma21Filter ξ‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ ξ₁ ξ₂ : ℝ, polyspectralDensity (twoSidedLinearProcess arma21Filter ε) P ![ξ₁, ξ₂] =
      2 * filterTransferFun arma21Filter (-(ξ₁ + ξ₂)) *
        filterTransferFun arma21Filter ξ₁ * filterTransferFun arma21Filter ξ₂) ∧
    (∀ ξ₁ ξ₂ ξ₃ : ℝ,
      polyspectralDensity (twoSidedLinearProcess arma21Filter ε) P ![ξ₁, ξ₂, ξ₃] =
        6 * filterTransferFun arma21Filter (-(ξ₁ + ξ₂ + ξ₃)) *
          filterTransferFun arma21Filter ξ₁ * filterTransferFun arma21Filter ξ₂ *
          filterTransferFun arma21Filter ξ₃) := by
  obtain ⟨h1, h2, h3⟩ := polyspectralDensities_linearProcess summable_abs_arma21Filter
    diagCumulant_two_id_expCenteredMeasure diagCumulant_three_id_expCenteredMeasure
    diagCumulant_four_id_expCenteredMeasure hε hlaw
    (hlaw.symm.memLp_snd (memLp_id_expCenteredMeasure 4))
  exact ⟨fun ξ ↦ by have h := h1 ξ; rw [Complex.ofReal_one, one_mul] at h; exact h,
    fun ξ₁ ξ₂ ↦ by have h := h2 ξ₁ ξ₂; rw [Complex.ofReal_ofNat] at h; exact h,
    fun ξ₁ ξ₂ ξ₃ ↦ by have h := h3 ξ₁ ξ₂ ξ₃; rw [Complex.ofReal_ofNat] at h; exact h⟩

/-- At `θ = 0`, the ARMA(2,1) trispectral density under `Exp(1) - 1` equals `6 * (2)^4 = 96`
(using `κ_4 = 6`) rather than `9 * (2)^4 = 144` (using raw fourth moment `μ_4 = 9`). -/
theorem arma21_trispectrum_zero_ne_nine {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hlaw : IdentDistrib (ε 0) id P expCenteredMeasure) :
    polyspectralDensity (twoSidedLinearProcess arma21Filter ε) P (0 : Fin 3 → ℝ) = 96 ∧
      polyspectralDensity (twoSidedLinearProcess arma21Filter ε) P (0 : Fin 3 → ℝ) ≠ 144 := by
  have h0 : (0 : Fin 3 → ℝ) = ![0, 0, 0] := by ext i; fin_cases i <;> rfl
  have htf0 : filterTransferFun arma21Filter 0 = (2 : ℂ) := by
    rw [filterTransferFun_arma21Filter, arma21MATrig_apply, ar2CharTrig_apply]
    simp; norm_num
  have heq : polyspectralDensity (twoSidedLinearProcess arma21Filter ε) P (0 : Fin 3 → ℝ) = 96 := by
    rw [h0, (arma21_polyspectralDensities_expCentered hε hlaw).2.2 0 0 0]
    simp only [add_zero, neg_zero, htf0]; norm_num
  refine ⟨heq, fun hne ↦ by rw [heq] at hne; norm_num at hne⟩

/-- Polyspectral densities (`k = 1, 2, 3`) of the Section 5.2 ARMA(2,1) process with `χ²_4 - 4`
innovations (`κ_2 = 8`, `κ_3 = 32`, `κ_4 = 192`). -/
theorem arma21_polyspectralDensities_chiSq4Centered {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {ε : ℤ → Ω → ℝ} (hε : IsTwoSidedIID ε P)
    (hlaw : IdentDistrib (ε 0) id P chiSq4CenteredMeasure) :
    (∀ ξ : ℝ, polyspectralDensity (twoSidedLinearProcess arma21Filter ε) P ![ξ] =
      8 * ((‖filterTransferFun arma21Filter ξ‖ ^ 2 : ℝ) : ℂ)) ∧
    (∀ ξ₁ ξ₂ : ℝ, polyspectralDensity (twoSidedLinearProcess arma21Filter ε) P ![ξ₁, ξ₂] =
      32 * filterTransferFun arma21Filter (-(ξ₁ + ξ₂)) *
        filterTransferFun arma21Filter ξ₁ * filterTransferFun arma21Filter ξ₂) ∧
    (∀ ξ₁ ξ₂ ξ₃ : ℝ,
      polyspectralDensity (twoSidedLinearProcess arma21Filter ε) P ![ξ₁, ξ₂, ξ₃] =
        192 * filterTransferFun arma21Filter (-(ξ₁ + ξ₂ + ξ₃)) *
          filterTransferFun arma21Filter ξ₁ * filterTransferFun arma21Filter ξ₂ *
          filterTransferFun arma21Filter ξ₃) := by
  obtain ⟨h1, h2, h3⟩ := polyspectralDensities_linearProcess summable_abs_arma21Filter
    diagCumulant_two_id_chiSq4CenteredMeasure diagCumulant_three_id_chiSq4CenteredMeasure
    diagCumulant_four_id_chiSq4CenteredMeasure hε hlaw
    (hlaw.symm.memLp_snd (memLp_id_chiSq4CenteredMeasure 4))
  exact ⟨fun ξ ↦ by have h := h1 ξ; rw [Complex.ofReal_ofNat] at h; exact h,
    fun ξ₁ ξ₂ ↦ by have h := h2 ξ₁ ξ₂; rw [Complex.ofReal_ofNat] at h; exact h,
    fun ξ₁ ξ₂ ξ₃ ↦ by have h := h3 ξ₁ ξ₂ ξ₃; rw [Complex.ofReal_ofNat] at h; exact h⟩

end AR2AndARMA21

end Papers.arxiv_2410_15187
