module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthias Blau, Donald R. Youmans,
   "$\mathrm{SL}(2,\mathbb{R})$ Gauge Theory, Hyperbolic Geometry and Virasoro Coadjoint
   Orbits", arXiv:2410.01302 (v2), https://arxiv.org/abs/2410.01302. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2410_01302.HillAngleLift
public import Papers.arxiv_2410_01302.VirasoroExoticOrbits

import Mathlib.Algebra.Group.Conj
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# Complete Classification of Virasoro Coadjoint Orbits

Formalization of the complete classification of Virasoro coadjoint orbits for all smooth
$2\pi$-periodic Hill potentials $L : \mathbb{R} \to \mathbb{R}$ (Appendices A.5 and A.7,
`main.tex` lines 5020–5421) of Blau and Youmans (`arXiv:2410.01302v2`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- **Orbit parameter space and representatives**: `OrbitType`, `orbitRep`, `orbitBasis`,
  `contDiff_orbitRep`, `periodic_orbitRep`, `orbitWindingNumber`.
- **Exact winding numbers on all six model families**: `hillWindingNumber_degBasis`,
  `hillWindingNumber_ellBasis`, `hillWindingNumber_hypStdBasis`,
  `hillWindingNumber_smoothExoticHypBasis`, `hillWindingNumber_exoticHypBasis`,
  `hillWindingNumber_parStdBasis`, `hillWindingNumber_exoticParBasis`,
  `hillWindingNumber_orbitBasis`.
- **Angle-conjugacy and exotic orbit equivalences**:
  `mem_coadjointOrbit_of_hillAngleLift_period_eq`,
  `exoticHypPotPaper_mem_coadjointOrbit_smoothExoticHypPot`,
  `exoticParPotDeformed_mem_coadjointOrbit_exoticParPot`.
- **Excluded zero-winding classes**: `hillWindingNumber_pos_of_isDegenerateSL2`,
  `not_parabolic_neg_winding_zero`.
- **Complete classification**: `virasoro_orbit_classification_complete`,
  `orbitRep_mem_coadjointOrbit_iff`, `virasoro_orbit_classification_disjoint`,
  `virasoro_orbit_classification_existsUnique`.

## Source correspondence

- `main.tex` Appendices A.5 and A.7 (`app:F_winding`, `app:classification`, lines 5020–5421).
-/

public section

namespace Papers.arxiv_2410_01302

open Filter Function Matrix Set
open Matrix.SpecialLinearGroup (ellipticModel hyperbolicModel parabolicLowerModel
  IsDegenerateSL2 IsEllipticSL2 IsHyperbolicSL2 IsParabolicSL2
  ellipticModel_apply_zero_zero ellipticModel_apply_zero_one
  ellipticModel_apply_one_zero ellipticModel_apply_one_one
  hyperbolicModel_apply_zero_zero hyperbolicModel_apply_zero_one
  hyperbolicModel_apply_one_zero hyperbolicModel_apply_one_one
  parabolicLowerModel_apply_zero_zero parabolicLowerModel_apply_zero_one
  parabolicLowerModel_apply_one_zero parabolicLowerModel_apply_one_one)
open scoped ContDiff MatrixGroups Topology

/-! ### 1. Orbit Parameter Space, Canonical Representatives, and Bases -/

/-- Parameter space $(\sigma, n_0)$ indexing all Virasoro coadjoint orbits of smooth
$2\pi$-periodic Hill potentials: degenerate $(0, n)$ ($n \ge 1$), elliptic $(\alpha, n_0)$
($0 < \alpha < 1$, $n_0 \ge 0$), standard hyperbolic $(\ell, 0)$ ($\ell > 0$), exotic hyperbolic
$(\ell, n)$ ($\ell > 0$, $n \ge 1$), standard parabolic $(+, 0)$, and exotic parabolic
$(\pm, n)$ ($n \ge 1$). -/
inductive OrbitType where
  | deg (n : ℕ) (hn : 1 ≤ n)
  | ell (α : ℝ) (n₀ : ℕ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
  | hypStd (ℓ : ℝ) (hℓ : 0 < ℓ)
  | hypExotic (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ)
  | parStd
  | parExotic (s : ℝ) (n : ℕ) (hn : 1 ≤ n) (hs : s = 1 ∨ s = -1)

/-- Canonical smooth $2\pi$-periodic Hill potential representing the Virasoro coadjoint orbit
indexed by `τ : OrbitType`. -/
noncomputable def orbitRep : OrbitType → (ℝ → ℝ)
  | .deg n _ => fun _ ↦ (n : ℝ) ^ 2 / 4
  | .ell α n₀ _ => fun _ ↦ (α + n₀) ^ 2 / 4
  | .hypStd ℓ _ => fun _ ↦ -(ℓ ^ 2 / 4)
  | .hypExotic ℓ n _ _ => smoothExoticHypPot ℓ n
  | .parStd => fun _ ↦ 0
  | .parExotic s n _ _ => exoticParPot s n

@[simp] theorem orbitRep_deg (n : ℕ) (hn : 1 ≤ n) :
    orbitRep (.deg n hn) = fun _ ↦ (n : ℝ) ^ 2 / 4 := by rfl

@[simp] theorem orbitRep_ell (α : ℝ) (n₀ : ℕ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    orbitRep (.ell α n₀ hα) = fun _ ↦ (α + n₀) ^ 2 / 4 := by rfl

@[simp] theorem orbitRep_hypStd (ℓ : ℝ) (hℓ : 0 < ℓ) :
    orbitRep (.hypStd ℓ hℓ) = fun _ ↦ -(ℓ ^ 2 / 4) := by rfl

@[simp] theorem orbitRep_hypExotic (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) :
    orbitRep (.hypExotic ℓ n hn hℓ) = smoothExoticHypPot ℓ n := by rfl

@[simp] theorem orbitRep_parStd :
    orbitRep .parStd = fun _ ↦ 0 := by rfl

@[simp] theorem orbitRep_parExotic (s : ℝ) (n : ℕ) (hn : 1 ≤ n) (hs : s = 1 ∨ s = -1) :
    orbitRep (.parExotic s n hn hs) = exoticParPot s n := by rfl

private noncomputable def hillBasisCast {L₁ L₂ : ℝ → ℝ} (hL : L₁ = L₂) (Ψ : ODE.HillBasis L₁) :
    ODE.HillBasis L₂ where
  ψ₁ := Ψ.ψ₁
  ψ₂ := Ψ.ψ₂
  contDiff_ψ₁ := Ψ.contDiff_ψ₁
  contDiff_ψ₂ := Ψ.contDiff_ψ₂
  hill_ψ₁ x := hL ▸ Ψ.hill_ψ₁ x
  hill_ψ₂ x := hL ▸ Ψ.hill_ψ₂ x
  wronskian_eq_one := Ψ.wronskian_eq_one

private lemma monodromyMatrix_hillBasisCast {L₁ L₂ : ℝ → ℝ} (hL : L₁ = L₂)
    (Ψ : ODE.HillBasis L₁) (T : ℝ) :
    (hillBasisCast hL Ψ).monodromyMatrix T = Ψ.monodromyMatrix T := by
  have hw (x : ℝ) : ODE.wronskianMatrix (hillBasisCast hL Ψ) x = ODE.wronskianMatrix Ψ x := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [ODE.wronskianMatrix_zero_zero,
      ODE.wronskianMatrix_zero_one, ODE.wronskianMatrix_one_zero, ODE.wronskianMatrix_one_one,
      hillBasisCast]
  simp only [ODE.HillBasis.monodromyMatrix_def, hw]

private lemma hillWindingNumber_hillBasisCast {L₁ L₂ : ℝ → ℝ} (hL : L₁ = L₂)
    (Ψ : ODE.HillBasis L₁) :
    hillWindingNumber (hillBasisCast hL Ψ) = hillWindingNumber Ψ := by
  simp only [hillWindingNumber_def, hillRotationNumber_def, hillAngleLift_def, hillBasisCast]

private lemma exoticParPotDeformed_one_eq (s : ℝ) (n : ℕ) :
    exoticParPotDeformed s 1 n = exoticParPot s n :=
  funext fun φ ↦ by simp [exoticParPotDeformed_apply, exoticParPot_apply]

private lemma exoticPar_neg_pi_mul_lt_one {s : ℝ} {n : ℕ} (hn : 1 ≤ n) (hs : s = 1 ∨ s = -1) :
    -(Real.pi * n) < s * 1 := by
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  rcases hs with rfl | rfl <;> nlinarith [Real.pi_gt_three]

/-- Canonical Wronskian-normalized Hill basis for the orbit representative `orbitRep τ`. -/
noncomputable def orbitBasis : (τ : OrbitType) → ODE.HillBasis (orbitRep τ)
  | .deg n hn => degBasis n hn
  | .ell α n₀ hα => ellBasis α n₀ (add_pos_of_pos_of_nonneg hα.1 (Nat.cast_nonneg n₀))
  | .hypStd ℓ hℓ => hypStdBasis ℓ hℓ
  | .hypExotic ℓ n hn hℓ => smoothExoticHypBasis ℓ n hn hℓ
  | .parStd => parStdBasis
  | .parExotic s n hn hs =>
      hillBasisCast (exoticParPotDeformed_one_eq s n)
        (exoticParBasis s 1 n hn (exoticPar_neg_pi_mul_lt_one hn hs))

theorem contDiff_orbitRep (τ : OrbitType) : ContDiff ℝ ∞ (orbitRep τ) :=
  (orbitBasis τ).contDiff_potential

theorem periodic_orbitRep (τ : OrbitType) : Function.Periodic (orbitRep τ) (2 * Real.pi) := by
  cases τ with
  | deg n _ => exact fun _ ↦ rfl
  | ell α n₀ _ => exact fun _ ↦ rfl
  | hypStd ℓ _ => exact fun _ ↦ rfl
  | hypExotic ℓ n hn hℓ => exact periodic_smoothExoticHypPot ℓ hn hℓ
  | parStd => exact fun _ ↦ rfl
  | parExotic s n _ _ =>
      rw [orbitRep_parExotic, ← exoticParPotDeformed_one_eq]
      exact periodic_exoticParPotDeformed s 1 n

/-- Integer winding number $n_0(\tau) \in \mathbb{N}$ associated to each orbit type `τ`. -/
def orbitWindingNumber : OrbitType → ℕ
  | .deg n _ => n
  | .ell _ n₀ _ => n₀
  | .hypStd _ _ => 0
  | .hypExotic _ n _ _ => n
  | .parStd => 0
  | .parExotic _ n _ _ => n

@[simp] theorem orbitWindingNumber_deg (n : ℕ) (hn : 1 ≤ n) :
    orbitWindingNumber (.deg n hn) = n := by rfl

@[simp] theorem orbitWindingNumber_ell (α : ℝ) (n₀ : ℕ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    orbitWindingNumber (.ell α n₀ hα) = n₀ := by rfl

@[simp] theorem orbitWindingNumber_hypStd (ℓ : ℝ) (hℓ : 0 < ℓ) :
    orbitWindingNumber (.hypStd ℓ hℓ) = 0 := by rfl

@[simp] theorem orbitWindingNumber_hypExotic (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) :
    orbitWindingNumber (.hypExotic ℓ n hn hℓ) = n := by rfl

@[simp] theorem orbitWindingNumber_parStd :
    orbitWindingNumber .parStd = 0 := by rfl

@[simp] theorem orbitWindingNumber_parExotic (s : ℝ) (n : ℕ) (hn : 1 ≤ n) (hs : s = 1 ∨ s = -1) :
    orbitWindingNumber (.parExotic s n hn hs) = n := by rfl

/-! ### 2. Private Angle-Lift, Period-Shift, and Rotation-Number Helpers -/

private lemma neg_one_pow_sl2_eq_one_or_neg_one (n : ℕ) (M : SL(2, ℝ)) :
    (-1 : SL(2, ℝ)) ^ n * M = M ∨ (-1 : SL(2, ℝ)) ^ n * M = -M := by
  rcases Nat.even_or_odd n with he | ho
  · exact Or.inl (by rw [he.neg_one_pow, one_mul])
  · exact Or.inr (by rw [ho.neg_one_pow, neg_one_mul])

private lemma psl_neg_one_pow_mul (n : ℕ) (M : SL(2, ℝ)) :
    (((-1 : SL(2, ℝ)) ^ n * M : SL(2, ℝ)) : PSL(2, ℝ)) = (M : PSL(2, ℝ)) := by
  rcases neg_one_pow_sl2_eq_one_or_neg_one n M with h | h
  · rw [h]
  · rw [h, Matrix.ProjectiveSpecialLinearGroup.mk_neg]

private lemma isConj_sl2_or_neg_of_psl {A B : SL(2, ℝ)}
    (h : IsConj (A : PSL(2, ℝ)) (B : PSL(2, ℝ))) : IsConj A B ∨ IsConj A (-B) := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  induction c using QuotientGroup.induction_on with | H S =>
  have hmk : ((S * A * S⁻¹ : SL(2, ℝ)) : PSL(2, ℝ)) = (B : PSL(2, ℝ)) := by
    simpa only [QuotientGroup.mk_mul, QuotientGroup.mk_inv] using hc
  rcases Matrix.ProjectiveSpecialLinearGroup.mk_eq_mk_iff.mp hmk with hB | hB
  · exact Or.inl (isConj_iff.mpr ⟨S, hB.symm⟩)
  · exact Or.inr (isConj_iff.mpr ⟨S, by rw [hB, neg_neg]⟩)

private lemma exists_smul_monodromy_eq_or_neg {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) {M : SL(2, ℝ)}
    (h : IsConj (Ψ.monodromyMatrix (2 * Real.pi)) M ∨
      IsConj (Ψ.monodromyMatrix (2 * Real.pi)) (-M)) :
    ∃ S : SL(2, ℝ), (S • Ψ).monodromyMatrix (2 * Real.pi) = M ∨
      (S • Ψ).monodromyMatrix (2 * Real.pi) = -M := by
  rcases h with h | h
  · obtain ⟨S, hS⟩ := isConj_iff.mp h
    exact ⟨S, Or.inl (by rw [ODE.HillBasis.monodromyMatrix_smul, hS])⟩
  · obtain ⟨S, hS⟩ := isConj_iff.mp h
    exact ⟨S, Or.inr (by rw [ODE.HillBasis.monodromyMatrix_smul, hS])⟩

private lemma hillAngleLift_of_const_cos_sin {L : ℝ → ℝ} (Ψ : ODE.HillBasis L) {c : ℝ}
    (hc : 0 < c)
    (h1 : ∀ φ, Ψ.ψ₁ φ = Real.cos (c * φ) / Real.sqrt c)
    (h2 : ∀ φ, Ψ.ψ₂ φ = Real.sin (c * φ) / Real.sqrt c) (φ : ℝ) :
    hillAngleLift Ψ φ = c * φ := by
  rw [hillAngleLift_def, h1 0, h2 0]
  have hsum (t : ℝ) : Ψ.ψ₁ t ^ 2 + Ψ.ψ₂ t ^ 2 = c⁻¹ := by
    rw [h1 t, h2 t, div_pow, div_pow, ← add_div, Real.cos_sq_add_sin_sq, Real.sq_sqrt hc.le,
      one_div]
  simp only [mul_zero, Real.cos_zero, Real.sin_zero, zero_div, Complex.ofReal_zero, mul_zero,
    add_zero, hsum, inv_inv, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [Complex.arg_ofReal_of_nonneg (div_pos one_pos (Real.sqrt_pos.mpr hc)).le, zero_add, mul_comm]

private lemma hillRotationNumber_of_linear_shift {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (ρ : ℝ)
    (hshift : ∀ φ : ℝ, hillAngleLift Ψ (φ + 2 * Real.pi) = hillAngleLift Ψ φ + ρ * Real.pi) :
    hillRotationNumber Ψ = ρ := by
  have hiter (k : ℕ) : hillAngleLift Ψ (2 * Real.pi * k) =
    hillAngleLift Ψ 0 + k * (ρ * Real.pi) := by
    induction k with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [show 2 * Real.pi * ((n : ℝ) + 1) = 2 * Real.pi * n + 2 * Real.pi by ring, hshift, ih]
      ring
  have htend : Tendsto (fun k : ℕ ↦
      (hillAngleLift Ψ (2 * Real.pi * k) - hillAngleLift Ψ 0) / (k * Real.pi)) atTop (𝓝 ρ) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with k hk
    rw [hiter k, add_sub_cancel_left]
    have hk0 : (k : ℝ) ≠ 0 := (Nat.cast_pos.mpr hk).ne'
    field_simp [hk0, Real.pi_pos.ne']
  exact tendsto_nhds_unique (tendsto_hillRotationNumber_of_periodic Ψ hper) htend

private lemma hillAngleLift_abs_lt_pi_div_two_of_psi₁_pos {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hpos : ∀ φ : ℝ, 0 < Ψ.ψ₁ φ) (φ : ℝ) : |hillAngleLift Ψ φ| < Real.pi / 2 := by
  have h0 : |hillAngleLift Ψ 0| < Real.pi / 2 := by
    rw [hillAngleLift_def]
    dsimp only
    rw [intervalIntegral.integral_same, add_zero, Complex.abs_arg_lt_pi_div_two_iff]
    left; simpa using hpos 0
  have hcos_ne (t : ℝ) : Real.cos (hillAngleLift Ψ t) ≠ 0 := fun hc ↦ by
    have h1 := hillBasis_ψ₁_eq_radius_mul_cos Ψ t
    rw [hc, mul_zero] at h1
    linarith [hpos t]
  by_contra hge
  rw [not_lt, le_abs] at hge
  have ⟨h0lo, h0hi⟩ := abs_lt.mp h0
  have himg := intermediate_value_uIcc (contDiff_hillAngleLift Ψ).continuous.continuousOn
    (a := 0) (b := φ)
  rcases hge with hhi | hlo
  · obtain ⟨t, -, ht⟩ := himg (mem_uIcc_of_le (a := hillAngleLift Ψ 0) (b := hillAngleLift Ψ φ)
      (x := Real.pi / 2) h0hi.le hhi)
    exact hcos_ne t (by rw [ht, Real.cos_pi_div_two])
  · obtain ⟨t, -, ht⟩ := himg (mem_uIcc_of_ge (a := hillAngleLift Ψ 0) (b := hillAngleLift Ψ φ)
      (x := -(Real.pi / 2)) (by linarith) h0lo.le)
    exact hcos_ne t (by rw [ht, Real.cos_neg, Real.cos_pi_div_two])

private lemma hillRotationNumber_eq_zero_of_psi₁_pos {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (hpos : ∀ φ : ℝ, 0 < Ψ.ψ₁ φ) :
    hillRotationNumber Ψ = 0 := by
  have h0 : Tendsto (fun k : ℕ ↦
      (hillAngleLift Ψ (2 * Real.pi * k) - hillAngleLift Ψ 0) / (k * Real.pi)) atTop (𝓝 0) := by
    have hlim : Tendsto (fun k : ℕ ↦ (Real.pi : ℝ) / ((k : ℝ) * Real.pi)) atTop (𝓝 0) := by
      refine (tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop (a := (1 : ℝ))).congr' ?_
      filter_upwards [eventually_ge_atTop 1] with k hk
      field_simp [Real.pi_pos.ne', (Nat.cast_pos.mpr hk).ne']
    refine squeeze_zero_norm' (a := fun k : ℕ ↦ Real.pi / ((k : ℝ) * Real.pi)) ?_ hlim
    filter_upwards [eventually_ge_atTop 1] with k hk
    have hkp : 0 < (k : ℝ) * Real.pi := mul_pos (Nat.cast_pos.mpr hk) Real.pi_pos
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hkp]
    refine div_le_div_of_nonneg_right ?_ hkp.le
    have h1 := hillAngleLift_abs_lt_pi_div_two_of_psi₁_pos Ψ hpos (2 * Real.pi * k)
    have h2 := hillAngleLift_abs_lt_pi_div_two_of_psi₁_pos Ψ hpos 0
    have h3 := abs_sub (hillAngleLift Ψ (2 * Real.pi * k)) (hillAngleLift Ψ 0)
    linarith
  exact tendsto_nhds_unique (tendsto_hillRotationNumber_of_periodic Ψ hper) h0

private lemma hillAngleLift_add_period_of_fixed_pi_div_two {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (M : SL(2, ℝ))
    (hM : sl2AngleLift M (Real.pi / 2) = Real.pi / 2)
    (hm : Ψ.monodromyMatrix (2 * Real.pi) = M ∨ Ψ.monodromyMatrix (2 * Real.pi) = -M) :
    (∀ φ : ℝ, hillAngleLift Ψ (φ + 2 * Real.pi) =
      sl2AngleLift M (hillAngleLift Ψ φ) + (hillWindingNumber Ψ : ℝ) * Real.pi) ∧
      hillRotationNumber Ψ = (hillWindingNumber Ψ : ℝ) := by
  have hex : ∃ m : ℤ, ∀ φ : ℝ,
      hillAngleLift Ψ (φ + 2 * Real.pi) = sl2AngleLift M (hillAngleLift Ψ φ) + m * Real.pi := by
    obtain ⟨c, hc⟩ := hillAngleLift_add_period Ψ hper
    rcases hm with hm | hm
    · refine ⟨2 * c, fun φ ↦ ?_⟩
      rw [hc φ, hm]; push_cast; ring
    · obtain ⟨k, hk⟩ := sl2AngleLift_neg M
      refine ⟨1 + 2 * k + 2 * c, fun φ ↦ ?_⟩
      rw [hc φ, hm, hk]; push_cast; ring
  obtain ⟨m, hm_shift⟩ := hex
  let T : ℝ → ℝ := fun x ↦ sl2AngleLift M x + m * Real.pi
  have hT_mono : Monotone T := (strictMono_sl2AngleLift M).monotone.add_const _
  have hT_pi (x : ℝ) (j : ℤ) : T (x + j * Real.pi) = T x + j * Real.pi := by
    dsimp [T]; rw [sl2AngleLift_add_int_mul_pi]; ring
  have hT_iter_pi (k : ℕ) (x : ℝ) (j : ℤ) : T^[k] (x + j * Real.pi) = T^[k] x + j * Real.pi := by
    induction k with
    | zero => simp
    | succ n ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hT_pi]
  have hT_fix (k : ℕ) : T^[k] (Real.pi / 2) = Real.pi / 2 + (k : ℝ) * ((m : ℝ) * Real.pi) := by
    induction k with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih,
        show Real.pi / 2 + (n : ℝ) * ((m : ℝ) * Real.pi) =
          Real.pi / 2 + ((n * m : ℤ) : ℝ) * Real.pi by push_cast; ring,
        hT_pi]
      dsimp [T]; rw [hM]; push_cast; ring
  have hθ_iter (k : ℕ) : hillAngleLift Ψ (2 * Real.pi * k) = T^[k] (hillAngleLift Ψ 0) := by
    induction k with
    | zero => simp
    | succ n ih =>
      push_cast
      rw [show 2 * Real.pi * ((n : ℝ) + 1) = 2 * Real.pi * n + 2 * Real.pi by ring, hm_shift, ih,
        Function.iterate_succ_apply']
  let j : ℤ := ⌊(hillAngleLift Ψ 0 - Real.pi / 2) / Real.pi⌋
  have hj_lo : Real.pi / 2 + j * Real.pi ≤ hillAngleLift Ψ 0 := by
    have := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le ((hillAngleLift Ψ 0 -
      Real.pi / 2) / Real.pi))
    linarith
  have hj_hi : hillAngleLift Ψ 0 ≤ Real.pi / 2 + (j + 1 : ℤ) * Real.pi := by
    have := (div_lt_iff₀ Real.pi_pos).mp
      (Int.lt_floor_add_one ((hillAngleLift Ψ 0 - Real.pi / 2) / Real.pi))
    push_cast; linarith
  have hbd (k : ℕ) :
      |hillAngleLift Ψ (2 * Real.pi * k) - hillAngleLift Ψ 0 - (k : ℝ) * ((m : ℝ) * Real.pi)| ≤
        (|(j : ℝ)| + 1) * Real.pi + |Real.pi / 2 - hillAngleLift Ψ 0| := by
    have h1 : Real.pi / 2 + (k : ℝ) * ((m : ℝ) * Real.pi) + j * Real.pi ≤
        T^[k] (hillAngleLift Ψ 0) := by
      rw [← hT_fix k, ← hT_iter_pi k]; exact hT_mono.iterate k hj_lo
    have h2 : T^[k] (hillAngleLift Ψ 0) ≤
        Real.pi / 2 + (k : ℝ) * ((m : ℝ) * Real.pi) + (j + 1 : ℤ) * Real.pi := by
      rw [← hT_fix k, ← hT_iter_pi k]; exact hT_mono.iterate k hj_hi
    rw [hθ_iter k]
    have habs : |T^[k] (hillAngleLift Ψ 0) - (Real.pi / 2 + (k : ℝ) * ((m : ℝ) * Real.pi))| ≤
        (|(j : ℝ)| + 1) * Real.pi := by
      rw [abs_le]; push_cast at h2
      constructor <;> nlinarith [Real.pi_pos, neg_abs_le (j : ℝ), le_abs_self (j : ℝ)]
    have hrew : T^[k] (hillAngleLift Ψ 0) - hillAngleLift Ψ 0 - (k : ℝ) * ((m : ℝ) * Real.pi) =
        (T^[k] (hillAngleLift Ψ 0) - (Real.pi / 2 + (k : ℝ) * ((m : ℝ) * Real.pi))) +
          (Real.pi / 2 - hillAngleLift Ψ 0) := by ring
    rw [hrew]
    exact (abs_add_le _ _).trans (add_le_add habs le_rfl)
  set C : ℝ := (|(j : ℝ)| + 1) * Real.pi + |Real.pi / 2 - hillAngleLift Ψ 0|
  have htend : Tendsto (fun k : ℕ ↦
      (hillAngleLift Ψ (2 * Real.pi * k) -
        hillAngleLift Ψ 0) / (k * Real.pi)) atTop (𝓝 (m : ℝ)) := by
    have hdiff0 : Tendsto (fun k : ℕ ↦
        ((hillAngleLift Ψ (2 * Real.pi * k) - hillAngleLift Ψ 0) / (k * Real.pi)) - (m : ℝ))
        atTop (𝓝 0) := by
      have hC0 : Tendsto (fun k : ℕ ↦ (C / Real.pi) / (k : ℝ)) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      refine squeeze_zero_norm' ?_ hC0
      filter_upwards [eventually_ge_atTop 1] with k hk
      have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
      have hkp : 0 < (k : ℝ) * Real.pi := mul_pos hk0 Real.pi_pos
      rw [Real.norm_eq_abs,
        show (hillAngleLift Ψ (2 * Real.pi * k) - hillAngleLift Ψ 0) / (k * Real.pi) - (m : ℝ) =
          (hillAngleLift Ψ (2 * Real.pi * k) - hillAngleLift Ψ 0 - (k : ℝ) * ((m : ℝ) * Real.pi)) /
            ((k : ℝ) * Real.pi) by field_simp [hkp.ne'],
        abs_div, abs_of_pos hkp, div_div, mul_comm Real.pi (k : ℝ)]
      exact div_le_div_of_nonneg_right (hbd k) hkp.le
    simpa using hdiff0.add_const (m : ℝ)
  have hrot : hillRotationNumber Ψ = (m : ℝ) :=
    tendsto_nhds_unique (tendsto_hillRotationNumber_of_periodic Ψ hper) htend
  have hm_nn : 0 ≤ m := by
    exact_mod_cast (hrot ▸ hillRotationNumber_nonneg_of_periodic Ψ hper : (0 : ℝ) ≤ m)
  have hw_eq : (hillWindingNumber Ψ : ℝ) = (m : ℝ) := by
    rw [hillWindingNumber_def, hrot]
    have hcast : (m : ℝ) = ((m.toNat : ℕ) : ℝ) := by exact_mod_cast (Int.toNat_of_nonneg hm_nn).symm
    rw [hcast, Nat.floor_natCast]
  exact ⟨fun φ ↦ by rw [hm_shift φ, hw_eq], by rw [hrot, hw_eq]⟩

private lemma surjective_hillAngleLift_of_winding_pos {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (M : SL(2, ℝ))
    (hM : sl2AngleLift M (Real.pi / 2) = Real.pi / 2)
    (hm : Ψ.monodromyMatrix (2 * Real.pi) = M ∨ Ψ.monodromyMatrix (2 * Real.pi) = -M)
    (hw : 1 ≤ hillWindingNumber Ψ) :
    Function.Surjective (hillAngleLift Ψ) := by
  have hshift := (hillAngleLift_add_period_of_fixed_pi_div_two Ψ hper M hM hm).1
  set n : ℕ := hillWindingNumber Ψ
  let T : ℝ → ℝ := fun x ↦ sl2AngleLift M x + (n : ℝ) * Real.pi
  have hT_sm : StrictMono T := (strictMono_sl2AngleLift M).add_const _
  have hT_pi (x : ℝ) (j : ℤ) : T (x + j * Real.pi) = T x + j * Real.pi := by
    dsimp [T]; rw [sl2AngleLift_add_int_mul_pi]; ring
  have hT_iter_pi (k : ℕ) (x : ℝ) (j : ℤ) : T^[k] (x + j * Real.pi) = T^[k] x + j * Real.pi := by
    induction k with
    | zero => simp
    | succ m ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, hT_pi]
  have hT_fix (k : ℕ) : T^[k] (Real.pi / 2) = Real.pi / 2 + ((k * n : ℕ) : ℝ) * Real.pi := by
    induction k with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih,
        show Real.pi / 2 + ((m * n : ℕ) : ℝ) * Real.pi =
          Real.pi / 2 + (((m * n : ℕ) : ℤ) : ℝ) * Real.pi by push_cast; rfl,
        hT_pi]
      dsimp [T]; rw [hM]; push_cast; ring
  have hθ_iter (φ : ℝ) (k : ℕ) : hillAngleLift Ψ (φ + 2 * Real.pi * k) =
    T^[k] (hillAngleLift Ψ φ) := by
    induction k with
    | zero => simp
    | succ m ih =>
      push_cast
      rw [show φ + 2 * Real.pi * ((m : ℝ) + 1) = (φ + 2 * Real.pi * m) + 2 * Real.pi by ring,
        hshift, ih, Function.iterate_succ_apply']
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hw
  intro y
  let j₀ : ℤ := ⌊(hillAngleLift Ψ 0 - Real.pi / 2) / Real.pi⌋
  have hj₀ : Real.pi / 2 + j₀ * Real.pi ≤ hillAngleLift Ψ 0 := by
    have := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le ((hillAngleLift Ψ 0 -
      Real.pi / 2) / Real.pi))
    linarith
  obtain ⟨k₁, hk₁⟩ := exists_nat_gt ((y - Real.pi / 2) / Real.pi - (j₀ : ℝ))
  have hhi : y ≤ hillAngleLift Ψ (2 * Real.pi * k₁) := by
    have h1 : hillAngleLift Ψ (2 * Real.pi * k₁) = T^[k₁] (hillAngleLift Ψ 0) := by
      simpa using hθ_iter 0 k₁
    rw [h1]
    have h2 : Real.pi / 2 + ((k₁ * n : ℕ) : ℝ) * Real.pi + j₀ * Real.pi ≤
        T^[k₁] (hillAngleLift Ψ 0) := by
      rw [← hT_fix k₁, ← hT_iter_pi k₁]; exact hT_sm.monotone.iterate k₁ hj₀
    have hk₁' : y - Real.pi / 2 < ((k₁ : ℝ) + j₀) * Real.pi := by
      have := (div_lt_iff₀ Real.pi_pos).mp (show (y - Real.pi / 2) / Real.pi < (k₁ : ℝ) +
        j₀ by linarith)
      linarith
    have hkn : (k₁ : ℝ) ≤ ((k₁ * n : ℕ) : ℝ) := by
      push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k₁]
    nlinarith [Real.pi_pos]
  let r : ℤ := ⌊(y - Real.pi / 2) / Real.pi⌋
  have hr : Real.pi / 2 + r * Real.pi ≤ y := by
    have := (le_div_iff₀ Real.pi_pos).mp (Int.floor_le ((y - Real.pi / 2) / Real.pi))
    linarith
  obtain ⟨k₂, hk₂⟩ := exists_nat_gt ((hillAngleLift Ψ 0 - Real.pi / 2) / Real.pi - (r : ℝ))
  have hlo : hillAngleLift Ψ (-(2 * Real.pi * k₂)) ≤ y := by
    have h1 : T^[k₂] (hillAngleLift Ψ (-(2 * Real.pi * k₂))) = hillAngleLift Ψ 0 := by
      have h := hθ_iter (-(2 * Real.pi * k₂)) k₂
      rw [neg_add_cancel] at h
      exact h.symm
    have h2 : hillAngleLift Ψ 0 < T^[k₂] (Real.pi / 2 + r * Real.pi) := by
      rw [hT_iter_pi k₂, hT_fix k₂]
      have hk₂' : hillAngleLift Ψ 0 - Real.pi / 2 < ((k₂ : ℝ) + r) * Real.pi := by
        have := (div_lt_iff₀ Real.pi_pos).mp
          (show (hillAngleLift Ψ 0 - Real.pi / 2) / Real.pi < (k₂ : ℝ) + r by linarith)
        linarith
      have hkn : (k₂ : ℝ) ≤ ((k₂ * n : ℕ) : ℝ) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k₂]
      nlinarith [Real.pi_pos]
    have hlt : hillAngleLift Ψ (-(2 * Real.pi * k₂)) < Real.pi / 2 + r * Real.pi := by
      by_contra hge
      have := (hT_sm.monotone.iterate k₂) (not_lt.mp hge)
      linarith
    linarith
  have hab : -(2 * Real.pi * k₂) ≤ 2 * Real.pi * k₁ := by
    linarith [mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg (α := ℝ) k₁),
      mul_nonneg Real.two_pi_pos.le (Nat.cast_nonneg (α := ℝ) k₂)]
  obtain ⟨φ, -, hφ⟩ := intermediate_value_Icc hab (contDiff_hillAngleLift Ψ).continuous.continuousOn
    ⟨hlo, hhi⟩
  exact ⟨φ, hφ⟩

private lemma psi₁_ne_zero_of_winding_zero {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (M : SL(2, ℝ))
    (hM : sl2AngleLift M (Real.pi / 2) = Real.pi / 2)
    (hm : Ψ.monodromyMatrix (2 * Real.pi) = M ∨ Ψ.monodromyMatrix (2 * Real.pi) = -M)
    (hw : hillWindingNumber Ψ = 0) (φ : ℝ) : Ψ.ψ₁ φ ≠ 0 := by
  intro hz
  have hshift := (hillAngleLift_add_period_of_fixed_pi_div_two Ψ hper M hM hm).1 φ
  rw [hw, Nat.cast_zero, zero_mul, add_zero] at hshift
  have hcos : Real.cos (hillAngleLift Ψ φ) = 0 := by
    have h1 := hillBasis_ψ₁_eq_radius_mul_cos Ψ φ
    rw [hz] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (hillRadius_pos Ψ φ).ne'
  obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp hcos
  have hθ : hillAngleLift Ψ φ = Real.pi / 2 + k * Real.pi := by linarith
  have hfix : sl2AngleLift M (hillAngleLift Ψ φ) = hillAngleLift Ψ φ := by
    rw [hθ, sl2AngleLift_add_int_mul_pi, hM]
  rw [hfix] at hshift
  exact (strictMono_hillAngleLift Ψ (by linarith [Real.two_pi_pos] : φ < φ +
    2 * Real.pi)).ne' hshift

private lemma hillAngleLift_step_pi_of_consecutive_zeros {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    {a b : ℝ} (hab : a < b) (ha : Ψ.ψ₁ a = 0) (hb : Ψ.ψ₁ b = 0)
    (hopen : ∀ x ∈ Set.Ioo a b, Ψ.ψ₁ x ≠ 0) :
    hillAngleLift Ψ b = hillAngleLift Ψ a + Real.pi := by
  have hcos_iff (x : ℝ) : Ψ.ψ₁ x = 0 ↔ Real.cos (hillAngleLift Ψ x) = 0 := by
    rw [hillBasis_ψ₁_eq_radius_mul_cos Ψ x, mul_eq_zero,
      or_iff_right (hillRadius_pos Ψ x).ne']
  obtain ⟨ka, hka⟩ := Real.cos_eq_zero_iff.mp ((hcos_iff a).mp ha)
  obtain ⟨kb, hkb⟩ := Real.cos_eq_zero_iff.mp ((hcos_iff b).mp hb)
  have hlt : hillAngleLift Ψ a < hillAngleLift Ψ b := strictMono_hillAngleLift Ψ hab
  have hle : hillAngleLift Ψ b ≤ hillAngleLift Ψ a + Real.pi := by
    by_contra hgt
    push Not at hgt
    obtain ⟨x, hxIcc, hx⟩ := intermediate_value_Icc hab.le
      (contDiff_hillAngleLift Ψ).continuous.continuousOn
      ⟨by linarith [Real.pi_pos], hgt.le⟩
    have hxa : a < x := lt_of_le_of_ne hxIcc.1 fun h ↦ by
      rw [← h] at hx; linarith [Real.pi_pos]
    have hxb : x < b := lt_of_le_of_ne hxIcc.2 fun h ↦ by
      rw [h] at hx; linarith
    have hcx : Real.cos (hillAngleLift Ψ x) = 0 := by
      rw [hx, Real.cos_add_pi, (hcos_iff a).mp ha, neg_zero]
    exact hopen x ⟨hxa, hxb⟩ ((hcos_iff x).mpr hcx)
  have hka_lt : ka < kb := by
    have : (ka : ℝ) < kb := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  have hkb_le : kb ≤ ka + 1 := by
    have : (kb : ℝ) ≤ ka + 1 := by nlinarith [Real.pi_pos]
    exact_mod_cast this
  have hkeq : kb = ka + 1 := by omega
  rw [hkb, hka, hkeq]; push_cast; ring

private lemma hillWindingNumber_of_cos_half_zeros {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) (M : SL(2, ℝ))
    (hM : sl2AngleLift M (Real.pi / 2) = Real.pi / 2)
    (hm : Ψ.monodromyMatrix (2 * Real.pi) = M ∨ Ψ.monodromyMatrix (2 * Real.pi) = -M)
    {n : ℕ} (hn : 1 ≤ n)
    (hzeros : ∀ φ : ℝ, Ψ.ψ₁ φ = 0 ↔ Real.cos ((n : ℝ) * φ / 2) = 0) :
    hillWindingNumber Ψ = n := by
  have hn0 : (0 : ℝ) < n := by positivity
  let φ : ℕ → ℝ := fun j ↦ (2 * (j : ℝ) + 1) * Real.pi / n
  have hφ_zero (j : ℕ) : Ψ.ψ₁ (φ j) = 0 := by
    rw [hzeros]
    have harg : (n : ℝ) * φ j / 2 = (2 * (j : ℝ) + 1) * Real.pi / 2 := by
      dsimp [φ]; field_simp [hn0.ne']
    rw [harg, Real.cos_eq_zero_iff]
    exact ⟨j, by push_cast; ring⟩
  have hφ_open (j : ℕ) (x : ℝ) (hx : x ∈ Set.Ioo (φ j) (φ (j + 1))) : Ψ.ψ₁ x ≠ 0 := by
    intro hz
    obtain ⟨k, hk⟩ := Real.cos_eq_zero_iff.mp ((hzeros x).mp hz)
    have hlo : (2 * (j : ℝ) + 1) * Real.pi / 2 < (n : ℝ) * x / 2 := by
      have := mul_lt_mul_of_pos_left hx.1 hn0
      dsimp [φ] at this
      rw [mul_div_cancel₀ _ hn0.ne'] at this; linarith
    have hhi : (n : ℝ) * x / 2 < (2 * ((j + 1 : ℕ) : ℝ) + 1) * Real.pi / 2 := by
      have := mul_lt_mul_of_pos_left hx.2 hn0
      dsimp [φ] at this
      rw [mul_div_cancel₀ _ hn0.ne'] at this; linarith
    rw [hk] at hlo hhi
    have h1 : (j : ℤ) < k := by
      have : (j : ℝ) < k := by nlinarith [Real.pi_pos]
      exact_mod_cast this
    have h2 : k < (j : ℤ) + 1 := by
      have : (k : ℝ) < (j : ℝ) + 1 := by push_cast at hhi; nlinarith [Real.pi_pos]
      exact_mod_cast this
    omega
  have hstep (j : ℕ) : hillAngleLift Ψ (φ j) = hillAngleLift Ψ (φ 0) + (j : ℝ) * Real.pi := by
    induction j with
    | zero => simp
    | succ m ih =>
      have hlt : φ m < φ (m + 1) := by
        dsimp [φ]; rw [div_lt_div_iff_of_pos_right hn0]; push_cast; nlinarith [Real.pi_pos]
      rw [hillAngleLift_step_pi_of_consecutive_zeros Ψ hlt (hφ_zero m) (hφ_zero (m + 1))
        (hφ_open m), ih]
      push_cast; ring
  have hφn : φ n = φ 0 + 2 * Real.pi := by
    dsimp [φ]; field_simp [hn0.ne']; ring
  have hshift := (hillAngleLift_add_period_of_fixed_pi_div_two Ψ hper M hM hm).1 (φ 0)
  rw [← hφn, hstep n] at hshift
  have hcos0 : Real.cos (hillAngleLift Ψ (φ 0)) = 0 := by
    have h1 := hillBasis_ψ₁_eq_radius_mul_cos Ψ (φ 0)
    rw [hφ_zero 0] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left (hillRadius_pos Ψ (φ 0)).ne'
  obtain ⟨k₀, hk₀⟩ := Real.cos_eq_zero_iff.mp hcos0
  have hfix : sl2AngleLift M (hillAngleLift Ψ (φ 0)) = hillAngleLift Ψ (φ 0) := by
    rw [show hillAngleLift Ψ (φ 0) = Real.pi / 2 + k₀ * Real.pi by linarith,
      sl2AngleLift_add_int_mul_pi, hM]
  rw [hfix] at hshift
  have heq : ((hillWindingNumber Ψ : ℕ) : ℝ) = (n : ℝ) := by nlinarith [Real.pi_pos]
  exact_mod_cast heq

private lemma virasoroAct_eq_of_prepotential_eq_of_psi₁_pos {L₁ L₂ : ℝ → ℝ}
    (Ψ₁ : ODE.HillBasis L₁) (Ψ₂ : ODE.HillBasis L₂)
    (f : Dynamics.CircleDiffLift (2 * Real.pi))
    (h1 : ∀ φ, 0 < Ψ₁.ψ₁ φ) (h2 : ∀ φ, 0 < Ψ₂.ψ₁ φ)
    (hF : ∀ φ, hillPrepotentialReal Ψ₁ (f φ) = hillPrepotentialReal Ψ₂ φ) :
    virasoroAct f L₁ = L₂ := by
  refine virasoroAct_eq_of_hillAngleLift_eq Ψ₁ Ψ₂ f 0 fun φ ↦ ?_
  simp only [Int.cast_zero, mul_zero, add_zero]
  have ha₁ : hillAngleLift Ψ₁ (f φ) ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (hillAngleLift_abs_lt_pi_div_two_of_psi₁_pos Ψ₁ h1 (f φ))
  have ha₂ : hillAngleLift Ψ₂ φ ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    abs_lt.mp (hillAngleLift_abs_lt_pi_div_two_of_psi₁_pos Ψ₂ h2 φ)
  refine Real.strictMonoOn_tan.injOn ha₁ ha₂ ?_
  have htan (L : ℝ → ℝ) (Ψ : ODE.HillBasis L) (x : ℝ) :
      Real.tan (hillAngleLift Ψ x) = hillPrepotentialReal Ψ x := by
    rw [Real.tan_eq_sin_div_cos, hillPrepotentialReal_def,
      hillBasis_ψ₁_eq_radius_mul_cos Ψ x, hillBasis_ψ₂_eq_radius_mul_sin Ψ x,
      mul_div_mul_left _ _ (hillRadius_pos Ψ x).ne']
  rw [htan L₁ Ψ₁ (f φ), htan L₂ Ψ₂ φ, hF φ]

/-! ### 3. Exact `hillWindingNumber` Values on All Six Model Families -/

theorem hillWindingNumber_degBasis (n : ℕ) (hn : 1 ≤ n) :
    hillWindingNumber (degBasis n hn) = n := by
  have hθ : ∀ φ, hillAngleLift (degBasis n hn) φ = ((n : ℝ) / 2) * φ :=
    hillAngleLift_of_const_cos_sin (degBasis n hn) (by positivity)
      (degBasis_ψ₁ n hn) (degBasis_ψ₂ n hn)
  have hrot : hillRotationNumber (degBasis n hn) = (n : ℝ) :=
    hillRotationNumber_of_linear_shift (degBasis n hn) (fun _ ↦ rfl) (n : ℝ) fun φ ↦ by
      rw [hθ, hθ]; ring
  rw [hillWindingNumber_def, hrot, Nat.floor_natCast]

theorem hillWindingNumber_ellBasis (α : ℝ) (n₀ : ℕ) (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hc : 0 < α + n₀) :
    hillWindingNumber (ellBasis α n₀ hc) = n₀ := by
  have hθ : ∀ φ, hillAngleLift (ellBasis α n₀ hc) φ = ((α + n₀) / 2) * φ :=
    hillAngleLift_of_const_cos_sin (ellBasis α n₀ hc) (by positivity)
      (ellBasis_ψ₁ α n₀ hc) (ellBasis_ψ₂ α n₀ hc)
  have hrot : hillRotationNumber (ellBasis α n₀ hc) = α + n₀ :=
    hillRotationNumber_of_linear_shift (ellBasis α n₀ hc) (fun _ ↦ rfl) (α + n₀) fun φ ↦ by
      rw [hθ, hθ]; ring
  rw [hillWindingNumber_def, hrot]
  exact Nat.floor_eq_iff (by linarith [hα.1, Nat.cast_nonneg (α := ℝ) n₀]) |>.mpr
    ⟨by linarith [hα.1], by linarith [hα.2]⟩

theorem hillWindingNumber_hypStdBasis (ℓ : ℝ) (hℓ : 0 < ℓ) :
    hillWindingNumber (hypStdBasis ℓ hℓ) = 0 := by
  have hrot := hillRotationNumber_eq_zero_of_psi₁_pos (hypStdBasis ℓ hℓ) (fun _ ↦ rfl) fun φ ↦ by
    rw [hypStdBasis_ψ₁]; exact div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hℓ)
  rw [hillWindingNumber_def, hrot, Nat.floor_zero]

theorem hillWindingNumber_smoothExoticHypBasis (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) :
    hillWindingNumber (smoothExoticHypBasis ℓ n hn hℓ) = n :=
  hillWindingNumber_of_cos_half_zeros (smoothExoticHypBasis ℓ n hn hℓ)
    (periodic_smoothExoticHypPot ℓ hn hℓ) (hyperbolicModel ℓ)
    (sl2AngleLift_hyperbolicModel_pi_div_two ℓ)
    (by rw [monodromyMatrix_smoothExoticHypBasis]; exact neg_one_pow_sl2_eq_one_or_neg_one n _)
    hn (smoothExoticHypBasis_ψ₁_eq_zero_iff ℓ n hn hℓ)

theorem hillWindingNumber_exoticHypBasis (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ)
    (hℓn : ℓ < n) :
    hillWindingNumber (exoticHypBasis ℓ n hn hℓ hℓn) = n :=
  hillWindingNumber_of_cos_half_zeros (exoticHypBasis ℓ n hn hℓ hℓn)
    (periodic_exoticHypPotPaper ℓ n) (hyperbolicModel ℓ)
    (sl2AngleLift_hyperbolicModel_pi_div_two ℓ)
    (by rw [monodromyMatrix_exoticHypBasis]; exact neg_one_pow_sl2_eq_one_or_neg_one n _)
    hn (exoticHypBasis_ψ₁_eq_zero_iff ℓ n hn hℓ hℓn)

theorem hillWindingNumber_parStdBasis : hillWindingNumber parStdBasis = 0 := by
  have hrot := hillRotationNumber_eq_zero_of_psi₁_pos parStdBasis (fun _ ↦ rfl) fun _ ↦ by
    rw [parStdBasis_ψ₁]; exact Real.sqrt_pos.mpr Real.two_pi_pos
  rw [hillWindingNumber_def, hrot, Nat.floor_zero]

theorem hillWindingNumber_exoticParBasis (s t : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hst : -(Real.pi * n) < s * t) :
    hillWindingNumber (exoticParBasis s t n hn hst) = n :=
  hillWindingNumber_of_cos_half_zeros (exoticParBasis s t n hn hst)
    (periodic_exoticParPotDeformed s t n) (parabolicLowerModel (s * t))
    (sl2AngleLift_parabolicLowerModel_pi_div_two (s * t))
    (by rw [monodromyMatrix_exoticParBasis]; exact neg_one_pow_sl2_eq_one_or_neg_one n _)
    hn (exoticParBasis_ψ₁_eq_zero_iff s t n hn hst)

theorem hillWindingNumber_orbitBasis (τ : OrbitType) :
    hillWindingNumber (orbitBasis τ) = orbitWindingNumber τ := by
  cases τ with
  | deg n hn => exact hillWindingNumber_degBasis n hn
  | ell α n₀ hα =>
      exact hillWindingNumber_ellBasis α n₀ hα
        (add_pos_of_pos_of_nonneg hα.1 (Nat.cast_nonneg n₀))
  | hypStd ℓ hℓ => exact hillWindingNumber_hypStdBasis ℓ hℓ
  | hypExotic ℓ n hn hℓ => exact hillWindingNumber_smoothExoticHypBasis ℓ n hn hℓ
  | parStd => exact hillWindingNumber_parStdBasis
  | parExotic s n hn hs =>
      change hillWindingNumber (hillBasisCast (exoticParPotDeformed_one_eq s n)
        (exoticParBasis s 1 n hn _)) = n
      rw [hillWindingNumber_hillBasisCast]
      exact hillWindingNumber_exoticParBasis s 1 n hn _

/-! ### 4. Master Angle-Conjugacy Lemma and Exotic Same-Orbit Equivalences -/

/-- Master angle-conjugacy criterion: if `hillAngleLift Ψ₁` is surjective and `hillAngleLift Ψ₁`,
`hillAngleLift Ψ₂` intertwine the $2\pi$-shift with the same period map `T : ℝ → ℝ`, then
`L₂ ∈ coadjointOrbit L₁`. -/
theorem mem_coadjointOrbit_of_hillAngleLift_period_eq {L₁ L₂ : ℝ → ℝ}
    (Ψ₁ : ODE.HillBasis L₁) (Ψ₂ : ODE.HillBasis L₂) (T : ℝ → ℝ)
    (hsurj₁ : Function.Surjective (hillAngleLift Ψ₁))
    (hT₁ : ∀ φ : ℝ, hillAngleLift Ψ₁ (φ + 2 * Real.pi) = T (hillAngleLift Ψ₁ φ))
    (hT₂ : ∀ φ : ℝ, hillAngleLift Ψ₂ (φ + 2 * Real.pi) = T (hillAngleLift Ψ₂ φ)) :
    L₂ ∈ coadjointOrbit L₁ := by
  let o := StrictMono.orderIsoOfSurjective (hillAngleLift Ψ₁) (strictMono_hillAngleLift Ψ₁) hsurj₁
  let e := o.toEquiv
  obtain ⟨he_cd, he_deriv⟩ := contDiff_of_strictMono_deriv_pos_inv
    (contDiff_hillAngleLift Ψ₁) (deriv_hillAngleLift_pos Ψ₁) hsurj₁
  have he_apply (y : ℝ) : hillAngleLift Ψ₁ (e.symm y) = y := by
    have hcoe : ⇑o = hillAngleLift Ψ₁ :=
      StrictMono.coe_orderIsoOfSurjective (hillAngleLift Ψ₁) (strictMono_hillAngleLift Ψ₁) hsurj₁
    change hillAngleLift Ψ₁ (o.symm y) = y
    rw [← hcoe]
    exact o.apply_symm_apply y
  let g : ℝ → ℝ := fun φ ↦ e.symm (hillAngleLift Ψ₂ φ)
  have hg_cd : ContDiff ℝ ∞ g := he_cd.comp (contDiff_hillAngleLift Ψ₂)
  have hg_pos (φ : ℝ) : 0 < deriv g φ := by
    have hd : deriv g φ =
        deriv e.symm (hillAngleLift Ψ₂ φ) * deriv (hillAngleLift Ψ₂) φ :=
      deriv_comp φ (he_cd.differentiable (by decide) _)
        ((contDiff_hillAngleLift Ψ₂).differentiable (by decide) φ)
    rw [hd, he_deriv]
    exact mul_pos (inv_pos.mpr (deriv_hillAngleLift_pos Ψ₁ _)) (deriv_hillAngleLift_pos Ψ₂ φ)
  have hg_per (φ : ℝ) : g (φ + 2 * Real.pi) = g φ + 2 * Real.pi := by
    apply (strictMono_hillAngleLift Ψ₁).injective
    dsimp only [g]
    rw [he_apply, hT₂ φ, hT₁, he_apply]
  let f : Dynamics.CircleDiffLift (2 * Real.pi) := ⟨g, hg_cd, hg_per, hg_pos⟩
  refine mem_coadjointOrbit_iff.mpr ⟨f, virasoroAct_eq_of_hillAngleLift_eq Ψ₁ Ψ₂ f 0 fun φ ↦ ?_⟩
  simp only [Int.cast_zero, mul_zero, add_zero]
  exact he_apply (hillAngleLift Ψ₂ φ)

/-- The paper's exotic hyperbolic potential $L_{\ell,n}$ ($0 < \ell < n$) lies in the same
Virasoro coadjoint orbit as the globally smooth representative $L_{\ell,n}^{\mathrm{sm}}$. -/
theorem exoticHypPotPaper_mem_coadjointOrbit_smoothExoticHypPot {ℓ : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hℓ : 0 < ℓ) (hℓn : ℓ < n) :
    exoticHypPotPaper ℓ n ∈ coadjointOrbit (smoothExoticHypPot ℓ n) := by
  let Ψ₁ := smoothExoticHypBasis ℓ n hn hℓ
  let Ψ₂ := exoticHypBasis ℓ n hn hℓ hℓn
  have hm₁ : Ψ₁.monodromyMatrix (2 * Real.pi) = hyperbolicModel ℓ ∨
      Ψ₁.monodromyMatrix (2 * Real.pi) = -hyperbolicModel ℓ := by
    rw [monodromyMatrix_smoothExoticHypBasis]; exact neg_one_pow_sl2_eq_one_or_neg_one n _
  have hm₂ : Ψ₂.monodromyMatrix (2 * Real.pi) = hyperbolicModel ℓ ∨
      Ψ₂.monodromyMatrix (2 * Real.pi) = -hyperbolicModel ℓ := by
    rw [monodromyMatrix_exoticHypBasis]; exact neg_one_pow_sl2_eq_one_or_neg_one n _
  have hT₁ := (hillAngleLift_add_period_of_fixed_pi_div_two Ψ₁
    (periodic_smoothExoticHypPot ℓ hn hℓ) (hyperbolicModel ℓ)
    (sl2AngleLift_hyperbolicModel_pi_div_two ℓ) hm₁).1
  have hT₂ := (hillAngleLift_add_period_of_fixed_pi_div_two Ψ₂
    (periodic_exoticHypPotPaper ℓ n) (hyperbolicModel ℓ)
    (sl2AngleLift_hyperbolicModel_pi_div_two ℓ) hm₂).1
  rw [hillWindingNumber_smoothExoticHypBasis] at hT₁
  rw [hillWindingNumber_exoticHypBasis] at hT₂
  have hsurj₁ : Function.Surjective (hillAngleLift Ψ₁) :=
    surjective_hillAngleLift_of_winding_pos Ψ₁ (periodic_smoothExoticHypPot ℓ hn hℓ)
      (hyperbolicModel ℓ) (sl2AngleLift_hyperbolicModel_pi_div_two ℓ) hm₁
      (by rw [hillWindingNumber_smoothExoticHypBasis]; exact hn)
  exact mem_coadjointOrbit_of_hillAngleLift_period_eq Ψ₁ Ψ₂
    (fun x ↦ sl2AngleLift (hyperbolicModel ℓ) x + (n : ℝ) * Real.pi) hsurj₁ hT₁ hT₂

/-- Every smooth deformed exotic parabolic potential $L_{s,t,n}$ ($t > 0$, $-\pi n < st$) lies in
the same Virasoro coadjoint orbit as the canonical representative $L_{s,n} = L_{s,1,n}$. -/
theorem exoticParPotDeformed_mem_coadjointOrbit_exoticParPot {s t : ℝ} {n : ℕ} (hn : 1 ≤ n)
    (hs : s = 1 ∨ s = -1) (ht : 0 < t) (hst : -(Real.pi * n) < s * t) :
    exoticParPotDeformed s t n ∈ coadjointOrbit (exoticParPot s n) := by
  let Ψ₁ := hillBasisCast (exoticParPotDeformed_one_eq s n)
    (exoticParBasis s 1 n hn (exoticPar_neg_pi_mul_lt_one hn hs))
  let Ψ₂₀ := exoticParBasis s t n hn hst
  let a := Real.sqrt t
  have ha : a ≠ 0 := (Real.sqrt_pos.mpr ht).ne'
  let D : SL(2, ℝ) := Matrix.SpecialLinearGroup.diag2 a ha
  let Ψ₂ := D • Ψ₂₀
  have hD_conj : D * parabolicLowerModel (s * t) * D⁻¹ = parabolicLowerModel s := by
    rw [mul_inv_eq_iff_eq_mul]
    have hD00 : D 0 0 = a := by simp [D, Matrix.SpecialLinearGroup.diag2_coe']
    have hD01 : D 0 1 = 0 := by simp [D, Matrix.SpecialLinearGroup.diag2_coe']
    have hD10 : D 1 0 = 0 := by simp [D, Matrix.SpecialLinearGroup.diag2_coe']
    have hD11 : D 1 1 = a⁻¹ := by simp [D, Matrix.SpecialLinearGroup.diag2_coe']
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply, Fin.sum_univ_two,
        hD00, hD01, hD10, hD11,
        parabolicLowerModel_apply_zero_zero, parabolicLowerModel_apply_zero_one,
        parabolicLowerModel_apply_one_zero, parabolicLowerModel_apply_one_one]
    have hsq : a ^ 2 = t := Real.sq_sqrt ht.le
    field_simp [ha]; rw [hsq]; ring
  have hm₁ : Ψ₁.monodromyMatrix (2 * Real.pi) = parabolicLowerModel s ∨
      Ψ₁.monodromyMatrix (2 * Real.pi) = -parabolicLowerModel s := by
    rw [monodromyMatrix_hillBasisCast, monodromyMatrix_exoticParBasis, mul_one]
    exact neg_one_pow_sl2_eq_one_or_neg_one n _
  have hm₂ : Ψ₂.monodromyMatrix (2 * Real.pi) = parabolicLowerModel s ∨
      Ψ₂.monodromyMatrix (2 * Real.pi) = -parabolicLowerModel s := by
    rw [ODE.HillBasis.monodromyMatrix_smul, monodromyMatrix_exoticParBasis]
    rcases neg_one_pow_sl2_eq_one_or_neg_one n (parabolicLowerModel (s * t)) with h | h
    · rw [h, hD_conj]; exact Or.inl rfl
    · rw [h, mul_neg, neg_mul, hD_conj]; exact Or.inr rfl
  have hper₁ : Function.Periodic (exoticParPot s n) (2 * Real.pi) := by
    rw [← exoticParPotDeformed_one_eq]; exact periodic_exoticParPotDeformed s 1 n
  have hper₂ : Function.Periodic (exoticParPotDeformed s t n) (2 * Real.pi) :=
    periodic_exoticParPotDeformed s t n
  have hw₁ : hillWindingNumber Ψ₁ = n := by
    rw [hillWindingNumber_hillBasisCast]; exact hillWindingNumber_exoticParBasis s 1 n hn _
  have hw₂ : hillWindingNumber Ψ₂ = n := by
    rw [hillWindingNumber_smul D Ψ₂₀ hper₂]; exact hillWindingNumber_exoticParBasis s t n hn hst
  have hT₁ := (hillAngleLift_add_period_of_fixed_pi_div_two Ψ₁ hper₁ (parabolicLowerModel s)
    (sl2AngleLift_parabolicLowerModel_pi_div_two s) hm₁).1
  have hT₂ := (hillAngleLift_add_period_of_fixed_pi_div_two Ψ₂ hper₂ (parabolicLowerModel s)
    (sl2AngleLift_parabolicLowerModel_pi_div_two s) hm₂).1
  rw [hw₁] at hT₁
  rw [hw₂] at hT₂
  have hsurj₁ : Function.Surjective (hillAngleLift Ψ₁) :=
    surjective_hillAngleLift_of_winding_pos Ψ₁ hper₁ (parabolicLowerModel s)
      (sl2AngleLift_parabolicLowerModel_pi_div_two s) hm₁ (by rw [hw₁]; exact hn)
  exact mem_coadjointOrbit_of_hillAngleLift_period_eq Ψ₁ Ψ₂
    (fun x ↦ sl2AngleLift (parabolicLowerModel s) x + (n : ℝ) * Real.pi) hsurj₁ hT₁ hT₂

/-! ### 5. Non-Existence of `(0, 0)` and `(-, 0)` Orbits -/

/-- No smooth $2\pi$-periodic Hill potential with degenerate monodromy $\pm I$ has winding number
$0$ (non-existence of the `(0, 0)` orbit). -/
theorem hillWindingNumber_pos_of_isDegenerateSL2 {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi))
    (hdeg : IsDegenerateSL2 (Ψ.monodromyMatrix (2 * Real.pi))) :
    1 ≤ hillWindingNumber Ψ := by
  by_contra hlt
  have hw0 : hillWindingNumber Ψ = 0 := by omega
  have hm := (Matrix.SpecialLinearGroup.isDegenerateSL2_iff _).mp hdeg
  have hshift := (hillAngleLift_add_period_of_fixed_pi_div_two Ψ hper 1
    (sl2AngleLift_one (Real.pi / 2)) hm).1 0
  rw [hw0, Nat.cast_zero, zero_mul, add_zero, sl2AngleLift_one, zero_add] at hshift
  exact (strictMono_hillAngleLift Ψ Real.two_pi_pos).ne' hshift

/-- No smooth $2\pi$-periodic Hill potential with negative-parabolic $\mathrm{PSL}(2,\mathbb{R})$
monodromy has winding number $0$ (non-existence of the `(-, 0)` orbit). -/
theorem not_parabolic_neg_winding_zero {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi))
    (hpar : IsConj (Ψ.monodromyMatrix (2 * Real.pi) : PSL(2, ℝ))
      (parabolicLowerModel (-1) : PSL(2, ℝ))) :
    1 ≤ hillWindingNumber Ψ := by
  obtain ⟨S, hSm⟩ := exists_smul_monodromy_eq_or_neg Ψ (isConj_sl2_or_neg_of_psl hpar)
  by_contra hlt
  have hw0 : hillWindingNumber (S • Ψ) = 0 := by
    rw [hillWindingNumber_smul S Ψ hper]; omega
  have hne : ∀ φ, (S • Ψ).ψ₁ φ ≠ 0 := psi₁_ne_zero_of_winding_zero (S • Ψ) hper
    (parabolicLowerModel (-1)) (sl2AngleLift_parabolicLowerModel_pi_div_two (-1)) hSm hw0
  exact no_zero_winding_monodromy_parabolic_neg (S • Ψ) hper zero_lt_one hSm hne

/-! ### 6. Full Completeness, Pairwise Disjointness, and Unique Classification -/

private lemma exists_psi₁_pos_of_ne_zero {L : ℝ → ℝ} (Φ : ODE.HillBasis L)
    (hne : ∀ φ : ℝ, Φ.ψ₁ φ ≠ 0) :
    ∃ Φ' : ODE.HillBasis L,
      (∀ φ : ℝ, 0 < Φ'.ψ₁ φ) ∧
      Φ'.monodromyMatrix (2 * Real.pi) = Φ.monodromyMatrix (2 * Real.pi) := by
  have hsame (Ψ : ODE.HillBasis L) (h0 : 0 < Ψ.ψ₁ 0) (hne' : ∀ φ, Ψ.ψ₁ φ ≠ 0) (φ : ℝ) :
      0 < Ψ.ψ₁ φ := by
    by_contra hle
    have h0mem : (0 : ℝ) ∈ Set.uIcc (Ψ.ψ₁ 0) (Ψ.ψ₁ φ) :=
      mem_uIcc_of_ge (not_lt.mp hle) h0.le
    obtain ⟨t, -, ht⟩ := intermediate_value_uIcc Ψ.contDiff_ψ₁.continuous.continuousOn
      (a := 0) (b := φ) h0mem
    exact hne' t ht
  rcases lt_or_gt_of_ne (hne 0) with hneg | hpos
  · refine ⟨(-1 : SL(2, ℝ)) • Φ, hsame _ (by simp [ODE.smul_ψ₁]; linarith)
      (fun φ ↦ by simp [ODE.smul_ψ₁, hne φ]), ?_⟩
    rw [ODE.HillBasis.monodromyMatrix_smul]; simp
  · exact ⟨Φ, hsame Φ hpos hne, rfl⟩

private lemma exists_orbit_elliptic {L : ℝ → ℝ} (Ψ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) {α : ℝ} (hα : α ∈ Set.Ioo (0 : ℝ) 1)
    (hc : IsConj (Ψ.monodromyMatrix (2 * Real.pi)) (ellipticModel α) ∨
      IsConj (Ψ.monodromyMatrix (2 * Real.pi)) (-ellipticModel α)) :
    ∃ τ : OrbitType, L ∈ coadjointOrbit (orbitRep τ) := by
  obtain ⟨S, hSm⟩ := exists_smul_monodromy_eq_or_neg Ψ hc
  let Φ := S • Ψ
  have hex : ∃ m : ℤ, ∀ φ : ℝ,
      hillAngleLift Φ (φ + 2 * Real.pi) = hillAngleLift Φ φ + (α + m) * Real.pi := by
    obtain ⟨c, hc'⟩ := hillAngleLift_add_period Φ hper
    obtain ⟨k, hk⟩ := sl2AngleLift_ellipticModel α
    rcases hSm with hm | hm
    · refine ⟨2 * k + 2 * c, fun φ ↦ ?_⟩
      rw [hc' φ, hm, hk]; push_cast; ring
    · obtain ⟨j, hj⟩ := sl2AngleLift_neg (ellipticModel α)
      refine ⟨1 + 2 * k + 2 * j + 2 * c, fun φ ↦ ?_⟩
      rw [hc' φ, hm, hj, hk]; push_cast; ring
  obtain ⟨m, hm_shift⟩ := hex
  have hrot : hillRotationNumber Φ = α + m :=
    hillRotationNumber_of_linear_shift Φ hper (α + m) hm_shift
  have hnn : 0 ≤ α + m := hrot ▸ hillRotationNumber_nonneg_of_periodic Φ hper
  have hm_nn : 0 ≤ m := by
    have : (-1 : ℝ) < m := by linarith [hα.2]
    have hi : (-1 : ℤ) < m := by exact_mod_cast this
    omega
  let n₀ : ℕ := m.toNat
  have hn₀_cast : (n₀ : ℝ) = (m : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hm_nn
  have hcpos : 0 < α + n₀ := add_pos_of_pos_of_nonneg hα.1 (Nat.cast_nonneg n₀)
  refine ⟨.ell α n₀ hα, ?_⟩
  rw [orbitRep_ell]
  have hθ₁ (φ : ℝ) : hillAngleLift (ellBasis α n₀ hcpos) φ = ((α + n₀) / 2) * φ :=
    hillAngleLift_of_const_cos_sin (ellBasis α n₀ hcpos) (by positivity)
      (ellBasis_ψ₁ α n₀ hcpos) (ellBasis_ψ₂ α n₀ hcpos) φ
  have hsurj₁ : Function.Surjective (hillAngleLift (ellBasis α n₀ hcpos)) := fun y ↦
    ⟨2 * y / (α + n₀), by rw [hθ₁]; field_simp [hcpos.ne']⟩
  exact mem_coadjointOrbit_of_hillAngleLift_period_eq (ellBasis α n₀ hcpos) Φ
    (fun x ↦ x + (α + n₀) * Real.pi) hsurj₁
    (fun φ ↦ by rw [hθ₁, hθ₁]; ring)
    (fun φ ↦ by rw [hm_shift φ, hn₀_cast])

private lemma exists_orbit_hyperbolic_zero {L : ℝ → ℝ} (Φ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) {ℓ : ℝ} (hℓ : 0 < ℓ)
    (hm : Φ.monodromyMatrix (2 * Real.pi) = hyperbolicModel ℓ ∨
      Φ.monodromyMatrix (2 * Real.pi) = -hyperbolicModel ℓ)
    (hw : hillWindingNumber Φ = 0) :
    L ∈ coadjointOrbit (orbitRep (.hypStd ℓ hℓ)) := by
  have hne : ∀ φ, Φ.ψ₁ φ ≠ 0 := psi₁_ne_zero_of_winding_zero Φ hper (hyperbolicModel ℓ)
    (sl2AngleLift_hyperbolicModel_pi_div_two ℓ) hm hw
  obtain ⟨Φ', hpos, hmon'⟩ := exists_psi₁_pos_of_ne_zero Φ hne
  have hm' : Φ'.monodromyMatrix (2 * Real.pi) = hyperbolicModel ℓ := by
    rcases hmon'.symm ▸ hm with h | h
    · exact h
    · exfalso
      have h1 := Φ'.ψ₁_add_period hper 0
      simp only [zero_add, h, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
        hyperbolicModel_apply_zero_zero, hyperbolicModel_apply_zero_one, neg_zero, zero_mul,
        add_zero] at h1
      have hneg : Φ'.ψ₁ (2 * Real.pi) < 0 := by
        rw [h1]; exact mul_neg_of_neg_of_pos (neg_lt_zero.mpr (Real.exp_pos _)) (hpos 0)
      linarith [hpos (2 * Real.pi)]
  let F := hillPrepotentialReal Φ'
  have hF_cd : ContDiff ℝ ∞ F := by
    have : F = fun φ ↦ Φ'.ψ₂ φ / Φ'.ψ₁ φ := funext (hillPrepotentialReal_def Φ')
    rw [this]; exact Φ'.contDiff_ψ₂.div Φ'.contDiff_ψ₁ fun φ ↦ (hpos φ).ne'
  have hF_deriv (φ : ℝ) : deriv F φ = 1 / Φ'.ψ₁ φ ^ 2 :=
    deriv_hillPrepotentialReal Φ' (hpos φ).ne'
  have hF_sm : StrictMono F :=
    strictMono_of_deriv_pos fun φ ↦ by
      rw [hF_deriv φ]; exact div_pos one_pos (sq_pos_of_ne_zero (hpos φ).ne')
  have hF_shift (φ : ℝ) : F (φ + 2 * Real.pi) = Real.exp (2 * Real.pi * ℓ) * F φ := by
    have h1 := Φ'.ψ₁_add_period hper φ
    have h2 := Φ'.ψ₂_add_period hper φ
    simp only [hm', hyperbolicModel_apply_zero_zero, hyperbolicModel_apply_zero_one,
      hyperbolicModel_apply_one_zero, hyperbolicModel_apply_one_one, zero_mul, add_zero,
      zero_add] at h1 h2
    simp only [F, hillPrepotentialReal_def, h1, h2]
    rw [show 2 * Real.pi * ℓ = Real.pi * ℓ - -(Real.pi * ℓ) by ring, Real.exp_sub]
    field_simp [Real.exp_ne_zero _, (hpos φ).ne']
  have hF_pos (φ : ℝ) : 0 < F φ := by
    by_contra hle
    have h1 : 1 < Real.exp (2 * Real.pi * ℓ) := Real.one_lt_exp_iff.mpr (by positivity)
    have hlt : F φ < F (φ + 2 * Real.pi) := hF_sm (by linarith [Real.two_pi_pos])
    rw [hF_shift φ] at hlt
    nlinarith
  let g : ℝ → ℝ := fun φ ↦ Real.log (F φ) / ℓ
  have hg_cd : ContDiff ℝ ∞ g := (hF_cd.log fun φ ↦ (hF_pos φ).ne').div_const ℓ
  have hg_pos (φ : ℝ) : 0 < deriv g φ := by
    have hhd : HasDerivAt g (deriv F φ / F φ / ℓ) φ :=
      (((hF_cd.differentiable (by decide) φ).hasDerivAt.log (hF_pos φ).ne').div_const ℓ)
    rw [hhd.deriv, hF_deriv φ]
    exact div_pos (div_pos (div_pos one_pos (sq_pos_of_ne_zero (hpos φ).ne')) (hF_pos φ)) hℓ
  have hg_per (φ : ℝ) : g (φ + 2 * Real.pi) = g φ + 2 * Real.pi := by
    dsimp [g]
    rw [hF_shift φ, Real.log_mul (Real.exp_ne_zero _) (hF_pos φ).ne', Real.log_exp]
    field_simp [hℓ.ne']; ring
  let f : Dynamics.CircleDiffLift (2 * Real.pi) := ⟨g, hg_cd, hg_per, hg_pos⟩
  rw [orbitRep_hypStd]
  refine mem_coadjointOrbit_iff.mpr ⟨f, virasoroAct_eq_of_prepotential_eq_of_psi₁_pos
    (hypStdBasis ℓ hℓ) Φ' f
    (fun φ ↦ by rw [hypStdBasis_ψ₁]; exact div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr hℓ))
    hpos fun φ ↦ ?_⟩
  rw [hillPrepotentialReal_def, hypStdBasis_ψ₁, hypStdBasis_ψ₂,
    div_div_div_cancel_right₀ (Real.sqrt_ne_zero'.mpr hℓ), ← Real.exp_sub]
  have harg : ℓ / 2 * f φ - -(ℓ / 2 * f φ) = Real.log (F φ) := by
    change ℓ / 2 * (Real.log (F φ) / ℓ) - -(ℓ / 2 * (Real.log (F φ) / ℓ)) = Real.log (F φ)
    field_simp [hℓ.ne']; ring
  rw [harg, Real.exp_log (hF_pos φ)]

private lemma exists_orbit_parabolic_zero {L : ℝ → ℝ} (Φ : ODE.HillBasis L)
    (hper : Function.Periodic L (2 * Real.pi)) {s : ℝ} (hs : s = 1 ∨ s = -1)
    (hm : Φ.monodromyMatrix (2 * Real.pi) = parabolicLowerModel s ∨
      Φ.monodromyMatrix (2 * Real.pi) = -parabolicLowerModel s)
    (hw : hillWindingNumber Φ = 0) :
    L ∈ coadjointOrbit (orbitRep .parStd) := by
  have hne : ∀ φ, Φ.ψ₁ φ ≠ 0 := psi₁_ne_zero_of_winding_zero Φ hper (parabolicLowerModel s)
    (sl2AngleLift_parabolicLowerModel_pi_div_two s) hm hw
  rcases hs with rfl | rfl
  · obtain ⟨Φ', hpos, hmon'⟩ := exists_psi₁_pos_of_ne_zero Φ hne
    have hm' : Φ'.monodromyMatrix (2 * Real.pi) = parabolicLowerModel 1 := by
      rcases hmon'.symm ▸ hm with h | h
      · exact h
      · exfalso
        have h1 := Φ'.ψ₁_add_period hper 0
        simp only [zero_add, h, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
          parabolicLowerModel_apply_zero_zero, parabolicLowerModel_apply_zero_one, neg_zero,
          zero_mul, add_zero] at h1
        linarith [hpos 0, hpos (2 * Real.pi)]
    let F := hillPrepotentialReal Φ'
    have hF_cd : ContDiff ℝ ∞ F := by
      have : F = fun φ ↦ Φ'.ψ₂ φ / Φ'.ψ₁ φ := funext (hillPrepotentialReal_def Φ')
      rw [this]; exact Φ'.contDiff_ψ₂.div Φ'.contDiff_ψ₁ fun φ ↦ (hpos φ).ne'
    have hF_deriv (φ : ℝ) : deriv F φ = 1 / Φ'.ψ₁ φ ^ 2 :=
      deriv_hillPrepotentialReal Φ' (hpos φ).ne'
    have hF_shift (φ : ℝ) : F (φ + 2 * Real.pi) = F φ + 1 := by
      have h1 := Φ'.ψ₁_add_period hper φ
      have h2 := Φ'.ψ₂_add_period hper φ
      simp only [hm', parabolicLowerModel_apply_zero_zero, parabolicLowerModel_apply_zero_one,
        parabolicLowerModel_apply_one_zero, parabolicLowerModel_apply_one_one, one_mul, zero_mul,
        add_zero] at h1 h2
      simp only [F, hillPrepotentialReal_def, h1, h2]
      field_simp [(hpos φ).ne']; ring
    let g : ℝ → ℝ := fun φ ↦ 2 * Real.pi * F φ
    have hg_cd : ContDiff ℝ ∞ g := contDiff_const.mul hF_cd
    have hg_pos (φ : ℝ) : 0 < deriv g φ := by
      rw [deriv_const_mul _ (hF_cd.differentiable (by decide) φ), hF_deriv φ]
      exact mul_pos Real.two_pi_pos (div_pos one_pos (sq_pos_of_ne_zero (hpos φ).ne'))
    have hg_per (φ : ℝ) : g (φ + 2 * Real.pi) = g φ + 2 * Real.pi := by
      dsimp [g]; rw [hF_shift φ]; ring
    let f : Dynamics.CircleDiffLift (2 * Real.pi) := ⟨g, hg_cd, hg_per, hg_pos⟩
    rw [orbitRep_parStd]
    refine mem_coadjointOrbit_iff.mpr ⟨f, virasoroAct_eq_of_prepotential_eq_of_psi₁_pos
      parStdBasis Φ' f
      (fun _ ↦ by rw [parStdBasis_ψ₁]; exact Real.sqrt_pos.mpr Real.two_pi_pos) hpos fun φ ↦ ?_⟩
    rw [hillPrepotentialReal_parStdBasis]
    change 2 * Real.pi * F φ / (2 * Real.pi) = F φ
    exact mul_div_cancel_left₀ (F φ) Real.two_pi_pos.ne'
  · exact absurd hne (no_zero_winding_monodromy_parabolic_neg Φ hper zero_lt_one hm)

/-- Full completeness of the Virasoro coadjoint orbit classification (Appendix A.7): every smooth
$2\pi$-periodic Hill potential $L : \mathbb{R} \to \mathbb{R}$ lies in the Virasoro coadjoint orbit
of `orbitRep τ` for some `τ : OrbitType`. -/
theorem virasoro_orbit_classification_complete (L : ℝ → ℝ) (hcd : ContDiff ℝ ∞ L)
    (hper : Function.Periodic L (2 * Real.pi)) :
    ∃ τ : OrbitType, L ∈ coadjointOrbit (orbitRep τ) := by
  let Ψ := ODE.canonicalHillBasis L hcd
  rcases (sl2_conjugacy_classification (Ψ.monodromyMatrix (2 * Real.pi))).1 with
    hdeg | ⟨α, hα, hc⟩ | ⟨ℓ, hℓ, hc⟩ | hpar
  · have hn : 1 ≤ hillWindingNumber Ψ :=
      hillWindingNumber_pos_of_isDegenerateSL2 Ψ hper
        ((Matrix.SpecialLinearGroup.isDegenerateSL2_iff _).mpr hdeg)
    set n := hillWindingNumber Ψ
    refine ⟨.deg n hn, ?_⟩
    rw [orbitRep_deg]
    have hθ₁ (φ : ℝ) : hillAngleLift (degBasis n hn) φ = ((n : ℝ) / 2) * φ :=
      hillAngleLift_of_const_cos_sin (degBasis n hn) (by positivity)
        (degBasis_ψ₁ n hn) (degBasis_ψ₂ n hn) φ
    have hsurj₁ : Function.Surjective (hillAngleLift (degBasis n hn)) := fun y ↦
      ⟨2 * y / n, by rw [hθ₁]; field_simp [(by positivity : (n : ℝ) ≠ 0)]⟩
    have hT₂ := (hillAngleLift_add_period_of_fixed_pi_div_two Ψ hper 1
      (sl2AngleLift_one (Real.pi / 2)) hdeg).1
    simp only [sl2AngleLift_one] at hT₂
    exact mem_coadjointOrbit_of_hillAngleLift_period_eq (degBasis n hn) Ψ
      (fun x ↦ x + (n : ℝ) * Real.pi) hsurj₁ (fun φ ↦ by rw [hθ₁, hθ₁]; ring) hT₂
  · exact exists_orbit_elliptic Ψ hper hα hc
  · obtain ⟨S, hSm⟩ := exists_smul_monodromy_eq_or_neg Ψ hc
    let Φ := S • Ψ
    by_cases hw : hillWindingNumber Φ = 0
    · exact ⟨.hypStd ℓ hℓ, exists_orbit_hyperbolic_zero Φ hper hℓ hSm hw⟩
    · have hn : 1 ≤ hillWindingNumber Φ := Nat.pos_of_ne_zero hw
      set n := hillWindingNumber Φ
      refine ⟨.hypExotic ℓ n hn hℓ, ?_⟩
      rw [orbitRep_hypExotic]
      let Ψ₁ := smoothExoticHypBasis ℓ n hn hℓ
      have hm₁ : Ψ₁.monodromyMatrix (2 * Real.pi) = hyperbolicModel ℓ ∨
          Ψ₁.monodromyMatrix (2 * Real.pi) = -hyperbolicModel ℓ := by
        rw [monodromyMatrix_smoothExoticHypBasis]; exact neg_one_pow_sl2_eq_one_or_neg_one n _
      have hT₁ := (hillAngleLift_add_period_of_fixed_pi_div_two Ψ₁
        (periodic_smoothExoticHypPot ℓ hn hℓ) (hyperbolicModel ℓ)
        (sl2AngleLift_hyperbolicModel_pi_div_two ℓ) hm₁).1
      rw [hillWindingNumber_smoothExoticHypBasis] at hT₁
      have hT₂ := (hillAngleLift_add_period_of_fixed_pi_div_two Φ hper (hyperbolicModel ℓ)
        (sl2AngleLift_hyperbolicModel_pi_div_two ℓ) hSm).1
      have hsurj₁ := surjective_hillAngleLift_of_winding_pos Ψ₁
        (periodic_smoothExoticHypPot ℓ hn hℓ) (hyperbolicModel ℓ)
        (sl2AngleLift_hyperbolicModel_pi_div_two ℓ) hm₁
        (by rw [hillWindingNumber_smoothExoticHypBasis]; exact hn)
      exact mem_coadjointOrbit_of_hillAngleLift_period_eq Ψ₁ Φ
        (fun x ↦ sl2AngleLift (hyperbolicModel ℓ) x + (n : ℝ) * Real.pi) hsurj₁ hT₁ hT₂
  · have hpar' : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
        (IsConj (Ψ.monodromyMatrix (2 * Real.pi)) (parabolicLowerModel s) ∨
          IsConj (Ψ.monodromyMatrix (2 * Real.pi)) (-parabolicLowerModel s)) := by
      rcases hpar with h | h | h | h
      · exact ⟨1, Or.inl rfl, Or.inl h⟩
      · exact ⟨1, Or.inl rfl, Or.inr h⟩
      · exact ⟨-1, Or.inr rfl, Or.inl h⟩
      · exact ⟨-1, Or.inr rfl, Or.inr h⟩
    obtain ⟨s, hs, hcs⟩ := hpar'
    obtain ⟨S, hSm⟩ := exists_smul_monodromy_eq_or_neg Ψ hcs
    let Φ := S • Ψ
    by_cases hw : hillWindingNumber Φ = 0
    · exact ⟨.parStd, exists_orbit_parabolic_zero Φ hper hs hSm hw⟩
    · have hn : 1 ≤ hillWindingNumber Φ := Nat.pos_of_ne_zero hw
      set n := hillWindingNumber Φ
      refine ⟨.parExotic s n hn hs, ?_⟩
      let Ψ₁ := orbitBasis (.parExotic s n hn hs)
      have hmon₁ : Ψ₁.monodromyMatrix (2 * Real.pi) =
          (-1 : SL(2, ℝ)) ^ n * parabolicLowerModel s := by
        change (hillBasisCast (exoticParPotDeformed_one_eq s n)
          (exoticParBasis s 1 n hn _)).monodromyMatrix (2 * Real.pi) = _
        rw [monodromyMatrix_hillBasisCast, monodromyMatrix_exoticParBasis, mul_one]
      have hm₁ : Ψ₁.monodromyMatrix (2 * Real.pi) = parabolicLowerModel s ∨
          Ψ₁.monodromyMatrix (2 * Real.pi) = -parabolicLowerModel s := by
        rw [hmon₁]; exact neg_one_pow_sl2_eq_one_or_neg_one n _
      have hT₁ := (hillAngleLift_add_period_of_fixed_pi_div_two Ψ₁
        (periodic_orbitRep (.parExotic s n hn hs)) (parabolicLowerModel s)
        (sl2AngleLift_parabolicLowerModel_pi_div_two s) hm₁).1
      rw [hillWindingNumber_orbitBasis, orbitWindingNumber_parExotic] at hT₁
      have hT₂ := (hillAngleLift_add_period_of_fixed_pi_div_two Φ hper (parabolicLowerModel s)
        (sl2AngleLift_parabolicLowerModel_pi_div_two s) hSm).1
      have hsurj₁ := surjective_hillAngleLift_of_winding_pos Ψ₁
        (periodic_orbitRep (.parExotic s n hn hs)) (parabolicLowerModel s)
        (sl2AngleLift_parabolicLowerModel_pi_div_two s) hm₁
        (by rw [hillWindingNumber_orbitBasis, orbitWindingNumber_parExotic]; exact hn)
      exact mem_coadjointOrbit_of_hillAngleLift_period_eq Ψ₁ Φ
        (fun x ↦ sl2AngleLift (parabolicLowerModel s) x + (n : ℝ) * Real.pi) hsurj₁ hT₁ hT₂

private lemma isDegenerateSL2_orbitBasis_deg (n : ℕ) (hn : 1 ≤ n) :
    IsDegenerateSL2 ((orbitBasis (.deg n hn)).monodromyMatrix (2 * Real.pi)) := by
  change IsDegenerateSL2 ((degBasis n hn).monodromyMatrix (2 * Real.pi))
  rw [monodromyMatrix_degBasis, Matrix.SpecialLinearGroup.isDegenerateSL2_iff]
  simpa only [mul_one] using neg_one_pow_sl2_eq_one_or_neg_one n 1

private lemma isEllipticSL2_orbitBasis_ell (α : ℝ) (n₀ : ℕ) (hα : α ∈ Set.Ioo (0 : ℝ) 1) :
    IsEllipticSL2 ((orbitBasis (.ell α n₀ hα)).monodromyMatrix (2 * Real.pi)) := by
  have hc : 0 < α + n₀ := add_pos_of_pos_of_nonneg hα.1 (Nat.cast_nonneg n₀)
  change IsEllipticSL2 ((ellBasis α n₀ hc).monodromyMatrix (2 * Real.pi))
  rw [monodromyMatrix_ellBasis,
    Matrix.SpecialLinearGroup.isEllipticSL2_iff_exists_isConj_ellipticModel]
  refine ⟨α, hα, ?_⟩
  rcases neg_one_pow_sl2_eq_one_or_neg_one n₀ (ellipticModel α) with h | h <;> rw [h]
  exacts [Or.inl (IsConj.refl _), Or.inr (IsConj.refl _)]

private lemma isHyperbolicSL2_orbitBasis_hypStd (ℓ : ℝ) (hℓ : 0 < ℓ) :
    IsHyperbolicSL2 ((orbitBasis (.hypStd ℓ hℓ)).monodromyMatrix (2 * Real.pi)) := by
  change IsHyperbolicSL2 ((hypStdBasis ℓ hℓ).monodromyMatrix (2 * Real.pi))
  rw [monodromyMatrix_hypStdBasis,
    Matrix.SpecialLinearGroup.isHyperbolicSL2_iff_exists_isConj_hyperbolicModel]
  exact ⟨ℓ, hℓ, Or.inl (IsConj.refl _)⟩

private lemma isHyperbolicSL2_orbitBasis_hypExotic (ℓ : ℝ) (n : ℕ) (hn : 1 ≤ n) (hℓ : 0 < ℓ) :
    IsHyperbolicSL2 ((orbitBasis (.hypExotic ℓ n hn hℓ)).monodromyMatrix (2 * Real.pi)) := by
  change IsHyperbolicSL2 ((smoothExoticHypBasis ℓ n hn hℓ).monodromyMatrix (2 * Real.pi))
  rw [monodromyMatrix_smoothExoticHypBasis,
    Matrix.SpecialLinearGroup.isHyperbolicSL2_iff_exists_isConj_hyperbolicModel]
  refine ⟨ℓ, hℓ, ?_⟩
  rcases neg_one_pow_sl2_eq_one_or_neg_one n (hyperbolicModel ℓ) with h | h <;> rw [h]
  exacts [Or.inl (IsConj.refl _), Or.inr (IsConj.refl _)]

private lemma isParabolicSL2_orbitBasis_parStd :
    IsParabolicSL2 ((orbitBasis .parStd).monodromyMatrix (2 * Real.pi)) := by
  change IsParabolicSL2 (parStdBasis.monodromyMatrix (2 * Real.pi))
  rw [monodromyMatrix_parStdBasis,
    Matrix.SpecialLinearGroup.isParabolicSL2_iff_isConj_parabolicLowerModel]
  exact Or.inl (IsConj.refl _)

private lemma isParabolicSL2_orbitBasis_parExotic (s : ℝ) (n : ℕ) (hn : 1 ≤ n)
    (hs : s = 1 ∨ s = -1) :
    IsParabolicSL2 ((orbitBasis (.parExotic s n hn hs)).monodromyMatrix (2 * Real.pi)) := by
  change IsParabolicSL2 ((hillBasisCast (exoticParPotDeformed_one_eq s n)
    (exoticParBasis s 1 n hn _)).monodromyMatrix (2 * Real.pi))
  rw [monodromyMatrix_hillBasisCast, monodromyMatrix_exoticParBasis, mul_one,
    Matrix.SpecialLinearGroup.isParabolicSL2_iff_isConj_parabolicLowerModel]
  rcases hs with rfl | rfl <;>
    rcases neg_one_pow_sl2_eq_one_or_neg_one n (parabolicLowerModel _) with h | h <;> rw [h]
  · exact Or.inl (IsConj.refl _)
  · exact Or.inr (Or.inl (IsConj.refl _))
  · exact Or.inr (Or.inr (Or.inl (IsConj.refl _)))
  · exact Or.inr (Or.inr (Or.inr (IsConj.refl _)))

/-- Two canonical orbit representatives lie in the same Virasoro coadjoint orbit if and only if
their orbit parameters are identical. -/
theorem orbitRep_mem_coadjointOrbit_iff {τ₁ τ₂ : OrbitType} :
    orbitRep τ₂ ∈ coadjointOrbit (orbitRep τ₁) ↔ τ₁ = τ₂ := by
  refine ⟨fun horb ↦ ?_, fun h ↦ h ▸ mem_coadjointOrbit_self _⟩
  have hconj := isConj_monodromyMatrix_coadjointOrbit (periodic_orbitRep τ₁) horb
    (orbitBasis τ₁) (orbitBasis τ₂)
  have hconj_psl : IsConj ((orbitBasis τ₂).monodromyMatrix (2 * Real.pi) : PSL(2, ℝ))
      ((orbitBasis τ₁).monodromyMatrix (2 * Real.pi) : PSL(2, ℝ)) :=
    (QuotientGroup.mk' _).map_isConj hconj
  have hwind : orbitWindingNumber τ₂ = orbitWindingNumber τ₁ := by
    have h := hillWindingNumber_eq_of_mem_coadjointOrbit (periodic_orbitRep τ₁) horb
      (orbitBasis τ₁) (orbitBasis τ₂)
    rwa [hillWindingNumber_orbitBasis, hillWindingNumber_orbitBasis] at h
  cases τ₁ with
  | deg n₁ hn₁ =>
    have hd₁ := isDegenerateSL2_orbitBasis_deg n₁ hn₁
    have hd₂ := (Matrix.SpecialLinearGroup.isDegenerateSL2_iff_of_isConj hconj).mpr hd₁
    cases τ₂ with
    | deg n₂ hn₂ =>
      simp only [orbitWindingNumber_deg] at hwind; subst hwind; rfl
    | ell α n₀ hα => exact absurd (isEllipticSL2_orbitBasis_ell α n₀ hα) hd₂.not_isEllipticSL2
    | hypStd ℓ hℓ => exact absurd (isHyperbolicSL2_orbitBasis_hypStd ℓ hℓ) hd₂.not_isHyperbolicSL2
    | hypExotic ℓ n hn hℓ =>
        exact absurd (isHyperbolicSL2_orbitBasis_hypExotic ℓ n hn hℓ) hd₂.not_isHyperbolicSL2
    | parStd => exact absurd isParabolicSL2_orbitBasis_parStd hd₂.not_isParabolicSL2
    | parExotic s n hn hs =>
        exact absurd (isParabolicSL2_orbitBasis_parExotic s n hn hs) hd₂.not_isParabolicSL2
  | ell α₁ n₁ hα₁ =>
    have he₁ := isEllipticSL2_orbitBasis_ell α₁ n₁ hα₁
    have he₂ := (Matrix.SpecialLinearGroup.isEllipticSL2_iff_of_isConj hconj).mpr he₁
    cases τ₂ with
    | deg n hn => exact absurd he₂ (isDegenerateSL2_orbitBasis_deg n hn).not_isEllipticSL2
    | ell α₂ n₂ hα₂ =>
      simp only [orbitWindingNumber_ell] at hwind
      change IsConj ((ellBasis α₂ n₂ _).monodromyMatrix (2 * Real.pi) : PSL(2, ℝ))
        ((ellBasis α₁ n₁ _).monodromyMatrix (2 * Real.pi) : PSL(2, ℝ)) at hconj_psl
      rw [monodromyMatrix_ellBasis, monodromyMatrix_ellBasis, psl_neg_one_pow_mul,
        psl_neg_one_pow_mul] at hconj_psl
      have hαeq : α₂ = α₁ :=
        (Matrix.ProjectiveSpecialLinearGroup.isConj_ellipticModel_iff hα₂ hα₁).mp hconj_psl
      subst hαeq; subst hwind; rfl
    | hypStd ℓ hℓ => exact absurd (isHyperbolicSL2_orbitBasis_hypStd ℓ hℓ) he₂.not_isHyperbolicSL2
    | hypExotic ℓ n hn hℓ =>
        exact absurd (isHyperbolicSL2_orbitBasis_hypExotic ℓ n hn hℓ) he₂.not_isHyperbolicSL2
    | parStd => exact absurd isParabolicSL2_orbitBasis_parStd he₂.not_isParabolicSL2
    | parExotic s n hn hs =>
        exact absurd (isParabolicSL2_orbitBasis_parExotic s n hn hs) he₂.not_isParabolicSL2
  | hypStd ℓ₁ hℓ₁ =>
    have hh₁ := isHyperbolicSL2_orbitBasis_hypStd ℓ₁ hℓ₁
    have hh₂ := (Matrix.SpecialLinearGroup.isHyperbolicSL2_iff_of_isConj hconj).mpr hh₁
    cases τ₂ with
    | deg n hn => exact absurd hh₂ (isDegenerateSL2_orbitBasis_deg n hn).not_isHyperbolicSL2
    | ell α n₀ hα => exact absurd hh₂ (isEllipticSL2_orbitBasis_ell α n₀ hα).not_isHyperbolicSL2
    | hypStd ℓ₂ hℓ₂ =>
      change IsConj ((hypStdBasis ℓ₂ hℓ₂).monodromyMatrix (2 * Real.pi) : PSL(2, ℝ))
        ((hypStdBasis ℓ₁ hℓ₁).monodromyMatrix (2 * Real.pi) : PSL(2, ℝ)) at hconj_psl
      rw [monodromyMatrix_hypStdBasis, monodromyMatrix_hypStdBasis] at hconj_psl
      have hℓeq : ℓ₂ = ℓ₁ :=
        (Matrix.ProjectiveSpecialLinearGroup.isConj_hyperbolicModel_iff hℓ₂ hℓ₁).mp hconj_psl
      subst hℓeq; rfl
    | hypExotic ℓ₂ n₂ hn₂ hℓ₂ =>
      simp only [orbitWindingNumber_hypExotic, orbitWindingNumber_hypStd] at hwind; omega
    | parStd => exact absurd isParabolicSL2_orbitBasis_parStd hh₂.not_isParabolicSL2
    | parExotic s n hn hs =>
        exact absurd (isParabolicSL2_orbitBasis_parExotic s n hn hs) hh₂.not_isParabolicSL2
  | hypExotic ℓ₁ n₁ hn₁ hℓ₁ =>
    have hh₁ := isHyperbolicSL2_orbitBasis_hypExotic ℓ₁ n₁ hn₁ hℓ₁
    have hh₂ := (Matrix.SpecialLinearGroup.isHyperbolicSL2_iff_of_isConj hconj).mpr hh₁
    cases τ₂ with
    | deg n hn => exact absurd hh₂ (isDegenerateSL2_orbitBasis_deg n hn).not_isHyperbolicSL2
    | ell α n₀ hα => exact absurd hh₂ (isEllipticSL2_orbitBasis_ell α n₀ hα).not_isHyperbolicSL2
    | hypStd ℓ₂ hℓ₂ =>
      simp only [orbitWindingNumber_hypExotic, orbitWindingNumber_hypStd] at hwind; omega
    | hypExotic ℓ₂ n₂ hn₂ hℓ₂ =>
      simp only [orbitWindingNumber_hypExotic] at hwind
      change IsConj ((smoothExoticHypBasis ℓ₂ n₂ hn₂ hℓ₂).monodromyMatrix (2 * Real.pi) : PSL(2, ℝ))
        ((smoothExoticHypBasis ℓ₁ n₁ hn₁ hℓ₁).monodromyMatrix (2 * Real.pi) : PSL(2,
          ℝ)) at hconj_psl
      rw [psl_monodromyMatrix_smoothExoticHypBasis,
        psl_monodromyMatrix_smoothExoticHypBasis] at hconj_psl
      have hℓeq : ℓ₂ = ℓ₁ :=
        (Matrix.ProjectiveSpecialLinearGroup.isConj_hyperbolicModel_iff hℓ₂ hℓ₁).mp hconj_psl
      subst hℓeq; subst hwind; rfl
    | parStd => exact absurd isParabolicSL2_orbitBasis_parStd hh₂.not_isParabolicSL2
    | parExotic s n hn hs =>
        exact absurd (isParabolicSL2_orbitBasis_parExotic s n hn hs) hh₂.not_isParabolicSL2
  | parStd =>
    have hp₁ := isParabolicSL2_orbitBasis_parStd
    have hp₂ := (Matrix.SpecialLinearGroup.isParabolicSL2_iff_of_isConj hconj).mpr hp₁
    cases τ₂ with
    | deg n hn => exact absurd hp₂ (isDegenerateSL2_orbitBasis_deg n hn).not_isParabolicSL2
    | ell α n₀ hα => exact absurd hp₂ (isEllipticSL2_orbitBasis_ell α n₀ hα).not_isParabolicSL2
    | hypStd ℓ hℓ => exact absurd hp₂ (isHyperbolicSL2_orbitBasis_hypStd ℓ hℓ).not_isParabolicSL2
    | hypExotic ℓ n hn hℓ =>
        exact absurd hp₂ (isHyperbolicSL2_orbitBasis_hypExotic ℓ n hn hℓ).not_isParabolicSL2
    | parStd => rfl
    | parExotic s n hn hs =>
      simp only [orbitWindingNumber_parExotic, orbitWindingNumber_parStd] at hwind; omega
  | parExotic s₁ n₁ hn₁ hs₁ =>
    have hp₁ := isParabolicSL2_orbitBasis_parExotic s₁ n₁ hn₁ hs₁
    have hp₂ := (Matrix.SpecialLinearGroup.isParabolicSL2_iff_of_isConj hconj).mpr hp₁
    cases τ₂ with
    | deg n hn => exact absurd hp₂ (isDegenerateSL2_orbitBasis_deg n hn).not_isParabolicSL2
    | ell α n₀ hα => exact absurd hp₂ (isEllipticSL2_orbitBasis_ell α n₀ hα).not_isParabolicSL2
    | hypStd ℓ hℓ => exact absurd hp₂ (isHyperbolicSL2_orbitBasis_hypStd ℓ hℓ).not_isParabolicSL2
    | hypExotic ℓ n hn hℓ =>
        exact absurd hp₂ (isHyperbolicSL2_orbitBasis_hypExotic ℓ n hn hℓ).not_isParabolicSL2
    | parStd =>
      simp only [orbitWindingNumber_parExotic, orbitWindingNumber_parStd] at hwind; omega
    | parExotic s₂ n₂ hn₂ hs₂ =>
      simp only [orbitWindingNumber_parExotic] at hwind
      change IsConj ((hillBasisCast (exoticParPotDeformed_one_eq s₂ n₂)
        (exoticParBasis s₂ 1 n₂ hn₂ _)).monodromyMatrix (2 * Real.pi) : PSL(2, ℝ))
        ((hillBasisCast (exoticParPotDeformed_one_eq s₁ n₁)
          (exoticParBasis s₁ 1 n₁ hn₁ _)).monodromyMatrix (2 * Real.pi) : PSL(2, ℝ)) at hconj_psl
      rw [monodromyMatrix_hillBasisCast, monodromyMatrix_hillBasisCast,
        psl_monodromyMatrix_exoticParBasis, psl_monodromyMatrix_exoticParBasis, mul_one,
        mul_one] at hconj_psl
      rcases hs₁ with rfl | rfl <;> rcases hs₂ with rfl | rfl
      · subst hwind; rfl
      · exact absurd hconj_psl.symm
          Matrix.ProjectiveSpecialLinearGroup.not_isConj_parabolicLowerModel_one_neg_one
      · exact absurd hconj_psl
          Matrix.ProjectiveSpecialLinearGroup.not_isConj_parabolicLowerModel_one_neg_one
      · subst hwind; rfl

/-- Pairwise disjointness of the Virasoro coadjoint orbits indexed by `OrbitType`. -/
theorem virasoro_orbit_classification_disjoint {τ₁ τ₂ : OrbitType} :
    coadjointOrbit (orbitRep τ₁) = coadjointOrbit (orbitRep τ₂) ↔ τ₁ = τ₂ := by
  refine ⟨fun h ↦ orbitRep_mem_coadjointOrbit_iff.mp ?_, fun h ↦ h ▸ rfl⟩
  rw [h]
  exact mem_coadjointOrbit_self _

/-- Complete and unique classification of Virasoro coadjoint orbits: every smooth $2\pi$-periodic
Hill potential $L : \mathbb{R} \to \mathbb{R}$ belongs to `coadjointOrbit (orbitRep τ)` for a
unique parameter `τ : OrbitType`. -/
theorem virasoro_orbit_classification_existsUnique (L : ℝ → ℝ) (hcd : ContDiff ℝ ∞ L)
    (hper : Function.Periodic L (2 * Real.pi)) :
    ∃! τ : OrbitType, L ∈ coadjointOrbit (orbitRep τ) := by
  obtain ⟨τ, hτ⟩ := virasoro_orbit_classification_complete L hcd hper
  refine ⟨τ, hτ, fun τ' hτ' ↦ ?_⟩
  have heq : coadjointOrbit (orbitRep τ') = coadjointOrbit (orbitRep τ) := by
    rw [← coadjointOrbit_eq_of_mem hτ', coadjointOrbit_eq_of_mem hτ]
  exact virasoro_orbit_classification_disjoint.mp heq

end Papers.arxiv_2410_01302
