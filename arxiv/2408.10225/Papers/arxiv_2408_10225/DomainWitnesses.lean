module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Abderrahman Baza, Mohamed Rossafi, "On the stability of radical functional equation in modular
space", arXiv:2408.10225 (v1), https://arxiv.org/abs/2408.10225v1. Original paper copyright (c)
2024 Abderrahman Baza, Mohamed Rossafi, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.ModularSpace.Instances
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Papers.arxiv_2408_10225.Delta2Stability
public import Papers.arxiv_2408_10225.FixedPointStability

/-!
# Infinite-Dimensional Non-Norm and Non-$\Delta_2$ Modular Space Witnesses

This module constructs explicit infinite-dimensional witnesses inhabiting the full hypothesis
bundles of the stability theorems for the radical functional equation
$$\phi(x) + \phi(y) + \phi(z) = q\,\phi\!\left(\sqrt[s]{\frac{x^s + y^s + z^s}{q}}\right)$$
studied in Abderrahman Baza and Mohamed Rossafi, *On the stability of radical functional equation
in modular space* (`arXiv:2408.10225v1`), at $q = 1 / 2 \in (0, 1)$ and odd exponent $s = 3$:

1. **Infinite-dimensional non-norm $\Delta_2$ modular space (`lpTwoSeq`, `sqLpModular`)**:
   On $\ell^2(\mathbb{N}, \mathbb{R})$ with squared-norm modular $\rho_2(u) = \|u\|_2^2$
   (`FunctionModular.powerNormModular 2`), the modular space is infinite-dimensional
   (`linearIndependent_lpBasis`), convex, $\rho_2$-complete, satisfies global Fatou and $\Delta_2$
   with $\tau = 4 > 2$, and fails positive $1$-homogeneity (`not_posHomogeneous_sqLpModular`).
   * The odd mapping $\phi(x) = x^3 e_0 + x^5 e_1$ (`lpQuinticPerturbPhi`) satisfies the
     $(3, 1 / 2)$-radical bound with $p = 10 > 3 \log_2(4^2 / 2) = 9$ and $\theta = 361$, yielding
     unique approximant $A(x) = x^3 e_0$ (`lpQuinticUniqueRadical_eq`) with $A \ne 0$ and
     $\phi \ne A$.
   * The odd mapping $\phi_{\mathrm{sub}}(x) = x^3 e_0 + \sqrt[3]{x}\,e_1$ (`lpSubcubicPhi`) and
     exact defect gauge `lpSubcubicAlpha` satisfy dyadic contraction with $L = 2^{-7/9} \in (0, 1)$,
     the $2^{-n}$-scaled limit law, and the fixed-point error estimate against $x \mapsto x^3 e_0$.
2. **Infinite-dimensional non-$\Delta_2$ Nakano variable-exponent space
   (`FunctionModular.nakanoVarSeqModular`)**:
   On $\mathbb{N} \to \mathbb{R}$ with $\rho_{\mathrm{var}}(u) = \sum_{n=0}^\infty |u_n|^{n+1}$,
   which fails $\Delta_2$ for every $\tau \in \mathbb{R}$ and attains $\top$ on its modular space,
   $\phi_{\mathrm{var}}(x) = x^3 v_0 + \sqrt[3]{x}\,v_1$ (`nakanoSubcubicPhi`) satisfies all
   hypotheses of `existsUnique_radicalMapping_without_delta2`, yielding unique approximant
   $A_{\mathrm{var}}(x) = x^3 v_0$ (`nakanoUniqueRadical_eq`) with $A_{\mathrm{var}} \ne 0$ and
   $\phi_{\mathrm{var}} \ne A_{\mathrm{var}}$.

## Main declarations

* `RadicalFunctionalEquation.lpTwoSeq`, `RadicalFunctionalEquation.sqLpModular`,
  `RadicalFunctionalEquation.lpBasis`, `RadicalFunctionalEquation.lpBasisZero`,
  `RadicalFunctionalEquation.lpBasisOne`,
  `RadicalFunctionalEquation.not_posHomogeneous_sqLpModular`,
  `RadicalFunctionalEquation.linearIndependent_lpBasis`.
* `RadicalFunctionalEquation.lpCubicExact`, `RadicalFunctionalEquation.lpQuinticPerturbPhi`,
  `RadicalFunctionalEquation.lpQuinticUniqueRadical`,
  `RadicalFunctionalEquation.lpQuinticUniqueRadical_eq`,
  `RadicalFunctionalEquation.exists_nonNorm_delta2_rpow_witness`.
* `RadicalFunctionalEquation.subcubicDefect`, `RadicalFunctionalEquation.subcubicContraction`,
  `RadicalFunctionalEquation.lpSubcubicPhi`, `RadicalFunctionalEquation.lpSubcubicAlpha`,
  `RadicalFunctionalEquation.lpSubcubicAlpha_dyadic_contraction`,
  `RadicalFunctionalEquation.lpSubcubicAlpha_ray_contraction_le`,
  `RadicalFunctionalEquation.lpSubcubicAlpha_tendsto_div_two_pow`,
  `RadicalFunctionalEquation.sqLpModular_lpSubcubicPhi_sub_exact_le`.
* `RadicalFunctionalEquation.nakanoBasis`, `RadicalFunctionalEquation.nakanoBasisZero`,
  `RadicalFunctionalEquation.nakanoBasisOne`, `RadicalFunctionalEquation.nakanoCubicExact`,
  `RadicalFunctionalEquation.nakanoSubcubicPhi`, `RadicalFunctionalEquation.nakanoUniqueRadical`,
  `RadicalFunctionalEquation.nakanoUniqueRadical_eq`,
  `RadicalFunctionalEquation.exists_nonDelta2_nakano_witness`.

## Source correspondence

* Abstract (, lines 59--65) and Section 1 (, lines 75--103) of
  `arXiv:2408.10225v1` $\leftrightarrow$ `sqLpModular`, `FunctionModular.nakanoVarSeqModular`,
  `not_posHomogeneous_sqLpModular`, `linearIndependent_lpBasis`, `linearIndependent_nakanoBasis`.
* Section 2 (, --, lines 156--263) of
  `arXiv:2408.10225v1` $\leftrightarrow$ `lpQuinticPerturbPhi`, `lpQuinticUniqueRadical`,
  `exists_nonNorm_delta2_rpow_witness`.
* Section 3 (, --, lines 264--398) of
  `arXiv:2408.10225v1` $\leftrightarrow$ `nakanoSubcubicPhi`, `nakanoUniqueRadical`,
  `exists_nonDelta2_nakano_witness`.
* Section 4 (, lines 399--506) of `arXiv:2408.10225v1` $\leftrightarrow$
  `lpSubcubicPhi`, `lpSubcubicAlpha`, `subcubicContraction`,
  `lpSubcubicAlpha_dyadic_contraction`, `lpSubcubicAlpha_ray_contraction_le`,
  `lpSubcubicAlpha_tendsto_div_two_pow`, `sqLpModular_lpSubcubicPhi_sub_exact_le`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped ENNReal

namespace RadicalFunctionalEquation

section AlgebraicHelpers

private lemma linearIndependent_of_eval_single {M : Type*} [AddCommGroup M] [Module ℝ M]
    (v : ℕ → M) (eval : M →ₗ[ℝ] (ℕ → ℝ)) (heval : ∀ n : ℕ, eval (v n) = Pi.single n 1) :
    LinearIndependent ℝ v := by
  rw [linearIndependent_iff']
  intro s g hsum i hi
  have hi_eq := congr_fun (congrArg eval hsum) i
  rw [map_sum, map_zero, Finset.sum_apply, Pi.zero_apply] at hi_eq
  simpa only [map_smul, heval, Pi.smul_apply, smul_eq_mul, Pi.single_apply, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, hi, ↓reduceIte] using hi_eq

private lemma perturbed_cubic_odd {M : Type*} [AddCommGroup M] [Module ℝ M]
    (u₀ u₁ : M) {g : ℝ → ℝ} (hg : ∀ x : ℝ, g (-x) = -g x) (x : ℝ) :
    ((-x) ^ 3) • u₀ + g (-x) • u₁ = -((x ^ 3) • u₀ + g x • u₁) := by
  rw [show (-x) ^ 3 = -(x ^ 3) by ring, hg x, neg_smul, neg_smul, neg_add_rev]; abel

private lemma perturbed_cubic_defect {M : Type*} [AddCommGroup M] [Module ℝ M]
    (u₀ u₁ : M) (g : ℝ → ℝ) (x y z : ℝ) :
    ((x ^ 3) • u₀ + g x • u₁) + ((y ^ 3) • u₀ + g y • u₁) + ((z ^ 3) • u₀ + g z • u₁) -
      (1 / 2 : ℝ) •
        (((Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / (1 / 2 : ℝ))) ^ 3) • u₀ +
          g (Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / (1 / 2 : ℝ))) • u₁) =
      (g x + g y + g z -
        (1 / 2 : ℝ) * g (Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / (1 / 2 : ℝ)))) • u₁ := by
  have hs3 : Odd 3 := ⟨1, rfl⟩
  let r : ℝ := Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / (1 / 2 : ℝ))
  have hr3 : (1 / 2 : ℝ) * r ^ 3 = x ^ 3 + y ^ 3 + z ^ 3 := by
    dsimp only [r]; rw [Real.pow_oddRoot hs3]; ring
  change ((x ^ 3) • u₀ + g x • u₁) + ((y ^ 3) • u₀ + g y • u₁) + ((z ^ 3) • u₀ + g z • u₁) -
      (1 / 2 : ℝ) • ((r ^ 3) • u₀ + g r • u₁) = (g x + g y + g z - (1 / 2 : ℝ) * g r) • u₁
  rw [smul_add, smul_smul, smul_smul, hr3]; simp only [add_smul, sub_smul]; abel

private lemma quintic_defect_sq_le (x y z : ℝ) :
    (x ^ 5 + y ^ 5 + z ^ 5 -
      (1 / 2 : ℝ) * (Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / (1 / 2 : ℝ))) ^ 5) ^ 2 ≤
      361 * (|x| ^ (10 : ℝ) + |y| ^ (10 : ℝ) + |z| ^ (10 : ℝ)) := by
  have hs3 : Odd 3 := ⟨1, rfl⟩
  let r : ℝ := Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / (1 / 2 : ℝ))
  have hr3 : r ^ 3 = 2 * (x ^ 3 + y ^ 3 + z ^ 3) := by
    dsimp only [r]; rw [Real.pow_oddRoot hs3]; ring
  let M : ℝ := max |x| (max |y| |z|)
  have hxM : |x| ≤ M := le_max_left _ _
  have hyM : |y| ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hzM : |z| ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  have hM0 : 0 ≤ M := (abs_nonneg x).trans hxM
  have hr_le : |r| ≤ 2 * M := by
    have hpow3 : |r| ^ 3 ≤ (2 * M) ^ 3 := by
      rw [← abs_pow, hr3, abs_mul, abs_of_pos two_pos]
      have htri : |x ^ 3 + y ^ 3 + z ^ 3| ≤ 3 * M ^ 3 := calc
        |x ^ 3 + y ^ 3 + z ^ 3| ≤ |x ^ 3 + y ^ 3| + |z ^ 3| := abs_add_le _ _
        _ ≤ (|x ^ 3| + |y ^ 3|) + |z ^ 3| := by gcongr; exact abs_add_le _ _
        _ = |x| ^ 3 + |y| ^ 3 + |z| ^ 3 := by simp only [abs_pow]
        _ ≤ M ^ 3 + M ^ 3 + M ^ 3 := by gcongr
        _ = 3 * M ^ 3 := by ring
      nlinarith [pow_nonneg hM0 3]
    exact (pow_le_pow_iff_left₀ (abs_nonneg r) (by positivity) (by norm_num : 3 ≠ 0)).1 hpow3
  have hd_abs : |x ^ 5 + y ^ 5 + z ^ 5 - (1 / 2 : ℝ) * r ^ 5| ≤ 19 * M ^ 5 := by
    have hr5 : |r ^ 5| ≤ 32 * M ^ 5 := calc
      |r ^ 5| = |r| ^ 5 := abs_pow r 5
      _ ≤ (2 * M) ^ 5 := pow_le_pow_left₀ (abs_nonneg r) hr_le 5
      _ = 32 * M ^ 5 := by ring
    have hxyz5 : |x ^ 5 + y ^ 5 + z ^ 5| ≤ 3 * M ^ 5 := calc
      |x ^ 5 + y ^ 5 + z ^ 5| ≤ |x ^ 5 + y ^ 5| + |z ^ 5| := abs_add_le _ _
      _ ≤ (|x ^ 5| + |y ^ 5|) + |z ^ 5| := by gcongr; exact abs_add_le _ _
      _ = |x| ^ 5 + |y| ^ 5 + |z| ^ 5 := by simp only [abs_pow]
      _ ≤ M ^ 5 + M ^ 5 + M ^ 5 := by gcongr
      _ = 3 * M ^ 5 := by ring
    have hsub := abs_sub (x ^ 5 + y ^ 5 + z ^ 5) ((1 / 2 : ℝ) * r ^ 5)
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at hsub; linarith
  have hM10 : M ^ 10 ≤ |x| ^ 10 + |y| ^ 10 + |z| ^ 10 := by
    dsimp only [M]
    rcases max_choice |x| (max |y| |z|) with h | h
    · rw [h]; linarith [pow_nonneg (abs_nonneg y) 10, pow_nonneg (abs_nonneg z) 10]
    · rw [h]; rcases max_choice |y| |z| with h' | h'
      · rw [h']; linarith [pow_nonneg (abs_nonneg x) 10, pow_nonneg (abs_nonneg z) 10]
      · rw [h']; linarith [pow_nonneg (abs_nonneg x) 10, pow_nonneg (abs_nonneg y) 10]
  have hrpow10 : ∀ t : ℝ, |t| ^ (10 : ℝ) = |t| ^ 10 := fun t ↦ by norm_cast
  rw [hrpow10 x, hrpow10 y, hrpow10 z]
  calc
    (x ^ 5 + y ^ 5 + z ^ 5 - (1 / 2 : ℝ) * r ^ 5) ^ 2
      ≤ (19 * M ^ 5) ^ 2 := by rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hd_abs 2
    _ = 361 * M ^ 10 := by ring
    _ ≤ 361 * (|x| ^ 10 + |y| ^ 10 + |z| ^ 10) := by linarith

private lemma logb_two_four_sq_div_two : Real.logb 2 ((4 : ℝ) ^ 2 / 2) = 3 := by
  rw [show (4 : ℝ) ^ 2 / 2 = (2 : ℝ) ^ (3 : ℕ) by norm_num, ← Real.rpow_natCast,
    Real.logb_rpow zero_lt_two one_lt_two.ne']
  norm_num

end AlgebraicHelpers

/-! ### Infinite-Dimensional Non-Norm $\Delta_2$ Space (`lpTwoSeq`, `sqLpModular`) -/

section SqLpSpace

/-- The real Hilbert sequence space $\ell^2(\mathbb{N}, \mathbb{R})$ realized via `lp`. -/
abbrev lpTwoSeq : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- The squared-norm convex function modular $\rho_2(u) = \mathrm{ofReal}(\|u\|_2^2)$ on
`lpTwoSeq`. -/
noncomputable abbrev sqLpModular : FunctionModular ℝ lpTwoSeq :=
  FunctionModular.powerNormModular (𝕜 := ℝ) (E := lpTwoSeq) 2 one_le_two

/-- Standard unit coordinate vector $e_n$ bundled in `sqLpModular.space`. -/
noncomputable def lpBasis (n : ℕ) : sqLpModular.space :=
  ⟨lp.single 2 n (1 : ℝ),
    FunctionModular.space_powerNormModular (𝕜 := ℝ) (E := lpTwoSeq) one_le_two ▸ Submodule.mem_top⟩

/-- Definitional unfolding of `lpBasis`. -/
theorem lpBasis_def (n : ℕ) :
    lpBasis n =
      ⟨lp.single 2 n (1 : ℝ),
        FunctionModular.space_powerNormModular (𝕜 := ℝ) (E := lpTwoSeq) one_le_two ▸
          Submodule.mem_top⟩ := rfl

@[simp, grind =]
theorem coe_lpBasis (n : ℕ) : (lpBasis n : lpTwoSeq) = lp.single 2 n (1 : ℝ) := rfl

/-- First standard unit vector $e_0$ in `sqLpModular.space`. -/
noncomputable abbrev lpBasisZero : sqLpModular.space := lpBasis 0

/-- Second standard unit vector $e_1$ in `sqLpModular.space`. -/
noncomputable abbrev lpBasisOne : sqLpModular.space := lpBasis 1

/-- Every coordinate basis vector `lpBasis n` is nonzero in `sqLpModular.space`. -/
theorem lpBasis_ne_zero (n : ℕ) : lpBasis n ≠ 0 := fun h ↦ by
  have hn : (lpBasis n : lpTwoSeq) n = (0 : lpTwoSeq) n :=
    congrArg (fun u : lpTwoSeq ↦ u n) (congrArg Subtype.val h)
  simp only [coe_lpBasis, lp.single_apply, Pi.single_eq_same, lp.coeFn_zero, Pi.zero_apply,
    one_ne_zero] at hn

private instance instNontrivialLpTwoSeq : Nontrivial lpTwoSeq :=
  ⟨⟨lp.single 2 0 (1 : ℝ), 0, fun h ↦ lpBasis_ne_zero 0 (Subtype.ext h)⟩⟩

/-- `sqLpModular` is a complete modular space on `sqLpModular.space`. -/
theorem isCompleteSpace_sqLpModular : sqLpModular.IsCompleteSpace :=
  FunctionModular.isCompleteSpace_powerNormModular one_le_two

/-- `sqLpModular` satisfies the global Fatou property on `lpTwoSeq`. -/
theorem hasGlobalFatou_sqLpModular : sqLpModular.HasGlobalFatou :=
  FunctionModular.hasGlobalFatou_powerNormModular one_le_two

/-- `sqLpModular` satisfies the $\Delta_2$-condition with optimal constant $\tau = 4$. -/
theorem hasDelta2_sqLpModular : sqLpModular.HasDelta2 4 := by
  simpa only [show (2 : ℝ) ^ (2 : ℝ) = 4 by norm_num] using
    FunctionModular.hasDelta2_powerNormModular (𝕜 := ℝ) (E := lpTwoSeq) (p := 2) one_le_two

/-- `sqLpModular` fails positive $1$-homogeneity on `lpTwoSeq`, confirming that `sqLpModular` is
a genuine non-norm function modular. -/
theorem not_posHomogeneous_sqLpModular :
    ∃ (r : ℝ) (u : lpTwoSeq), 0 < r ∧ sqLpModular (r • u) ≠ ENNReal.ofReal r * sqLpModular u := by
  simpa using FunctionModular.not_posHomogeneous_powerNormModular (𝕜 := ℝ) (E := lpTwoSeq)
    (p := 2) one_lt_two

/-- The countable family `lpBasis : ℕ → sqLpModular.space` is $\mathbb{R}$-linearly independent,
certifying that `sqLpModular.space` is infinite-dimensional over $\mathbb{R}$. -/
theorem linearIndependent_lpBasis : LinearIndependent ℝ lpBasis :=
  linearIndependent_of_eval_single lpBasis
    { toFun := fun u ↦ (u.1 : ℕ → ℝ), map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    fun _ ↦ rfl

private lemma norm_smul_lpBasisOne (c : ℝ) :
    ‖((c • lpBasisOne : sqLpModular.space) : lpTwoSeq)‖ = |c| := by
  have hsingle : ((c • lpBasisOne : sqLpModular.space) : lpTwoSeq) = lp.single 2 1 c := by
    rw [Submodule.coe_smul_of_tower, coe_lpBasis, ← lp.single_smul, smul_eq_mul, mul_one]
  rw [hsingle, lp.norm_single (by norm_num : (0 : ℝ≥0∞) < 2), Real.norm_eq_abs]

private lemma sqLpModular_smul_lpBasisOne (c : ℝ) :
    sqLpModular ((c • lpBasisOne : sqLpModular.space) : lpTwoSeq) = ENNReal.ofReal (c ^ 2) := by
  rw [FunctionModular.powerNormModular_apply, norm_smul_lpBasisOne, Real.rpow_two, sq_abs]

/-! ### Quintic-Perturbed Witness for $\Delta_2$ Stability ($s = 3$, $q = 1 / 2$, $p = 10 > 9$) -/

/-- Exact $(3, 1 / 2)$-radical mapping $x \mapsto x^3 e_0$ into `sqLpModular.space`. -/
noncomputable abbrev lpCubicExact (x : ℝ) : sqLpModular.space := (x ^ 3) • lpBasisZero

/-- `lpCubicExact` satisfies `IsRadicalMapping 3 (1 / 2)`. -/
theorem isRadicalMapping_lpCubicExact : IsRadicalMapping 3 (1 / 2 : ℝ) lpCubicExact :=
  isRadicalMapping_pow_smul ⟨1, rfl⟩ (by norm_num) lpBasisZero

/-- `lpCubicExact` is a nonzero mapping. -/
theorem lpCubicExact_ne_zero : lpCubicExact ≠ 0 := pow_smul_ne_zero 3 (lpBasis_ne_zero 0)

/-- Odd quintic-perturbed mapping $\phi(x) = x^3 e_0 + x^5 e_1$ into `sqLpModular.space`. -/
noncomputable def lpQuinticPerturbPhi (x : ℝ) : sqLpModular.space :=
  (x ^ 3) • lpBasisZero + (x ^ 5) • lpBasisOne

/-- Definitional unfolding of `lpQuinticPerturbPhi`. -/
theorem lpQuinticPerturbPhi_def (x : ℝ) :
    lpQuinticPerturbPhi x = (x ^ 3) • lpBasisZero + (x ^ 5) • lpBasisOne := rfl

@[simp, grind =]
theorem coe_lpQuinticPerturbPhi (x : ℝ) :
    (lpQuinticPerturbPhi x : lpTwoSeq) =
      (x ^ 3) • lp.single 2 0 (1 : ℝ) + (x ^ 5) • lp.single 2 1 (1 : ℝ) := rfl

/-- `lpQuinticPerturbPhi` is an odd mapping on $\mathbb{R}$. -/
theorem lpQuinticPerturbPhi_odd (x : ℝ) : lpQuinticPerturbPhi (-x) = -lpQuinticPerturbPhi x :=
  perturbed_cubic_odd lpBasisZero lpBasisOne (g := fun t : ℝ ↦ t ^ 5) (fun t ↦ by ring) x

/-- `lpQuinticPerturbPhi` is distinct from its exact cubic radical part `lpCubicExact`. -/
theorem lpQuinticPerturbPhi_ne_lpCubicExact : lpQuinticPerturbPhi ≠ lpCubicExact := fun h ↦ by
  have h1 := congrArg (fun u : lpTwoSeq ↦ u 1) (congrArg Subtype.val (congr_fun h 1))
  simp only [coe_lpQuinticPerturbPhi, Submodule.coe_smul_of_tower, coe_lpBasis, one_pow, one_smul,
    lp.coeFn_add, Pi.add_apply, lp.single_apply, Pi.single_eq_of_ne one_ne_zero, Pi.single_eq_same,
    zero_add, one_ne_zero] at h1

/-- `lpQuinticPerturbPhi` satisfies the real-power $(3, 1 / 2)$-radical modular inequality on
`sqLpModular` with $\theta = 361$ and $p = 10 > 3 \log_2(4^2 / 2) = 9$. -/
theorem lpQuinticPerturbPhi_approx_rpow (x y z : ℝ) :
    sqLpModular ((lpQuinticPerturbPhi x + lpQuinticPerturbPhi y + lpQuinticPerturbPhi z -
      (1 / 2 : ℝ) • lpQuinticPerturbPhi
        (Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / (1 / 2 : ℝ))) : sqLpModular.space) : lpTwoSeq) ≤
      ENNReal.ofReal (361 * (|x| ^ (10 : ℝ) + |y| ^ (10 : ℝ) + |z| ^ (10 : ℝ))) := by
  have hdef : lpQuinticPerturbPhi x + lpQuinticPerturbPhi y + lpQuinticPerturbPhi z -
      (1 / 2 : ℝ) • lpQuinticPerturbPhi
        (Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / (1 / 2 : ℝ))) =
      (x ^ 5 + y ^ 5 + z ^ 5 -
        (1 / 2 : ℝ) * (Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / (1 / 2 : ℝ))) ^ 5) • lpBasisOne :=
    perturbed_cubic_defect lpBasisZero lpBasisOne (fun t : ℝ ↦ t ^ 5) x y z
  rw [hdef, sqLpModular_smul_lpBasisOne]
  exact ENNReal.ofReal_le_ofReal (quintic_defect_sq_le x y z)

private lemma lpQuinticPerturbPhi_threshold : (3 : ℝ) * Real.logb 2 ((4 : ℝ) ^ 2 / 2) < 10 := by
  rw [logb_two_four_sq_div_two]; norm_num

/-- Existence and uniqueness of a $(3, 1 / 2)$-radical approximant for `lpQuinticPerturbPhi` on
`sqLpModular.space` via `existsUnique_radicalMapping_rpow_of_hasDelta2`. -/
theorem existsUnique_lpQuintic_rpow :
    ∃! A : ℝ → sqLpModular.space, IsRadicalMapping 3 (1 / 2 : ℝ) A ∧
      ∀ x : ℝ, sqLpModular ((lpQuinticPerturbPhi x - A x : sqLpModular.space) : lpTwoSeq) ≤
        ENNReal.ofReal (361 * (2 + (2 : ℝ) ^ ((10 : ℝ) / (3 : ℝ))) * (4 : ℝ) ^ 2 /
          (2 * ((2 : ℝ) ^ ((10 : ℝ) / (3 : ℝ) + 1) - (4 : ℝ) ^ 2)) * |x| ^ (10 : ℝ)) :=
  existsUnique_radicalMapping_rpow_of_hasDelta2 sqLpModular isCompleteSpace_sqLpModular
    hasDelta2_sqLpModular ⟨1, rfl⟩ (by norm_num) (by norm_num) lpQuinticPerturbPhi_odd
    (by norm_num) lpQuinticPerturbPhi_threshold lpQuinticPerturbPhi_approx_rpow

/-- The unique $(3, 1 / 2)$-radical mapping approximating `lpQuinticPerturbPhi` on
`sqLpModular.space`. -/
noncomputable def lpQuinticUniqueRadical : ℝ → sqLpModular.space :=
  existsUnique_lpQuintic_rpow.exists.choose

/-- Definitional unfolding of `lpQuinticUniqueRadical`. -/
theorem lpQuinticUniqueRadical_def :
    lpQuinticUniqueRadical = existsUnique_lpQuintic_rpow.exists.choose := rfl

/-- `lpQuinticUniqueRadical` is a $(3, 1 / 2)$-radical mapping satisfying the real-power modular
stability bound against `lpQuinticPerturbPhi`. -/
theorem lpQuinticUniqueRadical_spec :
    IsRadicalMapping 3 (1 / 2 : ℝ) lpQuinticUniqueRadical ∧
      ∀ x : ℝ, sqLpModular
        ((lpQuinticPerturbPhi x - lpQuinticUniqueRadical x : sqLpModular.space) : lpTwoSeq) ≤
        ENNReal.ofReal (361 * (2 + (2 : ℝ) ^ ((10 : ℝ) / (3 : ℝ))) * (4 : ℝ) ^ 2 /
          (2 * ((2 : ℝ) ^ ((10 : ℝ) / (3 : ℝ) + 1) - (4 : ℝ) ^ 2)) * |x| ^ (10 : ℝ)) :=
  existsUnique_lpQuintic_rpow.exists.choose_spec

/-- Uniqueness characterization of `lpQuinticUniqueRadical`. -/
theorem lpQuinticUniqueRadical_eq_of_bound {A : ℝ → sqLpModular.space}
    (hA_rad : IsRadicalMapping 3 (1 / 2 : ℝ) A)
    (hA_bd : ∀ x : ℝ, sqLpModular ((lpQuinticPerturbPhi x - A x : sqLpModular.space) : lpTwoSeq) ≤
      ENNReal.ofReal (361 * (2 + (2 : ℝ) ^ ((10 : ℝ) / (3 : ℝ))) * (4 : ℝ) ^ 2 /
        (2 * ((2 : ℝ) ^ ((10 : ℝ) / (3 : ℝ) + 1) - (4 : ℝ) ^ 2)) * |x| ^ (10 : ℝ))) :
    A = lpQuinticUniqueRadical :=
  existsUnique_lpQuintic_rpow.unique ⟨hA_rad, hA_bd⟩ lpQuinticUniqueRadical_spec

/-- Identification of the unique $(3, 1 / 2)$-radical approximant on `sqLpModular`:
`lpQuinticUniqueRadical = lpCubicExact`. -/
@[simp, grind =]
theorem lpQuinticUniqueRadical_eq : lpQuinticUniqueRadical = lpCubicExact := by
  symm
  refine lpQuinticUniqueRadical_eq_of_bound isRadicalMapping_lpCubicExact fun x ↦ ?_
  have hsub : lpQuinticPerturbPhi x - lpCubicExact x = (x ^ 5) • lpBasisOne := by
    rw [lpQuinticPerturbPhi_def, add_sub_cancel_left]
  rw [hsub, sqLpModular_smul_lpBasisOne]
  apply ENNReal.ofReal_le_ofReal
  have hx10 : (x ^ 5) ^ 2 = |x| ^ (10 : ℝ) := by
    rw [show |x| ^ (10 : ℝ) = |x| ^ 10 by norm_cast, ← sq_abs, abs_pow, ← pow_mul]
  let r : ℝ := (2 : ℝ) ^ ((10 : ℝ) / (3 : ℝ))
  have hr_gt_eight : 8 < r := by
    simpa only [r, show (2 : ℝ) ^ (3 : ℝ) = 8 by norm_num] using
      Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by norm_num : (3 : ℝ) < 10 / 3)
  have h2r : (2 : ℝ) ^ ((10 : ℝ) / (3 : ℝ) + 1) = 2 * r := by
    rw [Real.rpow_add zero_lt_two, Real.rpow_one]; ring
  have hone_le : 1 ≤ 361 * (2 + r) * (4 : ℝ) ^ 2 / (2 * (2 * r - (4 : ℝ) ^ 2)) := by
    rw [one_le_div (by linarith)]; linarith
  rw [hx10, h2r]
  exact le_mul_of_one_le_left (by positivity) hone_le

/-- Joint non-vacuity of `existsUnique_radicalMapping_rpow_of_hasDelta2` on the infinite-
dimensional non-norm $\Delta_2$ modular space `(lpTwoSeq, sqLpModular)` at $\tau = 4$, $s = 3$,
$q = 1 / 2 \in (0, 1)$, $\theta = 361$, and $p = 10 > 9$. -/
theorem exists_nonNorm_delta2_rpow_witness :
    sqLpModular.IsConvex ∧ sqLpModular.IsCompleteSpace ∧ sqLpModular.HasGlobalFatou ∧
      sqLpModular.HasDelta2 4 ∧
      (∃ (r : ℝ) (u : lpTwoSeq),
        0 < r ∧ sqLpModular (r • u) ≠ ENNReal.ofReal r * sqLpModular u) ∧
      LinearIndependent ℝ lpBasis ∧ 0 < |(1 / 2 : ℝ)| ∧ |(1 / 2 : ℝ)| < 1 ∧
      (3 : ℝ) * Real.logb 2 ((4 : ℝ) ^ 2 / 2) < 10 ∧
      (∀ x : ℝ, lpQuinticPerturbPhi (-x) = -lpQuinticPerturbPhi x) ∧
      IsRadicalMapping 3 (1 / 2 : ℝ) lpQuinticUniqueRadical ∧
      lpQuinticUniqueRadical = lpCubicExact ∧
      lpQuinticUniqueRadical ≠ 0 ∧ lpQuinticPerturbPhi ≠ lpQuinticUniqueRadical :=
  ⟨inferInstance, isCompleteSpace_sqLpModular, hasGlobalFatou_sqLpModular, hasDelta2_sqLpModular,
    not_posHomogeneous_sqLpModular, linearIndependent_lpBasis, by norm_num, by norm_num,
    lpQuinticPerturbPhi_threshold, lpQuinticPerturbPhi_odd, lpQuinticUniqueRadical_spec.1,
    lpQuinticUniqueRadical_eq, lpQuinticUniqueRadical_eq ▸ lpCubicExact_ne_zero,
    lpQuinticUniqueRadical_eq ▸ lpQuinticPerturbPhi_ne_lpCubicExact⟩

/-! ### Subcubic Contraction Witness on `(lpTwoSeq, sqLpModular)` ($L = 2^{-7/9} \in (0, 1)$) -/

/-- Scalar $(3, 1 / 2)$-radical defect of the real cube root $x \mapsto \sqrt[3]{x}$. -/
noncomputable def subcubicDefect (x y z : ℝ) : ℝ :=
  Real.oddRoot 3 x + Real.oddRoot 3 y + Real.oddRoot 3 z -
    (1 / 2 : ℝ) * Real.oddRoot 3 (Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / (1 / 2 : ℝ)))

/-- Definitional unfolding of `subcubicDefect`. -/
theorem subcubicDefect_def (x y z : ℝ) :
    subcubicDefect x y z =
      Real.oddRoot 3 x + Real.oddRoot 3 y + Real.oddRoot 3 z -
        (1 / 2 : ℝ) *
          Real.oddRoot 3 (Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / (1 / 2 : ℝ))) := rfl

/-- Multiplicative scaling of `subcubicDefect` by $\sqrt[3]{c}$ for every $c \in \mathbb{R}$. -/
theorem subcubicDefect_mul (c x y z : ℝ) :
    subcubicDefect (c * x) (c * y) (c * z) = Real.oddRoot 3 c * subcubicDefect x y z := by
  have hs3 : Odd 3 := ⟨1, rfl⟩
  simp only [subcubicDefect_def, Real.oddRoot_mul_pow_add_div hs3, Real.oddRoot_mul hs3]; ring

/-- Evaluation of `subcubicDefect` on the dyadic cancellation ray $(x, x, -2^{1/3} x)$. -/
theorem subcubicDefect_ray (x : ℝ) :
    subcubicDefect x x (-(2 : ℝ) ^ ((3 : ℝ)⁻¹) * x) =
      (2 - (2 : ℝ) ^ ((1 : ℝ) / 9)) * Real.oddRoot 3 x := by
  have hs3 : Odd 3 := ⟨1, rfl⟩
  have hcancel :
      Real.oddRoot 3 ((x ^ 3 + x ^ 3 + (-(2 : ℝ) ^ ((3 : ℝ)⁻¹) * x) ^ 3) / (1 / 2 : ℝ)) = 0 := by
    simpa using Real.oddRoot_two_rpow_inv_cancel hs3 x (1 / 2 : ℝ)
  have hroot_two : Real.oddRoot 3 ((2 : ℝ) ^ ((3 : ℝ)⁻¹)) = (2 : ℝ) ^ ((1 : ℝ) / 9) := by
    rw [Real.oddRoot_of_nonneg (by positivity), ← Real.rpow_mul zero_le_two]; norm_num
  rw [subcubicDefect_def, hcancel, Real.oddRoot_zero (by decide : 3 ≠ 0), mul_zero, sub_zero,
    neg_mul, Real.oddRoot_neg (by decide : 3 ≠ 0), Real.oddRoot_mul hs3, hroot_two]
  ring

/-- Contraction constant $L = 2^{-7/9} \in (0, 1)$ for `lpSubcubicAlpha`. -/
noncomputable def subcubicContraction : ℝ := (2 : ℝ) ^ (-(7 : ℝ) / 9)

/-- Definitional unfolding of `subcubicContraction`. -/
theorem subcubicContraction_def : subcubicContraction = (2 : ℝ) ^ (-(7 : ℝ) / 9) := rfl

/-- `subcubicContraction` is strictly positive. -/
theorem subcubicContraction_pos : 0 < subcubicContraction := by
  rw [subcubicContraction_def]; positivity

/-- `subcubicContraction` is strictly less than $1$. -/
theorem subcubicContraction_lt_one : subcubicContraction < 1 := by
  rw [subcubicContraction_def]; exact Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by norm_num)

/-- `subcubicContraction` lies in the open unit interval $(0, 1)$. -/
theorem subcubicContraction_mem_Ioo : subcubicContraction ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨subcubicContraction_pos, subcubicContraction_lt_one⟩

/-- Algebraic identity $2 L = 2^{2/9}$ for `subcubicContraction`. -/
theorem two_mul_subcubicContraction : 2 * subcubicContraction = (2 : ℝ) ^ ((2 : ℝ) / 9) := by
  rw [subcubicContraction_def,
    show (2 : ℝ) * (2 : ℝ) ^ (-(7 : ℝ) / 9) =
      (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(7 : ℝ) / 9) by simp,
    ← Real.rpow_add zero_lt_two]
  norm_num

/-- Odd subcubic-perturbed mapping $\phi_{\mathrm{sub}}(x) = x^3 e_0 + \sqrt[3]{x}\,e_1$ into
`sqLpModular.space`. -/
noncomputable def lpSubcubicPhi (x : ℝ) : sqLpModular.space :=
  (x ^ 3) • lpBasisZero + (Real.oddRoot 3 x) • lpBasisOne

/-- Definitional unfolding of `lpSubcubicPhi`. -/
theorem lpSubcubicPhi_def (x : ℝ) :
    lpSubcubicPhi x = (x ^ 3) • lpBasisZero + (Real.oddRoot 3 x) • lpBasisOne := rfl

@[simp, grind =]
theorem coe_lpSubcubicPhi (x : ℝ) :
    (lpSubcubicPhi x : lpTwoSeq) =
      (x ^ 3) • lp.single 2 0 (1 : ℝ) + (Real.oddRoot 3 x) • lp.single 2 1 (1 : ℝ) := rfl

/-- `lpSubcubicPhi` is an odd mapping on $\mathbb{R}$. -/
theorem lpSubcubicPhi_odd (x : ℝ) : lpSubcubicPhi (-x) = -lpSubcubicPhi x :=
  perturbed_cubic_odd lpBasisZero lpBasisOne (Real.oddRoot_neg (by decide : 3 ≠ 0)) x

/-- `lpSubcubicPhi` maps $0$ to $0$. -/
@[simp, grind =]
theorem lpSubcubicPhi_zero : lpSubcubicPhi 0 = 0 := by
  simp [lpSubcubicPhi_def, Real.oddRoot_zero (by decide : 3 ≠ 0)]

/-- At $x = 1$, `lpSubcubicPhi 1` differs from `lpBasisZero`. -/
theorem lpSubcubicPhi_one_ne_lpBasisZero : lpSubcubicPhi 1 ≠ lpBasisZero := fun h ↦ by
  have h1 := congrArg (fun u : lpTwoSeq ↦ u 1) (congrArg Subtype.val h)
  simp only [coe_lpSubcubicPhi, coe_lpBasis, one_pow, Real.oddRoot_one, one_smul, lp.coeFn_add,
    Pi.add_apply, lp.single_apply, Pi.single_eq_of_ne one_ne_zero, Pi.single_eq_same,
    zero_add, one_ne_zero] at h1

/-- `lpSubcubicPhi` is distinct from its exact cubic radical part `lpCubicExact`. -/
theorem lpSubcubicPhi_ne_lpCubicExact : lpSubcubicPhi ≠ lpCubicExact := fun h ↦
  lpSubcubicPhi_one_ne_lpBasisZero (by simpa [lpCubicExact] using congr_fun h 1)

/-- Exact squared-norm $(3, 1 / 2)$-radical defect gauge of `lpSubcubicPhi` on `lpTwoSeq`. -/
noncomputable def lpSubcubicAlpha (x y z : ℝ) : ℝ :=
  ‖((lpSubcubicPhi x + lpSubcubicPhi y + lpSubcubicPhi z -
    (1 / 2 : ℝ) • lpSubcubicPhi (Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / (1 / 2 : ℝ))) :
      sqLpModular.space) : lpTwoSeq)‖ ^ (2 : ℝ)

/-- Definitional unfolding of `lpSubcubicAlpha`. -/
theorem lpSubcubicAlpha_def (x y z : ℝ) :
    lpSubcubicAlpha x y z =
      ‖((lpSubcubicPhi x + lpSubcubicPhi y + lpSubcubicPhi z -
        (1 / 2 : ℝ) • lpSubcubicPhi (Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / (1 / 2 : ℝ))) :
          sqLpModular.space) : lpTwoSeq)‖ ^ (2 : ℝ) := rfl

/-- `lpSubcubicAlpha` equals `(subcubicDefect x y z) ^ 2` for all $x, y, z \in \mathbb{R}$. -/
@[simp, grind =]
theorem lpSubcubicAlpha_eq_sq (x y z : ℝ) :
    lpSubcubicAlpha x y z = (subcubicDefect x y z) ^ 2 := by
  have hdef : lpSubcubicPhi x + lpSubcubicPhi y + lpSubcubicPhi z -
      (1 / 2 : ℝ) • lpSubcubicPhi (Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / (1 / 2 : ℝ))) =
      subcubicDefect x y z • lpBasisOne :=
    perturbed_cubic_defect lpBasisZero lpBasisOne (Real.oddRoot 3) x y z
  rw [lpSubcubicAlpha_def, hdef, norm_smul_lpBasisOne, Real.rpow_two, sq_abs]

/-- `lpSubcubicAlpha` takes nonnegative real values everywhere. -/
theorem lpSubcubicAlpha_nonneg (x y z : ℝ) : 0 ≤ lpSubcubicAlpha x y z := by
  rw [lpSubcubicAlpha_eq_sq]; positivity

/-- `lpSubcubicPhi` satisfies the approximate $(3, 1 / 2)$-radical inequality on `sqLpModular`
with gauge `lpSubcubicAlpha`. -/
theorem lpSubcubicPhi_approx_sqLpModular (x y z : ℝ) :
    sqLpModular ((lpSubcubicPhi x + lpSubcubicPhi y + lpSubcubicPhi z -
      (1 / 2 : ℝ) • lpSubcubicPhi (Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / (1 / 2 : ℝ))) :
        sqLpModular.space) : lpTwoSeq) ≤ ENNReal.ofReal (lpSubcubicAlpha x y z) := le_rfl

/-- Multiplicative scaling of `lpSubcubicAlpha` by $(\sqrt[3]{c})^2$ for every $c \in \mathbb{R}$.
-/
theorem lpSubcubicAlpha_mul (c x y z : ℝ) :
    lpSubcubicAlpha (c * x) (c * y) (c * z) = (Real.oddRoot 3 c) ^ 2 * lpSubcubicAlpha x y z := by
  rw [lpSubcubicAlpha_eq_sq, lpSubcubicAlpha_eq_sq, subcubicDefect_mul, mul_pow]

/-- Single-step dyadic scaling of `lpSubcubicAlpha` by $2^{2/9}$ under $2^{1/3}$. -/
theorem lpSubcubicAlpha_dyadic (x y z : ℝ) :
    lpSubcubicAlpha ((2 : ℝ) ^ ((1 : ℝ) / 3) * x) ((2 : ℝ) ^ ((1 : ℝ) / 3) * y)
        ((2 : ℝ) ^ ((1 : ℝ) / 3) * z) =
      (2 : ℝ) ^ ((2 : ℝ) / 9) * lpSubcubicAlpha x y z := by
  rw [lpSubcubicAlpha_mul, Real.oddRoot_of_nonneg (by positivity), ← Real.rpow_mul zero_le_two,
    ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  norm_num

/-- Contraction-form dyadic scaling of `lpSubcubicAlpha` with factor $2 L$ for
$L = \mathrm{subcubicContraction} = 2^{-7/9} \in (0, 1)$. -/
theorem lpSubcubicAlpha_dyadic_contraction (x y z : ℝ) :
    lpSubcubicAlpha ((2 : ℝ) ^ ((1 : ℝ) / 3) * x) ((2 : ℝ) ^ ((1 : ℝ) / 3) * y)
        ((2 : ℝ) ^ ((1 : ℝ) / 3) * z) =
      2 * subcubicContraction * lpSubcubicAlpha x y z := by
  rw [lpSubcubicAlpha_dyadic, two_mul_subcubicContraction]

/-- Contraction inequality for `lpSubcubicAlpha` along the dyadic cancellation ray
$(x, x, -2^{1/3} x)$ with $2^{1/3}$ written as `(2 : ℝ) ^ ((3 : ℝ)⁻¹)`. -/
theorem lpSubcubicAlpha_ray_contraction_le (x : ℝ) :
    lpSubcubicAlpha ((2 : ℝ) ^ ((3 : ℝ)⁻¹) * x) ((2 : ℝ) ^ ((3 : ℝ)⁻¹) * x)
        (-(2 : ℝ) ^ ((2 : ℝ) / (3 : ℝ)) * x) ≤
      2 * subcubicContraction * lpSubcubicAlpha x x (-(2 : ℝ) ^ ((3 : ℝ)⁻¹) * x) := by
  have h13 : (2 : ℝ) ^ ((3 : ℝ)⁻¹) = (2 : ℝ) ^ ((1 : ℝ) / 3) := by norm_num
  have hpow : (2 : ℝ) ^ ((2 : ℝ) / (3 : ℝ)) =
      (2 : ℝ) ^ ((1 : ℝ) / 3) * (2 : ℝ) ^ ((1 : ℝ) / 3) := by
    rw [← Real.rpow_add zero_lt_two]; norm_num
  have h23 : -(2 : ℝ) ^ ((2 : ℝ) / (3 : ℝ)) * x =
      (2 : ℝ) ^ ((1 : ℝ) / 3) * (-(2 : ℝ) ^ ((1 : ℝ) / 3) * x) := by rw [hpow]; ring
  rw [h13, h23, lpSubcubicAlpha_dyadic_contraction]

private lemma oddRoot_three_two_rpow_sq_div_two_pow (n : ℕ) :
    (Real.oddRoot 3 ((2 : ℝ) ^ ((n : ℝ) / (3 : ℝ)))) ^ 2 / (2 : ℝ) ^ n =
      subcubicContraction ^ n := by
  rw [Real.oddRoot_of_nonneg (by positivity), ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast,
    ← Real.rpow_mul zero_le_two, ← Real.rpow_natCast 2 n, ← Real.rpow_sub zero_lt_two,
    subcubicContraction_def, ← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]
  congr 1; ring

/-- `lpSubcubicAlpha` satisfies the dyadic limit condition
$\alpha(2^{n/3} x, 2^{n/3} y, 2^{n/3} z) / 2^n \to 0$ as $n \to \infty$. -/
theorem lpSubcubicAlpha_tendsto_div_two_pow (x y z : ℝ) :
    Filter.Tendsto (fun n : ℕ ↦
      lpSubcubicAlpha ((2 : ℝ) ^ ((n : ℝ) / (3 : ℝ)) * x)
        ((2 : ℝ) ^ ((n : ℝ) / (3 : ℝ)) * y)
        ((2 : ℝ) ^ ((n : ℝ) / (3 : ℝ)) * z) / (2 : ℝ) ^ n) Filter.atTop (𝓝 0) := by
  have hterm : ∀ n : ℕ,
      lpSubcubicAlpha ((2 : ℝ) ^ ((n : ℝ) / (3 : ℝ)) * x)
        ((2 : ℝ) ^ ((n : ℝ) / (3 : ℝ)) * y)
        ((2 : ℝ) ^ ((n : ℝ) / (3 : ℝ)) * z) / (2 : ℝ) ^ n =
      subcubicContraction ^ n * lpSubcubicAlpha x y z := fun n ↦ by
    rw [lpSubcubicAlpha_mul, mul_div_right_comm, oddRoot_three_two_rpow_sq_div_two_pow]
  simp_rw [hterm]
  simpa only [zero_mul] using
    (tendsto_pow_atTop_nhds_zero_of_lt_one subcubicContraction_pos.le
      subcubicContraction_lt_one).mul_const (lpSubcubicAlpha x y z)

private lemma lpSubcubicAlpha_series_term_eq (x : ℝ) (j : ℕ) :
    lpSubcubicAlpha ((2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x)
        ((2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x)
        (-(2 : ℝ) ^ (((j : ℝ) + 1) / (3 : ℝ)) * x) / (2 : ℝ) ^ j =
      subcubicContraction ^ j * lpSubcubicAlpha x x (-(2 : ℝ) ^ ((3 : ℝ)⁻¹) * x) := by
  have hz : -(2 : ℝ) ^ (((j : ℝ) + 1) / (3 : ℝ)) * x =
      (2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * (-(2 : ℝ) ^ ((3 : ℝ)⁻¹) * x) := by
    rw [show ((j : ℝ) + 1) / (3 : ℝ) = (j : ℝ) / (3 : ℝ) + (3 : ℝ)⁻¹ by ring,
      Real.rpow_add zero_lt_two]; ring
  rw [hz, lpSubcubicAlpha_mul, mul_div_right_comm, oddRoot_three_two_rpow_sq_div_two_pow]

/-- `lpSubcubicAlpha` satisfies the dyadic series summability condition for all $x \in \mathbb{R}$.
-/
theorem lpSubcubicAlpha_summable (x : ℝ) :
    Summable (fun j : ℕ ↦
      lpSubcubicAlpha ((2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x)
        ((2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x)
        (-(2 : ℝ) ^ (((j : ℝ) + 1) / (3 : ℝ)) * x) / (2 : ℝ) ^ j) := by
  simp_rw [lpSubcubicAlpha_series_term_eq x]
  exact (summable_geometric_of_lt_one subcubicContraction_pos.le
    subcubicContraction_lt_one).mul_right _

private lemma oddRoot_sq_le_contraction_ray (x : ℝ) :
    (Real.oddRoot 3 x) ^ 2 ≤
      (1 / (2 * (1 - subcubicContraction))) *
        lpSubcubicAlpha x x (-(2 : ℝ) ^ ((3 : ℝ)⁻¹) * x) := by
  let a : ℝ := (2 : ℝ) ^ ((1 : ℝ) / 9)
  have ha_sq : a ^ 2 = (2 : ℝ) ^ ((2 : ℝ) / 9) := by
    dsimp only [a]; rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two]; norm_num
  have h2L : 2 * (1 - subcubicContraction) = 2 - a ^ 2 := by
    linarith [two_mul_subcubicContraction, ha_sq]
  have hden_pos : 0 < 2 - a ^ 2 := by linarith [subcubicContraction_lt_one, h2L]
  have hnum_ge : 2 - a ^ 2 ≤ (2 - a) ^ 2 := by nlinarith [sq_nonneg (a - 1)]
  have hratio : 1 ≤ (2 - a) ^ 2 / (2 - a ^ 2) := (one_le_div hden_pos).2 hnum_ge
  rw [lpSubcubicAlpha_eq_sq, subcubicDefect_ray, mul_pow, h2L]
  change (Real.oddRoot 3 x) ^ 2 ≤ (1 / (2 - a ^ 2)) * ((2 - a) ^ 2 * (Real.oddRoot 3 x) ^ 2)
  rw [show (1 / (2 - a ^ 2)) * ((2 - a) ^ 2 * (Real.oddRoot 3 x) ^ 2) =
    ((2 - a) ^ 2 / (2 - a ^ 2)) * (Real.oddRoot 3 x) ^ 2 by ring]
  exact le_mul_of_one_le_left (sq_nonneg _) hratio

private lemma oddRoot_sq_le_half_tsum_lpSubcubicAlpha (x : ℝ) :
    (Real.oddRoot 3 x) ^ 2 ≤
      (1 / 2 : ℝ) * ∑' j : ℕ,
        lpSubcubicAlpha ((2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x)
          ((2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x)
          (-(2 : ℝ) ^ (((j : ℝ) + 1) / (3 : ℝ)) * x) / (2 : ℝ) ^ j := by
  simp_rw [lpSubcubicAlpha_series_term_eq x, tsum_mul_right,
    tsum_geometric_of_lt_one subcubicContraction_pos.le subcubicContraction_lt_one]
  refine (oddRoot_sq_le_contraction_ray x).trans_eq ?_
  have hden : 1 - subcubicContraction ≠ 0 := sub_ne_zero.2 subcubicContraction_lt_one.ne'
  field_simp [hden]

/-- Pointwise fixed-point contraction modular bound for `lpSubcubicPhi` against `lpCubicExact` on
`sqLpModular` at $L = \mathrm{subcubicContraction} = 2^{-7/9} \in (0, 1)$. -/
theorem sqLpModular_lpSubcubicPhi_sub_exact_le (x : ℝ) :
    sqLpModular ((lpSubcubicPhi x - lpCubicExact x : sqLpModular.space) : lpTwoSeq) ≤
      ENNReal.ofReal ((1 / (2 * (1 - subcubicContraction))) *
        lpSubcubicAlpha x x (-(2 : ℝ) ^ ((3 : ℝ)⁻¹) * x)) := by
  have hsub : lpSubcubicPhi x - lpCubicExact x = (Real.oddRoot 3 x) • lpBasisOne := by
    rw [lpSubcubicPhi_def, add_sub_cancel_left]
  rw [hsub, sqLpModular_smul_lpBasisOne]
  exact ENNReal.ofReal_le_ofReal (oddRoot_sq_le_contraction_ray x)

/-- Direct instantiation of `existsUnique_radicalMapping_fixedPoint` on the infinite-dimensional
non-norm $\Delta_2$ modular space `(lpTwoSeq, sqLpModular)` ($\tau = 4 > 2$) for `lpSubcubicPhi`
at $s = 3$, $q = 1 / 2$, and $L = \mathrm{subcubicContraction} = 2^{-7/9} \in (0, 1)$, recovering
`lpCubicExact` as the unique $(3, 1 / 2)$-radical approximant with `lpCubicExact ≠ 0` and
`lpSubcubicPhi ≠ lpCubicExact`. -/
theorem existsUnique_lpSubcubic_fixedPoint :
    (∃! ϕhat : ℝ → sqLpModular.space, IsRadicalMapping 3 (1 / 2 : ℝ) ϕhat ∧
      ∀ x : ℝ, sqLpModular ((lpSubcubicPhi x - ϕhat x : sqLpModular.space) : lpTwoSeq) ≤
        ENNReal.ofReal ((1 / (2 * (1 - subcubicContraction))) *
          lpSubcubicAlpha x x (-(2 : ℝ) ^ (((3 : ℕ) : ℝ)⁻¹) * x))) ∧
    lpCubicExact ≠ 0 ∧ lpSubcubicPhi ≠ lpCubicExact :=
  ⟨existsUnique_radicalMapping_fixedPoint sqLpModular isCompleteSpace_sqLpModular
      hasGlobalFatou_sqLpModular.hasFatouProperty hasDelta2_sqLpModular ⟨1, rfl⟩
      (by norm_num) (by norm_num) lpSubcubicPhi_odd lpSubcubicAlpha_nonneg
      subcubicContraction_pos subcubicContraction_lt_one lpSubcubicPhi_approx_sqLpModular
      (fun x ↦ by simpa using lpSubcubicAlpha_ray_contraction_le x)
      (fun x y z ↦ by simpa using lpSubcubicAlpha_tendsto_div_two_pow x y z),
    lpCubicExact_ne_zero, lpSubcubicPhi_ne_lpCubicExact⟩

end SqLpSpace

/-! ### Infinite-Dimensional Non-$\Delta_2$ Nakano Variable-Exponent Modular Space Witness -/

section NakanoVarSpace

private lemma nakanoVarSeqModular_pi_single (k : ℕ) (c : ℝ) :
    FunctionModular.nakanoVarSeqModular (Pi.single k c) = ENNReal.ofReal (|c| ^ (k + 1)) := by
  rw [FunctionModular.nakanoVarSeqModular_apply, tsum_eq_single k]
  · simp only [Pi.single_eq_same]
  · intro n hn
    simp only [Pi.single_eq_of_ne hn, abs_zero, zero_pow (Nat.succ_ne_zero n), ENNReal.ofReal_zero]

/-- Every finitely single-coordinate sequence `Pi.single k c` belongs to
`FunctionModular.nakanoVarSeqModular.space`. -/
theorem single_mem_space_nakanoVarSeqModular (k : ℕ) (c : ℝ) :
    Pi.single k c ∈ FunctionModular.nakanoVarSeqModular.space :=
  FunctionModular.nakanoVarSeqModular.mem_space_of_ne_top
    (by rw [nakanoVarSeqModular_pi_single]; exact ENNReal.ofReal_ne_top)

/-- Standard unit coordinate sequence `Pi.single n 1` bundled in
`FunctionModular.nakanoVarSeqModular.space`. -/
noncomputable def nakanoBasis (n : ℕ) : FunctionModular.nakanoVarSeqModular.space :=
  ⟨Pi.single n (1 : ℝ), single_mem_space_nakanoVarSeqModular n 1⟩

/-- Definitional unfolding of `nakanoBasis`. -/
theorem nakanoBasis_def (n : ℕ) :
    nakanoBasis n = ⟨Pi.single n (1 : ℝ), single_mem_space_nakanoVarSeqModular n 1⟩ := rfl

@[simp, grind =]
theorem coe_nakanoBasis (n : ℕ) : (nakanoBasis n : ℕ → ℝ) = Pi.single n (1 : ℝ) := rfl

/-- First unit coordinate vector $v_0$ in `FunctionModular.nakanoVarSeqModular.space`. -/
noncomputable abbrev nakanoBasisZero : FunctionModular.nakanoVarSeqModular.space := nakanoBasis 0

/-- Second unit coordinate vector $v_1$ in `FunctionModular.nakanoVarSeqModular.space`. -/
noncomputable abbrev nakanoBasisOne : FunctionModular.nakanoVarSeqModular.space := nakanoBasis 1

/-- Every coordinate basis vector `nakanoBasis n` is nonzero in
`FunctionModular.nakanoVarSeqModular.space`. -/
theorem nakanoBasis_ne_zero (n : ℕ) : nakanoBasis n ≠ 0 := fun h ↦ by
  have hn := congr_fun (congrArg Subtype.val h) n
  simp only [coe_nakanoBasis, Pi.single_eq_same, Submodule.coe_zero, Pi.zero_apply,
    one_ne_zero] at hn

/-- The countable family `nakanoBasis : ℕ → FunctionModular.nakanoVarSeqModular.space` is
$\mathbb{R}$-linearly independent, certifying infinite dimensionality over $\mathbb{R}$. -/
theorem linearIndependent_nakanoBasis : LinearIndependent ℝ nakanoBasis :=
  linearIndependent_of_eval_single nakanoBasis FunctionModular.nakanoVarSeqModular.space.subtype
    fun _ ↦ rfl

private lemma nakanoVarSeqModular_smul_nakanoBasisOne (c : ℝ) :
    FunctionModular.nakanoVarSeqModular
      ((c • nakanoBasisOne : FunctionModular.nakanoVarSeqModular.space) : ℕ → ℝ) =
      ENNReal.ofReal (c ^ 2) := by
  have hsingle :
      ((c • nakanoBasisOne : FunctionModular.nakanoVarSeqModular.space) : ℕ → ℝ) =
        Pi.single 1 c := by
    ext n
    simp only [Submodule.coe_smul_of_tower, coe_nakanoBasis, Pi.smul_apply, smul_eq_mul,
      Pi.single_apply]
    split_ifs <;> ring
  rw [hsingle, nakanoVarSeqModular_pi_single, sq_abs]

/-- Exact $(3, 1 / 2)$-radical mapping $x \mapsto x^3 v_0$ into
`FunctionModular.nakanoVarSeqModular.space`. -/
noncomputable abbrev nakanoCubicExact (x : ℝ) : FunctionModular.nakanoVarSeqModular.space :=
  (x ^ 3) • nakanoBasisZero

/-- `nakanoCubicExact` satisfies `IsRadicalMapping 3 (1 / 2)`. -/
theorem isRadicalMapping_nakanoCubicExact : IsRadicalMapping 3 (1 / 2 : ℝ) nakanoCubicExact :=
  isRadicalMapping_pow_smul ⟨1, rfl⟩ (by norm_num) nakanoBasisZero

/-- `nakanoCubicExact` is a nonzero mapping. -/
theorem nakanoCubicExact_ne_zero : nakanoCubicExact ≠ 0 :=
  pow_smul_ne_zero 3 (nakanoBasis_ne_zero 0)

/-- Odd subcubic-perturbed mapping $\phi_{\mathrm{var}}(x) = x^3 v_0 + \sqrt[3]{x}\,v_1$ into
`FunctionModular.nakanoVarSeqModular.space`. -/
noncomputable def nakanoSubcubicPhi (x : ℝ) : FunctionModular.nakanoVarSeqModular.space :=
  (x ^ 3) • nakanoBasisZero + (Real.oddRoot 3 x) • nakanoBasisOne

/-- Definitional unfolding of `nakanoSubcubicPhi`. -/
theorem nakanoSubcubicPhi_def (x : ℝ) :
    nakanoSubcubicPhi x = (x ^ 3) • nakanoBasisZero + (Real.oddRoot 3 x) • nakanoBasisOne := rfl

@[simp, grind =]
theorem coe_nakanoSubcubicPhi (x : ℝ) :
    (nakanoSubcubicPhi x : ℕ → ℝ) =
      (x ^ 3) • Pi.single 0 (1 : ℝ) + (Real.oddRoot 3 x) • Pi.single 1 (1 : ℝ) := rfl

/-- `nakanoSubcubicPhi` is an odd mapping on $\mathbb{R}$. -/
theorem nakanoSubcubicPhi_odd (x : ℝ) : nakanoSubcubicPhi (-x) = -nakanoSubcubicPhi x :=
  perturbed_cubic_odd nakanoBasisZero nakanoBasisOne (Real.oddRoot_neg (by decide : 3 ≠ 0)) x

/-- `nakanoSubcubicPhi` maps $0$ to $0$. -/
@[simp, grind =]
theorem nakanoSubcubicPhi_zero : nakanoSubcubicPhi 0 = 0 := by
  simp [nakanoSubcubicPhi_def, Real.oddRoot_zero (by decide : 3 ≠ 0)]

/-- `nakanoSubcubicPhi` is distinct from its exact cubic radical part `nakanoCubicExact`. -/
theorem nakanoSubcubicPhi_ne_nakanoCubicExact : nakanoSubcubicPhi ≠ nakanoCubicExact := fun h ↦ by
  have h1 := congr_fun (congrArg Subtype.val (congr_fun h 1)) 1
  simp only [coe_nakanoSubcubicPhi, Submodule.coe_smul_of_tower, coe_nakanoBasis, one_pow,
    Real.oddRoot_one, one_smul, Pi.add_apply, Pi.single_eq_of_ne one_ne_zero, Pi.single_eq_same,
    zero_add, one_ne_zero] at h1

/-- Exact evaluation of `FunctionModular.nakanoVarSeqModular` on the $(3, 1 / 2)$-radical defect
of `nakanoSubcubicPhi`: coordinate $0$ and all coordinates $n \ge 2$ vanish, leaving coordinate $1$
with exponent $1 + 1 = 2$. -/
theorem nakanoSubcubicPhi_defect_eq (x y z : ℝ) :
    FunctionModular.nakanoVarSeqModular
      ((nakanoSubcubicPhi x + nakanoSubcubicPhi y + nakanoSubcubicPhi z -
        (1 / 2 : ℝ) • nakanoSubcubicPhi
          (Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / (1 / 2 : ℝ))) :
            FunctionModular.nakanoVarSeqModular.space) : ℕ → ℝ) =
      ENNReal.ofReal (lpSubcubicAlpha x y z) := by
  have hdef : nakanoSubcubicPhi x + nakanoSubcubicPhi y + nakanoSubcubicPhi z -
      (1 / 2 : ℝ) • nakanoSubcubicPhi (Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / (1 / 2 : ℝ))) =
      subcubicDefect x y z • nakanoBasisOne :=
    perturbed_cubic_defect nakanoBasisZero nakanoBasisOne (Real.oddRoot 3) x y z
  rw [hdef, nakanoVarSeqModular_smul_nakanoBasisOne, lpSubcubicAlpha_eq_sq]

/-- `nakanoSubcubicPhi` satisfies the approximate $(3, 1 / 2)$-radical modular inequality on
`FunctionModular.nakanoVarSeqModular` with gauge `lpSubcubicAlpha`. -/
theorem nakanoSubcubicPhi_approx (x y z : ℝ) :
    FunctionModular.nakanoVarSeqModular
      ((nakanoSubcubicPhi x + nakanoSubcubicPhi y + nakanoSubcubicPhi z -
        (1 / 2 : ℝ) • nakanoSubcubicPhi
          (Real.oddRoot 3 ((x ^ 3 + y ^ 3 + z ^ 3) / (1 / 2 : ℝ))) :
            FunctionModular.nakanoVarSeqModular.space) : ℕ → ℝ) ≤
      ENNReal.ofReal (lpSubcubicAlpha x y z) :=
  (nakanoSubcubicPhi_defect_eq x y z).le

/-- Existence and uniqueness of a $(3, 1 / 2)$-radical approximant for `nakanoSubcubicPhi` in
`FunctionModular.nakanoVarSeqModular.space` via `existsUnique_radicalMapping_without_delta2`. -/
theorem existsUnique_nakano :
    ∃! A : ℝ → FunctionModular.nakanoVarSeqModular.space,
      IsRadicalMapping 3 (1 / 2 : ℝ) A ∧
        ∀ x : ℝ, FunctionModular.nakanoVarSeqModular
          ((nakanoSubcubicPhi x - (1 / 2 : ℝ) • nakanoSubcubicPhi 0 - A x :
            FunctionModular.nakanoVarSeqModular.space) : ℕ → ℝ) ≤
          ENNReal.ofReal ((1 / 2 : ℝ) * ∑' j : ℕ,
            lpSubcubicAlpha ((2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x)
              ((2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x)
              (-(2 : ℝ) ^ (((j : ℝ) + 1) / (3 : ℝ)) * x) / (2 : ℝ) ^ j) :=
  existsUnique_radicalMapping_without_delta2 FunctionModular.nakanoVarSeqModular
    FunctionModular.isCompleteSpace_nakanoVarSeqModular
    FunctionModular.hasGlobalFatou_nakanoVarSeqModular.hasFatouProperty ⟨1, rfl⟩
    (by norm_num) (by norm_num) nakanoSubcubicPhi_odd lpSubcubicAlpha_nonneg
    nakanoSubcubicPhi_approx lpSubcubicAlpha_tendsto_div_two_pow lpSubcubicAlpha_summable

/-- The unique $(3, 1 / 2)$-radical mapping approximating `nakanoSubcubicPhi` in
`FunctionModular.nakanoVarSeqModular.space`. -/
noncomputable def nakanoUniqueRadical : ℝ → FunctionModular.nakanoVarSeqModular.space :=
  existsUnique_nakano.exists.choose

/-- Definitional unfolding of `nakanoUniqueRadical`. -/
theorem nakanoUniqueRadical_def :
    nakanoUniqueRadical = existsUnique_nakano.exists.choose := rfl

/-- `nakanoUniqueRadical` is a $(3, 1 / 2)$-radical mapping satisfying the series modular stability
estimate against `nakanoSubcubicPhi` on `FunctionModular.nakanoVarSeqModular`. -/
theorem nakanoUniqueRadical_spec :
    IsRadicalMapping 3 (1 / 2 : ℝ) nakanoUniqueRadical ∧
      ∀ x : ℝ, FunctionModular.nakanoVarSeqModular
        ((nakanoSubcubicPhi x - (1 / 2 : ℝ) • nakanoSubcubicPhi 0 - nakanoUniqueRadical x :
          FunctionModular.nakanoVarSeqModular.space) : ℕ → ℝ) ≤
        ENNReal.ofReal ((1 / 2 : ℝ) * ∑' j : ℕ,
          lpSubcubicAlpha ((2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x)
            ((2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x)
            (-(2 : ℝ) ^ (((j : ℝ) + 1) / (3 : ℝ)) * x) / (2 : ℝ) ^ j) :=
  existsUnique_nakano.exists.choose_spec

/-- Uniqueness characterization of `nakanoUniqueRadical`. -/
theorem nakanoUniqueRadical_eq_of_bound {A : ℝ → FunctionModular.nakanoVarSeqModular.space}
    (hA_rad : IsRadicalMapping 3 (1 / 2 : ℝ) A)
    (hA_bd : ∀ x : ℝ, FunctionModular.nakanoVarSeqModular
      ((nakanoSubcubicPhi x - (1 / 2 : ℝ) • nakanoSubcubicPhi 0 - A x :
        FunctionModular.nakanoVarSeqModular.space) : ℕ → ℝ) ≤
      ENNReal.ofReal ((1 / 2 : ℝ) * ∑' j : ℕ,
        lpSubcubicAlpha ((2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x)
          ((2 : ℝ) ^ ((j : ℝ) / (3 : ℝ)) * x)
          (-(2 : ℝ) ^ (((j : ℝ) + 1) / (3 : ℝ)) * x) / (2 : ℝ) ^ j)) :
    A = nakanoUniqueRadical :=
  existsUnique_nakano.unique ⟨hA_rad, hA_bd⟩ nakanoUniqueRadical_spec

/-- Identification of the unique $(3, 1 / 2)$-radical approximant on
`FunctionModular.nakanoVarSeqModular`: `nakanoUniqueRadical = nakanoCubicExact`. -/
@[simp, grind =]
theorem nakanoUniqueRadical_eq : nakanoUniqueRadical = nakanoCubicExact := by
  symm
  refine nakanoUniqueRadical_eq_of_bound isRadicalMapping_nakanoCubicExact fun x ↦ ?_
  have hsub :
      nakanoSubcubicPhi x - (1 / 2 : ℝ) • nakanoSubcubicPhi 0 - nakanoCubicExact x =
        (Real.oddRoot 3 x) • nakanoBasisOne := by
    rw [nakanoSubcubicPhi_zero, smul_zero, sub_zero, nakanoSubcubicPhi_def, add_sub_cancel_left]
  rw [hsub, nakanoVarSeqModular_smul_nakanoBasisOne]
  exact ENNReal.ofReal_le_ofReal (oddRoot_sq_le_half_tsum_lpSubcubicAlpha x)

/-- Joint non-vacuity of `existsUnique_radicalMapping_without_delta2` on Nakano's infinite-
dimensional variable-exponent modular space `FunctionModular.nakanoVarSeqModular`: all hypotheses
hold simultaneously while `HasDelta2 τ` fails for every $\tau \in \mathbb{R}$, the modular attains
$\top$ on `nakanoVarSeqModular.space`, and the unique $(3, 1 / 2)$-radical approximant is
`nakanoCubicExact`, which is both nonzero and distinct from `nakanoSubcubicPhi`. -/
theorem exists_nonDelta2_nakano_witness :
    FunctionModular.nakanoVarSeqModular.IsConvex ∧
      FunctionModular.nakanoVarSeqModular.IsCompleteSpace ∧
      FunctionModular.nakanoVarSeqModular.HasFatouProperty ∧
      (∀ τ : ℝ, ¬ FunctionModular.nakanoVarSeqModular.HasDelta2 τ) ∧
      (∃ w ∈ FunctionModular.nakanoVarSeqModular.space,
        FunctionModular.nakanoVarSeqModular w = ⊤) ∧
      LinearIndependent ℝ nakanoBasis ∧ 0 < |(1 / 2 : ℝ)| ∧ |(1 / 2 : ℝ)| < 1 ∧
      (∀ x : ℝ, nakanoSubcubicPhi (-x) = -nakanoSubcubicPhi x) ∧
      IsRadicalMapping 3 (1 / 2 : ℝ) nakanoUniqueRadical ∧
      nakanoUniqueRadical = nakanoCubicExact ∧
      nakanoUniqueRadical ≠ 0 ∧ nakanoSubcubicPhi ≠ nakanoUniqueRadical :=
  ⟨inferInstance, FunctionModular.isCompleteSpace_nakanoVarSeqModular,
    FunctionModular.hasGlobalFatou_nakanoVarSeqModular.hasFatouProperty,
    FunctionModular.not_hasDelta2_nakanoVarSeqModular,
    ⟨fun _ : ℕ ↦ (1 : ℝ), FunctionModular.const_one_mem_space_nakanoVarSeqModular,
      FunctionModular.nakanoVarSeqModular_const_one_eq_top⟩,
    linearIndependent_nakanoBasis, by norm_num, by norm_num, nakanoSubcubicPhi_odd,
    nakanoUniqueRadical_spec.1, nakanoUniqueRadical_eq,
    nakanoUniqueRadical_eq ▸ nakanoCubicExact_ne_zero,
    nakanoUniqueRadical_eq ▸ nakanoSubcubicPhi_ne_nakanoCubicExact⟩

end NakanoVarSpace

end RadicalFunctionalEquation
