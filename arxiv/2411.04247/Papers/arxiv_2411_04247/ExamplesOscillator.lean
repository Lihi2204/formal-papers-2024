module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Bagarello, Sergiusz Kuzel, "On
   Positive Vectors in Indefinite Inner Product Spaces", arXiv:2411.04247,
   https://arxiv.org/abs/2411.04247. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2411_04247/README.md.
-/

public import Papers.arxiv_2411_04247.Defs
public import Papers.arxiv_2411_04247.PositiveOperators
public import Papers.arxiv_2411_04247.Decompositions
public import Papers.arxiv_2411_04247.ExamplesSchwartz
public import PaperLib.Analysis.UnboundedOperator.HarmonicOscillator1D
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Schwartz
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.HilbertBasis
public import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Oscillator
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Orthonormal
import TauCeti.Analysis.SpecialFunctions.Hermite.Function.Parseval
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Diagonal Exponential Semigroups and the Generalized Quantum Harmonic Oscillator

Formalization of Example `\ref{uman63}` (`main.tex:523-547`) and Subsection `\ref{4.2}`
(`main.tex:1036-1081`) of Bagarello--Kużel, *"On Positive Vectors in Indefinite Inner Product
Spaces"* (`arXiv:2411.04247v1`), under standard Lean axioms.

## Main declarations

- **Example `uman63` (`main.tex:523-547`)**:
  - `orthogonalSpanBasis`, `diagLinearOp`, `diagExpSemigroup`: diagonal exponential semigroup
    $W(t) f_n = e^{\lambda_n t} f_n$ on a space spanned by a $[\cdot,\cdot]$-orthogonal
    sequence $\{f_n\}$ with $|[f_n, f_n]| = 1$.
  - `uman63_bijOn_posVecSet_iff`, `uman63_forall_nonneg_bijOn_iff`: criterion `\ref{uman1963}`
    for bijectivity on $\mathcal{F}_{++}$, namely constant
    $e^{(\mathrm{Re}\,\lambda_n) t} = c(t) > 0$.
  - `uman63_posScale_eq`, `uman63_semigroupExpRate_eq`: $\theta(t) = e^{\alpha t}$ with
    $\alpha = 2\,\mathrm{Re}\,\lambda_n$.
  - `diagUnitaryGroup`, `uman63_rescaled_semigroup_apply_basis`,
    `uman63_unitaryGroupOfSemigroup_eq`: exact $t$-dependent rescaled unitary group
    $U(t) f_n = e^{-(\alpha/2)t} W(t) f_n = e^{i(\mathrm{Im}\,\lambda_n) t} f_n$ (`t ∈ ℝ`),
    together with `uman63_ff1_literal_false` documenting the omitted `t` in `main.tex:544`.
- **Section 4.2 Generalized Quantum Harmonic Oscillator (`main.tex:1036-1081`)**:
  - `hermiteSchwartzMapC`, `paritySchwartz`, `ptSchwartzForm`: complex Hermite Schwartz
    functions, the spatial parity operator $\mathcal{P}$, and the $\mathcal{PT}$-inner product.
  - `polyGaussianSpace`, `mem_polyGaussianSpace_iff_poly_mul_gaussian`, `ptPolyForm`: the
    polynomial-Gaussian subspace $\mathcal{H} = \mathrm{span}\{f_n\} = \{P(x)e^{-x^2/2}\}$
    and $[f_n, f_m] = (-1)^n \delta_{nm}$.
  - `evenPolySub`, `oddPolySub`, `evenOddDecomp`, `qhoDecompExtEquivL2`: the even/odd
    fundamental decomposition with $J_{\mathcal{L}} = \mathcal{P}$, definite inner product
    equal to $L^2(\mathbb{R})$, and isometric identification
    $\mathcal{H}_{ext} \simeq L^2(\mathbb{R})$.
  - `qhoSemigroup`, `qhoUnitaryGroup`, `qhoEvolvedDecomp`, `qhoUnitaryGroupL2`: invariant
    even/odd decomposition ($J_t = \mathcal{P}$, $c = 1$), and extension to a unitary
    `StronglyContinuousGroup` on $L^2(\mathbb{R})$.
  - `qhoEigen`, `qhoUnitaryGroupL2_qhoEigen_eq_reflect`,
    `qhoUnitaryGroupL2_qhoEigen_complexGenerator`,
    `qhoUnitaryGroupL2_qhoEigen_stoneGenerator`, `hermiteSchwartzMapC_oscillator_pointwise`,
    `hermiteSchwartzMapC_toLp_harmonicOscillator1D`: specialization $\lambda_n = i(2n+1)$
    matching `TauCeti.harmonicOscillatorGroup.reflect` and `TauCeti.harmonicOscillator1D`.

## Source correspondence

From `main.tex` (`arXiv:2411.04247v1`):
- Example `\ref{uman63}`: `L523-547`.
- Subsection `\ref{4.2}`: `L1036-1081`.

## Formalization Notes

In `main.tex:544`, the first two exponents print `e^{-\alpha/2}` and
`e^{-\mathrm{Re}\,\lambda_n}` without the time variable `t` (compare `\ref{e4}` at `L494`);
we formalize the exact `t`-dependent formula in `uman63_rescaled_semigroup_apply_basis` and
`uman63_unitaryGroupOfSemigroup_eq`, and record the literal discrepancy in
`uman63_ff1_literal_false`.
-/

public section

noncomputable section

open Complex InnerProductSpace MeasureTheory
open scoped ComplexConjugate InnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2411_04247

section ExampleUman63

variable {H : Type*} [AddCommGroup H] [Module ℂ H]

private theorem linearIndependent_of_orth_norm {B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ} {f : ℕ → H}
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1) : LinearIndependent ℂ f := by
  rw [linearIndependent_iff']
  intro s c hsum n hn
  have h0 : B (∑ m ∈ s, c m • f m) (f n) = 0 := by rw [hsum, map_zero, LinearMap.zero_apply]
  rw [map_sum, LinearMap.sum_apply, Finset.sum_eq_single n] at h0
  · rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul] at h0
    have hBne : B (f n) (f n) ≠ 0 := fun hB0 ↦ by
      have h1 := hnorm n; rw [hB0, Complex.zero_re, abs_zero] at h1; norm_num at h1
    simpa using (mul_eq_zero.mp h0).resolve_right hBne
  · intro m _ hmn; rw [map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, horth m n hmn, mul_zero]
  · exact fun hn' ↦ False.elim (hn' hn)

private theorem exists_basis_norm_one_of_orth_span (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ)
    (hind : IsIndefiniteForm B) {f : ℕ → H} (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) : ∃ n₀ : ℕ, f n₀ ∈ posVecSet B := by
  obtain ⟨n₀, hn₀⟩ := (exists_pos_and_neg_of_orthogonal_span B hind horth hnorm hspan).1
  exact ⟨n₀, (mem_posVecSet_iff B).mpr (by linarith)⟩

/-- Basis on `H` formed by a `B`-orthogonal spanning sequence with unit `|(B (f n) (f n)).re|`. -/
def orthogonalSpanBasis (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (f : ℕ → H)
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) : Module.Basis ℕ ℂ H :=
  Module.Basis.mk (linearIndependent_of_orth_norm horth hnorm) (le_of_eq hspan.symm)

@[simp]
theorem orthogonalSpanBasis_apply (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (f : ℕ → H)
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) (n : ℕ) :
    orthogonalSpanBasis B f horth hnorm hspan n = f n := by
  rw [orthogonalSpanBasis, Module.Basis.mk_apply]

/-- The diagonal linear operator on `H` mapping `f n` to `μ n • f n`. -/
def diagLinearOp (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (f : ℕ → H)
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) (μ : ℕ → ℂ) : H →ₗ[ℂ] H :=
  (orthogonalSpanBasis B f horth hnorm hspan).constr ℂ (fun n ↦ μ n • f n)

@[simp]
theorem diagLinearOp_apply_basis (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (f : ℕ → H)
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) (μ : ℕ → ℂ) (n : ℕ) :
    diagLinearOp B f horth hnorm hspan μ (f n) = μ n • f n := by
  rw [diagLinearOp, ← orthogonalSpanBasis_apply B f horth hnorm hspan n,
    Module.Basis.constr_basis, orthogonalSpanBasis_apply]

theorem diagLinearOp_eq_of_apply_basis (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (f : ℕ → H)
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) (μ : ℕ → ℂ) {T : H →ₗ[ℂ] H}
    (hT : ∀ n : ℕ, T (f n) = μ n • f n) :
    T = diagLinearOp B f horth hnorm hspan μ := by
  apply (orthogonalSpanBasis B f horth hnorm hspan).ext
  intro n; rw [orthogonalSpanBasis_apply, hT n, diagLinearOp_apply_basis]

/-- Diagonal exponential semigroup `W(t) f_n = exp (λ_n * t) • f_n`. -/
def diagExpSemigroup (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (f : ℕ → H)
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) (lam : ℕ → ℂ) (t : ℝ) : H →ₗ[ℂ] H :=
  diagLinearOp B f horth hnorm hspan (fun n ↦ Complex.exp (lam n * (t : ℂ)))

@[simp]
theorem diagExpSemigroup_apply_basis (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (f : ℕ → H)
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) (lam : ℕ → ℂ) (t : ℝ) (n : ℕ) :
    diagExpSemigroup B f horth hnorm hspan lam t (f n) =
      Complex.exp (lam n * (t : ℂ)) • f n :=
  diagLinearOp_apply_basis B f horth hnorm hspan _ n

theorem diagExpSemigroup_zero (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (f : ℕ → H)
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) (lam : ℕ → ℂ) :
    diagExpSemigroup B f horth hnorm hspan lam 0 = LinearMap.id := by
  apply (orthogonalSpanBasis B f horth hnorm hspan).ext; intro n; simp

theorem diagExpSemigroup_add (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (f : ℕ → H)
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) (lam : ℕ → ℂ) (s t : ℝ) :
    diagExpSemigroup B f horth hnorm hspan lam (s + t) =
      (diagExpSemigroup B f horth hnorm hspan lam s).comp
        (diagExpSemigroup B f horth hnorm hspan lam t) := by
  apply (orthogonalSpanBasis B f horth hnorm hspan).ext
  intro n; simp [mul_add, Complex.exp_add, smul_smul, mul_comm]

theorem diagExpSemigroup_isLinearOnPos (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (f : ℕ → H)
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) (lam : ℕ → ℂ) (t : ℝ) :
    IsLinearOnPos B (diagExpSemigroup B f horth hnorm hspan lam t) :=
  isLinearOnPos_iff.mpr
    ⟨fun c _ x _ ↦ map_smul _ c x, fun x _ y _ _ ↦ map_add _ x y⟩

/-- Characterization of when `W(t)` bijects `posVecSet B` onto itself:
`‖exp (λ_n t)‖ = exp ((Re λ_n) t)` must be independent of `n`. -/
theorem uman63_bijOn_posVecSet_iff (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hind : IsIndefiniteForm B) {f : ℕ → H}
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) (lam : ℕ → ℂ) (t : ℝ) :
    Set.BijOn (diagExpSemigroup B f horth hnorm hspan lam t) (posVecSet B) (posVecSet B) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Real.exp ((lam n).re * t) = c := by
  have hnorm_eq : ∀ n : ℕ, ‖Complex.exp (lam n * (t : ℂ))‖ = Real.exp ((lam n).re * t) :=
    fun n ↦ by rw [Complex.norm_exp]; simp [Complex.mul_re]
  simpa only [hnorm_eq] using bijOn_posVecSet_iff_norm_const_of_orthogonal_span B hB hind
    horth hnorm hspan (diagExpSemigroup B f horth hnorm hspan lam t)
    (fun n ↦ Complex.exp (lam n * (t : ℂ)))
    (diagExpSemigroup_apply_basis B f horth hnorm hspan lam t) (fun _ ↦ Complex.exp_ne_zero _)

/-- The diagonal exponential semigroup preserves `posVecSet B` bijectively for all `t ≥ 0` if
and only if `Re λ_n = α / 2` is independent of `n`. -/
theorem uman63_forall_nonneg_bijOn_iff (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hind : IsIndefiniteForm B) {f : ℕ → H}
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) (lam : ℕ → ℂ) :
    (∀ t : NNReal, Set.BijOn (diagExpSemigroup B f horth hnorm hspan lam t)
        (posVecSet B) (posVecSet B)) ↔ ∃ α : ℝ, ∀ n : ℕ, (lam n).re = α / 2 := by
  constructor
  · intro hbij
    obtain ⟨c, _, hc⟩ := (uman63_bijOn_posVecSet_iff B hB hind horth hnorm hspan lam 1).mp
      (by simpa using hbij 1)
    refine ⟨2 * (lam 0).re, fun n ↦ ?_⟩
    have h1 := Real.exp_injective ((hc n).trans (hc 0).symm)
    linarith
  · rintro ⟨α, hα⟩ t
    exact (uman63_bijOn_posVecSet_iff B hB hind horth hnorm hspan lam t).mpr
      ⟨Real.exp (α / 2 * (t : ℝ)), Real.exp_pos _, fun n ↦ by rw [hα n]⟩

/-- When `Re λ_n = α / 2` is constant, `posScale B (W t) = Real.exp (α * t)`. -/
theorem uman63_posScale_eq (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hind : IsIndefiniteForm B) {f : ℕ → H}
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤)
    (lam : ℕ → ℂ) {α : ℝ} (hα : ∀ n : ℕ, (lam n).re = α / 2) (t : ℝ) :
    posScale B (diagExpSemigroup B f horth hnorm hspan lam t) = Real.exp (α * t) := by
  have hbij := (uman63_bijOn_posVecSet_iff B hB hind horth hnorm hspan lam t).mpr
    ⟨Real.exp (α / 2 * t), Real.exp_pos _, fun n ↦ by rw [hα n]⟩
  obtain ⟨n₀, hn₀⟩ := exists_basis_norm_one_of_orth_span B hind horth hnorm hspan
  rw [← ups30_ratio_eq_posScale B hB hind
    (diagExpSemigroup_isLinearOnPos B f horth hnorm hspan lam t) hbij (f n₀) hn₀,
    diagExpSemigroup_apply_basis, re_herm_smul_self B hB, Complex.norm_exp]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hα n₀]
  rw [← Real.exp_nat_mul, show (2 : ℕ) * (α / 2 * t) = α * t by push_cast; ring]
  exact mul_div_cancel_right₀ _ ((mem_posVecSet_iff B).mp hn₀).ne'

/-- Continuity witness on a positive basis vector for `diagExpSemigroup`. -/
theorem uman63_continuous_posVec (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hind : IsIndefiniteForm B) {f : ℕ → H}
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) (lam : ℕ → ℂ) :
    ∃ g ∈ posVecSet B, Continuous fun t : NNReal ↦
      (B (diagExpSemigroup B f horth hnorm hspan lam t g)
        (diagExpSemigroup B f horth hnorm hspan lam t g)).re := by
  obtain ⟨n₀, hn₀⟩ := exists_basis_norm_one_of_orth_span B hind horth hnorm hspan
  refine ⟨f n₀, hn₀, ?_⟩
  have heq : (fun t : NNReal ↦
      (B (diagExpSemigroup B f horth hnorm hspan lam t (f n₀))
        (diagExpSemigroup B f horth hnorm hspan lam t (f n₀))).re) =
      fun t : NNReal ↦ Real.exp (2 * (lam n₀).re * (t : ℝ)) * (B (f n₀) (f n₀)).re := by
    ext t
    rw [diagExpSemigroup_apply_basis, re_herm_smul_self B hB, Complex.norm_exp]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    rw [← Real.exp_nat_mul]
    congr 2; push_cast; ring
  rw [heq]
  exact ((Real.continuous_exp.comp
    (continuous_const.mul continuous_subtype_val)).mul continuous_const)

/-- When `Re λ_n = α / 2` is constant, `semigroupExpRate` equals `α`. -/
theorem uman63_semigroupExpRate_eq (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hind : IsIndefiniteForm B) {f : ℕ → H}
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤)
    (lam : ℕ → ℂ) {α : ℝ} (hα : ∀ n : ℕ, (lam n).re = α / 2)
    (hcont : ∃ g ∈ posVecSet B, Continuous fun t : NNReal ↦
      (B (diagExpSemigroup B f horth hnorm hspan lam t g)
        (diagExpSemigroup B f horth hnorm hspan lam t g)).re) :
    semigroupExpRate B hB hind
        (fun (t : NNReal) (x : H) ↦ diagExpSemigroup B f horth hnorm hspan lam t x)
        (by ext x; simp [diagExpSemigroup_zero])
        (fun s t ↦ by ext x; simp [diagExpSemigroup_add])
        (fun t ↦ diagExpSemigroup_isLinearOnPos B f horth hnorm hspan lam t)
        (fun t ↦ (uman63_forall_nonneg_bijOn_iff B hB hind horth hnorm hspan lam).mpr
          ⟨α, hα⟩ t) hcont = α := by
  have h1 := posScale_eq_exp_semigroupExpRate B hB hind
    (fun (t : NNReal) (x : H) ↦ diagExpSemigroup B f horth hnorm hspan lam t x)
    (by ext x; simp [diagExpSemigroup_zero])
    (fun s t ↦ by ext x; simp [diagExpSemigroup_add])
    (fun t ↦ diagExpSemigroup_isLinearOnPos B f horth hnorm hspan lam t)
    (fun t ↦ (uman63_forall_nonneg_bijOn_iff B hB hind horth hnorm hspan lam).mpr ⟨α, hα⟩ t)
    hcont 1
  rw [uman63_posScale_eq B hB hind horth hnorm hspan lam hα] at h1
  simpa using Real.exp_injective h1.symm

/-- The `B`-unitary one-parameter group `U(t) f_n = exp (i * Im λ_n * t) • f_n` (`t ∈ ℝ`). -/
def diagUnitaryGroup (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (f : ℕ → H)
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) (lam : ℕ → ℂ) (t : ℝ) : H ≃ₗ[ℂ] H :=
  LinearEquiv.ofLinearMap
    (diagLinearOp B f horth hnorm hspan
      (fun n ↦ Complex.exp (Complex.I * ((lam n).im : ℂ) * (t : ℂ))))
    (diagLinearOp B f horth hnorm hspan
      (fun n ↦ Complex.exp (Complex.I * ((lam n).im : ℂ) * ((-t : ℝ) : ℂ))))
    ((orthogonalSpanBasis B f horth hnorm hspan).ext fun n ↦ by
      simp [smul_smul, ← Complex.exp_add])
    ((orthogonalSpanBasis B f horth hnorm hspan).ext fun n ↦ by
      simp [smul_smul, ← Complex.exp_add])

@[simp]
theorem diagUnitaryGroup_apply_basis (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (f : ℕ → H)
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) (lam : ℕ → ℂ) (t : ℝ) (n : ℕ) :
    diagUnitaryGroup B f horth hnorm hspan lam t (f n) =
      Complex.exp (Complex.I * ((lam n).im : ℂ) * (t : ℂ)) • f n := by
  change diagLinearOp B f horth hnorm hspan _ (f n) = _; rw [diagLinearOp_apply_basis]

theorem diagUnitaryGroup_zero (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (f : ℕ → H)
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) (lam : ℕ → ℂ) :
    diagUnitaryGroup B f horth hnorm hspan lam 0 = 1 := by
  ext x; change (diagUnitaryGroup B f horth hnorm hspan lam 0 : H →ₗ[ℂ] H) x = LinearMap.id x
  congr 1; apply (orthogonalSpanBasis B f horth hnorm hspan).ext; intro n; simp

theorem diagUnitaryGroup_add (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (f : ℕ → H)
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) (lam : ℕ → ℂ) (s t : ℝ) :
    diagUnitaryGroup B f horth hnorm hspan lam (s + t) =
      diagUnitaryGroup B f horth hnorm hspan lam s *
        diagUnitaryGroup B f horth hnorm hspan lam t := by
  ext x; change (diagUnitaryGroup B f horth hnorm hspan lam (s + t) : H →ₗ[ℂ] H) x =
    ((diagUnitaryGroup B f horth hnorm hspan lam s : H →ₗ[ℂ] H).comp
      (diagUnitaryGroup B f horth hnorm hspan lam t : H →ₗ[ℂ] H)) x
  congr 1; apply (orthogonalSpanBasis B f horth hnorm hspan).ext
  intro n
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, orthogonalSpanBasis_apply,
    diagUnitaryGroup_apply_basis, map_smul, Complex.ofReal_add, mul_add, Complex.exp_add,
    smul_smul]
  rw [mul_comm (Complex.exp (Complex.I * ((lam n).im : ℂ) * (s : ℂ)))]

theorem diagUnitaryGroup_neg (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (f : ℕ → H)
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) (lam : ℕ → ℂ) (t : ℝ) :
    diagUnitaryGroup B f horth hnorm hspan lam (-t) =
      (diagUnitaryGroup B f horth hnorm hspan lam t)⁻¹ := by
  ext x
  have h1 : (diagUnitaryGroup B f horth hnorm hspan lam t *
      diagUnitaryGroup B f horth hnorm hspan lam (-t)) = 1 := by
    rw [← diagUnitaryGroup_add, add_neg_cancel, diagUnitaryGroup_zero]
  exact ((LinearEquiv.eq_symm_apply _).mpr (by simpa using DFunLike.congr_fun h1 x)).symm

theorem diagUnitaryGroup_isFormUnitary (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) {f : ℕ → H}
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤) (lam : ℕ → ℂ) (t : ℝ) :
    IsFormUnitary B (diagUnitaryGroup B f horth hnorm hspan lam t : H →ₗ[ℂ] H) := by
  refine isFormUnitary_iff.mpr
    ⟨(diagUnitaryGroup B f horth hnorm hspan lam t).bijective, fun g h ↦ ?_⟩
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (hspan ▸ Submodule.mem_top : g ∈ Submodule.span ℂ (Set.range f))
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (hspan ▸ Submodule.mem_top : h ∈ Submodule.span ℂ (Set.range f))
  rw [← ha, ← hc, Finsupp.sum, Finsupp.sum]
  simp only [map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply, LinearEquiv.coe_coe,
    diagUnitaryGroup_apply_basis, map_smulₛₗ, smul_eq_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  by_cases hnm : n = m
  · subst hnm
    have hconj : starRingEnd ℂ (Complex.exp (Complex.I * ((lam n).im : ℂ) * (t : ℂ))) *
        Complex.exp (Complex.I * ((lam n).im : ℂ) * (t : ℂ)) = 1 := by
      rw [← Complex.exp_conj, ← Complex.exp_add]; simp [mul_comm]
    calc c n * (Complex.exp (Complex.I * ((lam n).im : ℂ) * (t : ℂ)) *
          (starRingEnd ℂ (a n) *
            (starRingEnd ℂ (Complex.exp (Complex.I * ((lam n).im : ℂ) * (t : ℂ))) *
              B (f n) (f n))))
        = (starRingEnd ℂ (Complex.exp (Complex.I * ((lam n).im : ℂ) * (t : ℂ))) *
            Complex.exp (Complex.I * ((lam n).im : ℂ) * (t : ℂ))) *
            (c n * (starRingEnd ℂ (a n) * B (f n) (f n))) := by ring
      _ = c n * (starRingEnd ℂ (a n) * B (f n) (f n)) := by rw [hconj, one_mul]
  · simp [horth n m hnm]

/-- Exact `t`-dependent rescaling identity for `W(t)`:
`exp(-(α / 2) * t) • W(t) f_n = exp(I * Im(λ_n) * t) • f_n`. -/
theorem uman63_rescaled_semigroup_apply_basis (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) {f : ℕ → H}
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤)
    (lam : ℕ → ℂ) {α : ℝ} (hα : ∀ n : ℕ, (lam n).re = α / 2) (t : ℝ) (n : ℕ) :
    Complex.exp (-((α / 2 : ℝ) : ℂ) * (t : ℂ)) •
        diagExpSemigroup B f horth hnorm hspan lam t (f n) =
      Complex.exp (Complex.I * ((lam n).im : ℂ) * (t : ℂ)) • f n := by
  rw [diagExpSemigroup_apply_basis, smul_smul, ← Complex.exp_add]
  have hexp : -((α / 2 : ℝ) : ℂ) * (t : ℂ) + lam n * (t : ℂ) =
      Complex.I * ((lam n).im : ℂ) * (t : ℂ) := by
    apply Complex.ext
    · simp [hα n]
    · simp
  rw [hexp]

/-- The unitary group produced from `diagExpSemigroup` by `unitaryGroupOfSemigroup` agrees with
`diagUnitaryGroup` for all `t : ℝ`. -/
theorem uman63_unitaryGroupOfSemigroup_eq (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) (hB : B.IsSymm)
    (hind : IsIndefiniteForm B) {f : ℕ → H}
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤)
    (lam : ℕ → ℂ) {α : ℝ} (hα : ∀ n : ℕ, (lam n).re = α / 2)
    (hcont : ∃ g ∈ posVecSet B, Continuous fun t : NNReal ↦
      (B (diagExpSemigroup B f horth hnorm hspan lam t g)
        (diagExpSemigroup B f horth hnorm hspan lam t g)).re) :
    unitaryGroupOfSemigroup B hB hind
        (fun (t : NNReal) (x : H) ↦ diagExpSemigroup B f horth hnorm hspan lam t x)
        (by ext x; simp [diagExpSemigroup_zero])
        (fun s t ↦ by ext x; simp [diagExpSemigroup_add])
        (fun t ↦ diagExpSemigroup_isLinearOnPos B f horth hnorm hspan lam t)
        (fun t ↦ (uman63_forall_nonneg_bijOn_iff B hB hind horth hnorm hspan lam).mpr
          ⟨α, hα⟩ t) hcont = diagUnitaryGroup B f horth hnorm hspan lam := by
  let W : NNReal → H → H := fun t x ↦ diagExpSemigroup B f horth hnorm hspan lam t x
  let hW0 : W 0 = id := by ext x; simp [W, diagExpSemigroup_zero]
  let hWadd : ∀ s t : NNReal, W (s + t) = W s ∘ W t :=
    fun s t ↦ by ext x; simp [W, diagExpSemigroup_add]
  let hWlin := fun t : NNReal ↦ diagExpSemigroup_isLinearOnPos B f horth hnorm hspan lam t
  let hWbij := fun t : NNReal ↦
    (uman63_forall_nonneg_bijOn_iff B hB hind horth hnorm hspan lam).mpr ⟨α, hα⟩ t
  let U := unitaryGroupOfSemigroup B hB hind W hW0 hWadd hWlin hWbij hcont
  let hrate := uman63_semigroupExpRate_eq B hB hind horth hnorm hspan lam hα hcont
  have hnonneg : ∀ t : NNReal, U (t : ℝ) = diagUnitaryGroup B f horth hnorm hspan lam t := by
    intro t; ext x
    change (U (t : ℝ) : H →ₗ[ℂ] H) x =
      (diagUnitaryGroup B f horth hnorm hspan lam t : H →ₗ[ℂ] H) x
    congr 1; apply (orthogonalSpanBasis B f horth hnorm hspan).ext; intro n
    rw [orthogonalSpanBasis_apply, LinearEquiv.coe_coe, LinearEquiv.coe_coe,
      unitaryGroupOfSemigroup_nonneg_apply, hrate]
    have hext : linearExtSemigroup B hB hind W hWlin t =
        diagExpSemigroup B f horth hnorm hspan lam t :=
      linearMap_eq_of_eqOn_posVecSet B hB (isIndefiniteForm_iff.mp hind).1 fun _ hg ↦
        linearExtSemigroup_apply_mem B hB hind W hWlin t hg
    rw [hext, diagUnitaryGroup_apply_basis, Complex.ofReal_exp,
      show (-(α / 2) * (t : ℝ) : ℝ) = -(α / 2 : ℝ) * (t : ℝ) by ring,
      show ((-((α / 2 : ℝ)) * (t : ℝ) : ℝ) : ℂ) = -((α / 2 : ℝ) : ℂ) * (t : ℂ) by
        push_cast; ring]
    exact uman63_rescaled_semigroup_apply_basis B horth hnorm hspan lam hα t n
  funext t
  rcases le_or_gt 0 t with ht | ht
  · simpa [Real.coe_toNNReal t ht] using hnonneg t.toNNReal
  · have hUneg := unitaryGroupOfSemigroup_neg B hB hind W hW0 hWadd hWlin hWbij hcont (-t)
    rw [neg_neg] at hUneg
    have hnt_eq := hnonneg (-t).toNNReal
    dsimp only [U] at hnt_eq
    rw [hUneg, ← Real.coe_toNNReal (-t) (neg_nonneg.mpr ht.le), hnt_eq,
      Real.coe_toNNReal (-t) (neg_nonneg.mpr ht.le), ← diagUnitaryGroup_neg, neg_neg]

/-- Counterexample showing that omitting the time factor `t` in the first exponent of the
rescaling formula fails whenever `α ≠ 0` and `t ≠ 1`. -/
theorem uman63_ff1_literal_false (B : H →ₗ⋆[ℂ] H →ₗ[ℂ] ℂ) {f : ℕ → H}
    (horth : ∀ n m : ℕ, n ≠ m → B (f n) (f m) = 0)
    (hnorm : ∀ n : ℕ, |(B (f n) (f n)).re| = 1)
    (hspan : Submodule.span ℂ (Set.range f) = ⊤)
    (lam : ℕ → ℂ) {α : ℝ} (hα : ∀ n : ℕ, (lam n).re = α / 2)
    (hαne : α ≠ 0) {t : ℝ} (htne : t ≠ 1) (n : ℕ) :
    Complex.exp (-((α / 2 : ℝ) : ℂ)) •
        diagExpSemigroup B f horth hnorm hspan lam t (f n) ≠
      Complex.exp (Complex.I * ((lam n).im : ℂ) * (t : ℂ)) • f n := by
  intro heq
  rw [diagExpSemigroup_apply_basis, smul_smul, ← Complex.exp_add] at heq
  have hcoeff := smul_left_injective ℂ
    ((linearIndependent_of_orth_norm horth hnorm).ne_zero n) heq
  have hnorm_eq := congrArg norm hcoeff
  rw [Complex.norm_exp, Complex.norm_exp] at hnorm_eq
  have hre : (-((α / 2 : ℝ) : ℂ) + lam n * (t : ℂ)).re = -(α / 2) + (α / 2) * t := by
    simp [Complex.mul_re, hα n]
  have him : (Complex.I * ((lam n).im : ℂ) * (t : ℂ)).re = 0 := by simp
  rw [hre, him] at hnorm_eq
  have h0 := Real.exp_injective hnorm_eq
  rcases mul_eq_zero.mp (show α / 2 * (t - 1) = 0 by linarith) with h1 | h2
  · exact hαne (by linarith)
  · exact htne (sub_eq_zero.mp h2)

end ExampleUman63

section GeneralizedHarmonicOscillator

private lemma hermiteDilatedC_natDegree (n : ℕ) :
    ((TauCeti.hermiteDilated n).map (algebraMap ℝ ℂ)).natDegree = n := by
  rw [Polynomial.natDegree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)),
    Polynomial.natDegree_eq_of_degree_eq_some (TauCeti.degree_hermiteDilated n)]

private lemma hermiteDilatedC_ne_zero (n : ℕ) :
    (TauCeti.hermiteDilated n).map (algebraMap ℝ ℂ) ≠ 0 := by
  intro h0
  have hd := congrArg Polynomial.degree h0
  rw [Polynomial.degree_map_eq_of_injective (RingHom.injective (algebraMap ℝ ℂ)),
    TauCeti.degree_hermiteDilated n, Polynomial.degree_zero] at hd
  cases hd

private noncomputable def hermitePolyFactorC (n : ℕ) : Polynomial ℂ :=
  Polynomial.C (((Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ : ℝ) : ℂ) *
    (TauCeti.hermiteDilated n).map (algebraMap ℝ ℂ)

private lemma hermitePolyFactorC_eval (n : ℕ) (x : ℝ) :
    (hermitePolyFactorC n).eval (x : ℂ) =
      (((TauCeti.hermiteDilated n).eval x /
        Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi) : ℝ) : ℂ) := by
  have hev : ((TauCeti.hermiteDilated n).map (algebraMap ℝ ℂ)).eval (x : ℂ) =
      (((TauCeti.hermiteDilated n).eval x : ℝ) : ℂ) := by
    rw [Polynomial.eval_map]
    exact (Polynomial.hom_eval₂ (TauCeti.hermiteDilated n) (RingHom.id ℝ)
      (algebraMap ℝ ℂ) x).symm
  rw [hermitePolyFactorC, Polynomial.eval_mul, Polynomial.eval_C, hev]
  push_cast; ring

private lemma hermitePolyFactorC_natDegree (n : ℕ) : (hermitePolyFactorC n).natDegree = n := by
  have hc : (((Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (inv_ne_zero (TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero n))
  rw [hermitePolyFactorC, Polynomial.natDegree_C_mul hc, hermiteDilatedC_natDegree]

private lemma hermitePolyFactorC_ne_zero (n : ℕ) : hermitePolyFactorC n ≠ 0 := by
  have hc : Polynomial.C (((Real.sqrt ((n.factorial : ℝ) * Real.sqrt Real.pi))⁻¹ : ℝ) : ℂ) ≠ 0 :=
    Polynomial.C_ne_zero.mpr
      (Complex.ofReal_ne_zero.mpr (inv_ne_zero (TauCeti.sqrt_factorial_mul_sqrt_pi_ne_zero n)))
  exact mul_ne_zero hc (hermiteDilatedC_ne_zero n)

private lemma poly_mem_span_hermitePolyFactorC :
    ∀ d : ℕ, ∀ P : Polynomial ℂ, P.natDegree ≤ d →
      P ∈ Submodule.span ℂ (Set.range hermitePolyFactorC) := by
  intro d
  induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro P hdeg
    by_cases hP0 : P = 0
    · subst hP0; exact Submodule.zero_mem _
    · set n := P.natDegree
      have hQn_deg : (hermitePolyFactorC n).degree = P.degree := by
        rw [Polynomial.degree_eq_natDegree (hermitePolyFactorC_ne_zero n),
          Polynomial.degree_eq_natDegree hP0, hermitePolyFactorC_natDegree n]
      let c : ℂ := P.leadingCoeff / (hermitePolyFactorC n).leadingCoeff
      have hQlc : (hermitePolyFactorC n).leadingCoeff ≠ 0 :=
        Polynomial.leadingCoeff_ne_zero.mpr (hermitePolyFactorC_ne_zero n)
      have hcne : c ≠ 0 := div_ne_zero (Polynomial.leadingCoeff_ne_zero.mpr hP0) hQlc
      let Q : Polynomial ℂ := c • hermitePolyFactorC n
      have hQ_deg : Q.degree = P.degree := by
        rw [show Q = c • hermitePolyFactorC n from rfl, Polynomial.smul_eq_C_mul,
          Polynomial.degree_C_mul hcne, hQn_deg]
      have hQ_lc : Q.leadingCoeff = P.leadingCoeff := by
        rw [show Q = c • hermitePolyFactorC n from rfl, Polynomial.smul_eq_C_mul,
          Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, div_mul_cancel₀ _ hQlc]
      have hsub_lt : (P - Q).degree < P.degree :=
        Polynomial.degree_sub_lt_left hQ_deg.symm hP0 hQ_lc.symm
      have hsub_mem : P - Q ∈ Submodule.span ℂ (Set.range hermitePolyFactorC) := by
        by_cases hsub0 : P - Q = 0
        · rw [hsub0]; exact Submodule.zero_mem _
        · have hsub_nat : (P - Q).natDegree < n := by
            rw [Polynomial.degree_eq_natDegree hsub0, Polynomial.degree_eq_natDegree hP0] at hsub_lt
            exact Nat.cast_lt.mp hsub_lt
          exact ih (P - Q).natDegree (lt_of_lt_of_le hsub_nat hdeg) (P - Q) le_rfl
      have hQ_mem : Q ∈ Submodule.span ℂ (Set.range hermitePolyFactorC) :=
        Submodule.smul_mem _ c (Submodule.subset_span ⟨n, rfl⟩)
      simpa only [sub_add_cancel] using Submodule.add_mem _ hsub_mem hQ_mem

/-- The `n`-th Hermite function as a complex-valued Schwartz function in `𝓢(ℝ, ℂ)`. -/
def hermiteSchwartzMapC (n : ℕ) : 𝓢(ℝ, ℂ) :=
  (TauCeti.hermiteSchwartzMap n).postcompCLM Complex.ofRealCLM

theorem hermiteSchwartzMapC_def (n : ℕ) :
    hermiteSchwartzMapC n = (TauCeti.hermiteSchwartzMap n).postcompCLM Complex.ofRealCLM := by
  rw [hermiteSchwartzMapC]

@[simp]
theorem hermiteSchwartzMapC_apply (n : ℕ) (x : ℝ) :
    hermiteSchwartzMapC n x = (TauCeti.hermiteFunction n x : ℂ) := by
  rw [hermiteSchwartzMapC_def, SchwartzMap.postcompCLM_apply, Complex.ofRealCLM_apply,
    TauCeti.hermiteSchwartzMap_apply]

theorem hermiteSchwartzMapC_neg (n : ℕ) (x : ℝ) :
    hermiteSchwartzMapC n (-x) = (-1 : ℂ) ^ n * hermiteSchwartzMapC n x := by
  rw [hermiteSchwartzMapC_apply, hermiteSchwartzMapC_apply, TauCeti.hermiteFunction_neg]
  push_cast; rfl

@[simp]
theorem hermiteSchwartzMapC_toLp (n : ℕ) :
    (hermiteSchwartzMapC n).toLp 2 (volume : Measure ℝ) = TauCeti.hermiteFunctionLp ℂ n := by
  apply Lp.ext
  filter_upwards [(hermiteSchwartzMapC n).coeFn_toLp 2 volume,
    TauCeti.coeFn_hermiteFunctionLp (𝕜 := ℂ) n] with x h1 h2
  rw [h1, h2, hermiteSchwartzMapC_apply]; rfl

@[simp]
theorem paritySchwartz_hermiteSchwartzMapC (n : ℕ) :
    paritySchwartz (hermiteSchwartzMapC n) = (-1 : ℂ) ^ n • hermiteSchwartzMapC n := by
  ext x; simp

@[simp]
theorem paritySchwartz_toLp (f : 𝓢(ℝ, ℂ)) :
    (paritySchwartz f).toLp 2 (volume : Measure ℝ) =
      TauCeti.l2Reflect (f.toLp 2 (volume : Measure ℝ)) := by
  apply Lp.ext
  have hneg :=
    (Measure.measurePreserving_neg (volume : Measure ℝ)).quasiMeasurePreserving.ae_eq_comp
      (f.coeFn_toLp 2 volume)
  filter_upwards [(paritySchwartz f).coeFn_toLp 2 volume,
    TauCeti.coeFn_l2Reflect_ae (f.toLp 2 (volume : Measure ℝ)), hneg] with x h1 h2 h3
  rw [h1, h2]; simp only [Function.comp_apply] at h3; rw [h3, paritySchwartz_apply]

theorem ptSchwartzForm_eq_inner_toLp (f g : 𝓢(ℝ, ℂ)) :
    ptSchwartzForm f g = ⟪(paritySchwartz f).toLp 2 volume, g.toLp 2 volume⟫_ℂ :=
  ptSchwartzForm_eq_l2_inner_parity f g

theorem ptSchwartzForm_eq_integral (f g : 𝓢(ℝ, ℂ)) :
    ptSchwartzForm f g = ∫ x : ℝ, starRingEnd ℂ (f (-x)) * g x :=
  ptSchwartzForm_apply f g

theorem ptSchwartzForm_hermite (n m : ℕ) :
    ptSchwartzForm (hermiteSchwartzMapC n) (hermiteSchwartzMapC m) =
      if n = m then (-1 : ℂ) ^ n else 0 := by
  rw [ptSchwartzForm_eq_inner_toLp, paritySchwartz_hermiteSchwartzMapC,
    ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ) (F := ℂ) (p := 2) (μ := volume),
    map_smul, SchwartzMap.toLpCLM_apply,
    inner_smul_left, hermiteSchwartzMapC_toLp, hermiteSchwartzMapC_toLp,
    TauCeti.inner_hermiteFunctionLp,
    show starRingEnd ℂ ((-1 : ℂ) ^ n) = (-1 : ℂ) ^ n by rw [map_pow, map_neg, map_one]]
  split_ifs <;> simp

/-- The linear subspace `H_poly = span {hermiteSchwartzMapC n}` inside `𝓢(ℝ, ℂ)`. -/
def polyGaussianSpace : Submodule ℂ 𝓢(ℝ, ℂ) :=
  Submodule.span ℂ (Set.range hermiteSchwartzMapC)

theorem polyGaussianSpace_def :
    polyGaussianSpace = Submodule.span ℂ (Set.range hermiteSchwartzMapC) := by
  rw [polyGaussianSpace]

/-- The `n`-th Hermite function viewed as a vector in `polyGaussianSpace`. -/
def hermitePolyVec (n : ℕ) : polyGaussianSpace :=
  ⟨hermiteSchwartzMapC n, by rw [polyGaussianSpace_def]; exact Submodule.subset_span ⟨n, rfl⟩⟩

@[simp]
theorem hermitePolyVec_coe (n : ℕ) : (hermitePolyVec n : 𝓢(ℝ, ℂ)) = hermiteSchwartzMapC n := by
  rw [hermitePolyVec]

theorem span_range_hermitePolyVec_eq_top : Submodule.span ℂ (Set.range hermitePolyVec) = ⊤ := by
  rw [eq_top_iff]; rintro ⟨f, hf⟩ _
  rw [polyGaussianSpace_def, Finsupp.mem_span_range_iff_exists_finsupp] at hf
  obtain ⟨a, ha⟩ := hf
  have hsum : (⟨f, by
      rw [polyGaussianSpace_def, ← ha, Finsupp.sum]
      exact Submodule.sum_mem _ fun n _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)⟩ : polyGaussianSpace) =
      ∑ n ∈ a.support, a n • hermitePolyVec n := by
    ext x; simpa [Finsupp.sum] using (congrArg (fun g : 𝓢(ℝ, ℂ) ↦ g x) ha).symm
  rw [hsum]
  exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

/-- Characterization `H_poly = {P(x) * exp(-x² / 2) | P : Polynomial ℂ}`. -/
theorem mem_polyGaussianSpace_iff_poly_mul_gaussian (f : 𝓢(ℝ, ℂ)) :
    f ∈ polyGaussianSpace ↔
      ∃ P : Polynomial ℂ, ∀ x : ℝ, f x = P.eval (x : ℂ) * Complex.exp (-(x ^ 2 / 2 : ℝ)) := by
  constructor
  · intro hf
    rw [polyGaussianSpace_def] at hf
    induction hf using Submodule.span_induction with
    | mem g hg =>
      rcases hg with ⟨n, rfl⟩
      refine ⟨hermitePolyFactorC n, fun x ↦ ?_⟩
      rw [hermiteSchwartzMapC_apply, TauCeti.hermiteFunction_def, ← TauCeti.eval_hermiteDilated,
        hermitePolyFactorC_eval]
      push_cast; ring
    | zero => exact ⟨0, fun _ ↦ by simp⟩
    | add _ _ _ _ ih₁ ih₂ =>
      obtain ⟨P₁, hP₁⟩ := ih₁; obtain ⟨P₂, hP₂⟩ := ih₂
      exact ⟨P₁ + P₂, fun x ↦ by simp [hP₁ x, hP₂ x, add_mul]⟩
    | smul c _ _ ih =>
      obtain ⟨P, hP⟩ := ih
      exact ⟨Polynomial.C c * P, fun x ↦ by simp [hP x, mul_assoc]⟩
  · rintro ⟨P, hP⟩
    have hmem := poly_mem_span_hermitePolyFactorC P.natDegree P le_rfl
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hmem
    obtain ⟨a, ha⟩ := hmem
    have hfeq : f = ∑ n ∈ a.support, a n • hermiteSchwartzMapC n := by
      ext x
      rw [hP x, ← ha, Finsupp.sum, ← Polynomial.coe_evalRingHom (x : ℂ),
        map_sum (Polynomial.evalRingHom (x : ℂ))]
      simp only [Polynomial.coe_evalRingHom, Finset.sum_mul, sum_apply, smul_apply, smul_eq_mul,
        Polynomial.eval_smul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [hermitePolyFactorC_eval, hermiteSchwartzMapC_apply, TauCeti.hermiteFunction_def,
        ← TauCeti.eval_hermiteDilated]
      push_cast; ring
    rw [hfeq, polyGaussianSpace_def]
    exact Submodule.sum_mem _ fun n _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)

/-- Restriction of the $\mathcal{PT}$-form to `polyGaussianSpace`. -/
def ptPolyForm : polyGaussianSpace →ₗ⋆[ℂ] polyGaussianSpace →ₗ[ℂ] ℂ :=
  LinearMap.mk₂'ₛₗ (starRingEnd ℂ) (RingHom.id ℂ)
    (fun f g ↦ ptSchwartzForm f.1 g.1)
    (fun f₁ f₂ g ↦ by rw [Submodule.coe_add, map_add, LinearMap.add_apply])
    (fun c f g ↦ by simp only [Submodule.coe_smul, map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul])
    (fun _ _ _ ↦ map_add _ _ _)
    (fun _ _ _ ↦ by simp only [Submodule.coe_smul, map_smul, smul_eq_mul, RingHom.id_apply])

theorem ptPolyForm_apply (f g : polyGaussianSpace) :
    ptPolyForm f g = ptSchwartzForm f.1 g.1 := by
  rw [ptPolyForm]; rfl

theorem ptPolyForm_isSymm : ptPolyForm.IsSymm :=
  ⟨fun f g ↦ by simp only [ptPolyForm_apply, ptSchwartzForm_isSymm.eq]⟩

@[simp]
theorem ptPolyForm_hermite (n m : ℕ) :
    ptPolyForm (hermitePolyVec n) (hermitePolyVec m) = if n = m then (-1 : ℂ) ^ n else 0 := by
  rw [ptPolyForm_apply, hermitePolyVec_coe, hermitePolyVec_coe, ptSchwartzForm_hermite]

theorem ptPolyForm_isIndefinite : IsIndefiniteForm ptPolyForm := by
  rw [isIndefiniteForm_iff]
  refine ⟨⟨hermitePolyVec 0, ?_⟩, ⟨hermitePolyVec 1, ?_⟩⟩
  · simp [mem_posVecSet_iff]
  · simp [mem_negVecSet_iff]

theorem ptPolyForm_isNondegenerate : IsNondegenerateForm ptPolyForm :=
  isNondegenerateForm_of_orthogonal_span ptPolyForm
    (fun n m hnm ↦ by rw [ptPolyForm_hermite]; simp [hnm])
    (fun n ↦ by
      rw [ptPolyForm_hermite]
      simp only [↓reduceIte]
      have hre : ((-1 : ℂ) ^ n).re = (-1 : ℝ) ^ n := by norm_cast
      rw [hre, abs_pow, abs_neg, abs_one, one_pow])
    span_range_hermitePolyVec_eq_top

/-- Restriction of `paritySchwartz` to `polyGaussianSpace`. -/
def parityPoly : polyGaussianSpace →ₗ[ℂ] polyGaussianSpace where
  toFun f := ⟨paritySchwartz f.1, by
    rcases f with ⟨f, hf⟩
    rw [polyGaussianSpace_def] at hf
    exact Submodule.span_induction (p := fun g _ ↦ paritySchwartz g ∈ polyGaussianSpace)
      (mem := fun g hg ↦ by
        rcases hg with ⟨n, rfl⟩
        rw [paritySchwartz_hermiteSchwartzMapC, polyGaussianSpace_def]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩))
      (zero := by simp)
      (add := fun x y _ _ h₁ h₂ ↦ by rw [map_add]; exact Submodule.add_mem _ h₁ h₂)
      (smul := fun c x _ h₁ ↦ by rw [map_smul]; exact Submodule.smul_mem _ c h₁)
      hf⟩
  map_add' _ _ := Subtype.ext (map_add paritySchwartz _ _)
  map_smul' c _ := Subtype.ext (map_smul paritySchwartz c _)

@[simp]
theorem parityPoly_coe (f : polyGaussianSpace) :
    (parityPoly f : 𝓢(ℝ, ℂ)) = paritySchwartz f.1 := by rw [parityPoly]; rfl

@[simp]
theorem parityPoly_involutive (f : polyGaussianSpace) : parityPoly (parityPoly f) = f :=
  Subtype.ext (paritySchwartz_involutive f.1)

@[simp]
theorem parityPoly_hermitePolyVec (n : ℕ) :
    parityPoly (hermitePolyVec n) = (-1 : ℂ) ^ n • hermitePolyVec n :=
  Subtype.ext (paritySchwartz_hermiteSchwartzMapC n)

/-- Even functions inside `polyGaussianSpace`. -/
def evenPolySub : Submodule ℂ polyGaussianSpace := LinearMap.ker (LinearMap.id - parityPoly)

/-- Odd functions inside `polyGaussianSpace`. -/
def oddPolySub : Submodule ℂ polyGaussianSpace := LinearMap.ker (LinearMap.id + parityPoly)

theorem mem_evenPolySub_iff (f : polyGaussianSpace) : f ∈ evenPolySub ↔ parityPoly f = f := by
  rw [evenPolySub, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply, sub_eq_zero,
    eq_comm]

theorem mem_oddPolySub_iff (f : polyGaussianSpace) : f ∈ oddPolySub ↔ parityPoly f = -f := by
  rw [oddPolySub, LinearMap.mem_ker, LinearMap.add_apply, LinearMap.id_apply,
    add_eq_zero_iff_eq_neg]
  exact eq_comm.trans neg_eq_iff_eq_neg

theorem mem_evenPolySub_iff_pointwise (f : polyGaussianSpace) :
    f ∈ evenPolySub ↔ ∀ x : ℝ, f.1 (-x) = f.1 x := by
  rw [mem_evenPolySub_iff, Subtype.ext_iff, parityPoly_coe, SchwartzMap.ext_iff]
  simp only [paritySchwartz_apply]

theorem mem_oddPolySub_iff_pointwise (f : polyGaussianSpace) :
    f ∈ oddPolySub ↔ ∀ x : ℝ, f.1 (-x) = -f.1 x := by
  rw [mem_oddPolySub_iff, Subtype.ext_iff, parityPoly_coe, Submodule.coe_neg, SchwartzMap.ext_iff]
  simp only [paritySchwartz_apply, neg_apply]

private lemma poly_toLp_ne_zero {f : polyGaussianSpace} (hf : f ≠ 0) :
    f.1.toLp 2 (volume : Measure ℝ) ≠ 0 := fun h0 ↦
  hf (Subtype.ext ((SchwartzMap.injective_toLp 2 (volume : Measure ℝ))
    (h0.trans (map_zero (SchwartzMap.toLpCLM ℂ ℂ 2 (volume : Measure ℝ))).symm)))

private lemma parityPoly_split (f : polyGaussianSpace) :
    f = ((2 : ℂ)⁻¹) • (f + parityPoly f) + ((2 : ℂ)⁻¹) • (f - parityPoly f) := by
  rw [← smul_add, show (f + parityPoly f) + (f - parityPoly f) = (2 : ℂ) • f by
      rw [two_smul]; abel,
    smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

private lemma half_add_parityPoly_mem (f : polyGaussianSpace) :
    ((2 : ℂ)⁻¹) • (f + parityPoly f) ∈ evenPolySub := by
  rw [mem_evenPolySub_iff, map_smul, map_add, parityPoly_involutive, add_comm]

private lemma half_sub_parityPoly_mem (f : polyGaussianSpace) :
    ((2 : ℂ)⁻¹) • (f - parityPoly f) ∈ oddPolySub := by
  rw [mem_oddPolySub_iff, map_smul, map_sub, parityPoly_involutive, ← smul_neg, neg_sub]

/-- The even/odd fundamental decomposition `H_poly = L_+ [⊕] L_-` (`J_L = parityPoly`). -/
def evenOddDecomp : FundamentalDecomp ptPolyForm where
  posSub := evenPolySub
  negSub := oddPolySub
  pos_pos := by
    rw [isPositiveSubspace_iff]
    intro f hf hne
    have hform : ptPolyForm f f = ⟪f.1.toLp 2 volume, f.1.toLp 2 volume⟫_ℂ := by
      rw [ptPolyForm_apply, ptSchwartzForm_eq_inner_toLp, ← parityPoly_coe,
        (mem_evenPolySub_iff f).mp hf]
    have hre : (ptPolyForm f f).re = ‖f.1.toLp 2 (volume : Measure ℝ)‖ ^ 2 := by
      rw [hform, inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hre]; exact sq_pos_of_pos (norm_pos_iff.mpr (poly_toLp_ne_zero hne))
  neg_neg := by
    rw [isNegativeSubspace_iff]
    intro f hf hne
    have hform : ptPolyForm f f = -⟪f.1.toLp 2 volume, f.1.toLp 2 volume⟫_ℂ := by
      rw [ptPolyForm_apply, ptSchwartzForm_eq_inner_toLp, ← parityPoly_coe,
        (mem_oddPolySub_iff f).mp hf, Submodule.coe_neg,
        show (-f.1).toLp 2 (volume : Measure ℝ) = -f.1.toLp 2 volume from rfl, inner_neg_left]
    have hre : (ptPolyForm f f).re = -‖f.1.toLp 2 (volume : Measure ℝ)‖ ^ 2 := by
      rw [hform, Complex.neg_re, inner_self_eq_norm_sq_to_K]; norm_cast
    rw [hre]; exact neg_lt_zero.mpr (sq_pos_of_pos (norm_pos_iff.mpr (poly_toLp_ne_zero hne)))
  ortho := by
    intro f hf g hg
    have h1 : ptPolyForm f g = ⟪f.1.toLp 2 volume, g.1.toLp 2 volume⟫_ℂ := by
      rw [ptPolyForm_apply, ptSchwartzForm_eq_inner_toLp, ← parityPoly_coe,
        (mem_evenPolySub_iff f).mp hf]
    have h2 : ptPolyForm f g = -⟪f.1.toLp 2 volume, g.1.toLp 2 volume⟫_ℂ := by
      rw [← ptPolyForm_isSymm.eq g f, ptPolyForm_apply, ptSchwartzForm_eq_inner_toLp,
        ← parityPoly_coe, (mem_oddPolySub_iff g).mp hg, Submodule.coe_neg,
        show (-g.1).toLp 2 (volume : Measure ℝ) = -g.1.toLp 2 volume from rfl,
        inner_neg_left, map_neg, inner_conj_symm]
    have hsum0 : (2 : ℂ) * ptPolyForm f g = 0 := by linear_combination h1 + h2
    exact (mul_eq_zero.mp hsum0).resolve_left (by norm_num)
  compl := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    constructor
    · rw [eq_bot_iff]; intro f ⟨h1, h2⟩
      have he := (mem_evenPolySub_iff f).mp h1
      have ho := (mem_oddPolySub_iff f).mp h2
      have h2f : (2 : ℂ) • f = 0 := by
        rw [two_smul]
        calc f + f = parityPoly f + f := by rw [he]
          _ = -f + f := by rw [ho]
          _ = 0 := neg_add_cancel f
      exact (Submodule.mem_bot ℂ).mpr ((smul_eq_zero.mp h2f).resolve_left (by norm_num))
    · rw [eq_top_iff]; intro f _
      rw [Submodule.mem_sup]
      exact ⟨_, half_add_parityPoly_mem f, _, half_sub_parityPoly_mem f,
        (parityPoly_split f).symm⟩

theorem evenOddDecomp_posSub : evenOddDecomp.posSub = evenPolySub := by rw [evenOddDecomp]

theorem evenOddDecomp_negSub : evenOddDecomp.negSub = oddPolySub := by rw [evenOddDecomp]

theorem evenOddDecomp_toSymm_eq : evenOddDecomp.toSymm = parityPoly := by
  refine LinearMap.ext fun f ↦ ?_
  have hpos : evenOddDecomp.posProj f = (2 : ℂ)⁻¹ • (f + parityPoly f) := by
    conv_lhs => rw [parityPoly_split f]
    rw [map_add, evenOddDecomp.posProj_eq_self_of_mem (evenOddDecomp_posSub ▸
        half_add_parityPoly_mem f),
      evenOddDecomp.posProj_eq_zero_of_mem_neg (evenOddDecomp_negSub ▸
        half_sub_parityPoly_mem f), add_zero]
  have hneg : evenOddDecomp.negProj f = f - evenOddDecomp.posProj f :=
    eq_sub_of_add_eq' (evenOddDecomp.posProj_add_negProj f)
  rw [evenOddDecomp.toSymm_apply, hneg, hpos]
  have h2 : (2 : ℂ) • ((2 : ℂ)⁻¹ • (f + parityPoly f) - (f - (2 : ℂ)⁻¹ • (f + parityPoly f))) =
      (2 : ℂ) • parityPoly f := by
    simp only [smul_sub, smul_add, smul_smul,
      mul_inv_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    module
  exact smul_right_injective polyGaussianSpace (by norm_num) h2

theorem evenOddDecomp_posSub_eq_span :
    evenOddDecomp.posSub = Submodule.span ℂ (Set.range fun k : ℕ ↦ hermitePolyVec (2 * k)) := by
  refine le_antisymm ?_ ?_
  · intro f hf
    have hpar := (mem_evenPolySub_iff f).mp (evenOddDecomp_posSub ▸ hf)
    obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (span_range_hermitePolyVec_eq_top ▸ Submodule.mem_top :
        f ∈ Submodule.span ℂ (Set.range hermitePolyVec))
    have hfe : f = (2 : ℂ)⁻¹ • (f + parityPoly f) := by
      rw [hpar, ← two_smul ℂ, smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    rw [hfe, ← ha, Finsupp.sum, map_sum, ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    rw [map_smul, parityPoly_hermitePolyVec, smul_smul, ← add_smul, smul_smul]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · rw [show k + k = 2 * k by ring]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
    · have hz : (2 : ℂ)⁻¹ * (a (2 * k + 1) + a (2 * k + 1) * (-1 : ℂ) ^ (2 * k + 1)) = 0 := by
        rw [pow_add, pow_mul, neg_one_sq, one_pow, pow_one]; ring
      rw [hz, zero_smul]; exact Submodule.zero_mem _
  · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; dsimp only
    rw [evenOddDecomp_posSub, SetLike.mem_coe, mem_evenPolySub_iff, parityPoly_hermitePolyVec,
      pow_mul, neg_one_sq, one_pow, one_smul]

theorem evenOddDecomp_negSub_eq_span :
    evenOddDecomp.negSub = Submodule.span ℂ (Set.range fun k : ℕ ↦ hermitePolyVec (2 * k + 1)) := by
  refine le_antisymm ?_ ?_
  · intro f hf
    have hpar := (mem_oddPolySub_iff f).mp (evenOddDecomp_negSub ▸ hf)
    obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
      (span_range_hermitePolyVec_eq_top ▸ Submodule.mem_top :
        f ∈ Submodule.span ℂ (Set.range hermitePolyVec))
    have hfo : f = (2 : ℂ)⁻¹ • (f - parityPoly f) := by
      rw [hpar, sub_neg_eq_add, ← two_smul ℂ, smul_smul,
        inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]
    rw [hfo, ← ha, Finsupp.sum, map_sum, ← Finset.sum_sub_distrib, Finset.smul_sum]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    rw [map_smul, parityPoly_hermitePolyVec, smul_smul, ← sub_smul, smul_smul]
    rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · have hz : (2 : ℂ)⁻¹ * (a (k + k) - a (k + k) * (-1 : ℂ) ^ (k + k)) = 0 := by
        rw [← two_mul, pow_mul, neg_one_sq, one_pow]; ring
      rw [hz, zero_smul]; exact Submodule.zero_mem _
    · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; dsimp only
    rw [evenOddDecomp_negSub, SetLike.mem_coe, mem_oddPolySub_iff, parityPoly_hermitePolyVec,
      pow_add, pow_mul, neg_one_sq, one_pow, pow_one, one_mul, neg_one_smul]

@[simp]
theorem evenOddDecomp_decompInner (f g : polyGaussianSpace) :
    evenOddDecomp.decompInner f g = ⟪f.1.toLp 2 volume, g.1.toLp 2 volume⟫_ℂ := by
  rw [FundamentalDecomp.decompInner_def, evenOddDecomp_toSymm_eq, ptPolyForm_apply,
    ptSchwartzForm_eq_inner_toLp, parityPoly_coe, paritySchwartz_involutive]

@[simp]
theorem evenOddDecomp_decompNorm (f : polyGaussianSpace) :
    evenOddDecomp.decompNorm f = ‖f.1.toLp 2 (volume : Measure ℝ)‖ := by
  rw [FundamentalDecomp.decompNorm_def, evenOddDecomp_decompInner, inner_self_eq_norm_sq_to_K]
  norm_cast; exact Real.sqrt_sq (norm_nonneg _)

private def polyToLpLI :
    DecompSpace ptPolyForm_isSymm evenOddDecomp →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toFun u := u.val.1.toLp 2 volume
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' u := by
    change ‖u.val.1.toLp 2 (volume : Measure ℝ)‖ = ‖u‖
    rw [DecompSpace.norm_eq, evenOddDecomp_decompNorm]

private def decompExtToL2LI :
    DecompExt ptPolyForm_isSymm evenOddDecomp →ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) where
  toLinearMap := (polyToLpLI.toContinuousLinearMap.fromCompletion).toLinearMap
  norm_map' u := by
    refine (denseRange_decompCoe ptPolyForm_isSymm evenOddDecomp).induction ?_
      (isClosed_eq (Continuous.comp continuous_norm
        (polyToLpLI.toContinuousLinearMap.fromCompletion).continuous) continuous_norm) u
    rintro _ ⟨v, rfl⟩
    rw [decompCoe_apply]
    change ‖polyToLpLI.toContinuousLinearMap.fromCompletion
        (v : UniformSpace.Completion (DecompSpace ptPolyForm_isSymm evenOddDecomp))‖ =
      ‖(v : UniformSpace.Completion (DecompSpace ptPolyForm_isSymm evenOddDecomp))‖
    rw [ContinuousLinearMap.fromCompletion_apply_coe, UniformSpace.Completion.norm_coe]
    exact polyToLpLI.norm_map v

private theorem decompExtToL2LI_surjective : Function.Surjective decompExtToL2LI := by
  have hcomplete : IsComplete (Set.range decompExtToL2LI) := by
    rw [← Set.image_univ]
    exact (LinearIsometry.isComplete_image_iff decompExtToL2LI).mpr isComplete_univ
  have hrange : (decompExtToL2LI.toLinearMap.range : Set (Lp ℂ 2 (volume : Measure ℝ))) =
      Set.range decompExtToL2LI := by
    ext y; simp
  have hclosed : IsClosed (decompExtToL2LI.toLinearMap.range :
      Set (Lp ℂ 2 (volume : Measure ℝ))) := hrange ▸ hcomplete.isClosed
  have hspan_le : Submodule.span ℂ (Set.range (TauCeti.hermiteHilbertBasis ℂ)) ≤
      decompExtToL2LI.toLinearMap.range := by
    rw [Submodule.span_le]; rintro _ ⟨n, rfl⟩
    refine ⟨decompEmbed ptPolyForm_isSymm evenOddDecomp (hermitePolyVec n), ?_⟩
    rw [decompEmbed_apply]
    change polyToLpLI.toContinuousLinearMap.fromCompletion
        ((⟨hermitePolyVec n⟩ : DecompSpace ptPolyForm_isSymm evenOddDecomp) :
          UniformSpace.Completion (DecompSpace ptPolyForm_isSymm evenOddDecomp)) = _
    rw [ContinuousLinearMap.fromCompletion_apply_coe]
    change (hermitePolyVec n).1.toLp 2 volume = TauCeti.hermiteHilbertBasis ℂ n
    rw [hermitePolyVec_coe, hermiteSchwartzMapC_toLp, TauCeti.coe_hermiteHilbertBasis]
  have htop : decompExtToL2LI.toLinearMap.range = ⊤ := by
    rw [eq_top_iff, ← (TauCeti.hermiteHilbertBasis ℂ).dense_span]
    exact Submodule.topologicalClosure_minimal _ hspan_le hclosed
  intro y
  exact LinearMap.mem_range.mp (htop ▸ Submodule.mem_top)

/-- Canonical unitary equivalence identifying `DecompExt ptPolyForm_isSymm evenOddDecomp`
with `Lp ℂ 2 (volume : Measure ℝ)`. -/
def qhoDecompExtEquivL2 :
    DecompExt ptPolyForm_isSymm evenOddDecomp ≃ₗᵢ[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  LinearIsometryEquiv.ofSurjective decompExtToL2LI decompExtToL2LI_surjective

@[simp]
theorem qhoDecompExtEquivL2_decompEmbed (f : polyGaussianSpace) :
    qhoDecompExtEquivL2 (decompEmbed ptPolyForm_isSymm evenOddDecomp f) =
      f.1.toLp 2 (volume : Measure ℝ) := by
  change decompExtToL2LI (decompEmbed ptPolyForm_isSymm evenOddDecomp f) = _
  rw [decompEmbed_apply]
  change polyToLpLI.toContinuousLinearMap.fromCompletion
      ((⟨f⟩ : DecompSpace ptPolyForm_isSymm evenOddDecomp) :
        UniformSpace.Completion (DecompSpace ptPolyForm_isSymm evenOddDecomp)) = _
  rw [ContinuousLinearMap.fromCompletion_apply_coe]; rfl

private theorem ptPolyForm_orth :
    ∀ n m : ℕ, n ≠ m → ptPolyForm (hermitePolyVec n) (hermitePolyVec m) = 0 :=
  fun n m hnm ↦ by rw [ptPolyForm_hermite]; simp [hnm]

private theorem ptPolyForm_unit_norm :
    ∀ n : ℕ, |(ptPolyForm (hermitePolyVec n) (hermitePolyVec n)).re| = 1 :=
  fun n ↦ by
    rw [ptPolyForm_hermite]
    simp only [↓reduceIte]
    have hre : ((-1 : ℂ) ^ n).re = (-1 : ℝ) ^ n := by norm_cast
    rw [hre, abs_pow, abs_neg, abs_one, one_pow]

/-- Diagonal semigroup `W(t) f_n = exp (λ_n t) f_n` on `polyGaussianSpace`. -/
def qhoSemigroup (lam : ℕ → ℂ) (t : ℝ) : polyGaussianSpace →ₗ[ℂ] polyGaussianSpace :=
  diagExpSemigroup ptPolyForm hermitePolyVec ptPolyForm_orth ptPolyForm_unit_norm
    span_range_hermitePolyVec_eq_top lam t

@[simp]
theorem qhoSemigroup_hermite (lam : ℕ → ℂ) (t : ℝ) (n : ℕ) :
    qhoSemigroup lam t (hermitePolyVec n) = Complex.exp (lam n * (t : ℂ)) • hermitePolyVec n :=
  diagExpSemigroup_apply_basis ptPolyForm hermitePolyVec ptPolyForm_orth ptPolyForm_unit_norm
    span_range_hermitePolyVec_eq_top lam t n

theorem qhoSemigroup_bijOn_posVecSet_iff (lam : ℕ → ℂ) (t : ℝ) :
    Set.BijOn (qhoSemigroup lam t) (posVecSet ptPolyForm) (posVecSet ptPolyForm) ↔
      ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, Real.exp ((lam n).re * t) = c :=
  uman63_bijOn_posVecSet_iff ptPolyForm ptPolyForm_isSymm ptPolyForm_isIndefinite
    ptPolyForm_orth ptPolyForm_unit_norm span_range_hermitePolyVec_eq_top lam t

theorem qhoSemigroup_posScale_eq (lam : ℕ → ℂ) {α : ℝ} (hα : ∀ n : ℕ, (lam n).re = α / 2)
    (t : ℝ) : posScale ptPolyForm (qhoSemigroup lam t) = Real.exp (α * t) :=
  uman63_posScale_eq ptPolyForm ptPolyForm_isSymm ptPolyForm_isIndefinite
    ptPolyForm_orth ptPolyForm_unit_norm span_range_hermitePolyVec_eq_top lam hα t

/-- The $\mathcal{PT}$-unitary group `U(t) f_n = exp (i * Im(λ_n) * t) f_n` on
`polyGaussianSpace`. -/
def qhoUnitaryGroup (lam : ℕ → ℂ) (t : ℝ) : polyGaussianSpace ≃ₗ[ℂ] polyGaussianSpace :=
  diagUnitaryGroup ptPolyForm hermitePolyVec ptPolyForm_orth ptPolyForm_unit_norm
    span_range_hermitePolyVec_eq_top lam t

@[simp]
theorem qhoUnitaryGroup_hermite (lam : ℕ → ℂ) (t : ℝ) (n : ℕ) :
    qhoUnitaryGroup lam t (hermitePolyVec n) =
      Complex.exp (Complex.I * ((lam n).im : ℂ) * (t : ℂ)) • hermitePolyVec n :=
  diagUnitaryGroup_apply_basis ptPolyForm hermitePolyVec ptPolyForm_orth ptPolyForm_unit_norm
    span_range_hermitePolyVec_eq_top lam t n

theorem qhoUnitaryGroup_isFormUnitary (lam : ℕ → ℂ) (t : ℝ) :
    IsFormUnitary ptPolyForm (qhoUnitaryGroup lam t : polyGaussianSpace →ₗ[ℂ] polyGaussianSpace) :=
  diagUnitaryGroup_isFormUnitary ptPolyForm ptPolyForm_orth ptPolyForm_unit_norm
    span_range_hermitePolyVec_eq_top lam t

private lemma qhoUnitaryGroup_map_span (lam : ℕ → ℂ) (t : ℝ) (idx : ℕ → ℕ) :
    Submodule.map (qhoUnitaryGroup lam t : polyGaussianSpace →ₗ[ℂ] polyGaussianSpace)
      (Submodule.span ℂ (Set.range fun k ↦ hermitePolyVec (idx k))) =
    Submodule.span ℂ (Set.range fun k ↦ hermitePolyVec (idx k)) := by
  rw [Submodule.map_span]
  refine le_antisymm ?_ ?_
  · rw [Submodule.span_le]; rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    simp only [LinearEquiv.coe_coe, qhoUnitaryGroup_hermite]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · rw [Submodule.span_le]; rintro _ ⟨k, rfl⟩; dsimp only
    let z := Complex.exp (-(Complex.I * ((lam (idx k)).im : ℂ) * (t : ℂ)))
    have hmem : (qhoUnitaryGroup lam t : polyGaussianSpace →ₗ[ℂ] polyGaussianSpace)
        (hermitePolyVec (idx k)) ∈
        Submodule.span ℂ ((qhoUnitaryGroup lam t : polyGaussianSpace →ₗ[ℂ] polyGaussianSpace) ''
          Set.range fun j ↦ hermitePolyVec (idx j)) :=
      Submodule.subset_span ⟨hermitePolyVec (idx k), ⟨k, rfl⟩, rfl⟩
    have hz := Submodule.smul_mem _ z hmem
    have hmap : z • (qhoUnitaryGroup lam t : polyGaussianSpace →ₗ[ℂ] polyGaussianSpace)
        (hermitePolyVec (idx k)) = hermitePolyVec (idx k) := by
      simp [z, smul_smul, ← Complex.exp_add]
    exact hmap ▸ hz

theorem qhoUnitaryGroup_preserves_evenPolySub (lam : ℕ → ℂ) (t : ℝ) :
    Submodule.map (qhoUnitaryGroup lam t : polyGaussianSpace →ₗ[ℂ] polyGaussianSpace)
      evenOddDecomp.posSub = evenOddDecomp.posSub := by
  rw [evenOddDecomp_posSub_eq_span]; exact qhoUnitaryGroup_map_span lam t (fun k ↦ 2 * k)

theorem qhoUnitaryGroup_preserves_oddPolySub (lam : ℕ → ℂ) (t : ℝ) :
    Submodule.map (qhoUnitaryGroup lam t : polyGaussianSpace →ₗ[ℂ] polyGaussianSpace)
      evenOddDecomp.negSub = evenOddDecomp.negSub := by
  rw [evenOddDecomp_negSub_eq_span]; exact qhoUnitaryGroup_map_span lam t (fun k ↦ 2 * k + 1)

/-- Time-evolved fundamental decomposition `L_t = U(t) L_+ [⊕] U(t) L_-` for the QHO. -/
def qhoEvolvedDecomp (lam : ℕ → ℂ) (t : ℝ) : FundamentalDecomp ptPolyForm where
  posSub := Submodule.map (qhoUnitaryGroup lam t : polyGaussianSpace →ₗ[ℂ] polyGaussianSpace)
    evenOddDecomp.posSub
  negSub := Submodule.map (qhoUnitaryGroup lam t : polyGaussianSpace →ₗ[ℂ] polyGaussianSpace)
    evenOddDecomp.negSub
  pos_pos := by rw [qhoUnitaryGroup_preserves_evenPolySub]; exact evenOddDecomp.pos_pos
  neg_neg := by rw [qhoUnitaryGroup_preserves_oddPolySub]; exact evenOddDecomp.neg_neg
  ortho := by
    rw [qhoUnitaryGroup_preserves_evenPolySub, qhoUnitaryGroup_preserves_oddPolySub]
    exact evenOddDecomp.ortho
  compl := by
    rw [qhoUnitaryGroup_preserves_evenPolySub, qhoUnitaryGroup_preserves_oddPolySub]
    exact evenOddDecomp.compl

theorem qhoEvolvedDecomp_eq (lam : ℕ → ℂ) (t : ℝ) :
    qhoEvolvedDecomp lam t = evenOddDecomp :=
  FundamentalDecomp.ext (qhoUnitaryGroup_preserves_evenPolySub lam t)
    (qhoUnitaryGroup_preserves_oddPolySub lam t)

theorem qhoEvolvedDecomp_toSymm_eq (lam : ℕ → ℂ) (t : ℝ) :
    (qhoEvolvedDecomp lam t).toSymm = parityPoly := by
  rw [qhoEvolvedDecomp_eq, evenOddDecomp_toSymm_eq]

/-- Uniform boundedness (`c = 1`) of all time-evolved fundamental symmetries `J_t = P` on
`polyGaussianSpace`. -/
theorem qhoEvolvedDecomp_toSymm_uniformBound (lam : ℕ → ℂ) (t : ℝ) (f : polyGaussianSpace) :
    evenOddDecomp.decompNorm ((qhoEvolvedDecomp lam t).toSymm f) ≤
      1 * evenOddDecomp.decompNorm f := by
  rw [qhoEvolvedDecomp_eq, evenOddDecomp.decompNorm_toSymm ptPolyForm_isSymm, one_mul]

/-- The unitary strongly continuous one-parameter group on `Lp ℂ 2 (volume : Measure ℝ)`
extending `qhoUnitaryGroup lam`. -/
def qhoUnitaryGroupL2 (lam : ℕ → ℂ) :
    TauCeti.Semigroups.StronglyContinuousGroup (Lp ℂ 2 (volume : Measure ℝ)) :=
  TauCeti.ProjValMeasure.pvmUnitaryGroup
    (TauCeti.ProjValMeasure.eigenbasisPVM (TauCeti.hermiteHilbertBasis ℂ) fun n : ℕ ↦ (lam n).im)

theorem qhoUnitaryGroupL2_def (lam : ℕ → ℂ) :
    qhoUnitaryGroupL2 lam =
      TauCeti.ProjValMeasure.pvmUnitaryGroup
        (TauCeti.ProjValMeasure.eigenbasisPVM (TauCeti.hermiteHilbertBasis ℂ)
          fun n : ℕ ↦ (lam n).im) := by
  rw [qhoUnitaryGroupL2]

theorem qhoUnitaryGroupL2_apply (lam : ℕ → ℂ) (t : ℝ) (x : Lp ℂ 2 (volume : Measure ℝ)) :
    qhoUnitaryGroupL2 lam t x =
      (TauCeti.ProjValMeasure.eigenbasisPVM (TauCeti.hermiteHilbertBasis ℂ)
        fun n : ℕ ↦ (lam n).im).integral (TauCeti.ProjValMeasure.expISymbol t) x :=
  TauCeti.ProjValMeasure.pvmUnitaryGroup_apply _ t x

theorem qhoUnitaryGroupL2_isUnitary (lam : ℕ → ℂ) : (qhoUnitaryGroupL2 lam).IsUnitary :=
  TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _

@[simp]
theorem qhoUnitaryGroupL2_apply_hermiteFunctionLp (lam : ℕ → ℂ) (t : ℝ) (n : ℕ) :
    qhoUnitaryGroupL2 lam t (TauCeti.hermiteFunctionLp ℂ n) =
      Complex.exp (Complex.I * (t : ℂ) * ((lam n).im : ℂ)) • TauCeti.hermiteFunctionLp ℂ n := by
  rw [qhoUnitaryGroupL2_apply]
  have h := TauCeti.ProjValMeasure.integral_eigenbasisPVM_basis (TauCeti.hermiteHilbertBasis ℂ)
    (fun k : ℕ ↦ (lam k).im) (TauCeti.ProjValMeasure.expISymbol t) n
  rw [TauCeti.coe_hermiteHilbertBasis, TauCeti.ProjValMeasure.expISymbol_apply] at h
  exact h

theorem qhoUnitaryGroupL2_extends_qhoUnitaryGroup (lam : ℕ → ℂ) (t : ℝ)
    (f : polyGaussianSpace) :
    qhoUnitaryGroupL2 lam t (f.1.toLp 2 (volume : Measure ℝ)) =
      (qhoUnitaryGroup lam t f).1.toLp 2 (volume : Measure ℝ) := by
  obtain ⟨a, ha⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (span_range_hermitePolyVec_eq_top ▸ Submodule.mem_top :
      f ∈ Submodule.span ℂ (Set.range hermitePolyVec))
  rw [← ha, Finsupp.sum]
  have hL : (∑ n ∈ a.support, a n • hermitePolyVec n).1.toLp 2 (volume : Measure ℝ) =
      ∑ n ∈ a.support, a n • (hermitePolyVec n).1.toLp 2 volume := by
    simp only [Submodule.coe_sum, Submodule.coe_smul, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ),
      map_sum, map_smul]
  have hR : (∑ n ∈ a.support, qhoUnitaryGroup lam t (a n • hermitePolyVec n)).1.toLp 2
      (volume : Measure ℝ) =
      ∑ n ∈ a.support, (qhoUnitaryGroup lam t (a n • hermitePolyVec n)).1.toLp 2 volume := by
    simp only [Submodule.coe_sum, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_sum]
  rw [hL, map_sum, map_sum, hR]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hsmul : qhoUnitaryGroupL2 lam t (a n • (hermitePolyVec n).1.toLp 2 volume) =
      a n • qhoUnitaryGroupL2 lam t ((hermitePolyVec n).1.toLp 2 volume) :=
    (qhoUnitaryGroupL2_isUnitary lam).map_smul t (a n) _
  rw [hsmul]
  have h1 : qhoUnitaryGroupL2 lam t ((hermitePolyVec n).1.toLp 2 volume) =
      Complex.exp (Complex.I * (t : ℂ) * ((lam n).im : ℂ)) • TauCeti.hermiteFunctionLp ℂ n := by
    rw [hermitePolyVec_coe, hermiteSchwartzMapC_toLp, qhoUnitaryGroupL2_apply_hermiteFunctionLp]
  have h2 : (qhoUnitaryGroup lam t (a n • hermitePolyVec n)).1.toLp 2 volume =
      (a n * Complex.exp (Complex.I * ((lam n).im : ℂ) * (t : ℂ))) •
        TauCeti.hermiteFunctionLp ℂ n := by
    rw [map_smul, qhoUnitaryGroup_hermite, Submodule.coe_smul, Submodule.coe_smul,
      hermitePolyVec_coe, ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_smul, map_smul,
      SchwartzMap.toLpCLM_apply, hermiteSchwartzMapC_toLp, smul_smul]
  rw [h1, h2, smul_smul]
  congr 1; ring

theorem qhoUnitaryGroupL2_unique_extension (lam : ℕ → ℂ) (t : ℝ)
    {T : Lp ℂ 2 (volume : Measure ℝ) →L[ℝ] Lp ℂ 2 (volume : Measure ℝ)}
    (hT : ∀ f : polyGaussianSpace,
      T (f.1.toLp 2 (volume : Measure ℝ)) =
        (qhoUnitaryGroup lam t f).1.toLp 2 (volume : Measure ℝ)) :
    T = qhoUnitaryGroupL2 lam t := by
  apply ContinuousLinearMap.ext
  intro x
  let S : Set (Lp ℂ 2 (volume : Measure ℝ)) := {y | T y = qhoUnitaryGroupL2 lam t y}
  have hS_closed : IsClosed S := isClosed_eq T.continuous (qhoUnitaryGroupL2 lam t).continuous
  have hspan_sub :
      (Submodule.span ℂ (Set.range (TauCeti.hermiteHilbertBasis ℂ)) :
        Set (Lp ℂ 2 (volume : Measure ℝ))) ⊆ S := by
    intro y hy
    rw [SetLike.mem_coe, Finsupp.mem_span_range_iff_exists_finsupp] at hy
    obtain ⟨a, rfl⟩ := hy
    change T (∑ n ∈ a.support, a n • TauCeti.hermiteHilbertBasis ℂ n) =
      qhoUnitaryGroupL2 lam t (∑ n ∈ a.support, a n • TauCeti.hermiteHilbertBasis ℂ n)
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hn : a n • TauCeti.hermiteHilbertBasis ℂ n =
        ((a n • hermitePolyVec n).1).toLp 2 (volume : Measure ℝ) := by
      rw [Submodule.coe_smul, hermitePolyVec_coe, TauCeti.coe_hermiteHilbertBasis,
        ← SchwartzMap.toLpCLM_apply (𝕜 := ℂ), map_smul, SchwartzMap.toLpCLM_apply,
        hermiteSchwartzMapC_toLp]
    rw [hn, hT, qhoUnitaryGroupL2_extends_qhoUnitaryGroup]
  have hcl : closure (Submodule.span ℂ (Set.range (TauCeti.hermiteHilbertBasis ℂ)) :
      Set (Lp ℂ 2 (volume : Measure ℝ))) = Set.univ := by
    have h1 := congrArg SetLike.coe (TauCeti.hermiteHilbertBasis ℂ).dense_span
    simpa [Submodule.topologicalClosure_coe] using h1
  exact (hcl ▸ hS_closed.closure_subset_iff.mpr hspan_sub) (Set.mem_univ x)

/-- Unitary identification with `DecompExt`: `qhoDecompExtEquivL2` intertwines
`qhoUnitaryGroupL2` with the continuous extension of `qhoUnitaryGroup` on `DecompExt`. -/
theorem qhoDecompExtEquivL2_qhoUnitaryGroup_eq (lam : ℕ → ℂ) (t : ℝ)
    {Uext : DecompExt ptPolyForm_isSymm evenOddDecomp →L[ℂ]
      DecompExt ptPolyForm_isSymm evenOddDecomp}
    (hUext : ∀ f : polyGaussianSpace,
      Uext (decompEmbed ptPolyForm_isSymm evenOddDecomp f) =
        decompEmbed ptPolyForm_isSymm evenOddDecomp (qhoUnitaryGroup lam t f))
    (u : DecompExt ptPolyForm_isSymm evenOddDecomp) :
    qhoDecompExtEquivL2 (Uext u) = qhoUnitaryGroupL2 lam t (qhoDecompExtEquivL2 u) := by
  refine (denseRange_decompEmbed ptPolyForm_isSymm evenOddDecomp).induction ?_
    (isClosed_eq (qhoDecompExtEquivL2.continuous.comp Uext.continuous)
      ((qhoUnitaryGroupL2 lam t).continuous.comp qhoDecompExtEquivL2.continuous)) u
  rintro _ ⟨f, rfl⟩
  rw [hUext f, qhoDecompExtEquivL2_decompEmbed, qhoDecompExtEquivL2_decompEmbed,
    qhoUnitaryGroupL2_extends_qhoUnitaryGroup]

/-- Harmonic-oscillator eigenvalue sequence `λ_n = i (2n + 1)`. -/
def qhoEigen (n : ℕ) : ℂ := Complex.I * ((2 * n + 1 : ℝ) : ℂ)

theorem qhoEigen_re (n : ℕ) : (qhoEigen n).re = 0 := by simp [qhoEigen]

theorem qhoEigen_im (n : ℕ) : (qhoEigen n).im = (2 * n + 1 : ℝ) := by simp [qhoEigen]

/-- For `λ_n = i (2n + 1)`, the extended unitary group `qhoUnitaryGroupL2 qhoEigen` coincides with
`TauCeti.harmonicOscillatorGroup.reflect` (`t ↦ exp(+i t H)`). -/
theorem qhoUnitaryGroupL2_qhoEigen_eq_reflect :
    qhoUnitaryGroupL2 qhoEigen = TauCeti.harmonicOscillatorGroup.reflect := by
  refine TauCeti.Semigroups.StronglyContinuousGroup.ext fun t ↦ ContinuousLinearMap.ext fun x ↦ ?_
  apply (TauCeti.hermiteHilbertBasis ℂ).repr.injective
  ext j
  rw [TauCeti.hermiteHilbertBasis_repr_apply, TauCeti.hermiteHilbertBasis_repr_apply]
  have h1 : ⟪TauCeti.hermiteFunctionLp ℂ j, qhoUnitaryGroupL2 qhoEigen t x⟫_ℂ =
      Complex.exp (Complex.I * (t : ℂ) * ((2 * j + 1 : ℝ) : ℂ)) *
        ⟪TauCeti.hermiteFunctionLp ℂ j, x⟫_ℂ := by
    calc ⟪TauCeti.hermiteFunctionLp ℂ j, qhoUnitaryGroupL2 qhoEigen t x⟫_ℂ
        = ⟪qhoUnitaryGroupL2 qhoEigen (-t) (TauCeti.hermiteFunctionLp ℂ j),
            qhoUnitaryGroupL2 qhoEigen (-t) (qhoUnitaryGroupL2 qhoEigen t x)⟫_ℂ :=
          ((qhoUnitaryGroupL2_isUnitary qhoEigen).inner_map_map (-t) _ _).symm
      _ = ⟪qhoUnitaryGroupL2 qhoEigen (-t) (TauCeti.hermiteFunctionLp ℂ j), x⟫_ℂ := by
          rw [(qhoUnitaryGroupL2 qhoEigen).map_neg_apply_map_apply]
      _ = Complex.exp (Complex.I * (t : ℂ) * ((2 * j + 1 : ℝ) : ℂ)) *
            ⟪TauCeti.hermiteFunctionLp ℂ j, x⟫_ℂ := by
          rw [qhoUnitaryGroupL2_apply_hermiteFunctionLp, inner_smul_left, ← Complex.exp_conj]
          have hexp :
              starRingEnd ℂ (Complex.I * ((-t : ℝ) : ℂ) * ((qhoEigen j).im : ℂ)) =
                Complex.I * (t : ℂ) * ((2 * j + 1 : ℝ) : ℂ) := by
            rw [qhoEigen_im]
            simp only [map_mul, Complex.conj_I, Complex.ofReal_neg, map_neg, Complex.conj_ofReal]
            push_cast
            ring
          rw [hexp]
  have h2 : ⟪TauCeti.hermiteFunctionLp ℂ j, TauCeti.harmonicOscillatorGroup.reflect t x⟫_ℂ =
      Complex.exp (Complex.I * (t : ℂ) * ((2 * j + 1 : ℝ) : ℂ)) *
        ⟪TauCeti.hermiteFunctionLp ℂ j, x⟫_ℂ := by
    rw [TauCeti.Semigroups.StronglyContinuousGroup.reflect_apply,
      TauCeti.inner_hermiteFunctionLp_harmonicOscillatorGroup]
    congr 2; push_cast; ring
  exact h1.trans h2.symm

private lemma complexGenerator_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V : TauCeti.Semigroups.StronglyContinuousGroup E} (hUV : U = V)
    (hU : U.IsUnitary) (hV : V.IsUnitary) :
    U.complexGenerator hU = V.complexGenerator hV := by
  subst hUV; rfl

private lemma stoneGenerator_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {U V : TauCeti.Semigroups.StronglyContinuousGroup E} (hUV : U = V)
    (hU : U.IsUnitary) (hV : V.IsUnitary) :
    U.stoneGenerator hU = V.stoneGenerator hV := by
  subst hUV; rfl

private lemma qhoUnitaryGroupL2_qhoEigen_eq_pvm :
    qhoUnitaryGroupL2 qhoEigen =
      TauCeti.ProjValMeasure.pvmUnitaryGroup
        (TauCeti.harmonicOscillator1D.realSpectralPVM
          TauCeti.isSelfAdjoint_harmonicOscillator1D) := by
  rw [qhoUnitaryGroupL2_def, funext qhoEigen_im, TauCeti.realSpectralPVM_harmonicOscillator1D]

/-- The complex generator of `qhoUnitaryGroupL2 qhoEigen` equals
`i • TauCeti.harmonicOscillator1D`. -/
theorem qhoUnitaryGroupL2_qhoEigen_complexGenerator
    (hU : (qhoUnitaryGroupL2 qhoEigen).IsUnitary) :
    (qhoUnitaryGroupL2 qhoEigen).complexGenerator hU =
      Complex.I • TauCeti.harmonicOscillator1D := by
  rw [complexGenerator_congr qhoUnitaryGroupL2_qhoEigen_eq_pvm hU
    (TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _)]
  exact LinearPMap.complexGenerator_pvmUnitaryGroup_realSpectralPVM
    TauCeti.isSelfAdjoint_harmonicOscillator1D

/-- The Stone generator of `qhoUnitaryGroupL2 qhoEigen` equals `TauCeti.harmonicOscillator1D`. -/
theorem qhoUnitaryGroupL2_qhoEigen_stoneGenerator
    (hU : (qhoUnitaryGroupL2 qhoEigen).IsUnitary) :
    (qhoUnitaryGroupL2 qhoEigen).stoneGenerator hU = TauCeti.harmonicOscillator1D := by
  rw [stoneGenerator_congr qhoUnitaryGroupL2_qhoEigen_eq_pvm hU
    (TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _)]
  exact LinearPMap.stoneGenerator_pvmUnitaryGroup_realSpectralPVM
    TauCeti.isSelfAdjoint_harmonicOscillator1D

/-- Differential harmonic oscillator eigen-equation for `hermiteSchwartzMapC n`:
`-f_n''(x) + x² f_n(x) = (2n + 1) f_n(x)`. -/
theorem hermiteSchwartzMapC_oscillator_pointwise (n : ℕ) (x : ℝ) :
    -deriv (deriv (hermiteSchwartzMapC n)) x +
        ((x ^ 2 : ℝ) : ℂ) * hermiteSchwartzMapC n x =
      ((2 * n + 1 : ℝ) : ℂ) * hermiteSchwartzMapC n x := by
  have hd1 : ∀ y : ℝ, HasDerivAt (hermiteSchwartzMapC n)
      ((deriv (TauCeti.hermiteFunction n) y : ℝ) : ℂ) y := fun y ↦ by
    have hr := (TauCeti.hasDerivAt_hermiteFunction n y).differentiableAt.hasDerivAt
    have hc := hr.ofReal_comp
    refine hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun z ↦ ?_)
    exact hermiteSchwartzMapC_apply n z
  have hd1_eq : deriv (hermiteSchwartzMapC n) =
      fun y : ℝ ↦ ((deriv (TauCeti.hermiteFunction n) y : ℝ) : ℂ) :=
    funext fun y ↦ (hd1 y).deriv
  have hd2 : HasDerivAt (deriv (hermiteSchwartzMapC n))
      ((deriv (deriv (TauCeti.hermiteFunction n)) x : ℝ) : ℂ) x := by
    rw [hd1_eq]
    have hr := (TauCeti.hasDerivAt_deriv_hermiteFunction n x).differentiableAt.hasDerivAt
    exact hr.ofReal_comp
  rw [hd2.deriv, hermiteSchwartzMapC_apply]
  have hosc := congrArg (fun r : ℝ ↦ (r : ℂ)) (TauCeti.hermiteFunction_oscillator n x)
  simpa using hosc

/-- Operator eigen-equation for `(hermiteSchwartzMapC n).toLp 2` under
`TauCeti.harmonicOscillator1D`. -/
theorem hermiteSchwartzMapC_toLp_harmonicOscillator1D (n : ℕ) :
    ∃ hmem : (hermiteSchwartzMapC n).toLp 2 (volume : Measure ℝ) ∈
        TauCeti.harmonicOscillator1D.domain,
      TauCeti.harmonicOscillator1D
          ⟨(hermiteSchwartzMapC n).toLp 2 (volume : Measure ℝ), hmem⟩ =
        ((2 * n + 1 : ℝ) : ℂ) • (hermiteSchwartzMapC n).toLp 2 (volume : Measure ℝ) := by
  refine ⟨by
    rw [hermiteSchwartzMapC_toLp]
    exact TauCeti.hermiteFunctionLp_mem_harmonicOscillator1D_domain n, ?_⟩
  simp only [hermiteSchwartzMapC_toLp]
  exact TauCeti.harmonicOscillator1D_hermiteFunctionLp n

end GeneralizedHarmonicOscillator

end Papers.arxiv_2411_04247

end
