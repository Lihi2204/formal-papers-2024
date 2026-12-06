module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian Barquero-Sanchez, Jimmy Calvo-Monge,
   "The density and distribution of CM elliptic curves over Q", arXiv:2411.13526,
   https://arxiv.org/abs/2411.13526, DOI: https://doi.org/10.1016/j.jmaa.2024.129192. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Set.Card
public import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.ComplexMultiplication
public import TauCeti.AlgebraicGeometry.EllipticCurve.MinimalPairModel

import Mathlib.Tactic.IntervalCases

/-!
# Minimal-Pair Short Weierstrass Curves, Naive Height Boxes, and Natural Density

Foundational definitions, canonical $\mathbb{Q}$-isomorphism representatives, naive-height box
characterizations, natural and relative density predicates, and fixed-$j$ and geometric-CM
subfamilies for Adrian Barquero-Sanchez and Jimmy Calvo-Monge, *The density and distribution of CM
elliptic curves over $\mathbb{Q}$* (`arXiv:2411.13526`,
`Densities.tex`, Section 1).

## Main declarations

- **Integral short curves and the minimal-pair family $\mathcal{E}$**:
  - `Papers.arxiv_2411_13526.baseChange_rat_injective`,
    `Papers.arxiv_2411_13526.baseChange_rat_inj`,
    `Papers.arxiv_2411_13526.shortCurve_int_inj`,
    `Papers.arxiv_2411_13526.isElliptic_baseChange_rat_iff_Δ_ne_zero`,
    `Papers.arxiv_2411_13526.isElliptic_baseChange_rat_iff_of_isShortNF`,
    `Papers.arxiv_2411_13526.isElliptic_baseChange_rat_shortCurve_iff`.
  - `Papers.arxiv_2411_13526.minimalShortCurves`,
    `Papers.arxiv_2411_13526.minimalShortCurves_def`,
    `Papers.arxiv_2411_13526.mem_minimalShortCurves_iff`,
    `Papers.arxiv_2411_13526.shortCurve_mem_minimalShortCurves_iff`.
  - `Papers.arxiv_2411_13526.existsUnique_minimalShortCurves_variableChange`,
    `Papers.arxiv_2411_13526.naiveHeight_baseChange_eq_shortEquationHeight`.
- **Naive-height box bounds and the bounded family $\mathcal{E}(X)$**:
  - `Papers.arxiv_2411_13526.shortEquationHeight_shortCurve_le_iff`,
    `Papers.arxiv_2411_13526.minimalShortCurvesLe`,
    `Papers.arxiv_2411_13526.minimalShortCurvesLe_def`,
    `Papers.arxiv_2411_13526.mem_minimalShortCurvesLe_iff`,
    `Papers.arxiv_2411_13526.minimalShortCurvesLe_subset_minimalShortCurves`,
    `Papers.arxiv_2411_13526.minimalShortCurvesLe_mono`,
    `Papers.arxiv_2411_13526.four_le_shortEquationHeight_of_mem_minimalShortCurves`,
    `Papers.arxiv_2411_13526.minimalShortCurvesLe_eq_empty_of_lt_four`,
    `Papers.arxiv_2411_13526.finite_minimalShortCurvesLe`,
    `Papers.arxiv_2411_13526.nonempty_minimalShortCurvesLe`,
    `Papers.arxiv_2411_13526.ncard_minimalShortCurvesLe_pos`,
    `Papers.arxiv_2411_13526.minimalShortCurvesLe_ten`,
    `Papers.arxiv_2411_13526.ncard_minimalShortCurvesLe_ten`.
- **Natural and relative density**:
  - `Papers.arxiv_2411_13526.HasNaturalDensityIn`,
    `Papers.arxiv_2411_13526.hasNaturalDensityIn_def`,
    `Papers.arxiv_2411_13526.hasNaturalDensityIn_iff`,
    `Papers.arxiv_2411_13526.HasNaturalDensityIn.unique`,
    `Papers.arxiv_2411_13526.HasNaturalDensityIn.nonneg`,
    `Papers.arxiv_2411_13526.HasNaturalDensityIn.le_one`.
  - `Papers.arxiv_2411_13526.HasCurveNaturalDensity`,
    `Papers.arxiv_2411_13526.hasCurveNaturalDensity_def`,
    `Papers.arxiv_2411_13526.hasCurveNaturalDensity_iff_hasNaturalDensityIn`,
    `Papers.arxiv_2411_13526.eventually_finite_and_nonempty_minimalShortCurvesLe`,
    `Papers.arxiv_2411_13526.hasCurveNaturalDensity_iff`,
    `Papers.arxiv_2411_13526.HasCurveNaturalDensity.unique`,
    `Papers.arxiv_2411_13526.HasCurveNaturalDensity.nonneg`,
    `Papers.arxiv_2411_13526.HasCurveNaturalDensity.le_one`.
- **Geometric-CM family $\mathcal{E}^{\mathrm{cm}}$ and fixed-$j$ families $\mathcal{E}_j$**:
  - `Papers.arxiv_2411_13526.cmMinimalShortCurves`,
    `Papers.arxiv_2411_13526.cmMinimalShortCurvesLe`,
    `Papers.arxiv_2411_13526.cmMinimalShortCurvesLe_ten`,
    `Papers.arxiv_2411_13526.ncard_cmMinimalShortCurvesLe_ten`.
  - `Papers.arxiv_2411_13526.minimalShortCurvesOfJ`,
    `Papers.arxiv_2411_13526.minimalShortCurvesOfJLe`,
    `Papers.arxiv_2411_13526.nonempty_minimalShortCurvesOfJ`.

## Source correspondence

Coverage of `Densities.tex` (`arXiv:2411.13526`), Section 1:
- Minimal-pair short Weierstrass family $\mathcal{E}$ and unique $\mathbb{Q}$-isomorphism
  representatives (`line 269`): `Papers.arxiv_2411_13526.minimalShortCurves`,
  `Papers.arxiv_2411_13526.shortCurve_mem_minimalShortCurves_iff`,
  `Papers.arxiv_2411_13526.existsUnique_minimalShortCurves_variableChange`,
  `Papers.arxiv_2411_13526.naiveHeight_baseChange_eq_shortEquationHeight`.
- Naive height, rectangular box bounds (`lines 273–275, 582`, `\label{eq:AB-bounds}`), bounded
  family $\mathcal{E}(X)$, and first row of `\label{table:natural-density-cm-elliptic-curves}`
  (`line 298`): `Papers.arxiv_2411_13526.shortEquationHeight_shortCurve_le_iff`,
  `Papers.arxiv_2411_13526.minimalShortCurvesLe`,
  `Papers.arxiv_2411_13526.finite_minimalShortCurvesLe`,
  `Papers.arxiv_2411_13526.nonempty_minimalShortCurvesLe`,
  `Papers.arxiv_2411_13526.minimalShortCurvesLe_ten`,
  `Papers.arxiv_2411_13526.ncard_minimalShortCurvesLe_ten`,
  `Papers.arxiv_2411_13526.cmMinimalShortCurvesLe_ten`,
  `Papers.arxiv_2411_13526.ncard_cmMinimalShortCurvesLe_ten`.
- Natural and relative density (`lines 277–280`): `Papers.arxiv_2411_13526.HasNaturalDensityIn`,
  `Papers.arxiv_2411_13526.HasCurveNaturalDensity`.
- CM curve family $\mathcal{E}^{\mathrm{cm}}$ (`lines 286–288`) and fixed-$j$ subfamilies
  $\mathcal{E}_j$, $\mathcal{E}_j(X)$ (`\label{def:E_j}`, `lines 416–436`):
  `Papers.arxiv_2411_13526.cmMinimalShortCurves`,
  `Papers.arxiv_2411_13526.cmMinimalShortCurvesLe`,
  `Papers.arxiv_2411_13526.minimalShortCurvesOfJ`,
  `Papers.arxiv_2411_13526.minimalShortCurvesOfJLe`.

## Formalization notes

None in Section 1 definitions.
-/

public section

namespace Papers.arxiv_2411_13526

open WeierstrassCurve

/-! ### Integral short curves and the minimal-pair family $\mathcal{E}$ -/

/-- Base change along $\mathbb{Z} \to \mathbb{Q}$ is injective on integral Weierstrass curves. -/
theorem baseChange_rat_injective :
    Function.Injective (fun W : WeierstrassCurve ℤ ↦ W.baseChange ℚ) :=
  map_injective (FaithfulSMul.algebraMap_injective ℤ ℚ)

/-- Base changes to $\mathbb{Q}$ of two integral Weierstrass curves agree if and only if the
integral equations agree. -/
@[scoped simp]
theorem baseChange_rat_inj {W₁ W₂ : WeierstrassCurve ℤ} :
    W₁.baseChange ℚ = W₂.baseChange ℚ ↔ W₁ = W₂ :=
  baseChange_rat_injective.eq_iff

/-- Two integral short Weierstrass equations $y^2 = x^3 + A x + B$ coincide if and only if both
coefficients coincide. -/
@[scoped simp]
theorem shortCurve_int_inj {A₁ B₁ A₂ B₂ : ℤ} :
    shortCurve A₁ B₁ = shortCurve A₂ B₂ ↔ A₁ = A₂ ∧ B₁ = B₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨hA, hB⟩ ↦ by rw [hA, hB]⟩
  have hA := congrArg WeierstrassCurve.a₄ h
  have hB := congrArg WeierstrassCurve.a₆ h
  simpa using And.intro hA hB

/-- The base change to $\mathbb{Q}$ of an integral Weierstrass curve is elliptic if and only if its
integral discriminant is nonzero. -/
theorem isElliptic_baseChange_rat_iff_Δ_ne_zero (W : WeierstrassCurve ℤ) :
    (W.baseChange ℚ).IsElliptic ↔ W.Δ ≠ 0 := by
  rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero]
  change (W.map (algebraMap ℤ ℚ)).Δ ≠ 0 ↔ W.Δ ≠ 0
  rw [map_Δ, eq_intCast, Int.cast_ne_zero]

/-- For an integral curve in short normal form, ellipticity over $\mathbb{Q}$ is equivalent to
$-16(4 a_4^3 + 27 a_6^2) \ne 0$. -/
theorem isElliptic_baseChange_rat_iff_of_isShortNF (W : WeierstrassCurve ℤ) [W.IsShortNF] :
    (W.baseChange ℚ).IsElliptic ↔ -16 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) ≠ 0 := by
  rw [isElliptic_baseChange_rat_iff_Δ_ne_zero, Δ_of_isShortNF]

/-- An integral short curve $y^2 = x^3 + A x + B$ defines an elliptic curve over $\mathbb{Q}$ if
and only if $-16(4 A^3 + 27 B^2) \ne 0$. -/
theorem isElliptic_baseChange_rat_shortCurve_iff {A B : ℤ} :
    ((shortCurve A B).baseChange ℚ).IsElliptic ↔ -16 * (4 * A ^ 3 + 27 * B ^ 2) ≠ 0 := by
  rw [isElliptic_baseChange_rat_iff_of_isShortNF, shortCurve_a₄, shortCurve_a₆]

/-- The family $\mathcal{E}$ of minimal-pair integral short Weierstrass equations defining elliptic
curves over $\mathbb{Q}$: $W$ is in short normal form over $\mathbb{Z}$, no prime $\ell$ satisfies
both $\ell^4 \mid a_4$ and $\ell^6 \mid a_6$, and the base change $W_{\mathbb{Q}}$ is elliptic. -/
def minimalShortCurves : Set (WeierstrassCurve ℤ) :=
  {W : WeierstrassCurve ℤ | IsMinimalPairNF W ∧ (W.baseChange ℚ).IsElliptic}

theorem minimalShortCurves_def :
    minimalShortCurves =
      {W : WeierstrassCurve ℤ | IsMinimalPairNF W ∧ (W.baseChange ℚ).IsElliptic} := by
  rfl

@[simp, grind =]
theorem mem_minimalShortCurves_iff {W : WeierstrassCurve ℤ} :
    W ∈ minimalShortCurves ↔ IsMinimalPairNF W ∧ (W.baseChange ℚ).IsElliptic := by
  rfl

/-- Explicit coefficient criterion for $y^2 = x^3 + A x + B$ to belong to `minimalShortCurves`: no
prime $\ell$ divides $A$ to the fourth power and $B$ to the sixth power simultaneously, and
$-16(4 A^3 + 27 B^2) \ne 0$. -/
theorem shortCurve_mem_minimalShortCurves_iff {A B : ℤ} :
    shortCurve A B ∈ minimalShortCurves ↔
      (∀ ℓ : ℕ, ℓ.Prime → ¬ ((ℓ : ℤ) ^ 4 ∣ A ∧ (ℓ : ℤ) ^ 6 ∣ B)) ∧
        -16 * (4 * A ^ 3 + 27 * B ^ 2) ≠ 0 := by
  rw [mem_minimalShortCurves_iff, isMinimalPairNF_iff, isElliptic_baseChange_rat_shortCurve_iff,
    shortCurve_a₄, shortCurve_a₆]
  exact and_congr_left' (and_iff_right inferInstance)

/-- Every elliptic curve $E$ over $\mathbb{Q}$ is isomorphic via an admissible change of variables
over $\mathbb{Q}$ to the base change of a unique curve in `minimalShortCurves`. -/
theorem existsUnique_minimalShortCurves_variableChange (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃! W : WeierstrassCurve ℤ,
      W ∈ minimalShortCurves ∧ ∃ C : VariableChange ℚ, C • W.baseChange ℚ = E := by
  refine ⟨(minimalPairModel E).model,
    ⟨mem_minimalShortCurves_iff.mpr
      ⟨(minimalPairModel E).isMinimalPair, (minimalPairModel E).isElliptic_baseChange_model⟩,
      (minimalPairModel E).isomorphic⟩, ?_⟩
  rintro W ⟨hW, hiso⟩
  exact minimalPairModel_unique E ⟨W, (mem_minimalShortCurves_iff.mp hW).1, hiso⟩
    (minimalPairModel E)

/-- For every curve $W \in \mathrm{minimalShortCurves}$, the isomorphism-invariant
`WeierstrassCurve.naiveHeight` of its rational base change equals its integral
`WeierstrassCurve.shortEquationHeight`. -/
theorem naiveHeight_baseChange_eq_shortEquationHeight {W : WeierstrassCurve ℤ}
    (hW : W ∈ minimalShortCurves) :
    @WeierstrassCurve.naiveHeight (W.baseChange ℚ) (mem_minimalShortCurves_iff.mp hW).2 =
      W.shortEquationHeight := by
  have hM := mem_minimalShortCurves_iff.mp hW
  have hEll : (W.baseChange ℚ).IsElliptic := hM.2
  let M : MinimalPairModel (W.baseChange ℚ) := ⟨W, hM.1, 1, one_smul _ _⟩
  rw [naiveHeight_eq M, M.height_def, W.shortEquationHeight_def]

/-! ### Naive-height box bounds and the bounded family $\mathcal{E}(X)$ -/

private lemma cast_natAbs_real (n : ℤ) : (n.natAbs : ℝ) = |(n : ℝ)| := by
  have hnn : (0 : ℝ) ≤ (n.natAbs : ℝ) := Nat.cast_nonneg n.natAbs
  rcases Int.natAbs_eq n with h | h
  · have hn : (n : ℝ) = (n.natAbs : ℝ) := by
      simpa only [Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) h
    rw [hn, abs_of_nonneg hnn]
  · have hn : (n : ℝ) = -(n.natAbs : ℝ) := by
      simpa only [Int.cast_neg, Int.cast_natCast] using congrArg (Int.cast (R := ℝ)) h
    rw [hn, abs_neg, abs_of_nonneg hnn]

/-- For $X \ge 0$ and $A, B \in \mathbb{Z}$, the naive-height bound
$\max(4|A|^3, 27|B|^2) \le X$ is equivalent to the rectangular box inequalities
$|A| \le X^{1/3} / 2^{2/3}$ and $|B| \le X^{1/2} / 3^{3/2}$. -/
theorem shortEquationHeight_shortCurve_le_iff {A B : ℤ} {X : ℝ} (hX : 0 ≤ X) :
    ((shortCurve A B).shortEquationHeight : ℝ) ≤ X ↔
      |(A : ℝ)| ≤ X ^ (1 / 3 : ℝ) / 2 ^ (2 / 3 : ℝ) ∧
        |(B : ℝ)| ≤ X ^ (1 / 2 : ℝ) / 3 ^ (3 / 2 : ℝ) := by
  rw [shortEquationHeight_def, shortCurve_a₄, shortCurve_a₆, Nat.cast_max, max_le_iff]
  push_cast
  rw [cast_natAbs_real, cast_natAbs_real]
  have h2pow : (2 ^ (2 / 3 : ℝ) : ℝ) ^ (3 : ℕ) = 4 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have h3pow : (3 ^ (3 / 2 : ℝ) : ℝ) ^ (2 : ℕ) = 27 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hX3 : (X ^ (1 / 3 : ℝ)) ^ (3 : ℕ) = X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX]
    norm_num
  have hX2 : (X ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = X := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX]
    norm_num
  refine and_congr ?_ ?_
  · rw [← pow_le_pow_iff_left₀ (abs_nonneg (A : ℝ)) (by positivity) (by decide : (3 : ℕ) ≠ 0),
      div_pow, hX3, h2pow, le_div_iff₀ (by positivity), mul_comm]
  · rw [← pow_le_pow_iff_left₀ (abs_nonneg (B : ℝ)) (by positivity) (by decide : (2 : ℕ) ≠ 0),
      div_pow, hX2, h3pow, le_div_iff₀ (by positivity), mul_comm]

/-- The bounded minimal-pair short curve family $\mathcal{E}(X)$ consisting of all
$W \in \mathrm{minimalShortCurves}$ with naive height at most $X$. -/
def minimalShortCurvesLe (X : ℝ) : Set (WeierstrassCurve ℤ) :=
  {W ∈ minimalShortCurves | (W.shortEquationHeight : ℝ) ≤ X}

theorem minimalShortCurvesLe_def (X : ℝ) :
    minimalShortCurvesLe X = {W ∈ minimalShortCurves | (W.shortEquationHeight : ℝ) ≤ X} := by
  rfl

@[simp, grind =]
theorem mem_minimalShortCurvesLe_iff {X : ℝ} {W : WeierstrassCurve ℤ} :
    W ∈ minimalShortCurvesLe X ↔ W ∈ minimalShortCurves ∧ (W.shortEquationHeight : ℝ) ≤ X := by
  rfl

/-- Inclusion $\mathcal{E}(X) \subseteq \mathcal{E}$. -/
theorem minimalShortCurvesLe_subset_minimalShortCurves (X : ℝ) :
    minimalShortCurvesLe X ⊆ minimalShortCurves := by
  exact fun _ hW ↦ (mem_minimalShortCurvesLe_iff.mp hW).1

/-- Monotonicity of $\mathcal{E}(X)$ in the height bound $X$. -/
theorem minimalShortCurvesLe_mono {X Y : ℝ} (hXY : X ≤ Y) :
    minimalShortCurvesLe X ⊆ minimalShortCurvesLe Y := by
  intro _ hW
  rw [mem_minimalShortCurvesLe_iff] at hW ⊢
  exact ⟨hW.1, hW.2.trans hXY⟩

/-- Every curve in `minimalShortCurves` has naive height at least $4$, since at least one of
$a_4, a_6$ is nonzero when the discriminant is nonzero. -/
theorem four_le_shortEquationHeight_of_mem_minimalShortCurves {W : WeierstrassCurve ℤ}
    (hW : W ∈ minimalShortCurves) : 4 ≤ W.shortEquationHeight := by
  rw [mem_minimalShortCurves_iff] at hW
  have hS : W.IsShortNF := hW.1.isShortNF
  have hΔ : -16 * (4 * W.a₄ ^ 3 + 27 * W.a₆ ^ 2) ≠ 0 :=
    (isElliptic_baseChange_rat_iff_of_isShortNF W).mp hW.2
  have hne : W.a₄ ≠ 0 ∨ W.a₆ ≠ 0 := by
    by_contra h0
    push Not at h0
    rw [h0.1, h0.2] at hΔ
    norm_num at hΔ
  rw [shortEquationHeight_def]
  rcases hne with ha₄ | ha₆
  · have h1 : 1 ≤ W.a₄.natAbs := Int.natAbs_pos.mpr ha₄
    have hpow : 1 ≤ W.a₄.natAbs ^ 3 := one_le_pow₀ h1
    omega
  · have h1 : 1 ≤ W.a₆.natAbs := Int.natAbs_pos.mpr ha₆
    have hpow : 1 ≤ W.a₆.natAbs ^ 2 := one_le_pow₀ h1
    omega

/-- For $X < 4$, no minimal-pair elliptic short curve over $\mathbb{Z}$ has naive height at most
$X$. -/
theorem minimalShortCurvesLe_eq_empty_of_lt_four {X : ℝ} (hX : X < 4) :
    minimalShortCurvesLe X = ∅ := by
  ext W
  simp only [mem_minimalShortCurvesLe_iff, Set.mem_empty_iff_false, iff_false, not_and]
  intro hW hle
  have h4 : (4 : ℝ) ≤ (W.shortEquationHeight : ℝ) := by
    exact_mod_cast four_le_shortEquationHeight_of_mem_minimalShortCurves hW
  linarith

/-- For every real bound $X$, there are only finitely many curves in $\mathcal{E}(X)$. -/
theorem finite_minimalShortCurvesLe (X : ℝ) : (minimalShortCurvesLe X).Finite := by
  refine (finite_minimalPairEquations_bounded_height ⌊max X 0⌋₊).subset ?_
  rintro W hW
  rw [mem_minimalShortCurvesLe_iff] at hW
  rcases hW with ⟨hmin, hle⟩
  rw [mem_minimalShortCurves_iff] at hmin
  refine ⟨hmin.1, ?_⟩
  rw [← shortEquationHeight_def]
  exact Nat.le_floor (hle.trans (le_max_left X 0))

/-- Bézout-bounded criterion for $y^2 = x^3 + A x + B$ to belong to `minimalShortCurves` by
checking only the four primes $2, 3, 5, 7$. -/
theorem shortCurve_mem_minimalShortCurves_of_le_seven {A B u v : ℤ} {g : ℕ}
    (hΔ : -16 * (4 * A ^ 3 + 27 * B ^ 2) ≠ 0)
    (hg0 : 0 < g) (hg : g < (7 + 1) ^ 4)
    (hbez : u * A + v * B = (g : ℤ))
    (h2 : ¬ ((16 : ℤ) ∣ A ∧ (64 : ℤ) ∣ B))
    (h3 : ¬ ((81 : ℤ) ∣ A ∧ (729 : ℤ) ∣ B))
    (h5 : ¬ ((625 : ℤ) ∣ A ∧ (15625 : ℤ) ∣ B))
    (h7 : ¬ ((2401 : ℤ) ∣ A ∧ (117649 : ℤ) ∣ B)) :
    shortCurve A B ∈ minimalShortCurves := by
  have hdvd_int : (Int.gcd A B : ℤ) ∣ (g : ℤ) := by
    rw [← hbez]
    exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left A B) u)
      (dvd_mul_of_dvd_right (Int.gcd_dvd_right A B) v)
  have hdvd : Int.gcd A B ∣ g := Int.ofNat_dvd.mp hdvd_int
  have hgcd_ne : Int.gcd A B ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hdvd
    omega
  have hgcd_lt : Int.gcd A B < (7 + 1) ^ 4 := (Nat.le_of_dvd hg0 hdvd).trans_lt hg
  rw [mem_minimalShortCurves_iff]
  refine ⟨IsMinimalPairNF.of_forall_le 7
    (by simpa only [shortCurve_a₄, shortCurve_a₆] using hgcd_ne)
    (by simpa only [shortCurve_a₄, shortCurve_a₆] using hgcd_lt) ?_, ?_⟩
  · intro ℓ hℓ hp
    simp only [shortCurve_a₄, shortCurve_a₆]
    have hge2 : 2 ≤ ℓ := hp.two_le
    interval_cases ℓ
    · simpa using h2
    · simpa using h3
    · exact absurd hp (by decide)
    · simpa using h5
    · exact absurd hp (by decide)
    · simpa using h7
  · rwa [isElliptic_baseChange_rat_shortCurve_iff]

/-- The Gaussian curve $y^2 = x^3 - x$ belongs to `minimalShortCurves`. -/
theorem shortCurve_neg_one_zero_mem_minimalShortCurves :
    shortCurve (-1) 0 ∈ minimalShortCurves :=
  shortCurve_mem_minimalShortCurves_of_le_seven (u := -1) (v := 0) (g := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The Gaussian curve $y^2 = x^3 + x$ belongs to `minimalShortCurves`. -/
theorem shortCurve_one_zero_mem_minimalShortCurves :
    shortCurve 1 0 ∈ minimalShortCurves :=
  shortCurve_mem_minimalShortCurves_of_le_seven (u := 1) (v := 0) (g := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- The Eisenstein curve $y^2 = x^3 + 1$ belongs to `minimalShortCurves`. -/
theorem shortCurve_zero_one_mem_minimalShortCurves :
    shortCurve 0 1 ∈ minimalShortCurves :=
  shortCurve_mem_minimalShortCurves_of_le_seven (u := 0) (v := 1) (g := 1)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- For $X \ge 4$, the bounded family $\mathcal{E}(X)$ is nonempty, witnessed by $y^2 = x^3 + x$
of naive height $4$. -/
theorem nonempty_minimalShortCurvesLe {X : ℝ} (hX : 4 ≤ X) :
    (minimalShortCurvesLe X).Nonempty := by
  refine ⟨shortCurve 1 0, ?_⟩
  rw [mem_minimalShortCurvesLe_iff]
  refine ⟨shortCurve_one_zero_mem_minimalShortCurves, ?_⟩
  rw [shortEquationHeight_def, shortCurve_a₄, shortCurve_a₆]
  norm_num
  exact hX

/-- For $X \ge 4$, the finite cardinality `#\mathcal{E}(X)` is strictly positive. -/
theorem ncard_minimalShortCurvesLe_pos {X : ℝ} (hX : 4 ≤ X) :
    0 < (minimalShortCurvesLe X).ncard :=
  (Set.ncard_pos (finite_minimalShortCurvesLe X)).mpr (nonempty_minimalShortCurvesLe hX)

/-- Explicit determination of $\mathcal{E}(10)$: the only minimal-pair elliptic short curves over
$\mathbb{Z}$ of naive height at most $10$ are $y^2 = x^3 - x$ and $y^2 = x^3 + x$. -/
theorem minimalShortCurvesLe_ten :
    minimalShortCurvesLe 10 = {shortCurve (-1) 0, shortCurve 1 0} := by
  ext W
  simp only [mem_minimalShortCurvesLe_iff, mem_minimalShortCurves_iff, Set.mem_insert_iff,
    Set.mem_singleton_iff]
  constructor
  · rintro ⟨hW, hle⟩
    have hS : W.IsShortNF := hW.1.isShortNF
    have hle_nat : W.shortEquationHeight ≤ 10 := by exact_mod_cast hle
    rw [shortEquationHeight_def] at hle_nat
    have ha₄_bound : 4 * W.a₄.natAbs ^ 3 ≤ 10 := (le_max_left _ _).trans hle_nat
    have ha₆_bound : 27 * W.a₆.natAbs ^ 2 ≤ 10 := (le_max_right _ _).trans hle_nat
    have ha₆_zero : W.a₆ = 0 := by
      by_contra h6
      have h1 : 1 ≤ W.a₆.natAbs := Int.natAbs_pos.mpr h6
      have hpow : 1 ≤ W.a₆.natAbs ^ 2 := one_le_pow₀ h1
      omega
    have ha₄_le_one : W.a₄.natAbs ≤ 1 := by
      by_contra h4
      push Not at h4
      have hpow : 8 ≤ W.a₄.natAbs ^ 3 := by
        calc 8 = 2 ^ 3 := by norm_num
          _ ≤ W.a₄.natAbs ^ 3 := Nat.pow_le_pow_left h4 3
      omega
    have ha₄_ne_zero : W.a₄ ≠ 0 := by
      intro h40
      have hΔ := (isElliptic_baseChange_rat_iff_of_isShortNF W).mp hW.2
      rw [h40, ha₆_zero] at hΔ
      norm_num at hΔ
    have ha₄_abs_one : W.a₄.natAbs = 1 := by
      have hpos : 1 ≤ W.a₄.natAbs := Int.natAbs_pos.mpr ha₄_ne_zero
      omega
    rcases Int.natAbs_eq_iff.mp ha₄_abs_one with ha₄ | ha₄
    · right
      rw [← W.shortCurve_a₄_a₆, ha₄, ha₆_zero]
      simp
    · left
      rw [← W.shortCurve_a₄_a₆, ha₄, ha₆_zero]
      simp
  · rintro (rfl | rfl)
    · refine ⟨(mem_minimalShortCurves_iff.mp shortCurve_neg_one_zero_mem_minimalShortCurves), ?_⟩
      rw [shortEquationHeight_def, shortCurve_a₄, shortCurve_a₆]
      norm_num
    · refine ⟨(mem_minimalShortCurves_iff.mp shortCurve_one_zero_mem_minimalShortCurves), ?_⟩
      rw [shortEquationHeight_def, shortCurve_a₄, shortCurve_a₆]
      norm_num

/-- There are exactly $2$ curves in $\mathcal{E}(10)$. -/
theorem ncard_minimalShortCurvesLe_ten : (minimalShortCurvesLe 10).ncard = 2 := by
  rw [minimalShortCurvesLe_ten, Set.ncard_pair]
  simp

/-! ### Natural and relative density -/

/-- Relative natural density of a set $S$ with respect to a real-indexed filtration $F : \mathbb{R}
\to \mathrm{Set}\,\alpha$, requiring eventual finiteness and nonemptiness of $F(X)$ (preventing
vacuous limits from `Set.ncard = 0` on infinite or empty sets and division by zero) together with
convergence of `#(F(X) \cap S) / #F(X)` to $d$ as $X \to \infty$. -/
def HasNaturalDensityIn {α : Type*} (F : ℝ → Set α) (S : Set α) (d : ℝ) : Prop :=
  (∀ᶠ X in Filter.atTop, (F X).Finite ∧ (F X).Nonempty) ∧
    Filter.Tendsto (fun X : ℝ ↦ ((F X ∩ S).ncard : ℝ) / ((F X).ncard : ℝ))
      Filter.atTop (nhds d)

theorem hasNaturalDensityIn_def {α : Type*} (F : ℝ → Set α) (S : Set α) (d : ℝ) :
    HasNaturalDensityIn F S d =
      ((∀ᶠ X in Filter.atTop, (F X).Finite ∧ (F X).Nonempty) ∧
        Filter.Tendsto (fun X : ℝ ↦ ((F X ∩ S).ncard : ℝ) / ((F X).ncard : ℝ))
          Filter.atTop (nhds d)) := by
  rfl

@[simp, grind =]
theorem hasNaturalDensityIn_iff {α : Type*} {F : ℝ → Set α} {S : Set α} {d : ℝ} :
    HasNaturalDensityIn F S d ↔
      (∀ᶠ X in Filter.atTop, (F X).Finite ∧ (F X).Nonempty) ∧
        Filter.Tendsto (fun X : ℝ ↦ ((F X ∩ S).ncard : ℝ) / ((F X).ncard : ℝ))
          Filter.atTop (nhds d) := by
  rfl

/-- Relative natural density in a filtration $F$ is unique when it exists. -/
theorem HasNaturalDensityIn.unique {α : Type*} {F : ℝ → Set α} {S : Set α} {d₁ d₂ : ℝ}
    (h₁ : HasNaturalDensityIn F S d₁) (h₂ : HasNaturalDensityIn F S d₂) : d₁ = d₂ := by
  exact tendsto_nhds_unique (hasNaturalDensityIn_iff.mp h₁).2 (hasNaturalDensityIn_iff.mp h₂).2

/-- Any relative natural density is nonnegative. -/
theorem HasNaturalDensityIn.nonneg {α : Type*} {F : ℝ → Set α} {S : Set α} {d : ℝ}
    (h : HasNaturalDensityIn F S d) : 0 ≤ d := by
  exact ge_of_tendsto' (hasNaturalDensityIn_iff.mp h).2 fun _ ↦ by positivity

/-- Any relative natural density is at most $1$. -/
theorem HasNaturalDensityIn.le_one {α : Type*} {F : ℝ → Set α} {S : Set α} {d : ℝ}
    (h : HasNaturalDensityIn F S d) : d ≤ 1 := by
  have hh := hasNaturalDensityIn_iff.mp h
  refine le_of_tendsto hh.2 ?_
  filter_upwards [hh.1] with X ⟨hfin, hne⟩
  have hpos : (0 : ℝ) < ((F X).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos hfin).mpr hne
  rw [div_le_one hpos]
  exact_mod_cast Set.ncard_le_ncard Set.inter_subset_left hfin

/-- Natural density $d(\mathcal{S})$ of a subset $\mathcal{S}$ in the minimal-pair short curve
family $\mathcal{E}$ ordered by naive height. -/
def HasCurveNaturalDensity (S : Set (WeierstrassCurve ℤ)) (d : ℝ) : Prop :=
  HasNaturalDensityIn minimalShortCurvesLe S d

theorem hasCurveNaturalDensity_def (S : Set (WeierstrassCurve ℤ)) (d : ℝ) :
    HasCurveNaturalDensity S d = HasNaturalDensityIn minimalShortCurvesLe S d := by
  rfl

/-- Equivalence between `HasCurveNaturalDensity` and `HasNaturalDensityIn minimalShortCurvesLe`. -/
theorem hasCurveNaturalDensity_iff_hasNaturalDensityIn
    {S : Set (WeierstrassCurve ℤ)} {d : ℝ} :
    HasCurveNaturalDensity S d ↔ HasNaturalDensityIn minimalShortCurvesLe S d := by
  rfl

/-- Eventual finiteness and nonemptiness of the naive-height filtration $\mathcal{E}(X)$. -/
theorem eventually_finite_and_nonempty_minimalShortCurvesLe :
    ∀ᶠ X in Filter.atTop,
      (minimalShortCurvesLe X).Finite ∧ (minimalShortCurvesLe X).Nonempty := by
  filter_upwards [Filter.eventually_ge_atTop (4 : ℝ)] with X hX
  exact ⟨finite_minimalShortCurvesLe X, nonempty_minimalShortCurvesLe hX⟩

/-- Characterization of `HasCurveNaturalDensity` directly as the limit of
`#(\mathcal{E}(X) \cap S) / #\mathcal{E}(X)`, since $\mathcal{E}(X)$ is finite for all $X$ and
nonempty for all $X \ge 4$. -/
@[simp, grind =]
theorem hasCurveNaturalDensity_iff {S : Set (WeierstrassCurve ℤ)} {d : ℝ} :
    HasCurveNaturalDensity S d ↔
      Filter.Tendsto
        (fun X : ℝ ↦
          ((minimalShortCurvesLe X ∩ S).ncard : ℝ) / ((minimalShortCurvesLe X).ncard : ℝ))
        Filter.atTop (nhds d) := by
  rw [hasCurveNaturalDensity_def, hasNaturalDensityIn_iff]
  exact and_iff_right eventually_finite_and_nonempty_minimalShortCurvesLe

/-- Natural density in $\mathcal{E}$ is unique when it exists. -/
theorem HasCurveNaturalDensity.unique {S : Set (WeierstrassCurve ℤ)} {d₁ d₂ : ℝ}
    (h₁ : HasCurveNaturalDensity S d₁) (h₂ : HasCurveNaturalDensity S d₂) : d₁ = d₂ :=
  HasNaturalDensityIn.unique (hasCurveNaturalDensity_iff_hasNaturalDensityIn.mp h₁)
    (hasCurveNaturalDensity_iff_hasNaturalDensityIn.mp h₂)

/-- Natural density in $\mathcal{E}$ is nonnegative. -/
theorem HasCurveNaturalDensity.nonneg {S : Set (WeierstrassCurve ℤ)} {d : ℝ}
    (h : HasCurveNaturalDensity S d) : 0 ≤ d :=
  HasNaturalDensityIn.nonneg (hasCurveNaturalDensity_iff_hasNaturalDensityIn.mp h)

/-- Natural density in $\mathcal{E}$ is at most $1$. -/
theorem HasCurveNaturalDensity.le_one {S : Set (WeierstrassCurve ℤ)} {d : ℝ}
    (h : HasCurveNaturalDensity S d) : d ≤ 1 :=
  HasNaturalDensityIn.le_one (hasCurveNaturalDensity_iff_hasNaturalDensityIn.mp h)

/-! ### Geometric-CM family $\mathcal{E}^{\mathrm{cm}}$ and fixed-$j$ families $\mathcal{E}_j$ -/

/-- The subfamily $\mathcal{E}^{\mathrm{cm}} \subseteq \mathcal{E}$ of minimal-pair integral short
Weierstrass curves whose rational base change has geometric complex multiplication (endomorphism
ring over $\overline{\mathbb{Q}}$ strictly larger than $\mathbb{Z}$). -/
def cmMinimalShortCurves : Set (WeierstrassCurve ℤ) :=
  {W : WeierstrassCurve ℤ |
    ∃ hW : W ∈ minimalShortCurves,
      @WeierstrassCurve.HasGeometricCM ℚ _ (W.baseChange ℚ)
        (mem_minimalShortCurves_iff.mp hW).2}

theorem cmMinimalShortCurves_def :
    cmMinimalShortCurves =
      {W : WeierstrassCurve ℤ |
        ∃ hW : W ∈ minimalShortCurves,
          @WeierstrassCurve.HasGeometricCM ℚ _ (W.baseChange ℚ)
            (mem_minimalShortCurves_iff.mp hW).2} := by
  rfl

@[simp, grind =]
theorem mem_cmMinimalShortCurves_iff {W : WeierstrassCurve ℤ} :
    W ∈ cmMinimalShortCurves ↔
      ∃ hW : W ∈ minimalShortCurves,
        @WeierstrassCurve.HasGeometricCM ℚ _ (W.baseChange ℚ)
          (mem_minimalShortCurves_iff.mp hW).2 := by
  rfl

/-- For a curve already known to belong to `minimalShortCurves`, membership in
`cmMinimalShortCurves` reduces to `HasGeometricCM` of its rational base change. -/
theorem mem_cmMinimalShortCurves_iff_of_mem {W : WeierstrassCurve ℤ}
    (hW : W ∈ minimalShortCurves) :
    W ∈ cmMinimalShortCurves ↔
      @WeierstrassCurve.HasGeometricCM ℚ _ (W.baseChange ℚ)
        (mem_minimalShortCurves_iff.mp hW).2 := by
  rw [mem_cmMinimalShortCurves_iff]
  exact ⟨fun ⟨_, hcm⟩ ↦ hcm, fun hcm ↦ ⟨hW, hcm⟩⟩

/-- Every curve in $\mathcal{E}^{\mathrm{cm}}$ belongs to $\mathcal{E}$. -/
theorem cmMinimalShortCurves_subset_minimalShortCurves :
    cmMinimalShortCurves ⊆ minimalShortCurves := by
  exact fun _ hW ↦ (mem_cmMinimalShortCurves_iff.mp hW).1

/-- The bounded geometric-CM curve family $\mathcal{E}^{\mathrm{cm}}(X) := \mathcal{E}(X) \cap
\mathcal{E}^{\mathrm{cm}}$. -/
def cmMinimalShortCurvesLe (X : ℝ) : Set (WeierstrassCurve ℤ) :=
  minimalShortCurvesLe X ∩ cmMinimalShortCurves

theorem cmMinimalShortCurvesLe_def (X : ℝ) :
    cmMinimalShortCurvesLe X = minimalShortCurvesLe X ∩ cmMinimalShortCurves := by
  rfl

@[simp, grind =]
theorem mem_cmMinimalShortCurvesLe_iff {X : ℝ} {W : WeierstrassCurve ℤ} :
    W ∈ cmMinimalShortCurvesLe X ↔ W ∈ minimalShortCurvesLe X ∧ W ∈ cmMinimalShortCurves := by
  rfl

/-- Inclusion $\mathcal{E}^{\mathrm{cm}}(X) \subseteq \mathcal{E}(X)$. -/
theorem cmMinimalShortCurvesLe_subset_minimalShortCurvesLe (X : ℝ) :
    cmMinimalShortCurvesLe X ⊆ minimalShortCurvesLe X := by
  rw [cmMinimalShortCurvesLe_def]
  exact Set.inter_subset_left

/-- For every real bound $X$, there are only finitely many CM curves in
$\mathcal{E}^{\mathrm{cm}}(X)$. -/
theorem finite_cmMinimalShortCurvesLe (X : ℝ) : (cmMinimalShortCurvesLe X).Finite :=
  (finite_minimalShortCurvesLe X).subset (cmMinimalShortCurvesLe_subset_minimalShortCurvesLe X)

/-- Both curves in $\mathcal{E}(10)$ have geometric complex multiplication by $\mathbb{Z}[i]$, so
$\mathcal{E}^{\mathrm{cm}}(10) = \{y^2 = x^3 - x, y^2 = x^3 + x\}$. -/
theorem cmMinimalShortCurvesLe_ten :
    cmMinimalShortCurvesLe 10 = {shortCurve (-1) 0, shortCurve 1 0} := by
  rw [cmMinimalShortCurvesLe_def, minimalShortCurvesLe_ten, Set.inter_eq_left]
  rintro W (rfl | rfl)
  · rw [mem_cmMinimalShortCurves_iff]
    refine ⟨shortCurve_neg_one_zero_mem_minimalShortCurves, ?_⟩
    have hEll : ((shortCurve (-1 : ℤ) 0).baseChange ℚ).IsElliptic :=
      (mem_minimalShortCurves_iff.mp shortCurve_neg_one_zero_mem_minimalShortCurves).2
    exact ((shortCurve (-1 : ℤ) 0).baseChange ℚ).hasGeometricCM_of_a₆_eq_zero (by simp)
  · rw [mem_cmMinimalShortCurves_iff]
    refine ⟨shortCurve_one_zero_mem_minimalShortCurves, ?_⟩
    have hEll : ((shortCurve (1 : ℤ) 0).baseChange ℚ).IsElliptic :=
      (mem_minimalShortCurves_iff.mp shortCurve_one_zero_mem_minimalShortCurves).2
    exact ((shortCurve (1 : ℤ) 0).baseChange ℚ).hasGeometricCM_of_a₆_eq_zero (by simp)

/-- There are exactly $2$ CM curves in $\mathcal{E}^{\mathrm{cm}}(10)$. -/
theorem ncard_cmMinimalShortCurvesLe_ten : (cmMinimalShortCurvesLe 10).ncard = 2 := by
  rw [cmMinimalShortCurvesLe_ten, ← minimalShortCurvesLe_ten, ncard_minimalShortCurvesLe_ten]

/-- The subfamily $\mathcal{E}_j \subseteq \mathcal{E}$ of minimal-pair integral short Weierstrass
curves whose rational base change has $j$-invariant equal to $j$. -/
def minimalShortCurvesOfJ (j : ℚ) : Set (WeierstrassCurve ℤ) :=
  {W : WeierstrassCurve ℤ |
    ∃ hW : W ∈ minimalShortCurves,
      @WeierstrassCurve.j ℚ _ (W.baseChange ℚ) (mem_minimalShortCurves_iff.mp hW).2 = j}

theorem minimalShortCurvesOfJ_def (j : ℚ) :
    minimalShortCurvesOfJ j =
      {W : WeierstrassCurve ℤ |
        ∃ hW : W ∈ minimalShortCurves,
          @WeierstrassCurve.j ℚ _ (W.baseChange ℚ) (mem_minimalShortCurves_iff.mp hW).2 = j} := by
  rfl

@[simp, grind =]
theorem mem_minimalShortCurvesOfJ_iff {j : ℚ} {W : WeierstrassCurve ℤ} :
    W ∈ minimalShortCurvesOfJ j ↔
      ∃ hW : W ∈ minimalShortCurves,
        @WeierstrassCurve.j ℚ _ (W.baseChange ℚ) (mem_minimalShortCurves_iff.mp hW).2 = j := by
  rfl

/-- When $W_{\mathbb{Q}}$ is elliptic, membership in $\mathcal{E}_j$ reduces to membership in
$\mathcal{E}$ and $j(W_{\mathbb{Q}}) = j$. -/
theorem mem_minimalShortCurvesOfJ_iff_of_isElliptic {j : ℚ} {W : WeierstrassCurve ℤ}
    [(W.baseChange ℚ).IsElliptic] :
    W ∈ minimalShortCurvesOfJ j ↔ W ∈ minimalShortCurves ∧ (W.baseChange ℚ).j = j := by
  rw [mem_minimalShortCurvesOfJ_iff]
  exact ⟨fun ⟨hW, hj⟩ ↦ ⟨hW, hj⟩, fun ⟨hW, hj⟩ ↦ ⟨hW, hj⟩⟩

/-- When $W \in \mathcal{E}$, membership in $\mathcal{E}_j$ reduces to $j(W_{\mathbb{Q}}) = j$. -/
theorem mem_minimalShortCurvesOfJ_iff_of_mem {j : ℚ} {W : WeierstrassCurve ℤ}
    (hW : W ∈ minimalShortCurves) :
    W ∈ minimalShortCurvesOfJ j ↔
      @WeierstrassCurve.j ℚ _ (W.baseChange ℚ) (mem_minimalShortCurves_iff.mp hW).2 = j := by
  rw [mem_minimalShortCurvesOfJ_iff]
  exact ⟨fun ⟨_, hj⟩ ↦ hj, fun hj ↦ ⟨hW, hj⟩⟩

/-- Explicit coefficient criterion for $y^2 = x^3 + A x + B$ to belong to $\mathcal{E}_j$. -/
theorem shortCurve_mem_minimalShortCurvesOfJ_iff {j : ℚ} {A B : ℤ} :
    shortCurve A B ∈ minimalShortCurvesOfJ j ↔
      shortCurve A B ∈ minimalShortCurves ∧
        6912 * (A : ℚ) ^ 3 / (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) = j := by
  rw [mem_minimalShortCurvesOfJ_iff]
  refine ⟨fun ⟨hW, hj⟩ ↦ ⟨hW, ?_⟩, fun ⟨hW, hj⟩ ↦ ⟨hW, ?_⟩⟩
  · have hEll : ((shortCurve A B).baseChange ℚ).IsElliptic :=
      (mem_minimalShortCurves_iff.mp hW).2
    have hj' : ((shortCurve A B).baseChange ℚ).j = j := hj
    rwa [j_of_isShortNF, baseChange_shortCurve, eq_intCast, eq_intCast, shortCurve_a₄,
      shortCurve_a₆] at hj'
  · have hEll : ((shortCurve A B).baseChange ℚ).IsElliptic :=
      (mem_minimalShortCurves_iff.mp hW).2
    change ((shortCurve A B).baseChange ℚ).j = j
    rwa [j_of_isShortNF, baseChange_shortCurve, eq_intCast, eq_intCast, shortCurve_a₄,
      shortCurve_a₆]

/-- Every curve in $\mathcal{E}_j$ belongs to $\mathcal{E}$. -/
theorem minimalShortCurvesOfJ_subset_minimalShortCurves (j : ℚ) :
    minimalShortCurvesOfJ j ⊆ minimalShortCurves := by
  exact fun _ hW ↦ (mem_minimalShortCurvesOfJ_iff.mp hW).1

/-- Distinct rational $j$-invariants cut out disjoint subfamilies $\mathcal{E}_{j_1}$ and
$\mathcal{E}_{j_2}$. -/
theorem disjoint_minimalShortCurvesOfJ {j₁ j₂ : ℚ} (h : j₁ ≠ j₂) :
    Disjoint (minimalShortCurvesOfJ j₁) (minimalShortCurvesOfJ j₂) := by
  rw [Set.disjoint_left]
  rintro W hW₁ hW₂
  obtain ⟨hW, rfl⟩ := mem_minimalShortCurvesOfJ_iff.mp hW₁
  obtain ⟨_, hj₂⟩ := mem_minimalShortCurvesOfJ_iff.mp hW₂
  exact h hj₂

/-- The fixed-$j$ subfamilies $(\mathcal{E}_j)_{j \in \mathbb{Q}}$ are pairwise disjoint. -/
theorem pairwiseDisjoint_minimalShortCurvesOfJ :
    (Set.univ : Set ℚ).PairwiseDisjoint minimalShortCurvesOfJ :=
  fun _ _ _ _ h ↦ disjoint_minimalShortCurvesOfJ h

/-- Every rational number $j \in \mathbb{Q}$ is realized as the $j$-invariant of at least one
minimal-pair integral short Weierstrass curve in $\mathcal{E}_j$. -/
theorem nonempty_minimalShortCurvesOfJ (j : ℚ) : (minimalShortCurvesOfJ j).Nonempty := by
  by_cases hj0 : j = 0
  · subst hj0
    refine ⟨shortCurve 0 1, ?_⟩
    rw [shortCurve_mem_minimalShortCurvesOfJ_iff]
    exact ⟨shortCurve_zero_one_mem_minimalShortCurves, by norm_num⟩
  · by_cases hj1728 : j = 1728
    · subst hj1728
      refine ⟨shortCurve 1 0, ?_⟩
      rw [shortCurve_mem_minimalShortCurvesOfJ_iff]
      exact ⟨shortCurve_one_zero_mem_minimalShortCurves, by norm_num⟩
    · let E : WeierstrassCurve ℚ := shortCurve (-3 * j * (j - 1728)) (-2 * j * (j - 1728) ^ 2)
      have hsub : j - 1728 ≠ 0 := sub_ne_zero.mpr hj1728
      have hcubic : 4 * E.a₄ ^ 3 + 27 * E.a₆ ^ 2 = -186624 * j ^ 2 * (j - 1728) ^ 3 := by
        simp only [E, shortCurve_a₄, shortCurve_a₆]
        ring
      have hcubic_ne : 4 * E.a₄ ^ 3 + 27 * E.a₆ ^ 2 ≠ 0 := by
        rw [hcubic]
        exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hj0)) (pow_ne_zero 3 hsub)
      have hE : E.IsElliptic := by
        rw [WeierstrassCurve.isElliptic_iff, isUnit_iff_ne_zero, Δ_of_isShortNF]
        exact mul_ne_zero (by norm_num) hcubic_ne
      obtain ⟨W, ⟨hW, C, hCW⟩, -⟩ := existsUnique_minimalShortCurves_variableChange E
      refine ⟨W, ?_⟩
      rw [mem_minimalShortCurvesOfJ_iff]
      refine ⟨hW, ?_⟩
      have hEllW : (W.baseChange ℚ).IsElliptic := (mem_minimalShortCurves_iff.mp hW).2
      change (W.baseChange ℚ).j = j
      have hjEq : (C • W.baseChange ℚ).j = E.j := by simp_rw [hCW]
      rw [variableChange_j] at hjEq
      rw [hjEq, j_of_isShortNF, hcubic]
      simp only [E, shortCurve_a₄]
      field_simp [hj0, hsub]
      ring

/-- The bounded fixed-$j$ curve family $\mathcal{E}_j(X) := \{W \in \mathcal{E}_j \mid
h^{\mathrm{naive}}(W) \le X\}$. -/
def minimalShortCurvesOfJLe (j : ℚ) (X : ℝ) : Set (WeierstrassCurve ℤ) :=
  {W ∈ minimalShortCurvesOfJ j | (W.shortEquationHeight : ℝ) ≤ X}

theorem minimalShortCurvesOfJLe_def (j : ℚ) (X : ℝ) :
    minimalShortCurvesOfJLe j X =
      {W ∈ minimalShortCurvesOfJ j | (W.shortEquationHeight : ℝ) ≤ X} := by
  rfl

@[simp, grind =]
theorem mem_minimalShortCurvesOfJLe_iff {j : ℚ} {X : ℝ} {W : WeierstrassCurve ℤ} :
    W ∈ minimalShortCurvesOfJLe j X ↔
      W ∈ minimalShortCurvesOfJ j ∧ (W.shortEquationHeight : ℝ) ≤ X := by
  rfl

/-- Compatibility $\mathcal{E}_j(X) = \mathcal{E}_j \cap \mathcal{E}(X)$. -/
theorem minimalShortCurvesOfJLe_eq_inter (j : ℚ) (X : ℝ) :
    minimalShortCurvesOfJLe j X = minimalShortCurvesOfJ j ∩ minimalShortCurvesLe X := by
  ext W
  simp only [mem_minimalShortCurvesOfJLe_iff, Set.mem_inter_iff, mem_minimalShortCurvesLe_iff]
  exact ⟨fun ⟨hj, hle⟩ ↦ ⟨hj, minimalShortCurvesOfJ_subset_minimalShortCurves j hj, hle⟩,
    fun ⟨hj, _, hle⟩ ↦ ⟨hj, hle⟩⟩

/-- For every $j \in \mathbb{Q}$ and $X \in \mathbb{R}$, the bounded fixed-$j$ family
$\mathcal{E}_j(X)$ is finite. -/
theorem finite_minimalShortCurvesOfJLe (j : ℚ) (X : ℝ) :
    (minimalShortCurvesOfJLe j X).Finite := by
  rw [minimalShortCurvesOfJLe_eq_inter]
  exact (finite_minimalShortCurvesLe X).subset Set.inter_subset_right

/-- For every real bound $X$, the bounded fixed-$j$ families $(\mathcal{E}_j(X))_{j \in \mathbb{Q}}$
are pairwise disjoint. -/
theorem pairwiseDisjoint_minimalShortCurvesOfJLe (X : ℝ) :
    (Set.univ : Set ℚ).PairwiseDisjoint (fun j : ℚ ↦ minimalShortCurvesOfJLe j X) :=
  fun _ _ _ _ h ↦ (disjoint_minimalShortCurvesOfJ h).mono
    (fun _ hW ↦ (mem_minimalShortCurvesOfJLe_iff.mp hW).1)
    (fun _ hW ↦ (mem_minimalShortCurvesOfJLe_iff.mp hW).1)

end Papers.arxiv_2411_13526
