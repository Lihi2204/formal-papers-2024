module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
D. A. Caprio, F. Lenarduzzi, A. Messaoudi, and I. Tsokanos,
"Shadowing and Stability of Non-Invertible p-adic Dynamics", arXiv:2408.04779 (2026-04-29),
https://arxiv.org/abs/2408.04779. Original paper copyright (c) 2026 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Dynamics.AverageShadowing.ChainMixing
public import PaperLib.NumberTheory.Padics.DigitPeriodicity
public import Mathlib.Analysis.Normed.Lp.lpSpace
public import Mathlib.Topology.MetricSpace.Contracting

import Mathlib.Analysis.Normed.Group.Ultra
import Mathlib.Topology.MetricSpace.Antilipschitz
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Foundations for Shadowing and Stability of Non-Invertible $p$-adic Dynamics

Foundational definitions and analytic-arithmetic infrastructure for discrete non-invertible
dynamical systems on normed additive groups and on $\mathbb{Z}_p$ and $\mathbb{Q}_p$: extended
Lipschitz constants, $\delta$-Lipschitz perturbations, contractions and bi-Lipschitz contractions,
topological and Lipschitz structural stability, positive shadowing, nowhere locally constant maps,
$\rho$-open sets, locally scaling and scaling maps, discrete value-group tightening and equidistant
subset bounds on $\mathbb{Z}_p$ and $\mathbb{Q}_p$, canonical $p$-adic fractional and integer parts
$\{x\}_p$ and $\lfloor x \rfloor_p$, and ultrametric sequence spaces $\ell^\infty(\iota, X)$.

## Main declarations

- `Dynamics.PadicNonInvertible.lipConst`, `Dynamics.PadicNonInvertible.IsDeltaLipschitz`,
  `Dynamics.PadicNonInvertible.IsContraction`,
  `Dynamics.PadicNonInvertible.IsBiLipschitzContraction`.
- `Dynamics.PadicNonInvertible.IsTopologicallyConjugate`,
  `Dynamics.PadicNonInvertible.IsStructurallyStable`,
  `Dynamics.PadicNonInvertible.IsTopologicallyStable`,
  `Dynamics.PadicNonInvertible.IsStronglyTopologicallyStable`,
  `Dynamics.PadicNonInvertible.IsStronglyStructurallyStable`,
  `Dynamics.PadicNonInvertible.HasShadowing`, `Dynamics.PadicNonInvertible.IsExpansive`,
  `Dynamics.PadicNonInvertible.IsLipschitzStructurallyStable`,
  `Dynamics.PadicNonInvertible.IsStronglyLipschitzStructurallyStable`,
  `Dynamics.PadicNonInvertible.IsNowhereLocallyConstant`, `Dynamics.PadicNonInvertible.IsRhoOpen`.
- `Dynamics.PadicNonInvertible.IsLocallyScaling`, `Dynamics.PadicNonInvertible.IsScaling`,
  `Dynamics.PadicNonInvertible.norm_sub_le_inv_p_mul_of_isContraction_padic`,
  `Dynamics.PadicNonInvertible.card_le_p_of_equidistant_padic`,
  `Dynamics.PadicNonInvertible.padicFract`, `Dynamics.PadicNonInvertible.padicIntPart`.
- `Dynamics.PadicNonInvertible.lpInftyMk`, `Dynamics.PadicNonInvertible.lp_infty_norm_le_iff`,
  `Dynamics.PadicNonInvertible.instIsUltrametricDistLpInfty`,
  `Dynamics.PadicNonInvertible.exists_unique_lp_infty_fixedPoint`,
  `Dynamics.PadicNonInvertible.lp_infty_norm_le_of_forall_le_max`.

## Source correspondence

- `arXiv:2408.04779` (compiled `.tex`): Section 1, Section 2, Section 3, and Section 4.

## Formalization Notes

None.
-/

public section

open Filter Set Topology PaperLib
open scoped ENNReal NNReal

namespace Dynamics.PadicNonInvertible

/-! ### Extended Lipschitz constant, $\delta$-Lipschitz maps, and contractions -/

section LipschitzAndContraction

variable {X : Type*} [NormedAddCommGroup X]

/-- Extended Lipschitz constant $\mathrm{Lip}(\varphi) \in [0, \infty]$. -/
noncomputable def lipConst (φ : X → X) : ℝ≥0∞ := ⨆ (x : X) (y : X), ‖φ x - φ y‖ₑ / ‖x - y‖ₑ
/-- Definitional unfolding of `lipConst`. -/
theorem lipConst_def (φ : X → X) : lipConst φ = ⨆ (x : X) (y : X), ‖φ x - φ y‖ₑ / ‖x - y‖ₑ := by
  rfl

private lemma lipConst_le_iff {φ : X → X} {K : ℝ≥0∞} :
    lipConst φ ≤ K ↔ ∀ x y, ‖φ x - φ y‖ₑ ≤ K * ‖x - y‖ₑ := by
  rw [lipConst_def]
  refine ⟨fun h x y ↦ ?_, fun h ↦ iSup₂_le fun x y ↦ ?_⟩
  · by_cases hxy : x = y
    · subst hxy; simp
    · have h0 : ‖x - y‖ₑ ≠ 0 := by simp [sub_eq_zero, hxy]
      exact ((ENNReal.div_le_iff_le_mul (.inl h0) (.inl eNorm_ne_top)).mp
        (le_iSup₂ (f := fun u v : X ↦ ‖φ u - φ v‖ₑ / ‖u - v‖ₑ) x y)).trans (by gcongr)
  · by_cases hxy : x = y
    · subst hxy; simp
    · have h0 : ‖x - y‖ₑ ≠ 0 := by simp [sub_eq_zero, hxy]
      exact (ENNReal.div_le_iff_le_mul (.inl h0) (.inl eNorm_ne_top)).mpr (h x y)

private lemma enorm_eq_ofReal_norm (v : X) : ‖v‖ₑ = ENNReal.ofReal ‖v‖ := by
  rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal, eNorm_eq_nnNorm]

/-- For $\delta \ge 0$, $\mathrm{Lip}(\varphi) \le \delta$ iff $\|\varphi(x) - \varphi(y)\| \le
\delta \|x - y\|$ for all $x, y$. -/
theorem lipConst_le_ofReal_iff {φ : X → X} {δ : ℝ} (hδ : 0 ≤ δ) :
    lipConst φ ≤ ENNReal.ofReal δ ↔ ∀ x y, ‖φ x - φ y‖ ≤ δ * ‖x - y‖ := by
  rw [lipConst_le_iff]
  refine ⟨fun h x y ↦ ?_, fun h x y ↦ ?_⟩
  · have hxy := h x y
    rwa [enorm_eq_ofReal_norm, enorm_eq_ofReal_norm, ← ENNReal.ofReal_mul hδ,
      ENNReal.ofReal_le_ofReal_iff (mul_nonneg hδ (norm_nonneg _))] at hxy
  · rw [enorm_eq_ofReal_norm, enorm_eq_ofReal_norm, ← ENNReal.ofReal_mul hδ]
    exact ENNReal.ofReal_le_ofReal (h x y)

/-- Membership in $\mathrm{Lip}_\delta(X)$: Lipschitz constant and sup-norm at most $\delta$. -/
def IsDeltaLipschitz (φ : X → X) (δ : ℝ) : Prop :=
  (∀ x y, ‖φ x - φ y‖ ≤ δ * ‖x - y‖) ∧ (∀ x, ‖φ x‖ ≤ δ)
/-- Definitional unfolding of `IsDeltaLipschitz`. -/
theorem isDeltaLipschitz_def (φ : X → X) (δ : ℝ) :
    IsDeltaLipschitz φ δ = ((∀ x y, ‖φ x - φ y‖ ≤ δ * ‖x - y‖) ∧ (∀ x, ‖φ x‖ ≤ δ)) := by rfl
/-- Unfolding characterization of `IsDeltaLipschitz`. -/
@[simp, grind =] theorem isDeltaLipschitz_iff {φ : X → X} {δ : ℝ} :
    IsDeltaLipschitz φ δ ↔ (∀ x y, ‖φ x - φ y‖ ≤ δ * ‖x - y‖) ∧ (∀ x, ‖φ x‖ ≤ δ) := by rfl
/-- Every $\delta$-Lipschitz map is continuous. -/
theorem IsDeltaLipschitz.continuous {φ : X → X} {δ : ℝ} (h : IsDeltaLipschitz φ δ) : Continuous φ :=
  (LipschitzWith.of_dist_le' fun x y ↦ by simpa only [dist_eq_norm] using h.1 x y).continuous
/-- Monotonicity of `IsDeltaLipschitz` in $\delta$. -/
theorem IsDeltaLipschitz.mono {φ : X → X} {δ₁ δ₂ : ℝ} (h : IsDeltaLipschitz φ δ₁) (hδ : δ₁ ≤ δ₂) :
    IsDeltaLipschitz φ δ₂ :=
  ⟨fun x y ↦ (h.1 x y).trans (mul_le_mul_of_nonneg_right hδ (norm_nonneg _)),
    fun x ↦ (h.2 x).trans hδ⟩
/-- A $\delta$-Lipschitz map has extended Lipschitz constant at most $\delta$. -/
theorem IsDeltaLipschitz.lipConst_le {φ : X → X} {δ : ℝ} (h : IsDeltaLipschitz φ δ) :
    lipConst φ ≤ ENNReal.ofReal δ :=
  (lipConst_le_ofReal_iff ((norm_nonneg (φ 0)).trans (h.2 0))).mpr h.1

/-- A map $R : X \to X$ is a contraction if $\|R(x) - R(y)\| \le c \|x - y\|$ for some $c \in[0,1)$.
-/
def IsContraction (R : X → X) : Prop := ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x y, ‖R x - R y‖ ≤ c * ‖x - y‖
/-- Definitional unfolding of `IsContraction`. -/
theorem isContraction_def (R : X → X) :
    IsContraction R = ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x y, ‖R x - R y‖ ≤ c * ‖x - y‖ := by rfl
/-- Unfolding characterization of `IsContraction`. -/
@[simp, grind =] theorem isContraction_iff {R : X → X} :
    IsContraction R ↔ ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ x y, ‖R x - R y‖ ≤ c * ‖x - y‖ := by rfl
/-- Every `IsContraction` admits a `ContractingWith` witness. -/
theorem IsContraction.exists_contractingWith {R : X → X} (hR : IsContraction R) :
    ∃ K : ℝ≥0, ContractingWith K R := by
  obtain ⟨c, hc0, hc1, h⟩ := hR
  refine ⟨⟨c, hc0⟩, NNReal.coe_lt_coe.mp hc1, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [dist_eq_norm, dist_eq_norm]; exact h x y
/-- Every contraction is continuous. -/
theorem IsContraction.continuous {R : X → X} (hR : IsContraction R) : Continuous R :=
  hR.exists_contractingWith.choose_spec.toLipschitzWith.continuous
/-- Every contraction has extended Lipschitz constant strictly less than $1$. -/
theorem IsContraction.lipConst_lt_one {R : X → X} (hR : IsContraction R) : lipConst R < 1 := by
  obtain ⟨c, hc0, hc1, h⟩ := hR
  calc lipConst R ≤ ENNReal.ofReal c := (lipConst_le_ofReal_iff hc0).mpr h
    _ < ENNReal.ofReal 1 := (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr hc1
    _ = 1 := ENNReal.ofReal_one
/-- Any map with extended Lipschitz constant strictly less than $1$ is a contraction. -/
theorem isContraction_of_lipConst_lt_one {R : X → X} (h : lipConst R < 1) : IsContraction R := by
  have htop : lipConst R ≠ ⊤ := (h.trans_le le_top).ne
  refine ⟨(lipConst R).toReal, ENNReal.toReal_nonneg,
    (ENNReal.toReal_lt_toReal htop ENNReal.one_ne_top).mpr (by simpa using h), ?_⟩
  exact (lipConst_le_ofReal_iff ENNReal.toReal_nonneg).mp (by rw [ENNReal.ofReal_toReal htop])
/-- A self-map is a contraction if and only if its extended Lipschitz constant is $< 1$. -/
theorem isContraction_iff_lipConst_lt_one {R : X → X} : IsContraction R ↔ lipConst R < 1 :=
  ⟨IsContraction.lipConst_lt_one, isContraction_of_lipConst_lt_one⟩
/-- The composition of two contractions is a contraction. -/
theorem IsContraction.comp {R S : X → X} (hR : IsContraction R) (hS : IsContraction S) :
    IsContraction (R ∘ S) := by
  obtain ⟨c₁, hc₁0, hc₁1, h₁⟩ := hR; obtain ⟨c₂, hc₂0, hc₂1, h₂⟩ := hS
  refine ⟨c₁ * c₂, mul_nonneg hc₁0 hc₂0,
    (mul_le_mul_of_nonneg_left hc₂1.le hc₁0).trans_lt (by simpa using hc₁1), fun x y ↦ ?_⟩
  calc ‖R (S x) - R (S y)‖ ≤ c₁ * ‖S x - S y‖ := h₁ (S x) (S y)
    _ ≤ c₁ * (c₂ * ‖x - y‖) := mul_le_mul_of_nonneg_left (h₂ x y) hc₁0
    _ = (c₁ * c₂) * ‖x - y‖ := (mul_assoc _ _ _).symm

section Complete
variable [CompleteSpace X]

/-- Banach fixed-point theorem: every contraction on a complete normed additive group admits a
unique fixed point. -/
theorem IsContraction.exists_unique_fixedPoint {R : X → X} (hR : IsContraction R) :
    ∃! x : X, R x = x := by
  obtain ⟨K, hK⟩ := hR.exists_contractingWith
  exact ⟨ContractingWith.fixedPoint R hK, hK.fixedPoint_isFixedPt,
    fun y hy ↦ hK.fixedPoint_unique hy⟩
/-- The unique fixed point of a contraction $R : X \to X$ on a complete normed additive group. -/
noncomputable def IsContraction.fixedPoint {R : X → X} (hR : IsContraction R) : X :=
  hR.exists_unique_fixedPoint.choose
/-- Definitional unfolding of `IsContraction.fixedPoint`. -/
theorem IsContraction.fixedPoint_def {R : X → X} (hR : IsContraction R) :
    hR.fixedPoint = hR.exists_unique_fixedPoint.choose := by rfl
/-- The fixed point of a contraction $R : X \to X$ is fixed by $R$. -/
theorem IsContraction.fixedPoint_spec {R : X → X} (hR : IsContraction R) :
    R hR.fixedPoint = hR.fixedPoint := hR.exists_unique_fixedPoint.choose_spec.1
/-- Uniqueness of the fixed point of a contraction $R : X \to X$. -/
theorem IsContraction.fixedPoint_unique {R : X → X} (hR : IsContraction R) {x : X}
    (hx : R x = x) : x = hR.fixedPoint := hR.exists_unique_fixedPoint.choose_spec.2 x hx

end Complete
end LipschitzAndContraction

/-! ### Dynamical shadowing, stability, nowhere locally constant maps, and $\rho$-open sets -/

section DynamicalDefinitions

variable {X : Type*} [NormedAddCommGroup X]

/-- Topological conjugacy of $f, g : X \to X$ via $h : X \simeq_t X$ with $f \circ h = h \circ g$.
-/
def IsTopologicallyConjugate (f g : X → X) : Prop := ∃ h : X ≃ₜ X, ∀ x, f (h x) = h (g x)
/-- Definitional unfolding of `IsTopologicallyConjugate`. -/
theorem isTopologicallyConjugate_def (f g : X → X) :
    IsTopologicallyConjugate f g = ∃ h : X ≃ₜ X, ∀ x, f (h x) = h (g x) := by rfl
/-- Unfolding characterization of `IsTopologicallyConjugate`. -/
@[simp, grind =] theorem isTopologicallyConjugate_iff {f g : X → X} :
    IsTopologicallyConjugate f g ↔ ∃ h : X ≃ₜ X, ∀ x, f (h x) = h (g x) := by rfl
/-- Topological conjugacy is reflexive. -/
theorem IsTopologicallyConjugate.refl (f : X → X) : IsTopologicallyConjugate f f :=
  ⟨Homeomorph.refl X, fun _ ↦ rfl⟩
/-- Topological conjugacy is symmetric. -/
theorem IsTopologicallyConjugate.symm {f g : X → X} (h : IsTopologicallyConjugate f g) :
    IsTopologicallyConjugate g f := by
  obtain ⟨φ, hφ⟩ := h; refine ⟨φ.symm, fun y ↦ φ.injective ?_⟩
  rw [φ.apply_symm_apply, ← hφ (φ.symm y), φ.apply_symm_apply]
/-- Topological conjugacy is transitive. -/
theorem IsTopologicallyConjugate.trans {f g k : X → X} (h₁ : IsTopologicallyConjugate f g)
    (h₂ : IsTopologicallyConjugate g k) : IsTopologicallyConjugate f k := by
  obtain ⟨φ₁, hφ₁⟩ := h₁; obtain ⟨φ₂, hφ₂⟩ := h₂
  exact ⟨φ₂.trans φ₁, fun x ↦ by simp [hφ₁, hφ₂]⟩
/-- Topological conjugacy preserves injectivity. -/
theorem IsTopologicallyConjugate.injective_iff {f g : X → X} (h : IsTopologicallyConjugate f g) :
    Function.Injective f ↔ Function.Injective g := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨fun hf x y hxy ↦ φ.injective (hf (by rw [hφ, hφ, hxy])), fun hg x y hxy ↦ ?_⟩
  obtain ⟨x', rfl⟩ := φ.surjective x; obtain ⟨y', rfl⟩ := φ.surjective y
  rw [hφ, hφ] at hxy; exact congrArg φ (hg (φ.injective hxy))

/-- Structural stability of $f : X \to X$ under uniformly small continuous perturbations. -/
def IsStructurallyStable (f : X → X) : Prop :=
  ∃ δ > 0, ∀ g, Continuous g → (∀ x, ‖f x - g x‖ ≤ δ) → IsTopologicallyConjugate f g
/-- Definitional unfolding of `IsStructurallyStable`. -/
theorem isStructurallyStable_def (f : X → X) : IsStructurallyStable f =
    (∃ δ > 0, ∀ g, Continuous g → (∀ x, ‖f x - g x‖ ≤ δ) → IsTopologicallyConjugate f g) := by rfl
/-- Unfolding characterization of `IsStructurallyStable`. -/
@[simp, grind =] theorem isStructurallyStable_iff {f : X → X} : IsStructurallyStable f ↔
    ∃ δ > 0, ∀ g, Continuous g → (∀ x, ‖f x - g x‖ ≤ δ) → IsTopologicallyConjugate f g := by rfl

/-- Topological stability of $f : X \to X$ under uniformly small continuous perturbations. -/
def IsTopologicallyStable (f : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ g, Continuous g → (∀ x, ‖f x - g x‖ ≤ δ) →
    ∃ h, Continuous h ∧ (∀ x, ‖h x - x‖ ≤ ε) ∧ ∀ x, f (h x) = h (g x)
/-- Definitional unfolding of `IsTopologicallyStable`. -/
theorem isTopologicallyStable_def (f : X → X) : IsTopologicallyStable f =
    (∀ ε > 0, ∃ δ > 0, ∀ g, Continuous g → (∀ x, ‖f x - g x‖ ≤ δ) →
      ∃ h, Continuous h ∧ (∀ x, ‖h x - x‖ ≤ ε) ∧ ∀ x, f (h x) = h (g x)) := by rfl
/-- Unfolding characterization of `IsTopologicallyStable`. -/
@[simp, grind =] theorem isTopologicallyStable_iff {f : X → X} : IsTopologicallyStable f ↔
    ∀ ε > 0, ∃ δ > 0, ∀ g, Continuous g → (∀ x, ‖f x - g x‖ ≤ δ) →
      ∃ h, Continuous h ∧ (∀ x, ‖h x - x‖ ≤ ε) ∧ ∀ x, f (h x) = h (g x) := by rfl

/-- Strong topological stability of $f : X \to X$ (with surjective semi-conjugacy $h$). -/
def IsStronglyTopologicallyStable (f : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ g, Continuous g → (∀ x, ‖f x - g x‖ ≤ δ) →
    ∃ h, Continuous h ∧ Function.Surjective h ∧ (∀ x, ‖h x - x‖ ≤ ε) ∧ ∀ x, f (h x) = h (g x)
/-- Definitional unfolding of `IsStronglyTopologicallyStable`. -/
theorem isStronglyTopologicallyStable_def (f : X → X) : IsStronglyTopologicallyStable f =
    (∀ ε > 0, ∃ δ > 0, ∀ g, Continuous g → (∀ x, ‖f x - g x‖ ≤ δ) → ∃ h, Continuous h ∧
      Function.Surjective h ∧ (∀ x, ‖h x - x‖ ≤ ε) ∧ ∀ x, f (h x) = h (g x)) := by rfl
/-- Unfolding characterization of `IsStronglyTopologicallyStable`. -/
@[simp, grind =] theorem isStronglyTopologicallyStable_iff {f : X → X} :
    IsStronglyTopologicallyStable f ↔ ∀ ε > 0, ∃ δ > 0, ∀ g, Continuous g →
      (∀ x, ‖f x - g x‖ ≤ δ) → ∃ h, Continuous h ∧ Function.Surjective h ∧
        (∀ x, ‖h x - x‖ ≤ ε) ∧ ∀ x, f (h x) = h (g x) := by rfl

/-- Strong structural stability of $f : X \to X$. -/
def IsStronglyStructurallyStable (f : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ g, Continuous g → (∀ x, ‖f x - g x‖ ≤ δ) →
    ∃ h : X ≃ₜ X, (∀ x, ‖h x - x‖ ≤ ε) ∧ ∀ x, f (h x) = h (g x)
/-- Definitional unfolding of `IsStronglyStructurallyStable`. -/
theorem isStronglyStructurallyStable_def (f : X → X) : IsStronglyStructurallyStable f =
    (∀ ε > 0, ∃ δ > 0, ∀ g, Continuous g → (∀ x, ‖f x - g x‖ ≤ δ) →
      ∃ h : X ≃ₜ X, (∀ x, ‖h x - x‖ ≤ ε) ∧ ∀ x, f (h x) = h (g x)) := by rfl
/-- Unfolding characterization of `IsStronglyStructurallyStable`. -/
@[simp, grind =] theorem isStronglyStructurallyStable_iff {f : X → X} :
    IsStronglyStructurallyStable f ↔ ∀ ε > 0, ∃ δ > 0, ∀ g, Continuous g →
      (∀ x, ‖f x - g x‖ ≤ δ) → ∃ h : X ≃ₜ X, (∀ x, ‖h x - x‖ ≤ ε) ∧ ∀ x, f (h x) = h (g x) := by
  rfl

/-- A sequence $(x_n)_{n \in \mathbb{N}}$ is a $\delta$-pseudo-orbit of $f : X \to X$. -/
def IsPseudoOrbit (f : X → X) (δ : ℝ) (x : ℕ → X) : Prop := ∀ n : ℕ, ‖f (x n) - x (n + 1)‖ ≤ δ
/-- Definitional unfolding of `IsPseudoOrbit`. -/
theorem isPseudoOrbit_def (f : X → X) (δ : ℝ) (x : ℕ → X) :
    IsPseudoOrbit f δ x = ∀ n : ℕ, ‖f (x n) - x (n + 1)‖ ≤ δ := by rfl
/-- Unfolding characterization of `IsPseudoOrbit`. -/
@[simp, grind =] theorem isPseudoOrbit_iff {f : X → X} {δ : ℝ} {x : ℕ → X} :
    IsPseudoOrbit f δ x ↔ ∀ n : ℕ, ‖f (x n) - x (n + 1)‖ ≤ δ := by rfl

/-- The forward orbit of $z \in X$ under $f$ $\varepsilon$-shadows $(x_n)_{n \in \mathbb{N}}$. -/
def Shadows (f : X → X) (ε : ℝ) (x : ℕ → X) (z : X) : Prop := ∀ n : ℕ, ‖x n - f^[n] z‖ ≤ ε
/-- Definitional unfolding of `Shadows`. -/
theorem shadows_def (f : X → X) (ε : ℝ) (x : ℕ → X) (z : X) :
    Shadows f ε x z = ∀ n : ℕ, ‖x n - f^[n] z‖ ≤ ε := by rfl
/-- Unfolding characterization of `Shadows`. -/
@[simp, grind =] theorem shadows_iff {f : X → X} {ε : ℝ} {x : ℕ → X} {z : X} :
    Shadows f ε x z ↔ ∀ n : ℕ, ‖x n - f^[n] z‖ ≤ ε := by rfl

/-- Positive shadowing (the pseudo-orbit tracing property) for $f : X \to X$. -/
def HasShadowing (f : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ x, IsPseudoOrbit f δ x → ∃ z, Shadows f ε x z
/-- Definitional unfolding of `HasShadowing`. -/
theorem hasShadowing_def (f : X → X) : HasShadowing f =
    (∀ ε > 0, ∃ δ > 0, ∀ x, IsPseudoOrbit f δ x → ∃ z, Shadows f ε x z) := by rfl
/-- Unfolding characterization of `HasShadowing`. -/
@[simp, grind =] theorem hasShadowing_iff {f : X → X} : HasShadowing f ↔
    ∀ ε > 0, ∃ δ > 0, ∀ x, IsPseudoOrbit f δ x → ∃ z, Shadows f ε x z := by rfl

/-- Equivalence between `HasShadowing` and `Dynamics.HasShadowing` on normed additive groups. -/
theorem hasShadowing_iff_dynamics_hasShadowing {f : X → X} :
    HasShadowing f ↔ Dynamics.HasShadowing f := by
  rw [hasShadowing_iff, Dynamics.hasShadowing_iff]
  refine ⟨fun hf ε hε ↦ ?_, fun hf ε hε ↦ ?_⟩
  · obtain ⟨δ, hδ, H⟩ := hf (ε / 2) (half_pos hε)
    refine ⟨δ, hδ, fun x hx ↦ ?_⟩
    obtain ⟨z, hz⟩ := H x fun n ↦ by
      simpa only [dist_eq_norm] using (Dynamics.isDeltaPseudoOrbit_iff.mp hx n).le
    exact ⟨z, fun j ↦ by rw [dist_comm, dist_eq_norm]; exact (hz j).trans_lt (half_lt_self hε)⟩
  · obtain ⟨δ, hδ, H⟩ := hf ε hε
    refine ⟨δ / 2, half_pos hδ, fun x hx ↦ ?_⟩
    obtain ⟨z, hz⟩ := H x <| Dynamics.isDeltaPseudoOrbit_iff.mpr fun j ↦ by
      rw [dist_eq_norm]; exact (hx j).trans_lt (half_lt_self hδ)
    exact ⟨z, fun n ↦ by rw [← dist_eq_norm, dist_comm]; exact (hz n).le⟩

/-- Positive expansivity of $f : X \to X$. -/
def IsExpansive (f : X → X) : Prop := ∃ c > 0, ∀ x y, x ≠ y → ∃ n : ℕ, c ≤ ‖f^[n] x - f^[n] y‖
/-- Definitional unfolding of `IsExpansive`. -/
theorem isExpansive_def (f : X → X) :
    IsExpansive f = (∃ c > 0, ∀ x y, x ≠ y → ∃ n : ℕ, c ≤ ‖f^[n] x - f^[n] y‖) := by rfl
/-- Unfolding characterization of `IsExpansive`. -/
@[simp, grind =] theorem isExpansive_iff {f : X → X} :
    IsExpansive f ↔ ∃ c > 0, ∀ x y, x ≠ y → ∃ n : ℕ, c ≤ ‖f^[n] x - f^[n] y‖ := by rfl

/-- Lipschitz structural stability of $f : X \to X$. -/
def IsLipschitzStructurallyStable (f : X → X) : Prop :=
  ∃ δ > 0, ∀ φ, IsDeltaLipschitz φ δ → IsTopologicallyConjugate f (f + φ)
/-- Definitional unfolding of `IsLipschitzStructurallyStable`. -/
theorem isLipschitzStructurallyStable_def (f : X → X) : IsLipschitzStructurallyStable f =
    (∃ δ > 0, ∀ φ, IsDeltaLipschitz φ δ → IsTopologicallyConjugate f (f + φ)) := by rfl
/-- Unfolding characterization of `IsLipschitzStructurallyStable`. -/
@[simp, grind =] theorem isLipschitzStructurallyStable_iff {f : X → X} :
    IsLipschitzStructurallyStable f ↔
      ∃ δ > 0, ∀ φ, IsDeltaLipschitz φ δ → IsTopologicallyConjugate f (f + φ) := by rfl

/-- Strong Lipschitz structural stability of $f : X \to X$. -/
def IsStronglyLipschitzStructurallyStable (f : X → X) : Prop :=
  ∀ ε > 0, ∃ δ > 0, ∀ φ, IsDeltaLipschitz φ δ →
    ∃ h : X ≃ₜ X, (∀ x, ‖h x - x‖ ≤ ε) ∧ ∀ x, f (h x) = h (f x + φ x)
/-- Definitional unfolding of `IsStronglyLipschitzStructurallyStable`. -/
theorem isStronglyLipschitzStructurallyStable_def (f : X → X) :
    IsStronglyLipschitzStructurallyStable f = (∀ ε > 0, ∃ δ > 0, ∀ φ, IsDeltaLipschitz φ δ →
      ∃ h : X ≃ₜ X, (∀ x, ‖h x - x‖ ≤ ε) ∧ ∀ x, f (h x) = h (f x + φ x)) := by rfl
/-- Unfolding characterization of `IsStronglyLipschitzStructurallyStable`. -/
@[simp, grind =] theorem isStronglyLipschitzStructurallyStable_iff {f : X → X} :
    IsStronglyLipschitzStructurallyStable f ↔ ∀ ε > 0, ∃ δ > 0, ∀ φ, IsDeltaLipschitz φ δ →
      ∃ h : X ≃ₜ X, (∀ x, ‖h x - x‖ ≤ ε) ∧ ∀ x, f (h x) = h (f x + φ x) := by rfl
/-- Strong Lipschitz structural stability implies Lipschitz structural stability. -/
theorem IsStronglyLipschitzStructurallyStable.isLipschitzStructurallyStable {f : X → X}
    (hf : IsStronglyLipschitzStructurallyStable f) : IsLipschitzStructurallyStable f := by
  obtain ⟨δ, hδ, H⟩ := hf 1 zero_lt_one
  exact ⟨δ, hδ, fun φ hφ ↦ let ⟨h, _, hconj⟩ := H φ hφ; ⟨h, hconj⟩⟩

/-- Local constancy of $f : X \to X$ at $x \in X$ on some open ball $B(x, \varepsilon)$. -/
def IsLocallyConstantAt (f : X → X) (x : X) : Prop := ∃ ε > 0, ∃ c, ∀ z ∈ Metric.ball x ε, f z = c
/-- Definitional unfolding of `IsLocallyConstantAt`. -/
theorem isLocallyConstantAt_def (f : X → X) (x : X) :
    IsLocallyConstantAt f x = (∃ ε > 0, ∃ c, ∀ z ∈ Metric.ball x ε, f z = c) := by rfl
/-- Unfolding characterization of `IsLocallyConstantAt`. -/
@[simp, grind =] theorem isLocallyConstantAt_iff {f : X → X} {x : X} :
    IsLocallyConstantAt f x ↔ ∃ ε > 0, ∃ c, ∀ z ∈ Metric.ball x ε, f z = c := by rfl

/-- A map $f : X \to X$ is nowhere locally constant if it has no locally constant points. -/
def IsNowhereLocallyConstant (f : X → X) : Prop := ∀ x, ¬ IsLocallyConstantAt f x
/-- Definitional unfolding of `IsNowhereLocallyConstant`. -/
theorem isNowhereLocallyConstant_def (f : X → X) :
    IsNowhereLocallyConstant f = ∀ x, ¬ IsLocallyConstantAt f x := by rfl
/-- Unfolding characterization of `IsNowhereLocallyConstant`. -/
@[simp, grind =] theorem isNowhereLocallyConstant_iff {f : X → X} :
    IsNowhereLocallyConstant f ↔ ∀ x, ¬ IsLocallyConstantAt f x := by rfl

/-- A subset $s \subseteq X$ is $\rho$-open if $\rho > 0$ and $\overline{B}(x, \rho) \subseteq s$
for every $x \in s$. -/
def IsRhoOpen (s : Set X) (ρ : ℝ) : Prop := 0 < ρ ∧ ∀ x ∈ s, Metric.closedBall x ρ ⊆ s
/-- Definitional unfolding of `IsRhoOpen`. -/
theorem isRhoOpen_def (s : Set X) (ρ : ℝ) :
    IsRhoOpen s ρ = (0 < ρ ∧ ∀ x ∈ s, Metric.closedBall x ρ ⊆ s) := by rfl
/-- Unfolding characterization of `IsRhoOpen`. -/
@[simp, grind =] theorem isRhoOpen_iff {s : Set X} {ρ : ℝ} :
    IsRhoOpen s ρ ↔ 0 < ρ ∧ ∀ x ∈ s, Metric.closedBall x ρ ⊆ s := by rfl
/-- Every $\rho$-open set is open. -/
theorem IsRhoOpen.isOpen {s : Set X} {ρ : ℝ} (hs : IsRhoOpen s ρ) : IsOpen s :=
  Metric.isOpen_iff.mpr fun x hx ↦ ⟨ρ, hs.1, Metric.ball_subset_closedBall.trans (hs.2 x hx)⟩
/-- The complement of a $\rho$-open set is $\rho$-open. -/
theorem IsRhoOpen.compl {s : Set X} {ρ : ℝ} (hs : IsRhoOpen s ρ) : IsRhoOpen sᶜ ρ :=
  ⟨hs.1, fun x hx y hy hys ↦ hx (hs.2 y hys (by simpa [dist_comm] using hy))⟩
/-- Monotonicity of `IsRhoOpen` under decreasing positive radii. -/
theorem IsRhoOpen.mono {s : Set X} {ρ₁ ρ₂ : ℝ} (hs : IsRhoOpen s ρ₂) (hρ₁ : 0 < ρ₁)
    (hle : ρ₁ ≤ ρ₂) : IsRhoOpen s ρ₁ :=
  ⟨hρ₁, fun x hx ↦ (Metric.closedBall_subset_closedBall hle).trans (hs.2 x hx)⟩

/-- Every open compact subset of a normed additive group is $\rho$-open for some $\rho > 0$. -/
theorem isRhoOpen_of_isOpen_isCompact {s : Set X} (ho : IsOpen s) (hc : IsCompact s) :
    ∃ ρ > 0, IsRhoOpen s ρ := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact ⟨1, zero_lt_one, zero_lt_one, by simp⟩
  · choose r hr_pos hr_sub using fun x : s ↦ Metric.isOpen_iff.mp ho x.1 x.2
    obtain ⟨t, ht_sub⟩ := hc.elim_finite_subcover (fun x : s ↦ Metric.ball (x : X) (r x / 2))
      (fun _ ↦ Metric.isOpen_ball) fun y hy ↦
        Set.mem_iUnion.mpr ⟨⟨y, hy⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨y, hy⟩))⟩
    have ht_ne : t.Nonempty := by
      by_contra! hemp; obtain ⟨y, hy⟩ := hne; simpa [hemp] using ht_sub hy
    let ρ := (t.inf' ht_ne r) / 3
    have hρ : 0 < ρ := div_pos ((Finset.lt_inf'_iff ht_ne).mpr fun x _ ↦ hr_pos x) (by norm_num)
    refine ⟨ρ, hρ, hρ, fun y hy z hz ↦ ?_⟩
    obtain ⟨x, hxt, hyx⟩ := Set.mem_iUnion₂.mp (ht_sub hy)
    have hρ_le : ρ ≤ r x / 3 := div_le_div_of_nonneg_right (Finset.inf'_le r hxt) (by norm_num)
    have hyx' : dist y x < r x / 2 := Metric.mem_ball.mp hyx
    have hzx : dist z y ≤ ρ := Metric.mem_closedBall.mp hz
    have hrx : 0 < r x := hr_pos x
    exact hr_sub x (Metric.mem_ball.mpr ((dist_triangle z y x).trans_lt (by linarith)))

/-- A $(c_1, c_2)$-bi-Lipschitz contraction $R : X \to X$ with $0 < c_1 \le c_2 < 1$. -/
def IsBiLipschitzContraction (c₁ c₂ : ℝ) (R : X → X) : Prop :=
  0 < c₁ ∧ c₁ ≤ c₂ ∧ c₂ < 1 ∧ ∀ x y, c₁ * ‖x - y‖ ≤ ‖R x - R y‖ ∧ ‖R x - R y‖ ≤ c₂ * ‖x - y‖
/-- Definitional unfolding of `IsBiLipschitzContraction`. -/
theorem isBiLipschitzContraction_def (c₁ c₂ : ℝ) (R : X → X) : IsBiLipschitzContraction c₁ c₂ R =
    (0 < c₁ ∧ c₁ ≤ c₂ ∧ c₂ < 1 ∧ ∀ x y, c₁ * ‖x - y‖ ≤ ‖R x - R y‖ ∧ ‖R x - R y‖ ≤ c₂ * ‖x - y‖) :=
  by rfl
/-- Unfolding characterization of `IsBiLipschitzContraction`. -/
@[simp, grind =] theorem isBiLipschitzContraction_iff {c₁ c₂ : ℝ} {R : X → X} :
    IsBiLipschitzContraction c₁ c₂ R ↔ 0 < c₁ ∧ c₁ ≤ c₂ ∧ c₂ < 1 ∧
      ∀ x y, c₁ * ‖x - y‖ ≤ ‖R x - R y‖ ∧ ‖R x - R y‖ ≤ c₂ * ‖x - y‖ := by rfl
/-- Every bi-Lipschitz contraction is a contraction. -/
theorem IsBiLipschitzContraction.isContraction {c₁ c₂ : ℝ} {R : X → X}
    (hR : IsBiLipschitzContraction c₁ c₂ R) : IsContraction R :=
  ⟨c₂, (hR.1.trans_le hR.2.1).le, hR.2.2.1, fun x y ↦ (hR.2.2.2 x y).2⟩
/-- Every bi-Lipschitz contraction is continuous. -/
theorem IsBiLipschitzContraction.continuous {c₁ c₂ : ℝ} {R : X → X}
    (hR : IsBiLipschitzContraction c₁ c₂ R) : Continuous R := hR.isContraction.continuous

private lemma IsBiLipschitzContraction.antilipschitzWith {c₁ c₂ : ℝ} {R : X → X}
    (hR : IsBiLipschitzContraction c₁ c₂ R) : AntilipschitzWith (Real.toNNReal c₁⁻¹) R := by
  refine AntilipschitzWith.of_le_mul_dist fun x y ↦ ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hR.1.le), dist_eq_norm, dist_eq_norm]
  exact (le_inv_mul_iff₀ hR.1).mpr (hR.2.2.2 x y).1

/-- Every bi-Lipschitz contraction is injective. -/
theorem IsBiLipschitzContraction.injective {c₁ c₂ : ℝ} {R : X → X}
    (hR : IsBiLipschitzContraction c₁ c₂ R) : Function.Injective R :=
  hR.antilipschitzWith.injective
/-- On a complete normed additive group, the range of a bi-Lipschitz contraction is closed. -/
theorem IsBiLipschitzContraction.isClosed_range [CompleteSpace X] {c₁ c₂ : ℝ} {R : X → X}
    (hR : IsBiLipschitzContraction c₁ c₂ R) : IsClosed (Set.range R) :=
  hR.antilipschitzWith.isClosed_range
    hR.isContraction.exists_contractingWith.choose_spec.toLipschitzWith.uniformContinuous

end DynamicalDefinitions

/-! ### Conjugacy invariance of shadowing on compact spaces -/

section ShadowingConjugacy

/-- Conjugacy by a homeomorphism between compact pseudometric spaces preserves
`Dynamics.HasShadowing`. -/
theorem dynamics_hasShadowing_of_homeomorph_conj {Y₁ Y₂ : Type*} [PseudoMetricSpace Y₁]
    [CompactSpace Y₁] [PseudoMetricSpace Y₂] [CompactSpace Y₂] {f₁ : Y₁ → Y₁} {f₂ : Y₂ → Y₂}
    (w : Y₁ ≃ₜ Y₂) (hconj : ∀ y, f₂ (w y) = w (f₁ y)) (hf₁ : Dynamics.HasShadowing f₁) :
    Dynamics.HasShadowing f₂ := by
  rw [Dynamics.hasShadowing_iff] at hf₁ ⊢; intro ε hε
  obtain ⟨ε₁, hε₁, hw_uc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous w.continuous) ε hε
  obtain ⟨δ₁, hδ₁, H₁⟩ := hf₁ ε₁ hε₁
  obtain ⟨δ, hδ, hws_uc⟩ := Metric.uniformContinuous_iff.mp
    (CompactSpace.uniformContinuous_of_continuous w.symm.continuous) δ₁ hδ₁
  refine ⟨δ, hδ, fun x hx ↦ ?_⟩
  obtain ⟨z₁, hz₁⟩ := H₁ (fun j ↦ w.symm (x j)) <| Dynamics.isDeltaPseudoOrbit_iff.mpr fun j ↦ by
    have heq : f₁ (w.symm (x j)) = w.symm (f₂ (x j)) :=
      w.injective (by rw [← hconj, w.apply_symm_apply, w.apply_symm_apply])
    rw [heq]; exact hws_uc (Dynamics.isDeltaPseudoOrbit_iff.mp hx j)
  refine ⟨w z₁, fun j ↦ ?_⟩
  rw [(Function.Semiconj.iterate_right (fun z ↦ (hconj z).symm) j z₁).symm,
    ← w.apply_symm_apply (x j)]
  exact hw_uc (hz₁ j)

/-- Conjugacy by a homeomorphism between compact normed additive groups preserves `HasShadowing`.
-/
theorem hasShadowing_of_homeomorph_conj {X Y : Type*} [NormedAddCommGroup X] [CompactSpace X]
    [NormedAddCommGroup Y] [CompactSpace Y] {f : X → X} {g : Y → Y} (w : X ≃ₜ Y)
    (hconj : ∀ x, g (w x) = w (f x)) (hf : HasShadowing f) : HasShadowing g := by
  rw [hasShadowing_iff_dynamics_hasShadowing] at hf ⊢
  exact dynamics_hasShadowing_of_homeomorph_conj w hconj hf

/-- Topological conjugacy on a compact normed additive group preserves `HasShadowing`. -/
theorem IsTopologicallyConjugate.hasShadowing {X : Type*} [NormedAddCommGroup X] [CompactSpace X]
    {f g : X → X} (h : IsTopologicallyConjugate f g) (hf : HasShadowing f) : HasShadowing g := by
  obtain ⟨w, hw⟩ := h.symm; exact hasShadowing_of_homeomorph_conj w hw hf

end ShadowingConjugacy

/-! ### $p$-adic scaling maps, discrete value-group tightening, and equidistant bounds -/

section PadicScalingAndArithmetic

/-- A map $R : X \to X$ is $p$-scaling if $\|R(x) - R(y)\| = \kappa(\|x - y\|)$ for all $x \neq y$
with $\kappa(p^n) \in \{p^m : m \in \mathbb{Z}\} \cup \{0\}$. -/
def IsScaling {X : Type*} [NormedAddCommGroup X] (p : ℕ) (R : X → X) : Prop :=
  ∃ κ : ℝ → ℝ, (∀ n : ℤ, κ ((p : ℝ) ^ n) = 0 ∨ ∃ m : ℤ, κ ((p : ℝ) ^ n) = (p : ℝ) ^ m) ∧
    ∀ x y, x ≠ y → ‖R x - R y‖ = κ ‖x - y‖
/-- Definitional unfolding of `IsScaling`. -/
theorem isScaling_def {X : Type*} [NormedAddCommGroup X] (p : ℕ) (R : X → X) : IsScaling p R =
    (∃ κ : ℝ → ℝ, (∀ n : ℤ, κ ((p : ℝ) ^ n) = 0 ∨ ∃ m : ℤ, κ ((p : ℝ) ^ n) = (p : ℝ) ^ m) ∧
      ∀ x y, x ≠ y → ‖R x - R y‖ = κ ‖x - y‖) := by rfl
/-- Unfolding characterization of `IsScaling`. -/
@[simp, grind =] theorem isScaling_iff {X : Type*} [NormedAddCommGroup X] {p : ℕ} {R : X → X} :
    IsScaling p R ↔ ∃ κ : ℝ → ℝ,
      (∀ n : ℤ, κ ((p : ℝ) ^ n) = 0 ∨ ∃ m : ℤ, κ ((p : ℝ) ^ n) = (p : ℝ) ^ m) ∧
      ∀ x y, x ≠ y → ‖R x - R y‖ = κ ‖x - y‖ := by rfl

private lemma isScaling_iff_of_norm_zpow {X : Type*} [NormedAddCommGroup X] {p : ℕ} {R : X → X}
    (hval : ∀ z : X, ‖z‖ = 0 ∨ ∃ m : ℤ, ‖z‖ = (p : ℝ) ^ m) :
    IsScaling p R ↔ ∀ x₁ x₂ y₁ y₂, ‖x₁ - x₂‖ = ‖y₁ - y₂‖ → ‖R x₁ - R x₂‖ = ‖R y₁ - R y₂‖ := by
  rw [isScaling_iff]
  refine ⟨fun ⟨κ, _, hκ⟩ x₁ x₂ y₁ y₂ hxy ↦ ?_, fun H ↦ ?_⟩
  · rcases eq_or_ne x₁ x₂ with rfl | hx
    · rw [sub_self, norm_zero, eq_comm, norm_eq_zero, sub_eq_zero] at hxy; simp [hxy]
    · have hy : y₁ ≠ y₂ := fun h ↦ hx (sub_eq_zero.mp (norm_eq_zero.mp (by simp [hxy, h])))
      rw [hκ x₁ x₂ hx, hκ y₁ y₂ hy, hxy]
  · classical
    let κ : ℝ → ℝ := fun r ↦
      if h : ∃ u : X × X, u.1 ≠ u.2 ∧ ‖u.1 - u.2‖ = r then ‖R h.choose.1 - R h.choose.2‖ else 0
    refine ⟨κ, fun _ ↦ ?_, fun x y hxy ↦ ?_⟩
    · dsimp only [κ]; split_ifs with h
      · exact hval (R h.choose.1 - R h.choose.2)
      · exact .inl rfl
    · have hex : ∃ u : X × X, u.1 ≠ u.2 ∧ ‖u.1 - u.2‖ = ‖x - y‖ := ⟨(x, y), hxy, rfl⟩
      dsimp only [κ]; rw [dite_eq_left hex]
      exact H x y hex.choose.1 hex.choose.2 hex.choose_spec.2.symm

variable {p : ℕ} [hp : Fact p.Prime]

/-- A map $f : \mathbb{Z}_p \to \mathbb{Z}_p$ is $(p^{-k}, p^m)$-locally scaling ($1 \le m \le k$).
-/
def IsLocallyScaling (k m : ℕ) (f : ℤ_[p] → ℤ_[p]) : Prop :=
  1 ≤ m ∧ m ≤ k ∧ ∀ x y, ‖x - y‖ ≤ (p : ℝ) ^ (-(k : ℤ)) → ‖f x - f y‖ = (p : ℝ) ^ (m : ℤ) * ‖x - y‖
/-- Definitional unfolding of `IsLocallyScaling`. -/
theorem isLocallyScaling_def (k m : ℕ) (f : ℤ_[p] → ℤ_[p]) : IsLocallyScaling k m f =
    (1 ≤ m ∧ m ≤ k ∧ ∀ x y, ‖x - y‖ ≤ (p : ℝ) ^ (-(k : ℤ)) →
      ‖f x - f y‖ = (p : ℝ) ^ (m : ℤ) * ‖x - y‖) := by rfl
/-- Unfolding characterization of `IsLocallyScaling`. -/
@[simp, grind =] theorem isLocallyScaling_iff {k m : ℕ} {f : ℤ_[p] → ℤ_[p]} :
    IsLocallyScaling k m f ↔ 1 ≤ m ∧ m ≤ k ∧ ∀ x y,
      ‖x - y‖ ≤ (p : ℝ) ^ (-(k : ℤ)) → ‖f x - f y‖ = (p : ℝ) ^ (m : ℤ) * ‖x - y‖ := by rfl

/-- The canonical base-$p$ shift $\sigma : \mathbb{Z}_p \to \mathbb{Z}_p$ (`PadicInt.digitShift`)
is a $(p^{-1}, p)$-locally scaling map. -/
theorem isLocallyScaling_digitShift : IsLocallyScaling 1 1 (PadicInt.digitShift (p := p)) := by
  refine ⟨le_rfl, le_rfl, fun x y hxy ↦ ?_⟩
  have hdvd : (p : ℤ_[p]) ^ 1 ∣ y - x := by
    have hmem := (PadicInt.norm_le_pow_iff_mem_span_pow (y - x) 1).mp (by rwa [norm_sub_rev])
    rwa [Ideal.mem_span_singleton] at hmem
  have hd0 : x.digit 0 = y.digit 0 := by
    rw [PadicInt.digit_zero, PadicInt.digit_zero, ← PadicInt.val_toZModPow_eq_appr,
      ← PadicInt.val_toZModPow_eq_appr]
    exact congrArg ZMod.val ((PadicInt.toZModPow_eq_iff_dvd_sub 1).mpr hdvd)
  have hsub : x - y = (p : ℤ_[p]) * (x.digitShift - y.digitShift) := by
    conv_lhs =>
      rw [PadicInt.eq_digit_zero_add_mul_digitShift x, PadicInt.eq_digit_zero_add_mul_digitShift y]
    rw [hd0]; ring
  rw [Nat.cast_one, zpow_one, show ‖x - y‖ = (p : ℝ)⁻¹ * ‖x.digitShift - y.digitShift‖ by
    rw [hsub, norm_mul, PadicInt.norm_p], ← mul_assoc,
    mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero), one_mul]

/-- Every element of $\mathbb{Q}_p$ is either $0$ or has norm $p^n$ for some $n \in \mathbb{Z}$. -/
theorem padic_norm_eq_zpow_or_zero (x : ℚ_[p]) : x = 0 ∨ ∃ n : ℤ, ‖x‖ = (p : ℝ) ^ n :=
  (eq_or_ne x 0).imp id fun hx ↦ ⟨-x.valuation, Padic.norm_eq_zpow_neg_valuation hx⟩
/-- Every element of $\mathbb{Z}_p$ is $0$ or has norm $p^{-n}$ for some $n \in \mathbb{N}$. -/
theorem padicInt_norm_eq_zpow_or_zero (x : ℤ_[p]) : x = 0 ∨ ∃ n : ℕ, ‖x‖ = (p : ℝ) ^ (-(n : ℤ)) :=
  (eq_or_ne x 0).imp id fun hx ↦ ⟨x.valuation, PadicInt.norm_eq_zpow_neg_valuation hx⟩
/-- On $\mathbb{Z}_p$, $R$ is $p$-scaling iff $\|R(x_1) - R(x_2)\|_p$ depends only on $\|x_1-x_2\|$.
-/
theorem isScaling_padicInt_iff {R : ℤ_[p] → ℤ_[p]} :
    IsScaling p R ↔ ∀ x₁ x₂ y₁ y₂, ‖x₁ - x₂‖ = ‖y₁ - y₂‖ → ‖R x₁ - R x₂‖ = ‖R y₁ - R y₂‖ :=
  isScaling_iff_of_norm_zpow fun z ↦
    (padicInt_norm_eq_zpow_or_zero z).elim (fun h ↦ .inl (by simp [h])) fun ⟨n, hn⟩ ↦
      .inr ⟨-(n : ℤ), hn⟩
/-- On $\mathbb{Q}_p$, $R$ is $p$-scaling iff $\|R(x_1)-R(x_2)\|_p$ depends on $\|x_1-x_2\|_p$. -/
theorem isScaling_padic_iff {R : ℚ_[p] → ℚ_[p]} :
    IsScaling p R ↔ ∀ x₁ x₂ y₁ y₂, ‖x₁ - x₂‖ = ‖y₁ - y₂‖ → ‖R x₁ - R x₂‖ = ‖R y₁ - R y₂‖ :=
  isScaling_iff_of_norm_zpow fun z ↦
    (padic_norm_eq_zpow_or_zero z).elim (fun h ↦ .inl (by simp [h])) .inr
/-- Contraction tightening on $\mathbb{Q}_p$: $\|R(x) - R(y)\|_p \le p^{-1} \|x - y\|_p$. -/
theorem norm_sub_le_inv_p_mul_of_isContraction_padic {R : ℚ_[p] → ℚ_[p]} (hR : IsContraction R)
    (x y : ℚ_[p]) : ‖R x - R y‖ ≤ (p : ℝ)⁻¹ * ‖x - y‖ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · obtain ⟨c, _, hc1, hc⟩ := hR
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hlt : ‖R x - R y‖ < (p : ℝ) ^ (-(x - y).valuation) :=
      (Padic.norm_eq_zpow_neg_valuation hne) ▸
        (hc x y).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hne) hc1)
    have hle := (Padic.norm_lt_pow_iff_norm_le_pow_sub_one (R x - R y) (-(x - y).valuation)).mp hlt
    rwa [zpow_sub_one₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero), mul_comm,
      ← Padic.norm_eq_zpow_neg_valuation hne] at hle
/-- Contraction tightening on $\mathbb{Z}_p$: $\|R(x) - R(y)\|_p \le p^{-1} \|x - y\|_p$. -/
theorem norm_sub_le_inv_p_mul_of_isContraction_padicInt {R : ℤ_[p] → ℤ_[p]} (hR : IsContraction R)
    (x y : ℤ_[p]) : ‖R x - R y‖ ≤ (p : ℝ)⁻¹ * ‖x - y‖ := by
  rcases eq_or_ne x y with rfl | hxy
  · simp
  · obtain ⟨c, _, hc1, hc⟩ := hR
    have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
    have hlt : ‖R x - R y‖ < (p : ℝ) ^ (-(x - y).valuation : ℤ) :=
      (PadicInt.norm_eq_zpow_neg_valuation hne) ▸
        (hc x y).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hne) hc1)
    have hle :=
      (PadicInt.norm_lt_pow_iff_norm_le_pow_sub_one (R x - R y) (-(x - y).valuation : ℤ)).mp hlt
    rwa [zpow_sub_one₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero), mul_comm,
      ← PadicInt.norm_eq_zpow_neg_valuation hne] at hle
/-- Every contraction on $\mathbb{Q}_p$ contracts distances by at least $1 / 2$. -/
theorem norm_sub_le_half_mul_of_isContraction_padic {R : ℚ_[p] → ℚ_[p]} (hR : IsContraction R)
    (x y : ℚ_[p]) : ‖R x - R y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
  refine (norm_sub_le_inv_p_mul_of_isContraction_padic hR x y).trans ?_
  gcongr; rw [one_div]; exact inv_anti₀ zero_lt_two (Nat.cast_le.mpr hp.out.two_le)
/-- Every contraction on $\mathbb{Z}_p$ contracts distances by at least $1 / 2$. -/
theorem norm_sub_le_half_mul_of_isContraction_padicInt {R : ℤ_[p] → ℤ_[p]} (hR : IsContraction R)
    (x y : ℤ_[p]) : ‖R x - R y‖ ≤ (1 / 2 : ℝ) * ‖x - y‖ := by
  refine (norm_sub_le_inv_p_mul_of_isContraction_padicInt hR x y).trans ?_
  gcongr; rw [one_div]; exact inv_anti₀ zero_lt_two (Nat.cast_le.mpr hp.out.two_le)
/-- Every contraction on $\mathbb{Q}_p$ has extended Lipschitz constant at most $p^{-1}$. -/
theorem lipConst_le_inv_p_of_isContraction_padic {R : ℚ_[p] → ℚ_[p]} (hR : IsContraction R) :
    lipConst R ≤ (p : ℝ≥0∞)⁻¹ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have h := (lipConst_le_ofReal_iff (inv_nonneg.mpr hp_pos.le)).mpr
    (norm_sub_le_inv_p_mul_of_isContraction_padic hR)
  rwa [ENNReal.ofReal_inv_of_pos hp_pos, ENNReal.ofReal_natCast] at h
/-- Every contraction on $\mathbb{Z}_p$ has extended Lipschitz constant at most $p^{-1}$. -/
theorem lipConst_le_inv_p_of_isContraction_padicInt {R : ℤ_[p] → ℤ_[p]} (hR : IsContraction R) :
    lipConst R ≤ (p : ℝ≥0∞)⁻¹ := by
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.out.pos
  have h := (lipConst_le_ofReal_iff (inv_nonneg.mpr hp_pos.le)).mpr
    (norm_sub_le_inv_p_mul_of_isContraction_padicInt hR)
  rwa [ENNReal.ofReal_inv_of_pos hp_pos, ENNReal.ofReal_natCast] at h
/-- Any pairwise $r$-equidistant ($r > 0$) finite subset of $\mathbb{Q}_p$ has size $\le p$. -/
theorem card_le_p_of_equidistant_padic {S : Finset ℚ_[p]} {r : ℝ} (hr : 0 < r)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ‖x - y‖ = r) : S.card ≤ p := by
  let _ : NeZero p := ⟨hp.out.ne_zero⟩
  by_cases hcard : S.card ≤ 1
  · exact hcard.trans hp.out.one_lt.le
  · obtain ⟨x₀, hx₀, y₀, hy₀, hxy₀⟩ := Finset.one_lt_card.mp (not_le.mp hcard)
    have hne₀ : x₀ - y₀ ≠ 0 := norm_ne_zero_iff.mp ((hS x₀ hx₀ y₀ hy₀ hxy₀).trans_ne hr.ne')
    let n : ℤ := (x₀ - y₀).valuation
    have hr_eq : r = (p : ℝ) ^ (-n) :=
      (hS x₀ hx₀ y₀ hy₀ hxy₀).symm.trans (Padic.norm_eq_zpow_neg_valuation hne₀)
    have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
    have hznorm : ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ‖(u - v) * (p : ℚ_[p]) ^ (-n)‖ = 1 :=
      fun u hu v hv huv ↦ by
        rw [norm_mul, hS u hu v hv huv, hr_eq, norm_zpow, Padic.norm_p, inv_zpow', neg_neg,
          ← zpow_add₀ hp0, neg_add_cancel, zpow_zero]
    have hle1 : ∀ x : S, ‖(x.1 - x₀) * (p : ℚ_[p]) ^ (-n)‖ ≤ 1 := fun x ↦
      (eq_or_ne x.1 x₀).elim (fun h ↦ by simp [h]) fun h ↦ (hznorm x.1 x.2 x₀ hx₀ h).le
    let z : S → ℤ_[p] := fun x ↦ ⟨(x.1 - x₀) * (p : ℚ_[p]) ^ (-n), hle1 x⟩
    have hinj : Function.Injective (fun x : S ↦ PadicInt.toZMod (z x)) := fun a b hab ↦ by
      by_contra hab_ne
      have hsub : PadicInt.toZMod (z a - z b) = 0 := by rw [map_sub, sub_eq_zero]; exact hab
      have hlt1 : ‖z a - z b‖ < 1 :=
        (PadicInt.norm_lt_one_iff_dvd _).mpr ((PadicInt.toZMod_eq_zero_iff_dvd _).mp hsub)
      have heq : ((z a - z b : ℤ_[p]) : ℚ_[p]) = (a.1 - b.1) * (p : ℚ_[p]) ^ (-n) := by
        rw [PadicInt.coe_sub]; dsimp only [z]; ring
      rw [PadicInt.norm_def, heq, hznorm a.1 a.2 b.1 b.2 (Subtype.coe_ne_coe.mpr hab_ne)] at hlt1
      exact lt_irrefl (1 : ℝ) hlt1
    simpa [Fintype.card_coe, ZMod.card] using Fintype.card_le_of_injective _ hinj

/-- Any pairwise $r$-equidistant ($r > 0$) finite subset of $\mathbb{Z}_p$ has cardinality $\le p$.
-/
theorem card_le_p_of_equidistant_padicInt {S : Finset ℤ_[p]} {r : ℝ} (hr : 0 < r)
    (hS : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → ‖x - y‖ = r) : S.card ≤ p := by
  let emb : ℤ_[p] ↪ ℚ_[p] := ⟨(↑), Subtype.val_injective⟩
  have hemb : ∀ u : ℤ_[p], emb u = (u : ℚ_[p]) := fun _ ↦ rfl
  have h := card_le_p_of_equidistant_padic (S := S.map emb) hr fun x hx y hy hxy ↦ by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hx; obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp hy
    rw [hemb, hemb, ← PadicInt.coe_sub, PadicInt.norm_coe]
    exact hS a ha b hb fun hab ↦ hxy (congrArg emb hab)
  simpa using h

end PadicScalingAndArithmetic

/-! ### Canonical $p$-adic fractional part $\{x\}_p$ and integer part $\lfloor x \rfloor_p$ -/

section PadicFractAndIntPart

variable {p : ℕ} [hp : Fact p.Prime]

private lemma exists_fract_repr (x : ℚ_[p]) :
    ∃ k m : ℕ, m < p ^ k ∧ ‖x - (m : ℚ_[p]) / (p : ℚ_[p]) ^ k‖ ≤ 1 := by
  by_cases hx : ‖x‖ ≤ 1
  · exact ⟨0, 0, by simp, by simpa using hx⟩
  · have hx0 : x ≠ 0 := by rintro rfl; simp at hx
    have hval : x.valuation < 0 := not_le.mp ((Padic.norm_le_one_iff_val_nonneg x).not.mp hx)
    let k : ℕ := (-x.valuation).toNat
    have hk : (k : ℤ) = -x.valuation := Int.toNat_of_nonneg (by omega)
    have hpq0 : (p : ℚ_[p]) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr hp.out.ne_zero)
    have hy : ‖(p : ℚ_[p]) ^ k * x‖ ≤ 1 := by
      rw [norm_mul, Padic.norm_p_pow, Padic.norm_eq_zpow_neg_valuation hx0, ← hk,
        ← zpow_add₀ (Nat.cast_ne_zero.mpr hp.out.ne_zero), neg_add_cancel, zpow_zero]
    let yInt : ℤ_[p] := ⟨(p : ℚ_[p]) ^ k * x, hy⟩
    refine ⟨k, yInt.appr k, yInt.appr_lt k, ?_⟩
    have hdvd : yInt - (yInt.appr k : ℤ_[p]) ∈ Ideal.span {(p : ℤ_[p]) ^ k} :=
      Ideal.mem_span_singleton.mpr (PadicInt.dvd_sub_appr yInt k)
    have h1 := (PadicInt.norm_le_pow_iff_mem_span_pow (yInt - (yInt.appr k : ℤ_[p])) k).mpr hdvd
    rw [PadicInt.norm_def, PadicInt.coe_sub, PadicInt.coe_natCast] at h1
    rw [show x - (yInt.appr k : ℚ_[p]) / (p : ℚ_[p]) ^ k =
      ((p : ℚ_[p]) ^ k * x - (yInt.appr k : ℚ_[p])) / (p : ℚ_[p]) ^ k by field_simp [hpq0],
      norm_div, Padic.norm_p_pow]
    exact (div_le_one (zpow_pos (Nat.cast_pos.mpr hp.out.pos) _)).mpr h1

private lemma fract_repr_unique {k₁ m₁ k₂ m₂ : ℕ} (hm₁ : m₁ < p ^ k₁) (hm₂ : m₂ < p ^ k₂)
    {x : ℚ_[p]} (h₁ : ‖x - (m₁ : ℚ_[p]) / (p : ℚ_[p]) ^ k₁‖ ≤ 1)
    (h₂ : ‖x - (m₂ : ℚ_[p]) / (p : ℚ_[p]) ^ k₂‖ ≤ 1) :
    (m₁ : ℚ_[p]) / (p : ℚ_[p]) ^ k₁ = (m₂ : ℚ_[p]) / (p : ℚ_[p]) ^ k₂ := by
  set q₁ : ℚ_[p] := (m₁ : ℚ_[p]) / (p : ℚ_[p]) ^ k₁
  set q₂ : ℚ_[p] := (m₂ : ℚ_[p]) / (p : ℚ_[p]) ^ k₂
  have hdiff : ‖q₁ - q₂‖ ≤ 1 := by
    rw [show q₁ - q₂ = (x - q₂) + -(x - q₁) by ring]
    exact (Padic.nonarchimedean _ _).trans (max_le h₂ ((norm_neg _).trans_le h₁))
  have hpq : (p : ℚ_[p]) ≠ 0 := Nat.cast_ne_zero.mpr hp.out.ne_zero
  let N : ℕ := p ^ (k₁ + k₂); let A : ℕ := m₁ * p ^ k₂; let B : ℕ := m₂ * p ^ k₁
  have hA : (A : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr (by
    dsimp only [A, N]; rw [pow_add]; exact Nat.mul_lt_mul_of_pos_right hm₁ (pow_pos hp.out.pos _))
  have hB : (B : ℤ) < (N : ℤ) := Int.ofNat_lt.mpr (by
    dsimp only [B, N]; rw [pow_add, mul_comm (p ^ k₁)]
    exact Nat.mul_lt_mul_of_pos_right hm₂ (pow_pos hp.out.pos _))
  let D : ℤ := (A : ℤ) - (B : ℤ)
  have hD_eq : (D : ℚ_[p]) = (p : ℚ_[p]) ^ (k₁ + k₂) * (q₁ - q₂) := by
    simp only [D, A, B, q₁, q₂, pow_add]; push_cast; field_simp [hpq]
  have hD_norm : ‖(D : ℚ_[p])‖ ≤ (p : ℝ) ^ (-(k₁ + k₂ : ℕ) : ℤ) := by
    rw [hD_eq, norm_mul, Padic.norm_p_pow]
    exact mul_le_of_le_one_right (zpow_nonneg (Nat.cast_nonneg p) _) hdiff
  obtain ⟨c, hc⟩ := (Padic.norm_int_le_pow_iff_dvd D (k₁ + k₂)).mp hD_norm
  have hc' : (A : ℤ) - (B : ℤ) = (N : ℤ) * c := by simpa [D, N] using hc
  have hA0 : (0 : ℤ) ≤ A := Int.natCast_nonneg A
  have hB0 : (0 : ℤ) ≤ B := Int.natCast_nonneg B
  have hc0 : c = 0 := by
    by_contra hc_ne
    rcases lt_or_gt_of_ne hc_ne with hlt | hgt
    · have : c ≤ -1 := by omega
      nlinarith
    · have : 1 ≤ c := by omega
      nlinarith
  have hD0 : (D : ℚ_[p]) = 0 := by simp [hc, hc0]
  rw [hD_eq, mul_eq_zero, sub_eq_zero] at hD0
  exact hD0.resolve_left (pow_ne_zero _ hpq)

private theorem existsUnique_padicFract (x : ℚ_[p]) :
    ∃! q : ℚ_[p], (∃ k m : ℕ, m < p ^ k ∧ q = (m : ℚ_[p]) / (p : ℚ_[p]) ^ k) ∧ ‖x - q‖ ≤ 1 := by
  obtain ⟨k, m, hm, hnorm⟩ := exists_fract_repr x
  refine ⟨(m : ℚ_[p]) / (p : ℚ_[p]) ^ k, ⟨⟨k, m, hm, rfl⟩, hnorm⟩, ?_⟩
  rintro q ⟨⟨k', m', hm', rfl⟩, hnorm'⟩; exact fract_repr_unique hm' hm hnorm' hnorm

/-- The canonical $p$-adic fractional part $\{x\}_p \in \mathbb{Q}_p$ of $x \in \mathbb{Q}_p$. -/
noncomputable def padicFract (x : ℚ_[p]) : ℚ_[p] := (existsUnique_padicFract x).exists.choose
/-- The $p$-adic integer part $\lfloor x \rfloor_p = x - \{x\}_p \in \mathbb{Z}_p$ of
$x \in \mathbb{Q}_p$. -/
noncomputable def padicIntPart (x : ℚ_[p]) : ℤ_[p] :=
  ⟨x - padicFract x, (existsUnique_padicFract x).exists.choose_spec.2⟩

private lemma coe_padicIntPart (x : ℚ_[p]) : (padicIntPart x : ℚ_[p]) = x - padicFract x := rfl

/-- Canonical rational representation of `padicFract x` as $m / p^k$ with $m < p^k$. -/
theorem exists_nat_lt_pow_padicFract (x : ℚ_[p]) :
    ∃ k m : ℕ, m < p ^ k ∧ padicFract x = (m : ℚ_[p]) / (p : ℚ_[p]) ^ k :=
  (existsUnique_padicFract x).exists.choose_spec.1
/-- Decomposition $x = \{x\}_p + \lfloor x \rfloor_p$ in $\mathbb{Q}_p$. -/
theorem padicFract_add_padicIntPart (x : ℚ_[p]) : padicFract x + (padicIntPart x : ℚ_[p]) = x := by
  rw [coe_padicIntPart, add_sub_cancel]

/-- Uniqueness characterization: if $x = m / p^k + z$ with $m < p^k$ and $z \in \mathbb{Z}_p$,
then $\{x\}_p = m / p^k$ and $\lfloor x \rfloor_p = z$. -/
theorem eq_padicFract_and_eq_padicIntPart {x : ℚ_[p]} {k m : ℕ} {z : ℤ_[p]} (hm : m < p ^ k)
    (hx : x = (m : ℚ_[p]) / (p : ℚ_[p]) ^ k + (z : ℚ_[p])) :
    padicFract x = (m : ℚ_[p]) / (p : ℚ_[p]) ^ k ∧ padicIntPart x = z := by
  have hsub : x - (m : ℚ_[p]) / (p : ℚ_[p]) ^ k = z := by rw [hx, add_sub_cancel_left]
  have hnorm : ‖x - (m : ℚ_[p]) / (p : ℚ_[p]) ^ k‖ ≤ 1 := by
    rw [hsub, PadicInt.norm_coe]; exact PadicInt.norm_le_one z
  have hf : padicFract x = (m : ℚ_[p]) / (p : ℚ_[p]) ^ k :=
    (existsUnique_padicFract x).unique (existsUnique_padicFract x).exists.choose_spec
      ⟨⟨k, m, hm, rfl⟩, hnorm⟩
  exact ⟨hf, PadicInt.ext (by rw [coe_padicIntPart, hf, hsub])⟩
/-- The $p$-adic integer part of an element coerced from $\mathbb{Z}_p$ is itself. -/
@[simp, grind =] theorem padicIntPart_coe (z : ℤ_[p]) : padicIntPart (z : ℚ_[p]) = z :=
  (eq_padicFract_and_eq_padicIntPart (k := 0) (m := 0) (by simp) (by simp)).2
/-- The $p$-adic fractional part of an element coerced from $\mathbb{Z}_p$ is $0$. -/
@[simp, grind =] theorem padicFract_coe (z : ℤ_[p]) : padicFract (z : ℚ_[p]) = 0 := by
  simpa using (eq_padicFract_and_eq_padicIntPart (z := z) (k := 0) (m := 0) (by simp) (by simp)).1

private lemma padicFract_zero : padicFract (0 : ℚ_[p]) = 0 := padicFract_coe 0

/-- The $p$-adic fractional part vanishes whenever $\|x\|_p \le 1$. -/
theorem padicFract_of_norm_le_one {x : ℚ_[p]} (hx : ‖x‖ ≤ 1) : padicFract x = 0 :=
  padicFract_coe ⟨x, hx⟩
/-- Characterization of vanishing $p$-adic fractional part: $\{x\}_p = 0 \iff \|x\|_p \le 1$. -/
@[simp, grind =] theorem padicFract_eq_zero_iff (x : ℚ_[p]) : padicFract x = 0 ↔ ‖x‖ ≤ 1 := by
  refine ⟨fun h ↦ ?_, padicFract_of_norm_le_one⟩
  rw [← padicFract_add_padicIntPart x, h, zero_add, PadicInt.norm_coe]; exact PadicInt.norm_le_one _
/-- Translating by $z \in \mathbb{Z}_p$ shifts the $p$-adic integer part by $z$. -/
@[simp, grind =] theorem padicIntPart_add_coe (x : ℚ_[p]) (z : ℤ_[p]) :
    padicIntPart (x + (z : ℚ_[p])) = padicIntPart x + z := by
  obtain ⟨k, m, hm, hf⟩ := exists_nat_lt_pow_padicFract x
  refine (eq_padicFract_and_eq_padicIntPart hm ?_).2
  rw [PadicInt.coe_add, ← add_assoc, ← hf, padicFract_add_padicIntPart]
/-- Translating by $z \in \mathbb{Z}_p$ leaves the $p$-adic fractional part invariant. -/
@[simp, grind =] theorem padicFract_add_coe (x : ℚ_[p]) (z : ℤ_[p]) :
    padicFract (x + (z : ℚ_[p])) = padicFract x := by
  obtain ⟨k, m, hm, hf⟩ := exists_nat_lt_pow_padicFract x
  rw [hf]; refine (eq_padicFract_and_eq_padicIntPart (z := padicIntPart x + z) hm ?_).1
  rw [PadicInt.coe_add, ← add_assoc, ← hf, padicFract_add_padicIntPart]

private lemma padicFract_padicFract (x : ℚ_[p]) : padicFract (padicFract x) = padicFract x := by
  obtain ⟨k, m, hm, hf⟩ := exists_nat_lt_pow_padicFract x
  rw [hf]; exact (eq_padicFract_and_eq_padicIntPart (z := 0) hm (by simp)).1

/-- Two elements at $p$-adic distance at most $1$ have equal $p$-adic fractional parts. -/
theorem padicFract_eq_of_norm_sub_le_one {x y : ℚ_[p]} (h : ‖x - y‖ ≤ 1) :
    padicFract x = padicFract y := by
  let z : ℤ_[p] := ⟨x - y, h⟩
  rw [show x = y + (z : ℚ_[p]) by simp [z], padicFract_add_coe]
/-- Distinct $p$-adic fractional parts have distance strictly greater than $1$. -/
theorem norm_padicFract_sub_gt_one {x y : ℚ_[p]} (h : padicFract x ≠ padicFract y) :
    1 < ‖padicFract x - padicFract y‖ := by
  by_contra! hle
  have heq := padicFract_eq_of_norm_sub_le_one hle
  rw [padicFract_padicFract, padicFract_padicFract] at heq; exact h heq
/-- When $\{x\}_p \neq \{y\}_p$, $\|x - y\|_p = \|\{x\}_p - \{y\}_p\|_p$. -/
theorem norm_sub_eq_norm_padicFract_sub {x y : ℚ_[p]} (h : padicFract x ≠ padicFract y) :
    ‖x - y‖ = ‖padicFract x - padicFract y‖ := by
  have hgt : 1 < ‖padicFract x - padicFract y‖ := norm_padicFract_sub_gt_one h
  have hle : ‖((padicIntPart x - padicIntPart y : ℤ_[p]) : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one _
  have hdecomp : x - y = (padicFract x - padicFract y) +
      ((padicIntPart x - padicIntPart y : ℤ_[p]) : ℚ_[p]) := by
    push_cast [coe_padicIntPart]; ring
  rw [hdecomp, Padic.add_eq_max_of_ne (hle.trans_lt hgt).ne', max_eq_left (hle.trans hgt.le)]
/-- When $\{x\}_p = \{y\}_p$, $\|x - y\|_p = \|\lfloor x \rfloor_p - \lfloor y \rfloor_p\|_p$. -/
theorem norm_sub_eq_norm_padicIntPart_sub {x y : ℚ_[p]} (h : padicFract x = padicFract y) :
    ‖x - y‖ = ‖padicIntPart x - padicIntPart y‖ := by
  rw [show x - y = ((padicIntPart x - padicIntPart y : ℤ_[p]) : ℚ_[p]) by
    push_cast [coe_padicIntPart]; rw [h]; ring, PadicInt.norm_coe]
/-- Continuity of $\{ \cdot \}_p : \mathbb{Q}_p \to \mathbb{Q}_p$. -/
theorem continuous_padicFract : Continuous (padicFract (p := p)) := by
  rw [continuous_iff_continuousAt]; intro x
  refine ContinuousAt.congr (f := fun _ ↦ padicFract x) continuousAt_const ?_
  filter_upwards [Metric.ball_mem_nhds x zero_lt_one] with y hy
  exact (padicFract_eq_of_norm_sub_le_one (by simpa [dist_eq_norm] using hy.le)).symm
/-- Continuity of $\lfloor \cdot \rfloor_p : \mathbb{Q}_p \to \mathbb{Z}_p$. -/
theorem continuous_padicIntPart : Continuous (padicIntPart (p := p)) :=
  PadicInt.isOpenEmbedding_coe.isEmbedding.continuous_iff.mpr
    (continuous_id.sub continuous_padicFract)
/-- Norm bound $\|\{x\}_p\|_p \le \|x\|_p$. -/
theorem norm_padicFract_le (x : ℚ_[p]) : ‖padicFract x‖ ≤ ‖x‖ := by
  by_cases hx : ‖x‖ ≤ 1
  · rw [padicFract_of_norm_le_one hx, norm_zero]; exact norm_nonneg x
  · have hne : padicFract x ≠ padicFract 0 := by
      rw [padicFract_zero]; exact (padicFract_eq_zero_iff x).not.mpr hx
    have heq := norm_sub_eq_norm_padicFract_sub hne
    rw [padicFract_zero, sub_zero, sub_zero] at heq; exact heq.symm.le
/-- Norm scaling identity $\|p \cdot \{x\}_p\|_p = p^{-1} \|\{x\}_p\|_p$. -/
theorem norm_mul_p_padicFract_le (x : ℚ_[p]) :
    ‖(p : ℚ_[p]) * padicFract x‖ = (p : ℝ)⁻¹ * ‖padicFract x‖ := by rw [norm_mul, Padic.norm_p]

end PadicFractAndIntPart

/-! ### Ultrametric bounded sequence spaces $\ell^\infty(\iota, X)$ -/

section LpInfty

/-- An $\ell^\infty$ product of ultrametric normed additive groups is ultrametric. -/
instance instIsUltrametricDistLpInfty {ι : Type*} {E : ι → Type*}
    [∀ i, NormedAddCommGroup (E i)] [∀ i, IsUltrametricDist (E i)] :
    IsUltrametricDist (lp E ∞) := by
  refine IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm fun x y ↦ ?_
  refine lp.norm_le_of_forall_le (le_max_of_le_left (norm_nonneg x)) fun i ↦ ?_
  exact (IsUltrametricDist.norm_add_le_max (x i) (y i)).trans
    (max_le_max (lp.norm_apply_le_norm ENNReal.top_ne_zero x i)
      (lp.norm_apply_le_norm ENNReal.top_ne_zero y i))

variable {ι : Type*} {X : Type*} [NormedAddCommGroup X]

/-- Constructor for elements of $\ell^\infty(\iota, X)$ from a pointwise norm bound. -/
noncomputable def lpInftyMk (u : ι → X) (hu : ∃ C : ℝ, ∀ i, ‖u i‖ ≤ C) : lp (fun _ : ι ↦ X) ∞ :=
  ⟨u, memℓp_infty ⟨hu.choose, by rintro _ ⟨i, rfl⟩; exact hu.choose_spec i⟩⟩
/-- Definitional unfolding of `lpInftyMk`. -/
theorem lpInftyMk_def (u : ι → X) (hu : ∃ C : ℝ, ∀ i, ‖u i‖ ≤ C) : lpInftyMk u hu =
    ⟨u, memℓp_infty ⟨hu.choose, by rintro _ ⟨i, rfl⟩; exact hu.choose_spec i⟩⟩ := by rfl
/-- Coordinate evaluation of `lpInftyMk`. -/
@[simp, grind =] theorem lpInftyMk_apply (u : ι → X) (hu : ∃ C : ℝ, ∀ i, ‖u i‖ ≤ C) (i : ι) :
    lpInftyMk u hu i = u i := by rfl

/-- Supremum-norm characterization on $\ell^\infty(\iota, X)$ for $C \ge 0$. -/
theorem lp_infty_norm_le_iff {u : lp (fun _ : ι ↦ X) ∞} {C : ℝ} (hC : 0 ≤ C) :
    ‖u‖ ≤ C ↔ ∀ i : ι, ‖u i‖ ≤ C :=
  ⟨fun h i ↦ (lp.norm_apply_le_norm ENNReal.top_ne_zero u i).trans h, lp.norm_le_of_forall_le hC⟩

/-- The bounded sequence space $\ell^\infty(\iota, X)$ over an ultrametric normed additive group
$X$ is ultrametric. -/
theorem isUltrametricDist_lp_infty [IsUltrametricDist X] :
    IsUltrametricDist (lp (fun _ : ι ↦ X) ∞) := inferInstance

/-- Coordinatewise contraction criterion for self-maps of $\ell^\infty(\iota, X)$. -/
theorem isContraction_lp_infty_of_forall_norm_sub_le
    {F : lp (fun _ : ι ↦ X) ∞ → lp (fun _ : ι ↦ X) ∞} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hF : ∀ u v : lp (fun _ : ι ↦ X) ∞, ∀ i : ι, ‖F u i - F v i‖ ≤ c * ‖u - v‖) :
    IsContraction F :=
  ⟨c, hc0, hc1, fun u v ↦ (lp_infty_norm_le_iff (mul_nonneg hc0 (norm_nonneg _))).mpr (hF u v)⟩

/-- Banach fixed-point existence and uniqueness for coordinatewise contractive operators on
$\ell^\infty(\iota, X)$ over a complete normed additive group $X$. -/
theorem exists_unique_lp_infty_fixedPoint [CompleteSpace X]
    {F : lp (fun _ : ι ↦ X) ∞ → lp (fun _ : ι ↦ X) ∞} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1)
    (hF : ∀ u v : lp (fun _ : ι ↦ X) ∞, ∀ i : ι, ‖F u i - F v i‖ ≤ c * ‖u - v‖) :
    ∃! z : lp (fun _ : ι ↦ X) ∞, F z = z :=
  (isContraction_lp_infty_of_forall_norm_sub_le hc0 hc1 hF).exists_unique_fixedPoint

/-- Ultrametric supremum bootstrap on $\ell^\infty(\iota, X)$: if $z \in \ell^\infty(\iota, X)$
satisfies $\|z_i\| \le \max(c \|z_{\sigma(i)}\|, B)$ for all $i \in \iota$ with $0 \le c < 1$ and
$0 \le B$, then $\|z\|_{\ell^\infty} \le B$. -/
theorem lp_infty_norm_le_of_forall_le_max {z : lp (fun _ : ι ↦ X) ∞} {σ : ι → ι} {c B : ℝ}
    (hc0 : 0 ≤ c) (hc1 : c < 1) (hB : 0 ≤ B)
    (hz : ∀ i : ι, ‖z i‖ ≤ max (c * ‖z (σ i)‖) B) : ‖z‖ ≤ B := by
  have hmax_nonneg : 0 ≤ max (c * ‖z‖) B := le_max_of_le_right hB
  have hsup : ‖z‖ ≤ max (c * ‖z‖) B := (lp_infty_norm_le_iff hmax_nonneg).mpr fun i ↦
    (hz i).trans (max_le_max (mul_le_mul_of_nonneg_left
      (lp.norm_apply_le_norm ENNReal.top_ne_zero z (σ i)) hc0) le_rfl)
  rcases le_max_iff.mp hsup with hcz | hBz
  · exact (by nlinarith [norm_nonneg z] : ‖z‖ ≤ 0).trans hB
  · exact hBz

end LpInfty

end Dynamics.PadicNonInvertible
