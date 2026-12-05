module

/- Source paper attribution (adapted work):
   Adapted from: Yi C. Huang and Sijie Luo,
   "On noncommutative Hölder inequality of Sukochev and Zanin for weak Schatten class",
   arXiv:2403.17990, https://arxiv.org/abs/2403.17990.
   Copyright (c) 2024 Yi C. Huang and Sijie Luo, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties.
   Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original authors is implied.
-/

public import PaperLib.Analysis.OperatorIdeal.WeakSchatten.Basic
public import TauCeti.Topology.Order.DecreasingRearrangement

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.Schmidt

/-!
# Singular-Value Step Function and Weak Schatten Setup (`arXiv:2403.17990`)

Formalization of the Section 1 setup from Yi C. Huang and Sijie Luo,
*On noncommutative Hölder inequality of Sukochev and Zanin for weak Schatten class*
(`HuaY-LuoSJ-HolderSchatten.ltx`, lines 331–358).

This module bridges the zero-indexed approximation numbers `ContinuousLinearMap.singularValue`
and the weak Schatten quasi-norms from `PaperLib.Analysis.OperatorIdeal.WeakSchatten.Basic`
with the step-function formulation $\mu(t, T) = \sum_{k=0}^\infty \mu(k, T)\mathbf{1}_{[k,k+1)}(t)$
($t \ge 0$) used in the paper:

1. **Eigenvalue characterization of $\mu(k, T)$**: compactness invariance under modulus and
   identification of `T.singularValue` for a compact operator between Hilbert spaces as the
   decreasing rearrangement of the nonnegative eigenvalues of $|T| = \sqrt{T^*T}$.
2. **Singular-value step function $\mu(t, T)$**: `singularValueStepNN` and `singularValueStep`,
   together with evaluation, monotonicity, scaling, modulus/adjoint invariance, and indicator
   series API.
3. **Multiplicative sub-index property**:
   $\mu(t_1 + t_2, T_1 T_2) \le \mu(t_1, T_1)\mu(t_2, T_2)$ for $t_1, t_2 \ge 0$.
4. **Weak Schatten class $\mathcal{L}_{p,\infty}$ bridge**: `weakSchattenStepENorm`, equality with
   `weakSchattenENorm`, boundedness and `sSup` characterization of `weakSchattenNorm`, and
   compactness of operators in $\mathcal{L}_{p,\infty}$.
5. **B. Simon's conjecture**: `SimonWeakSchattenHolderProp` and `SimonWeakSchattenHolderConjecture`
   with definitional equivalences.

## Main declarations

- **Eigenvalue characterization**: `ContinuousLinearMap.isCompactOperator_modulus_iff`,
  `ContinuousLinearMap.singularValue_eq_decreasingRearrangement_modulus_eigenvalues`.
- **Step function**: `ContinuousLinearMap.singularValueStepNN`,
  `ContinuousLinearMap.singularValueStep`, `ContinuousLinearMap.singularValueStepNN_def`,
  `ContinuousLinearMap.singularValueStep_def`,
  `ContinuousLinearMap.singularValueStep_of_nonneg`,
  `ContinuousLinearMap.singularValueStep_of_neg`,
  `ContinuousLinearMap.singularValueStep_natCast`,
  `ContinuousLinearMap.singularValueStep_zero_eval`,
  `ContinuousLinearMap.singularValueStep_nonneg`,
  `ContinuousLinearMap.singularValueStep_antitoneOn`,
  `ContinuousLinearMap.singularValueStep_smul`,
  `ContinuousLinearMap.singularValueStep_modulus`,
  `ContinuousLinearMap.singularValueStep_adjoint`,
  `ContinuousLinearMap.singularValueStep_eq_tsum_indicator`.
- **Multiplicative property (`\eqref{eqn:property}`)**:
  `ContinuousLinearMap.singularValueStep_comp_add_le_mul`.
- **Weak Schatten bridge**: `ContinuousLinearMap.weakSchattenStepENorm`,
  `ContinuousLinearMap.weakSchattenStepENorm_def`,
  `ContinuousLinearMap.weakSchattenStepENorm_eq_weakSchattenENorm`,
  `ContinuousLinearMap.bddAbove_rpow_mul_singularValueStep_of_memWeakSchatten`,
  `ContinuousLinearMap.weakSchattenNorm_eq_sSup_singularValueStep`,
  `ContinuousLinearMap.MemWeakSchatten.tendsto_singularValue`,
  `ContinuousLinearMap.MemWeakSchatten.isCompactOperator`.
- **Simon's conjecture**: `ContinuousLinearMap.SimonWeakSchattenHolderProp`,
  `ContinuousLinearMap.SimonWeakSchattenHolderConjecture`,
  `ContinuousLinearMap.simonWeakSchattenHolderProp_iff`,
  `ContinuousLinearMap.simonWeakSchattenHolderConjecture_iff`.

## Source correspondence

`HuaY-LuoSJ-HolderSchatten.ltx` (Section 1, lines 331–358):
- Lines 336–337 (eigenvalue sequence $\mu(T)$ of $|T|$):
  `isCompactOperator_modulus_iff`, `singularValue_eq_decreasingRearrangement_modulus_eigenvalues`.
- Line 338 (step function $\mu(t, T)$): `singularValueStepNN`, `singularValueStep`,
  `singularValueStep_eq_tsum_indicator`, and step-function API.
- Lines 340–343 (`\label{eqn:property}`): `singularValueStep_comp_add_le_mul`.
- Lines 345–348 (Definition 1.1 of $\mathcal{L}_{p,\infty}$ and $\|T\|_{p,\infty}$):
  `weakSchattenStepENorm`, `weakSchattenStepENorm_eq_weakSchattenENorm`,
  `bddAbove_rpow_mul_singularValueStep_of_memWeakSchatten`,
  `weakSchattenNorm_eq_sSup_singularValueStep`,
  `MemWeakSchatten.tendsto_singularValue`, `MemWeakSchatten.isCompactOperator`.
- Lines 355–358 (Conjecture 1.2 of B. Simon):
  `SimonWeakSchattenHolderProp`, `SimonWeakSchattenHolderConjecture`,
  `simonWeakSchattenHolderProp_iff`, `simonWeakSchattenHolderConjecture_iff`.
-/

public section
noncomputable section

open Filter Set TopologicalSpace Topology
open scoped ENNReal NNReal InnerProduct InnerProductSpace

namespace Papers.arxiv_2403_17990

open _root_.ContinuousLinearMap

namespace ContinuousLinearMap

/-! ### Eigenvalue characterization of singular values -/

section EigenvalueCharacterization

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

/-- An operator between Hilbert spaces has compact modulus if and only if it is compact. -/
theorem isCompactOperator_modulus_iff (T : E →L[𝕜] F) :
    IsCompactOperator T.modulus ↔ IsCompactOperator T := by
  have heq : T.modulus.singularValue = T.singularValue := funext T.singularValue_modulus
  rw [isCompactOperator_iff_tendsto_singularValue, isCompactOperator_iff_tendsto_singularValue,
    heq]

/-- For a compact operator `T : E →L[𝕜] F` between Hilbert spaces, `T.singularValue` agrees with
the decreasing rearrangement of the nonnegative real eigenvalues of `T.modulus` with respect to
an orthonormal eigenbasis of `E`. -/
theorem singularValue_eq_decreasingRearrangement_modulus_eigenvalues
    {T : E →L[𝕜] F} (hT : IsCompactOperator T) :
    ∃ (s : Set E) (b : HilbertBasis s 𝕜 E) (nu : s → 𝕜),
      ⇑b = ((↑) : s → E) ∧
      (∀ x : s, Module.End.HasEigenvector (T.modulus : Module.End 𝕜 E) (nu x) (x : E)) ∧
      (∀ x : s, nu x = ((RCLike.re (nu x) : ℝ) : 𝕜) ∧ 0 ≤ RCLike.re (nu x)) ∧
      ∀ n : ℕ, (T.singularValue n : ℝ) =
        TauCeti.decreasingRearrangement (fun x : s ↦ RCLike.re (nu x)) n := by
  have hmod_comp : IsCompactOperator T.modulus := (isCompactOperator_modulus_iff T).mpr hT
  have hmod_symm : (T.modulus : E →ₗ[𝕜] E).IsSymmetric := T.isPositive_modulus.isSymmetric
  obtain ⟨s, b, nu, hb, hev⟩ := exists_hilbertBasis_forall_hasEigenvector hmod_comp hmod_symm
  have hnu_real : ∀ x : s, nu x = ((RCLike.re (nu x) : ℝ) : 𝕜) := fun x ↦ by
    have hconj : starRingEnd 𝕜 (nu x) = nu x :=
      hmod_symm.conj_eigenvalue_eq_self (Module.End.hasEigenvalue_of_hasEigenvector (hev x))
    exact (RCLike.conj_eq_iff_re.mp hconj).symm
  have hnu_nonneg : ∀ x : s, 0 ≤ RCLike.re (nu x) := fun x ↦ by
    have happly : T.modulus (x : E) = ((RCLike.re (nu x) : ℝ) : 𝕜) • (x : E) := by
      rw [← hnu_real x]
      exact (hev x).apply_eq_smul
    have hnorm : ‖(x : E)‖ = 1 := by
      rw [← hb]
      exact b.orthonormal.1 x
    have hnonneg : 0 ≤ RCLike.re ⟪(x : E), T.modulus (x : E)⟫_𝕜 :=
      T.isPositive_modulus.re_inner_nonneg_right (x : E)
    rwa [happly, inner_smul_right, RCLike.re_ofReal_mul, inner_self_eq_norm_sq (𝕜 := 𝕜),
      hnorm, one_pow, mul_one] at hnonneg
  have hpair : Pairwise fun x y : s ↦ ⟪T.modulus (b x), T.modulus (b y)⟫_𝕜 = 0 := by
    intro x y hxy
    have hx : T.modulus (b x) = nu x • b x := by
      rw [hb]
      exact (hev x).apply_eq_smul
    have hy : T.modulus (b y) = nu y • b y := by
      rw [hb]
      exact (hev y).apply_eq_smul
    rw [hx, hy, inner_smul_left, inner_smul_right, b.orthonormal.inner_eq_zero hxy, mul_zero,
      mul_zero]
  have hnorm_apply (x : s) : ‖T.modulus (b x)‖ = RCLike.re (nu x) := by
    have happly : T.modulus (b x) = ((RCLike.re (nu x) : ℝ) : 𝕜) • b x := by
      rw [hb, ← hnu_real x]
      exact (hev x).apply_eq_smul
    rw [happly, norm_smul, RCLike.norm_ofReal, abs_of_nonneg (hnu_nonneg x),
      b.orthonormal.1 x, mul_one]
  refine ⟨s, b, nu, hb, hev, fun x ↦ ⟨hnu_real x, hnu_nonneg x⟩, fun n ↦ ?_⟩
  rw [← T.singularValue_modulus n, b.singularValue_eq_decreasingRearrangement hpair n]
  simp_rw [hnorm_apply]

end EigenvalueCharacterization

/-! ### Singular-value step function $\mu(t, T)$ -/

section SingularValueStep

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Nonnegative-real-valued step function $t \mapsto \mu(\lfloor t \rfloor_+, T)$ for $t \ge 0$
(and `0` for $t < 0$). -/
def singularValueStepNN (T : E →L[𝕜] F) (t : ℝ) : ℝ≥0 :=
  if 0 ≤ t then T.singularValue ⌊t⌋₊ else 0

/-- Real-valued singular-value step function
$\mu(t, T) = \sum_{k=0}^\infty \mu(k, T)\mathbf{1}_{[k, k+1)}(t)$ for $t \ge 0$
(and `0` for $t < 0$). -/
def singularValueStep (T : E →L[𝕜] F) (t : ℝ) : ℝ :=
  (singularValueStepNN T t : ℝ)

/-- Definitional unfolding of `singularValueStepNN`. -/
theorem singularValueStepNN_def (T : E →L[𝕜] F) (t : ℝ) :
    singularValueStepNN T t = if 0 ≤ t then T.singularValue ⌊t⌋₊ else 0 := by
  rw [singularValueStepNN]

/-- Definitional unfolding of `singularValueStep`. -/
theorem singularValueStep_def (T : E →L[𝕜] F) (t : ℝ) :
    singularValueStep T t = (singularValueStepNN T t : ℝ) := by
  rw [singularValueStep]

/-- Evaluation of `singularValueStep` for nonnegative `t`. -/
theorem singularValueStep_of_nonneg (T : E →L[𝕜] F) {t : ℝ} (ht : 0 ≤ t) :
    singularValueStep T t = (T.singularValue ⌊t⌋₊ : ℝ) := by
  rw [singularValueStep_def, singularValueStepNN_def, ite_eq_left_iff.mpr fun h ↦ absurd ht h]

@[simp]
theorem singularValueStep_of_neg (T : E →L[𝕜] F) {t : ℝ} (ht : t < 0) :
    singularValueStep T t = 0 := by
  rw [singularValueStep_def, singularValueStepNN_def,
    ite_eq_right_iff.mpr fun h ↦ absurd ht h.not_gt, NNReal.coe_zero]

@[simp]
theorem singularValueStep_natCast (T : E →L[𝕜] F) (k : ℕ) :
    singularValueStep T k = (T.singularValue k : ℝ) := by
  rw [singularValueStep_of_nonneg T (Nat.cast_nonneg k), Nat.floor_natCast]

@[simp]
theorem singularValueStep_zero_eval (T : E →L[𝕜] F) :
    singularValueStep T 0 = ‖T‖ := by
  rw [singularValueStep_of_nonneg T le_rfl, Nat.floor_zero, singularValue_zero, coe_nnNorm]

/-- The singular-value step function is everywhere nonnegative. -/
theorem singularValueStep_nonneg (T : E →L[𝕜] F) (t : ℝ) :
    0 ≤ singularValueStep T t := by
  rw [singularValueStep_def]
  exact (singularValueStepNN T t).coe_nonneg

/-- The singular-value step function is antitone on `[0, ∞)`. -/
theorem singularValueStep_antitoneOn (T : E →L[𝕜] F) :
    AntitoneOn (singularValueStep T) (Set.Ici 0) := by
  intro t₁ ht₁ t₂ ht₂ hle
  rw [singularValueStep_of_nonneg T ht₁, singularValueStep_of_nonneg T ht₂]
  exact NNReal.coe_le_coe.mpr (T.antitone_singularValue (Nat.floor_mono hle))

@[simp]
theorem singularValueStep_smul (c : 𝕜) (T : E →L[𝕜] F) (t : ℝ) :
    singularValueStep (c • T) t = ‖c‖ * singularValueStep T t := by
  by_cases ht : 0 ≤ t
  · rw [singularValueStep_of_nonneg _ ht, singularValueStep_of_nonneg _ ht,
      singularValue_smul, NNReal.coe_mul, coe_nnNorm]
  · have hneg : t < 0 := lt_of_not_ge ht
    rw [singularValueStep_of_neg _ hneg, singularValueStep_of_neg _ hneg, mul_zero]

/-- Series representation $\mu(t, T) = \sum_{k=0}^\infty \mu(k, T)\mathbf{1}_{[k,k+1)}(t)$
for $t \ge 0$. -/
theorem singularValueStep_eq_tsum_indicator (T : E →L[𝕜] F) {t : ℝ} (ht : 0 ≤ t) :
    singularValueStep T t =
      ∑' k : ℕ, (T.singularValue k : ℝ) *
        (Set.Ico (k : ℝ) ((k : ℝ) + 1)).indicator (fun _ ↦ 1) t := by
  have hmem : t ∈ Set.Ico ((⌊t⌋₊ : ℕ) : ℝ) (((⌊t⌋₊ : ℕ) : ℝ) + 1) :=
    ⟨Nat.floor_le ht, Nat.lt_floor_add_one t⟩
  rw [tsum_eq_single ⌊t⌋₊]
  · rw [Set.indicator_of_mem hmem, mul_one, singularValueStep_of_nonneg T ht]
  · intro k hk
    have hnot : t ∉ Set.Ico (k : ℝ) ((k : ℝ) + 1) := fun h ↦
      hk ((Nat.floor_eq_iff ht).mpr ⟨h.1, h.2⟩).symm
    rw [Set.indicator_of_notMem hnot, mul_zero]

/-- Multiplicative sub-index property: for $t_1, t_2 \ge 0$,
$\mu(t_1 + t_2, T_1 T_2) \le \mu(t_1, T_1)\mu(t_2, T_2)$. -/
theorem singularValueStep_comp_add_le_mul {G : Type*} [SeminormedAddCommGroup G] [NormedSpace 𝕜 G]
    (T₁ : F →L[𝕜] G) (T₂ : E →L[𝕜] F) {t₁ t₂ : ℝ} (ht₁ : 0 ≤ t₁) (ht₂ : 0 ≤ t₂) :
    singularValueStep (T₁ ∘L T₂) (t₁ + t₂) ≤
      singularValueStep T₁ t₁ * singularValueStep T₂ t₂ := by
  have hfloor : ⌊t₁⌋₊ + ⌊t₂⌋₊ ≤ ⌊t₁ + t₂⌋₊ := by
    refine Nat.le_floor ?_
    push_cast
    exact add_le_add (Nat.floor_le ht₁) (Nat.floor_le ht₂)
  rw [singularValueStep_of_nonneg (T₁ ∘L T₂) (add_nonneg ht₁ ht₂),
    singularValueStep_of_nonneg T₁ ht₁, singularValueStep_of_nonneg T₂ ht₂]
  have hanti : (T₁ ∘L T₂).singularValue ⌊t₁ + t₂⌋₊ ≤
      (T₁ ∘L T₂).singularValue (⌊t₁⌋₊ + ⌊t₂⌋₊) :=
    (T₁ ∘L T₂).antitone_singularValue hfloor
  exact_mod_cast hanti.trans (singularValue_comp_add_le_mul T₁ T₂ ⌊t₁⌋₊ ⌊t₂⌋₊)

end SingularValueStep

section SingularValueStepHilbert

variable {𝕜 E F : Type*} [RCLike 𝕜]
  [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [CompleteSpace F]

@[simp]
theorem singularValueStep_modulus (T : E →L[𝕜] F) (t : ℝ) :
    singularValueStep T.modulus t = singularValueStep T t := by
  by_cases ht : 0 ≤ t
  · rw [singularValueStep_of_nonneg _ ht, singularValueStep_of_nonneg _ ht, singularValue_modulus]
  · have hneg : t < 0 := lt_of_not_ge ht
    rw [singularValueStep_of_neg _ hneg, singularValueStep_of_neg _ hneg]

@[simp]
theorem singularValueStep_adjoint (T : E →L[𝕜] F) (t : ℝ) :
    singularValueStep (T†) t = singularValueStep T t := by
  by_cases ht : 0 ≤ t
  · rw [singularValueStep_of_nonneg _ ht, singularValueStep_of_nonneg _ ht, singularValue_adjoint]
  · have hneg : t < 0 := lt_of_not_ge ht
    rw [singularValueStep_of_neg _ hneg, singularValueStep_of_neg _ hneg]

end SingularValueStepHilbert

/-! ### Weak Schatten class $\mathcal{L}_{p,\infty}$ bridge -/

section WeakSchattenStep

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [SeminormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- Step-function extended weak Schatten quasi-gauge
$\sup_{t > 0} t^{1/p} \mu(t, T)$ in `ℝ≥0∞` for `0 < p` (and `⊤` otherwise). -/
def weakSchattenStepENorm (p : ℝ) (T : E →L[𝕜] F) : ℝ≥0∞ :=
  if 0 < p then
    ⨆ t : Set.Ioi (0 : ℝ), ENNReal.ofReal ((t : ℝ) ^ (1 / p) * singularValueStep T t)
  else ⊤

/-- Definitional unfolding of `weakSchattenStepENorm`. -/
theorem weakSchattenStepENorm_def (p : ℝ) (T : E →L[𝕜] F) :
    weakSchattenStepENorm p T =
      if 0 < p then
        ⨆ t : Set.Ioi (0 : ℝ), ENNReal.ofReal ((t : ℝ) ^ (1 / p) * singularValueStep T t)
      else ⊤ := by
  rw [weakSchattenStepENorm]

private theorem rpow_mul_singularValue_eq_ofReal {p : ℝ} (hp : 0 < p)
    (T : E →L[𝕜] F) (n : ℕ) :
    ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue n : ℝ≥0∞) =
      ENNReal.ofReal (((n + 1 : ℕ) : ℝ) ^ (1 / p) * (T.singularValue n : ℝ)) := by
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg (Nat.cast_nonneg _) _),
    ← ENNReal.ofReal_rpow_of_nonneg (Nat.cast_nonneg _) (one_div_nonneg.mpr hp.le),
    ENNReal.ofReal_natCast, ENNReal.ofReal_coe_nnreal]

/-- Identification of the step-function extended weak Schatten quasi-gauge
`weakSchattenStepENorm` with `weakSchattenENorm`. -/
@[simp]
theorem weakSchattenStepENorm_eq_weakSchattenENorm (p : ℝ) (T : E →L[𝕜] F) :
    weakSchattenStepENorm p T = T.weakSchattenENorm p := by
  by_cases hp : 0 < p
  · rw [weakSchattenStepENorm_def, ite_eq_left_iff.mpr fun h ↦ absurd hp h,
      weakSchattenENorm_of_pos hp]
    refine le_antisymm ?_ ?_
    · refine iSup_le fun t ↦ ?_
      have ht0 : 0 ≤ (t : ℝ) := (Set.mem_Ioi.mp t.2).le
      have hlt : (t : ℝ) < ((⌊(t : ℝ)⌋₊ + 1 : ℕ) : ℝ) := by
        push_cast
        exact Nat.lt_floor_add_one (t : ℝ)
      have hpow : (t : ℝ) ^ (1 / p) ≤ ((⌊(t : ℝ)⌋₊ + 1 : ℕ) : ℝ) ^ (1 / p) :=
        Real.rpow_le_rpow ht0 hlt.le (one_div_nonneg.mpr hp.le)
      have hmul : (t : ℝ) ^ (1 / p) * singularValueStep T t ≤
          ((⌊(t : ℝ)⌋₊ + 1 : ℕ) : ℝ) ^ (1 / p) * (T.singularValue ⌊(t : ℝ)⌋₊ : ℝ) := by
        rw [singularValueStep_of_nonneg T ht0]
        exact mul_le_mul_of_nonneg_right hpow (T.singularValue ⌊(t : ℝ)⌋₊).coe_nonneg
      refine (ENNReal.ofReal_le_ofReal hmul).trans ?_
      rw [← rpow_mul_singularValue_eq_ofReal hp T ⌊(t : ℝ)⌋₊]
      exact le_iSup (fun n : ℕ ↦
        ((n + 1 : ℕ) : ℝ≥0∞) ^ (1 / p) * (T.singularValue n : ℝ≥0∞)) ⌊(t : ℝ)⌋₊
    · refine iSup_le fun n ↦ ?_
      rw [rpow_mul_singularValue_eq_ofReal hp T n]
      let seq : ℕ → ℝ := fun m ↦ ((n + 1 : ℕ) : ℝ) - 1 / ((m : ℝ) + 2)
      have hseq_mem (m : ℕ) : seq m ∈ Set.Ioi (0 : ℝ) := by
        have hm : (1 : ℝ) / ((m : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith
        have hpos : (0 : ℝ) < ((n : ℝ) + 1) - 1 / ((m : ℝ) + 2) := by
          have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
          linarith
        simpa [seq, Nat.cast_add, Nat.cast_one] using hpos
      have hseq_floor (m : ℕ) : ⌊seq m⌋₊ = n := by
        have hm0 : (0 : ℝ) < 1 / ((m : ℝ) + 2) := by positivity
        have hm1 : (1 : ℝ) / ((m : ℝ) + 2) < 1 := by
          rw [div_lt_one (by positivity)]
          linarith
        refine (Nat.floor_eq_iff (le_of_lt (hseq_mem m))).mpr ⟨?_, ?_⟩
        · dsimp [seq]
          push_cast
          linarith
        · dsimp [seq]
          push_cast
          linarith
      have hterm (m : ℕ) :
          ENNReal.ofReal ((seq m) ^ (1 / p) * (T.singularValue n : ℝ)) ≤
            ⨆ t : Set.Ioi (0 : ℝ),
              ENNReal.ofReal ((t : ℝ) ^ (1 / p) * singularValueStep T t) := by
        have hstep : singularValueStep T (seq m) = (T.singularValue n : ℝ) := by
          rw [singularValueStep_of_nonneg T (le_of_lt (hseq_mem m)), hseq_floor m]
        rw [← hstep]
        exact le_iSup (fun t : Set.Ioi (0 : ℝ) ↦
          ENNReal.ofReal ((t : ℝ) ^ (1 / p) * singularValueStep T t)) ⟨seq m, hseq_mem m⟩
      have hlim_seq : Tendsto seq atTop (𝓝 ((n + 1 : ℕ) : ℝ)) := by
        have hinv : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 2)) atTop (𝓝 0) := by
          have h0 := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
          have h1 := h0.comp (tendsto_add_atTop_nat 1)
          refine h1.congr fun m ↦ ?_
          dsimp
          push_cast
          ring_nf
        simpa [seq] using tendsto_const_nhds.sub hinv
      have hcont : ContinuousAt
          (fun x : ℝ ↦ ENNReal.ofReal (x ^ (1 / p) * (T.singularValue n : ℝ)))
          ((n + 1 : ℕ) : ℝ) := by
        refine ENNReal.continuous_ofReal.continuousAt.comp ?_
        have hnpos : ((n + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
        exact ((Real.continuousAt_rpow_const _ _ (Or.inl hnpos)).mul continuousAt_const)
      exact le_of_tendsto (hcont.tendsto.comp hlim_seq) (Eventually.of_forall hterm)
  · have hle : p ≤ 0 := not_lt.mp hp
    rw [weakSchattenStepENorm_def, ite_eq_right_iff.mpr fun h ↦ absurd h hp,
      weakSchattenENorm_of_nonpos hle]

private theorem rpow_mul_singularValueStep_le_weakSchattenNorm {p : ℝ} {T : E →L[𝕜] F}
    (hT : T.MemWeakSchatten p) {t : ℝ} (ht : 0 < t) :
    t ^ (1 / p) * singularValueStep T t ≤ T.weakSchattenNorm p := by
  have hle : ENNReal.ofReal (t ^ (1 / p) * singularValueStep T t) ≤ T.weakSchattenENorm p := by
    rw [← weakSchattenStepENorm_eq_weakSchattenENorm p T, weakSchattenStepENorm_def,
      ite_eq_left_iff.mpr fun h ↦ absurd hT.pos h]
    exact le_iSup (fun s : Set.Ioi (0 : ℝ) ↦
      ENNReal.ofReal ((s : ℝ) ^ (1 / p) * singularValueStep T s)) ⟨t, Set.mem_Ioi.mpr ht⟩
  have hnonneg : 0 ≤ t ^ (1 / p) * singularValueStep T t :=
    mul_nonneg (Real.rpow_nonneg ht.le _) (singularValueStep_nonneg T t)
  have htoReal := ENNReal.toReal_mono hT.weakSchattenENorm_ne_top hle
  rwa [ENNReal.toReal_ofReal hnonneg, ← weakSchattenNorm_def] at htoReal

/-- Boundedness above of $\{t^{1/p} \mu(t, T) : t > 0\}$ when `T` belongs to
$\mathcal{S}_{p,\infty}$. -/
theorem bddAbove_rpow_mul_singularValueStep_of_memWeakSchatten {p : ℝ} {T : E →L[𝕜] F}
    (hT : T.MemWeakSchatten p) :
    BddAbove ((fun t : ℝ ↦ t ^ (1 / p) * singularValueStep T t) '' Set.Ioi 0) := by
  refine ⟨T.weakSchattenNorm p, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  exact rpow_mul_singularValueStep_le_weakSchattenNorm hT (Set.mem_Ioi.mp ht)

/-- Identification of the real-valued weak Schatten quasi-norm `T.weakSchattenNorm p` with the
real supremum $\sup_{t > 0} t^{1/p} \mu(t, T)$ for `T.MemWeakSchatten p`. -/
theorem weakSchattenNorm_eq_sSup_singularValueStep {p : ℝ} {T : E →L[𝕜] F}
    (hT : T.MemWeakSchatten p) :
    T.weakSchattenNorm p =
      sSup ((fun t : ℝ ↦ t ^ (1 / p) * singularValueStep T t) '' Set.Ioi 0) := by
  set S : Set ℝ := (fun t : ℝ ↦ t ^ (1 / p) * singularValueStep T t) '' Set.Ioi 0
  have hne : S.Nonempty :=
    ⟨1 ^ (1 / p) * singularValueStep T 1, 1, Set.mem_Ioi.mpr zero_lt_one, rfl⟩
  have hbdd : BddAbove S := bddAbove_rpow_mul_singularValueStep_of_memWeakSchatten hT
  refine le_antisymm ?_ (csSup_le hne ?_)
  · have hstep_le : T.weakSchattenENorm p ≤ ENNReal.ofReal (sSup S) := by
      rw [← weakSchattenStepENorm_eq_weakSchattenENorm p T, weakSchattenStepENorm_def,
        ite_eq_left_iff.mpr fun h ↦ absurd hT.pos h]
      refine iSup_le fun t ↦ ENNReal.ofReal_le_ofReal ?_
      exact le_csSup hbdd ⟨(t : ℝ), t.2, rfl⟩
    have hS_nonneg : 0 ≤ sSup S := by
      have h1_nonneg : 0 ≤ (1 : ℝ) ^ (1 / p) * singularValueStep T 1 :=
        mul_nonneg (Real.rpow_nonneg zero_le_one _) (singularValueStep_nonneg T 1)
      exact h1_nonneg.trans (le_csSup hbdd ⟨1, Set.mem_Ioi.mpr zero_lt_one, rfl⟩)
    simpa [weakSchattenNorm_def, ENNReal.toReal_ofReal hS_nonneg] using
      ENNReal.toReal_mono ENNReal.ofReal_ne_top hstep_le
  · rintro _ ⟨t, ht, rfl⟩
    exact rpow_mul_singularValueStep_le_weakSchattenNorm hT (Set.mem_Ioi.mp ht)

/-- Every operator in $\mathcal{S}_{p,\infty}$ ($p > 0$) has approximation numbers
tending to `0`. -/
theorem MemWeakSchatten.tendsto_singularValue {p : ℝ} {T : E →L[𝕜] F}
    (hT : T.MemWeakSchatten p) : Tendsto T.singularValue atTop (𝓝 0) := by
  have hbound (n : ℕ) :
      (T.singularValue n : ℝ) ≤ T.weakSchattenNorm p * ((n + 1 : ℕ) : ℝ) ^ (-(1 / p)) := by
    have hle := ENNReal.toReal_mono hT.weakSchattenENorm_ne_top
      (T.mul_singularValue_le_weakSchattenENorm hT.pos n)
    rw [rpow_mul_singularValue_eq_ofReal hT.pos T n,
      ENNReal.toReal_ofReal (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (T.singularValue n).coe_nonneg),
      ← weakSchattenNorm_def] at hle
    have hpos : 0 < ((n + 1 : ℕ) : ℝ) ^ (1 / p) := Real.rpow_pos_of_pos (Nat.cast_pos.mpr
      (Nat.succ_pos n)) _
    have hdiv : (T.singularValue n : ℝ) ≤
        T.weakSchattenNorm p / ((n + 1 : ℕ) : ℝ) ^ (1 / p) := by
      rw [le_div_iff₀ hpos, mul_comm]
      exact hle
    rwa [div_eq_mul_inv, ← Real.rpow_neg (Nat.cast_nonneg _)] at hdiv
  have hlim : Tendsto (fun n : ℕ ↦ T.weakSchattenNorm p * ((n + 1 : ℕ) : ℝ) ^ (-(1 / p)))
      atTop (𝓝 0) := by
    have hnat : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
    have hrpow := (tendsto_rpow_neg_atTop (one_div_pos.mpr hT.pos)).comp hnat
    simpa [mul_zero] using tendsto_const_nhds.mul hrpow
  refine NNReal.tendsto_coe.mp ?_
  exact squeeze_zero (fun n ↦ (T.singularValue n).coe_nonneg) hbound hlim

end WeakSchattenStep

section WeakSchattenCompact

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [LocallyCompactSpace 𝕜]
  [SeminormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [CompleteSpace F]

/-- Every operator in $\mathcal{S}_{p,\infty}$ ($p > 0$) over a locally compact field into a
Banach space is compact. -/
theorem MemWeakSchatten.isCompactOperator {p : ℝ} {T : E →L[𝕜] F}
    (hT : T.MemWeakSchatten p) : IsCompactOperator T :=
  isCompactOperator_of_tendsto_singularValue (MemWeakSchatten.tendsto_singularValue hT)

end WeakSchattenCompact

/-! ### B. Simon's weak Schatten Hölder conjecture -/

section SimonConjecture

/-- Object-level weak Schatten Hölder inequality on a complex inner product space `H` for exponents
`(p, q, r)` with `1 / r = 1 / p + 1 / q` and constant `1`. -/
def SimonWeakSchattenHolderProp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (p q r : ℝ) : Prop :=
  0 < p → 0 < q → 0 < r → 1 / r = 1 / p + 1 / q →
    ∀ T S : H →L[ℂ] H, T.MemWeakSchatten p → S.MemWeakSchatten q →
      (T ∘L S).weakSchattenNorm r ≤ T.weakSchattenNorm p * S.weakSchattenNorm q

/-- B. Simon's conjecture asserting the weak Schatten Hölder inequality with constant `1` on
every separable complex Hilbert space. -/
def SimonWeakSchattenHolderConjecture : Prop :=
  ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [SeparableSpace H] (p q r : ℝ), SimonWeakSchattenHolderProp H p q r

/-- Definitional characterization of `SimonWeakSchattenHolderProp`. -/
theorem simonWeakSchattenHolderProp_iff (H : Type*) [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (p q r : ℝ) :
    SimonWeakSchattenHolderProp H p q r ↔
      (0 < p → 0 < q → 0 < r → 1 / r = 1 / p + 1 / q →
        ∀ T S : H →L[ℂ] H, T.MemWeakSchatten p → S.MemWeakSchatten q →
          (T ∘L S).weakSchattenNorm r ≤ T.weakSchattenNorm p * S.weakSchattenNorm q) :=
  Iff.rfl

/-- Definitional characterization of `SimonWeakSchattenHolderConjecture`. -/
theorem simonWeakSchattenHolderConjecture_iff :
    SimonWeakSchattenHolderConjecture ↔
      ∀ (H : Type) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [SeparableSpace H] (p q r : ℝ), SimonWeakSchattenHolderProp H p q r :=
  Iff.rfl

end SimonConjecture

end ContinuousLinearMap

end Papers.arxiv_2403_17990
