module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. Mahesh Krishna, "Noncommutative
   Donoho-Stark-Elad-Bruckstein-Ricaud-Torr\'{e}sani Uncertainty Principle", arXiv:2406.08504,
   https://arxiv.org/abs/2406.08504v2. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.ENatENNReal
public import PaperLib.Analysis.CStarAlgebra.HilbertSeq
public import PaperLib.Analysis.KasparovAssembly.Adjointable.Basic
public import Papers.arxiv_2406_08504.FiniteUncertainty

/-!
# Modular Parseval Frames and Noncommutative Uncertainty Principle

Formalization of left Hilbert $C^*$-modules, Paschke's noncommutative Cauchy–Schwarz inequality,
Frank–Larson modular Parseval frames with adjointable analysis/synthesis operators, and the
Noncommutative Donoho–Stark–Elad–Bruckstein–Ricaud–Torrésani Uncertainty Principle from K. Mahesh
Krishna, *Noncommutative Donoho-Stark-Elad-Bruckstein-Ricaud-Torrésani Uncertainty Principle*
(`arXiv:2406.08504v2`), verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Source correspondence (`UNCERTAINTY.tex`, lines 87–91, 138–210)

* Left Hilbert $C^*$-module inner product (`\langle x, y \rangle`, lines 138–147, 158–165) and
  Paschke's Cauchy–Schwarz inequality (`\label{CAUCHYSCHWARZ}`, lines 149–153):
  `cstarLeftInner`, `cstarLeftInner_hilbertSeq`, `inner_mul_inner_swap_le_norm_inner_smul`,
  `noncommutative_cauchy_schwarz`.
* Modular Parseval frames and Frank–Larson adjointable analysis/synthesis isometry
  (`\theta_\tau`, `\theta_\tau^*`, lines 170–183):
  `IsModularParsevalFrame`, `isModularParsevalFrame_nat_iff_tendsto`, `modularAnalysisSeq`,
  `inner_modularAnalysisSeq`, `summable_modularSynthesis`, `modularSynthesis`,
  `isAdjointPair_modularAnalysis_synthesis`, `modularAnalysisAdjointable`,
  `modularSynthesis_modularAnalysisSeq`, `IsModularParsevalFrame.hasSum_reconstruction`.
* Extended support count, modular mutual coherence, and Noncommutative Uncertainty Principle
  (`\label{UE}`, lines 87–91, 184–210): `l0ENorm`, `supModularInnerSq`,
  `supModularInnerSq_pos_and_le_one`, `one_le_supModularInnerSq_mul_card_of_finite`,
  `noncommutative_uncertainty_principle_finite`, `noncommutative_uncertainty_principle`,
  `noncommutative_uncertainty_principle_nat`.
* Commutative specialization (`A = ℂ`) and noncommutative $M_2(\mathbb{C})$ witness:
  `isModularParsevalFrame_complex_iff_isParseval`, `ricaud_torresani_of_noncommutative`,
  `stdModularFrame`, `pauliXMatrix`, `hadamardSwapModularFrame`,
  `noncommutative_uncertainty_cstarMatrix_witness`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2406_08504

open Filter Topology
open scoped ENNReal ComplexOrder InnerProductSpace WithCStarModule

/-! ### Left-Linear $C^*$-Module Inner Product and Noncommutative Cauchy–Schwarz -/

/-- Left-linear $C^*$-module inner product $\langle x, y \rangle = \langle y, x \rangle_A$,
matching $\langle a x, y \rangle = a \langle x, y \rangle$ via Mathlib's `Inner A E`. -/
def cstarLeftInner (A : Type*) {E : Type*} [Inner A E] (x y : E) : A := ⟪y, x⟫_A

theorem cstarLeftInner_def (A : Type*) {E : Type*} [Inner A E] :
    cstarLeftInner A (E := E) = fun x y ↦ ⟪y, x⟫_A := by rfl

@[simp, grind =]
theorem cstarLeftInner_apply (A : Type*) {E : Type*} [Inner A E] (x y : E) :
    cstarLeftInner A x y = ⟪y, x⟫_A := by rfl

section GeneralModule

variable {A E : Type*} [NonUnitalRing A] [StarRing A] [Module ℂ A] [PartialOrder A] [Norm A]
  [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E] [CStarModule A E]

/-- Positivity $\langle x, x \rangle \ge 0$ of the left $C^*$-module inner product. -/
theorem cstarLeftInner_self_nonneg (x : E) : 0 ≤ cstarLeftInner A x x :=
  CStarModule.inner_self_nonneg

/-- Definiteness $\langle x, x \rangle = 0 \iff x = 0$ of the left $C^*$-module inner product. -/
theorem cstarLeftInner_self_eq_zero {x : E} : cstarLeftInner A x x = 0 ↔ x = 0 :=
  CStarModule.inner_self

/-- Left additivity $\langle x + y, z \rangle = \langle x, z \rangle + \langle y, z \rangle$. -/
theorem cstarLeftInner_add_left (x y z : E) :
    cstarLeftInner A (x + y) z = cstarLeftInner A x z + cstarLeftInner A y z :=
  CStarModule.inner_add_right

/-- Left $A$-linearity $\langle a x, y \rangle = a \langle x, y \rangle$. -/
theorem cstarLeftInner_smul_left (a : A) (x y : E) :
    cstarLeftInner A (a • x) y = a * cstarLeftInner A x y :=
  CStarModule.inner_op_smul_right

/-- Conjugate right $A$-linearity $\langle x, a y \rangle = \langle x, y \rangle a^*$. -/
theorem cstarLeftInner_smul_right (a : A) (x y : E) :
    cstarLeftInner A x (a • y) = cstarLeftInner A x y * star a :=
  CStarModule.inner_op_smul_left

/-- Conjugate symmetry $\langle y, x \rangle^* = \langle x, y \rangle$. -/
theorem cstarLeftInner_star (x y : E) : star (cstarLeftInner A y x) = cstarLeftInner A x y :=
  CStarModule.star_inner x y

/-- Norm identity $\|x\| = \sqrt{\|\langle x, x \rangle\|}$. -/
theorem norm_eq_sqrt_norm_cstarLeftInner_self (x : E) : ‖x‖ = √‖cstarLeftInner A x x‖ :=
  CStarModule.norm_eq_sqrt_norm_inner_self x

end GeneralModule

private lemma cstarModule_one_smul {A E : Type*} [CStarAlgebra A] [PartialOrder A] [AddCommGroup E]
    [Module ℂ E] [SMul A E] [Norm E] [CStarModule A E] (x : E) : (1 : A) • x = x := by
  refine sub_eq_zero.mp (CStarModule.inner_self (A := A).mp ?_)
  simp [CStarModule.inner_sub_left, CStarModule.inner_sub_right]

/-- Squared-norm identity $\|x\|^2 = \|\langle x, x \rangle\|$ for `cstarLeftInner`. -/
theorem norm_sq_eq_norm_cstarLeftInner_self {A E : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E] [CStarModule A E]
    (x : E) : ‖x‖ ^ 2 = ‖cstarLeftInner A x x‖ :=
  CStarModule.norm_sq_eq A

/-- On `CStarModule.HilbertSeq ι A`, $\langle a, b \rangle = \sum_i a_i b_i^*$. -/
theorem cstarLeftInner_hilbertSeq {ι A : Type*} [NonUnitalCStarAlgebra A]
    (a b : CStarModule.HilbertSeq ι A) :
    cstarLeftInner A a b = ∑' i, a i * star (b i) :=
  CStarModule.HilbertSeq.inner_def b a

/-- Paschke's Cauchy–Schwarz inequality in right-linear `⟪·, ·⟫_A` form. -/
theorem inner_mul_inner_swap_le_norm_inner_smul {A E : Type*} [NonUnitalCStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E]
    [CStarModule A E] (x y : E) : ⟪y, x⟫_A * ⟪x, y⟫_A ≤ ‖⟪y, y⟫_A‖ • ⟪x, x⟫_A := by
  rw [← CStarModule.norm_sq_eq A (x := y)]; exact CStarModule.inner_mul_inner_swap_le

/-- Noncommutative Cauchy–Schwarz inequality $\langle x, y \rangle \langle y, x \rangle \le
\|\langle y, y \rangle\| \bullet \langle x, x \rangle$ for a Hilbert $C^*$-module over $A$. -/
theorem noncommutative_cauchy_schwarz {A E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [AddCommGroup E] [Module ℂ E] [SMul A E] [Norm E] [CStarModule A E]
    (x y : E) :
    cstarLeftInner A x y * cstarLeftInner A y x ≤
      ‖cstarLeftInner A y y‖ • cstarLeftInner A x x := by
  simpa [cstarLeftInner_apply] using inner_mul_inner_swap_le_norm_inner_smul x y

/-! ### Modular Parseval Frames and Frank–Larson Adjointable Isometry -/

section Defs

variable (A : Type*) {ι E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [AddCommGroup E]
  [Module ℂ E] [SMul A E] [Norm E] [CStarModule A E]

/-- A family $\tau : \iota \to E$ is a modular Parseval frame if
$\sum_{n \in \iota} \langle x, \tau_n \rangle \langle \tau_n, x \rangle$ converges unconditionally
in norm to $\langle x, x \rangle$ for all $x \in E$. -/
def IsModularParsevalFrame (τ : ι → E) : Prop :=
  ∀ x : E, HasSum (fun n ↦ cstarLeftInner A x (τ n) * cstarLeftInner A (τ n) x)
    (cstarLeftInner A x x)

theorem isModularParsevalFrame_def (τ : ι → E) :
    IsModularParsevalFrame A τ = ∀ x : E,
      HasSum (fun n ↦ cstarLeftInner A x (τ n) * cstarLeftInner A (τ n) x)
        (cstarLeftInner A x x) := by rfl

variable {A}

@[simp, grind =]
theorem isModularParsevalFrame_iff {τ : ι → E} :
    IsModularParsevalFrame A τ ↔ ∀ x : E,
      HasSum (fun n ↦ cstarLeftInner A x (τ n) * cstarLeftInner A (τ n) x)
        (cstarLeftInner A x x) := by rfl

/-- Modular analysis map $\theta_\tau : E \to \ell^2(\iota, A)$, $x \mapsto (\langle x, \tau_n
\rangle)_{n \in \iota}$. -/
noncomputable def modularAnalysisSeq {τ : ι → E} (hτ : IsModularParsevalFrame A τ) (x : E) :
    CStarModule.HilbertSeq ι A where
  toFun n := cstarLeftInner A x (τ n)
  summable_mul_star' := by
    simpa [cstarLeftInner_apply] using (isModularParsevalFrame_iff.mp hτ x).summable

theorem modularAnalysisSeq_def {τ : ι → E} (hτ : IsModularParsevalFrame A τ) (x : E) :
    ⇑(modularAnalysisSeq hτ x) = fun n ↦ cstarLeftInner A x (τ n) := by rfl

@[simp, grind =]
theorem modularAnalysisSeq_apply {τ : ι → E} (hτ : IsModularParsevalFrame A τ) (x : E) (n : ι) :
    modularAnalysisSeq hτ x n = ⟪τ n, x⟫_A := by rfl

private lemma modularAnalysisSeq_add {τ : ι → E} (hτ : IsModularParsevalFrame A τ) (x y : E) :
    modularAnalysisSeq hτ (x + y) = modularAnalysisSeq hτ x + modularAnalysisSeq hτ y := by
  ext n; simp

private lemma modularAnalysisSeq_smul_complex {τ : ι → E} (hτ : IsModularParsevalFrame A τ)
    (c : ℂ) (x : E) : modularAnalysisSeq hτ (c • x) = c • modularAnalysisSeq hτ x := by
  ext n; simp [CStarModule.HilbertSeq.smul_complex_apply]

end Defs

/-- Modular synthesis operator $\theta_\tau^* : \ell^2(\iota, A) \to E$,
$a \mapsto \sum_{n \in \iota} a_n \tau_n$. -/
noncomputable def modularSynthesis (A : Type*) {ι E : Type*} [NonUnitalCStarAlgebra A]
    [SMul A E] [AddCommMonoid E] [TopologicalSpace E] (τ : ι → E)
    (a : CStarModule.HilbertSeq ι A) : E := ∑' n, a n • τ n

theorem modularSynthesis_def (A : Type*) {ι E : Type*} [NonUnitalCStarAlgebra A] [SMul A E]
    [AddCommMonoid E] [TopologicalSpace E] (τ : ι → E) :
    modularSynthesis A τ = fun a ↦ ∑' n, a n • τ n := by rfl

@[simp, grind =]
theorem modularSynthesis_apply (A : Type*) {ι E : Type*} [NonUnitalCStarAlgebra A] [SMul A E]
    [AddCommMonoid E] [TopologicalSpace E] (τ : ι → E) (a : CStarModule.HilbertSeq ι A) :
    modularSynthesis A τ a = ∑' n, a n • τ n := by rfl

section GeneralAnalysis

variable {A ι E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- Self-inner-product preservation $\langle \theta_\tau x, \theta_\tau x \rangle =
\langle x, x \rangle$. -/
theorem cstarLeftInner_modularAnalysisSeq_self {τ : ι → E} (hτ : IsModularParsevalFrame A τ)
    (x : E) :
    cstarLeftInner A (modularAnalysisSeq hτ x) (modularAnalysisSeq hτ x) =
      cstarLeftInner A x x := by
  rw [cstarLeftInner_hilbertSeq]
  simpa [cstarLeftInner_apply] using (isModularParsevalFrame_iff.mp hτ x).tsum_eq

variable [StarOrderedRing A]

/-- The modular analysis operator $\theta_\tau$ is isometric: $\|\theta_\tau x\| = \|x\|$. -/
@[simp]
theorem norm_modularAnalysisSeq {τ : ι → E} (hτ : IsModularParsevalFrame A τ) (x : E) :
    ‖modularAnalysisSeq hτ x‖ = ‖x‖ := by
  have h := cstarLeftInner_modularAnalysisSeq_self hτ x
  rw [cstarLeftInner_apply, cstarLeftInner_apply] at h
  rw [CStarModule.norm_eq_sqrt_norm_inner_self (A := A) (modularAnalysisSeq hτ x),
    CStarModule.norm_eq_sqrt_norm_inner_self (A := A) x, h]

private lemma hilbertSeq_inner_add_left (x y z : CStarModule.HilbertSeq ι A) :
    ⟪x + y, z⟫_A = ⟪x, z⟫_A + ⟪y, z⟫_A :=
  CStarModule.inner_add_left (A := A) (E := CStarModule.HilbertSeq ι A)

private lemma hilbertSeq_inner_add_right (x y z : CStarModule.HilbertSeq ι A) :
    ⟪x, y + z⟫_A = ⟪x, y⟫_A + ⟪x, z⟫_A :=
  CStarModule.inner_add_right (A := A) (E := CStarModule.HilbertSeq ι A)

private lemma hilbertSeq_inner_sub_left (x y z : CStarModule.HilbertSeq ι A) :
    ⟪x - y, z⟫_A = ⟪x, z⟫_A - ⟪y, z⟫_A :=
  CStarModule.inner_sub_left (A := A) (E := CStarModule.HilbertSeq ι A)

private lemma hilbertSeq_inner_smul_left (c : ℂ) (x y : CStarModule.HilbertSeq ι A) :
    ⟪c • x, y⟫_A = star c • ⟪x, y⟫_A :=
  CStarModule.inner_smul_left_complex (A := A) (E := CStarModule.HilbertSeq ι A)

private lemma hilbertSeq_inner_smul_right (c : ℂ) (x y : CStarModule.HilbertSeq ι A) :
    ⟪x, c • y⟫_A = c • ⟪x, y⟫_A :=
  CStarModule.inner_smul_right_complex (A := A) (E := CStarModule.HilbertSeq ι A)

/-- For $\tau : \mathbb{N} \to E$, unconditional modular Parseval convergence is equivalent to
norm convergence of ordered partial sums $\sum_{n < N} \langle x, \tau_n \rangle \langle \tau_n, x
\rangle \to \langle x, x \rangle$. -/
theorem isModularParsevalFrame_nat_iff_tendsto {τ : ℕ → E} :
    IsModularParsevalFrame A τ ↔ ∀ x : E, Tendsto
      (fun N ↦ ∑ n ∈ Finset.range N, cstarLeftInner A x (τ n) * cstarLeftInner A (τ n) x)
      atTop (𝓝 (cstarLeftInner A x x)) := by
  rw [isModularParsevalFrame_iff]
  refine forall_congr' fun x ↦ ⟨fun h ↦ h.tendsto_sum_nat, fun ht ↦ ?_⟩
  refine CStarModule.hasSum_of_tendsto_sum_nat_of_nonneg (fun n ↦ ?_) ht
  rw [cstarLeftInner_apply, cstarLeftInner_apply, ← CStarModule.star_inner (τ n) x]
  exact mul_star_self_nonneg _

/-- Polarization identity: $\langle \theta_\tau x, \theta_\tau y \rangle_A = \langle x, y
\rangle_A$ for all $x, y \in E$. -/
theorem inner_modularAnalysisSeq {τ : ι → E} (hτ : IsModularParsevalFrame A τ) (x y : E) :
    ⟪modularAnalysisSeq hτ x, modularAnalysisSeq hτ y⟫_A = ⟪x, y⟫_A := by
  let T := modularAnalysisSeq hτ
  let Δ : E → E → A := fun u v ↦ ⟪T u, T v⟫_A - ⟪u, v⟫_A
  have hself : ∀ z : E, Δ z z = 0 := fun z ↦ by
    have h := cstarLeftInner_modularAnalysisSeq_self hτ z
    rw [cstarLeftInner_apply, cstarLeftInner_apply] at h; exact sub_eq_zero.mpr h
  have hsymm : ∀ u v : E, Δ u v + Δ v u = 0 := fun u v ↦ by
    have h := hself (u + v); have hu := hself u; have hv := hself v
    dsimp only [Δ, T] at h hu hv ⊢
    rw [modularAnalysisSeq_add, hilbertSeq_inner_add_left, hilbertSeq_inner_add_right,
      hilbertSeq_inner_add_right, CStarModule.inner_add_left, CStarModule.inner_add_right,
      CStarModule.inner_add_right] at h
    have hab : ⟪T u, T v⟫_A - ⟪u, v⟫_A + (⟪T v, T u⟫_A - ⟪v, u⟫_A) =
        (⟪T u, T u⟫_A + ⟪T u, T v⟫_A + (⟪T v, T u⟫_A + ⟪T v, T v⟫_A) -
          (⟪u, u⟫_A + ⟪u, v⟫_A + (⟪v, u⟫_A + ⟪v, v⟫_A))) -
          (⟪T u, T u⟫_A - ⟪u, u⟫_A) - (⟪T v, T v⟫_A - ⟪v, v⟫_A) := by abel
    dsimp only [T] at hab; rw [hab, h, hu, hv]; simp
  have hskew : Δ x y - Δ y x = 0 := by
    have hI := hsymm x (Complex.I • y)
    have h1 : Δ x (Complex.I • y) = Complex.I • Δ x y := by
      dsimp only [Δ, T]; rw [modularAnalysisSeq_smul_complex, hilbertSeq_inner_smul_right,
        CStarModule.inner_smul_right_complex, smul_sub]
    have h2 : Δ (Complex.I • y) x = -(Complex.I • Δ y x) := by
      dsimp only [Δ, T]; rw [modularAnalysisSeq_smul_complex, hilbertSeq_inner_smul_left,
        CStarModule.inner_smul_left_complex]
      simp only [Complex.star_def, Complex.conj_I, neg_smul, smul_sub]; abel
    rw [h1, h2, ← sub_eq_add_neg, ← smul_sub] at hI
    simpa [smul_smul] using congrArg ((-Complex.I) • ·) hI
  have h2 : (2 : ℂ) • Δ x y = 0 := by
    rw [two_smul, show Δ x y + Δ x y = (Δ x y + Δ y x) + (Δ x y - Δ y x) by abel,
      hsymm x y, hskew, add_zero]
  exact sub_eq_zero.mp (by simpa [smul_smul] using congrArg ((2 : ℂ)⁻¹ • ·) h2)

/-- Left-inner-product preservation $\langle \theta_\tau x, \theta_\tau y \rangle =
\langle x, y \rangle$. -/
theorem cstarLeftInner_modularAnalysisSeq {τ : ι → E} (hτ : IsModularParsevalFrame A τ)
    (x y : E) :
    cstarLeftInner A (modularAnalysisSeq hτ x) (modularAnalysisSeq hτ y) =
      cstarLeftInner A x y := by
  simpa [cstarLeftInner_apply] using inner_modularAnalysisSeq hτ y x

/-- Polarized Parseval identity: $\sum_n \langle x, \tau_n \rangle \langle \tau_n, y \rangle$
converges unconditionally to $\langle x, y \rangle$ for all $x, y \in E$. -/
theorem IsModularParsevalFrame.hasSum_cstarLeftInner {τ : ι → E}
    (hτ : IsModularParsevalFrame A τ) (x y : E) :
    HasSum (fun n ↦ cstarLeftInner A x (τ n) * cstarLeftInner A (τ n) y)
      (cstarLeftInner A x y) := by
  have hsum := CStarModule.HilbertSeq.summable_inner
    (modularAnalysisSeq hτ y) (modularAnalysisSeq hτ x)
  have hfun : (fun n ↦ modularAnalysisSeq hτ x n * star (modularAnalysisSeq hτ y n)) =
      fun n ↦ cstarLeftInner A x (τ n) * cstarLeftInner A (τ n) y := by ext n; simp
  rw [← cstarLeftInner_modularAnalysisSeq hτ x y, cstarLeftInner_hilbertSeq, ← hfun]
  exact hsum.hasSum

private lemma norm_sum_smul_le_sqrt_norm_sum {τ : ι → E} (hτ : IsModularParsevalFrame A τ)
    (a : CStarModule.HilbertSeq ι A) (t : Finset ι) :
    ‖∑ n ∈ t, a n • τ n‖ ≤ √‖∑ n ∈ t, a n * star (a n)‖ := by
  rw [CStarModule.norm_eq_csSup (A := A)]
  refine csSup_le ⟨0, 0, by simp, by simp⟩ fun _ ⟨w, hw, hr⟩ ↦ hr ▸ ?_
  have hinner : ⟪w, ∑ n ∈ t, a n • τ n⟫_A =
      ∑ n ∈ t, a n * star (modularAnalysisSeq hτ w n) := by
    rw [CStarModule.inner_sum_right]; exact Finset.sum_congr rfl fun n _ ↦ by
      rw [CStarModule.inner_op_smul_right, modularAnalysisSeq_apply, CStarModule.star_inner]
  have hle_tsum : ‖∑ n ∈ t, modularAnalysisSeq hτ w n * star (modularAnalysisSeq hτ w n)‖ ≤
      ‖modularAnalysisSeq hτ w‖ ^ 2 := by
    rw [CStarModule.HilbertSeq.norm_sq_eq_norm_tsum]
    exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
      (CStarModule.sum_le_tsum_of_nonneg (fun _ ↦ mul_star_self_nonneg _)
        (modularAnalysisSeq hτ w).summable_mul_star t)
      (Finset.sum_nonneg fun _ _ ↦ mul_star_self_nonneg _)
  have hsqrt : √‖∑ n ∈ t, modularAnalysisSeq hτ w n * star (modularAnalysisSeq hτ w n)‖ ≤ 1 :=
    (Real.sqrt_le_sqrt hle_tsum).trans
      ((Real.sqrt_sq (norm_nonneg _)).trans_le ((norm_modularAnalysisSeq hτ w).trans_le hw))
  rw [hinner]
  exact (CStarModule.norm_sum_mul_star_le (modularAnalysisSeq hτ w) a t).trans
    ((mul_le_mul_of_nonneg_right hsqrt (Real.sqrt_nonneg _)).trans_eq (one_mul _))

/-- Unconditional norm convergence of $\sum_{n \in \iota} a_n \tau_n$ in a complete Hilbert
$C^*$-module $E$ for every $a \in \ell^2(\iota, A)$. -/
theorem summable_modularSynthesis [CompleteSpace E] {τ : ι → E}
    (hτ : IsModularParsevalFrame A τ) (a : CStarModule.HilbertSeq ι A) :
    Summable fun n ↦ a n • τ n := by
  classical
  rw [summable_iff_vanishing_norm]; intro ε hε
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp a.summable_mul_star
    ((ε / 2) ^ 2) (sq_pos_of_pos (half_pos hε))
  refine ⟨s, fun t ht ↦ ((norm_sum_smul_le_sqrt_norm_sum hτ a t).trans ?_).trans_lt
    (half_lt_self hε)⟩
  exact (Real.sqrt_le_sqrt (hs t ht).le).trans_eq (Real.sqrt_sq (half_pos hε).le)

/-- The modular synthesis operator is norm-contractive: $\|\theta_\tau^*(a)\| \le \|a\|$. -/
theorem norm_modularSynthesis_le [CompleteSpace E] {τ : ι → E} (hτ : IsModularParsevalFrame A τ)
    (a : CStarModule.HilbertSeq ι A) : ‖modularSynthesis A τ a‖ ≤ ‖a‖ := by
  refine le_of_tendsto'
    (continuous_norm.tendsto _ |>.comp (summable_modularSynthesis hτ a).hasSum) fun t ↦ ?_
  refine (norm_sum_smul_le_sqrt_norm_sum hτ a t).trans ?_
  refine (Real.sqrt_le_sqrt ?_).trans_eq (Real.sqrt_sq (norm_nonneg a))
  rw [CStarModule.HilbertSeq.norm_sq_eq_norm_tsum]
  exact CStarAlgebra.norm_le_norm_of_le_of_nonneg
    (CStarModule.sum_le_tsum_of_nonneg (fun _ ↦ mul_star_self_nonneg _) a.summable_mul_star t)
    (Finset.sum_nonneg fun _ _ ↦ mul_star_self_nonneg _)

/-- Adjoint-pair relation $\langle \theta_\tau x, a \rangle_A = \langle x, \theta_\tau^* a
\rangle_A$ between modular analysis and modular synthesis. -/
theorem isAdjointPair_modularAnalysis_synthesis [CompleteSpace E] {τ : ι → E}
    (hτ : IsModularParsevalFrame A τ) :
    CStarModule.IsAdjointPair A (modularAnalysisSeq hτ) (modularSynthesis A τ) := by
  rw [CStarModule.isAdjointPair_iff]; intro x a
  rw [CStarModule.HilbertSeq.inner_def (modularAnalysisSeq hτ x) a, modularSynthesis_apply]
  have htsum := ((summable_modularSynthesis hτ a).hasSum.map (CStarModule.innerSL (A := A) x)
    (CStarModule.innerSL (A := A) x).continuous).tsum_eq
  simp only [Function.comp_apply, CStarModule.innerSL_apply,
    CStarModule.inner_op_smul_right] at htsum
  rw [← htsum]; exact tsum_congr fun n ↦ by rw [modularAnalysisSeq_apply, CStarModule.star_inner]

/-- Frank–Larson bundled adjointable analysis operator $\theta_\tau : E \to \ell^2(\iota, A)$. -/
noncomputable def modularAnalysisAdjointable [CompleteSpace E] {τ : ι → E}
    (hτ : IsModularParsevalFrame A τ) :
    CStarModule.AdjointableMap A E (CStarModule.HilbertSeq ι A) :=
  CStarModule.AdjointableMap.ofIsAdjointPair (modularAnalysisSeq hτ) (modularSynthesis A τ)
    (isAdjointPair_modularAnalysis_synthesis hτ)

theorem modularAnalysisAdjointable_def [CompleteSpace E] {τ : ι → E}
    (hτ : IsModularParsevalFrame A τ) :
    modularAnalysisAdjointable hτ = CStarModule.AdjointableMap.ofIsAdjointPair
      (modularAnalysisSeq hτ) (modularSynthesis A τ)
      (isAdjointPair_modularAnalysis_synthesis hτ) := by rfl

@[simp, grind =]
theorem modularAnalysisAdjointable_apply [CompleteSpace E] {τ : ι → E}
    (hτ : IsModularParsevalFrame A τ) (x : E) :
    modularAnalysisAdjointable hτ x = modularAnalysisSeq hτ x :=
  CStarModule.AdjointableMap.ofIsAdjointPair_apply _ _ _ x

@[simp, grind =]
theorem modularAnalysisAdjointable_adjoint_apply [CompleteSpace E] {τ : ι → E}
    (hτ : IsModularParsevalFrame A τ) (a : CStarModule.HilbertSeq ι A) :
    (modularAnalysisAdjointable hτ).adjoint a = modularSynthesis A τ a := by
  rw [modularAnalysisAdjointable_def, CStarModule.AdjointableMap.ofIsAdjointPair_def,
    CStarModule.IsAdjointPair.continuousLinearMap_apply]

/-- Isometric property $\|\theta_\tau x\| = \|x\|$ of `modularAnalysisAdjointable`. -/
theorem norm_modularAnalysisAdjointable_apply [CompleteSpace E] {τ : ι → E}
    (hτ : IsModularParsevalFrame A τ) (x : E) : ‖modularAnalysisAdjointable hτ x‖ = ‖x‖ := by
  rw [modularAnalysisAdjointable_apply, norm_modularAnalysisSeq]

/-- Synthesis after analysis reconstructs every $x \in E$: $\theta_\tau^*(\theta_\tau x) = x$. -/
theorem modularSynthesis_modularAnalysisSeq [CompleteSpace E] {τ : ι → E}
    (hτ : IsModularParsevalFrame A τ) (x : E) :
    modularSynthesis A τ (modularAnalysisSeq hτ x) = x := by
  refine CStarModule.ext_inner_left (A := A) fun y ↦ ?_
  rw [← CStarModule.isAdjointPair_iff.mp (isAdjointPair_modularAnalysis_synthesis hτ) y
    (modularAnalysisSeq hτ x), inner_modularAnalysisSeq]

/-- Frank–Larson modular Parseval reconstruction: $\sum_{n \in \iota} \langle x, \tau_n \rangle
\bullet \tau_n$ converges unconditionally in norm to $x$. -/
theorem IsModularParsevalFrame.hasSum_reconstruction [CompleteSpace E] {τ : ι → E}
    (hτ : IsModularParsevalFrame A τ) (x : E) :
    HasSum (fun n ↦ cstarLeftInner A x (τ n) • τ n) x := by
  have hs := (summable_modularSynthesis hτ (modularAnalysisSeq hτ x)).hasSum
  rwa [← modularSynthesis_apply, modularSynthesis_modularAnalysisSeq] at hs

end GeneralAnalysis

/-! ### Extended Support Count, Mutual Coherence, and Noncommutative Uncertainty Principle -/

/-- Extended $\ell_0$ support cardinality `((Function.support f).encard : ℝ≥0∞)`. -/
noncomputable def l0ENorm {ι α : Type*} [Zero α] (f : ι → α) : ℝ≥0∞ :=
  ((Function.support f).encard : ℝ≥0∞)

theorem l0ENorm_def {ι α : Type*} [Zero α] :
    l0ENorm (ι := ι) (α := α) = fun f ↦ ((Function.support f).encard : ℝ≥0∞) := by rfl

@[simp, grind =]
theorem l0ENorm_apply_eq_encard {ι α : Type*} [Zero α] (f : ι → α) :
    l0ENorm f = ((Function.support f).encard : ℝ≥0∞) := by rfl

/-- When `Function.support f` is finite, `l0ENorm f = ((Function.support f).ncard : ℝ≥0∞)`. -/
theorem l0ENorm_eq_natCast_of_finite {ι α : Type*} [Zero α] {f : ι → α}
    (hf : (Function.support f).Finite) : l0ENorm f = ((Function.support f).ncard : ℝ≥0∞) := by
  rw [l0ENorm_apply_eq_encard, ← hf.cast_ncard_eq, ENat.toENNReal_coe]

/-- On a `Fintype` index set, `l0ENorm f` agrees with `(l0Norm f : ℝ≥0∞)`. -/
theorem l0ENorm_coe_fintype {ι α : Type*} [Fintype ι] [Zero α] (f : ι → α) :
    l0ENorm f = (l0Norm f : ℝ≥0∞) := by
  rw [l0ENorm_eq_natCast_of_finite (Set.toFinite _), l0Norm_eq_ncard_support]

/-- When `Function.support f` is infinite, `l0ENorm f = ⊤`. -/
theorem l0ENorm_eq_top_of_infinite {ι α : Type*} [Zero α] {f : ι → α}
    (hf : (Function.support f).Infinite) : l0ENorm f = ⊤ := by
  rw [l0ENorm_apply_eq_encard, Set.encard_eq_top_iff.mpr hf, ENat.toENNReal_top]

/-- Every nonzero family $f \ne 0$ has extended support count at least $1$. -/
theorem one_le_l0ENorm_of_ne_zero {ι α : Type*} [Zero α] {f : ι → α} (hf : f ≠ 0) :
    1 ≤ l0ENorm f := by
  rw [l0ENorm_apply_eq_encard, ← ENat.toENNReal_one, ENat.toENNReal_le]
  exact Set.one_le_encard_iff_nonempty.mpr (Function.support_nonempty_iff.mpr hf)

private lemma real_mul_le_half_add_sq (a b : ℝ) : a * b ≤ ((a + b) / 2) ^ 2 := by
  nlinarith [sq_nonneg (a - b)]

private lemma ennreal_mul_le_half_add_sq (a b : ℝ≥0∞) : a * b ≤ ((a + b) / 2) ^ 2 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · rw [top_add, ENNReal.top_div_of_ne_top (by norm_num), ENNReal.top_pow two_ne_zero]
    exact le_top
  · rcases eq_or_ne b ⊤ with rfl | hb
    · rw [add_top, ENNReal.top_div_of_ne_top (by norm_num), ENNReal.top_pow two_ne_zero]
      exact le_top
    · have hreal := ENNReal.ofReal_le_ofReal (real_mul_le_half_add_sq a.toReal b.toReal)
      have hmul : ENNReal.ofReal (a.toReal * b.toReal) = a * b := by
        rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal ha,
          ENNReal.ofReal_toReal hb]
      have hrhs : ENNReal.ofReal (((a.toReal + b.toReal) / 2) ^ 2) = ((a + b) / 2) ^ 2 := by
        rw [ENNReal.ofReal_pow (by positivity) 2, ENNReal.ofReal_div_of_pos zero_lt_two,
          ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg,
          ENNReal.ofReal_toReal ha, ENNReal.ofReal_toReal hb, ENNReal.ofReal_ofNat]
      rwa [hmul, hrhs] at hreal

section SupModularDefs

variable (A : Type*) {ι κ E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [AddCommGroup E]
  [Module ℂ E] [SMul A E] [Norm E] [CStarModule A E]

/-- Modular mutual coherence $\sup_{n, m} \|\langle \tau_n, \omega_m \rangle\|^2$. -/
noncomputable def supModularInnerSq (τ : ι → E) (ω : κ → E) : ℝ :=
  sSup { r : ℝ | ∃ (n : ι) (m : κ), r = ‖cstarLeftInner A (τ n) (ω m)‖ ^ 2 }

theorem supModularInnerSq_def :
    supModularInnerSq A (ι := ι) (κ := κ) (E := E) =
      fun τ ω ↦ sSup { r : ℝ | ∃ (n : ι) (m : κ), r = ‖cstarLeftInner A (τ n) (ω m)‖ ^ 2 } := by
  rfl

@[simp, grind =]
theorem supModularInnerSq_apply (τ : ι → E) (ω : κ → E) :
    supModularInnerSq A τ ω =
      sSup { r : ℝ | ∃ (n : ι) (m : κ), r = ‖cstarLeftInner A (τ n) (ω m)‖ ^ 2 } := by rfl

/-- `supModularInnerSq` is always nonnegative. -/
theorem supModularInnerSq_nonneg (τ : ι → E) (ω : κ → E) : 0 ≤ supModularInnerSq A τ ω := by
  rw [supModularInnerSq_apply]; exact Real.sSup_nonneg (by rintro _ ⟨n, m, rfl⟩; positivity)

end SupModularDefs

section CoherenceBounds

variable {A ι κ E : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E]

/-- Every element of a modular Parseval frame has norm at most $1$. -/
theorem norm_le_one_of_isModularParsevalFrame {τ : ι → E} (hτ : IsModularParsevalFrame A τ)
    (n : ι) : ‖τ n‖ ≤ 1 := by
  have hs := isModularParsevalFrame_iff.mp hτ (τ n)
  have hle : cstarLeftInner A (τ n) (τ n) * cstarLeftInner A (τ n) (τ n) ≤
      cstarLeftInner A (τ n) (τ n) := by
    refine (CStarModule.le_tsum_of_nonneg (fun i ↦ ?_) hs.summable n).trans_eq hs.tsum_eq
    rw [cstarLeftInner_apply, cstarLeftInner_apply, ← CStarModule.star_inner (τ i) (τ n)]
    exact mul_star_self_nonneg _
  have hself : cstarLeftInner A (τ n) (τ n) * star (cstarLeftInner A (τ n) (τ n)) =
      cstarLeftInner A (τ n) (τ n) * cstarLeftInner A (τ n) (τ n) := by rw [cstarLeftInner_star]
  have hnorm : ‖cstarLeftInner A (τ n) (τ n)‖ ^ 2 ≤ ‖cstarLeftInner A (τ n) (τ n)‖ := by
    rw [sq, ← CStarRing.norm_self_mul_star, hself]
    exact CStarAlgebra.norm_le_norm_of_le_of_nonneg hle
      (hself ▸ mul_star_self_nonneg (cstarLeftInner A (τ n) (τ n)))
  have hsq1 : ‖cstarLeftInner A (τ n) (τ n)‖ ≤ 1 := by nlinarith
  rw [← norm_sq_eq_norm_cstarLeftInner_self (A := A)] at hsq1
  nlinarith [norm_nonneg (τ n)]

private lemma norm_cstarLeftInner_sq_le_one {τ : ι → E} {ω : κ → E}
    (hτ : IsModularParsevalFrame A τ) (hω : IsModularParsevalFrame A ω) (n : ι) (m : κ) :
    ‖cstarLeftInner A (τ n) (ω m)‖ ^ 2 ≤ 1 := by
  have hle : ‖cstarLeftInner A (τ n) (ω m)‖ ≤ 1 :=
    (CStarModule.norm_inner_le E).trans <|
      (mul_le_mul (norm_le_one_of_isModularParsevalFrame hω m)
        (norm_le_one_of_isModularParsevalFrame hτ n) (norm_nonneg _) zero_le_one).trans_eq
        (one_mul 1)
  nlinarith [norm_nonneg (cstarLeftInner A (τ n) (ω m))]

/-- For modular Parseval frames $\tau, \omega$, $\{\|\langle \tau_n, \omega_m \rangle\|^2\}$ is
bounded above by $1$. -/
theorem bddAbove_modularInnerSq_of_isModularParsevalFrame {τ : ι → E} {ω : κ → E}
    (hτ : IsModularParsevalFrame A τ) (hω : IsModularParsevalFrame A ω) :
    BddAbove { r : ℝ | ∃ (n : ι) (m : κ), r = ‖cstarLeftInner A (τ n) (ω m)‖ ^ 2 } :=
  ⟨1, by rintro _ ⟨n, m, rfl⟩; exact norm_cstarLeftInner_sq_le_one hτ hω n m⟩

/-- Every pairwise squared norm $\|\langle \tau_n, \omega_m \rangle\|^2$ is bounded above by
`supModularInnerSq A τ ω`. -/
theorem norm_cstarLeftInner_sq_le_supModularInnerSq {τ : ι → E} {ω : κ → E}
    (hτ : IsModularParsevalFrame A τ) (hω : IsModularParsevalFrame A ω) (n : ι) (m : κ) :
    ‖cstarLeftInner A (τ n) (ω m)‖ ^ 2 ≤ supModularInnerSq A τ ω := by
  rw [supModularInnerSq_apply]
  exact le_csSup (bddAbove_modularInnerSq_of_isModularParsevalFrame hτ hω) ⟨n, m, rfl⟩

/-- Non-junk strict positivity and unit upper bound
$0 < \sup_{n, m} \|\langle \tau_n, \omega_m \rangle\|^2 \le 1$ whenever $x \ne 0$ in $E$. -/
theorem supModularInnerSq_pos_and_le_one {τ : ι → E} {ω : κ → E}
    (hτ : IsModularParsevalFrame A τ) (hω : IsModularParsevalFrame A ω) {x : E} (hx : x ≠ 0) :
    0 < supModularInnerSq A τ ω ∧ supModularInnerSq A τ ω ≤ 1 := by
  have hex_τ : ∃ n : ι, cstarLeftInner A x (τ n) ≠ 0 := by
    by_contra hzero; push Not at hzero
    have hs := isModularParsevalFrame_iff.mp hτ x; simp only [hzero, zero_mul] at hs
    exact hx (cstarLeftInner_self_eq_zero.mp (hs.unique hasSum_zero))
  obtain ⟨n₀, hn₀⟩ := hex_τ
  have hτn₀ : τ n₀ ≠ 0 := fun h0 ↦ by simp [h0] at hn₀
  have hex_ω : ∃ m : κ, cstarLeftInner A (τ n₀) (ω m) ≠ 0 := by
    by_contra hzero; push Not at hzero
    have hs := isModularParsevalFrame_iff.mp hω (τ n₀); simp only [hzero, zero_mul] at hs
    exact hτn₀ (cstarLeftInner_self_eq_zero.mp (hs.unique hasSum_zero))
  obtain ⟨m₀, hm₀⟩ := hex_ω
  refine ⟨lt_of_lt_of_le (sq_pos_of_pos (norm_pos_iff.mpr hm₀))
      (norm_cstarLeftInner_sq_le_supModularInnerSq hτ hω n₀ m₀), ?_⟩
  rw [supModularInnerSq_apply]
  refine csSup_le ⟨‖cstarLeftInner A (τ n₀) (ω m₀)‖ ^ 2, n₀, m₀, rfl⟩ ?_
  rintro _ ⟨n, m, rfl⟩; exact norm_cstarLeftInner_sq_le_one hτ hω n m

private lemma smul_cstarLeftInner_self_mono {r₁ r₂ : ℝ} (hr : r₁ ≤ r₂) (x : E) :
    r₁ • cstarLeftInner A x x ≤ r₂ • cstarLeftInner A x x := by
  rw [← sub_nonneg, ← sub_smul]
  have hsq : r₂ - r₁ = √(r₂ - r₁) * √(r₂ - r₁) := (Real.mul_self_sqrt (sub_nonneg.mpr hr)).symm
  have hid : (r₂ - r₁) • cstarLeftInner A x x =
      cstarLeftInner A ((√(r₂ - r₁) : ℝ) • x) ((√(r₂ - r₁) : ℝ) • x) := by
    rw [cstarLeftInner_apply, cstarLeftInner_apply, CStarModule.inner_smul_left_real,
      CStarModule.inner_smul_right_real, smul_smul, ← hsq]
  rw [hid]; exact cstarLeftInner_self_nonneg _

/-- Finite-subset multiplicative lower bound
$1 \le (\sup_{n, m} \|\langle \tau_n, \omega_m \rangle\|^2) \cdot |S_\tau| \cdot |S_\omega|$
whenever $\mathrm{supp}(\theta_\tau x) \subseteq S_\tau$ and $\mathrm{supp}(\theta_\omega x)
\subseteq S_\omega$. -/
theorem one_le_supModularInnerSq_mul_card_of_finite [CompleteSpace E] {τ : ι → E} {ω : κ → E}
    (hτ : IsModularParsevalFrame A τ) (hω : IsModularParsevalFrame A ω) {x : E} (hx : x ≠ 0)
    {Sτ : Finset ι} {Sω : Finset κ}
    (hSτ : Function.support (modularAnalysisAdjointable hτ x) ⊆ ↑Sτ)
    (hSω : Function.support (modularAnalysisAdjointable hω x) ⊆ ↑Sω) :
    1 ≤ supModularInnerSq A τ ω * ((Sτ.card : ℝ) * (Sω.card : ℝ)) := by
  have hsum_τ : cstarLeftInner A x x =
      ∑ n ∈ Sτ, cstarLeftInner A x (τ n) * cstarLeftInner A (τ n) x := by
    rw [← (isModularParsevalFrame_iff.mp hτ x).tsum_eq]; refine tsum_eq_sum fun n hn ↦ ?_
    have h0 : ⟪τ n, x⟫_A = 0 := by
      simpa [modularAnalysisAdjointable_apply] using
        Function.notMem_support.mp fun hm ↦ hn (hSτ hm)
    rw [cstarLeftInner_apply, h0, zero_mul]
  have hsum_ω : cstarLeftInner A x x =
      ∑ k ∈ Sω, cstarLeftInner A x (ω k) * cstarLeftInner A (ω k) x := by
    rw [← (isModularParsevalFrame_iff.mp hω x).tsum_eq]; refine tsum_eq_sum fun k hk ↦ ?_
    have h0 : ⟪ω k, x⟫_A = 0 := by
      simpa [modularAnalysisAdjointable_apply] using
        Function.notMem_support.mp fun hm ↦ hk (hSω hm)
    rw [cstarLeftInner_apply, h0, zero_mul]
  have hrec_ω : x = ∑ m ∈ Sω, cstarLeftInner A x (ω m) • ω m := by
    conv_lhs => rw [← (hω.hasSum_reconstruction x).tsum_eq]
    refine tsum_eq_sum fun m hm ↦ ?_
    have h0 : ⟪ω m, x⟫_A = 0 := by
      simpa [modularAnalysisAdjointable_apply] using
        Function.notMem_support.mp fun hm' ↦ hm (hSω hm')
    rw [cstarLeftInner_apply, h0, CStarModule.zero_op_smul]
  have hterm : ∀ n ∈ Sτ, cstarLeftInner A x (τ n) * cstarLeftInner A (τ n) x ≤
      ((Sω.card : ℝ) * supModularInnerSq A τ ω) • cstarLeftInner A x x := by
    intro n _
    let u : C⋆ᵐᵒᵈ(A, Sω → A) :=
      (WithCStarModule.equiv A (Sω → A)).symm fun m ↦ cstarLeftInner A x (ω m.1)
    let v : C⋆ᵐᵒᵈ(A, Sω → A) :=
      (WithCStarModule.equiv A (Sω → A)).symm fun m ↦ cstarLeftInner A (τ n) (ω m.1)
    have huv : cstarLeftInner A u v = cstarLeftInner A x (τ n) := by
      simp only [cstarLeftInner_apply, u, v, WithCStarModule.pi_inner,
        WithCStarModule.inner_def, WithCStarModule.equiv_symm_pi_apply, Finset.univ_eq_attach]
      rw [Finset.sum_attach Sω fun m ↦ ⟪ω m, x⟫_A * star ⟪ω m, τ n⟫_A]
      conv_rhs => rw [hrec_ω]
      rw [CStarModule.inner_sum_right]; exact Finset.sum_congr rfl fun m _ ↦ by
        rw [CStarModule.inner_op_smul_right, cstarLeftInner_apply, CStarModule.star_inner]
    have hvu : cstarLeftInner A v u = cstarLeftInner A (τ n) x := by
      rw [← cstarLeftInner_star, huv, cstarLeftInner_star]
    have huu : cstarLeftInner A u u = cstarLeftInner A x x := by
      simp only [cstarLeftInner_apply, u, WithCStarModule.pi_inner,
        WithCStarModule.inner_def, WithCStarModule.equiv_symm_pi_apply, Finset.univ_eq_attach]
      rw [Finset.sum_attach Sω fun k ↦ ⟪ω k, x⟫_A * star ⟪ω k, x⟫_A,
        ← cstarLeftInner_apply A x x, hsum_ω]
      exact Finset.sum_congr rfl fun k _ ↦ by
        rw [cstarLeftInner_apply, cstarLeftInner_apply, CStarModule.star_inner]
    have hvv : cstarLeftInner A v v =
        ∑ m ∈ Sω, cstarLeftInner A (τ n) (ω m) * star (cstarLeftInner A (τ n) (ω m)) := by
      simp only [cstarLeftInner_apply, v, WithCStarModule.pi_inner,
        WithCStarModule.inner_def, WithCStarModule.equiv_symm_pi_apply, Finset.univ_eq_attach]
      exact Finset.sum_attach Sω fun m ↦ ⟪ω m, τ n⟫_A * star ⟪ω m, τ n⟫_A
    have hcs := noncommutative_cauchy_schwarz (A := A) u v
    rw [huv, hvu, huu, hvv] at hcs
    have hnorm_vv : ‖∑ m ∈ Sω, cstarLeftInner A (τ n) (ω m) *
        star (cstarLeftInner A (τ n) (ω m))‖ ≤ (Sω.card : ℝ) * supModularInnerSq A τ ω := by
      calc ‖∑ m ∈ Sω, cstarLeftInner A (τ n) (ω m) * star (cstarLeftInner A (τ n) (ω m))‖
          ≤ ∑ m ∈ Sω, ‖cstarLeftInner A (τ n) (ω m) * star (cstarLeftInner A (τ n) (ω m))‖ :=
            norm_sum_le Sω _
        _ = ∑ m ∈ Sω, ‖cstarLeftInner A (τ n) (ω m)‖ ^ 2 :=
            Finset.sum_congr rfl fun m _ ↦ by rw [CStarRing.norm_self_mul_star, sq]
        _ ≤ Sω.card • supModularInnerSq A τ ω := Finset.sum_le_card_nsmul Sω _ _ fun m _ ↦
            norm_cstarLeftInner_sq_le_supModularInnerSq hτ hω n m
        _ = (Sω.card : ℝ) * supModularInnerSq A τ ω := nsmul_eq_mul _ _
    exact hcs.trans (smul_cstarLeftInner_self_mono hnorm_vv x)
  have horder : cstarLeftInner A x x ≤
      (supModularInnerSq A τ ω * ((Sτ.card : ℝ) * (Sω.card : ℝ))) • cstarLeftInner A x x := by
    calc cstarLeftInner A x x
        = ∑ n ∈ Sτ, cstarLeftInner A x (τ n) * cstarLeftInner A (τ n) x := hsum_τ
      _ ≤ ∑ _n ∈ Sτ, ((Sω.card : ℝ) * supModularInnerSq A τ ω) • cstarLeftInner A x x :=
          Finset.sum_le_sum hterm
      _ = Sτ.card • (((Sω.card : ℝ) * supModularInnerSq A τ ω) • cstarLeftInner A x x) :=
          Finset.sum_const _
      _ = (supModularInnerSq A τ ω * ((Sτ.card : ℝ) * (Sω.card : ℝ))) •
          cstarLeftInner A x x := by
          rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul]; congr 1; ring
  have hnorm_ineq :=
    CStarAlgebra.norm_le_norm_of_le_of_nonneg horder (cstarLeftInner_self_nonneg x)
  have hc_nonneg : 0 ≤ supModularInnerSq A τ ω * ((Sτ.card : ℝ) * (Sω.card : ℝ)) :=
    mul_nonneg (supModularInnerSq_nonneg A τ ω)
      (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  rw [norm_smul, Real.norm_of_nonneg hc_nonneg, ← norm_sq_eq_norm_cstarLeftInner_self (A := A)]
    at hnorm_ineq
  have hmul : 1 * ‖x‖ ^ 2 ≤
      (supModularInnerSq A τ ω * ((Sτ.card : ℝ) * (Sω.card : ℝ))) * ‖x‖ ^ 2 := by linarith
  exact le_of_mul_le_mul_right hmul (pow_pos (CStarModule.norm_pos A hx) 2)

end CoherenceBounds

section MainTheorem

variable {A ι κ E : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [SMul A E] [CStarModule A E] [CompleteSpace E]

/-- Finite-support real-valued Noncommutative Uncertainty Principle for $x \ne 0$. -/
theorem noncommutative_uncertainty_principle_finite {τ : ι → E} {ω : κ → E}
    (hτ : IsModularParsevalFrame A τ) (hω : IsModularParsevalFrame A ω) {x : E} (hx : x ≠ 0)
    (hfinτ : (Function.support (modularAnalysisAdjointable hτ x)).Finite)
    (hfinω : (Function.support (modularAnalysisAdjointable hω x)).Finite) :
    (supModularInnerSq A τ ω)⁻¹ ≤
        ((Function.support (modularAnalysisAdjointable hτ x)).ncard : ℝ) *
          ((Function.support (modularAnalysisAdjointable hω x)).ncard : ℝ) ∧
      ((Function.support (modularAnalysisAdjointable hτ x)).ncard : ℝ) *
          ((Function.support (modularAnalysisAdjointable hω x)).ncard : ℝ) ≤
        ((((Function.support (modularAnalysisAdjointable hτ x)).ncard : ℝ) +
          ((Function.support (modularAnalysisAdjointable hω x)).ncard : ℝ)) / 2) ^ 2 := by
  let Sτ := hfinτ.toFinset; let Sω := hfinω.toFinset
  have hone := one_le_supModularInnerSq_mul_card_of_finite hτ hω hx (Sτ := Sτ) (Sω := Sω)
    (fun _ hm ↦ hfinτ.mem_toFinset.mpr hm) (fun _ hm ↦ hfinω.mem_toFinset.mpr hm)
  have hcardτ : Sτ.card = (Function.support (modularAnalysisAdjointable hτ x)).ncard := by
    rw [← Set.ncard_coe_finset Sτ, Set.Finite.coe_toFinset]
  have hcardω : Sω.card = (Function.support (modularAnalysisAdjointable hω x)).ncard := by
    rw [← Set.ncard_coe_finset Sω, Set.Finite.coe_toFinset]
  rw [hcardτ, hcardω] at hone
  exact ⟨(inv_le_iff_one_le_mul₀' (supModularInnerSq_pos_and_le_one hτ hω hx).1).mpr hone,
    real_mul_le_half_add_sq _ _⟩

/-- Noncommutative Donoho–Stark–Elad–Bruckstein–Ricaud–Torrésani Uncertainty Principle for
arbitrary index types $\iota, \kappa$ in $\mathbb{R}_{\ge 0}^\infty$. -/
theorem noncommutative_uncertainty_principle {τ : ι → E} {ω : κ → E}
    (hτ : IsModularParsevalFrame A τ) (hω : IsModularParsevalFrame A ω) {x : E} (hx : x ≠ 0) :
    ENNReal.ofReal (supModularInnerSq A τ ω)⁻¹ ≤
        l0ENorm (modularAnalysisAdjointable hτ x) *
          l0ENorm (modularAnalysisAdjointable hω x) ∧
      l0ENorm (modularAnalysisAdjointable hτ x) *
          l0ENorm (modularAnalysisAdjointable hω x) ≤
        ((l0ENorm (modularAnalysisAdjointable hτ x) +
          l0ENorm (modularAnalysisAdjointable hω x)) / 2) ^ 2 := by
  refine ⟨?_, ennreal_mul_le_half_add_sq _ _⟩
  have hneτ : ⇑(modularAnalysisAdjointable hτ x) ≠ 0 := fun h0 ↦ by
    have hseq : modularAnalysisAdjointable hτ x = 0 := by ext n; exact congrFun h0 n
    have hn : ‖x‖ = 0 := by rw [← norm_modularAnalysisAdjointable_apply hτ x, hseq, norm_zero]
    exact hx ((CStarModule.norm_zero_iff A x).mp hn)
  have hneω : ⇑(modularAnalysisAdjointable hω x) ≠ 0 := fun h0 ↦ by
    have hseq : modularAnalysisAdjointable hω x = 0 := by ext n; exact congrFun h0 n
    have hn : ‖x‖ = 0 := by rw [← norm_modularAnalysisAdjointable_apply hω x, hseq, norm_zero]
    exact hx ((CStarModule.norm_zero_iff A x).mp hn)
  by_cases hfinτ : (Function.support (modularAnalysisAdjointable hτ x)).Finite
  · by_cases hfinω : (Function.support (modularAnalysisAdjointable hω x)).Finite
    · have heq := ENNReal.ofReal_le_ofReal
        (noncommutative_uncertainty_principle_finite hτ hω hx hfinτ hfinω).1
      rwa [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast, ← l0ENorm_eq_natCast_of_finite hfinτ,
        ← l0ENorm_eq_natCast_of_finite hfinω] at heq
    · rw [l0ENorm_eq_top_of_infinite hfinω,
        ENNReal.mul_top (ne_of_gt (zero_lt_one.trans_le (one_le_l0ENorm_of_ne_zero hneτ)))]
      exact le_top
  · rw [l0ENorm_eq_top_of_infinite hfinτ,
      ENNReal.top_mul (ne_of_gt (zero_lt_one.trans_le (one_le_l0ENorm_of_ne_zero hneω)))]
    exact le_top

/-- Sequential ($\mathbb{N}$-indexed) Noncommutative
Donoho–Stark–Elad–Bruckstein–Ricaud–Torrésani Uncertainty Principle for $x \ne 0$. -/
theorem noncommutative_uncertainty_principle_nat {τ ω : ℕ → E}
    (hτ : IsModularParsevalFrame A τ) (hω : IsModularParsevalFrame A ω) {x : E} (hx : x ≠ 0) :
    ENNReal.ofReal (supModularInnerSq A τ ω)⁻¹ ≤
        l0ENorm (modularAnalysisAdjointable hτ x) *
          l0ENorm (modularAnalysisAdjointable hω x) ∧
      l0ENorm (modularAnalysisAdjointable hτ x) *
          l0ENorm (modularAnalysisAdjointable hω x) ≤
        ((l0ENorm (modularAnalysisAdjointable hτ x) +
          l0ENorm (modularAnalysisAdjointable hω x)) / 2) ^ 2 :=
  noncommutative_uncertainty_principle hτ hω hx

end MainTheorem

/-! ### Commutative Specialization and Noncommutative Matrix Witness -/

section CommutativeBridge

variable {H ι κ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [Fintype ι] [Fintype κ]

/-- Over $A = \mathbb{C}$, a finitely indexed family $\tau : \iota \to H$ is a modular Parseval
frame if and only if `FiniteFrame.IsParseval ℂ τ` holds. -/
theorem isModularParsevalFrame_complex_iff_isParseval {τ : ι → H} :
    IsModularParsevalFrame ℂ τ ↔ FiniteFrame.IsParseval ℂ τ := by
  rw [isModularParsevalFrame_iff, FiniteFrame.isParseval_iff]; refine forall_congr' fun x ↦ ?_
  have hterm : (fun n : ι ↦ cstarLeftInner ℂ x (τ n) * cstarLeftInner ℂ (τ n) x) =
      fun n : ι ↦ ((‖⟪τ n, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
    ext n; rw [cstarLeftInner_apply, cstarLeftInner_apply, ← inner_conj_symm x (τ n),
      Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hself : cstarLeftInner ℂ x x = ((‖x‖ ^ 2 : ℝ) : ℂ) := by
    rw [cstarLeftInner_apply, inner_self_eq_norm_sq_to_K]; norm_cast
  rw [hterm, hself]; refine ⟨fun hs ↦ ?_, fun hsum ↦ ?_⟩
  · have heq := (hasSum_fintype fun n : ι ↦ ((‖⟪τ n, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ)).unique hs
    rw [← Complex.ofReal_sum] at heq; exact Complex.ofReal_injective heq
  · rw [← hsum, Complex.ofReal_sum]; exact hasSum_fintype _

/-- Every classical finite Parseval frame over $\mathbb{C}$ is a modular Parseval frame. -/
theorem isModularParsevalFrame_of_isParseval_complex {τ : ι → H}
    (hτ : FiniteFrame.IsParseval ℂ τ) : IsModularParsevalFrame ℂ τ :=
  isModularParsevalFrame_complex_iff_isParseval.mpr hτ

/-- Over $A = \mathbb{C}$, `supModularInnerSq ℂ τ ω` coincides with `maxInnerSq ℂ τ ω`. -/
theorem supModularInnerSq_complex_eq_maxInnerSq (τ : ι → H) (ω : κ → H) :
    supModularInnerSq ℂ τ ω = maxInnerSq ℂ τ ω := by
  rw [supModularInnerSq_apply, maxInnerSq_apply]; congr 1; ext r; constructor
  · rintro ⟨n, m, rfl⟩; exact ⟨(n, m), by simp only [cstarLeftInner_apply, norm_inner_symm]⟩
  · rintro ⟨⟨n, m⟩, rfl⟩; exact ⟨n, m, by simp only [cstarLeftInner_apply, norm_inner_symm]⟩

/-- Specialization of `noncommutative_uncertainty_principle` at $A = \mathbb{C}$ recovering the
classical Ricaud–Torrésani uncertainty principle on any complete complex Hilbert space $H$. -/
theorem ricaud_torresani_of_noncommutative [CompleteSpace H] {τ : ι → H} {ω : κ → H}
    (hτ : FiniteFrame.IsParseval ℂ τ) (hω : FiniteFrame.IsParseval ℂ ω) {h : H} (hh : h ≠ 0) :
    (maxInnerSq ℂ τ ω)⁻¹ ≤
        (l0Norm (TauCeti.analysisMap ℂ τ h) : ℝ) *
          (l0Norm (TauCeti.analysisMap ℂ ω h) : ℝ) ∧
      (l0Norm (TauCeti.analysisMap ℂ τ h) : ℝ) *
          (l0Norm (TauCeti.analysisMap ℂ ω h) : ℝ) ≤
        (((l0Norm (TauCeti.analysisMap ℂ τ h) : ℝ) +
          (l0Norm (TauCeti.analysisMap ℂ ω h) : ℝ)) / 2) ^ 2 := by
  have hτm := isModularParsevalFrame_of_isParseval_complex hτ
  have hωm := isModularParsevalFrame_of_isParseval_complex hω
  have hcoeτ : ⇑(modularAnalysisAdjointable hτm h) = ⇑(TauCeti.analysisMap ℂ τ h) := by
    ext j; simp [TauCeti.analysisMap_apply]
  have hcoeω : ⇑(modularAnalysisAdjointable hωm h) = ⇑(TauCeti.analysisMap ℂ ω h) := by
    ext k; simp [TauCeti.analysisMap_apply]
  have hfin := noncommutative_uncertainty_principle_finite hτm hωm hh
    (Set.toFinite _) (Set.toFinite _)
  rwa [supModularInnerSq_complex_eq_maxInnerSq, hcoeτ, hcoeω, ← l0Norm_eq_ncard_support,
    ← l0Norm_eq_ncard_support] at hfin

end CommutativeBridge

section NoncommutativeWitness

/-- Standard coordinate frame $n \mapsto \mathrm{single}(n, 1)$ on `HilbertSeq ι A`. -/
noncomputable def stdModularFrame (A ι : Type*) [CStarAlgebra A] [DecidableEq ι] (n : ι) :
    CStarModule.HilbertSeq ι A := CStarModule.HilbertSeq.single n 1

theorem stdModularFrame_def (A ι : Type*) [CStarAlgebra A] [DecidableEq ι] :
    stdModularFrame A ι = fun n ↦ CStarModule.HilbertSeq.single n 1 := by rfl

@[simp, grind =]
theorem stdModularFrame_apply (A ι : Type*) [CStarAlgebra A] [DecidableEq ι] (n : ι) :
    stdModularFrame A ι n = CStarModule.HilbertSeq.single n 1 := by rfl

/-- `stdModularFrame A ι` is a modular Parseval frame on `CStarModule.HilbertSeq ι A`. -/
theorem isModularParsevalFrame_stdModularFrame (A ι : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] [DecidableEq ι] : IsModularParsevalFrame A (stdModularFrame A ι) := by
  rw [isModularParsevalFrame_iff]; intro x
  have hfun : (fun n : ι ↦
      cstarLeftInner A x (stdModularFrame A ι n) * cstarLeftInner A (stdModularFrame A ι n) x) =
      fun n : ι ↦ x n * star (x n) := by
    ext n; rw [cstarLeftInner_apply, cstarLeftInner_apply, stdModularFrame_apply,
      CStarModule.HilbertSeq.inner_single_left, CStarModule.HilbertSeq.inner_single_right,
      star_one, mul_one, one_mul]
  rw [hfun, cstarLeftInner_hilbertSeq]; exact x.summable_mul_star.hasSum

private noncomputable def hadamardUnitaryFrame {A : Type*} [CStarAlgebra A] (u : A) :
    ℕ → CStarModule.HilbertSeq ℕ A
  | 0 => ((√2 : ℝ)⁻¹ : ℂ) •
      (CStarModule.HilbertSeq.single 0 1 + CStarModule.HilbertSeq.single 1 u)
  | 1 => ((√2 : ℝ)⁻¹ : ℂ) •
      (CStarModule.HilbertSeq.single 0 1 - CStarModule.HilbertSeq.single 1 u)
  | n + 2 => CStarModule.HilbertSeq.single (n + 2) 1

private lemma hadamard_parallelogram {A : Type*} [CStarAlgebra A] (a b : A) :
    (((√2 : ℝ)⁻¹ : ℂ) • (a + b)) * star (((√2 : ℝ)⁻¹ : ℂ) • (a + b)) +
      (((√2 : ℝ)⁻¹ : ℂ) • (a - b)) * star (((√2 : ℝ)⁻¹ : ℂ) • (a - b)) =
        a * star a + b * star b := by
  have hs_star : star (((√2 : ℝ)⁻¹ : ℂ)) = ((√2 : ℝ)⁻¹ : ℂ) := by simp
  have hs_sq : ((√2 : ℝ)⁻¹ : ℂ) * ((√2 : ℝ)⁻¹ : ℂ) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt zero_le_two, Complex.ofReal_inv, Complex.ofReal_ofNat]
  simp only [star_smul, hs_star, smul_mul_assoc, mul_smul_comm, smul_smul, hs_sq, ← smul_add]
  have hsum : (a + b) * star (a + b) + (a - b) * star (a - b) =
      (2 : ℂ) • (a * star a + b * star b) := by
    rw [two_smul]; simp only [star_add, star_sub, add_mul, sub_mul, mul_add, mul_sub]; abel
  rw [hsum, smul_smul]; norm_num

private lemma isModularParsevalFrame_hadamardUnitaryFrame {A : Type*} [CStarAlgebra A]
    [PartialOrder A] [StarOrderedRing A] {u : A} (hu : star u * u = 1) :
    IsModularParsevalFrame A (hadamardUnitaryFrame u) := by
  refine isModularParsevalFrame_nat_iff_tendsto.mpr fun x ↦ ?_
  have hlim : Tendsto (fun N ↦ ∑ n ∈ Finset.range N, x n * star (x n))
      atTop (𝓝 (cstarLeftInner A x x)) := by
    rw [cstarLeftInner_hilbertSeq]; exact x.summable_mul_star.hasSum.tendsto_sum_nat
  refine hlim.congr' (eventually_atTop.mpr ⟨2, fun N hN ↦ ?_⟩)
  obtain ⟨K, rfl⟩ : ∃ K, N = 2 + K := Nat.exists_eq_add_of_le hN
  clear hN
  induction K with
  | zero =>
      dsimp only
      simp only [Nat.add_zero, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
        zero_add]
      have hs_star : star (((√2 : ℝ)⁻¹ : ℂ)) = ((√2 : ℝ)⁻¹ : ℂ) := by simp
      have hstar_inner : ∀ y z : CStarModule.HilbertSeq ℕ A, ⟪y, z⟫_A = star ⟪z, y⟫_A :=
        fun y z ↦ (CStarModule.star_inner (A := A) z y).symm
      have h0 : cstarLeftInner A x (hadamardUnitaryFrame u 0) =
          ((√2 : ℝ)⁻¹ : ℂ) • (x 0 + x 1 * star u) := by
        rw [cstarLeftInner_apply]; dsimp only [hadamardUnitaryFrame]
        rw [hilbertSeq_inner_smul_left, hs_star, hilbertSeq_inner_add_left,
          CStarModule.HilbertSeq.inner_single_left, CStarModule.HilbertSeq.inner_single_left,
          star_one, mul_one]
      have h1 : cstarLeftInner A x (hadamardUnitaryFrame u 1) =
          ((√2 : ℝ)⁻¹ : ℂ) • (x 0 - x 1 * star u) := by
        rw [cstarLeftInner_apply]; dsimp only [hadamardUnitaryFrame]
        rw [hilbertSeq_inner_smul_left, hs_star, hilbertSeq_inner_sub_left,
          CStarModule.HilbertSeq.inner_single_left, CStarModule.HilbertSeq.inner_single_left,
          star_one, mul_one]
      have h0s : cstarLeftInner A (hadamardUnitaryFrame u 0) x =
          star (((√2 : ℝ)⁻¹ : ℂ) • (x 0 + x 1 * star u)) := by
        rw [cstarLeftInner_apply, hstar_inner, ← cstarLeftInner_apply, h0]
      have h1s : cstarLeftInner A (hadamardUnitaryFrame u 1) x =
          star (((√2 : ℝ)⁻¹ : ℂ) • (x 0 - x 1 * star u)) := by
        rw [cstarLeftInner_apply, hstar_inner, ← cstarLeftInner_apply, h1]
      rw [h0, h0s, h1, h1s, hadamard_parallelogram (x 0) (x 1 * star u)]; congr 1
      rw [star_mul, star_star, mul_assoc, ← mul_assoc (star u) u, hu, one_mul]
  | succ k ih =>
      dsimp only at ih ⊢
      rw [show 2 + (k + 1) = (2 + k) + 1 by omega, Finset.sum_range_succ, Finset.sum_range_succ,
        ih]; congr 1
      rw [Nat.add_comm 2 k]; dsimp only [hadamardUnitaryFrame]
      rw [cstarLeftInner_apply, cstarLeftInner_apply, CStarModule.HilbertSeq.inner_single_left,
        CStarModule.HilbertSeq.inner_single_right, star_one, mul_one, one_mul]

/-- Pauli-$X$ swap unitary in `CStarMatrix (Fin 2) (Fin 2) ℂ`. -/
def pauliXMatrix : CStarMatrix (Fin 2) (Fin 2) ℂ :=
  CStarMatrix.ofMatrix (Matrix.single 0 1 1 + Matrix.single 1 0 1)

theorem pauliXMatrix_def :
    pauliXMatrix = CStarMatrix.ofMatrix (Matrix.single 0 1 1 + Matrix.single 1 0 1) := by rfl

@[simp, grind =]
theorem pauliXMatrix_apply (i j : Fin 2) : pauliXMatrix i j = if i ≠ j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [pauliXMatrix_def]

private lemma pauliXMatrix_star_mul_self : star pauliXMatrix * pauliXMatrix = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [CStarMatrix.mul_apply, CStarMatrix.star_apply, Fin.sum_univ_two]

/-- Block-Hadamard Pauli-$X$ rotated family on
`CStarModule.HilbertSeq ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ)`. -/
noncomputable def hadamardSwapModularFrame :
    ℕ → CStarModule.HilbertSeq ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ) :=
  hadamardUnitaryFrame pauliXMatrix

theorem hadamardSwapModularFrame_def :
    hadamardSwapModularFrame = fun
      | 0 => ((√2 : ℝ)⁻¹ : ℂ) •
          (CStarModule.HilbertSeq.single 0 1 + CStarModule.HilbertSeq.single 1 pauliXMatrix)
      | 1 => ((√2 : ℝ)⁻¹ : ℂ) •
          (CStarModule.HilbertSeq.single 0 1 - CStarModule.HilbertSeq.single 1 pauliXMatrix)
      | n + 2 => CStarModule.HilbertSeq.single (n + 2) 1 := by
  ext (_ | _ | _) _ <;> rfl

@[simp, grind =]
theorem hadamardSwapModularFrame_zero :
    hadamardSwapModularFrame 0 = ((√2 : ℝ)⁻¹ : ℂ) •
      (CStarModule.HilbertSeq.single 0 1 + CStarModule.HilbertSeq.single 1 pauliXMatrix) := by rfl

@[simp, grind =]
theorem hadamardSwapModularFrame_one :
    hadamardSwapModularFrame 1 = ((√2 : ℝ)⁻¹ : ℂ) •
      (CStarModule.HilbertSeq.single 0 1 - CStarModule.HilbertSeq.single 1 pauliXMatrix) := by rfl

@[simp, grind =]
theorem hadamardSwapModularFrame_add_two (n : ℕ) :
    hadamardSwapModularFrame (n + 2) = CStarModule.HilbertSeq.single (n + 2) 1 := by rfl

/-- `hadamardSwapModularFrame` is a modular Parseval frame on
`CStarModule.HilbertSeq ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ)`. -/
theorem isModularParsevalFrame_hadamardSwapModularFrame :
    IsModularParsevalFrame (CStarMatrix (Fin 2) (Fin 2) ℂ) hadamardSwapModularFrame :=
  isModularParsevalFrame_hadamardUnitaryFrame pauliXMatrix_star_mul_self

/-- Concrete infinite-dimensional noncommutative $M_2(\mathbb{C})$ witness instantiating
`noncommutative_uncertainty_principle_nat` on two distinct modular Parseval frames over
`CStarModule.HilbertSeq ℕ (CStarMatrix (Fin 2) (Fin 2) ℂ)`. -/
theorem noncommutative_uncertainty_cstarMatrix_witness :
    let M2 := CStarMatrix (Fin 2) (Fin 2) ℂ
    let E := CStarModule.HilbertSeq ℕ M2
    let e00 : M2 := CStarMatrix.ofMatrix (Matrix.single 0 0 1)
    let x₀ : E := CStarModule.HilbertSeq.single 0 e00
    (∃ a b : M2, a * b ≠ b * a) ∧
      stdModularFrame M2 ℕ ≠ hadamardSwapModularFrame ∧
      IsModularParsevalFrame M2 (stdModularFrame M2 ℕ) ∧
      IsModularParsevalFrame M2 hadamardSwapModularFrame ∧
      x₀ ≠ 0 ∧
      (0 < supModularInnerSq M2 (stdModularFrame M2 ℕ) hadamardSwapModularFrame ∧
        supModularInnerSq M2 (stdModularFrame M2 ℕ) hadamardSwapModularFrame ≤ 1) ∧
      ENNReal.ofReal
          (supModularInnerSq M2 (stdModularFrame M2 ℕ) hadamardSwapModularFrame)⁻¹ ≤
        l0ENorm (modularAnalysisAdjointable (isModularParsevalFrame_stdModularFrame M2 ℕ) x₀) *
          l0ENorm
            (modularAnalysisAdjointable isModularParsevalFrame_hadamardSwapModularFrame x₀) := by
  intro M2 E e00 x₀
  have hnoncomm : ∃ a b : M2, a * b ≠ b * a := by
    refine ⟨e00, pauliXMatrix, fun h ↦ ?_⟩
    have h01 : (e00 * pauliXMatrix) 0 1 = (pauliXMatrix * e00) 0 1 :=
      congr_fun (congr_fun h 0) 1
    rw [CStarMatrix.mul_apply, CStarMatrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two] at h01
    simp [e00] at h01
  have hdistinct : stdModularFrame M2 ℕ ≠ hadamardSwapModularFrame := fun h ↦ by
    have h01 := congr_fun (congr_fun (congrArg (fun f ↦ f 0 1) h) 0) 1
    have hne : ((√2 : ℝ)⁻¹ : ℂ) ≠ 0 := by
      exact_mod_cast inv_ne_zero (Real.sqrt_ne_zero'.mpr zero_lt_two)
    simp [stdModularFrame_apply, hadamardSwapModularFrame_zero,
      CStarModule.HilbertSeq.single_eq_of_ne (by decide : (1 : ℕ) ≠ 0),
      CStarModule.HilbertSeq.smul_complex_apply, CStarMatrix.zero_apply] at h01
    exact hne h01.symm
  have hx₀ : x₀ ≠ 0 := fun h ↦ by
    have h0 : e00 = 0 := by
      have h' : x₀ 0 = 0 := by rw [h, CStarModule.HilbertSeq.zero_apply]
      rwa [CStarModule.HilbertSeq.single_eq_same] at h'
    have h00 : e00 0 0 = 0 := by rw [h0]; rfl
    simp [e00] at h00
  have hτ := isModularParsevalFrame_stdModularFrame M2 ℕ
  have hω := isModularParsevalFrame_hadamardSwapModularFrame
  exact ⟨hnoncomm, hdistinct, hτ, hω, hx₀, supModularInnerSq_pos_and_le_one hτ hω hx₀,
    (noncommutative_uncertainty_principle_nat hτ hω hx₀).1⟩

end NoncommutativeWitness

end Papers.arxiv_2406_08504
