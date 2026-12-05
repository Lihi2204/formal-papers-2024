module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Assèkè Y. Tissinam, Abudulaï Issa, Yaogan
   Mensah, "Weighted Gelfand pairs, weighted spherical Fourier transform and multipliers",
   arXiv:2406.03613, https://arxiv.org/abs/2406.03613. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Compact.GelfandPair
public import PaperLib.Topology.LocallyCompactGroupLie.DixmierMalliavin

/-!
# Weights, Pointwise Scaling, and Weighted Convolution

This module formalizes Section 2.1's pointwise weight primitives and weighted convolution on
functions and $C_c(G, \mathbb{C})$ from *Weighted Gelfand pairs, weighted spherical Fourier
transform and multipliers* (`arXiv:2406.03613`), together with the involutive-automorphism and
inversion operators used in Section 3.1.

## Main declarations

* `Papers.arxiv_2406_03613.IsWeight`, `Papers.arxiv_2406_03613.Weight`: continuous strictly
  positive weight functions $\omega : G \to (0, \infty)$ with `Weight.constOne`, `Weight.mul`,
  `Weight.compAut`, `Weight.compInv` ($\check{\omega}$), `Weight.symmProd` ($\omega\check{\omega}$),
  `Weight.IsLeftInvariant`, `Weight.IsRightInvariant`, and `Weight.IsBiInvariant`.
* `Papers.arxiv_2406_03613.mulWeight`, `Papers.arxiv_2406_03613.divWeight`,
  `Papers.arxiv_2406_03613.mulWeightCc`, `Papers.arxiv_2406_03613.divWeightCc`,
  `Papers.arxiv_2406_03613.mulWeightCcEquiv`, `Papers.arxiv_2406_03613.mulSymmWeight`:
  weight multiplication and division operators $\mathcal{M}_\omega$ and
  $\mathcal{M}_{\omega\check{\omega}}$.
* `Papers.arxiv_2406_03613.leftTranslate`, `Papers.arxiv_2406_03613.weightedTranslateFun`,
  `Papers.arxiv_2406_03613.compAut`, `Papers.arxiv_2406_03613.compAutCc`,
  `Papers.arxiv_2406_03613.compInv`, `Papers.arxiv_2406_03613.compInvCc`: translation,
  automorphism, and inversion operators $\tau_s$, $\Gamma_\omega^s$, $f^\theta$, $\check{f}$.
* `Papers.arxiv_2406_03613.weightedConvFun`, `Papers.arxiv_2406_03613.weightedConvCc`,
  `Papers.arxiv_2406_03613.isBiInvariant_weightedConvCc`: pointwise and $C_c(G, \mathbb{C})$
  weighted convolution $\ast_\omega$, associativity, and preservation of $K$-bi-invariance.

## Source correspondence

* `main.tex`: Section 2.1 (Definition 2.1, $\mathcal{M}_\omega$,
  $\tau_s$, $\Gamma_\omega^s$, and $\ast_\omega$) and Section 3.1 ($f^\theta$, $\check{f}$,
  $\check{\omega}$, $\mathcal{M}_{\omega\check{\omega}}$).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set TauCeti
open scoped CompactlySupported ENNReal NNReal Pointwise Topology

namespace Papers.arxiv_2406_03613

/-! ### 1. Positive Continuous Weights and Subgroup Invariance -/

section Weights

/-- A function `ω : G → ℝ` is a *weight* on a topological space `G` if it is continuous and
strictly positive everywhere. -/
def IsWeight {G : Type*} [TopologicalSpace G] (ω : G → ℝ) : Prop :=
  Continuous ω ∧ ∀ x : G, 0 < ω x

theorem isWeight_def {G : Type*} [TopologicalSpace G] (ω : G → ℝ) :
    IsWeight ω = (Continuous ω ∧ ∀ x : G, 0 < ω x) := rfl

@[simp, grind =]
theorem isWeight_iff {G : Type*} [TopologicalSpace G] {ω : G → ℝ} :
    IsWeight ω ↔ Continuous ω ∧ ∀ x : G, 0 < ω x := Iff.rfl

theorem IsWeight.continuous {G : Type*} [TopologicalSpace G] {ω : G → ℝ} (hω : IsWeight ω) :
    Continuous ω := hω.1

theorem IsWeight.pos {G : Type*} [TopologicalSpace G] {ω : G → ℝ} (hω : IsWeight ω) (x : G) :
    0 < ω x := hω.2 x

theorem IsWeight.ne_zero {G : Type*} [TopologicalSpace G] {ω : G → ℝ} (hω : IsWeight ω) (x : G) :
    ω x ≠ 0 := (hω.pos x).ne'

theorem isWeight_const_one (G : Type*) [TopologicalSpace G] : IsWeight (fun _ : G => (1 : ℝ)) :=
  ⟨continuous_const, fun _ => zero_lt_one⟩

theorem IsWeight.mul {G : Type*} [TopologicalSpace G] {ω₁ ω₂ : G → ℝ}
    (h₁ : IsWeight ω₁) (h₂ : IsWeight ω₂) : IsWeight (fun x => ω₁ x * ω₂ x) :=
  ⟨h₁.continuous.mul h₂.continuous, fun x => mul_pos (h₁.pos x) (h₂.pos x)⟩

theorem IsWeight.compInv {G : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G]
    {ω : G → ℝ} (hω : IsWeight ω) : IsWeight (fun x => ω x⁻¹) :=
  ⟨hω.continuous.comp continuous_inv, fun x => hω.pos x⁻¹⟩

theorem IsWeight.symmProd {G : Type*} [Group G] [TopologicalSpace G] [ContinuousInv G]
    {ω : G → ℝ} (hω : IsWeight ω) : IsWeight (fun x => ω x * ω x⁻¹) :=
  hω.mul hω.compInv

/-- Bundled continuous strictly positive weight `ω : G → (0, ∞)`. -/
@[ext]
structure Weight (G : Type*) [TopologicalSpace G] where
  /-- Underlying real-valued function of a weight. -/
  toFun : G → ℝ
  /-- Continuity of the weight. -/
  continuous_toFun : Continuous toFun
  /-- Strict positivity of the weight everywhere on `G`. -/
  pos' : ∀ x : G, 0 < toFun x

namespace Weight

section Basic

variable {G : Type*} [TopologicalSpace G]

instance : FunLike (Weight G) G ℝ where
  coe := Weight.toFun
  coe_injective f g h := by cases f; cases g; congr

instance : ContinuousMapClass (Weight G) G ℝ where
  map_continuous := Weight.continuous_toFun

@[simp]
theorem coe_mk (f : G → ℝ) (hf : Continuous f) (hpos : ∀ x : G, 0 < f x) :
    ((⟨f, hf, hpos⟩ : Weight G) : G → ℝ) = f := rfl

@[simp]
theorem toFun_eq_coe (ω : Weight G) : ω.toFun = ω := rfl

/-- Construct a `Weight G` from a function satisfying `IsWeight`. -/
def ofIsWeight {ω : G → ℝ} (hω : IsWeight ω) : Weight G :=
  ⟨ω, hω.1, hω.2⟩

@[simp, grind =]
theorem ofIsWeight_apply {ω : G → ℝ} (hω : IsWeight ω) (x : G) :
    ofIsWeight hω x = ω x := rfl

@[fun_prop]
protected theorem continuous (ω : Weight G) : Continuous (ω : G → ℝ) := ω.continuous_toFun

protected theorem pos (ω : Weight G) (x : G) : 0 < ω x := ω.pos' x

protected theorem nonneg (ω : Weight G) (x : G) : 0 ≤ ω x := (ω.pos x).le

protected theorem ne_zero (ω : Weight G) (x : G) : ω x ≠ 0 := (ω.pos x).ne'

protected theorem isWeight (ω : Weight G) : IsWeight (ω : G → ℝ) :=
  ⟨ω.continuous, ω.pos⟩

@[fun_prop]
protected theorem measurable [MeasurableSpace G] [OpensMeasurableSpace G] (ω : Weight G) :
    Measurable (ω : G → ℝ) := ω.continuous.measurable

@[fun_prop]
protected theorem aemeasurable [MeasurableSpace G] [OpensMeasurableSpace G]
    (ω : Weight G) (μ : Measure G) : AEMeasurable (ω : G → ℝ) μ :=
  ω.measurable.aemeasurable

/-- Nonnegative-real view of a weight `ω : Weight G`. -/
def toNNReal (ω : Weight G) (x : G) : ℝ≥0 := ⟨ω x, ω.nonneg x⟩

@[simp, grind =]
theorem coe_toNNReal (ω : Weight G) (x : G) : (ω.toNNReal x : ℝ) = ω x := rfl

theorem toNNReal_pos (ω : Weight G) (x : G) : 0 < ω.toNNReal x := ω.pos x

theorem toNNReal_ne_zero (ω : Weight G) (x : G) : ω.toNNReal x ≠ 0 := (ω.toNNReal_pos x).ne'

@[fun_prop]
theorem continuous_toNNReal (ω : Weight G) : Continuous ω.toNNReal :=
  ω.continuous.subtype_mk _

@[fun_prop]
theorem measurable_toNNReal [MeasurableSpace G] [OpensMeasurableSpace G] (ω : Weight G) :
    Measurable ω.toNNReal := ω.continuous_toNNReal.measurable

end Basic

/-- Constant unit weight `ω ≡ 1`. -/
def constOne (G : Type*) [TopologicalSpace G] : Weight G :=
  ⟨fun _ => 1, continuous_const, fun _ => zero_lt_one⟩

section MonoidInst

variable {G : Type*} [TopologicalSpace G]

@[simp, grind =]
theorem constOne_apply (x : G) : constOne G x = 1 := rfl

instance : One (Weight G) := ⟨constOne G⟩

@[simp, grind =]
theorem one_apply (x : G) : (1 : Weight G) x = 1 := rfl

/-- Pointwise product of two weights. -/
protected def mul (ω₁ ω₂ : Weight G) : Weight G :=
  ⟨fun x => ω₁ x * ω₂ x, ω₁.continuous.mul ω₂.continuous, fun x => mul_pos (ω₁.pos x) (ω₂.pos x)⟩

instance : Mul (Weight G) := ⟨Weight.mul⟩

@[simp, grind =]
theorem mul_apply (ω₁ ω₂ : Weight G) (x : G) : (ω₁ * ω₂) x = ω₁ x * ω₂ x := rfl

instance : CommMonoid (Weight G) where
  mul_assoc ω₁ ω₂ ω₃ := by ext x; exact mul_assoc _ _ _
  one_mul ω := by ext x; exact one_mul _
  mul_one ω := by ext x; exact mul_one _
  mul_comm ω₁ ω₂ := by ext x; exact mul_comm _ _

end MonoidInst

section Group

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Weight precomposed with a continuous group automorphism `θ : G ≃ₜ* G`. -/
def compAut (ω : Weight G) (θ : G ≃ₜ* G) : Weight G :=
  ⟨fun x => ω (θ x), ω.continuous.comp θ.continuous, fun x => ω.pos (θ x)⟩

@[simp, grind =]
theorem compAut_apply (ω : Weight G) (θ : G ≃ₜ* G) (x : G) :
    ω.compAut θ x = ω (θ x) := rfl

variable [ContinuousInv G]

/-- The inverted weight `ω̌(x) = ω(x⁻¹)`. -/
def compInv (ω : Weight G) : Weight G :=
  ⟨fun x => ω x⁻¹, ω.continuous.comp continuous_inv, fun x => ω.pos x⁻¹⟩

@[simp, grind =]
theorem compInv_apply (ω : Weight G) (x : G) : ω.compInv x = ω x⁻¹ := rfl

@[simp, grind =]
theorem compInv_compInv (ω : Weight G) : ω.compInv.compInv = ω := by
  ext x; simp

/-- The symmetrized weight `(ω * ω̌)(x) = ω(x) * ω(x⁻¹)`. -/
def symmProd (ω : Weight G) : Weight G := ω * ω.compInv

@[simp, grind =]
theorem symmProd_apply (ω : Weight G) (x : G) : ω.symmProd x = ω x * ω x⁻¹ := rfl

@[simp, grind =]
theorem symmProd_compInv (ω : Weight G) : ω.symmProd.compInv = ω.symmProd := by
  ext x; simp [mul_comm]

end Group

section SubgroupInvariance

variable {G : Type*} [Group G] [TopologicalSpace G]

/-- Left `K`-invariance of a weight `ω`: `ω(k * x) = ω(x)` for all `k ∈ K`, `x ∈ G`. -/
def IsLeftInvariant (K : Subgroup G) (ω : Weight G) : Prop :=
  ∀ (x : G) (k : K), ω ((k : G) * x) = ω x

theorem isLeftInvariant_def (K : Subgroup G) (ω : Weight G) :
    IsLeftInvariant K ω = (∀ (x : G) (k : K), ω ((k : G) * x) = ω x) := rfl

@[simp, grind =]
theorem isLeftInvariant_iff {K : Subgroup G} {ω : Weight G} :
    IsLeftInvariant K ω ↔ ∀ (x : G) (k : K), ω ((k : G) * x) = ω x := Iff.rfl

/-- Right `K`-invariance of a weight `ω`: `ω(x * k) = ω(x)` for all `k ∈ K`, `x ∈ G`. -/
def IsRightInvariant (K : Subgroup G) (ω : Weight G) : Prop :=
  ∀ (x : G) (k : K), ω (x * (k : G)) = ω x

theorem isRightInvariant_def (K : Subgroup G) (ω : Weight G) :
    IsRightInvariant K ω = (∀ (x : G) (k : K), ω (x * (k : G)) = ω x) := rfl

@[simp, grind =]
theorem isRightInvariant_iff {K : Subgroup G} {ω : Weight G} :
    IsRightInvariant K ω ↔ ∀ (x : G) (k : K), ω (x * (k : G)) = ω x := Iff.rfl

/-- `K`-bi-invariance of a weight `ω`: `ω(k₁ * x * k₂) = ω(x)` for all `k₁, k₂ ∈ K`, `x ∈ G`. -/
def IsBiInvariant (K : Subgroup G) (ω : Weight G) : Prop :=
  TauCeti.IsBiInvariant K (ω : G → ℝ)

theorem isBiInvariant_def (K : Subgroup G) (ω : Weight G) :
    IsBiInvariant K ω = TauCeti.IsBiInvariant K (ω : G → ℝ) := rfl

@[simp, grind =]
theorem isBiInvariant_iff {K : Subgroup G} {ω : Weight G} :
    IsBiInvariant K ω ↔ ∀ (x : G) (k₁ k₂ : K), ω ((k₁ : G) * x * (k₂ : G)) = ω x :=
  TauCeti.isBiInvariant_iff K (f := (ω : G → ℝ))

theorem isBiInvariant_iff_left_and_right {K : Subgroup G} {ω : Weight G} :
    IsBiInvariant K ω ↔ IsLeftInvariant K ω ∧ IsRightInvariant K ω := by
  rw [isBiInvariant_iff, isLeftInvariant_iff, isRightInvariant_iff]
  constructor
  · intro h; exact ⟨fun x k => by simpa using h x k 1, fun x k => by simpa using h x 1 k⟩
  · rintro ⟨hL, hR⟩ x k₁ k₂; rw [hR _ k₂, hL _ k₁]

theorem IsBiInvariant.mul_left {K : Subgroup G} {ω : Weight G} (hω : ω.IsBiInvariant K)
    (x : G) (k : K) : ω ((k : G) * x) = ω x :=
  (isBiInvariant_iff_left_and_right.mp hω).1 x k

theorem IsBiInvariant.mul_right {K : Subgroup G} {ω : Weight G} (hω : ω.IsBiInvariant K)
    (x : G) (k : K) : ω (x * (k : G)) = ω x :=
  (isBiInvariant_iff_left_and_right.mp hω).2 x k

theorem isBiInvariant_one (K : Subgroup G) : (1 : Weight G).IsBiInvariant K :=
  isBiInvariant_iff.mpr fun _ _ _ => rfl

theorem isBiInvariant_constOne (K : Subgroup G) : (constOne G).IsBiInvariant K :=
  isBiInvariant_one K

theorem IsBiInvariant.compInv [ContinuousInv G] {K : Subgroup G} {ω : Weight G}
    (hω : ω.IsBiInvariant K) : ω.compInv.IsBiInvariant K :=
  isBiInvariant_iff.mpr fun x k₁ k₂ => by
    simp only [compInv_apply, mul_inv_rev, ← mul_assoc]
    simpa only [Subgroup.coe_inv] using isBiInvariant_iff.mp hω x⁻¹ k₂⁻¹ k₁⁻¹

theorem IsBiInvariant.mul {K : Subgroup G} {ω₁ ω₂ : Weight G}
    (h₁ : ω₁.IsBiInvariant K) (h₂ : ω₂.IsBiInvariant K) : (ω₁ * ω₂).IsBiInvariant K :=
  isBiInvariant_iff.mpr fun x k₁ k₂ => by
    simp only [mul_apply]
    rw [isBiInvariant_iff.mp h₁ x k₁ k₂, isBiInvariant_iff.mp h₂ x k₁ k₂]

theorem IsBiInvariant.symmProd [ContinuousInv G] {K : Subgroup G} {ω : Weight G}
    (hω : ω.IsBiInvariant K) : ω.symmProd.IsBiInvariant K :=
  hω.mul hω.compInv

end SubgroupInvariance

end Weight

end Weights

/-! ### 2. Weighted Operators on Functions and $C_c(G, \mathbb{C})$ -/

section PointwiseOperators

section Scale

variable {G E : Type*} [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Pointwise multiplication by `ω`: `(mulWeight ω f) x = ω x • f x`. -/
def mulWeight (ω : Weight G) (f : G → E) : G → E := fun x => ω x • f x

theorem mulWeight_def (ω : Weight G) (f : G → E) :
    mulWeight ω f = fun x => ω x • f x := rfl

@[simp, grind =]
theorem mulWeight_apply (ω : Weight G) (f : G → E) (x : G) :
    mulWeight ω f x = ω x • f x := rfl

/-- Pointwise division by `ω`: `(divWeight ω f) x = (ω x)⁻¹ • f x`. -/
noncomputable def divWeight (ω : Weight G) (f : G → E) : G → E := fun x => (ω x)⁻¹ • f x

theorem divWeight_def (ω : Weight G) (f : G → E) :
    divWeight ω f = fun x => (ω x)⁻¹ • f x := rfl

@[simp, grind =]
theorem divWeight_apply (ω : Weight G) (f : G → E) (x : G) :
    divWeight ω f x = (ω x)⁻¹ • f x := rfl

@[simp, grind =]
theorem mulWeight_divWeight (ω : Weight G) (f : G → E) :
    mulWeight ω (divWeight ω f) = f := by
  ext x; simp [mulWeight_apply, divWeight_apply, smul_smul, mul_inv_cancel₀ (ω.ne_zero x)]

@[simp, grind =]
theorem divWeight_mulWeight (ω : Weight G) (f : G → E) :
    divWeight ω (mulWeight ω f) = f := by
  ext x; simp [mulWeight_apply, divWeight_apply, smul_smul, inv_mul_cancel₀ (ω.ne_zero x)]

@[simp, grind =]
theorem mulWeight_one (f : G → E) : mulWeight (1 : Weight G) f = f := by ext x; simp

@[simp, grind =]
theorem divWeight_one (f : G → E) : divWeight (1 : Weight G) f = f := by ext x; simp

@[simp]
theorem mulWeight_zero (ω : Weight G) : mulWeight ω (0 : G → E) = 0 := by ext x; simp

@[simp]
theorem mulWeight_add (ω : Weight G) (f g : G → E) :
    mulWeight ω (f + g) = mulWeight ω f + mulWeight ω g := by ext x; simp [smul_add]

@[simp]
theorem mulWeight_neg (ω : Weight G) (f : G → E) :
    mulWeight ω (-f) = -mulWeight ω f := by ext x; simp

@[simp]
theorem mulWeight_sub (ω : Weight G) (f g : G → E) :
    mulWeight ω (f - g) = mulWeight ω f - mulWeight ω g := by ext x; simp [smul_sub]

@[simp]
theorem mulWeight_smul {𝕜 : Type*} [SMul 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (ω : Weight G) (c : 𝕜) (f : G → E) :
    mulWeight ω (c • f) = c • mulWeight ω f := by ext x; simp [smul_comm]

@[simp]
theorem divWeight_zero (ω : Weight G) : divWeight ω (0 : G → E) = 0 := by ext x; simp

@[simp]
theorem divWeight_add (ω : Weight G) (f g : G → E) :
    divWeight ω (f + g) = divWeight ω f + divWeight ω g := by ext x; simp [smul_add]

@[simp]
theorem divWeight_neg (ω : Weight G) (f : G → E) :
    divWeight ω (-f) = -divWeight ω f := by ext x; simp

@[simp]
theorem divWeight_sub (ω : Weight G) (f g : G → E) :
    divWeight ω (f - g) = divWeight ω f - divWeight ω g := by ext x; simp [smul_sub]

@[simp]
theorem divWeight_smul {𝕜 : Type*} [SMul 𝕜 E] [SMulCommClass ℝ 𝕜 E]
    (ω : Weight G) (c : 𝕜) (f : G → E) :
    divWeight ω (c • f) = c • divWeight ω f := by ext x; simp [smul_comm]

theorem continuous_mulWeight {ω : Weight G} {f : G → E} (hf : Continuous f) :
    Continuous (mulWeight ω f) := ω.continuous.smul hf

theorem continuous_divWeight {ω : Weight G} {f : G → E} (hf : Continuous f) :
    Continuous (divWeight ω f) := (ω.continuous.inv₀ ω.ne_zero).smul hf

theorem hasCompactSupport_mulWeight {ω : Weight G} {f : G → E} (hf : HasCompactSupport f) :
    HasCompactSupport (mulWeight ω f) := hf.smul_left

theorem hasCompactSupport_divWeight {ω : Weight G} {f : G → E} (hf : HasCompactSupport f) :
    HasCompactSupport (divWeight ω f) := hf.smul_left

/-- Multiplication by `ω` on compactly supported continuous functions `C_c(G, E)`. -/
def mulWeightCc (ω : Weight G) (f : C_c(G, E)) : C_c(G, E) :=
  ⟨⟨mulWeight ω f, continuous_mulWeight f.continuous⟩,
    hasCompactSupport_mulWeight f.hasCompactSupport⟩

@[simp, grind =]
theorem mulWeightCc_apply (ω : Weight G) (f : C_c(G, E)) (x : G) :
    mulWeightCc ω f x = ω x • f x := rfl

/-- Division by `ω` on compactly supported continuous functions `C_c(G, E)`. -/
noncomputable def divWeightCc (ω : Weight G) (f : C_c(G, E)) : C_c(G, E) :=
  ⟨⟨divWeight ω f, continuous_divWeight f.continuous⟩,
    hasCompactSupport_divWeight f.hasCompactSupport⟩

@[simp, grind =]
theorem divWeightCc_apply (ω : Weight G) (f : C_c(G, E)) (x : G) :
    divWeightCc ω f x = (ω x)⁻¹ • f x := rfl

/-- `mulWeightCc ω` as a `𝕜`-linear equivalence on `C_c(G, E)`. -/
noncomputable def mulWeightCcEquiv {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (ω : Weight G) : C_c(G, E) ≃ₗ[𝕜] C_c(G, E) where
  toFun := mulWeightCc ω
  invFun := divWeightCc ω
  left_inv f := by ext x; simp [smul_smul, inv_mul_cancel₀ (ω.ne_zero x)]
  right_inv f := by ext x; simp [smul_smul, mul_inv_cancel₀ (ω.ne_zero x)]
  map_add' f g := by ext x; simp [smul_add]
  map_smul' c f := by ext x; simp [smul_comm]

@[simp]
theorem mulWeightCcEquiv_apply {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (ω : Weight G) (f : C_c(G, E)) :
    mulWeightCcEquiv (𝕜 := 𝕜) ω f = mulWeightCc ω f := rfl

@[simp]
theorem mulWeightCcEquiv_symm_apply {𝕜 : Type*} [Semiring 𝕜] [Module 𝕜 E] [ContinuousConstSMul 𝕜 E]
    [SMulCommClass ℝ 𝕜 E] (ω : Weight G) (f : C_c(G, E)) :
    (mulWeightCcEquiv (𝕜 := 𝕜) ω).symm f = divWeightCc ω f := rfl

/-- Pointwise multiplication by the symmetrized weight `ω * ω̌`. -/
def mulSymmWeight [Group G] [ContinuousInv G] (ω : Weight G) (f : G → E) : G → E :=
  mulWeight ω.symmProd f

theorem mulSymmWeight_def [Group G] [ContinuousInv G] (ω : Weight G) (f : G → E) :
    mulSymmWeight ω f = mulWeight ω.symmProd f := rfl

@[simp, grind =]
theorem mulSymmWeight_apply [Group G] [ContinuousInv G] (ω : Weight G) (f : G → E) (x : G) :
    mulSymmWeight ω f x = (ω x * ω x⁻¹) • f x := rfl

end Scale

section GroupOps

variable {G E : Type*} [Group G]

/-- Unweighted left translation `(τ_s f)(x) = f(s⁻¹ * x)`. -/
def leftTranslate (s : G) (f : G → E) : G → E := fun x => f (s⁻¹ * x)

theorem leftTranslate_def (s : G) (f : G → E) :
    leftTranslate s f = fun x => f (s⁻¹ * x) := rfl

@[simp, grind =]
theorem leftTranslate_apply (s : G) (f : G → E) (x : G) :
    leftTranslate s f x = f (s⁻¹ * x) := rfl

@[simp]
theorem leftTranslate_one (f : G → E) : leftTranslate (1 : G) f = f := by ext x; simp

theorem leftTranslate_mul (s t : G) (f : G → E) :
    leftTranslate (s * t) f = leftTranslate s (leftTranslate t f) := by ext x; simp [mul_assoc]

/-- Weighted left translation `(Γ_ω^s f)(x) = (ω(s⁻¹ * x) / ω(x)) • f(s⁻¹ * x)`. -/
noncomputable def weightedTranslateFun [TopologicalSpace G] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (ω : Weight G) (s : G) (f : G → E) : G → E :=
  divWeight ω (leftTranslate s (mulWeight ω f))

theorem weightedTranslateFun_def [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : Weight G) (s : G) (f : G → E) :
    weightedTranslateFun ω s f = divWeight ω (leftTranslate s (mulWeight ω f)) := rfl

@[simp, grind =]
theorem weightedTranslateFun_apply [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : Weight G) (s : G) (f : G → E) (x : G) :
    weightedTranslateFun ω s f x = (ω (s⁻¹ * x) / ω x) • f (s⁻¹ * x) := by
  simp only [weightedTranslateFun_def, divWeight_apply, leftTranslate_apply, mulWeight_apply,
    smul_smul, div_eq_inv_mul]

@[simp, grind =]
theorem mulWeight_weightedTranslateFun [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (ω : Weight G) (s : G) (f : G → E) :
    mulWeight ω (weightedTranslateFun ω s f) = leftTranslate s (mulWeight ω f) := by
  rw [weightedTranslateFun_def, mulWeight_divWeight]

@[simp, grind =]
theorem weightedTranslateFun_constOne [TopologicalSpace G] [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : G) (f : G → E) :
    weightedTranslateFun (1 : Weight G) s f = leftTranslate s f := by ext x; simp

/-- Precomposition by a group automorphism `θ : G ≃* G`: `f^θ(x) = f(θ x)`. -/
def compAut (θ : G ≃* G) (f : G → E) : G → E := fun x => f (θ x)

theorem compAut_def (θ : G ≃* G) (f : G → E) : compAut θ f = fun x => f (θ x) := rfl

@[simp, grind =]
theorem compAut_apply (θ : G ≃* G) (f : G → E) (x : G) : compAut θ f x = f (θ x) := rfl

/-- Compactly supported precomposition `f^θ` for a continuous automorphism `θ : G ≃ₜ* G`. -/
def compAutCc [TopologicalSpace G] [TopologicalSpace E] [Zero E]
    (θ : G ≃ₜ* G) (f : C_c(G, E)) : C_c(G, E) :=
  ⟨⟨compAut θ.toMulEquiv f, f.continuous.comp θ.continuous⟩,
    f.hasCompactSupport.comp_homeomorph θ.toHomeomorph⟩

@[simp, grind =]
theorem compAutCc_apply [TopologicalSpace G] [TopologicalSpace E] [Zero E]
    (θ : G ≃ₜ* G) (f : C_c(G, E)) (x : G) :
    compAutCc θ f x = f (θ x) := rfl

/-- Precomposition by group inversion: `f̌(x) = f(x⁻¹)`. -/
def compInv (f : G → E) : G → E := fun x => f x⁻¹

theorem compInv_def (f : G → E) : compInv f = fun x => f x⁻¹ := rfl

@[simp, grind =]
theorem compInv_apply (f : G → E) (x : G) : compInv f x = f x⁻¹ := rfl

@[simp, grind =]
theorem compInv_compInv (f : G → E) : compInv (compInv f) = f := by ext x; simp

theorem continuous_compInv [TopologicalSpace G] [ContinuousInv G] [TopologicalSpace E]
    {f : G → E} (hf : Continuous f) : Continuous (compInv f) := hf.comp continuous_inv

theorem hasCompactSupport_compInv [TopologicalSpace G] [ContinuousInv G] [Zero E]
    {f : G → E} (hf : HasCompactSupport f) : HasCompactSupport (compInv f) :=
  hf.comp_homeomorph (Homeomorph.inv G)

/-- Compactly supported inversion precomposition `f̌` on `C_c(G, E)`. -/
def compInvCc [TopologicalSpace G] [ContinuousInv G] [TopologicalSpace E] [Zero E]
    (f : C_c(G, E)) : C_c(G, E) :=
  ⟨⟨compInv f, continuous_compInv f.continuous⟩,
    hasCompactSupport_compInv f.hasCompactSupport⟩

@[simp, grind =]
theorem compInvCc_apply [TopologicalSpace G] [ContinuousInv G] [TopologicalSpace E] [Zero E]
    (f : C_c(G, E)) (x : G) : compInvCc f x = f x⁻¹ := rfl

end GroupOps

section Convolution

variable {G : Type*} [Group G] [TopologicalSpace G] [MeasurableSpace G]

/-- Weighted convolution `(f ∗_ω g)(x) = (ω x)⁻¹ ∫ f(y) g(y⁻¹ x) ω(y) ω(y⁻¹ x) dμ(y)`. -/
noncomputable def weightedConvFun (μ : Measure G) (ω : Weight G) (f g : G → ℂ) : G → ℂ :=
  divWeight ω (fun x => ∫ y, (mulWeight ω f y) * (mulWeight ω g (y⁻¹ * x)) ∂μ)

theorem weightedConvFun_def (μ : Measure G) (ω : Weight G) (f g : G → ℂ) :
    weightedConvFun μ ω f g =
      divWeight ω (fun x => ∫ y, (mulWeight ω f y) * (mulWeight ω g (y⁻¹ * x)) ∂μ) := rfl

@[simp, grind =]
theorem weightedConvFun_apply (μ : Measure G) (ω : Weight G) (f g : G → ℂ) (x : G) :
    weightedConvFun μ ω f g x =
      (ω x)⁻¹ * ∫ y, f y * g (y⁻¹ * x) * (ω y * ω (y⁻¹ * x)) ∂μ := by
  simp only [weightedConvFun_def, divWeight_apply, mulWeight_apply, Complex.real_smul]
  congr 2; ext y; ring

theorem mulWeight_weightedConvFun (μ : Measure G) (ω : Weight G) (f g : G → ℂ) (x : G) :
    mulWeight ω (weightedConvFun μ ω f g) x =
      ∫ y, (mulWeight ω f y) * (mulWeight ω g (y⁻¹ * x)) ∂μ := by
  rw [weightedConvFun_def, mulWeight_divWeight]

theorem weightedConvFun_one (μ : Measure G) (f g : G → ℂ) (x : G) :
    weightedConvFun μ (1 : Weight G) f g x = ∫ y, f y * g (y⁻¹ * x) ∂μ := by
  simp [weightedConvFun_apply]

variable [IsTopologicalGroup G] [OpensMeasurableSpace G]

/-- Weighted convolution on compactly supported continuous functions `C_c(G, ℂ)`. -/
noncomputable def weightedConvCc (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (ω : Weight G) (f g : C_c(G, ℂ)) : C_c(G, ℂ) :=
  divWeightCc ω (MeasureTheory.haarConv μ (mulWeightCc ω f) (mulWeightCc ω g))

@[simp, grind =]
theorem mulWeightCc_weightedConvCc (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (ω : Weight G) (f g : C_c(G, ℂ)) :
    mulWeightCc ω (weightedConvCc μ ω f g) =
      MeasureTheory.haarConv μ (mulWeightCc ω f) (mulWeightCc ω g) := by
  ext x
  simp only [mulWeightCc_apply, weightedConvCc, divWeightCc_apply, Complex.real_smul]
  rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (ω.ne_zero x), Complex.ofReal_one, one_mul]

theorem weightedConvCc_apply (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    (ω : Weight G) (f g : C_c(G, ℂ)) (x : G) :
    weightedConvCc μ ω f g x = weightedConvFun μ ω f g x := by
  simp only [weightedConvCc, divWeightCc_apply, MeasureTheory.haarConv_apply, mulWeightCc_apply,
    weightedConvFun_def, divWeight_apply, mulWeight_apply]

theorem weightedConvCc_one (μ : Measure G) [IsFiniteMeasureOnCompacts μ] (f g : C_c(G, ℂ)) :
    weightedConvCc μ (1 : Weight G) f g = MeasureTheory.haarConv μ f g := by
  ext x; simp [weightedConvCc_apply, MeasureTheory.haarConv_apply]

theorem weightedConvCc_assoc (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [MeasurableMul G] [μ.IsMulLeftInvariant] (ω : Weight G) (f g h : C_c(G, ℂ)) :
    weightedConvCc μ ω (weightedConvCc μ ω f g) h =
      weightedConvCc μ ω f (weightedConvCc μ ω g h) := by
  apply (mulWeightCcEquiv (𝕜 := ℂ) ω).injective
  simp only [mulWeightCcEquiv_apply, mulWeightCc_weightedConvCc]
  exact MeasureTheory.haarConv_assoc μ _ _ _

theorem isBiInvariant_weightedConvCc (μ : Measure G) [IsFiniteMeasureOnCompacts μ]
    [MeasurableMul G] [μ.IsMulLeftInvariant] {K : Subgroup G} {ω : Weight G}
    (hω : ω.IsBiInvariant K) {f g : C_c(G, ℂ)} (hf : IsBiInvariant K f)
    (hg : IsBiInvariant K g) :
    IsBiInvariant K (weightedConvCc μ ω f g) := by
  rw [isBiInvariant_iff]
  intro x k₁ k₂
  rw [weightedConvCc_apply, weightedConvFun_apply, weightedConvCc_apply, weightedConvFun_apply]
  have h1 : (ω ((k₁ : G) * x * (k₂ : G)))⁻¹ = (ω x)⁻¹ := by
    rw [Weight.isBiInvariant_iff.mp hω x k₁ k₂]
  rw [h1]; congr 1
  rw [← integral_mul_left_eq_self _ (k₁ : G)]
  refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
  dsimp only
  rw [show ((k₁ : G) * y)⁻¹ * ((k₁ : G) * x * (k₂ : G)) = y⁻¹ * x * (k₂ : G) by group,
    hf.mul_left y k₁, hg.mul_right (y⁻¹ * x) k₂, hω.mul_left y k₁, hω.mul_right (y⁻¹ * x) k₂]

end Convolution

end PointwiseOperators

end Papers.arxiv_2406_03613
