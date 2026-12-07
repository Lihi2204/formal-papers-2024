module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pham Viet Hai, Waleed Noor, Osmar Reis
   Severiano, "Cyclicity of composition operators on the Paley-Wiener spaces", arXiv:2411.01339,
   https://arxiv.org/abs/2411.01339v4, DOI: https://doi.org/10.5802/crmath.765. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2411_01339.AdjointFormula

import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Complex.BorelCaratheodory
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# Boundedness and Affine Symbol Characterization for Composition Operators

This module formalizes the characterization of symbols $\phi : \mathbb{C} \to \mathbb{C}$ inducing
bounded (or set-preserving) composition operators $C_\phi f = f \circ \phi$ on the Paley–Wiener
spaces $B^2_\sigma$ (`MeasureTheory.PaleyWienerSpace`) for $\sigma > 0$, together with the
refutation of the adjoint formula from Chacón–Chacón–Giménez (2007, p. 2209), proved under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2411_01339.HasBoundedCompOp`, `Papers.arxiv_2411_01339.PreservesPaleyWiener`,
  `Papers.arxiv_2411_01339.preservesPaleyWiener_iff_hasBoundedCompOp`: bounded and algebraic
  composition-operator predicates on `PaleyWienerSpace σ` and automatic continuity ($0 \le \sigma$).
- `Papers.arxiv_2411_01339.affineSymbol_unique`,
  `Papers.arxiv_2411_01339.hasBoundedCompOp_iff_exists_affineSymbol`,
  `Papers.arxiv_2411_01339.preservesPaleyWiener_iff_exists_affineSymbol`: for $\sigma > 0$, an
  arbitrary map $\phi : \mathbb{C} \to \mathbb{C}$ induces a bounded (or set-preserving) composition
  operator on $B^2_\sigma$ iff $\phi(z) = a z + b$ with $a \in \mathbb{R}$, $0 < |a| \le 1$, and
  $b \in \mathbb{C}$.
- `Papers.arxiv_2411_01339.expGrowthType_reproducingKernel`,
  `Papers.arxiv_2411_01339.chacon_erroneous_adjoint_expGrowthType`,
  `Papers.arxiv_2411_01339.chacon_erroneous_adjoint_not_hasExponentialTypeLE`,
  `Papers.arxiv_2411_01339.chacon_erroneous_adjoint_ne_adjoint`,
  `Papers.arxiv_2411_01339.chacon_erroneous_adjoint_ne_adjoint_pi`: exact exponential type of
  $k_w$ and refutation of $z \mapsto a^{-1} f((z - \overline{b}) / a)$ for $0 < a < 1$.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2411.01339v4`), Section 1,
Section 2.2, and Section 2.3:
- Equations `\eqref{b1}` (`main.tex:132–138`) and `\eqref{symbol}` (`main.tex:246–251`):
  `HasBoundedCompOp`, `PreservesPaleyWiener`, `preservesPaleyWiener_iff_hasBoundedCompOp`,
  `affineSymbol_unique`, `hasBoundedCompOp_iff_exists_affineSymbol`,
  `preservesPaleyWiener_iff_exists_affineSymbol`.
- Refutation of the Chacón–Chacón–Giménez adjoint formula (`main.tex:302–306`):
  `expGrowthType_reproducingKernel`, `chacon_erroneous_adjoint_expGrowthType`,
  `chacon_erroneous_adjoint_not_hasExponentialTypeLE`, `chacon_erroneous_adjoint_ne_adjoint`,
  `chacon_erroneous_adjoint_ne_adjoint_pi`.

## Formalization Notes

None in the results of `arXiv:2411.01339v4` formalized in this module (the refutation in
`main.tex:302–306` addresses a claim in Chacón–Chacón–Giménez, 2007, p. 2209, and is formalized
directly in Section 3 below).
-/

public section
noncomputable section

namespace Papers.arxiv_2411_01339

open Bornology ContinuousLinearMap Filter MeasureTheory Metric Real Set
open scoped ContinuousLinearMap ENNReal InnerProductSpace Topology

/-! ### 1. Composition-Operator Predicates and Closed-Graph Automatic Continuity -/

/-- A map $\phi : \mathbb{C} \to \mathbb{C}$ induces a bounded composition operator on
`PaleyWienerSpace σ` if there exists a continuous linear operator $T : B^2_\sigma \to B^2_\sigma$
satisfying $(T f)(z) = f(\phi(z))$ for all $f \in B^2_\sigma$ and $z \in \mathbb{C}$. -/
def HasBoundedCompOp (σ : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∃ T : PaleyWienerSpace σ →L[ℂ] PaleyWienerSpace σ,
    ∀ (f : PaleyWienerSpace σ) (z : ℂ), T f z = f (φ z)

theorem hasBoundedCompOp_def (σ : ℝ) (φ : ℂ → ℂ) :
    HasBoundedCompOp σ φ =
      (∃ T : PaleyWienerSpace σ →L[ℂ] PaleyWienerSpace σ,
        ∀ (f : PaleyWienerSpace σ) (z : ℂ), T f z = f (φ z)) := by
  unfold HasBoundedCompOp; rfl

@[simp, grind =]
theorem hasBoundedCompOp_iff {σ : ℝ} {φ : ℂ → ℂ} :
    HasBoundedCompOp σ φ ↔
      ∃ T : PaleyWienerSpace σ →L[ℂ] PaleyWienerSpace σ,
        ∀ (f : PaleyWienerSpace σ) (z : ℂ), T f z = f (φ z) := by
  unfold HasBoundedCompOp; rfl

/-- A map $\phi : \mathbb{C} \to \mathbb{C}$ algebraically preserves `PaleyWienerSpace σ` under
right composition if for every $f \in B^2_\sigma$ there exists $g \in B^2_\sigma$ satisfying
$g(z) = f(\phi(z))$ for all $z \in \mathbb{C}$. -/
def PreservesPaleyWiener (σ : ℝ) (φ : ℂ → ℂ) : Prop :=
  ∀ f : PaleyWienerSpace σ, ∃ g : PaleyWienerSpace σ, ∀ z : ℂ, g z = f (φ z)

theorem preservesPaleyWiener_def (σ : ℝ) (φ : ℂ → ℂ) :
    PreservesPaleyWiener σ φ =
      (∀ f : PaleyWienerSpace σ, ∃ g : PaleyWienerSpace σ, ∀ z : ℂ, g z = f (φ z)) := by
  unfold PreservesPaleyWiener; rfl

@[simp, grind =]
theorem preservesPaleyWiener_iff {σ : ℝ} {φ : ℂ → ℂ} :
    PreservesPaleyWiener σ φ ↔
      ∀ f : PaleyWienerSpace σ, ∃ g : PaleyWienerSpace σ, ∀ z : ℂ, g z = f (φ z) := by
  unfold PreservesPaleyWiener; rfl

private lemma continuous_eval_paleyWienerSpace {σ : ℝ} (hσ : 0 ≤ σ) (w : ℂ) :
    Continuous (fun f : PaleyWienerSpace σ ↦ f w) := by
  have heq : (fun f : PaleyWienerSpace σ ↦ f w) =
      fun f : PaleyWienerSpace σ ↦ ⟪PaleyWienerSpace.reproducingKernel hσ w, f⟫_ℂ :=
    funext fun f ↦ (PaleyWienerSpace.inner_reproducingKernel_left hσ w f).symm
  exact heq ▸ continuous_const.inner continuous_id

/-- **Closed-Graph Automatic Continuity**: for $0 \le \sigma$, a map $\phi : \mathbb{C} \to
\mathbb{C}$ algebraically preserves `PaleyWienerSpace σ` under right composition if and only if it
induces a bounded linear composition operator on `PaleyWienerSpace σ`. -/
theorem preservesPaleyWiener_iff_hasBoundedCompOp {σ : ℝ} (hσ : 0 ≤ σ) {φ : ℂ → ℂ} :
    PreservesPaleyWiener σ φ ↔ HasBoundedCompOp σ φ := by
  refine ⟨fun h ↦ ?_, fun ⟨T, hT⟩ f ↦ ⟨T f, hT f⟩⟩
  let L : PaleyWienerSpace σ →ₗ[ℂ] PaleyWienerSpace σ :=
    { toFun := fun f ↦ (h f).choose
      map_add' := fun f₁ f₂ ↦ PaleyWienerSpace.ext fun z ↦ by
        rw [(h (f₁ + f₂)).choose_spec z, PaleyWienerSpace.add_apply, PaleyWienerSpace.add_apply,
          (h f₁).choose_spec z, (h f₂).choose_spec z]
      map_smul' := fun c f ↦ PaleyWienerSpace.ext fun z ↦ by
        rw [RingHom.id_apply, (h (c • f)).choose_spec z, PaleyWienerSpace.smul_apply,
          PaleyWienerSpace.smul_apply, (h f).choose_spec z] }
  have hL : ∀ (f : PaleyWienerSpace σ) (z : ℂ), L f z = f (φ z) := fun f ↦ (h f).choose_spec
  have hgraph : (L.graph : Set (PaleyWienerSpace σ × PaleyWienerSpace σ)) =
      ⋂ z : ℂ, {p : PaleyWienerSpace σ × PaleyWienerSpace σ | p.2 z = p.1 (φ z)} := by
    ext p
    rw [SetLike.mem_coe, LinearMap.mem_graph_iff, PaleyWienerSpace.ext_iff, mem_iInter]
    exact forall_congr' fun z ↦ by rw [mem_ofPred_eq, hL]
  have hclosed : IsClosed (L.graph : Set (PaleyWienerSpace σ × PaleyWienerSpace σ)) := by
    rw [hgraph]
    exact isClosed_iInter fun z ↦ isClosed_eq
      ((continuous_eval_paleyWienerSpace hσ z).comp continuous_snd)
      ((continuous_eval_paleyWienerSpace hσ (φ z)).comp continuous_fst)
  exact ⟨⟨L, L.continuous_of_isClosed_graph hclosed⟩, hL⟩

/-! ### 2. Full Affine Symbol Characterization of Bounded Composition Operators -/

/-- An affine symbol $\phi(z) = a z + b$ ($a \in \mathbb{R}$, $b \in \mathbb{C}$) uniquely
determines both its real dilation $a$ and its complex translation $b$. -/
theorem affineSymbol_unique {a₁ a₂ : ℝ} {b₁ b₂ : ℂ} :
    (∀ z : ℂ, affineSymbol a₁ b₁ z = affineSymbol a₂ b₂ z) ↔ a₁ = a₂ ∧ b₁ = b₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨rfl, rfl⟩ _ ↦ rfl⟩
  have hb : b₁ = b₂ := by simpa [affineSymbol_apply] using h 0
  have h1 := h 1
  simp only [affineSymbol_apply, mul_one, hb] at h1
  exact ⟨Complex.ofReal_injective (add_right_cancel h1), hb⟩

/-- Every affine symbol $\phi(z) = a z + b$ with $a \ne 0$ and $|a| \le 1$ induces a bounded
composition operator on `PaleyWienerSpace σ` ($0 \le \sigma$). -/
theorem hasBoundedCompOp_affineSymbol {σ : ℝ} (hσ : 0 ≤ σ) {a : ℝ} (ha0 : a ≠ 0)
    (ha1 : |a| ≤ 1) (b : ℂ) :
    HasBoundedCompOp σ (affineSymbol a b) :=
  ⟨compOp hσ ha0 ha1 b, compOp_apply hσ ha0 ha1 b⟩

private lemma norm_sin_le_exp_abs_im (w : ℂ) : ‖Complex.sin w‖ ≤ Real.exp |w.im| := by
  rw [Complex.sin, norm_div, norm_mul, Complex.norm_I, mul_one, RCLike.norm_ofNat]
  have h1 : ‖Complex.exp (-w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp, show (-w * Complex.I).re = w.im by simp [Complex.mul_re]]
    exact Real.exp_le_exp.mpr (le_abs_self w.im)
  have h2 : ‖Complex.exp (w * Complex.I)‖ ≤ Real.exp |w.im| := by
    rw [Complex.norm_exp, show (w * Complex.I).re = -w.im by simp [Complex.mul_re]]
    exact Real.exp_le_exp.mpr (neg_le_abs w.im)
  linarith [norm_sub_le (Complex.exp (-w * Complex.I)) (Complex.exp (w * Complex.I))]

private lemma differentiable_of_hasBoundedCompOp {σ : ℝ} (hσ : 0 < σ) {φ : ℂ → ℂ}
    (T : PaleyWienerSpace σ →L[ℂ] PaleyWienerSpace σ)
    (hT : ∀ (f : PaleyWienerSpace σ) (z : ℂ), T f z = f (φ z)) :
    Differentiable ℂ φ := fun z₀ ↦ by
  let ζ : ℂ := φ z₀
  have hσ2 : 0 ≤ σ / 2 := by positivity
  let u : PaleyWienerSpace (σ / 2) := PaleyWienerSpace.reproducingKernel hσ2 (star ζ)
  obtain ⟨Cu, hCu⟩ := Complex.exists_norm_le_exp_mul_abs_im_of_memLp hσ2 u.differentiable
    u.hasExponentialTypeLE u.memLp
  let Mu : ℝ := max Cu 0
  have hu_real : ∀ x : ℝ, ‖u x‖ ≤ Mu := fun x ↦ (hCu x).trans (by simp [Mu])
  have hg_type : Complex.HasExponentialTypeLE σ (fun z : ℂ ↦ u z * u z) := by
    simpa [add_halves] using u.hasExponentialTypeLE.mul u.hasExponentialTypeLE
  have hg_l2 : MemLp (fun x : ℝ ↦ u x * u x) 2 volume :=
    (u.memLp.norm.const_mul Mu).mono'
      (((u.continuous.comp Complex.continuous_ofReal).mul
        (u.continuous.comp Complex.continuous_ofReal)).aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hu_real x) (norm_nonneg _))
  let g : PaleyWienerSpace σ :=
    ⟨fun z ↦ u z * u z, u.differentiable.mul u.differentiable, hg_type, hg_l2⟩
  have hgζ : g ζ ≠ 0 := by
    change u ζ * u ζ ≠ 0
    have huζ : u ζ = (((σ / 2) / Real.pi : ℝ) : ℂ) := by
      simp [u, PaleyWienerSpace.reproducingKernel_apply]
    rw [huζ]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by positivity))
      (Complex.ofReal_ne_zero.mpr (by positivity))
  let v : ℂ → ℂ := fun z ↦ (Real.pi : ℂ)⁻¹ * Complex.sin (((σ / 2 : ℝ) : ℂ) * (z - ζ))
  have hv_eq : ∀ z : ℂ, v z = (z - ζ) * u z := fun z ↦ by
    by_cases hz : z = ζ
    · subst hz; simp [v]
    · have hu_ne := PaleyWienerSpace.reproducingKernel_apply_of_ne hσ2
        (show z ≠ star (star ζ) by simpa using hz)
      rw [star_star] at hu_ne
      dsimp only [u, v]; rw [hu_ne]
      field_simp [sub_ne_zero.mpr hz, Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
  have hv_diff : Differentiable ℂ v := by dsimp only [v]; fun_prop
  have hv_im : ∀ z : ℂ, ‖v z‖ ≤ Real.pi⁻¹ * Real.exp ((σ / 2) * |(z - ζ).im|) := fun z ↦ by
    dsimp only [v]
    rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le]
    refine mul_le_mul_of_nonneg_left ((norm_sin_le_exp_abs_im _).trans_eq ?_) (by positivity)
    congr 1
    have him : (((σ / 2 : ℝ) : ℂ) * (z - ζ)).im = (σ / 2) * (z - ζ).im := by simp [Complex.mul_im]
    rw [him, abs_mul, abs_of_nonneg hσ2]
  have hv_type : Complex.HasExponentialTypeLE (σ / 2) v := by
    refine Complex.HasExponentialTypeLE.of_norm_le_exp
      (A := Real.pi⁻¹ * Real.exp ((σ / 2) * ‖ζ‖)) fun z ↦ (hv_im z).trans ?_
    rw [mul_assoc, ← Real.exp_add]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have htri : |(z - ζ).im| ≤ ‖z‖ + ‖ζ‖ := (Complex.abs_im_le_norm _).trans (norm_sub_le z ζ)
    nlinarith
  have hh_type : Complex.HasExponentialTypeLE σ (fun z : ℂ ↦ v z * u z) := by
    simpa [add_halves] using hv_type.mul u.hasExponentialTypeLE
  have hh_l2 : MemLp (fun x : ℝ ↦ v x * u x) 2 volume :=
    (u.memLp.norm.const_mul (Real.pi⁻¹ * Real.exp ((σ / 2) * |ζ.im|))).mono'
      (((hv_diff.continuous.comp Complex.continuous_ofReal).mul
        (u.continuous.comp Complex.continuous_ofReal)).aestronglyMeasurable)
      (.of_forall fun x ↦ by
        rw [norm_mul]
        exact mul_le_mul_of_nonneg_right (by simpa using hv_im x) (norm_nonneg _))
  let h : PaleyWienerSpace σ := ⟨fun z ↦ v z * u z, hv_diff.mul u.differentiable, hh_type, hh_l2⟩
  have hh_eq : ∀ z : ℂ, h z = (z - ζ) * g z := fun z ↦ by
    change v z * u z = (z - ζ) * (u z * u z); rw [hv_eq z, mul_assoc]
  let G : PaleyWienerSpace σ := T g
  let H : PaleyWienerSpace σ := T h
  have hGz₀ : G z₀ ≠ 0 := by simpa [G, hT, ζ] using hgζ
  refine ((differentiableAt_const ζ).add
      ((H.differentiable z₀).div (G.differentiable z₀) hGz₀)).congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_ne_fun G.continuous continuous_const).mem_nhds hGz₀] with z hz
  have hHz : H z = (φ z - ζ) * G z := by dsimp only [H, G]; rw [hT, hT, hh_eq]
  change φ z = ζ + H z / G z
  rw [hHz, mul_div_cancel_right₀ _ hz, add_sub_cancel]

private lemma norm_reproducingKernel_sq_eq {σ : ℝ} (hσ : 0 ≤ σ) (w : ℂ) :
    ‖PaleyWienerSpace.reproducingKernel hσ w‖ ^ 2 =
      (2 * Real.pi)⁻¹ * ∫ t in Icc (-σ) σ, Real.exp (-2 * w.im * t) := by
  let F := PaleyWienerSpace.paleyWienerFourier hσ (PaleyWienerSpace.reproducingKernel hσ w)
  have hlp : ‖F‖ ^ 2 = ∫ t in Icc (-σ) σ, ‖F t‖ ^ 2 := by
    rw [(inner_self_eq_norm_sq (𝕜 := ℂ) F).symm, L2.inner_def,
      ← integral_re (L2.integrable_inner F F)]
    exact integral_congr_ae (.of_forall fun t ↦ inner_self_eq_norm_sq (𝕜 := ℂ) (F t))
  rw [← (PaleyWienerSpace.paleyWienerFourier hσ).norm_map, hlp, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [PaleyWienerSpace.coeFn_paleyWienerFourier_reproducingKernel hσ w] with t ht
  dsimp only [F]
  rw [ht, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, inv_pow, Real.sq_sqrt (by positivity), Complex.norm_exp, ← Real.exp_nat_mul]
  congr 2
  have hre : (-Complex.I * star w * (t : ℂ)).re = -(w.im * t) := by
    simp [Complex.mul_re, Complex.mul_im]
  rw [hre]; push_cast; ring

private lemma norm_reproducingKernel_sq_le {σ : ℝ} (hσ : 0 ≤ σ) (w : ℂ) :
    ‖PaleyWienerSpace.reproducingKernel hσ w‖ ^ 2 ≤
      (σ / Real.pi) * Real.exp (2 * σ * |w.im|) := by
  rw [norm_reproducingKernel_sq_eq hσ w]
  have hconst : (∫ _ in Icc (-σ) σ, Real.exp (2 * σ * |w.im|)) =
      (2 * σ) * Real.exp (2 * σ * |w.im|) := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), sub_neg_eq_add, ← two_mul,
      smul_eq_mul]
  have hint : (∫ t in Icc (-σ) σ, Real.exp (-2 * w.im * t)) ≤
      (2 * σ) * Real.exp (2 * σ * |w.im|) := by
    rw [← hconst]
    refine integral_mono_ae (Continuous.integrableOn_Icc (by fun_prop))
      (integrableOn_const isCompact_Icc.measure_lt_top.ne) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    refine Real.exp_le_exp.mpr ((le_abs_self _).trans ?_)
    rw [abs_mul, abs_mul, abs_neg, abs_of_pos zero_lt_two]
    exact (mul_le_mul_of_nonneg_left (abs_le.mpr ht) (by positivity)).trans_eq (by ring)
  exact (mul_le_mul_of_nonneg_left hint (by positivity)).trans_eq (by field_simp [Real.pi_ne_zero])

private lemma norm_reproducingKernel_sq_ge {σ ε : ℝ} (hε0 : 0 < ε) (hεσ : ε ≤ σ) (w : ℂ) :
    (ε / (2 * Real.pi)) * Real.exp (2 * (σ - ε) * |w.im|) ≤
      ‖PaleyWienerSpace.reproducingKernel (hε0.le.trans hεσ) w‖ ^ 2 := by
  have hσ : 0 ≤ σ := hε0.le.trans hεσ
  rw [norm_reproducingKernel_sq_eq hσ w]
  suffices hsub : ε * Real.exp (2 * (σ - ε) * |w.im|) ≤
      ∫ t in Icc (-σ) σ, Real.exp (-2 * w.im * t) by
    exact (by field_simp [Real.pi_ne_zero] :
      (ε / (2 * Real.pi)) * Real.exp (2 * (σ - ε) * |w.im|) =
        (2 * Real.pi)⁻¹ * (ε * Real.exp (2 * (σ - ε) * |w.im|))).trans_le
      (mul_le_mul_of_nonneg_left hsub (by positivity))
  have hint_full : IntegrableOn (fun t : ℝ ↦ Real.exp (-2 * w.im * t)) (Icc (-σ) σ) volume :=
    Continuous.integrableOn_Icc (by fun_prop)
  rcases le_total w.im 0 with hw | hw
  · have hsub_Icc : Icc (σ - ε) σ ⊆ Icc (-σ) σ := fun t ht ↦ ⟨by linarith [ht.1], ht.2⟩
    have hconst : (∫ _ in Icc (σ - ε) σ, Real.exp (2 * (σ - ε) * |w.im|)) =
        ε * Real.exp (2 * (σ - ε) * |w.im|) := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), sub_sub_cancel, smul_eq_mul]
    rw [← hconst]
    exact (setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      (hint_full.mono_set hsub_Icc) measurableSet_Icc fun t ht ↦ by
        rw [abs_of_nonpos hw]; exact Real.exp_le_exp.mpr (by nlinarith [ht.1])).trans
      (setIntegral_mono_set hint_full (.of_forall fun _ ↦ Real.exp_nonneg _)
        (Eventually.of_forall hsub_Icc))
  · have hsub_Icc : Icc (-σ) (-σ + ε) ⊆ Icc (-σ) σ := fun t ht ↦ ⟨ht.1, by linarith [ht.2]⟩
    have hconst : (∫ _ in Icc (-σ) (-σ + ε), Real.exp (2 * (σ - ε) * |w.im|)) =
        ε * Real.exp (2 * (σ - ε) * |w.im|) := by
      rw [setIntegral_const, Real.volume_real_Icc_of_le (by linarith), add_sub_cancel_left,
        smul_eq_mul]
    rw [← hconst]
    exact (setIntegral_mono_on (integrableOn_const isCompact_Icc.measure_lt_top.ne)
      (hint_full.mono_set hsub_Icc) measurableSet_Icc fun t ht ↦ by
        rw [abs_of_nonneg hw]; exact Real.exp_le_exp.mpr (by nlinarith [ht.2])).trans
      (setIntegral_mono_set hint_full (.of_forall fun _ ↦ Real.exp_nonneg _)
        (Eventually.of_forall hsub_Icc))

private lemma im_mul_bound_of_hasBoundedCompOp {σ ε : ℝ} (hε0 : 0 < ε) (hεσ : ε < σ)
    {φ : ℂ → ℂ} (T : PaleyWienerSpace σ →L[ℂ] PaleyWienerSpace σ)
    (hT : ∀ (f : PaleyWienerSpace σ) (z : ℂ), T f z = f (φ z)) (z : ℂ) :
    2 * (σ - ε) * |(φ z).im| ≤
      Real.log ((‖T.adjoint‖ ^ 2 + 1) * (2 * σ / ε)) + 2 * σ * |z.im| := by
  have hσ : 0 < σ := hε0.trans hεσ
  have hadj : T.adjoint (PaleyWienerSpace.reproducingKernel hσ.le z) =
      PaleyWienerSpace.reproducingKernel hσ.le (φ z) := by
    refine ext_inner_right ℂ fun f ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left, PaleyWienerSpace.inner_reproducingKernel_left,
      hT, PaleyWienerSpace.inner_reproducingKernel_left]
  have hnorm_sq : ‖PaleyWienerSpace.reproducingKernel hσ.le (φ z)‖ ^ 2 ≤
      (‖T.adjoint‖ ^ 2 + 1) * ‖PaleyWienerSpace.reproducingKernel hσ.le z‖ ^ 2 := by
    rw [← hadj]
    have hle := pow_le_pow_left₀ (norm_nonneg _)
      (T.adjoint.le_opNorm (PaleyWienerSpace.reproducingKernel hσ.le z)) 2
    rw [mul_pow] at hle
    exact hle.trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  have hcomb : (ε / (2 * Real.pi)) * Real.exp (2 * (σ - ε) * |(φ z).im|) ≤
      (‖T.adjoint‖ ^ 2 + 1) * ((σ / Real.pi) * Real.exp (2 * σ * |z.im|)) :=
    (norm_reproducingKernel_sq_ge hε0 hεσ.le (φ z)).trans
      (hnorm_sq.trans (mul_le_mul_of_nonneg_left (norm_reproducingKernel_sq_le hσ.le z)
        (by positivity)))
  let C : ℝ := (‖T.adjoint‖ ^ 2 + 1) * (2 * σ / ε)
  have hC_pos : 0 < C := by positivity
  have hexp_le : Real.exp (2 * (σ - ε) * |(φ z).im|) ≤ C * Real.exp (2 * σ * |z.im|) := by
    have hmul := mul_le_mul_of_nonneg_left hcomb (by positivity : 0 ≤ (2 * Real.pi) / ε)
    refine (le_of_eq ?_).trans (hmul.trans (le_of_eq ?_))
    · field_simp [hε0.ne', Real.pi_ne_zero]
    · dsimp only [C]; field_simp [hε0.ne', Real.pi_ne_zero]
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rwa [Real.log_exp, Real.log_mul hC_pos.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog

private lemma exists_complex_affine_of_im_linear_bound {φ : ℂ → ℂ} (hφ : Differentiable ℂ φ)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) (him : ∀ z : ℂ, |(φ z).im| ≤ C₀ + 2 * ‖z‖) :
    ∃ A b : ℂ, ∀ z : ℂ, φ z = A * z + b := by
  let ψ : ℂ → ℂ := fun z ↦ -Complex.I * (φ z - φ 0)
  have hψ : Differentiable ℂ ψ := (hφ.sub (differentiable_const _)).const_mul _
  let K : ℝ := C₀ + |(φ 0).im| + 1
  have hK : 0 < K := by positivity
  have hlin : ∀ z : ℂ, ‖φ z - φ 0‖ ≤ 2 * K + 8 * ‖z‖ := fun z ↦ by
    by_cases hz : z = 0
    · subst hz; simp [hK.le]
    · have hr : 0 < ‖z‖ := norm_pos_iff.mpr hz
      let R : ℝ := 2 * ‖z‖
      let M : ℝ := K + 2 * R
      have hmaps : MapsTo ψ (ball 0 R) {w : ℂ | w.re ≤ M} := fun w hw ↦ by
        have hwR : ‖w‖ < R := mem_ball_zero_iff.mp hw
        change (ψ w).re ≤ M
        rw [show (ψ w).re = (φ w).im - (φ 0).im by simp [ψ, Complex.mul_re]]
        linarith [le_abs_self (φ w).im, neg_abs_le (φ 0).im, him w]
      have hbc := Complex.borelCaratheodory_zero (by positivity : 0 < M) hψ.differentiableOn hmaps
        (by positivity : 0 < R) (mem_ball_zero_iff.mpr (by linarith)) (by simp [ψ])
      rw [show ‖ψ z‖ = ‖φ z - φ 0‖ by simp [ψ]] at hbc
      refine hbc.trans_eq ?_
      dsimp only [M, R]
      rw [show 2 * ‖z‖ - ‖z‖ = ‖z‖ by ring, mul_div_cancel_right₀ _ hr.ne']
      ring
  let g : ℂ → ℂ := dslope φ 0
  have hg : Differentiable ℂ g := differentiableOn_univ.mp
    ((Complex.differentiableOn_dslope (s := univ) (c := 0) univ_mem).mpr hφ.differentiableOn)
  obtain ⟨C₁, hC₁⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hg.continuous.continuousOn
  have hbdd : IsBounded (range g) := isBounded_iff_forall_norm_le.mpr
    ⟨max C₁ (2 * K + 8), by
      rintro _ ⟨z, rfl⟩
      by_cases hz : z ∈ closedBall (0 : ℂ) 1
      · exact (hC₁ z hz).trans (le_max_left _ _)
      · have hz1 : 1 < ‖z‖ := not_le.mp (mt mem_closedBall_zero_iff.mpr hz)
        have hsmul := congr_arg norm (sub_smul_dslope φ 0 z)
        simp only [sub_zero, norm_smul] at hsmul
        have hmul : ‖z‖ * ‖g z‖ ≤ ‖z‖ * (2 * K + 8) := by rw [hsmul]; nlinarith [hlin z]
        exact (le_of_mul_le_mul_left hmul (zero_lt_one.trans hz1)).trans (le_max_right _ _)⟩
  have hconst : ∀ z : ℂ, g z = g 0 := fun z ↦ hg.apply_eq_apply_of_bounded hbdd z 0
  refine ⟨g 0, φ 0, fun z ↦ ?_⟩
  have hsmul := sub_smul_dslope φ 0 z
  change (z - 0) • g z = φ z - φ 0 at hsmul
  rw [sub_zero, hconst z, smul_eq_mul] at hsmul
  linear_combination -hsmul

/-- **Chacón–Chacón–Giménez / Ikeda–Ishikawa–Yoshihiro Affine Symbol Characterization**: for
$\sigma > 0$, an arbitrary map $\phi : \mathbb{C} \to \mathbb{C}$ induces a bounded composition
operator on `PaleyWienerSpace σ` if and only if $\phi(z) = a z + b$ for some $a \in \mathbb{R}$
with $0 < |a| \le 1$ and $b \in \mathbb{C}$. -/
theorem hasBoundedCompOp_iff_exists_affineSymbol {σ : ℝ} (hσ : 0 < σ) {φ : ℂ → ℂ} :
    HasBoundedCompOp σ φ ↔
      ∃ (a : ℝ) (b : ℂ), 0 < |a| ∧ |a| ≤ 1 ∧ ∀ z : ℂ, φ z = affineSymbol a b z := by
  refine ⟨?_, fun ⟨a, b, ha0, ha1, hφ⟩ ↦
    ⟨compOp hσ.le (abs_pos.mp ha0) ha1 b, fun f z ↦ by rw [compOp_apply, hφ z]⟩⟩
  rintro ⟨T, hT⟩
  have hφ_diff : Differentiable ℂ φ := differentiable_of_hasBoundedCompOp hσ T hT
  let L₀ : ℝ := Real.log ((‖T.adjoint‖ ^ 2 + 1) * (2 * σ / (σ / 2)))
  let C₀ : ℝ := max (L₀ / σ) 0
  have him_abs : ∀ z : ℂ, |(φ z).im| ≤ C₀ + 2 * |z.im| := fun z ↦ by
    have h1 := im_mul_bound_of_hasBoundedCompOp (half_pos hσ) (half_lt_self hσ) T hT z
    rw [show 2 * (σ - σ / 2) = σ by ring, ← le_div_iff₀' hσ] at h1
    have hdiv : |(φ z).im| ≤ L₀ / σ + 2 * |z.im| :=
      h1.trans_eq (by dsimp only [L₀]; field_simp [hσ.ne'])
    linarith [le_max_left (L₀ / σ) 0]
  obtain ⟨A, b, hAb⟩ := exists_complex_affine_of_im_linear_bound hφ_diff (le_max_right _ 0)
    fun z ↦ by linarith [him_abs z, Complex.abs_im_le_norm z]
  have hAim : A.im = 0 := by
    by_contra hne
    let x : ℝ := (C₀ + |b.im| + 1) / A.im
    have hx := him_abs (x : ℂ)
    rw [show (φ (x : ℂ)).im = A.im * x + b.im by rw [hAb (x : ℂ)]; simp [Complex.mul_im],
      Complex.ofReal_im, abs_zero, mul_zero, add_zero, mul_div_cancel₀ _ hne] at hx
    linarith [(abs_le.mp hx).2, neg_abs_le b.im]
  let a : ℝ := A.re
  have hφ_eq : ∀ z : ℂ, φ z = affineSymbol a b z := fun z ↦ by
    rw [hAb z, show A = (a : ℂ) from Complex.ext rfl hAim, affineSymbol_apply]
  have ha0 : a ≠ 0 := by
    intro ha_zero
    let k : PaleyWienerSpace σ := PaleyWienerSpace.reproducingKernel hσ.le (star b)
    have hTk : ∀ x : ℝ, (T k) x = ((σ / Real.pi : ℝ) : ℂ) := fun x ↦ by
      rw [hT k x, hφ_eq x, affineSymbol_apply, ha_zero, Complex.ofReal_zero, zero_mul, zero_add]
      simp [k, PaleyWienerSpace.reproducingKernel_apply]
    have hc_pos : 0 < (σ / Real.pi) ^ 2 := by positivity
    let R : ℝ := (‖T k‖ ^ 2 + 1) / (σ / Real.pi) ^ 2
    have hR_pos : 0 < R := by positivity
    have hconst : (fun x : ℝ ↦ ‖(T k) x‖ ^ 2) = fun _ : ℝ ↦ (σ / Real.pi) ^ 2 :=
      funext fun x ↦ by rw [hTk x, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hint_eq : (∫ x in Icc (0 : ℝ) R, ‖(T k) x‖ ^ 2) = ‖T k‖ ^ 2 + 1 := by
      rw [hconst, setIntegral_const, Real.volume_real_Icc_of_le hR_pos.le, sub_zero, smul_eq_mul]
      exact div_mul_cancel₀ _ hc_pos.ne'
    have hint_le : (∫ x in Icc (0 : ℝ) R, ‖(T k) x‖ ^ 2) ≤ ‖T k‖ ^ 2 :=
      (setIntegral_le_integral (T k).memLp.norm.integrable_sq
        (.of_forall fun _ ↦ sq_nonneg _)).trans_eq (T k).norm_sq_eq_integral.symm
    linarith
  have ha1 : |a| ≤ 1 := by
    by_contra hgt
    push Not at hgt
    have ha_pos : 0 < |a| := zero_lt_one.trans hgt
    let ε : ℝ := σ * (|a| - 1) / (2 * |a|)
    have hε0 : 0 < ε := div_pos (mul_pos hσ (sub_pos.mpr hgt)) (by positivity)
    have hεσ : ε < σ := by dsimp only [ε]; rw [div_lt_iff₀ (by positivity)]; nlinarith
    let L : ℝ := Real.log ((‖T.adjoint‖ ^ 2 + 1) * (2 * σ / ε))
    let δ : ℝ := σ * (|a| - 1)
    have hδ : 0 < δ := mul_pos hσ (sub_pos.mpr hgt)
    let B : ℝ := max (L + 2 * (σ - ε) * |b.im|) 0
    let y : ℝ := (B + 1) / δ
    have hy : 0 < y := div_pos (by positivity) hδ
    let z : ℂ := Complex.I * (y : ℂ)
    have hbound := im_mul_bound_of_hasBoundedCompOp hε0 hεσ T hT z
    have hzim : |z.im| = y := by rw [show z.im = y by simp [z], abs_of_pos hy]
    have hφim : |a| * y - |b.im| ≤ |(φ z).im| := by
      have himφ : (φ z).im = a * y + b.im := by
        rw [hφ_eq z, affineSymbol_apply]; simp [z, Complex.mul_im]
      rw [himφ]
      have htri := abs_add_le (a * y + b.im) (-b.im)
      rw [add_neg_cancel_right, abs_neg, abs_mul, abs_of_pos hy] at htri
      linarith
    have h1 : 2 * (σ - ε) * (|a| * y - |b.im|) ≤ L + 2 * σ * y :=
      (mul_le_mul_of_nonneg_left hφim (by linarith)).trans (by simpa [L, hzim] using hbound)
    have hcoeff : 2 * (σ - ε) * |a| - 2 * σ = δ := by
      dsimp only [ε, δ]; field_simp [ha_pos.ne']; ring
    have h2 : δ * y ≤ L + 2 * (σ - ε) * |b.im| := by
      calc δ * y = (2 * (σ - ε) * |a| - 2 * σ) * y := by rw [hcoeff]
        _ ≤ L + 2 * (σ - ε) * |b.im| := by linarith
    linarith [mul_div_cancel₀ (B + 1) hδ.ne', le_max_left (L + 2 * (σ - ε) * |b.im|) 0]
  exact ⟨a, b, abs_pos.mpr ha0, ha1, hφ_eq⟩

/-- Set-preservation version of the affine symbol characterization: for $\sigma > 0$, an arbitrary
map $\phi : \mathbb{C} \to \mathbb{C}$ algebraically preserves `PaleyWienerSpace σ` under right
composition if and only if $\phi(z) = a z + b$ for some $a \in \mathbb{R}$ with $0 < |a| \le 1$ and
$b \in \mathbb{C}$. -/
theorem preservesPaleyWiener_iff_exists_affineSymbol {σ : ℝ} (hσ : 0 < σ) {φ : ℂ → ℂ} :
    PreservesPaleyWiener σ φ ↔
      ∃ (a : ℝ) (b : ℂ), 0 < |a| ∧ |a| ≤ 1 ∧ ∀ z : ℂ, φ z = affineSymbol a b z :=
  (preservesPaleyWiener_iff_hasBoundedCompOp hσ.le).trans
    (hasBoundedCompOp_iff_exists_affineSymbol hσ)

/-! ### 3. Refutation of Chacón–Chacón–Giménez's Erroneous Adjoint Formula -/

private lemma expGrowthType_const_mul_comp_affine {f : ℂ → ℂ} (hf : Complex.HasExponentialType f)
    {c α : ℂ} (hc : c ≠ 0) (hα : α ≠ 0) (β : ℂ) :
    Complex.expGrowthType (fun z : ℂ ↦ c * f (α * z + β)) = ‖α‖ * Complex.expGrowthType f := by
  let τ : ℝ := Complex.expGrowthType f
  have hτ : 0 ≤ τ := Complex.expGrowthType_nonneg f
  have hf_le : Complex.HasExponentialTypeLE τ f :=
    (Complex.hasExponentialTypeLE_iff_expGrowthType_le hτ).mpr ⟨hf, le_rfl⟩
  let g : ℂ → ℂ := fun z ↦ c * f (α * z + β)
  obtain ⟨hg, hub⟩ := (Complex.hasExponentialTypeLE_iff_expGrowthType_le (by positivity)).mp
    ((hf_le.comp_affine hτ α β).smul c)
  refine le_antisymm hub ?_
  let τ' : ℝ := Complex.expGrowthType g
  have hτ' : 0 ≤ τ' := Complex.expGrowthType_nonneg g
  have hg_le' : Complex.HasExponentialTypeLE τ' g :=
    (Complex.hasExponentialTypeLE_iff_expGrowthType_le hτ').mpr ⟨hg, le_rfl⟩
  have hinv_eq : (c⁻¹ • fun w : ℂ ↦ g (α⁻¹ * w + -(α⁻¹ * β))) = f := funext fun w ↦ by
    dsimp only [Pi.smul_apply, smul_eq_mul, g]
    rw [inv_mul_cancel_left₀ hc]; congr 1; field_simp [hα]; ring
  have hf_inv : Complex.HasExponentialTypeLE (‖α⁻¹‖ * τ') f :=
    hinv_eq ▸ (hg_le'.comp_affine hτ' α⁻¹ (-(α⁻¹ * β))).smul c⁻¹
  have hlb := ((Complex.hasExponentialTypeLE_iff_expGrowthType_le (by positivity)).mp hf_inv).2
  rw [norm_inv] at hlb
  exact (le_inv_mul_iff₀ (norm_pos_iff.mpr hα)).mp hlb

/-- For $\sigma > 0$ and every $w \in \mathbb{C}$, the reproducing kernel $k_w \in B^2_\sigma$ has
exact exponential type $\sigma$. -/
theorem expGrowthType_reproducingKernel {σ : ℝ} (hσ : 0 < σ) (w : ℂ) :
    Complex.expGrowthType (PaleyWienerSpace.reproducingKernel hσ.le w) = σ := by
  let k := PaleyWienerSpace.reproducingKernel hσ.le w
  have hub : Complex.expGrowthType k ≤ σ :=
    ((Complex.hasExponentialTypeLE_iff_expGrowthType_le hσ.le).mp k.hasExponentialTypeLE).2
  refine le_antisymm hub ?_
  obtain ⟨A₀, B₀, hA₀, hB₀, hb₀⟩ :=
    Complex.hasExponentialType_iff.mp k.hasExponentialTypeLE.hasExponentialType
  rw [Complex.expGrowthType_def]
  refine le_csInf ⟨B₀, hB₀, A₀, hA₀, hb₀⟩ fun B ⟨hB_pos, A, hA_pos, hb⟩ ↦ ?_
  by_contra hlt
  push Not at hlt
  let δ : ℝ := (σ - B) / 2
  have hδ : 0 < δ := half_pos (sub_pos.mpr hlt)
  let C₁ : ℝ := 2 * Real.pi * A * Real.exp (B * ‖w‖) / δ
  have hC₁ : 0 < C₁ := by positivity
  let y : ℝ := (Real.log (C₁ + 2) + 1) / δ
  have hy : 0 < y := div_pos (by linarith [Real.log_nonneg (by linarith : (1 : ℝ) ≤ C₁ + 2)]) hδ
  let z : ℂ := star w + Complex.I * (y : ℂ)
  have hsub : z - star w = Complex.I * (y : ℂ) := add_sub_cancel_left _ _
  have hne : z ≠ star w := fun h ↦
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hy.ne')
      (by rw [← hsub, h, sub_self])
  have hsinh : (Real.exp (σ * y) - 1) / 2 ≤ Real.sinh (σ * y) := by
    rw [Real.sinh_eq]
    linarith [Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity : 0 ≤ σ * y))]
  have hsinh_nn : 0 ≤ Real.sinh (σ * y) :=
    (div_nonneg (sub_nonneg.mpr (Real.one_le_exp (by positivity))) zero_le_two).trans hsinh
  have hkz : ‖k z‖ = Real.sinh (σ * y) / (Real.pi * y) := by
    dsimp only [k]
    rw [PaleyWienerSpace.reproducingKernel_apply_of_ne hσ.le hne, hsub,
      show (σ : ℂ) * (Complex.I * (y : ℂ)) = (((σ * y : ℝ) : ℂ) * Complex.I) by push_cast; ring,
      Complex.sin_mul_I, norm_div, norm_mul, Complex.norm_I, mul_one, ← Complex.ofReal_sinh,
      Complex.norm_real, Real.norm_of_nonneg hsinh_nn, norm_mul, norm_mul, Complex.norm_I, one_mul,
      Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, Complex.norm_real,
      Real.norm_of_nonneg hy.le]
  have hz_norm : ‖z‖ ≤ ‖w‖ + y :=
    (norm_add_le _ _).trans_eq (by
      rw [norm_star, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_of_nonneg hy.le])
  have hrhs : A * Real.exp (B * ‖z‖) ≤ A * Real.exp (B * ‖w‖) * Real.exp (B * y) :=
    (mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by nlinarith : B * ‖z‖ ≤ B * (‖w‖ + y))) hA_pos.le).trans_eq
      (by rw [mul_add, Real.exp_add, ← mul_assoc])
  have hstep1 : Real.exp (σ * y) - 1 ≤
      (2 * Real.pi * A * Real.exp (B * ‖w‖)) * y * Real.exp (B * y) := by
    have h1 : (Real.exp (σ * y) - 1) / (2 * (Real.pi * y)) ≤
        A * Real.exp (B * ‖w‖) * Real.exp (B * y) := by
      rw [← div_div]
      exact (div_le_div_of_nonneg_right hsinh (by positivity)).trans ((hkz ▸ hb z).trans hrhs)
    linarith [(div_le_iff₀ (by positivity : 0 < 2 * (Real.pi * y))).mp h1]
  have hy_exp : y ≤ Real.exp (δ * y) / δ := by
    rw [le_div_iff₀' hδ]; linarith [Real.add_one_le_exp (δ * y)]
  have hstep2 : Real.exp (σ * y) ≤ (C₁ + 1) * Real.exp ((B + δ) * y) := by
    have hmul : (2 * Real.pi * A * Real.exp (B * ‖w‖)) * y * Real.exp (B * y) ≤
        C₁ * Real.exp ((B + δ) * y) :=
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hy_exp (by positivity)) (Real.exp_nonneg _)).trans_eq
        (by dsimp only [C₁]; rw [add_mul, Real.exp_add]; ring)
    linarith [Real.one_le_exp (by positivity : 0 ≤ (B + δ) * y)]
  have hexp_δ : Real.exp (δ * y) ≤ C₁ + 1 := by
    rw [show Real.exp (σ * y) = Real.exp (δ * y) * Real.exp ((B + δ) * y) by
      rw [← Real.exp_add]; congr 1; dsimp only [δ]; ring] at hstep2
    exact le_of_mul_le_mul_right hstep2 (Real.exp_pos _)
  rw [show δ * y = Real.log (C₁ + 2) + 1 from mul_div_cancel₀ _ hδ.ne',
    Real.exp_add, Real.exp_log (by positivity)] at hexp_δ
  nlinarith [Real.one_lt_exp_iff.mpr zero_lt_one]

/-- For $\sigma > 0$, $a > 0$, and $b, w \in \mathbb{C}$, the candidate function
$z \mapsto a^{-1} k_w((z - \overline{b}) / a)$ has exact exponential type $\sigma / a$. -/
theorem chacon_erroneous_adjoint_expGrowthType {σ a : ℝ} (hσ : 0 < σ) (ha0 : 0 < a)
    (b w : ℂ) :
    Complex.expGrowthType
      (fun z : ℂ ↦ ((a : ℝ) : ℂ)⁻¹ *
        PaleyWienerSpace.reproducingKernel hσ.le w ((z - star b) / (a : ℂ))) = σ / a := by
  have haC : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha0.ne'
  have hfun : (fun z : ℂ ↦ ((a : ℝ) : ℂ)⁻¹ *
        PaleyWienerSpace.reproducingKernel hσ.le w ((z - star b) / (a : ℂ))) =
      fun z : ℂ ↦ ((a : ℝ) : ℂ)⁻¹ *
        PaleyWienerSpace.reproducingKernel hσ.le w
          (((a : ℝ) : ℂ)⁻¹ * z + -(star b / (a : ℂ))) :=
    funext fun z ↦ by congr 2; ring
  rw [hfun, expGrowthType_const_mul_comp_affine
    (PaleyWienerSpace.reproducingKernel hσ.le w).hasExponentialTypeLE.hasExponentialType
    (inv_ne_zero haC) (inv_ne_zero haC), expGrowthType_reproducingKernel hσ w,
    norm_inv, Complex.norm_real, Real.norm_of_nonneg ha0.le, inv_mul_eq_div]

/-- For $\sigma > 0$ and $0 < a < 1$, the function
$z \mapsto a^{-1} k_w((z - \overline{b}) / a)$ has exponential type $\sigma / a > \sigma$ and
therefore fails `Complex.HasExponentialTypeLE σ`. -/
theorem chacon_erroneous_adjoint_not_hasExponentialTypeLE {σ a : ℝ} (hσ : 0 < σ)
    (ha0 : 0 < a) (ha1 : a < 1) (b w : ℂ) :
    ¬ Complex.HasExponentialTypeLE σ
      (fun z : ℂ ↦ ((a : ℝ) : ℂ)⁻¹ *
        PaleyWienerSpace.reproducingKernel hσ.le w ((z - star b) / (a : ℂ))) := fun h ↦ by
  have hle := ((Complex.hasExponentialTypeLE_iff_expGrowthType_le hσ.le).mp h).2
  rw [chacon_erroneous_adjoint_expGrowthType hσ ha0 b w, div_le_iff₀ ha0] at hle
  nlinarith

/-- **Refutation of Chacón–Chacón–Giménez's Adjoint Formula**: for every $\sigma > 0$,
$0 < a < 1$, and $b \in \mathbb{C}$, there exists $f \in B^2_\sigma$ (namely $k_0$) such that
$z \mapsto a^{-1} f((z - \overline{b}) / a)$ does not coincide with $(C_\phi^\dagger f)(z)$. -/
theorem chacon_erroneous_adjoint_ne_adjoint {σ a : ℝ} (hσ : 0 < σ) (ha0 : 0 < a)
    (ha1 : a < 1) (b : ℂ) :
    ∃ f : PaleyWienerSpace σ,
      (fun z : ℂ ↦ ((a : ℝ) : ℂ)⁻¹ * f ((z - star b) / (a : ℂ))) ≠
        ⇑((compOp hσ.le ha0.ne' (by rw [abs_of_pos ha0]; exact ha1.le) b).adjoint f) :=
  ⟨PaleyWienerSpace.reproducingKernel hσ.le 0, fun heq ↦
    chacon_erroneous_adjoint_not_hasExponentialTypeLE hσ ha0 ha1 b 0
      (heq ▸ ((compOp hσ.le ha0.ne' (by rw [abs_of_pos ha0]; exact ha1.le) b).adjoint
        (PaleyWienerSpace.reproducingKernel hσ.le 0)).hasExponentialTypeLE)⟩

/-- Specialization of `chacon_erroneous_adjoint_ne_adjoint` to the classical Paley–Wiener space
$B^2_\pi$. -/
theorem chacon_erroneous_adjoint_ne_adjoint_pi {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (b : ℂ) :
    ∃ f : PaleyWienerSpace Real.pi,
      (fun z : ℂ ↦ ((a : ℝ) : ℂ)⁻¹ * f ((z - star b) / (a : ℂ))) ≠
        ⇑((compOp Real.pi_pos.le ha0.ne'
          (by rw [abs_of_pos ha0]; exact ha1.le) b).adjoint f) :=
  chacon_erroneous_adjoint_ne_adjoint Real.pi_pos ha0 ha1 b

end Papers.arxiv_2411_01339
