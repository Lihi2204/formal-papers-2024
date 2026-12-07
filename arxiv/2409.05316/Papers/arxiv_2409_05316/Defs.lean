module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Yukawa, "Continuous Relaxation of
   Discontinuous Shrinkage Operator: Proximal Inclusion and Conversion", arXiv:2409.05316 (v4),
   https://arxiv.org/abs/2409.05316, DOI: https://doi.org/10.1109/OJSP.2025.3579646. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.MaximalMonotone
public import PaperLib.Optimization.VariationalAnalysis.ProximalAverage
public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.VariationalAnalysis.ProximalCalculus
import PaperLib.Analysis.Convex.ConjugateSmoothness
import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Calculus.MeanValue
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Preliminaries, Nonconvex Proximity Operators, and Weakly Convex Duality

This module formalizes the mathematical preliminaries and foundational results of
Masahiro Yukawa, *"Continuous Relaxation of Discontinuous Shrinkage Operator: Proximal Inclusion
and Conversion"*, `arXiv:2409.05316v4` (`paper_ojsp_accept.tex`, *IEEE Open Journal of Signal
Processing*, 2025), under standard Lean axioms:

- **Selections of set-valued operators** (`IsSelection`) and monotonicity preservation under graph
  inclusion.
- **Extended-real $\rho$-weak convexity** (`IsWeaklyConvexExt`), its equivalence with convexity of
  $x \mapsto g(x) + \frac{\rho}{2}\|x\|^2$ for finite potentials, and its characterization via
  $\Gamma_0(\mathcal{H})$ (`VariationalAnalysis.InGamma0`).
- **Set-valued and single-valued proximity operators** (`proxSet`, `proxSetIdx`,
  `IsSingleValuedProx`, `sProx`, `sProxIdx`) for general proper (possibly nonconvex) potentials,
  together with the lower-semicontinuous $1$-weakly-convex envelope (`weaklyConvexEnv`).
- **Fenchel–Moreau biconjugation and subdifferential conjugate inclusions** on real Hilbert
  spaces.
- **Subdifferential resolvent decomposition and monotonicity** of $\mathbf{Prox}_{\gamma f}$ for
  arbitrary proper extended-real functions.
- **Single-valuedness and $(1 - \varrho)^{-1}$-Lipschitz continuity** of
  $\mathrm{s\text{-}Prox}_f$ whenever
  $f + \frac{\varrho}{2}\|\cdot\|^2 \in \Gamma_0(\mathcal{H})$ with $\varrho < 1$.
- **Smooth convex gradient duality** characterizing $\mathrm{s\text{-}Prox}_\varphi$ of
  $(1 - \beta)$-weakly-convex potentials ($\beta > 0$, covering $\eta \in [0, 1)$ at
  $\eta = 1 - \beta$) as $\beta^{-1}$-Lipschitz gradients of convex potentials, together with dual
  conjugate formulas and uniqueness up to an additive constant.

## Main declarations

- `IsSelection`, `IsSelection.mono`, `IsWeaklyConvexExt`, `isWeaklyConvexExt_coe_iff`,
  `inGamma0_add_coe_mul_halfNormSq_iff`, `inGamma0_add_halfNormSq_iff`
- `proxSet`, `proxSetIdx`, `IsSingleValuedProx`, `sProx`, `sProxIdx`, `weaklyConvexEnv`
- `inGamma0_iff_biconjugate_eq`, `inGamma0_fenchelConjugate_of_biconjugate_eq`,
  `subdifferential_subset_opInv_subdifferential_fenchelConjugate`,
  `opInv_subdifferential_subset_subdifferential_fenchelConjugate`,
  `opInv_subdifferential_eq_subdifferential_fenchelConjugate`
- `proxSetIdx_eq_opInv_subdifferential_comp`, `proxSet_eq_opInv_subdifferential`,
  `isSetMonotone_proxSetIdx`, `isSetMonotone_proxSet`, `isSingleValuedProx_of_inGamma0_add`,
  `lipschitzWith_sProx_of_inGamma0_add`, `sProx_eq_proximalOp_of_inGamma0_add`,
  `lipschitzWith_one_sProx_of_inGamma0`
- `exists_sProx_iff_exists_hasLipschitzGrad`, `exists_sProx_iff_exists_hasLipschitzGrad'`,
  `exists_sProx_iff_exists_inGamma0_hasGradientAt`,
  `exists_sProx_iff_exists_hasLipschitzGrad_eta`,
  `exists_const_eq_fenchelConjugate_sub_halfNormSq_of_sProx_of_hasLipschitzGrad`,
  `exists_sProx_hasLipschitzGrad_ne_fenchelConjugate_sub_halfNormSq`

## Source correspondence

Read against `paper_ojsp_accept.tex` (`arXiv:2409.05316v4`, Section II, lines 326–732):
Facts 1–4, Definitions 1–2, Lemma 1, and Fact 5 (MoL-Grad Denoiser).

## Formalization Notes

- Fact 5 (`paper_ojsp_accept.tex`, lines 728–730, `arXiv:2409.05316v4`):
  canonical conjugate witnesses satisfy $\varphi = \psi^\star - \frac{1}{2}\|\cdot\|^2$, while
  arbitrary simultaneous witnesses $(\varphi, \psi)$ representing the same operator $T$ satisfy
  $\varphi = \psi^\star - \frac{1}{2}\|\cdot\|^2 + c$ for some $c \in \mathbb{R}$
  (`exists_const_eq_fenchelConjugate_sub_halfNormSq_of_sProx_of_hasLipschitzGrad`; counterexample
  in `exists_sProx_hasLipschitzGrad_ne_fenchelConjugate_sub_halfNormSq`).
-/

public section

open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_05316

/-! ### Private extended-real arithmetic and semicontinuity helpers -/

private lemma ereal_add_coe_add_coe (a : EReal) (r s : ℝ) :
    a + (r : EReal) + (s : EReal) = a + ((r + s : ℝ) : EReal) := by
  induction a with
  | bot => simp
  | top => simp
  | coe _ => simp only [← EReal.coe_add]; congr 1; ring

private lemma ereal_add_coe_sub_coe (a : EReal) (r s : ℝ) :
    a + (r : EReal) - (s : EReal) = a + ((r - s : ℝ) : EReal) := by
  induction a with
  | bot => simp [sub_eq_add_neg]
  | top => rw [EReal.top_add_coe, EReal.top_sub_coe, EReal.top_add_coe]
  | coe _ => simp only [← EReal.coe_add, ← EReal.coe_sub]; congr 1; ring

private lemma ereal_sub_coe_add_coe (a : EReal) (r s : ℝ) :
    a - (r : EReal) + (s : EReal) = a + ((s - r : ℝ) : EReal) := by
  induction a with
  | bot => simp [sub_eq_add_neg]
  | top => rw [EReal.top_sub_coe, EReal.top_add_coe, EReal.top_add_coe]
  | coe _ => simp only [← EReal.coe_add, ← EReal.coe_sub]; congr 1; ring

private lemma ereal_add_coe_cancel (a : EReal) (r : ℝ) :
    a + (r : EReal) - (r : EReal) = a := by
  rw [ereal_add_coe_sub_coe, sub_self, EReal.coe_zero, add_zero]

private lemma ereal_sub_coe_cancel (a : EReal) (r : ℝ) :
    a - (r : EReal) + (r : EReal) = a := by
  rw [ereal_sub_coe_add_coe, sub_self, EReal.coe_zero, add_zero]

private lemma ereal_add_coe_le_add_coe_iff (a b : EReal) (r : ℝ) :
    a + (r : EReal) ≤ b + (r : EReal) ↔ a ≤ b := by
  refine ⟨fun h ↦ ?_, fun h ↦ add_le_add_left h (r : EReal)⟩
  have h' := EReal.sub_le_sub h (le_refl (r : EReal))
  rwa [ereal_add_coe_cancel, ereal_add_coe_cancel] at h'

private lemma ereal_coe_mul_add_coe_of_pos {c : ℝ} (hc : 0 < c) (a : EReal) (r : ℝ) :
    (c : EReal) * a + ((c * r : ℝ) : EReal) = (c : EReal) * (a + (r : EReal)) := by
  induction a with
  | bot => rw [EReal.coe_mul_bot_of_pos hc, EReal.bot_add, EReal.bot_add,
      EReal.coe_mul_bot_of_pos hc]
  | top => rw [EReal.coe_mul_top_of_pos hc, EReal.top_add_coe, EReal.top_add_coe,
      EReal.coe_mul_top_of_pos hc]
  | coe _ => simp only [← EReal.coe_mul, ← EReal.coe_add]; congr 1; ring

private lemma coe_mul_halfNormSq {E : Type*} [Norm E] (ρ : ℝ) (x : E) :
    (ρ : EReal) * VariationalAnalysis.halfNormSq x =
      (((ρ / 2) * ‖x‖ ^ 2 : ℝ) : EReal) := by
  rw [VariationalAnalysis.halfNormSq_apply, ← EReal.coe_mul]
  congr 1; ring

private lemma lsc_add_continuous_coe {E : Type*} [TopologicalSpace E] {f : E → EReal}
    {q : E → ℝ} (hf : LowerSemicontinuous f) (hq : Continuous q) :
    LowerSemicontinuous (fun x ↦ f x + (q x : EReal)) :=
  hf.add' (continuous_coe_real_ereal.comp hq).lowerSemicontinuous fun x ↦
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot (q x))) (.inr (EReal.coe_ne_top (q x)))

/-! ### 1. Selections of set-valued operators -/

/-- A single-valued mapping $U : \alpha \to \beta$ is a selection of a set-valued operator
$T : \alpha \to \mathcal{P}(\beta)$ if $U(x) \in T(x)$ for every $x \in \alpha$. -/
def IsSelection {α β : Type*} (U : α → β) (T : α → Set β) : Prop :=
  ∀ x, U x ∈ T x

theorem isSelection_def {α β : Type*} (U : α → β) (T : α → Set β) :
    IsSelection U T = ∀ x, U x ∈ T x := by rfl

@[simp, grind =]
theorem isSelection_iff {α β : Type*} {U : α → β} {T : α → Set β} :
    IsSelection U T ↔ ∀ x, U x ∈ T x := Iff.rfl

/-- Pointwise membership of a selection $U$ in $T(x)$. -/
theorem IsSelection.mem {α β : Type*} {U : α → β} {T : α → Set β}
    (h : IsSelection U T) (x : α) : U x ∈ T x := h x

/-- Monotonicity of `IsSelection` with respect to pointwise set inclusion
$T(x) \subseteq S(x)$. -/
theorem IsSelection.mono {α β : Type*} {U : α → β} {T S : α → Set β}
    (hU : IsSelection U T) (hTS : ∀ x, T x ⊆ S x) : IsSelection U S :=
  fun x ↦ hTS x (hU x)

/-! ### 2. Extended-real $\rho$-weak convexity -/

/-- An extended-real function $f : E \to \overline{\mathbb{R}}$ is $\rho$-weakly convex if the
real epigraph of $x \mapsto f(x) + \frac{\rho}{2}\|x\|^2$ is convex. -/
def IsWeaklyConvexExt {E : Type*} [Norm E] [AddCommMonoid E] [SMul ℝ E]
    (ρ : ℝ) (f : E → EReal) : Prop :=
  Convex ℝ {p : E × ℝ | f p.1 + (ρ : EReal) * VariationalAnalysis.halfNormSq p.1 ≤ (p.2 : EReal)}

theorem isWeaklyConvexExt_def {E : Type*} [Norm E] [AddCommMonoid E] [SMul ℝ E]
    (ρ : ℝ) (f : E → EReal) :
    IsWeaklyConvexExt ρ f = Convex ℝ
      {p : E × ℝ | f p.1 + (ρ : EReal) * VariationalAnalysis.halfNormSq p.1 ≤ (p.2 : EReal)} := by
  rfl

@[simp, grind =]
theorem isWeaklyConvexExt_iff {E : Type*} [Norm E] [AddCommMonoid E] [SMul ℝ E]
    {ρ : ℝ} {f : E → EReal} :
    IsWeaklyConvexExt ρ f ↔ Convex ℝ
      {p : E × ℝ | f p.1 + (ρ : EReal) * VariationalAnalysis.halfNormSq p.1 ≤ (p.2 : EReal)} :=
  Iff.rfl

/-- For a finite real-valued function $g : E \to \mathbb{R}$, extended-real $\rho$-weak convexity
coincides with convexity of $x \mapsto g(x) + \frac{\rho}{2}\|x\|^2$ on $E$. -/
theorem isWeaklyConvexExt_coe_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ} {g : E → ℝ} :
    IsWeaklyConvexExt ρ (fun x ↦ (g x : EReal)) ↔
      ConvexOn ℝ Set.univ (fun x ↦ g x + (ρ / 2) * ‖x‖ ^ 2) := by
  rw [isWeaklyConvexExt_iff]
  have hset : {p : E × ℝ |
      (g p.1 : EReal) + (ρ : EReal) * VariationalAnalysis.halfNormSq p.1 ≤ (p.2 : EReal)} =
      {p : E × ℝ | g p.1 + (ρ / 2) * ‖p.1‖ ^ 2 ≤ p.2} := by
    ext ⟨x, r⟩
    simp only [Set.mem_ofPred_eq, coe_mul_halfNormSq, ← EReal.coe_add, EReal.coe_le_coe_iff]
  rw [hset]
  refine ⟨fun hc ↦ ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩,
    fun hc ⟨x, r⟩ hxr ⟨y, s⟩ hys a b ha hb hab ↦ ?_⟩
  · simpa only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] using
      hc (x := (x, g x + (ρ / 2) * ‖x‖ ^ 2)) (y := (y, g y + (ρ / 2) * ‖y‖ ^ 2))
        (by simp) (by simp) ha hb hab
  · simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hxr hys ⊢
    exact (hc.2 trivial trivial ha hb hab).trans (by simp only [smul_eq_mul]; nlinarith)

/-- Equivalence between $f + \frac{\rho}{2}\|\cdot\|^2 \in \Gamma_0(E)$ and properness, lower
semicontinuity, and $\rho$-weak convexity of $f$. -/
theorem inGamma0_add_coe_mul_halfNormSq_iff {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {ρ : ℝ} {f : E → EReal} :
    VariationalAnalysis.InGamma0
        (fun x ↦ f x + (ρ : EReal) * VariationalAnalysis.halfNormSq x) ↔
      VariationalAnalysis.IsProperPotential f ∧ LowerSemicontinuous f ∧
        IsWeaklyConvexExt ρ f := by
  rw [VariationalAnalysis.inGamma0_iff, isWeaklyConvexExt_iff]
  have hq_cont : Continuous (fun x : E ↦ (ρ / 2) * ‖x‖ ^ 2) :=
    continuous_const.mul (continuous_norm.pow 2)
  have hproper : VariationalAnalysis.IsProperPotential
      (fun x ↦ f x + (ρ : EReal) * VariationalAnalysis.halfNormSq x) ↔
      VariationalAnalysis.IsProperPotential f := by
    simp only [VariationalAnalysis.isProperPotential_iff, coe_mul_halfNormSq]
    refine ⟨fun ⟨hb, x₀, ht⟩ ↦ ⟨fun z hz ↦ hb z (by rw [hz, EReal.bot_add]),
      x₀, fun hx₀ ↦ ht (by rw [hx₀, EReal.top_add_coe])⟩,
      fun ⟨hb, x₀, ht⟩ ↦ ⟨fun z ↦ EReal.add_ne_bot_iff.mpr ⟨hb z, EReal.coe_ne_bot _⟩,
      x₀, EReal.add_ne_top ht (EReal.coe_ne_top _)⟩⟩
  have hlsc : LowerSemicontinuous
      (fun x ↦ f x + (ρ : EReal) * VariationalAnalysis.halfNormSq x) ↔
      LowerSemicontinuous f := by
    simp only [coe_mul_halfNormSq]
    refine ⟨fun h ↦ ?_, fun h ↦ lsc_add_continuous_coe h hq_cont⟩
    have hq_neg : Continuous (fun x : E ↦ -((ρ / 2) * ‖x‖ ^ 2)) := hq_cont.neg
    have h' := lsc_add_continuous_coe h hq_neg
    convert h' using 1; ext x
    rw [ereal_add_coe_add_coe, add_neg_cancel, EReal.coe_zero, add_zero]
  rw [hproper, hlsc]

/-- Unit-parameter ($\rho = 1$) specialization: $f + \frac{1}{2}\|\cdot\|^2 \in \Gamma_0(E)$ iff
$f$ is proper, lower semicontinuous, and $1$-weakly convex. -/
theorem inGamma0_add_halfNormSq_iff {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → EReal} :
    VariationalAnalysis.InGamma0 (fun x ↦ f x + VariationalAnalysis.halfNormSq x) ↔
      VariationalAnalysis.IsProperPotential f ∧ LowerSemicontinuous f ∧
        IsWeaklyConvexExt 1 f := by
  simpa using inGamma0_add_coe_mul_halfNormSq_iff (E := E) (ρ := 1) (f := f)

/-! ### 3. Set-valued and single-valued proximity operators -/

/-- Set-valued proximity operator
$\mathbf{Prox}_f(x) = \arg\min_y (f(y) + \frac{1}{2}\|x - y\|^2)$ of unit index $\gamma = 1$. -/
noncomputable def proxSet {H : Type*} [PseudoEMetricSpace H] (f : H → EReal) (x : H) : Set H :=
  TauCeti.moreauYosidaResolvent f 1 x

theorem proxSet_def {H : Type*} [PseudoEMetricSpace H] (f : H → EReal) :
    proxSet f = TauCeti.moreauYosidaResolvent f 1 := by rfl

@[simp, grind =]
theorem proxSet_apply {H : Type*} [PseudoEMetricSpace H] (f : H → EReal) (x : H) :
    proxSet f x = TauCeti.moreauYosidaResolvent f 1 x := by rfl

/-- Norm characterization of membership in $\mathbf{Prox}_f(x)$ on a normed additive group. -/
theorem mem_proxSet_iff {H : Type*} [NormedAddCommGroup H] {f : H → EReal} {x p : H} :
    p ∈ proxSet f x ↔ ∀ y : H,
      f p + (((2 : ℝ)⁻¹ * ‖x - p‖ ^ 2 : ℝ) : EReal) ≤
        f y + (((2 : ℝ)⁻¹ * ‖x - y‖ ^ 2 : ℝ) : EReal) := by
  rw [proxSet_apply, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  refine forall_congr' fun y ↦ ?_
  have h1 := TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (τ := (1 : ℝ≥0)) zero_lt_one x p
  have h2 := TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div (τ := (1 : ℝ≥0)) zero_lt_one x y
  rw [h1, h2, dist_eq_norm, dist_eq_norm]
  simp only [NNReal.coe_one, mul_one, div_eq_inv_mul]

/-- Set-valued proximity operator $\mathbf{Prox}_{\gamma f}(x)$ of index $\gamma$:
$p \in \mathbf{Prox}_{\gamma f}(x) \iff \forall y,\; f(p) + \frac{\|x - p\|^2}{2\gamma} \le
f(y) + \frac{\|x - y\|^2}{2\gamma}$. -/
noncomputable def proxSetIdx {H : Type*} [NormedAddCommGroup H] (γ : ℝ) (f : H → EReal)
    (x : H) : Set H :=
  {p : H | ∀ y : H, f p + ((‖x - p‖ ^ 2 / (2 * γ) : ℝ) : EReal) ≤
    f y + ((‖x - y‖ ^ 2 / (2 * γ) : ℝ) : EReal)}

theorem proxSetIdx_def {H : Type*} [NormedAddCommGroup H] (γ : ℝ) (f : H → EReal) :
    proxSetIdx γ f = fun x ↦ {p : H | ∀ y : H,
      f p + ((‖x - p‖ ^ 2 / (2 * γ) : ℝ) : EReal) ≤
        f y + ((‖x - y‖ ^ 2 / (2 * γ) : ℝ) : EReal)} := by rfl

@[simp, grind =]
theorem mem_proxSetIdx_iff {H : Type*} [NormedAddCommGroup H] {γ : ℝ} {f : H → EReal}
    {x p : H} :
    p ∈ proxSetIdx γ f x ↔ ∀ y : H,
      f p + ((‖x - p‖ ^ 2 / (2 * γ) : ℝ) : EReal) ≤
        f y + ((‖x - y‖ ^ 2 / (2 * γ) : ℝ) : EReal) := Iff.rfl

@[simp]
theorem proxSetIdx_one_eq_proxSet {H : Type*} [NormedAddCommGroup H] (f : H → EReal) :
    proxSetIdx 1 f = proxSet f := by
  ext x p; rw [mem_proxSetIdx_iff, mem_proxSet_iff]
  refine forall_congr' fun y ↦ ?_
  simp only [mul_one, div_eq_inv_mul]

/-- Agreement of `proxSetIdx γ f` with `TauCeti.moreauYosidaResolvent` for $\gamma > 0$. -/
theorem proxSetIdx_eq_moreauYosidaResolvent {H : Type*} [NormedAddCommGroup H]
    {γ : ℝ} (hγ : 0 < γ) (f : H → EReal) :
    proxSetIdx γ f = TauCeti.moreauYosidaResolvent f (⟨γ, hγ.le⟩ : ℝ≥0) := by
  let τ : ℝ≥0 := ⟨γ, hγ.le⟩
  have hτ : 0 < τ := NNReal.coe_pos.mp hγ
  ext x p
  change p ∈ proxSetIdx γ f x ↔ p ∈ TauCeti.moreauYosidaResolvent f τ x
  rw [mem_proxSetIdx_iff, TauCeti.mem_moreauYosidaResolvent_iff_isMinOn, isMinOn_univ_iff]
  refine forall_congr' fun y ↦ ?_
  rw [TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x p,
    TauCeti.coe_edist_sq_div_eq_coe_dist_sq_div hτ x y, dist_eq_norm, dist_eq_norm]
  rfl

/-- Positive scalar scaling identity $\mathbf{Prox}_{\gamma \cdot f} = \mathbf{Prox}_{\gamma f}$
for $\gamma > 0$. -/
theorem proxSet_const_mul_eq_proxSetIdx {H : Type*} [NormedAddCommGroup H]
    {γ : ℝ} (hγ : 0 < γ) (f : H → EReal) :
    proxSet (fun y ↦ (γ : EReal) * f y) = proxSetIdx γ f := by
  ext x p; rw [mem_proxSet_iff, mem_proxSetIdx_iff]
  refine forall_congr' fun y ↦ ?_
  have hp : (2 : ℝ)⁻¹ * ‖x - p‖ ^ 2 = γ * (‖x - p‖ ^ 2 / (2 * γ)) := by
    field_simp [hγ.ne']
  have hy : (2 : ℝ)⁻¹ * ‖x - y‖ ^ 2 = γ * (‖x - y‖ ^ 2 / (2 * γ)) := by
    field_simp [hγ.ne']
  rw [hp, hy, ereal_coe_mul_add_coe_of_pos hγ, ereal_coe_mul_add_coe_of_pos hγ,
    EReal.coe_mul_le_coe_mul_iff hγ]

/-- Predicate asserting that $\mathbf{Prox}_f(x)$ is a singleton at every $x \in H$. -/
def IsSingleValuedProx {H : Type*} [PseudoEMetricSpace H] (f : H → EReal) : Prop :=
  ∀ x : H, ∃! p : H, p ∈ proxSet f x

theorem isSingleValuedProx_def {H : Type*} [PseudoEMetricSpace H] (f : H → EReal) :
    IsSingleValuedProx f = ∀ x : H, ∃! p : H, p ∈ proxSet f x := by rfl

@[simp, grind =]
theorem isSingleValuedProx_iff {H : Type*} [PseudoEMetricSpace H] {f : H → EReal} :
    IsSingleValuedProx f ↔ ∀ x : H, ∃! p : H, p ∈ proxSet f x := Iff.rfl

/-- Single-valued proximity operator $\mathrm{s\text{-}Prox}_f(x)$ of unit index $\gamma = 1$. -/
noncomputable def sProx {H : Type*} [PseudoEMetricSpace H] (f : H → EReal) (x : H) : H :=
  VariationalAnalysis.proximalOp f 1 x

theorem sProx_def {H : Type*} [PseudoEMetricSpace H] (f : H → EReal) :
    sProx f = VariationalAnalysis.proximalOp f 1 := by rfl

@[grind =]
theorem sProx_apply {H : Type*} [PseudoEMetricSpace H] (f : H → EReal) (x : H) :
    sProx f x = VariationalAnalysis.proximalOp f 1 x := by rfl

/-- Whenever $\mathbf{Prox}_f(x)$ is nonempty, $\mathrm{s\text{-}Prox}_f(x) \in
\mathbf{Prox}_f(x)$. -/
theorem sProx_mem_proxSet_of_nonempty {H : Type*} [PseudoEMetricSpace H] {f : H → EReal}
    {x : H} (h : (proxSet f x).Nonempty) : sProx f x ∈ proxSet f x :=
  VariationalAnalysis.proximalOp_mem_moreauYosidaResolvent_of_nonempty h

/-- When $\mathbf{Prox}_f$ is single-valued,
$\mathbf{Prox}_f(x) = \{\mathrm{s\text{-}Prox}_f(x)\}$ at every $x \in H$. -/
theorem IsSingleValuedProx.proxSet_eq_singleton_sProx {H : Type*} [PseudoEMetricSpace H]
    {f : H → EReal} (hf : IsSingleValuedProx f) (x : H) :
    proxSet f x = {sProx f x} := by
  obtain ⟨p, hp, huniq⟩ := hf x
  have hset : TauCeti.moreauYosidaResolvent f 1 x = {p} :=
    Set.ext fun q ↦ ⟨fun hq ↦ huniq q hq, fun hq ↦ (Set.mem_singleton_iff.mp hq).symm ▸ hp⟩
  rw [proxSet_apply, sProx_apply,
    VariationalAnalysis.proximalOp_eq_of_moreauYosidaResolvent_eq_singleton hset, hset]

/-- Characterization of $\mathrm{s\text{-}Prox}_f(x)$ via membership in $\mathbf{Prox}_f(x)$ when
$\mathbf{Prox}_f$ is single-valued. -/
theorem IsSingleValuedProx.eq_sProx_iff_mem_proxSet {H : Type*} [PseudoEMetricSpace H]
    {f : H → EReal} (hf : IsSingleValuedProx f) {x p : H} :
    p = sProx f x ↔ p ∈ proxSet f x := by
  rw [hf.proxSet_eq_singleton_sProx x, Set.mem_singleton_iff]

/-- Pointwise membership $\mathrm{s\text{-}Prox}_f(x) \in \mathbf{Prox}_f(x)$ for single-valued
$\mathbf{Prox}_f$. -/
theorem IsSingleValuedProx.sProx_mem_proxSet {H : Type*} [PseudoEMetricSpace H]
    {f : H → EReal} (hf : IsSingleValuedProx f) (x : H) :
    sProx f x ∈ proxSet f x :=
  hf.eq_sProx_iff_mem_proxSet.mp rfl

/-- When $\mathbf{Prox}_f$ is single-valued, $\mathrm{s\text{-}Prox}_f$ is a selection of
$\mathbf{Prox}_f$. -/
theorem IsSingleValuedProx.isSelection_sProx {H : Type*} [PseudoEMetricSpace H]
    {f : H → EReal} (hf : IsSingleValuedProx f) :
    IsSelection (sProx f) (proxSet f) :=
  hf.sProx_mem_proxSet

/-- Single-valued proximity operator $\mathrm{s\text{-}Prox}_{\gamma f}(x)$ of index
$\gamma \ge 0$. -/
noncomputable def sProxIdx {H : Type*} [PseudoEMetricSpace H] (γ : ℝ≥0) (f : H → EReal)
    (x : H) : H :=
  VariationalAnalysis.proximalOp f γ x

theorem sProxIdx_def {H : Type*} [PseudoEMetricSpace H] (γ : ℝ≥0) (f : H → EReal) :
    sProxIdx γ f = VariationalAnalysis.proximalOp f γ := by rfl

@[grind =]
theorem sProxIdx_apply {H : Type*} [PseudoEMetricSpace H] (γ : ℝ≥0) (f : H → EReal) (x : H) :
    sProxIdx γ f x = VariationalAnalysis.proximalOp f γ x := by rfl

@[simp]
theorem sProxIdx_one_eq_sProx {H : Type*} [PseudoEMetricSpace H] (f : H → EReal) :
    sProxIdx 1 f = sProx f := by rfl

/-- Positive scalar scaling identity $\mathrm{s\text{-}Prox}_{\gamma \cdot f} =
\mathrm{s\text{-}Prox}_{\gamma f}$ for $\gamma > 0$. -/
theorem sProx_const_mul_eq_sProxIdx {H : Type*} [NormedAddCommGroup H] {γ : ℝ≥0} (hγ : 0 < γ)
    (f : H → EReal) :
    sProx (fun y ↦ ((γ : ℝ) : EReal) * f y) = sProxIdx γ f := by
  have hγ_real : (0 : ℝ) < γ := NNReal.coe_pos.mpr hγ
  have hres : TauCeti.moreauYosidaResolvent (fun y ↦ ((γ : ℝ) : EReal) * f y) 1 =
      TauCeti.moreauYosidaResolvent f γ := by
    calc TauCeti.moreauYosidaResolvent (fun y ↦ ((γ : ℝ) : EReal) * f y) 1
        = proxSet (fun y ↦ ((γ : ℝ) : EReal) * f y) := by rfl
      _ = proxSetIdx (γ : ℝ) f := proxSet_const_mul_eq_proxSetIdx hγ_real f
      _ = TauCeti.moreauYosidaResolvent f γ := proxSetIdx_eq_moreauYosidaResolvent hγ_real f
  ext x
  rw [sProx_apply, sProxIdx_apply, VariationalAnalysis.proximalOp_def,
    VariationalAnalysis.proximalOp_def, congrFun hres x]

/-- Real-parameter version of `sProx_const_mul_eq_sProxIdx` for $\gamma > 0$. -/
theorem sProx_const_mul_real_eq_sProxIdx {H : Type*} [NormedAddCommGroup H] {γ : ℝ} (hγ : 0 < γ)
    (f : H → EReal) :
    sProx (fun y ↦ (γ : EReal) * f y) = sProxIdx ⟨γ, hγ.le⟩ f :=
  sProx_const_mul_eq_sProxIdx (γ := ⟨γ, hγ.le⟩) (NNReal.coe_pos.mp hγ) f

/-! ### 4. Lower-semicontinuous $1$-weakly-convex envelope -/

/-- The lower-semicontinuous $1$-weakly-convex envelope
$\widetilde{f}(x) = (f + \frac{1}{2}\|\cdot\|^2)^{\star\star}(x) - \frac{1}{2}\|x\|^2$. -/
noncomputable def weaklyConvexEnv {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (x : H) : EReal :=
  TauCeti.fenchelConjugate (innerₗ H)
    (TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ f y + VariationalAnalysis.halfNormSq y)) x -
    VariationalAnalysis.halfNormSq x

theorem weaklyConvexEnv_def {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) :
    weaklyConvexEnv f = fun x ↦ TauCeti.fenchelConjugate (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ f y + VariationalAnalysis.halfNormSq y)) x -
      VariationalAnalysis.halfNormSq x := by rfl

@[simp, grind =]
theorem weaklyConvexEnv_apply {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (f : H → EReal) (x : H) :
    weaklyConvexEnv f x = TauCeti.fenchelConjugate (innerₗ H)
      (TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ f y + VariationalAnalysis.halfNormSq y)) x -
      VariationalAnalysis.halfNormSq x := by rfl

/-! ### 5. Fenchel–Moreau theorem and subdifferential conjugate inclusions -/

section FenchelMoreauAndSubdifferential

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Fenchel–Moreau theorem on a real Hilbert space**: a proper function $f : H \to
\overline{\mathbb{R}}$ belongs to $\Gamma_0(H)$ if and only if $f^{\star\star} = f$. -/
theorem inGamma0_iff_biconjugate_eq [CompleteSpace H] {f : H → EReal}
    (hf : VariationalAnalysis.IsProperPotential f) :
    VariationalAnalysis.InGamma0 f ↔
      TauCeti.fenchelConjugate (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f) = f := by
  refine ⟨VariationalAnalysis.InGamma0.biconjugate_eq, fun hbiconj ↦ ?_⟩
  rw [VariationalAnalysis.inGamma0_iff]
  refine ⟨hf, ?_, ?_⟩
  · rw [← hbiconj]
    exact TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _
  · rw [← hbiconj]
    exact TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) _

/-- If $f : H \to \overline{\mathbb{R}}$ is proper and satisfies $f^{\star\star} = f$, then its
Fenchel conjugate $f^\star$ belongs to $\Gamma_0(H)$. -/
theorem inGamma0_fenchelConjugate_of_biconjugate_eq [CompleteSpace H] {f : H → EReal}
    (hf : VariationalAnalysis.IsProperPotential f)
    (hbiconj : TauCeti.fenchelConjugate (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f) = f) :
    VariationalAnalysis.InGamma0 (TauCeti.fenchelConjugate (innerₗ H) f) :=
  ((inGamma0_iff_biconjugate_eq hf).mpr hbiconj).fenchelConjugate

/-- General subdifferential conjugate inclusion $\partial f(x) \subseteq
(\partial f^\star)^{-1}(x)$ for arbitrary $f : H \to \overline{\mathbb{R}}$. -/
theorem subdifferential_subset_opInv_subdifferential_fenchelConjugate (f : H → EReal) (x : H) :
    TauCeti.subdifferential (innerₗ H) f x ⊆
      MonotoneOperator.opInv
        (TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f)) x := by
  intro u hu
  rw [MonotoneOperator.mem_opInv_iff]
  simpa only [flip_innerₗ] using
    TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ H) hu

/-- General inverse subdifferential inclusion $(\partial f)^{-1}(u) \subseteq \partial f^\star(u)$
for arbitrary $f : H \to \overline{\mathbb{R}}$. -/
theorem opInv_subdifferential_subset_subdifferential_fenchelConjugate (f : H → EReal) (u : H) :
    MonotoneOperator.opInv (TauCeti.subdifferential (innerₗ H) f) u ⊆
      TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f) u := by
  intro x hx
  rw [MonotoneOperator.mem_opInv_iff] at hx
  simpa only [flip_innerₗ] using
    TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential (innerₗ H) hx

/-- Subdifferential inversion identity $(\partial f)^{-1} = \partial f^\star$ for
$f \in \Gamma_0(H)$. -/
theorem opInv_subdifferential_eq_subdifferential_fenchelConjugate [CompleteSpace H]
    {f : H → EReal} (hf : VariationalAnalysis.InGamma0 f) :
    MonotoneOperator.opInv (TauCeti.subdifferential (innerₗ H) f) =
      TauCeti.subdifferential (innerₗ H) (TauCeti.fenchelConjugate (innerₗ H) f) := by
  ext u x
  rw [MonotoneOperator.mem_opInv_iff, hf.mem_subdifferential_fenchelConjugate_iff]

end FenchelMoreauAndSubdifferential

/-! ### 6. Subdifferential decomposition and monotonicity of nonconvex proximity operators -/

section NonconvexProxDecomposition

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Subdifferential resolvent decomposition of the nonconvex proximity operator**: for any
proper function $f : H \to \overline{\mathbb{R}}$ and $\gamma > 0$,
$\mathbf{Prox}_{\gamma f} = [\partial(f + \frac{1}{2\gamma}\|\cdot\|^2)]^{-1} \circ (\gamma^{-1}
\mathrm{Id})$. -/
theorem proxSetIdx_eq_opInv_subdifferential_comp {f : H → EReal}
    (hf : VariationalAnalysis.IsProperPotential f) {γ : ℝ} (hγ : 0 < γ) :
    proxSetIdx γ f = fun x ↦ MonotoneOperator.opInv
      (TauCeti.subdifferential (innerₗ H)
        (fun y ↦ f y + ((γ⁻¹ : ℝ) : EReal) * VariationalAnalysis.halfNormSq y)) (γ⁻¹ • x) := by
  ext x p
  rw [mem_proxSetIdx_iff, MonotoneOperator.mem_opInv_iff, TauCeti.mem_subdifferential_iff]
  have hquad (y : H) : ((γ⁻¹ : ℝ) : EReal) * VariationalAnalysis.halfNormSq y =
      ((‖y‖ ^ 2 / (2 * γ) : ℝ) : EReal) := by
    rw [VariationalAnalysis.halfNormSq_apply, ← EReal.coe_mul]
    congr 1; field_simp [hγ.ne']
  have hnorm_id (y : H) :
      ‖p‖ ^ 2 / (2 * γ) + ⟪y - p, γ⁻¹ • x⟫ + ‖x - y‖ ^ 2 / (2 * γ) =
        ‖x - p‖ ^ 2 / (2 * γ) + ‖y‖ ^ 2 / (2 * γ) := by
    rw [real_inner_smul_right, norm_sub_sq_real x y, norm_sub_sq_real x p, inner_sub_left,
      real_inner_comm y x, real_inner_comm p x]
    field_simp [hγ.ne']; ring
  refine ⟨fun hp ↦ ?_, fun ⟨_, hgp_top, hsub⟩ y ↦ ?_⟩
  · obtain ⟨z₀, hz₀⟩ := hf.exists_ne_top
    have hfp_top : f p ≠ ⊤ := by
      intro htop
      have hle := hp z₀
      rw [htop, EReal.top_add_coe, top_le_iff] at hle
      exact EReal.add_ne_top hz₀ (EReal.coe_ne_top _) hle
    refine ⟨EReal.add_ne_bot_iff.mpr ⟨hf.ne_bot p, by rw [hquad]; exact EReal.coe_ne_bot _⟩,
      EReal.add_ne_top hfp_top (by rw [hquad]; exact EReal.coe_ne_top _), fun y ↦ ?_⟩
    rw [hquad p, hquad y, innerₗ_apply_apply]
    rcases eq_or_ne (f y) ⊤ with hfy | hfy
    · rw [hfy, EReal.top_add_coe]; exact le_top
    · have hfp_eq := (EReal.coe_toReal hfp_top (hf.ne_bot p)).symm
      have hfy_eq := (EReal.coe_toReal hfy (hf.ne_bot y)).symm
      have hpy := hp y
      rw [hfp_eq, hfy_eq, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hpy
      rw [hfp_eq, hfy_eq, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [hnorm_id y]
  · have hfp_top : f p ≠ ⊤ := fun htop ↦ hgp_top (by rw [htop, hquad, EReal.top_add_coe])
    rcases eq_or_ne (f y) ⊤ with hfy | hfy
    · rw [hfy, EReal.top_add_coe]; exact le_top
    · have hfp_eq := (EReal.coe_toReal hfp_top (hf.ne_bot p)).symm
      have hfy_eq := (EReal.coe_toReal hfy (hf.ne_bot y)).symm
      have hy := hsub y
      rw [hquad p, hquad y, innerₗ_apply_apply, hfp_eq, hfy_eq,
        ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hy
      rw [hfp_eq, hfy_eq, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [hnorm_id y]

/-- Unit-index ($\gamma = 1$) subdifferential resolvent decomposition:
$\mathbf{Prox}_f = [\partial(f + \frac{1}{2}\|\cdot\|^2)]^{-1}$ for every proper $f$. -/
theorem proxSet_eq_opInv_subdifferential {f : H → EReal}
    (hf : VariationalAnalysis.IsProperPotential f) :
    proxSet f = MonotoneOperator.opInv
      (TauCeti.subdifferential (innerₗ H) (fun y ↦ f y + VariationalAnalysis.halfNormSq y)) := by
  rw [← proxSetIdx_one_eq_proxSet, proxSetIdx_eq_opInv_subdifferential_comp hf zero_lt_one]
  ext x p; simp

/-- Monotonicity of the set-valued proximity operator $\mathbf{Prox}_{\gamma f}$ for every proper
function $f : H \to \overline{\mathbb{R}}$ and $\gamma > 0$. -/
theorem isSetMonotone_proxSetIdx {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f)
    {γ : ℝ} (hγ : 0 < γ) :
    MonotoneOperator.IsSetMonotone (proxSetIdx γ f) := by
  rw [proxSetIdx_eq_opInv_subdifferential_comp hf hγ, MonotoneOperator.isSetMonotone_iff]
  intro x y p q hp hq
  rw [MonotoneOperator.mem_opInv_iff] at hp hq
  have hmono := MonotoneOperator.isSetMonotone_iff.mp
    (MonotoneOperator.isSetMonotone_subdifferential _) hp hq
  rw [← smul_sub, real_inner_smul_right, real_inner_comm (x - y) (p - q)] at hmono
  exact nonneg_of_mul_nonneg_right hmono (inv_pos.mpr hγ)

/-- Monotonicity of $\mathbf{Prox}_f$ for every proper function $f : H \to \overline{\mathbb{R}}$.
-/
theorem isSetMonotone_proxSet {f : H → EReal} (hf : VariationalAnalysis.IsProperPotential f) :
    MonotoneOperator.IsSetMonotone (proxSet f) :=
  proxSetIdx_one_eq_proxSet f ▸ isSetMonotone_proxSetIdx hf zero_lt_one

end NonconvexProxDecomposition

/-! ### 7. Single-valuedness and Lipschitz continuity of $\mathrm{s\text{-}Prox}_f$ -/

section WeaklyConvexSProx

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Reduction of $\mathbf{Prox}_f(x)$ to the Moreau–Yosida resolvent of $g = f +
\frac{\rho}{2}\|\cdot\|^2$ at step size $(1 - \rho)^{-1}$ and point $(1 - \rho)^{-1} x$ for
$\rho < 1$. -/
theorem proxSet_eq_moreauYosidaResolvent_add_mul_halfNormSq {ρ : ℝ} (hρ : ρ < 1)
    (f : H → EReal) (x : H) :
    proxSet f x = TauCeti.moreauYosidaResolvent
      (fun y ↦ f y + (ρ : EReal) * VariationalAnalysis.halfNormSq y)
      ⟨(1 - ρ)⁻¹, inv_nonneg.mpr (sub_pos.mpr hρ).le⟩ ((1 - ρ)⁻¹ • x) := by
  set β : ℝ := 1 - ρ
  have hβ : 0 < β := sub_pos.mpr hρ
  have hβ_inv : 0 < β⁻¹ := inv_pos.mpr hβ
  rw [← congrFun (proxSetIdx_eq_moreauYosidaResolvent hβ_inv
    (fun y ↦ f y + (ρ : EReal) * VariationalAnalysis.halfNormSq y)) (β⁻¹ • x)]
  ext p
  rw [mem_proxSet_iff, mem_proxSetIdx_iff]
  have hobj (y : H) :
      f y + (ρ : EReal) * VariationalAnalysis.halfNormSq y +
        ((‖β⁻¹ • x - y‖ ^ 2 / (2 * β⁻¹) : ℝ) : EReal) =
      f y + (((2 : ℝ)⁻¹ * ‖x - y‖ ^ 2 : ℝ) : EReal) +
        ((((1 - β) / (2 * β)) * ‖x‖ ^ 2 : ℝ) : EReal) := by
    rw [coe_mul_halfNormSq, ereal_add_coe_add_coe, ereal_add_coe_add_coe]
    congr 2
    rw [norm_sub_sq_real (β⁻¹ • x) y, norm_sub_sq_real x y, norm_smul,
      Real.norm_of_nonneg hβ_inv.le, mul_pow, real_inner_smul_left]
    have hρβ : ρ = 1 - β := by dsimp [β]; ring
    rw [hρβ]; field_simp [hβ.ne']; ring
  refine forall_congr' fun y ↦ ?_
  rw [hobj p, hobj y, ereal_add_coe_le_add_coe_iff]

/-- If $f + \frac{\rho}{2}\|\cdot\|^2 \in \Gamma_0(H)$ for some $\rho < 1$, then $\mathbf{Prox}_f$
is everywhere single-valued on a real Hilbert space. -/
theorem isSingleValuedProx_of_inGamma0_add [CompleteSpace H] {f : H → EReal} {ρ : ℝ}
    (hρ : ρ < 1)
    (hf : VariationalAnalysis.InGamma0
      (fun y ↦ f y + (ρ : EReal) * VariationalAnalysis.halfNormSq y)) :
    IsSingleValuedProx f := by
  intro x
  rw [proxSet_eq_moreauYosidaResolvent_add_mul_halfNormSq hρ f x]
  have hτ : 0 < (⟨(1 - ρ)⁻¹, inv_nonneg.mpr (sub_pos.mpr hρ).le⟩ : ℝ≥0) :=
    NNReal.coe_pos.mp (inv_pos.mpr (sub_pos.mpr hρ))
  exact VariationalAnalysis.existsUnique_mem_moreauYosidaResolvent
    hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous hτ ((1 - ρ)⁻¹ • x)

/-- Explicit formula expressing $\mathrm{s\text{-}Prox}_f(x)$ via Moreau's convex proximal
operator applied to $f + \frac{\rho}{2}\|\cdot\|^2 \in \Gamma_0(H)$ for $\rho < 1$. -/
theorem sProx_eq_proximalOp_of_inGamma0_add [CompleteSpace H] {f : H → EReal} {ρ : ℝ}
    (hρ : ρ < 1)
    (hf : VariationalAnalysis.InGamma0
      (fun y ↦ f y + (ρ : EReal) * VariationalAnalysis.halfNormSq y)) (x : H) :
    sProx f x = VariationalAnalysis.proximalOp
      (fun y ↦ f y + (ρ : EReal) * VariationalAnalysis.halfNormSq y)
      ⟨(1 - ρ)⁻¹, inv_nonneg.mpr (sub_pos.mpr hρ).le⟩ ((1 - ρ)⁻¹ • x) := by
  set τ : ℝ≥0 := ⟨(1 - ρ)⁻¹, inv_nonneg.mpr (sub_pos.mpr hρ).le⟩
  have hτ : 0 < τ := NNReal.coe_pos.mp (inv_pos.mpr (sub_pos.mpr hρ))
  have hset : TauCeti.moreauYosidaResolvent f 1 x =
      {VariationalAnalysis.proximalOp
        (fun y ↦ f y + (ρ : EReal) * VariationalAnalysis.halfNormSq y) τ ((1 - ρ)⁻¹ • x)} := by
    calc TauCeti.moreauYosidaResolvent f 1 x = proxSet f x := rfl
      _ = TauCeti.moreauYosidaResolvent
            (fun y ↦ f y + (ρ : EReal) * VariationalAnalysis.halfNormSq y) τ ((1 - ρ)⁻¹ • x) :=
          proxSet_eq_moreauYosidaResolvent_add_mul_halfNormSq hρ f x
      _ = _ := VariationalAnalysis.moreauYosidaResolvent_eq_singleton_proximalOp
          hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous hτ ((1 - ρ)⁻¹ • x)
  exact VariationalAnalysis.proximalOp_eq_of_moreauYosidaResolvent_eq_singleton hset

/-- **$(1 - \rho)^{-1}$-Lipschitz continuity of $\mathrm{s\text{-}Prox}_f$** when
$f + \frac{\rho}{2}\|\cdot\|^2 \in \Gamma_0(H)$ with $\rho < 1$. -/
theorem lipschitzWith_sProx_of_inGamma0_add [CompleteSpace H] {f : H → EReal} {ρ : ℝ}
    (hρ : ρ < 1)
    (hf : VariationalAnalysis.InGamma0
      (fun y ↦ f y + (ρ : EReal) * VariationalAnalysis.halfNormSq y)) :
    LipschitzWith ⟨(1 - ρ)⁻¹, inv_nonneg.mpr (sub_pos.mpr hρ).le⟩ (sProx f) := by
  set κ : ℝ≥0 := ⟨(1 - ρ)⁻¹, inv_nonneg.mpr (sub_pos.mpr hρ).le⟩
  have hκ_pos : 0 < κ := NNReal.coe_pos.mp (inv_pos.mpr (sub_pos.mpr hρ))
  have hprox_lip := VariationalAnalysis.lipschitzWith_one_proximalOp
    hf.isProperPotential hf.convex_epigraph hf.lowerSemicontinuous hκ_pos
  rw [lipschitzWith_iff_dist_le_mul]
  intro x y
  rw [sProx_eq_proximalOp_of_inGamma0_add hρ hf x, sProx_eq_proximalOp_of_inGamma0_add hρ hf y]
  calc dist (VariationalAnalysis.proximalOp _ κ ((1 - ρ)⁻¹ • x))
        (VariationalAnalysis.proximalOp _ κ ((1 - ρ)⁻¹ • y))
      ≤ (1 : ℝ≥0) * dist ((1 - ρ)⁻¹ • x) ((1 - ρ)⁻¹ • y) :=
        (lipschitzWith_iff_dist_le_mul.mp hprox_lip) _ _
    _ = (κ : ℝ) * dist x y := by
        rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (inv_nonneg.mpr (sub_pos.mpr hρ).le)]
        rfl

/-- Convex case ($\rho = 0$): every $f \in \Gamma_0(H)$ has single-valued proximity operator. -/
theorem isSingleValuedProx_of_inGamma0 [CompleteSpace H] {f : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) : IsSingleValuedProx f :=
  isSingleValuedProx_of_inGamma0_add (ρ := 0) zero_lt_one (by simpa using hf)

/-- Convex case ($\rho = 0$): for $f \in \Gamma_0(H)$, $\mathrm{s\text{-}Prox}_f$ is
$1$-Lipschitz. -/
theorem lipschitzWith_one_sProx_of_inGamma0 [CompleteSpace H] {f : H → EReal}
    (hf : VariationalAnalysis.InGamma0 f) : LipschitzWith 1 (sProx f) := by
  have h := lipschitzWith_sProx_of_inGamma0_add (ρ := 0) zero_lt_one (by simpa using hf)
  have hk : (⟨(1 - (0 : ℝ))⁻¹, inv_nonneg.mpr (sub_pos.mpr zero_lt_one).le⟩ : ℝ≥0) = 1 := by
    ext; simp
  rwa [hk] at h

end WeaklyConvexSProx

/-! ### 8. Smooth convex gradient duality for weakly convex $\mathrm{s\text{-}Prox}$ operators -/

section SmoothConvexDuality

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Every continuous convex real-valued function on $H$ embeds into $\Gamma_0(H)$. -/
theorem inGamma0_coe_of_convexOn_of_continuous {ψ : H → ℝ}
    (hψ_conv : ConvexOn ℝ Set.univ ψ) (hψ_cont : Continuous ψ) :
    VariationalAnalysis.InGamma0 (fun x ↦ (ψ x : EReal)) := by
  rw [VariationalAnalysis.inGamma0_iff]
  refine ⟨⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩,
    (continuous_coe_real_ereal.comp hψ_cont).lowerSemicontinuous, ?_⟩
  intro ⟨x, r⟩ hxr ⟨y, s⟩ hys a b ha hb hab
  simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul,
    EReal.coe_le_coe_iff] at hxr hys ⊢
  exact (hψ_conv.2 trivial trivial ha hb hab).trans (by simp only [smul_eq_mul]; nlinarith)

/-- Every convex function $\psi : H \to \mathbb{R}$ with an $L$-Lipschitz gradient embeds into
$\Gamma_0(H)$. -/
theorem inGamma0_coe_of_hasLipschitzGrad {L : ℝ} {ψ : H → ℝ} {T : H → H}
    (hψ_conv : ConvexOn ℝ Set.univ ψ) (hLip : TauCeti.HasLipschitzGrad L ψ T) :
    VariationalAnalysis.InGamma0 (fun x ↦ (ψ x : EReal)) :=
  inGamma0_coe_of_convexOn_of_continuous hψ_conv hLip.continuous

/-- **Primal-to-dual direction and conjugate witness**: if $T = \mathrm{s\text{-}Prox}_\varphi$
with $\varphi + \frac{1 - \beta}{2}\|\cdot\|^2 \in \Gamma_0(H)$ and $\beta > 0$, then
$\psi(x) := ((\varphi + \frac{1}{2}\|\cdot\|^2)^\star(x)).\mathrm{toReal}$ is finite everywhere,
convex on $H$, has $\beta^{-1}$-Lipschitz gradient $T$, and satisfies
$(\psi(\cdot) : \overline{\mathbb{R}}) = (\varphi + \frac{1}{2}\|\cdot\|^2)^\star$ and
$\varphi = \psi^\star - \frac{1}{2}\|\cdot\|^2$. -/
theorem exists_convexOn_hasLipschitzGrad_of_sProx [CompleteSpace H] {T : H → H} {β : ℝ}
    (hβ : 0 < β) {φ : H → EReal}
    (hφ : VariationalAnalysis.InGamma0
      (fun y ↦ φ y + ((1 - β : ℝ) : EReal) * VariationalAnalysis.halfNormSq y))
    (hT : T = sProx φ) :
    ∃ ψ : H → ℝ, ConvexOn ℝ Set.univ ψ ∧ TauCeti.HasLipschitzGrad β⁻¹ ψ T ∧
      (fun x ↦ (ψ x : EReal)) =
        TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ φ y + VariationalAnalysis.halfNormSq y) ∧
      φ = fun y ↦ TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (ψ x : EReal)) y -
        VariationalAnalysis.halfNormSq y := by
  set g : H → EReal := fun y ↦ φ y + ((1 - β : ℝ) : EReal) * VariationalAnalysis.halfNormSq y
  have hβ_inv : 0 < β⁻¹ := inv_pos.mpr hβ
  set τ : ℝ≥0 := ⟨β⁻¹, hβ_inv.le⟩
  have hτ : 0 < τ := NNReal.coe_pos.mp hβ_inv
  have hg_add_eq : (fun y ↦ φ y + VariationalAnalysis.halfNormSq y) =
      fun y ↦ g y + (((β⁻¹)⁻¹ : ℝ) : EReal) * VariationalAnalysis.halfNormSq y := by
    ext y; dsimp only [g]
    rw [inv_inv, coe_mul_halfNormSq, coe_mul_halfNormSq, VariationalAnalysis.halfNormSq_apply,
      ereal_add_coe_add_coe]
    congr 2; ring
  set ψ : H → ℝ := fun x ↦
    (β⁻¹ / 2) * ‖x‖ ^ 2 - (TauCeti.moreauYosida g τ (β⁻¹ • x)).toReal
  have hψ_ereal : (fun x ↦ (ψ x : EReal)) =
      TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ φ y + VariationalAnalysis.halfNormSq y) := by
    ext x; rw [hg_add_eq, VariationalAnalysis.fenchelConjugate_add_inv_mul_halfNormSq g hβ_inv x]
    have hne_top := VariationalAnalysis.moreauYosida_ne_top hφ.isProperPotential hτ (β⁻¹ • x)
    have hne_bot := VariationalAnalysis.moreauYosida_ne_bot hφ.isProperPotential
      hφ.convex_epigraph hφ.lowerSemicontinuous hτ (β⁻¹ • x)
    rw [coe_mul_halfNormSq, ← EReal.coe_toReal hne_top hne_bot, ← EReal.coe_sub]
  have hψ_conv : ConvexOn ℝ Set.univ ψ := by
    have hepi : Convex ℝ {p : H × ℝ | (ψ p.1 : EReal) ≤ (p.2 : EReal)} := by
      simp_rw [congrFun hψ_ereal]
      exact TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) _
    simpa using TauCeti.convexOn_toReal hepi (fun _ ↦ EReal.coe_ne_bot _)
  have hφ_rec : φ = fun y ↦
      TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (ψ x : EReal)) y -
        VariationalAnalysis.halfNormSq y := by
    have hg1 : VariationalAnalysis.InGamma0 (fun y ↦ φ y + VariationalAnalysis.halfNormSq y) := by
      rw [hg_add_eq, inv_inv]
      exact hφ.add_coe_mul_halfNormSq hβ.le
    ext y
    rw [hψ_ereal, congrFun hg1.biconjugate_eq y, VariationalAnalysis.halfNormSq_apply,
      ereal_add_coe_cancel]
  have hρ_lt : 1 - β < 1 := sub_lt_self 1 hβ
  have hsprox_eq (x : H) : VariationalAnalysis.proximalOp g τ (β⁻¹ • x) = T x := by
    rw [hT, sProx_eq_proximalOp_of_inGamma0_add hρ_lt hφ x]
    have hsub : (1 - (1 - β))⁻¹ = β⁻¹ := by ring
    congr 1
    · ext; exact hsub.symm
    · rw [hsub]
  have hfderiv (x : H) : HasFDerivAt ψ (innerSL ℝ (T x)) x := by
    have h1 := (TauCeti.hasLipschitzGrad_half_mul_norm_sq hβ_inv.le).hasFDerivAt x
    have hgrad_M := VariationalAnalysis.hasGradientAt_toReal_moreauYosida
      hφ.isProperPotential hφ.convex_epigraph hφ.lowerSemicontinuous hτ (β⁻¹ • x)
    rw [PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL] at hgrad_M
    have hlin : HasFDerivAt (fun z : H ↦ β⁻¹ • z) (β⁻¹ • ContinuousLinearMap.id ℝ H) x :=
      (hasFDerivAt_id x).const_smul β⁻¹
    have h2 : HasFDerivAt (fun z : H ↦ (TauCeti.moreauYosida g τ (β⁻¹ • z)).toReal)
        ((innerSL ℝ ((τ : ℝ)⁻¹ • (β⁻¹ • x -
          VariationalAnalysis.proximalOp g τ (β⁻¹ • x)))).comp
          (β⁻¹ • ContinuousLinearMap.id ℝ H)) x := hgrad_M.comp x hlin
    have hcomp_eq : (innerSL ℝ ((τ : ℝ)⁻¹ • (β⁻¹ • x -
        VariationalAnalysis.proximalOp g τ (β⁻¹ • x)))).comp
        (β⁻¹ • ContinuousLinearMap.id ℝ H) = innerSL ℝ (β⁻¹ • x - T x) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, smul_apply,
        ContinuousLinearMap.id_apply, innerSL_apply_apply, hsprox_eq x]
      change ⟪(β⁻¹)⁻¹ • (β⁻¹ • x - T x), β⁻¹ • v⟫ = ⟪β⁻¹ • x - T x, v⟫
      rw [inv_inv, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
        mul_inv_cancel₀ hβ.ne', one_mul]
    rw [hcomp_eq] at h2
    have hdiff : HasFDerivAt ψ
        (innerSL ℝ (β⁻¹ • x) - innerSL ℝ (β⁻¹ • x - T x)) x := h1.sub h2
    have hsub_sl : innerSL ℝ (β⁻¹ • x) - innerSL ℝ (β⁻¹ • x - T x) = innerSL ℝ (T x) := by
      ext v; simp only [sub_apply, innerSL_apply_apply, ← inner_sub_left, sub_sub_cancel]
    rwa [hsub_sl] at hdiff
  have hlip_T : ∀ x y : H, ‖T x - T y‖ ≤ β⁻¹ * ‖x - y‖ := by
    have hlip := lipschitzWith_sProx_of_inGamma0_add hρ_lt hφ
    intro x y
    have hd := (lipschitzWith_iff_dist_le_mul.mp hlip) x y
    rw [← hT, dist_eq_norm, dist_eq_norm] at hd
    change ‖T x - T y‖ ≤ (1 - (1 - β))⁻¹ * ‖x - y‖ at hd
    rwa [show (1 - (1 - β))⁻¹ = β⁻¹ by ring] at hd
  exact ⟨ψ, hψ_conv, TauCeti.hasLipschitzGrad_iff.mpr ⟨hβ_inv.le, hfderiv, hlip_T⟩,
    hψ_ereal, hφ_rec⟩

/-- **Dual-to-primal direction and conjugate witness**: if $\psi : H \to \mathbb{R}$ is convex on
$H$ with $\beta^{-1}$-Lipschitz gradient $T$ ($\beta > 0$), then
$\varphi := \psi^\star - \frac{1}{2}\|\cdot\|^2$ satisfies
$\varphi + \frac{1 - \beta}{2}\|\cdot\|^2 \in \Gamma_0(H)$, `IsSingleValuedProx φ`,
$T = \mathrm{s\text{-}Prox}_\varphi$, and $(\varphi + \frac{1}{2}\|\cdot\|^2)^\star =
(\psi(\cdot) : \overline{\mathbb{R}})$. -/
theorem exists_inGamma0_sProx_of_hasLipschitzGrad [CompleteSpace H] {T : H → H} {β : ℝ}
    (hβ : 0 < β) {ψ : H → ℝ} (hψ_conv : ConvexOn ℝ Set.univ ψ)
    (hLip : TauCeti.HasLipschitzGrad β⁻¹ ψ T) :
    let φ : H → EReal := fun y ↦
      TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (ψ x : EReal)) y -
        VariationalAnalysis.halfNormSq y
    VariationalAnalysis.InGamma0
        (fun y ↦ φ y + ((1 - β : ℝ) : EReal) * VariationalAnalysis.halfNormSq y) ∧
      IsSingleValuedProx φ ∧ T = sProx φ ∧
      TauCeti.fenchelConjugate (innerₗ H) (fun y ↦ φ y + VariationalAnalysis.halfNormSq y) =
        fun x ↦ (ψ x : EReal) := by
  intro φ
  let ψs : H → EReal := TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (ψ x : EReal))
  have hβ_inv : 0 < β⁻¹ := inv_pos.mpr hβ
  have hg_eq (y : H) : φ y + ((1 - β : ℝ) : EReal) * VariationalAnalysis.halfNormSq y =
      ψs y + ((- (β / 2) * ‖y‖ ^ 2 : ℝ) : EReal) := by
    dsimp only [φ, ψs]
    rw [coe_mul_halfNormSq (1 - β) y, VariationalAnalysis.halfNormSq_apply,
      ereal_sub_coe_add_coe]
    congr 2; ring
  have hg_gamma0 : VariationalAnalysis.InGamma0
      (fun y ↦ φ y + ((1 - β : ℝ) : EReal) * VariationalAnalysis.halfNormSq y) := by
    rw [VariationalAnalysis.inGamma0_iff]
    have hψs_bot (y : H) : ψs y ≠ ⊥ := TauCeti.fenchelConjugate_coe_ne_bot ψ y
    have hψs_T0 : ψs (T 0) ≠ ⊤ :=
      TauCeti.fenchelConjugate_coe_grad_ne_top hψ_conv (hLip.hasFDerivAt 0)
    refine ⟨⟨fun y ↦ by
        dsimp only; rw [hg_eq y]
        exact EReal.add_ne_bot_iff.mpr ⟨hψs_bot y, EReal.coe_ne_bot _⟩,
      T 0, by
        dsimp only; rw [hg_eq (T 0)]
        exact EReal.add_ne_top hψs_T0 (EReal.coe_ne_top _)⟩,
      (by
        rw [funext hg_eq]
        exact lsc_add_continuous_coe
          (TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ _)
          (continuous_const.mul (continuous_norm.pow 2))), ?_⟩
    have hsc := TauCeti.strongConvexOn_toReal_fenchelConjugate_of_hasLipschitzGrad
      hβ_inv hψ_conv hLip
    rw [one_div, inv_inv] at hsc
    intro ⟨y₁, r₁⟩ h₁ ⟨y₂, r₂⟩ h₂ a b ha hb hab
    simp only [Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at h₁ h₂ ⊢
    rw [hg_eq] at h₁ h₂ ⊢
    have hy₁_top : ψs y₁ ≠ ⊤ := fun ht ↦ EReal.coe_ne_top r₁
      (top_le_iff.mp (by rwa [ht, EReal.top_add_coe] at h₁))
    have hy₂_top : ψs y₂ ≠ ⊤ := fun ht ↦ EReal.coe_ne_top r₂
      (top_le_iff.mp (by rwa [ht, EReal.top_add_coe] at h₂))
    have hw_top : ψs (a • y₁ + b • y₂) ≠ ⊤ := hsc.1 hy₁_top hy₂_top ha hb hab
    rw [← EReal.coe_toReal hy₁_top (hψs_bot y₁), ← EReal.coe_add, EReal.coe_le_coe_iff] at h₁
    rw [← EReal.coe_toReal hy₂_top (hψs_bot y₂), ← EReal.coe_add, EReal.coe_le_coe_iff] at h₂
    rw [← EReal.coe_toReal hw_top (hψs_bot _), ← EReal.coe_add, EReal.coe_le_coe_iff]
    have hsc_ineq := hsc.2 hy₁_top hy₂_top ha hb hab
    simp only [smul_eq_mul] at hsc_ineq
    have hpar : a * ‖y₁‖ ^ 2 + b * ‖y₂‖ ^ 2 - a * b * ‖y₁ - y₂‖ ^ 2 =
        ‖a • y₁ + b • y₂‖ ^ 2 := by
      rw [norm_add_sq_real, norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg ha,
        Real.norm_of_nonneg hb, mul_pow, mul_pow, real_inner_smul_left, real_inner_smul_right]
      obtain rfl := eq_sub_of_add_eq' hab; ring
    have hpar_β : a * ((β / 2) * ‖y₁‖ ^ 2) + b * ((β / 2) * ‖y₂‖ ^ 2) -
        a * b * (β / 2 * ‖y₁ - y₂‖ ^ 2) = (β / 2) * ‖a • y₁ + b • y₂‖ ^ 2 := by
      linear_combination (β / 2) * hpar
    linarith [mul_le_mul_of_nonneg_left h₁ ha, mul_le_mul_of_nonneg_left h₂ hb]
  have hsingle : IsSingleValuedProx φ :=
    isSingleValuedProx_of_inGamma0_add (sub_lt_self 1 hβ) hg_gamma0
  have hφ_add : (fun y ↦ φ y + VariationalAnalysis.halfNormSq y) = ψs := by
    ext y; dsimp only [φ, ψs]
    rw [VariationalAnalysis.halfNormSq_apply, ereal_sub_coe_cancel]
  have hφ_proper : VariationalAnalysis.IsProperPotential φ :=
    (inGamma0_add_coe_mul_halfNormSq_iff.mp hg_gamma0).1
  have hT_eq : T = sProx φ := by
    ext x
    rw [hsingle.eq_sProx_iff_mem_proxSet, congrFun (proxSet_eq_opInv_subdifferential hφ_proper) x,
      MonotoneOperator.mem_opInv_iff, hφ_add,
      TauCeti.mem_subdifferential_fenchelConjugate_coe_iff hψ_conv (hLip.hasFDerivAt x)]
  have hbiconj : TauCeti.fenchelConjugate (innerₗ H)
      (fun y ↦ φ y + VariationalAnalysis.halfNormSq y) = fun x ↦ (ψ x : EReal) := by
    rw [hφ_add]
    exact (inGamma0_coe_of_hasLipschitzGrad hψ_conv hLip).biconjugate_eq
  exact ⟨hg_gamma0, hsingle, hT_eq, hbiconj⟩

/-- **Necessary and sufficient condition for weakly convex $\mathrm{s\text{-}Prox}$ operators**:
for any $T : H \to H$ and $\beta > 0$ (in particular $\beta \in (0, 1]$, corresponding to
$\eta = 1 - \beta \in [0, 1)$), $T = \mathrm{s\text{-}Prox}_\varphi$ for some $\varphi$ with
$\varphi + \frac{1 - \beta}{2}\|\cdot\|^2 \in \Gamma_0(H)$ and single-valued
$\mathbf{Prox}_\varphi$ if and only if $T$ is the $\beta^{-1}$-Lipschitz gradient of a convex
function $\psi : H \to \mathbb{R}$. -/
theorem exists_sProx_iff_exists_hasLipschitzGrad [CompleteSpace H] (T : H → H) {β : ℝ}
    (hβ : 0 < β) :
    (∃ φ : H → EReal,
        VariationalAnalysis.InGamma0
          (fun y ↦ φ y + ((1 - β : ℝ) : EReal) * VariationalAnalysis.halfNormSq y) ∧
          IsSingleValuedProx φ ∧ T = sProx φ) ↔
      ∃ ψ : H → ℝ, ConvexOn ℝ Set.univ ψ ∧ TauCeti.HasLipschitzGrad β⁻¹ ψ T := by
  refine ⟨fun ⟨φ, hφ, _, hT⟩ ↦ ?_, fun ⟨ψ, hψ_conv, hLip⟩ ↦ ?_⟩
  · obtain ⟨ψ, hψ_conv, hLip, _, _⟩ := exists_convexOn_hasLipschitzGrad_of_sProx hβ hφ hT
    exact ⟨ψ, hψ_conv, hLip⟩
  · obtain ⟨hg, hsingle, hT, _⟩ := exists_inGamma0_sProx_of_hasLipschitzGrad hβ hψ_conv hLip
    exact ⟨_, hg, hsingle, hT⟩

/-- Equivalent formulation of `exists_sProx_iff_exists_hasLipschitzGrad` omitting the redundant
`IsSingleValuedProx φ` conjunct (which holds automatically from
$\varphi + \frac{1 - \beta}{2}\|\cdot\|^2 \in \Gamma_0(H)$ for $\beta > 0$). -/
theorem exists_sProx_iff_exists_hasLipschitzGrad' [CompleteSpace H] (T : H → H) {β : ℝ}
    (hβ : 0 < β) :
    (∃ φ : H → EReal,
        VariationalAnalysis.InGamma0
          (fun y ↦ φ y + ((1 - β : ℝ) : EReal) * VariationalAnalysis.halfNormSq y) ∧
          T = sProx φ) ↔
      ∃ ψ : H → ℝ, ConvexOn ℝ Set.univ ψ ∧ TauCeti.HasLipschitzGrad β⁻¹ ψ T := by
  rw [← exists_sProx_iff_exists_hasLipschitzGrad T hβ]
  exact ⟨fun ⟨φ, hφ, hT⟩ ↦ ⟨φ, hφ, isSingleValuedProx_of_inGamma0_add (sub_lt_self 1 hβ) hφ,
    hT⟩, fun ⟨φ, hφ, _, hT⟩ ↦ ⟨φ, hφ, hT⟩⟩

/-- Extended-real $\Gamma_0(H)$ gradient formulation of `exists_sProx_iff_exists_hasLipschitzGrad`
expressing $\psi$ via `VariationalAnalysis.InGamma0`, `HasGradientAt`, and `LipschitzWith`. -/
theorem exists_sProx_iff_exists_inGamma0_hasGradientAt [CompleteSpace H] (T : H → H) {β : ℝ}
    (hβ : 0 < β) :
    (∃ φ : H → EReal,
        VariationalAnalysis.InGamma0
          (fun y ↦ φ y + ((1 - β : ℝ) : EReal) * VariationalAnalysis.halfNormSq y) ∧
          IsSingleValuedProx φ ∧ T = sProx φ) ↔
      ∃ ψ : H → ℝ, VariationalAnalysis.InGamma0 (fun x ↦ (ψ x : EReal)) ∧
        (∀ x, HasGradientAt ψ (T x) x) ∧ LipschitzWith ⟨β⁻¹, (inv_pos.mpr hβ).le⟩ T := by
  rw [exists_sProx_iff_exists_hasLipschitzGrad T hβ]
  refine ⟨fun ⟨ψ, hψ_conv, hLip⟩ ↦ ⟨ψ, inGamma0_coe_of_hasLipschitzGrad hψ_conv hLip,
    fun x ↦ PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mpr
      (hLip.hasFDerivAt x),
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      rw [dist_eq_norm, dist_eq_norm]; exact hLip.lipschitz x y⟩,
    fun ⟨ψ, hψ_g0, hgrad, hlip⟩ ↦ ?_⟩
  have hconv : ConvexOn ℝ Set.univ ψ := by
    simpa using TauCeti.convexOn_toReal hψ_g0.convex_epigraph hψ_g0.ne_bot
  exact ⟨ψ, hconv, TauCeti.hasLipschitzGrad_iff.mpr ⟨(inv_pos.mpr hβ).le,
    fun x ↦ PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mp (hgrad x),
    fun x y ↦ by
      have hd := (lipschitzWith_iff_dist_le_mul.mp hlip) x y
      rwa [dist_eq_norm, dist_eq_norm] at hd⟩⟩

/-- **Fact 5 (MoL-Grad Denoiser, $\eta \in [0, 1)$ parameterization)**: for every
$\eta \in [0, 1)$, $T = \mathrm{s\text{-}Prox}_\varphi$ with
$\varphi + \frac{\eta}{2}\|\cdot\|^2 \in \Gamma_0(H)$ holds if and only if $T$ is the
$(1 - \eta)^{-1}$-Lipschitz gradient of a Fréchet-differentiable convex function $\psi$ with
$(\psi(\cdot) : \overline{\mathbb{R}}) \in \Gamma_0(H)$. -/
theorem exists_sProx_iff_exists_hasLipschitzGrad_eta [CompleteSpace H] (T : H → H) {η : ℝ}
    (hη : η ∈ Set.Ico (0 : ℝ) 1) :
    (∃ φ : H → EReal,
        VariationalAnalysis.InGamma0
          (fun y ↦ φ y + (η : EReal) * VariationalAnalysis.halfNormSq y) ∧ T = sProx φ) ↔
      ∃ ψ : H → ℝ, VariationalAnalysis.InGamma0 (fun x ↦ (ψ x : EReal)) ∧
        ConvexOn ℝ Set.univ ψ ∧ TauCeti.HasLipschitzGrad (1 - η)⁻¹ ψ T := by
  have hβ : 0 < 1 - η := sub_pos.mpr hη.2
  have hsub : 1 - (1 - η) = η := by ring
  simpa only [hsub] using
    (exists_sProx_iff_exists_hasLipschitzGrad' T hβ).trans
      ⟨fun ⟨ψ, hψ_conv, hLip⟩ ↦ ⟨ψ, inGamma0_coe_of_hasLipschitzGrad hψ_conv hLip, hψ_conv, hLip⟩,
        fun ⟨ψ, _, hψ_conv, hLip⟩ ↦ ⟨ψ, hψ_conv, hLip⟩⟩

/-- **Uniqueness up to an additive constant** for any simultaneous primal-dual pair
$(\varphi, \psi)$ representing the same operator $T$: there exists $c \in \mathbb{R}$ such that
$\varphi = \psi^\star - \frac{1}{2}\|\cdot\|^2 + c$ and
$\psi = (\varphi + \frac{1}{2}\|\cdot\|^2)^\star + c$. -/
theorem exists_const_eq_fenchelConjugate_sub_halfNormSq_of_sProx_of_hasLipschitzGrad
    [CompleteSpace H] {T : H → H} {β : ℝ} (hβ : 0 < β) {φ : H → EReal}
    (hφ : VariationalAnalysis.InGamma0
      (fun y ↦ φ y + ((1 - β : ℝ) : EReal) * VariationalAnalysis.halfNormSq y))
    (hT : T = sProx φ) {ψ : H → ℝ} (hLip : TauCeti.HasLipschitzGrad β⁻¹ ψ T) :
    ∃ c : ℝ,
      (∀ y : H, φ y = TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (ψ x : EReal)) y -
        VariationalAnalysis.halfNormSq y + (c : EReal)) ∧
      (∀ x : H, (ψ x : EReal) = TauCeti.fenchelConjugate (innerₗ H)
        (fun y ↦ φ y + VariationalAnalysis.halfNormSq y) x + (c : EReal)) := by
  obtain ⟨ψ₁, _, hLip₁, hψ₁_ereal, hφ_rec⟩ :=
    exists_convexOn_hasLipschitzGrad_of_sProx hβ hφ hT
  have hd_fderiv : ∀ x : H, HasFDerivAt (ψ - ψ₁) 0 x := fun x ↦ by
    simpa only [sub_self] using (hLip.hasFDerivAt x).sub (hLip₁.hasFDerivAt x)
  have hd_const (x : H) : ψ x - ψ₁ x = ψ 0 - ψ₁ 0 :=
    is_const_of_fderiv_eq_zero (𝕜 := ℝ) (fun z ↦ (hd_fderiv z).differentiableAt)
      (fun z ↦ (hd_fderiv z).fderiv) x 0
  refine ⟨ψ 0 - ψ₁ 0, fun y ↦ ?_, fun x ↦ ?_⟩
  · have hψ_eq : (fun x ↦ (ψ x : EReal)) =
        fun x ↦ (ψ₁ x : EReal) + ((ψ 0 - ψ₁ 0 : ℝ) : EReal) := by
      ext x; rw [← EReal.coe_add, EReal.coe_eq_coe_iff]; linarith [hd_const x]
    rw [congrFun hφ_rec y, hψ_eq, TauCeti.fenchelConjugate_add_const,
      VariationalAnalysis.halfNormSq_apply]
    set A := TauCeti.fenchelConjugate (innerₗ H) (fun x ↦ (ψ₁ x : EReal)) y
    induction A with
    | bot => simp [sub_eq_add_neg]
    | top => rw [EReal.top_sub_coe, EReal.top_sub_coe, EReal.top_sub_coe, EReal.top_add_coe]
    | coe _ => simp only [← EReal.coe_sub, ← EReal.coe_add, EReal.coe_eq_coe_iff]; ring
  · rw [← congrFun hψ₁_ereal x, ← EReal.coe_add, EReal.coe_eq_coe_iff]
    linarith [hd_const x]

/-- Concrete real counterexample ($\mathcal{H} = \mathbb{R}$, $\beta = \frac{1}{2}$, $T =
\mathrm{id}$, $\varphi = 0$, $\psi(x) = \frac{1}{2}x^2 + 1$) showing that arbitrary simultaneous
witnesses $(\varphi, \psi)$ for $T$ satisfy $\varphi = \psi^\star - \frac{1}{2}\|\cdot\|^2 + c$
with a potentially nonzero additive constant $c \ne 0$. -/
theorem exists_sProx_hasLipschitzGrad_ne_fenchelConjugate_sub_halfNormSq :
    let β : ℝ := 2⁻¹
    let T : ℝ → ℝ := id
    let φ : ℝ → EReal := fun _ ↦ 0
    let ψ : ℝ → ℝ := fun x ↦ 2⁻¹ * x ^ 2 + 1
    β ∈ Set.Ioo (0 : ℝ) 1 ∧
      VariationalAnalysis.InGamma0
        (fun y ↦ φ y + ((1 - β : ℝ) : EReal) * VariationalAnalysis.halfNormSq y) ∧
      IsSingleValuedProx φ ∧ T = sProx φ ∧
      ConvexOn ℝ Set.univ ψ ∧ TauCeti.HasLipschitzGrad β⁻¹ ψ T ∧
      φ 0 ≠ TauCeti.fenchelConjugate (innerₗ ℝ) (fun x ↦ (ψ x : EReal)) 0 -
        VariationalAnalysis.halfNormSq (0 : ℝ) := by
  dsimp only
  have hβ : (2⁻¹ : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hg : VariationalAnalysis.InGamma0 (fun y : ℝ ↦ (0 : EReal) +
      ((1 - 2⁻¹ : ℝ) : EReal) * VariationalAnalysis.halfNormSq y) := by
    simpa only [zero_add] using
      VariationalAnalysis.inGamma0_halfNormSq.smul_pos (c := 1 - 2⁻¹) (by norm_num)
  have hsingle : IsSingleValuedProx (fun _ : ℝ ↦ (0 : EReal)) :=
    isSingleValuedProx_of_inGamma0_add (ρ := 1 - 2⁻¹) (by norm_num) hg
  have hT : (id : ℝ → ℝ) = sProx (fun _ : ℝ ↦ (0 : EReal)) := by
    ext x; rw [hsingle.eq_sProx_iff_mem_proxSet, mem_proxSet_iff]
    intro y; simp only [id_eq, sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, EReal.coe_zero, add_zero]
    exact EReal.coe_nonneg.mpr (by positivity)
  have hψ_conv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ 2⁻¹ * x ^ 2 + 1) := by
    convert (TauCeti.convexOn_half_mul_norm_sq (H := ℝ) (L := 1) zero_le_one).add_const 1 using 1
    ext x; simp [Real.norm_eq_abs, sq_abs]
  have hLip : TauCeti.HasLipschitzGrad (2⁻¹ : ℝ)⁻¹ (fun x : ℝ ↦ 2⁻¹ * x ^ 2 + 1) id := by
    refine (TauCeti.hasLipschitzGrad_iff.mpr ⟨zero_le_one, fun x ↦ ?_,
      fun x y ↦ by simp⟩).mono (by norm_num)
    have h := (TauCeti.hasLipschitzGrad_half_mul_norm_sq (H := ℝ) (L := 1)
      zero_le_one).hasFDerivAt x
    have hfun : (fun z : ℝ ↦ 2⁻¹ * z ^ 2 + 1) = fun z : ℝ ↦ (1 / 2) * ‖z‖ ^ 2 + 1 := by
      ext z; simp [Real.norm_eq_abs, sq_abs]
    rw [hfun, id_eq]; simpa only [one_smul] using h.add_const (1 : ℝ)
  have hne : (0 : EReal) ≠ TauCeti.fenchelConjugate (innerₗ ℝ)
      (fun x : ℝ ↦ ((2⁻¹ * x ^ 2 + 1 : ℝ) : EReal)) 0 -
      VariationalAnalysis.halfNormSq (0 : ℝ) := by
    have hconj0 : TauCeti.fenchelConjugate (innerₗ ℝ)
        (fun x : ℝ ↦ ((2⁻¹ * x ^ 2 + 1 : ℝ) : EReal)) 0 ≤ ((-1 : ℝ) : EReal) :=
      TauCeti.fenchelConjugate_le (innerₗ ℝ) fun x ↦ by
        rw [innerₗ_apply_apply, inner_zero_right, EReal.coe_zero, zero_sub, ← EReal.coe_neg,
          EReal.coe_le_coe_iff]
        nlinarith [sq_nonneg x]
    rw [VariationalAnalysis.halfNormSq_zero, sub_zero]
    intro heq; rw [← heq] at hconj0
    exact absurd (EReal.coe_le_coe_iff.mp hconj0) (by norm_num)
  exact ⟨hβ, hg, hsingle, hT, hψ_conv, hLip, hne⟩

end SmoothConvexDuality

end Papers.arxiv_2409_05316
