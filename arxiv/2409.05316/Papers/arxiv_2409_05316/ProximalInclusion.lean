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

public import PaperLib.Optimization.MonotoneOperator.MaximalCyclicMonotone
public import Papers.arxiv_2409_05316.Defs
import PaperLib.Analysis.Convex.BrondstedRockafellar
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Proximal Inclusion, Maximal Cyclic Monotonicity, and Weakly Convex Envelopes

This module formalizes Sections III-A and III-B of Masahiro Yukawa, *"Continuous Relaxation of
Discontinuous Shrinkage Operator: Proximal Inclusion and Conversion"*, `arXiv:2409.05316v4`
(`paper_ojsp_accept.tex`, *IEEE Open Journal of Signal Processing*, 2025), under standard Lean
axioms:

- **Convex subdifferentials and $1$-weakly-convex proximity operators**: equivalence between
  $T = \partial \psi$ ($\psi \in \Gamma_0(\mathcal{H})$) and $T = \mathbf{Prox}_\varphi$
  ($\varphi + \frac{1}{2}\|\cdot\|^2 \in \Gamma_0(\mathcal{H})$), mutual conjugate inversion
  $\varphi = \psi^\star - \frac{1}{2}\|\cdot\|^2 \iff
  \psi = (\varphi + \frac{1}{2}\|\cdot\|^2)^\star$ (unique up to an additive real constant), and
  characterization of maximally cyclically monotone operators via Rockafellar's theorem.
- **Proximal inclusion and the $1$-weakly-convex envelope**: for proper $f$ with proper
  $(f + \frac{1}{2}\|\cdot\|^2)^\star$, $\widetilde{f} + \frac{1}{2}\|\cdot\|^2 \in
  \Gamma_0(\mathcal{H})$, $\widetilde{f}$ is the largest lower-semicontinuous $1$-weakly-convex
  minorant of $f$, and $\mathbf{Prox}_f(x) \subseteq \mathbf{Prox}_{\widetilde{f}}(x)$ holds
  pointwise (transferring selections of $\mathbf{Prox}_f$ to $\mathbf{Prox}_{\widetilde{f}}$).
- **Weak-convexity trichotomy and boundary behavior**: maximal cyclic monotonicity for
  $\varrho \le 1$, single-valued $(1 - \varrho)^{-1}$-Lipschitz $\mathrm{s\text{-}Prox}_f$ for
  $\varrho < 1$, failure of maximal monotonicity (`¬ IsMaximalMonotone (proxSet f)`) and
  existential strict proximal inclusion via the two-parameter Brøndsted–Rockafellar theorem when
  $f + \frac{1}{2}\|\cdot\|^2 \notin \Gamma_0(\mathcal{H})$, and emptiness of $\mathbf{Prox}_f$
  when $(f + \frac{1}{2}\|\cdot\|^2)^\star$ is improper.

## Main declarations

- `inGamma0_fenchelConjugate_sub_add_halfNormSq`,
  `exists_subdifferential_inGamma0_iff_exists_proxSet`,
  `subdifferential_eq_proxSet_fenchelConjugate_sub`,
  `proxSet_eq_subdifferential_fenchelConjugate_add`, `eq_fenchelConjugate_sub_halfNormSq_iff`,
  `exists_add_const_of_subdifferential_eq_proxSet`,
  `exists_proxSet_inGamma0_iff_isMaximalCyclicallyMonotone`
- `inGamma0_weaklyConvexEnv_add_halfNormSq`, `proxSet_subset_proxSet_weaklyConvexEnv`,
  `weaklyConvexEnv_le`, `le_weaklyConvexEnv_of_lowerSemicontinuous_isWeaklyConvexExt`,
  `IsSelection.proxSet_weaklyConvexEnv`, `proxSet_eq_empty_of_not_isProperPotential_conjugate`,
  `weaklyConvexEnv_eq_self_iff_inGamma0`, `isMaximalCyclicallyMonotone_proxSet_weaklyConvexEnv`
- `isMaximalCyclicallyMonotone_proxSet_of_le_one`,
  `isMaximalCyclicallyMonotone_and_lipschitzWith_sProx_of_lt_one`,
  `not_isMaximalCyclicallyMonotone_proxSet`, `not_isMaximalMonotone_proxSet`,
  `not_isMaximalMonotone_of_exists_ssubset`, `exists_ssubset_proxSet_weaklyConvexEnv`,
  `not_isMaximalCyclicallyMonotone_and_exists_ssubset_of_gt_one`,
  `not_isMaximalMonotone_and_exists_ssubset_of_gt_one`,
  `exists_ssubset_and_not_isMaximalMonotone_of_gt_one`, `cappedQuadCap`,
  `corollary_1b_pointwise_strict_counterexample`,
  `corollary_1b_nonminimal_modulus_counterexample`

## Source correspondence

Read against `paper_ojsp_accept.tex` (`arXiv:2409.05316v4`, Sections III-A and III-B, lines
760–1104): Proposition 1, Remark 1, Theorem 1, Corollary 1, and Remark 2.

## Formalization Notes

1. Proposition 1 (`paper_ojsp_accept.tex`, lines 796–798, `arXiv:2409.05316v4`): arbitrary
   simultaneous witnesses $(\psi, \varphi)$ satisfy
   $\varphi = \psi^\star - \frac{1}{2}\|\cdot\|^2 + c$ for some $c \in \mathbb{R}$
   (`exists_add_const_of_subdifferential_eq_proxSet`; counterexample in
   `exists_subdifferential_eq_proxSet_ne_fenchelConjugate_sub`).
2. Corollary 1(2) (`paper_ojsp_accept.tex`, lines 1051–1065, `arXiv:2409.05316v4`):
   `not_isMaximalMonotone_proxSet` and `exists_ssubset_proxSet_weaklyConvexEnv` establish
   existential strict inclusion and non-maximal-monotonicity without Assumption (ii), confirming
   the footnote in Corollary 1(2); companion witnesses for why non-minimal $\varrho > 1$ or
   pointwise strict inclusion at every $x \in \mathcal{H}$ fails are recorded in
   `corollary_1b_nonminimal_modulus_counterexample` and
   `corollary_1b_pointwise_strict_counterexample`.
-/

public section

open scoped NNReal RealInnerProductSpace

namespace Papers.arxiv_2409_05316

open MonotoneOperator (IsMaximalCyclicallyMonotone opInv)
open TauCeti (fenchelConjugate subdifferential)
open VariationalAnalysis (InGamma0 IsProperPotential halfNormSq)

/-! ### Private extended-real and semicontinuity helpers -/

private lemma add_halfNormSq_sub_halfNormSq {E : Type*} [Norm E] (a : EReal) (x : E) :
    a + halfNormSq x - halfNormSq x = a := by
  rw [VariationalAnalysis.halfNormSq_apply]; induction a with
  | bot => simp [sub_eq_add_neg] | top => rw [EReal.top_add_coe, EReal.top_sub_coe]
  | coe _ => simp only [← EReal.coe_add, ← EReal.coe_sub]; congr 1; ring

private lemma sub_halfNormSq_add_halfNormSq {E : Type*} [Norm E] (a : EReal) (x : E) :
    a - halfNormSq x + halfNormSq x = a := by
  rw [VariationalAnalysis.halfNormSq_apply]; induction a with
  | bot => simp [sub_eq_add_neg] | top => rw [EReal.top_sub_coe, EReal.top_add_coe]
  | coe _ => simp only [← EReal.coe_sub, ← EReal.coe_add]; congr 1; ring

private lemma add_coe_sub_coe_sub_coe_add_coe (a : EReal) (r c : ℝ) :
    (a + (r : EReal) - (c : EReal)) - (r : EReal) + (c : EReal) = a := by
  induction a with
  | bot => simp [sub_eq_add_neg]
  | top => rw [EReal.top_add_coe, EReal.top_sub_coe, EReal.top_sub_coe, EReal.top_add_coe]
  | coe _ => simp only [← EReal.coe_add, ← EReal.coe_sub]; congr 1; ring

private lemma add_coe_add_coe (a : EReal) (r s : ℝ) :
    a + (r : EReal) + (s : EReal) = a + ((r + s : ℝ) : EReal) := by
  induction a with
  | bot => simp | top => rw [EReal.top_add_coe, EReal.top_add_coe, EReal.top_add_coe]
  | coe _ => simp only [← EReal.coe_add]; congr 1; ring

private lemma isProperPotential_add_halfNormSq_iff {E : Type*} [Norm E] {f : E → EReal} :
    IsProperPotential (fun x ↦ f x + halfNormSq x) ↔ IsProperPotential f := by
  simp only [VariationalAnalysis.isProperPotential_iff, VariationalAnalysis.halfNormSq_apply]
  exact ⟨fun ⟨hb, x₀, ht⟩ ↦ ⟨fun z hz ↦ hb z (by rw [hz, EReal.bot_add]),
    x₀, fun hx₀ ↦ ht (by rw [hx₀, EReal.top_add_coe])⟩,
    fun ⟨hb, x₀, ht⟩ ↦ ⟨fun z ↦ EReal.add_ne_bot_iff.mpr ⟨hb z, EReal.coe_ne_bot _⟩,
    x₀, EReal.add_ne_top ht (EReal.coe_ne_top _)⟩⟩

private lemma lsc_add_halfNormSq {E : Type*} [SeminormedAddCommGroup E] {f : E → EReal}
    (hf : LowerSemicontinuous f) : LowerSemicontinuous (fun x ↦ f x + halfNormSq x) := by
  simp_rw [VariationalAnalysis.halfNormSq_apply]
  exact hf.add' (continuous_coe_real_ereal.comp
    (continuous_const.mul (continuous_norm.pow 2))).lowerSemicontinuous fun x ↦
    EReal.continuousAt_add (.inr (EReal.coe_ne_bot _)) (.inr (EReal.coe_ne_top _))

private lemma inGamma0_fenchelConjugate_of_isProperPotential {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {g : H → EReal}
    (hconj : IsProperPotential (fenchelConjugate (innerₗ H) g)) :
    InGamma0 (fenchelConjugate (innerₗ H) g) :=
  VariationalAnalysis.inGamma0_iff.mpr ⟨hconj,
    TauCeti.lowerSemicontinuous_fenchelConjugate_innerₗ g,
    TauCeti.convex_epigraph_fenchelConjugate (innerₗ H) g⟩

/-! ### 1. Convex subdifferentials, weakly convex proximity operators, and maximal cyclic
monotonicity (Proposition 1 & Remark 1) -/

section SubdifferentialProxDuality
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- For $\psi \in \Gamma_0(H)$, the shifted conjugate potential
$\varphi = \psi^\star - \frac{1}{2}\|\cdot\|^2$ satisfies
$\varphi + \frac{1}{2}\|\cdot\|^2 \in \Gamma_0(H)$. -/
theorem inGamma0_fenchelConjugate_sub_add_halfNormSq {ψ : H → EReal} (hψ : InGamma0 ψ) :
    InGamma0 (fun y ↦ (fenchelConjugate (innerₗ H) ψ y - halfNormSq y) + halfNormSq y) := by
  simpa only [sub_halfNormSq_add_halfNormSq] using hψ.fenchelConjugate

/-- For $\psi \in \Gamma_0(H)$, the convex subdifferential $\partial \psi$ coincides with the
proximity operator $\mathbf{Prox}_{\psi^\star - \frac{1}{2}\|\cdot\|^2}$. -/
theorem subdifferential_eq_proxSet_fenchelConjugate_sub {ψ : H → EReal} (hψ : InGamma0 ψ) :
    subdifferential (innerₗ H) ψ =
      proxSet (fun y ↦ fenchelConjugate (innerₗ H) ψ y - halfNormSq y) := by
  have hφ_g0 := inGamma0_fenchelConjugate_sub_add_halfNormSq hψ
  have hφ_prop := isProperPotential_add_halfNormSq_iff.mp hφ_g0.isProperPotential
  have hsum : (fun y ↦ (fenchelConjugate (innerₗ H) ψ y - halfNormSq y) + halfNormSq y) =
      fenchelConjugate (innerₗ H) ψ := funext fun y ↦ sub_halfNormSq_add_halfNormSq _ y
  rw [proxSet_eq_opInv_subdifferential hφ_prop, hsum,
    ← opInv_subdifferential_eq_subdifferential_fenchelConjugate hψ, MonotoneOperator.opInv_opInv]

/-- If $\varphi + \frac{1}{2}\|\cdot\|^2 \in \Gamma_0(H)$, then $\mathbf{Prox}_\varphi$ coincides
with $\partial((\varphi + \frac{1}{2}\|\cdot\|^2)^\star)$. -/
theorem proxSet_eq_subdifferential_fenchelConjugate_add {φ : H → EReal}
    (hφ : InGamma0 (fun y ↦ φ y + halfNormSq y)) :
    proxSet φ = subdifferential (innerₗ H)
      (fenchelConjugate (innerₗ H) (fun y ↦ φ y + halfNormSq y)) := by
  have hprop := isProperPotential_add_halfNormSq_iff.mp hφ.isProperPotential
  rw [proxSet_eq_opInv_subdifferential hprop,
    opInv_subdifferential_eq_subdifferential_fenchelConjugate hφ]

/-- **Equivalence between $\Gamma_0(H)$ subdifferentials and $1$-weakly-convex proximity
operators**: $T = \partial \psi$ for some $\psi \in \Gamma_0(H)$ if and only if
$T = \mathbf{Prox}_\varphi$ for some $\varphi$ with
$\varphi + \frac{1}{2}\|\cdot\|^2 \in \Gamma_0(H)$. -/
theorem exists_subdifferential_inGamma0_iff_exists_proxSet (T : H → Set H) :
    (∃ ψ : H → EReal, InGamma0 ψ ∧ T = subdifferential (innerₗ H) ψ) ↔
      (∃ φ : H → EReal, InGamma0 (fun y ↦ φ y + halfNormSq y) ∧ T = proxSet φ) :=
  ⟨fun ⟨_, hψ, hT⟩ ↦ ⟨_, inGamma0_fenchelConjugate_sub_add_halfNormSq hψ,
    hT.trans (subdifferential_eq_proxSet_fenchelConjugate_sub hψ)⟩,
   fun ⟨_, hφ, hT⟩ ↦ ⟨_, hφ.fenchelConjugate,
    hT.trans (proxSet_eq_subdifferential_fenchelConjugate_add hφ)⟩⟩

/-- Mutual Legendre–Fenchel inversion between $\psi \in \Gamma_0(H)$ and $\varphi$ satisfying
$\varphi + \frac{1}{2}\|\cdot\|^2 \in \Gamma_0(H)$:
$\varphi = \psi^\star - \frac{1}{2}\|\cdot\|^2 \iff
\psi = (\varphi + \frac{1}{2}\|\cdot\|^2)^\star$. -/
theorem eq_fenchelConjugate_sub_halfNormSq_iff {ψ φ : H → EReal} (hψ : InGamma0 ψ)
    (hφ : InGamma0 (fun y ↦ φ y + halfNormSq y)) :
    (φ = fun y ↦ fenchelConjugate (innerₗ H) ψ y - halfNormSq y) ↔
      ψ = fenchelConjugate (innerₗ H) (fun y ↦ φ y + halfNormSq y) := by
  refine ⟨fun h ↦ ?_, fun h ↦ funext fun y ↦ ?_⟩
  · have hsum : (fun y ↦ φ y + halfNormSq y) = fenchelConjugate (innerₗ H) ψ :=
      funext fun y ↦ by rw [h, sub_halfNormSq_add_halfNormSq]
    rw [hsum, hψ.biconjugate_eq]
  · rw [h, congrFun hφ.biconjugate_eq y, add_halfNormSq_sub_halfNormSq]

/-- Any pair $(\psi, \varphi)$ with $\psi \in \Gamma_0(H)$,
$\varphi + \frac{1}{2}\|\cdot\|^2 \in \Gamma_0(H)$, and $\partial \psi = \mathbf{Prox}_\varphi$
satisfies $\varphi = \psi^\star - \frac{1}{2}\|\cdot\|^2 + c$ and
$\psi = (\varphi + \frac{1}{2}\|\cdot\|^2)^\star + c$ for a common real constant $c$. -/
theorem exists_add_const_of_subdifferential_eq_proxSet {ψ φ : H → EReal} (hψ : InGamma0 ψ)
    (hφ : InGamma0 (fun y ↦ φ y + halfNormSq y))
    (heq : subdifferential (innerₗ H) ψ = proxSet φ) :
    ∃ c : ℝ,
      φ = (fun y ↦ fenchelConjugate (innerₗ H) ψ y - halfNormSq y + (c : EReal)) ∧
      ψ = fun x ↦ fenchelConjugate (innerₗ H) (fun y ↦ φ y + halfNormSq y) x + (c : EReal) := by
  rw [proxSet_eq_subdifferential_fenchelConjugate_add hφ] at heq
  obtain ⟨c, hc⟩ :=
    (MonotoneOperator.subdifferential_eq_iff_exists_add_const hψ hφ.fenchelConjugate).mp heq
  refine ⟨c, funext fun y ↦ ?_, hc⟩
  rw [hc, TauCeti.fenchelConjugate_add_const, congrFun hφ.biconjugate_eq y,
    VariationalAnalysis.halfNormSq_apply]
  exact (add_coe_sub_coe_sub_coe_add_coe (φ y) _ c).symm

/-- Concrete witness on $\mathbb{R}$ ($\psi(x) = \frac{1}{2}x^2 + 1$, $\varphi = 0$) showing that
simultaneous potentials satisfying $\partial \psi = \mathbf{Prox}_\varphi$ need not satisfy
$\varphi = \psi^\star - \frac{1}{2}\|\cdot\|^2$ with zero additive constant. -/
theorem exists_subdifferential_eq_proxSet_ne_fenchelConjugate_sub :
    let ψ : ℝ → EReal := fun x ↦ halfNormSq x + (1 : EReal)
    let φ : ℝ → EReal := fun _ ↦ 0
    InGamma0 ψ ∧ InGamma0 (fun y ↦ φ y + halfNormSq y) ∧
      subdifferential (innerₗ ℝ) ψ = proxSet φ ∧
      φ 0 ≠ fenchelConjugate (innerₗ ℝ) ψ 0 - halfNormSq (0 : ℝ) := by
  dsimp only
  have hψ : InGamma0 (fun x : ℝ ↦ halfNormSq x + ((1 : ℝ) : EReal)) :=
    VariationalAnalysis.inGamma0_halfNormSq.add_const 1
  have hφ : InGamma0 (fun y : ℝ ↦ (0 : EReal) + halfNormSq y) := by
    simpa only [zero_add] using (VariationalAnalysis.inGamma0_halfNormSq (E := ℝ))
  have heq : subdifferential (innerₗ ℝ) (fun x : ℝ ↦ halfNormSq x + ((1 : ℝ) : EReal)) =
      proxSet (fun _ : ℝ ↦ (0 : EReal)) := by
    rw [MonotoneOperator.subdifferential_add_const,
      proxSet_eq_subdifferential_fenchelConjugate_add hφ]
    simp only [zero_add, VariationalAnalysis.fenchelConjugate_halfNormSq]
  have hne : (0 : EReal) ≠ fenchelConjugate (innerₗ ℝ)
      (fun x : ℝ ↦ halfNormSq x + ((1 : ℝ) : EReal)) 0 - halfNormSq (0 : ℝ) := by
    rw [TauCeti.fenchelConjugate_add_const, VariationalAnalysis.fenchelConjugate_halfNormSq,
      VariationalAnalysis.halfNormSq_zero, zero_sub, sub_zero]
    exact ne_of_gt (EReal.coe_lt_coe_iff.mpr (by norm_num : (-1 : ℝ) < 0))
  exact ⟨by simpa using hψ, hφ, by simpa using heq, by simpa using hne⟩

/-- **Characterization of maximal cyclic monotonicity via $1$-weakly-convex proximity operators**:
$T : H \to \mathcal{P}(H)$ is maximally cyclically monotone if and only if
$T = \mathbf{Prox}_\varphi$ for some $\varphi$ with
$\varphi + \frac{1}{2}\|\cdot\|^2 \in \Gamma_0(H)$. -/
theorem exists_proxSet_inGamma0_iff_isMaximalCyclicallyMonotone (T : H → Set H) :
    (∃ φ : H → EReal, InGamma0 (fun y ↦ φ y + halfNormSq y) ∧ T = proxSet φ) ↔
      IsMaximalCyclicallyMonotone T := by
  rw [← exists_subdifferential_inGamma0_iff_exists_proxSet,
    MonotoneOperator.isMaximalCyclicallyMonotone_iff_exists_inGamma0_subdifferential_eq]

end SubdifferentialProxDuality

/-! ### 2. Proximal inclusion and the $1$-weakly-convex envelope (Theorem 1) -/

section ProximalInclusionTheorem
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Shifted biconjugate identity
$\widetilde{f}(x) + \frac{1}{2}\|x\|^2 = (f + \frac{1}{2}\|\cdot\|^2)^{\star\star}(x)$. -/
theorem weaklyConvexEnv_add_halfNormSq (f : H → EReal) (x : H) :
    weaklyConvexEnv f x + halfNormSq x =
      fenchelConjugate (innerₗ H)
        (fenchelConjugate (innerₗ H) (fun y ↦ f y + halfNormSq y)) x := by
  rw [weaklyConvexEnv_apply, sub_halfNormSq_add_halfNormSq]

/-- Pointwise minorization $\widetilde{f}(x) \le f(x)$ for every $f : H \to \overline{\mathbb{R}}$
and $x \in H$. -/
theorem weaklyConvexEnv_le (f : H → EReal) (x : H) : weaklyConvexEnv f x ≤ f x := by
  have hbiconj : fenchelConjugate (innerₗ H)
      (fenchelConjugate (innerₗ H) (fun y ↦ f y + halfNormSq y)) x ≤ f x + halfNormSq x := by
    simpa only [flip_innerₗ] using
      TauCeti.fenchelConjugate_flip_fenchelConjugate_le (innerₗ H) (fun y ↦ f y + halfNormSq y) x
  have hsub := EReal.sub_le_sub hbiconj (le_refl (halfNormSq x))
  rwa [← weaklyConvexEnv_apply, add_halfNormSq_sub_halfNormSq] at hsub

/-- When $(f + \frac{1}{2}\|\cdot\|^2)^\star$ is proper on a real Hilbert space,
$\widetilde{f} + \frac{1}{2}\|\cdot\|^2$ belongs to $\Gamma_0(H)$. -/
theorem inGamma0_weaklyConvexEnv_add_halfNormSq [CompleteSpace H] {f : H → EReal}
    (hconj : IsProperPotential (fenchelConjugate (innerₗ H) (fun y ↦ f y + halfNormSq y))) :
    InGamma0 (fun y ↦ weaklyConvexEnv f y + halfNormSq y) := by
  simpa only [weaklyConvexEnv_add_halfNormSq] using
    (inGamma0_fenchelConjugate_of_isProperPotential hconj).fenchelConjugate

/-- Properness of $\widetilde{f}$ when $(f + \frac{1}{2}\|\cdot\|^2)^\star$ is proper. -/
theorem isProperPotential_weaklyConvexEnv [CompleteSpace H] {f : H → EReal}
    (hconj : IsProperPotential (fenchelConjugate (innerₗ H) (fun y ↦ f y + halfNormSq y))) :
    IsProperPotential (weaklyConvexEnv f) :=
  isProperPotential_add_halfNormSq_iff.mp
    (inGamma0_weaklyConvexEnv_add_halfNormSq hconj).isProperPotential

/-- Lower semicontinuity of $\widetilde{f}$ when $(f + \frac{1}{2}\|\cdot\|^2)^\star$ is
proper. -/
theorem lowerSemicontinuous_weaklyConvexEnv [CompleteSpace H] {f : H → EReal}
    (hconj : IsProperPotential (fenchelConjugate (innerₗ H) (fun y ↦ f y + halfNormSq y))) :
    LowerSemicontinuous (weaklyConvexEnv f) :=
  ((inGamma0_add_halfNormSq_iff (E := H) (f := weaklyConvexEnv f)).mp
    (inGamma0_weaklyConvexEnv_add_halfNormSq hconj)).2.1

/-- $1$-weak convexity of $\widetilde{f}$ when $(f + \frac{1}{2}\|\cdot\|^2)^\star$ is proper. -/
theorem isWeaklyConvexExt_one_weaklyConvexEnv [CompleteSpace H] {f : H → EReal}
    (hconj : IsProperPotential (fenchelConjugate (innerₗ H) (fun y ↦ f y + halfNormSq y))) :
    IsWeaklyConvexExt 1 (weaklyConvexEnv f) :=
  ((inGamma0_add_halfNormSq_iff (E := H) (f := weaklyConvexEnv f)).mp
    (inGamma0_weaklyConvexEnv_add_halfNormSq hconj)).2.2

/-- **Envelope maximality**: $\widetilde{f}$ dominates every lower-semicontinuous
$1$-weakly-convex minorant $h : H \to (-\infty, +\infty]$ satisfying $h \le f$. -/
theorem le_weaklyConvexEnv_of_lowerSemicontinuous_isWeaklyConvexExt [CompleteSpace H]
    {f h : H → EReal} (hh_bot : ∀ x, h x ≠ ⊥) (hh_lsc : LowerSemicontinuous h)
    (hh_wc : IsWeaklyConvexExt 1 h) (hle : ∀ x, h x ≤ f x) (x : H) :
    h x ≤ weaklyConvexEnv f x := by
  let H₁ : H → EReal := fun y ↦ h y + halfNormSq y
  let G₁ : H → EReal := fun y ↦ f y + halfNormSq y
  have hH₁_conv : Convex ℝ {p : H × ℝ | H₁ p.1 ≤ (p.2 : EReal)} := by
    simpa only [H₁, EReal.coe_one, one_mul] using isWeaklyConvexExt_iff.mp hh_wc
  have hH₁_bot (y : H) : H₁ y ≠ ⊥ :=
    EReal.add_ne_bot_iff.mpr ⟨hh_bot y, VariationalAnalysis.halfNormSq_ne_bot y⟩
  have hH₁_biconj := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    hH₁_conv (lsc_add_halfNormSq hh_lsc) hH₁_bot
  have hHG : H₁ ≤ G₁ := fun y ↦ add_le_add_left (hle y) (halfNormSq y)
  have hbiconj_le : H₁ x ≤ fenchelConjugate (innerₗ H) (fenchelConjugate (innerₗ H) G₁) x := by
    rw [← congrFun hH₁_biconj x]
    exact TauCeti.fenchelConjugate_antitone (innerₗ H)
      (TauCeti.fenchelConjugate_antitone (innerₗ H) hHG) x
  have hsub := EReal.sub_le_sub hbiconj_le (le_refl (halfNormSq x))
  rwa [add_halfNormSq_sub_halfNormSq, ← weaklyConvexEnv_apply] at hsub

/-- **Proximal inclusion**: for every proper $f : H \to \overline{\mathbb{R}}$ whose shifted
conjugate $(f + \frac{1}{2}\|\cdot\|^2)^\star$ is proper, $\mathbf{Prox}_f(x) \subseteq
\mathbf{Prox}_{\widetilde{f}}(x)$ holds at every $x \in H$. -/
theorem proxSet_subset_proxSet_weaklyConvexEnv [CompleteSpace H] {f : H → EReal}
    (hf : IsProperPotential f)
    (hconj : IsProperPotential (fenchelConjugate (innerₗ H) (fun y ↦ f y + halfNormSq y)))
    (x : H) : proxSet f x ⊆ proxSet (weaklyConvexEnv f) x := by
  intro p hp
  let g : H → EReal := fun y ↦ f y + halfNormSq y
  have hp_inv : p ∈ opInv (subdifferential (innerₗ H) g) x := by
    rwa [← congrFun (proxSet_eq_opInv_subdifferential hf) x]
  have hp_star := opInv_subdifferential_subset_subdifferential_fenchelConjugate g x hp_inv
  have hg_star := inGamma0_fenchelConjugate_of_isProperPotential hconj
  have hx_biconj := hg_star.mem_subdifferential_fenchelConjugate_iff.mpr hp_star
  rw [← funext (weaklyConvexEnv_add_halfNormSq f)] at hx_biconj
  rw [congrFun (proxSet_eq_opInv_subdifferential (isProperPotential_weaklyConvexEnv hconj)) x,
    MonotoneOperator.mem_opInv_iff]
  exact hx_biconj

/-- Nonemptiness of $\mathbf{Prox}_f(x)$ at even one point $x \in H$ for proper $f$ automatically
forces $(f + \frac{1}{2}\|\cdot\|^2)^\star$ to be proper. -/
theorem isProperPotential_fenchelConjugate_of_nonempty_proxSet {f : H → EReal}
    (hf : IsProperPotential f) {x : H} (hne : (proxSet f x).Nonempty) :
    IsProperPotential (fenchelConjugate (innerₗ H) (fun y ↦ f y + halfNormSq y)) := by
  let g : H → EReal := fun y ↦ f y + halfNormSq y
  obtain ⟨z₀, hz₀⟩ := (isProperPotential_add_halfNormSq_iff.mpr hf).exists_ne_top
  obtain ⟨p, hp⟩ := hne
  rw [congrFun (proxSet_eq_opInv_subdifferential hf) x] at hp
  have hp_star := opInv_subdifferential_subset_subdifferential_fenchelConjugate g x hp
  exact VariationalAnalysis.isProperPotential_iff.mpr
    ⟨TauCeti.fenchelConjugate_ne_bot (innerₗ H) hz₀,
      x, TauCeti.ne_top_of_mem_subdifferential (innerₗ H) hp_star⟩

/-- Existence of a global selection $U$ of $\mathbf{Prox}_f$ for proper $f$ automatically ensures
properness of $(f + \frac{1}{2}\|\cdot\|^2)^\star$. -/
theorem IsSelection.isProperPotential_fenchelConjugate {U : H → H} {f : H → EReal}
    (hU : IsSelection U (proxSet f)) (hf : IsProperPotential f) :
    IsProperPotential (fenchelConjugate (innerₗ H) (fun y ↦ f y + halfNormSq y)) :=
  isProperPotential_fenchelConjugate_of_nonempty_proxSet hf ⟨U 0, hU.mem 0⟩

/-- **Selection transfer to the $1$-weakly-convex envelope**: every single-valued selection $U$ of
$\mathbf{Prox}_f$ for a proper function $f$ is also a selection of
$\mathbf{Prox}_{\widetilde{f}}$. -/
theorem IsSelection.proxSet_weaklyConvexEnv [CompleteSpace H] {U : H → H} {f : H → EReal}
    (hU : IsSelection U (proxSet f)) (hf : IsProperPotential f) :
    IsSelection U (proxSet (weaklyConvexEnv f)) :=
  hU.mono (proxSet_subset_proxSet_weaklyConvexEnv hf (hU.isProperPotential_fenchelConjugate hf))

end ProximalInclusionTheorem

/-! ### 3. Boundary cases and envelope properties (Remark 2) -/

section ProximalInclusionRemarks
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- When $f$ is proper and $(f + \frac{1}{2}\|\cdot\|^2)^\star$ fails to be proper, both
$\partial((f + \frac{1}{2}\|\cdot\|^2)^\star)(x)$ and $\mathbf{Prox}_f(x)$ are empty for every
$x \in H$. -/
theorem proxSet_eq_empty_of_not_isProperPotential_conjugate {f : H → EReal}
    (hf : IsProperPotential f)
    (hnot : ¬ IsProperPotential (fenchelConjugate (innerₗ H) (fun y ↦ f y + halfNormSq y)))
    (x : H) :
    subdifferential (innerₗ H) (fenchelConjugate (innerₗ H) (fun y ↦ f y + halfNormSq y)) x = ∅ ∧
      proxSet f x = ∅ := by
  let g : H → EReal := fun y ↦ f y + halfNormSq y
  obtain ⟨z₀, hz₀⟩ := (isProperPotential_add_halfNormSq_iff.mpr hf).exists_ne_top
  have hne_bot := TauCeti.fenchelConjugate_ne_bot (innerₗ H) (f := g) hz₀
  have htop : fenchelConjugate (innerₗ H) g x = ⊤ := by_contra fun hne_top ↦
    hnot (VariationalAnalysis.isProperPotential_iff.mpr ⟨hne_bot, x, hne_top⟩)
  have hsub_empty := TauCeti.subdifferential_eq_empty_of_eq_top (innerₗ H) htop
  refine ⟨hsub_empty, Set.eq_empty_of_subset ?_ hsub_empty⟩
  rw [congrFun (proxSet_eq_opInv_subdifferential hf) x]
  exact opInv_subdifferential_subset_subdifferential_fenchelConjugate g x

/-- Concrete real witness $f(x) = -x^2$ where $f$ is proper, $(f + \frac{1}{2}\|\cdot\|^2)^\star$
is identically $+\infty$ (hence improper), and $\mathbf{Prox}_f(x) = \emptyset$ for all
$x \in \mathbb{R}$. -/
theorem neg_sq_not_isProperPotential_conjugate_and_proxSet_empty :
    let f : ℝ → EReal := fun x ↦ ((-x ^ 2 : ℝ) : EReal)
    IsProperPotential f ∧
      ¬ IsProperPotential (fenchelConjugate (innerₗ ℝ) (fun y ↦ f y + halfNormSq y)) ∧
      ∀ x : ℝ, proxSet f x = ∅ := by
  dsimp only
  let f : ℝ → EReal := fun x ↦ ((-x ^ 2 : ℝ) : EReal)
  let g : ℝ → EReal := fun y ↦ f y + halfNormSq y
  have hf : IsProperPotential f := VariationalAnalysis.isProperPotential_iff.mpr
    ⟨fun _ ↦ EReal.coe_ne_bot _, 0, EReal.coe_ne_top _⟩
  have hconj_top (u : ℝ) : fenchelConjugate (innerₗ ℝ) g u = ⊤ := by
    have hz₀ : g 0 ≠ ⊤ := by simp [g, f]
    cases hcu : fenchelConjugate (innerₗ ℝ) g u using EReal.rec with
    | top => rfl
    | bot => exact absurd hcu (TauCeti.fenchelConjugate_ne_bot (innerₗ ℝ) (f := g) hz₀ u)
    | coe M =>
      exfalso
      let t : ℝ := |M| + u ^ 2 + 2; let y : ℝ := -u + t
      have hle := TauCeti.sub_le_fenchelConjugate (innerₗ ℝ) g y u
      rw [hcu, innerₗ_apply_apply, real_inner_eq_re_inner ℝ, RCLike.inner_apply, conj_trivial,
        RCLike.re_to_real] at hle
      dsimp only [g, f] at hle
      rw [VariationalAnalysis.halfNormSq_apply, Real.norm_eq_abs, sq_abs,
        ← EReal.coe_add, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hle
      have ht_ge : 2 ≤ t := by dsimp [t]; linarith [abs_nonneg M, sq_nonneg u]
      have hy_eq : u * y - (-y ^ 2 + 2⁻¹ * y ^ 2) = 2⁻¹ * t ^ 2 - 2⁻¹ * u ^ 2 := by
        dsimp [y]; ring
      nlinarith [le_abs_self M]
  have hnot : ¬ IsProperPotential (fenchelConjugate (innerₗ ℝ) g) := by
    rw [VariationalAnalysis.isProperPotential_iff]; rintro ⟨_, u₀, hu₀⟩; exact hu₀ (hconj_top u₀)
  exact ⟨hf, hnot, fun x ↦ (proxSet_eq_empty_of_not_isProperPotential_conjugate hf hnot x).2⟩

/-- For a proper function $f : H \to \overline{\mathbb{R}}$ on a real Hilbert space,
$\widetilde{f} = f$ holds if and only if $f + \frac{1}{2}\|\cdot\|^2 \in \Gamma_0(H)$. -/
theorem weaklyConvexEnv_eq_self_iff_inGamma0 [CompleteSpace H] {f : H → EReal}
    (hf : IsProperPotential f) :
    weaklyConvexEnv f = f ↔ InGamma0 (fun y ↦ f y + halfNormSq y) := by
  rw [inGamma0_iff_biconjugate_eq (isProperPotential_add_halfNormSq_iff.mpr hf)]
  exact ⟨fun heq ↦ funext fun x ↦ by rw [← weaklyConvexEnv_add_halfNormSq, heq],
    fun hbiconj ↦ funext fun x ↦ by
      rw [weaklyConvexEnv_apply, congrFun hbiconj x, add_halfNormSq_sub_halfNormSq]⟩

/-- Whenever $(f + \frac{1}{2}\|\cdot\|^2)^\star$ is proper on a real Hilbert space,
$\mathbf{Prox}_{\widetilde{f}}$ is maximally cyclically monotone. -/
theorem isMaximalCyclicallyMonotone_proxSet_weaklyConvexEnv [CompleteSpace H] {f : H → EReal}
    (hconj : IsProperPotential (fenchelConjugate (innerₗ H) (fun y ↦ f y + halfNormSq y))) :
    IsMaximalCyclicallyMonotone (proxSet (weaklyConvexEnv f)) :=
  (exists_proxSet_inGamma0_iff_isMaximalCyclicallyMonotone _).mp
    ⟨weaklyConvexEnv f, inGamma0_weaklyConvexEnv_add_halfNormSq hconj, rfl⟩

end ProximalInclusionRemarks

/-! ### 4. Weak-convexity regime trichotomy and sharp counterexamples (Corollary 1) -/

section WeakConvexityTrichotomy
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- **Subcritical and critical regime ($\varrho \le 1$)**: if
$f + \frac{\varrho}{2}\|\cdot\|^2 \in \Gamma_0(H)$ with $\varrho \le 1$, then $\mathbf{Prox}_f$ is
maximally cyclically monotone. -/
theorem isMaximalCyclicallyMonotone_proxSet_of_le_one {f : H → EReal} {ρ : ℝ} (hρ : ρ ≤ 1)
    (hf : InGamma0 (fun y ↦ f y + (ρ : EReal) * halfNormSq y)) :
    IsMaximalCyclicallyMonotone (proxSet f) := by
  have hg1 : InGamma0 (fun y ↦ f y + halfNormSq y) := by
    convert hf.add_coe_mul_halfNormSq (sub_nonneg.mpr hρ) using 1; ext y
    rw [VariationalAnalysis.halfNormSq_apply, ← EReal.coe_mul, ← EReal.coe_mul, add_coe_add_coe]
    congr 2; ring
  exact (exists_proxSet_inGamma0_iff_isMaximalCyclicallyMonotone _).mp ⟨f, hg1, rfl⟩

/-- **Strictly subcritical regime ($\varrho < 1$)**: if
$f + \frac{\varrho}{2}\|\cdot\|^2 \in \Gamma_0(H)$ with $\varrho < 1$, then $\mathbf{Prox}_f$ is
maximally cyclically monotone and single-valued, and $\mathrm{s\text{-}Prox}_f$ is
$(1 - \varrho)^{-1}$-Lipschitz continuous. -/
theorem isMaximalCyclicallyMonotone_and_lipschitzWith_sProx_of_lt_one {f : H → EReal} {ρ : ℝ}
    (hρ : ρ < 1) (hf : InGamma0 (fun y ↦ f y + (ρ : EReal) * halfNormSq y)) :
    IsMaximalCyclicallyMonotone (proxSet f) ∧ IsSingleValuedProx f ∧
      LipschitzWith ⟨(1 - ρ)⁻¹, inv_nonneg.mpr (sub_pos.mpr hρ).le⟩ (sProx f) :=
  ⟨isMaximalCyclicallyMonotone_proxSet_of_le_one hρ.le hf,
    isSingleValuedProx_of_inGamma0_add hρ hf, lipschitzWith_sProx_of_inGamma0_add hρ hf⟩

/-- **Supercritical regime ($f + \frac{1}{2}\|\cdot\|^2 \notin \Gamma_0(H)$) — failure of maximal
cyclic monotonicity**: if $f$ is proper and lower semicontinuous and
$f + \frac{1}{2}\|\cdot\|^2 \notin \Gamma_0(H)$, then $\mathbf{Prox}_f$ is not maximally
cyclically monotone. -/
theorem not_isMaximalCyclicallyMonotone_proxSet {f : H → EReal} (hf : IsProperPotential f)
    (hlsc : LowerSemicontinuous f)
    (hnot : ¬ InGamma0 (fun y ↦ f y + halfNormSq y)) :
    ¬ IsMaximalCyclicallyMonotone (proxSet f) := by
  intro hmax
  obtain ⟨⟨x₀, p₀⟩, hp₀⟩ := hmax.graph_nonempty
  have hconj : IsProperPotential (fenchelConjugate (innerₗ H) (fun y ↦ f y + halfNormSq y)) :=
    isProperPotential_fenchelConjugate_of_nonempty_proxSet hf
      ⟨p₀, MonotoneOperator.mem_graph_iff.mp hp₀⟩
  let g : H → EReal := fun y ↦ f y + halfNormSq y
  let h : H → EReal := fenchelConjugate (innerₗ H) (fenchelConjugate (innerₗ H) g)
  have hcyc_env :=
    (isMaximalCyclicallyMonotone_proxSet_weaklyConvexEnv hconj).isCyclicallyMonotone
  have hprox_eq : proxSet f = proxSet (weaklyConvexEnv f) :=
    hmax.eq_of_subset hcyc_env (proxSet_subset_proxSet_weaklyConvexEnv hf hconj)
  have hsub_eq : subdifferential (innerₗ H) g = subdifferential (innerₗ H) h := by
    have hop : opInv (subdifferential (innerₗ H) g) = opInv (subdifferential (innerₗ H) h) := by
      calc opInv (subdifferential (innerₗ H) g) = proxSet f :=
            (proxSet_eq_opInv_subdifferential hf).symm
        _ = proxSet (weaklyConvexEnv f) := hprox_eq
        _ = opInv (subdifferential (innerₗ H) (fun y ↦ weaklyConvexEnv f y + halfNormSq y)) :=
            proxSet_eq_opInv_subdifferential (isProperPotential_weaklyConvexEnv hconj)
        _ = opInv (subdifferential (innerₗ H) h) := by
            rw [funext (weaklyConvexEnv_add_halfNormSq f)]
    simpa only [MonotoneOperator.opInv_opInv] using congrArg opInv hop
  have hh_g0 : InGamma0 h :=
    (inGamma0_fenchelConjugate_of_isProperPotential hconj).fenchelConjugate
  have hh_proper : TauCeti.IsProper h :=
    TauCeti.isProper_iff.mpr
      (VariationalAnalysis.isProperPotential_iff.mp hh_g0.isProperPotential)
  have hg_prop : IsProperPotential g := isProperPotential_add_halfNormSq_iff.mpr hf
  have hg_lsc : LowerSemicontinuous g := lsc_add_halfNormSq hlsc
  have h_eq_g : h = g := by
    by_contra hne
    have hle_all (y : H) : h y ≤ g y := by
      simpa only [flip_innerₗ] using
        TauCeti.fenchelConjugate_flip_fenchelConjugate_le (innerₗ H) g y
    obtain ⟨y₀, hy₀_ne⟩ := Function.ne_iff.mp hne
    have hy₀_lt : h y₀ < g y₀ := lt_of_le_of_ne (hle_all y₀) hy₀_ne
    have hhy₀_top : h y₀ ≠ ⊤ := ne_top_of_lt hy₀_lt
    set r₀ : ℝ := (h y₀).toReal
    have hhy₀_coe : h y₀ = (r₀ : EReal) := (EReal.coe_toReal hhy₀_top (hh_g0.ne_bot y₀)).symm
    obtain ⟨r₁, hr₀₁, hr₁_lt⟩ : ∃ r₁ : ℝ, r₀ < r₁ ∧ (r₁ : EReal) < g y₀ := by
      rcases eq_or_ne (g y₀) ⊤ with hgy₀ | hgy₀
      · exact ⟨r₀ + 1, by linarith, hgy₀ ▸ EReal.coe_lt_top _⟩
      · set s₀ : ℝ := (g y₀).toReal
        have hgy₀_coe : g y₀ = (s₀ : EReal) := (EReal.coe_toReal hgy₀ (hg_prop.ne_bot y₀)).symm
        have hr_lt : r₀ < s₀ := EReal.coe_lt_coe_iff.mp (hhy₀_coe ▸ hgy₀_coe ▸ hy₀_lt)
        exact ⟨(r₀ + s₀) / 2, by linarith, by rw [hgy₀_coe, EReal.coe_lt_coe_iff]; linarith⟩
    obtain ⟨δ, hδ_pos, hδ_ball⟩ :=
      Metric.eventually_nhds_iff.mp (hg_lsc.lowerSemicontinuousAt y₀ (r₁ : EReal) hr₁_lt)
    set ε : ℝ := (r₁ - r₀) / 4
    have hε_pos : 0 < ε := by dsimp [ε]; linarith
    obtain ⟨u, hu⟩ := TauCeti.nonempty_epsSubdifferential_innerₗ_of_pos
      hh_g0.convex_epigraph hh_g0.lowerSemicontinuous hh_g0.ne_bot hhy₀_top hε_pos
    set lam : ℝ := min (δ / 2) (ε / (‖u‖ + 1))
    have hlam_pos : 0 < lam := lt_min (half_pos hδ_pos) (div_pos hε_pos (by positivity))
    obtain ⟨x_star, v_star, hx_top, hv_mem, hx_dist, -, hval_diff⟩ :=
      TauCeti.brondsted_rockafellar_innerₗ hh_proper hh_g0.lowerSemicontinuous
        hh_g0.convex_epigraph hε_pos hlam_pos hu
    have hv_mem_g : v_star ∈ subdifferential (innerₗ H) g x_star := hsub_eq ▸ hv_mem
    have hgx_eq_hx : h x_star = g x_star := by
      simpa only [h, flip_innerₗ] using
        TauCeti.fenchelConjugate_flip_fenchelConjugate_eq_of_mem_subdifferential
          (innerₗ H) hv_mem_g
    have hlam_mul : lam * ‖u‖ ≤ ε := by
      calc lam * ‖u‖ ≤ (ε / (‖u‖ + 1)) * ‖u‖ :=
            mul_le_mul_of_nonneg_right (min_le_right _ _) (norm_nonneg u)
        _ = ε * (‖u‖ / (‖u‖ + 1)) := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left
            ((div_le_one (by positivity)).mpr (by linarith [norm_nonneg u])) hε_pos.le
        _ = ε := mul_one ε
    have hhx_lt_r₁ : (h x_star).toReal < r₁ := by
      have hdiff_le : (h x_star).toReal - r₀ ≤ ε + lam * ‖u‖ := (le_abs_self _).trans hval_diff
      dsimp [ε] at hdiff_le hlam_mul; linarith
    have hgx_lt : g x_star < (r₁ : EReal) := by
      rw [← hgx_eq_hx, ← EReal.coe_toReal hx_top (hh_g0.ne_bot x_star)]
      exact EReal.coe_lt_coe_iff.mpr hhx_lt_r₁
    have hdist_lt : dist x_star y₀ < δ := by
      rw [dist_eq_norm]
      exact hx_dist.trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ_pos))
    exact lt_irrefl (r₁ : EReal) ((hδ_ball hdist_lt).trans hgx_lt)
  change ¬ InGamma0 g at hnot
  exact hnot (h_eq_g ▸ hh_g0)

/-- **Supercritical regime — existential strict proximal inclusion**: if $f$ is proper and lower
semicontinuous, $(f + \frac{1}{2}\|\cdot\|^2)^\star$ is proper, and
$f + \frac{1}{2}\|\cdot\|^2 \notin \Gamma_0(H)$, then there exists at least one $x \in H$ at which
$\mathbf{Prox}_f(x) \subsetneq \mathbf{Prox}_{\widetilde{f}}(x)$. -/
theorem exists_ssubset_proxSet_weaklyConvexEnv {f : H → EReal} (hf : IsProperPotential f)
    (hlsc : LowerSemicontinuous f)
    (hconj : IsProperPotential (fenchelConjugate (innerₗ H) (fun y ↦ f y + halfNormSq y)))
    (hnot : ¬ InGamma0 (fun y ↦ f y + halfNormSq y)) :
    ∃ x : H, proxSet f x ⊂ proxSet (weaklyConvexEnv f) x := by
  by_contra hno; push Not at hno
  have heq : proxSet f = proxSet (weaklyConvexEnv f) := funext fun x ↦ by
    have hsub := proxSet_subset_proxSet_weaklyConvexEnv hf hconj x
    have hnot_ssub := Set.ssubset_iff_subset_ne.not.mp (hno x)
    exact by_contra fun hne ↦ hnot_ssub ⟨hsub, hne⟩
  exact not_isMaximalCyclicallyMonotone_proxSet hf hlsc hnot
    (heq ▸ isMaximalCyclicallyMonotone_proxSet_weaklyConvexEnv hconj)

/-- **Minimal-modulus $\varrho > 1$ supercritical specialization**: if
$f + \frac{\varrho}{2}\|\cdot\|^2 \in \Gamma_0(H)$ with minimal weak-convexity modulus
$\varrho > 1$, then $\mathbf{Prox}_f$ is not maximally cyclically monotone; moreover, provided
that $(f + \frac{1}{2}\|\cdot\|^2)^\star$ is proper, $\mathbf{Prox}_f(x) \subsetneq
\mathbf{Prox}_{\widetilde{f}}(x)$ holds for some $x \in H$. -/
theorem not_isMaximalCyclicallyMonotone_and_exists_ssubset_of_gt_one {f : H → EReal} {ρ : ℝ}
    (hρ : 1 < ρ) (hfρ : InGamma0 (fun y ↦ f y + (ρ : EReal) * halfNormSq y))
    (hmin : ∀ α < ρ, ¬ InGamma0 (fun y ↦ f y + (α : EReal) * halfNormSq y)) :
    ¬ IsMaximalCyclicallyMonotone (proxSet f) ∧
      (IsProperPotential (fenchelConjugate (innerₗ H) (fun y ↦ f y + halfNormSq y)) →
        ∃ x : H, proxSet f x ⊂ proxSet (weaklyConvexEnv f) x) := by
  obtain ⟨hf, hlsc, -⟩ := inGamma0_add_coe_mul_halfNormSq_iff.mp hfρ
  have hnot : ¬ InGamma0 (fun y ↦ f y + halfNormSq y) := by
    simpa only [EReal.coe_one, one_mul] using hmin 1 hρ
  exact ⟨not_isMaximalCyclicallyMonotone_proxSet hf hlsc hnot,
    fun hconj ↦ exists_ssubset_proxSet_weaklyConvexEnv hf hlsc hconj hnot⟩

/-- Strict inclusion $\mathbf{Prox}_f(\hat{x}) \subsetneq \mathbf{Prox}_{\widetilde{f}}(\hat{x})$
at some $\hat{x} \in H$ directly prevents $\mathbf{Prox}_f$ from being maximally monotone. -/
theorem not_isMaximalMonotone_of_exists_ssubset {f : H → EReal} (hf : IsProperPotential f)
    (hconj : IsProperPotential (fenchelConjugate (innerₗ H) (fun y ↦ f y + halfNormSq y)))
    (hss : ∃ x : H, proxSet f x ⊂ proxSet (weaklyConvexEnv f) x) :
    ¬ MonotoneOperator.IsMaximalMonotone (proxSet f) := by
  intro hmax
  obtain ⟨x, hx⟩ := hss
  have hmono : MonotoneOperator.IsSetMonotone (proxSet (weaklyConvexEnv f)) :=
    (isMaximalCyclicallyMonotone_proxSet_weaklyConvexEnv hconj).isSetMonotone
  have hsub_all : ∀ y : H, proxSet f y ⊆ proxSet (weaklyConvexEnv f) y :=
    proxSet_subset_proxSet_weaklyConvexEnv hf hconj
  have hsup : proxSet (weaklyConvexEnv f) x ⊆ proxSet f x := fun u hu ↦
    hmax.mem_of_monotone fun y v hv ↦ hmono hu (hsub_all y hv)
  exact hx.not_subset hsup

/-- **Supercritical regime ($f + \frac{1}{2}\|\cdot\|^2 \notin \Gamma_0(H)$) — failure of maximal
monotonicity**: if $f$ is proper and lower semicontinuous and
$f + \frac{1}{2}\|\cdot\|^2 \notin \Gamma_0(H)$, then $\mathbf{Prox}_f$ is not maximally
monotone. -/
theorem not_isMaximalMonotone_proxSet {f : H → EReal} (hf : IsProperPotential f)
    (hlsc : LowerSemicontinuous f)
    (hnot : ¬ InGamma0 (fun y ↦ f y + halfNormSq y)) :
    ¬ MonotoneOperator.IsMaximalMonotone (proxSet f) := by
  by_cases hconj : IsProperPotential (fenchelConjugate (innerₗ H) (fun y ↦ f y + halfNormSq y))
  · exact not_isMaximalMonotone_of_exists_ssubset hf hconj
      (exists_ssubset_proxSet_weaklyConvexEnv hf hlsc hconj hnot)
  · intro hmax
    obtain ⟨⟨x, p⟩, hp⟩ := hmax.graph_nonempty
    have hemp := (proxSet_eq_empty_of_not_isProperPotential_conjugate hf hconj x).2
    rw [MonotoneOperator.mem_graph_iff, hemp] at hp
    exact hp

/-- **Minimal-modulus $\varrho > 1$ supercritical specialization (maximal monotonicity)**: if
$f + \frac{\varrho}{2}\|\cdot\|^2 \in \Gamma_0(H)$ with minimal weak-convexity modulus
$\varrho > 1$, then $\mathbf{Prox}_f$ is not maximally monotone; moreover, provided that
$(f + \frac{1}{2}\|\cdot\|^2)^\star$ is proper, $\mathbf{Prox}_f(x) \subsetneq
\mathbf{Prox}_{\widetilde{f}}(x)$ holds for some $x \in H$. -/
theorem not_isMaximalMonotone_and_exists_ssubset_of_gt_one {f : H → EReal} {ρ : ℝ}
    (hρ : 1 < ρ) (hfρ : InGamma0 (fun y ↦ f y + (ρ : EReal) * halfNormSq y))
    (hmin : ∀ α < ρ, ¬ InGamma0 (fun y ↦ f y + (α : EReal) * halfNormSq y)) :
    ¬ MonotoneOperator.IsMaximalMonotone (proxSet f) ∧
      (IsProperPotential (fenchelConjugate (innerₗ H) (fun y ↦ f y + halfNormSq y)) →
        ∃ x : H, proxSet f x ⊂ proxSet (weaklyConvexEnv f) x) := by
  obtain ⟨hf, hlsc, -⟩ := inGamma0_add_coe_mul_halfNormSq_iff.mp hfρ
  have hnot : ¬ InGamma0 (fun y ↦ f y + halfNormSq y) := by
    simpa only [EReal.coe_one, one_mul] using hmin 1 hρ
  exact ⟨not_isMaximalMonotone_proxSet hf hlsc hnot,
    fun hconj ↦ exists_ssubset_proxSet_weaklyConvexEnv hf hlsc hconj hnot⟩

/-- **Corollary 1(2) (supercritical strict proximal inclusion and non-maximal monotonicity)**:
if $f + \frac{\varrho}{2}\|\cdot\|^2 \in \Gamma_0(H)$ for $\varrho > 1$ with
$f + \frac{1}{2}\|\cdot\|^2 \notin \Gamma_0(H)$ and $(f + \frac{1}{2}\|\cdot\|^2)^\star$ proper,
then there exists $\hat{x} \in H$ with
$\mathbf{Prox}_f(\hat{x}) \subsetneq \mathbf{Prox}_{\widetilde{f}}(\hat{x})$, and consequently
$\mathbf{Prox}_f$ is not maximally monotone. -/
theorem exists_ssubset_and_not_isMaximalMonotone_of_gt_one {f : H → EReal} {ρ : ℝ}
    (_hρ : 1 < ρ) (hfρ : InGamma0 (fun y ↦ f y + (ρ : EReal) * halfNormSq y))
    (hnot : ¬ InGamma0 (fun y ↦ f y + halfNormSq y))
    (hconj : IsProperPotential (fenchelConjugate (innerₗ H) (fun y ↦ f y + halfNormSq y))) :
    (∃ x : H, proxSet f x ⊂ proxSet (weaklyConvexEnv f) x) ∧
      ¬ MonotoneOperator.IsMaximalMonotone (proxSet f) := by
  obtain ⟨hf, hlsc, -⟩ := inGamma0_add_coe_mul_halfNormSq_iff.mp hfρ
  exact ⟨exists_ssubset_proxSet_weaklyConvexEnv hf hlsc hconj hnot,
    not_isMaximalMonotone_proxSet hf hlsc hnot⟩

end WeakConvexityTrichotomy

/-! ### 5. Genuine-carrier counterexamples on $\mathbb{R}$ for the supercritical regime -/

/-- Piecewise quadratic cap potential $f(x) = \min(2|x| - x^2, 1)$ on $\mathbb{R}$, with exact
minimal weak-convexity parameter $\varrho = 2 > 1$ and coinciding proximity sets
$\mathbf{Prox}_f(0) = \mathbf{Prox}_{\widetilde{f}}(0) = \{0\}$ at the origin. -/
noncomputable def cappedQuadCap (x : ℝ) : EReal :=
  ((if |x| ≤ 1 then 2 * |x| - x ^ 2 else 1 : ℝ) : EReal)

theorem cappedQuadCap_def :
    cappedQuadCap = fun x : ℝ ↦ ((if |x| ≤ 1 then 2 * |x| - x ^ 2 else 1 : ℝ) : EReal) := by
  rfl

@[simp, grind =]
theorem cappedQuadCap_apply (x : ℝ) :
    cappedQuadCap x = ((if |x| ≤ 1 then 2 * |x| - x ^ 2 else 1 : ℝ) : EReal) := by
  rfl

/-- Counterexample on $\mathbb{R}$ showing that under exact minimal weak-convexity modulus
$\varrho = 2 > 1$ and proper $(f + \frac{1}{2}\|\cdot\|^2)^\star$, strict inclusion
$\mathbf{Prox}_f(x) \subsetneq \mathbf{Prox}_{\widetilde{f}}(x)$ does not hold at *every*
$x \in \mathbb{R}$ ($\mathbf{Prox}_f(0) = \mathbf{Prox}_{\widetilde{f}}(0) = \{0\}$). -/
theorem corollary_1b_pointwise_strict_counterexample :
    InGamma0 (fun x : ℝ ↦ cappedQuadCap x + (2 : EReal) * halfNormSq x) ∧
      (∀ α < (2 : ℝ), ¬ InGamma0 (fun x : ℝ ↦ cappedQuadCap x + (α : EReal) * halfNormSq x)) ∧
      IsProperPotential
        (fenchelConjugate (innerₗ ℝ) (fun x : ℝ ↦ cappedQuadCap x + halfNormSq x)) ∧
      proxSet cappedQuadCap 0 = {0} ∧ proxSet (weaklyConvexEnv cappedQuadCap) 0 = {0} ∧
      ¬ (∀ x : ℝ, proxSet cappedQuadCap x ⊂ proxSet (weaklyConvexEnv cappedQuadCap) x) := by
  let u : ℝ → ℝ := fun x ↦ if |x| ≤ 1 then 2 * |x| - x ^ 2 else 1
  have hu_add (x : ℝ) : u x + x ^ 2 = 2 * |x| + (max (|x| - 1) 0) ^ 2 := by
    dsimp [u]; split_ifs with hx
    · rw [max_eq_right (by linarith)]; ring
    · push Not at hx; rw [max_eq_left (by linarith), sub_sq, sq_abs]; ring
  have hu_nonneg (x : ℝ) : 0 ≤ u x := by
    dsimp [u]; split_ifs with hx
    · nlinarith [abs_nonneg x, sq_abs x]
    · norm_num
  have hg2_conv : ConvexOn ℝ Set.univ (fun x : ℝ ↦ u x + x ^ 2) := by
    simp_rw [hu_add]; refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
    simp only [smul_eq_mul]
    have habs : |a * x + b * y| ≤ a * |x| + b * |y| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    set m₁ : ℝ := max (|x| - 1) 0; set m₂ : ℝ := max (|y| - 1) 0
    have hm_le : max (|a * x + b * y| - 1) 0 ≤ a * m₁ + b * m₂ :=
      max_le (by linarith [le_max_left (|x| - 1) 0, le_max_left (|y| - 1) 0,
        mul_le_mul_of_nonneg_left (le_max_left (|x| - 1) 0) ha,
        mul_le_mul_of_nonneg_left (le_max_left (|y| - 1) 0) hb])
        (by positivity [le_max_right (|x| - 1) 0, le_max_right (|y| - 1) 0])
    have hsq_le := pow_le_pow_left₀ (le_max_right _ _) hm_le 2
    have hquad : a * m₁ ^ 2 + b * m₂ ^ 2 - (a * m₁ + b * m₂) ^ 2 = a * b * (m₁ - m₂) ^ 2 := by
      linear_combination (a * m₁ ^ 2 + b * m₂ ^ 2) * hab.symm
    nlinarith [sq_nonneg (m₁ - m₂), mul_nonneg ha hb]
  have hg2_cont : Continuous (fun x : ℝ ↦ u x + x ^ 2) := by
    simp_rw [hu_add]
    exact (continuous_const.mul continuous_abs).add
      (((continuous_abs.sub continuous_const).max continuous_const).pow 2)
  have h2_coe : (2 : EReal) = ((2 : ℝ) : EReal) := by norm_cast
  have hg2_coe : InGamma0 (fun x : ℝ ↦ cappedQuadCap x + ((2 : ℝ) : EReal) * halfNormSq x) := by
    have heq : (fun x : ℝ ↦ cappedQuadCap x + ((2 : ℝ) : EReal) * halfNormSq x) =
        fun x : ℝ ↦ ((u x + x ^ 2 : ℝ) : EReal) := funext fun x ↦ by
      rw [cappedQuadCap_apply, VariationalAnalysis.halfNormSq_apply, Real.norm_eq_abs, sq_abs,
        ← EReal.coe_mul, ← EReal.coe_add]; congr 1; ring
    rw [heq]; exact inGamma0_coe_of_convexOn_of_continuous hg2_conv hg2_cont
  have hg2 : InGamma0 (fun x : ℝ ↦ cappedQuadCap x + (2 : EReal) * halfNormSq x) :=
    h2_coe ▸ hg2_coe
  have hmin : ∀ α < (2 : ℝ),
      ¬ InGamma0 (fun x : ℝ ↦ cappedQuadCap x + (α : EReal) * halfNormSq x) := by
    intro α hα hgα
    have hconv_on := (isWeaklyConvexExt_coe_iff.mp
      (inGamma0_add_coe_mul_halfNormSq_iff.mp hgα).2.2).2
    have hconv := hconv_on (x := (0 : ℝ)) trivial (y := (1 : ℝ)) trivial
      (a := (2⁻¹ : ℝ)) (b := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (by norm_num)
    simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs] at hconv
    norm_num at hconv; linarith
  have hprox0 : proxSet cappedQuadCap 0 = {0} := by
    ext p; rw [mem_proxSet_iff, Set.mem_singleton_iff]
    refine ⟨fun hp ↦ ?_, fun hp ↦ ?_⟩
    · have hp0 := hp 0; rw [cappedQuadCap_apply, cappedQuadCap_apply] at hp0
      have hu0 : u 0 = 0 := by simp [u]
      change (u p : EReal) + ((2⁻¹ * ‖(0 : ℝ) - p‖ ^ 2 : ℝ) : EReal) ≤
        (u 0 : EReal) + ((2⁻¹ * ‖(0 : ℝ) - 0‖ ^ 2 : ℝ) : EReal) at hp0
      rw [hu0, sub_zero, norm_zero, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff,
        zero_sub, norm_neg, Real.norm_eq_abs, sq_abs] at hp0
      exact sq_eq_zero_iff.mp (le_antisymm (by nlinarith [hu_nonneg p]) (sq_nonneg p))
    · subst hp; intro y; rw [cappedQuadCap_apply, cappedQuadCap_apply]
      have hu0 : u 0 = 0 := by simp [u]
      change (u 0 : EReal) + ((2⁻¹ * ‖(0 : ℝ) - 0‖ ^ 2 : ℝ) : EReal) ≤
        (u y : EReal) + ((2⁻¹ * ‖(0 : ℝ) - y‖ ^ 2 : ℝ) : EReal)
      rw [hu0, sub_zero, norm_zero, ← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff]
      nlinarith [hu_nonneg y, sq_nonneg ‖(0 : ℝ) - y‖]
  have hf_prop := (inGamma0_add_coe_mul_halfNormSq_iff.mp hg2_coe).1
  have hconj := isProperPotential_fenchelConjugate_of_nonempty_proxSet hf_prop
    (hprox0 ▸ Set.singleton_nonempty 0)
  have h0_le_env (y : ℝ) : (0 : EReal) ≤ weaklyConvexEnv cappedQuadCap y := by
    have h0_g0 : InGamma0 (fun x : ℝ ↦ (0 : EReal) + halfNormSq x) := by
      simpa only [zero_add] using (VariationalAnalysis.inGamma0_halfNormSq (E := ℝ))
    have h0_wc := ((inGamma0_add_halfNormSq_iff (E := ℝ) (f := fun _ ↦ 0)).mp h0_g0).2.2
    exact le_weaklyConvexEnv_of_lowerSemicontinuous_isWeaklyConvexExt
      (fun _ ↦ EReal.zero_ne_bot) continuous_const.lowerSemicontinuous h0_wc
      (fun x ↦ by rw [cappedQuadCap_apply]; exact EReal.coe_nonneg.mpr (hu_nonneg x)) y
  have henv0 : weaklyConvexEnv cappedQuadCap 0 = 0 :=
    le_antisymm ((weaklyConvexEnv_le cappedQuadCap 0).trans (by simp [cappedQuadCap_apply]))
      (h0_le_env 0)
  have hprox_env0 : proxSet (weaklyConvexEnv cappedQuadCap) 0 = {0} := by
    refine Set.Subset.antisymm (fun p hp ↦ Set.mem_singleton_iff.mpr ?_)
      (hprox0 ▸ proxSet_subset_proxSet_weaklyConvexEnv hf_prop hconj 0)
    have hp0 := (mem_proxSet_iff.mp hp) 0
    rw [henv0, sub_zero, norm_zero, zero_sub, norm_neg, Real.norm_eq_abs, sq_abs] at hp0
    have hle : ((0 : ℝ) : EReal) + ((2⁻¹ * p ^ 2 : ℝ) : EReal) ≤
        ((0 : ℝ) : EReal) + ((2⁻¹ * 0 ^ 2 : ℝ) : EReal) :=
      (add_le_add_left (h0_le_env p) _).trans hp0
    rw [← EReal.coe_add, ← EReal.coe_add, EReal.coe_le_coe_iff] at hle
    exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg p))
  refine ⟨hg2, hmin, hconj, hprox0, hprox_env0, fun hall ↦ ?_⟩
  have h0 := hall 0; rw [hprox0, hprox_env0] at h0; exact lt_irrefl _ h0

/-- Counterexample on $\mathbb{R}$ ($f = 0$, $\varrho = 2 > 1$) showing that
$f + \frac{\varrho}{2}\|\cdot\|^2 \in \Gamma_0(\mathbb{R})$ with non-minimal parameter
$\varrho > 1$ is compatible with maximal cyclic monotonicity of $\mathbf{Prox}_f$. -/
theorem corollary_1b_nonminimal_modulus_counterexample :
    let f : ℝ → EReal := fun _ ↦ 0
    (1 : ℝ) < 2 ∧ InGamma0 (fun x : ℝ ↦ f x + (2 : EReal) * halfNormSq x) ∧
      IsProperPotential (fenchelConjugate (innerₗ ℝ) (fun x : ℝ ↦ f x + halfNormSq x)) ∧
      IsMaximalCyclicallyMonotone (proxSet f) ∧
      ¬ (∃ x : ℝ, proxSet f x ⊂ proxSet (weaklyConvexEnv f) x) := by
  dsimp only
  let f : ℝ → EReal := fun _ ↦ 0
  have h2_coe : (2 : EReal) = ((2 : ℝ) : EReal) := by norm_cast
  have hg2 : InGamma0 (fun x : ℝ ↦ f x + (2 : EReal) * halfNormSq x) := by
    rw [h2_coe]
    simpa only [f, zero_add] using
      (VariationalAnalysis.inGamma0_halfNormSq (E := ℝ)).smul_pos zero_lt_two
  have hg1 : InGamma0 (fun x : ℝ ↦ f x + halfNormSq x) := by
    simpa only [f, zero_add] using (VariationalAnalysis.inGamma0_halfNormSq (E := ℝ))
  have hconj := hg1.fenchelConjugate.isProperPotential
  have hmax := (exists_proxSet_inGamma0_iff_isMaximalCyclicallyMonotone _).mp ⟨f, hg1, rfl⟩
  have henv : weaklyConvexEnv f = f :=
    (weaklyConvexEnv_eq_self_iff_inGamma0
      (isProperPotential_add_halfNormSq_iff.mp hg1.isProperPotential)).mpr hg1
  refine ⟨one_lt_two, hg2, hconj, hmax, ?_⟩
  rintro ⟨x, hx⟩; rw [henv] at hx; exact lt_irrefl _ hx

end Papers.arxiv_2409_05316
