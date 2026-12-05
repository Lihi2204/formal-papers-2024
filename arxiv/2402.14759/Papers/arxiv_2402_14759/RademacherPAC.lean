module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabio Cuzzolin, "Generalising realisability
   in statistical learning theory under epistemic uncertainty", arXiv:2402.14759 (v1),
   https://arxiv.org/abs/2402.14759. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Concentration.BoundedDifferences
public import Papers.arxiv_2402_14759.Basic
import Mathlib.Analysis.Real.Cardinality

/-!
# PAC Bounds for Infinite Hypothesis Spaces: McDiarmid, Symmetrisation, and Rademacher Complexity

This module formalizes Section 3.3 of Fabio Cuzzolin, *Generalising
realisability in statistical learning theory under epistemic uncertainty* (`arXiv:2402.14759v1`),
establishing generalization bounds for arbitrary (including uncountable) pointwise-separable
infinite hypothesis spaces (`ProbabilityTheory.HasCountablePointwiseDense`) via McDiarmid's
bounded-differences inequality, ghost-dataset and Rademacher symmetrisation, and Rademacher
complexity, using only standard Lean axioms:

1. **McDiarmid's inequality and uniform excess $G_n$ (Section 3.3, Eqs. (10)–(12))**:
   `measureReal_sub_integral_ge_le_mcdiarmid`, `generalizationSupExcess`
   ($G_n(T) \doteq \sup_{h \in \mathcal{H}} (L_P(h) - \hat{L}_T(h))$),
   `hasBoundedDifferences_generalizationSupExcess` ($c_i = 1/n$), and the exponential tail bound
   `measureReal_generalizationSupExcess_ge_integral_add_le`.
2. **Ghost-dataset and Rademacher symmetrisation and PAC bounds (Sections 3.3.2–3.3.3)**:
   `integral_generalizationSupExcess_le_ghost_symmetrization`,
   `integral_generalizationSupExcess_le_rademacher_ghost_symmetrization`,
   `integral_generalizationSupExcess_le_two_mul_rademacher`
   ($\mathbb{E}[G_n] \le 2 R_n(\mathcal{A})$),
   `populationRademacherComplexity_eq_integral_empirical` ($R_n = \mathbb{E}[\hat{R}_n]$), the PAC
   generalization bounds at $\varepsilon = 4 R_n(\mathcal{A}) + \sqrt{2\log(2/\delta)/n}$
   (`measureReal_excessRisk_ge_rademacher_pac_le`, `isPACBound_rademacher`,
   `measureReal_excessRisk_le_rademacher_pac_ge_one_sub_delta`), and a concrete uncountable
   infinite hypothesis-class witness (`exists_uncountable_rademacher_pac_witness`).

## Main declarations

* `Papers.arxiv_2402_14759.measureReal_sub_integral_ge_le_mcdiarmid`
* `Papers.arxiv_2402_14759.generalizationSupExcess`,
  `Papers.arxiv_2402_14759.generalizationSupExcess_eq_sSup`,
  `Papers.arxiv_2402_14759.generalizationSupExcess_coe_finset_eq_sup'`,
  `Papers.arxiv_2402_14759.hasBoundedDifferences_generalizationSupExcess`,
  `Papers.arxiv_2402_14759.measureReal_generalizationSupExcess_ge_integral_add_le`
* `Papers.arxiv_2402_14759.integral_generalizationSupExcess_le_ghost_symmetrization`,
  `Papers.arxiv_2402_14759.integral_generalizationSupExcess_le_rademacher_ghost_symmetrization`,
  `Papers.arxiv_2402_14759.populationRademacherComplexity_eq_integral_empirical`,
  `Papers.arxiv_2402_14759.integral_generalizationSupExcess_le_two_mul_rademacher`,
  `Papers.arxiv_2402_14759.rademacherPACEpsilon`,
  `Papers.arxiv_2402_14759.measureReal_excessRisk_ge_rademacher_pac_le`,
  `Papers.arxiv_2402_14759.isPACBound_rademacher`,
  `Papers.arxiv_2402_14759.measureReal_excessRisk_le_rademacher_pac_ge_one_sub_delta`,
  `Papers.arxiv_2402_14759.exists_uncountable_rademacher_pac_witness`

## Source correspondence

* `belief2018pac.tex` (`arXiv:2402.14759v1`), Section 3.3, lines 163–258, Eqs. (10)–(12).

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace Papers.arxiv_2402_14759

private lemma sSup_eq_of_pointwise_approx {α : Type*} {ℱ₀ ℱ : Set (α → ℝ)} (hsub : ℱ₀ ⊆ ℱ)
    (q : (α → ℝ) → ℝ) (hbdd : BddAbove (q '' ℱ))
    (happrox : ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧
      Tendsto (fun k ↦ q (u k)) atTop (𝓝 (q f))) :
    sSup (q '' ℱ) = sSup (q '' ℱ₀) := by
  rcases ℱ.eq_empty_or_nonempty with rfl | hne
  · simp [subset_empty_iff.mp hsub]
  have hne₀ : ℱ₀.Nonempty := let ⟨f, hf⟩ := hne; let ⟨u, hu, _⟩ := happrox f hf; ⟨u 0, hu 0⟩
  have hbdd₀ : BddAbove (q '' ℱ₀) := hbdd.mono (image_mono hsub)
  refine le_antisymm (csSup_le (hne.image q) ?_)
    (csSup_le_csSup hbdd (hne₀.image q) (image_mono hsub))
  rintro _ ⟨f, hf, rfl⟩
  obtain ⟨u, hu, hlim⟩ := happrox f hf
  exact le_of_tendsto hlim
    (Filter.Eventually.of_forall fun k ↦ le_csSup hbdd₀ (mem_image_of_mem q (hu k)))

private lemma abs_empiricalExpectation_le_of_bdd {α κ : Type*} [Fintype κ] [Nonempty κ]
    {f : α → ℝ} {M : ℝ} (hbdd : ∀ z, |f z| ≤ M) (T : κ → α) :
    |empiricalExpectation T f| ≤ M := by
  have hp : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  rw [empiricalExpectation_def, abs_mul, abs_of_pos (inv_pos.mpr hp)]
  calc ((Fintype.card κ : ℕ) : ℝ)⁻¹ * |∑ i : κ, f (T i)|
      ≤ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ i : κ, |f (T i)| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hp.le)
    _ ≤ ((Fintype.card κ : ℕ) : ℝ)⁻¹ * ∑ _i : κ, M :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hbdd (T i)) (inv_nonneg.mpr hp.le)
    _ = M := by simp [hp.ne']

private lemma ghostDiffSup_eq_of_pointwiseDense {α κ : Type*} [Fintype κ] [Nonempty κ]
    {ℱ ℱ₀ : Set (α → ℝ)} (hsub : ℱ₀ ⊆ ℱ) {M : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ M)
    (hdense : ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧
      ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (f z))) (p : (κ → α) × (κ → α)) :
    sSup ((fun f ↦ empiricalExpectation p.2 f - empiricalExpectation p.1 f) '' ℱ) =
      sSup ((fun f ↦ empiricalExpectation p.2 f - empiricalExpectation p.1 f) '' ℱ₀) := by
  refine sSup_eq_of_pointwise_approx hsub _
    ⟨2 * M, fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ (le_abs_self _).trans ((abs_sub _ _).trans (by
      linarith [abs_empiricalExpectation_le_of_bdd (hbdd f hf) p.2,
        abs_empiricalExpectation_le_of_bdd (hbdd f hf) p.1]))⟩
    fun f hf ↦ ?_
  obtain ⟨u, hu, hlim⟩ := hdense f hf
  have hlim_e : ∀ T : κ → α,
      Tendsto (fun k ↦ empiricalExpectation T (u k)) atTop (𝓝 (empiricalExpectation T f)) :=
    fun T ↦ by
      simp_rw [empiricalExpectation_def]
      exact tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦ hlim (T i))
  exact ⟨u, hu, (hlim_e p.2).sub (hlim_e p.1)⟩

private lemma measurable_ghostDiffSup_of_pointwiseDense {X Y κ : Type*}
    [MeasurableSpace (X × Y)] [Fintype κ] [Nonempty κ] (ℓ : (X → Y) → X × Y → ℝ)
    {ℋ : Set (X → Y)} (hsep : HasCountablePointwiseDense (lossClass ℓ ℋ))
    (hmeas : ∀ h ∈ ℋ, Measurable (ℓ h)) {M : ℝ} (hbdd : ∀ h ∈ ℋ, ∀ z : X × Y, |ℓ h z| ≤ M) :
    Measurable (fun p : (κ → X × Y) × (κ → X × Y) ↦
      sSup ((fun h ↦ empiricalRisk ℓ p.2 h - empiricalRisk ℓ p.1 h) '' ℋ)) := by
  obtain ⟨𝒜₀, hsub, hcnt, hlim⟩ := hsep
  have hm𝒜 : ∀ f ∈ lossClass ℓ ℋ, Measurable f := by rintro _ ⟨h, hh, rfl⟩; exact hmeas h hh
  have hbdd𝒜 : ∀ f ∈ lossClass ℓ ℋ, ∀ z : X × Y, |f z| ≤ M := by
    rintro _ ⟨h, hh, rfl⟩; exact hbdd h hh
  have hfun : (fun p : (κ → X × Y) × (κ → X × Y) ↦
      sSup ((fun h ↦ empiricalRisk ℓ p.2 h - empiricalRisk ℓ p.1 h) '' ℋ)) =
      fun p ↦ sSup ((fun f ↦ empiricalExpectation p.2 f - empiricalExpectation p.1 f) '' 𝒜₀) := by
    funext p
    have h_img : (fun h ↦ empiricalRisk ℓ p.2 h - empiricalRisk ℓ p.1 h) '' ℋ =
        (fun f ↦ empiricalExpectation p.2 f - empiricalExpectation p.1 f) '' lossClass ℓ ℋ := by
      rw [lossClass_def, ← image_comp]; rfl
    rw [h_img]
    exact ghostDiffSup_eq_of_pointwiseDense hsub hbdd𝒜 hlim p
  rw [hfun]
  exact Measurable.sSup hcnt fun f hf ↦
    ((measurable_empiricalExpectation (hm𝒜 f (hsub hf))).comp measurable_snd).sub
      ((measurable_empiricalExpectation (hm𝒜 f (hsub hf))).comp measurable_fst)

private def coordSwap {α κ : Type*} (σ : κ → ℤˣ) (p : (κ → α) × (κ → α)) :
    (κ → α) × (κ → α) :=
  (fun i ↦ if σ i = 1 then p.1 i else p.2 i, fun i ↦ if σ i = 1 then p.2 i else p.1 i)

private lemma measurePreserving_coordSwap {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (P : Measure α) [IsProbabilityMeasure P] (σ : κ → ℤˣ) :
    MeasurePreserving (coordSwap (α := α) σ)
      ((Measure.pi fun _ : κ ↦ P).prod (Measure.pi fun _ : κ ↦ P))
      ((Measure.pi fun _ : κ ↦ P).prod (Measure.pi fun _ : κ ↦ P)) := by
  let e1 := MeasurableEquiv.arrowProdEquivProdArrow α α κ
  let f (i : κ) : α × α → α × α := if σ i = 1 then id else Prod.swap
  have mp_f : ∀ i : κ, MeasurePreserving (f i) (P.prod P) (P.prod P) := fun i ↦ by
    by_cases h : σ i = 1 <;> simp [f, h, MeasurePreserving.id, Measure.measurePreserving_swap]
  have mp2 := measurePreserving_arrowProdEquivProdArrow α α κ (fun _ ↦ P) (fun _ ↦ P)
  rw [← show (e1 ∘ (fun (z : κ → α × α) i ↦ f i (z i)) ∘ e1.symm) = coordSwap σ by
    ext p i <;> by_cases h : σ i = 1 <;> simp [e1, f, coordSwap, h,
      MeasurableEquiv.arrowProdEquivProdArrow, Equiv.arrowProdEquivProdArrow]]
  exact mp2.comp ((measurePreserving_pi _ _ mp_f).comp mp2.symm)

private lemma empiricalExpectation_sub_coordSwap {α κ : Type*} [Fintype κ] (σ : κ → ℤˣ)
    (f : α → ℝ) (p : (κ → α) × (κ → α)) :
    empiricalExpectation (coordSwap σ p).2 f - empiricalExpectation (coordSwap σ p).1 f =
      (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((σ i : ℤ) : ℝ) * (f (p.2 i) - f (p.1 i)) := by
  rw [empiricalExpectation_def, empiricalExpectation_def, ← mul_sub, ← Finset.sum_sub_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rcases Int.units_eq_one_or (σ i) with h | h <;> simp [coordSwap, h]

private lemma measureReal_empiricalSupExcess_sub_ge_le_of_pointwiseDense {α : Type*}
    [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {C : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ z : α, |f z| ≤ C)
    (hosc : ∀ f ∈ ℱ, ∀ z z' : α, |f z - f z'| ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {T : Fin n → α |
          ε ≤ empiricalSupExcess P ℱ T -
            ∫ T', empiricalSupExcess P ℱ T' ∂Measure.pi (fun _ : Fin n ↦ P)} ≤
      Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  have heq : ∀ T : Fin n → α, empiricalSupExcess P ℱ T = empiricalSupExcess P ℱ₀ T :=
    empiricalSupExcess_eq_of_pointwiseDense P hsub hmeas hbdd hlim
  have hstep := measureReal_empiricalSupExcess_sub_ge_le_of_osc (κ := Fin n) P hcnt
    (fun f hf ↦ hmeas f (hsub hf))
    (fun f hf ↦ Integrable.of_bound (hmeas f (hsub hf)).aestronglyMeasurable C
      (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (hbdd f (hsub hf) z)))
    zero_lt_one (fun f hf ↦ hosc f (hsub hf)) hε
  simp_rw [heq]
  exact hstep.trans_eq (by rw [Fintype.card_fin, one_pow, div_one])

private lemma integral_empiricalSupExcess_le_two_mul_of_pointwiseDense {α κ : Type*}
    [MeasurableSpace α] [Fintype κ] [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P]
    {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ f ∈ ℱ, ∀ z : α, |f z| ≤ M) :
    ∫ T : κ → α, empiricalSupExcess P ℱ T ∂Measure.pi (fun _ : κ ↦ P) ≤
      2 * populationRademacherComplexity κ P ℱ := by
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  have heq := empiricalSupExcess_eq_of_pointwiseDense (κ := κ) P hsub hmeas hbdd hlim
  have hrad := populationRademacherComplexity_eq_of_pointwiseDense P κ hsub hbdd hlim
  simp_rw [heq, hrad]
  exact integral_empiricalSupExcess_le_two_mul_of_bdd P hcnt (fun f hf ↦ hmeas f (hsub hf)) hM
    (fun f hf ↦ hbdd f (hsub hf))

private lemma measurable_empiricalSupExcess_of_pointwiseDense {α κ : Type*} [MeasurableSpace α]
    [Fintype κ] (P : Measure α) [IsProbabilityMeasure P] {ℱ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {C : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ z : α, |f z| ≤ C) :
    Measurable (empiricalSupExcess P ℱ : (κ → α) → ℝ) := by
  obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  have hfun : (empiricalSupExcess P ℱ : (κ → α) → ℝ) = empiricalSupExcess P ℱ₀ :=
    funext (empiricalSupExcess_eq_of_pointwiseDense P hsub hmeas hbdd hlim)
  rw [hfun]
  exact measurable_empiricalSupExcess P hcnt fun f hf ↦ hmeas f (hsub hf)

/-! ### 1. McDiarmid's Inequality and Uniform Generalization Excess $G_n$ -/

section McDiarmidAndRademacher

/-- **McDiarmid's bounded-differences inequality** (Section 3.3, Eqs. (10)–(11)):
for independent random variables $(X_1, \dots, X_n) \sim \bigotimes_{i=1}^n \mu_i$ and a
measurable function `f` satisfying the bounded-differences condition
$|f(x) - f(x')| \le c_i$ whenever $x_j = x'_j$ for all $j \ne i$,
$\mathbb{P}(f(X) - \mathbb{E}[f(X)] \ge \varepsilon) \le
  \exp(-2\varepsilon^2 / \sum_{i=1}^n c_i^2)$. -/
theorem measureReal_sub_integral_ge_le_mcdiarmid {ι : Type*} [Fintype ι] {α : ι → Type*}
    [∀ i, MeasurableSpace (α i)] (μ : ∀ i, Measure (α i)) [∀ i, IsProbabilityMeasure (μ i)]
    {f : (∀ i, α i) → ℝ} (hf : Measurable f) {c : ι → ℝ}
    (hbd : HasBoundedDifferences f c) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi μ).real {x | ε ≤ f x - ∫ y, f y ∂Measure.pi μ} ≤
      Real.exp (-2 * ε ^ 2 / ∑ i, c i ^ 2) :=
  hbd.measureReal_sub_integral_ge_le μ hf hε

variable {X Y : Type*} [MeasurableSpace (X × Y)]

/-- The one-sided uniform generalization excess variable
$G_n(T) \doteq \sup_{h \in \mathcal{H}} (L_P(h) - \hat{L}_T(h))$ from Section 3.3.1 (line 191),
expressed via `ProbabilityTheory.empiricalSupExcess` on the negated loss class. -/
def generalizationSupExcess {κ : Type*} [Fintype κ] (P : Measure (X × Y))
    (ℓ : (X → Y) → X × Y → ℝ) (ℋ : Set (X → Y)) (T : κ → X × Y) : ℝ :=
  empiricalSupExcess P ((-·) '' lossClass ℓ ℋ) T

/-- Definitional expansion of `generalizationSupExcess`. -/
lemma generalizationSupExcess_def {κ : Type*} [Fintype κ] (P : Measure (X × Y))
    (ℓ : (X → Y) → X × Y → ℝ) (ℋ : Set (X → Y)) (T : κ → X × Y) :
    generalizationSupExcess P ℓ ℋ T =
      empiricalSupExcess P ((-·) '' lossClass ℓ ℋ) T := rfl

/-- Explicit supremum representation $G_n(T) = \sup_{h \in \mathcal{H}} (L_P(h) - \hat{L}_T(h))$. -/
theorem generalizationSupExcess_eq_sSup {κ : Type*} [Fintype κ] (P : Measure (X × Y))
    (ℓ : (X → Y) → X × Y → ℝ) (ℋ : Set (X → Y)) (T : κ → X × Y) :
    generalizationSupExcess P ℓ ℋ T =
      sSup ((fun h ↦ expectedRisk P ℓ h - empiricalRisk ℓ T h) '' ℋ) := by
  rw [generalizationSupExcess_def, empiricalSupExcess_def, lossClass_def,
    ← image_comp, ← image_comp]
  congr 1; ext v
  simp only [mem_image, Function.comp_apply]
  refine exists_congr fun h ↦ and_congr_right fun _ ↦ eq_iff_eq_cancel_right.mpr ?_
  have h1 : empiricalExpectation T (-ℓ h) = -empiricalExpectation T (ℓ h) :=
    empiricalExpectation_neg T (ℓ h)
  have h2 : (∫ a, (-ℓ h) a ∂P) = -∫ a, ℓ h a ∂P := integral_neg (ℓ h)
  rw [h1, h2, expectedRisk_def, empiricalRisk_def]
  ring

/-- On a nonempty finite hypothesis class `ℋ : Finset (X → Y)`, `generalizationSupExcess` equals
the finite supremum `ℋ.sup' hℋ (fun h ↦ expectedRisk P ℓ h - empiricalRisk ℓ T h)`. -/
theorem generalizationSupExcess_coe_finset_eq_sup' {κ : Type*} [Fintype κ]
    (P : Measure (X × Y)) (ℓ : (X → Y) → X × Y → ℝ) {ℋ : Finset (X → Y)}
    (hℋ : ℋ.Nonempty) (T : κ → X × Y) :
    generalizationSupExcess P ℓ (ℋ : Set (X → Y)) T =
      ℋ.sup' hℋ (fun h ↦ expectedRisk P ℓ h - empiricalRisk ℓ T h) := by
  rw [generalizationSupExcess_eq_sSup, Finset.sup'_eq_csSup_image]

/-- **Bounded-difference property of $G_n$** (Section 3.3.1, line 194): when $\ell(h)$ has
pairwise oscillation at most $1$ (in particular for losses taking values in $[0, 1]$), $G_n$
satisfies `HasBoundedDifferences` with coordinate constants $c_i = 1 / n$. -/
theorem hasBoundedDifferences_generalizationSupExcess {κ : Type*} [Fintype κ] [Nonempty κ]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] (ℓ : (X → Y) → X × Y → ℝ)
    {ℋ : Set (X → Y)} (hint : ∀ h ∈ ℋ, Integrable (ℓ h) P)
    (hosc : ∀ h ∈ ℋ, ∀ z z' : X × Y, |ℓ h z - ℓ h z'| ≤ 1) :
    HasBoundedDifferences (generalizationSupExcess P ℓ ℋ : (κ → X × Y) → ℝ)
      (fun _ : κ ↦ 1 / (Fintype.card κ : ℝ)) := by
  rw [hasBoundedDifferences_iff]
  intro i T T' hTT'
  refine abs_empiricalSupExcess_sub_le_of_osc P ?_ zero_le_one ?_ hTT'
  · rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩; exact (hint h hh).neg
  · rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩ z z'
    simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hosc h hh z z'

/-- **McDiarmid tail bound for $G_n$** (Section 3.3.1, Eq. (12), line 199): for an arbitrary
(possibly uncountable) hypothesis class `ℋ` whose loss class is pointwise-separable with
uniformly bounded measurable losses of pairwise oscillation at most $1$,
$\mathbb{P}(G_n \ge \mathbb{E}[G_n] + \varepsilon) \le \exp(-2 n \varepsilon^2)$. -/
theorem measureReal_generalizationSupExcess_ge_integral_add_le
    (P : Measure (X × Y)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (ℓ : (X → Y) → X × Y → ℝ) {ℋ : Set (X → Y)}
    (hsep : HasCountablePointwiseDense (lossClass ℓ ℋ))
    (hmeas : ∀ h ∈ ℋ, Measurable (ℓ h)) {C : ℝ}
    (hbdd : ∀ h ∈ ℋ, ∀ z : X × Y, |ℓ h z| ≤ C)
    (hosc : ∀ h ∈ ℋ, ∀ z z' : X × Y, |ℓ h z - ℓ h z'| ≤ 1) {ε : ℝ} (hε : 0 ≤ ε) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {T : Fin n → X × Y |
          (∫ T', generalizationSupExcess P ℓ ℋ T' ∂Measure.pi (fun _ : Fin n ↦ P)) + ε ≤
            generalizationSupExcess P ℓ ℋ T} ≤
      Real.exp (-2 * (n : ℝ) * ε ^ 2) := by
  have hstep := measureReal_empiricalSupExcess_sub_ge_le_of_pointwiseDense P hn hsep.neg
    (by rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩; exact (hmeas h hh).neg)
    (C := C)
    (by rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩ z; simpa only [Pi.neg_apply, abs_neg] using hbdd h hh z)
    (by rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩ z z'
        simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hosc h hh z z')
    hε
  have hset : {T : Fin n → X × Y |
      (∫ T', generalizationSupExcess P ℓ ℋ T' ∂Measure.pi (fun _ : Fin n ↦ P)) + ε ≤
        generalizationSupExcess P ℓ ℋ T} =
      {T : Fin n → X × Y |
        ε ≤ empiricalSupExcess P ((-·) '' lossClass ℓ ℋ) T -
          ∫ T', empiricalSupExcess P ((-·) '' lossClass ℓ ℋ) T'
            ∂Measure.pi (fun _ : Fin n ↦ P)} := by
    ext T; simp only [mem_ofPred_eq, generalizationSupExcess_def]
    constructor <;> intro h <;> linarith
  rwa [hset]

/-! ### 2. Ghost-Dataset Symmetrisation and Rademacher Complexity Bounds -/

/-- **Ghost-dataset desymmetrisation inequality** (Section 3.3.2, lines 216–220): for any
nonempty (possibly uncountable) hypothesis class `ℋ` whose loss class is pointwise-separable
with measurable uniformly bounded losses,
$\mathbb{E}_T[G_n(T)] \le \mathbb{E}_{T, T'}\left[\sup_{h \in \mathcal{H}} \frac{1}{n}
\sum_{i=1}^n (l(T'_i, h) - l(T_i, h))\right]$. -/
theorem integral_generalizationSupExcess_le_ghost_symmetrization {κ : Type*} [Fintype κ]
    [Nonempty κ] (P : Measure (X × Y)) [IsProbabilityMeasure P] (ℓ : (X → Y) → X × Y → ℝ)
    {ℋ : Set (X → Y)} (hne : ℋ.Nonempty)
    (hsep : HasCountablePointwiseDense (lossClass ℓ ℋ))
    (hmeas : ∀ h ∈ ℋ, Measurable (ℓ h)) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ h ∈ ℋ, ∀ z : X × Y, |ℓ h z| ≤ M) :
    ∫ T : κ → X × Y, generalizationSupExcess P ℓ ℋ T ∂Measure.pi (fun _ : κ ↦ P) ≤
      ∫ p : (κ → X × Y) × (κ → X × Y),
        sSup ((fun h ↦ empiricalRisk ℓ p.2 h - empiricalRisk ℓ p.1 h) '' ℋ)
        ∂(Measure.pi (fun _ : κ ↦ P)).prod (Measure.pi (fun _ : κ ↦ P)) := by
  let μ : Measure (κ → X × Y) := Measure.pi fun _ : κ ↦ P
  let diffSup (p : (κ → X × Y) × (κ → X × Y)) : ℝ :=
    sSup ((fun h ↦ empiricalRisk ℓ p.2 h - empiricalRisk ℓ p.1 h) '' ℋ)
  have hpt : ∀ (T₁ T₂ : κ → X × Y), ∀ h ∈ ℋ,
      |empiricalRisk ℓ T₂ h - empiricalRisk ℓ T₁ h| ≤ 2 * M :=
    fun T₁ T₂ h hh ↦ by
      rw [empiricalRisk_def, empiricalRisk_def]
      exact (abs_sub _ _).trans (by
        linarith [abs_empiricalExpectation_le_of_bdd (hbdd h hh) T₂,
          abs_empiricalExpectation_le_of_bdd (hbdd h hh) T₁])
  have hbdd_diff : ∀ (T₁ T₂ : κ → X × Y),
      BddAbove ((fun h ↦ empiricalRisk ℓ T₂ h - empiricalRisk ℓ T₁ h) '' ℋ) :=
    fun T₁ T₂ ↦ ⟨2 * M, fun _ ⟨h, hh, hEq⟩ ↦ hEq ▸ (le_abs_self _).trans (hpt T₁ T₂ h hh)⟩
  have hdiff_meas : Measurable diffSup :=
    measurable_ghostDiffSup_of_pointwiseDense ℓ hsep hmeas hbdd
  have hdiff_int : Integrable diffSup (μ.prod μ) :=
    Integrable.of_bound hdiff_meas.aestronglyMeasurable (2 * M) (ae_of_all _ fun p ↦ by
      obtain ⟨h₀, hh₀⟩ := hne
      rw [Real.norm_eq_abs]
      exact abs_le.mpr
        ⟨(abs_le.mp (hpt p.1 p.2 h₀ hh₀)).1.trans (le_csSup (hbdd_diff p.1 p.2) ⟨h₀, hh₀, rfl⟩),
          csSup_le ⟨_, ⟨h₀, hh₀, rfl⟩⟩ fun _ ⟨h, hh, hEq⟩ ↦
            hEq ▸ (le_abs_self _).trans (hpt p.1 p.2 h hh)⟩)
  obtain ⟨𝒜₀, hsub, hcnt, hlim⟩ := hsep
  have hm𝒜 : ∀ f ∈ lossClass ℓ ℋ, Measurable f := by rintro _ ⟨h, hh, rfl⟩; exact hmeas h hh
  have hbdd𝒜 : ∀ f ∈ lossClass ℓ ℋ, ∀ z : X × Y, |f z| ≤ M := by
    rintro _ ⟨h, hh, rfl⟩; exact hbdd h hh
  have hG_int : Integrable (generalizationSupExcess P ℓ ℋ : (κ → X × Y) → ℝ) μ := by
    have heq : (generalizationSupExcess P ℓ ℋ : (κ → X × Y) → ℝ) =
        empiricalSupExcess P ((-·) '' 𝒜₀) := funext fun T ↦
      empiricalSupExcess_eq_of_pointwiseDense P (image_mono hsub)
        (by rintro _ ⟨f, hf, rfl⟩; exact (hm𝒜 f hf).neg)
        (C := M) (by rintro _ ⟨f, hf, rfl⟩ z; simpa only [Pi.neg_apply, abs_neg] using hbdd𝒜 f hf z)
        (by rintro _ ⟨f, hf, rfl⟩; obtain ⟨u, hu, hl⟩ := hlim f hf
            exact ⟨fun k ↦ -u k, fun k ↦ mem_image_of_mem _ (hu k), fun z ↦ (hl z).neg⟩) T
    rw [heq]
    exact integrable_empiricalSupExcess_of_bdd P (hcnt.image (-·))
      (by rintro _ ⟨f, hf, rfl⟩; exact (hm𝒜 f (hsub hf)).neg) hM
      (by rintro _ ⟨f, hf, rfl⟩ z; simpa only [Pi.neg_apply, abs_neg] using hbdd𝒜 f (hsub hf) z)
  refine (integral_mono_ae hG_int hdiff_int.integral_prod_left ?_).trans_eq
    (integral_prod diffSup hdiff_int).symm
  filter_upwards [hdiff_int.prod_right_ae] with T hT_int
  rw [generalizationSupExcess_eq_sSup]
  refine csSup_le (hne.image _) ?_
  rintro _ ⟨h, hh, rfl⟩; dsimp only
  have hint_h : Integrable (ℓ h) P :=
    Integrable.of_bound (hmeas h hh).aestronglyMeasurable M
      (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (hbdd h hh z))
  have hint_emp : Integrable (fun T' : κ → X × Y ↦ empiricalRisk ℓ T' h) μ :=
    integrable_empiricalExpectation (fun i ↦ measurable_pi_apply i)
      (fun i ↦ (measurePreserving_eval (fun _ : κ ↦ P) i).map_eq) hint_h
  have hmean : expectedRisk P ℓ h = ∫ T', empiricalRisk ℓ T' h ∂μ :=
    (integral_empiricalExpectation_pi (κ := κ) hint_h).symm
  rw [hmean, ← one_smul ℝ (empiricalRisk ℓ T h), ← probReal_univ (μ := μ), ← integral_const,
    ← integral_sub hint_emp (integrable_const _)]
  exact integral_mono (hint_emp.sub (integrable_const _)) hT_int fun T' ↦
    le_csSup (hbdd_diff T T') ⟨h, hh, rfl⟩

/-- **Rademacher-sign ghost-dataset symmetrisation inequality** (Section 3.3.2, lines 221–227):
introducing independent uniform Rademacher signs $\sigma_1, \dots, \sigma_n \in \{-1, +1\}$ does
not change the distribution of the symmetric difference $l(T'_i, h) - l(T_i, h)$, yielding
$\mathbb{E}_T[G_n(T)] \le \mathbb{E}_{\sigma, T, T'}\left[\sup_{h \in \mathcal{H}} \frac{1}{n}
\sum_{i=1}^n \sigma_i (l(T'_i, h) - l(T_i, h))\right]$. -/
theorem integral_generalizationSupExcess_le_rademacher_ghost_symmetrization
    {κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ]
    (P : Measure (X × Y)) [IsProbabilityMeasure P] (ℓ : (X → Y) → X × Y → ℝ)
    {ℋ : Set (X → Y)} (hne : ℋ.Nonempty)
    (hsep : HasCountablePointwiseDense (lossClass ℓ ℋ))
    (hmeas : ∀ h ∈ ℋ, Measurable (ℓ h)) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ h ∈ ℋ, ∀ z : X × Y, |ℓ h z| ≤ M) :
    ∫ T : κ → X × Y, generalizationSupExcess P ℓ ℋ T ∂Measure.pi (fun _ : κ ↦ P) ≤
      (2 ^ Fintype.card κ : ℝ)⁻¹ * ∑ σ : κ → ℤˣ,
        ∫ p : (κ → X × Y) × (κ → X × Y),
          sSup ((fun h ↦ ((Fintype.card κ : ℝ)⁻¹ *
            ∑ i : κ, ((σ i : ℤ) : ℝ) * (ℓ h (p.2 i) - ℓ h (p.1 i)))) '' ℋ)
          ∂(Measure.pi (fun _ : κ ↦ P)).prod (Measure.pi (fun _ : κ ↦ P)) := by
  let μ : Measure (κ → X × Y) := Measure.pi fun _ : κ ↦ P
  let diffSup (p : (κ → X × Y) × (κ → X × Y)) : ℝ :=
    sSup ((fun h ↦ empiricalRisk ℓ p.2 h - empiricalRisk ℓ p.1 h) '' ℋ)
  have hdiff_meas : Measurable diffSup :=
    measurable_ghostDiffSup_of_pointwiseDense ℓ hsep hmeas hbdd
  have hterm : ∀ σ : κ → ℤˣ,
      ∫ p : (κ → X × Y) × (κ → X × Y),
        sSup ((fun h ↦ ((Fintype.card κ : ℝ)⁻¹ *
          ∑ i : κ, ((σ i : ℤ) : ℝ) * (ℓ h (p.2 i) - ℓ h (p.1 i)))) '' ℋ) ∂(μ.prod μ) =
      ∫ p, diffSup p ∂(μ.prod μ) := fun σ ↦ by
    have hmp := measurePreserving_coordSwap P σ
    have hcomp : (fun p : (κ → X × Y) × (κ → X × Y) ↦
        sSup ((fun h ↦ ((Fintype.card κ : ℝ)⁻¹ *
          ∑ i : κ, ((σ i : ℤ) : ℝ) * (ℓ h (p.2 i) - ℓ h (p.1 i)))) '' ℋ)) =
        fun p ↦ diffSup (coordSwap σ p) := by
      funext p
      dsimp only [diffSup]
      congr 1; ext v
      simp only [mem_image, empiricalRisk_def, empiricalExpectation_sub_coordSwap]
    rw [hcomp]
    symm
    conv_lhs => rw [← hmp.map_eq]
    exact integral_map hmp.measurable.aemeasurable hdiff_meas.aestronglyMeasurable
  have havg : (2 ^ Fintype.card κ : ℝ)⁻¹ * ∑ σ : κ → ℤˣ,
      ∫ p : (κ → X × Y) × (κ → X × Y),
        sSup ((fun h ↦ ((Fintype.card κ : ℝ)⁻¹ *
          ∑ i : κ, ((σ i : ℤ) : ℝ) * (ℓ h (p.2 i) - ℓ h (p.1 i)))) '' ℋ) ∂(μ.prod μ) =
      ∫ p, diffSup p ∂(μ.prod μ) := by
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
      Fintype.card_units_int, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]
  rw [havg]
  exact integral_generalizationSupExcess_le_ghost_symmetrization P ℓ hne hsep hmeas hM hbdd

/-- **Population Rademacher complexity is the expectation of empirical Rademacher complexity**
(Section 3.3.3, line 248): $R_n(\mathcal{F}) = \mathbb{E}_T[\hat{R}_n(\mathcal{F})(T)]$. -/
theorem populationRademacherComplexity_eq_integral_empirical {α : Type*} [MeasurableSpace α]
    (κ : Type*) [Fintype κ] (P : Measure α) (ℱ : Set (α → ℝ)) :
    populationRademacherComplexity κ P ℱ =
      ∫ T : κ → α, empiricalRademacherComplexity ℱ T ∂Measure.pi (fun _ : κ ↦ P) :=
  rfl

/-- Negation invariance of `populationRademacherComplexity`:
$R_{\kappa, P}(-\mathcal{F}) = R_{\kappa, P}(\mathcal{F})$. -/
theorem populationRademacherComplexity_neg {α : Type*} [MeasurableSpace α]
    (κ : Type*) [Fintype κ] (P : Measure α) (ℱ : Set (α → ℝ)) :
    populationRademacherComplexity κ P ((-·) '' ℱ) =
      populationRademacherComplexity κ P ℱ := by
  simp_rw [populationRademacherComplexity_def, empiricalRademacherComplexity_neg]

/-- **Rademacher symmetrisation bound for $G_n$** (Section 3.3.2–3.3.3, lines 223–235):
for any pointwise-separable (possibly uncountable) loss class
$\mathcal{A} = \mathrm{lossClass}\;\ell\;\mathcal{H}$ with measurable losses bounded in absolute
value by $M$ (with $M = 1$ for $[0, 1]$-valued losses),
$\mathbb{E}_T[G_n(T)] \le 2 R_n(\mathcal{A})$. -/
theorem integral_generalizationSupExcess_le_two_mul_rademacher {κ : Type*} [Fintype κ]
    [Nonempty κ] (P : Measure (X × Y)) [IsProbabilityMeasure P] (ℓ : (X → Y) → X × Y → ℝ)
    {ℋ : Set (X → Y)} (hsep : HasCountablePointwiseDense (lossClass ℓ ℋ))
    (hmeas : ∀ h ∈ ℋ, Measurable (ℓ h)) {M : ℝ} (hM : 0 ≤ M)
    (hbdd : ∀ h ∈ ℋ, ∀ z : X × Y, |ℓ h z| ≤ M) :
    ∫ T : κ → X × Y, generalizationSupExcess P ℓ ℋ T ∂Measure.pi (fun _ : κ ↦ P) ≤
      2 * populationRademacherComplexity κ P (lossClass ℓ ℋ) := by
  rw [← populationRademacherComplexity_neg κ P (lossClass ℓ ℋ)]
  exact integral_empiricalSupExcess_le_two_mul_of_pointwiseDense P hsep.neg
    (by rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩; exact (hmeas h hh).neg) hM
    (by rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩ z; simpa only [Pi.neg_apply, abs_neg] using hbdd h hh z)

/-- The Rademacher PAC generalization bound
$\varepsilon = 4 R_n(\mathcal{A}) + \sqrt{\frac{2 \log(2/\delta)}{n}}$ from Section 3.3.3
(line 253). -/
def rademacherPACEpsilon (n : ℕ) (P : Measure (X × Y))
    (ℓ : (X → Y) → X × Y → ℝ) (ℋ : Set (X → Y)) (δ : ℝ) : ℝ :=
  4 * populationRademacherComplexity (Fin n) P (lossClass ℓ ℋ) +
    √(2 * Real.log (2 / δ) / (n : ℝ))

/-- Definitional expansion of `rademacherPACEpsilon`. -/
lemma rademacherPACEpsilon_def (n : ℕ) (P : Measure (X × Y))
    (ℓ : (X → Y) → X × Y → ℝ) (ℋ : Set (X → Y)) (δ : ℝ) :
    rademacherPACEpsilon n P ℓ ℋ δ =
      4 * populationRademacherComplexity (Fin n) P (lossClass ℓ ℋ) +
        √(2 * Real.log (2 / δ) / (n : ℝ)) := rfl

omit [MeasurableSpace (X × Y)] in
private lemma osc_of_mem_lossClass {ℓ : (X → Y) → X × Y → ℝ} {ℋ : Set (X → Y)}
    (hbdd : ∀ h ∈ ℋ, ∀ z, ℓ h z ∈ Icc (0 : ℝ) 1) :
    ∀ f ∈ lossClass ℓ ℋ, ∀ z z' : X × Y, |f z - f z'| ≤ 1 := by
  rintro _ ⟨h, hh, rfl⟩ z z'
  exact abs_sub_le_iff.mpr ⟨by linarith [(hbdd h hh z).2, (hbdd h hh z').1],
    by linarith [(hbdd h hh z').2, (hbdd h hh z).1]⟩

private lemma excessRisk_le_generalizationSupExcess_add_empiricalSupExcess
    (P : Measure (X × Y)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (ℓ : (X → Y) → X × Y → ℝ) {ℋ : Set (X → Y)}
    (hmeas : ∀ h ∈ ℋ, Measurable (ℓ h)) (hbdd : ∀ h ∈ ℋ, ∀ z, ℓ h z ∈ Icc (0 : ℝ) 1)
    {hHat : (Fin n → X × Y) → (X → Y)} (herm : ∀ T, IsEmpiricalRiskMinimizer ℓ ℋ T (hHat T))
    {hStar : X → Y} (hStar_mem : hStar ∈ ℋ) (T : Fin n → X × Y) :
    excessRisk P ℓ (hHat T) hStar ≤
      generalizationSupExcess P ℓ ℋ T + empiricalSupExcess P (lossClass ℓ ℋ) T := by
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hi𝒜 : ∀ f ∈ lossClass ℓ ℋ, Integrable f P := by
    rintro _ ⟨h, hh, rfl⟩
    exact Integrable.of_bound (hmeas h hh).aestronglyMeasurable 1 (ae_of_all P fun z ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hbdd h hh z).1]; exact (hbdd h hh z).2)
  have hosc𝒜 := osc_of_mem_lossClass hbdd
  have hpt₁ : expectedRisk P ℓ (hHat T) - empiricalRisk ℓ T (hHat T) ≤
      generalizationSupExcess P ℓ ℋ T := by
    have hle := le_empiricalSupExcess (bddAbove_empiricalSupExcess_of_osc
      (ℱ := (-·) '' lossClass ℓ ℋ) P (by rintro _ ⟨f, hf, rfl⟩; exact (hi𝒜 f hf).neg) (B := 1)
      (by rintro _ ⟨f, hf, rfl⟩ z z'
          simpa only [Pi.neg_apply, neg_sub_neg, abs_sub_comm] using hosc𝒜 f hf z z') T)
      ⟨ℓ (hHat T), ⟨hHat T, (herm T).1, rfl⟩, rfl⟩
    simpa only [Pi.neg_def, empiricalExpectation_neg, integral_neg, expectedRisk_def,
      empiricalRisk_def, generalizationSupExcess_def, sub_neg_eq_add, neg_add_eq_sub] using hle
  have hpt₂ : empiricalRisk ℓ T hStar - expectedRisk P ℓ hStar ≤
      empiricalSupExcess P (lossClass ℓ ℋ) T :=
    le_empiricalSupExcess (bddAbove_empiricalSupExcess_of_osc P hi𝒜 hosc𝒜 T)
      ⟨hStar, hStar_mem, rfl⟩
  rw [excessRisk_def]; linarith [(herm T).2 hStar hStar_mem]

private lemma exists_measurable_rademacher_bad_event
    (P : Measure (X × Y)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (ℓ : (X → Y) → X × Y → ℝ) {ℋ : Set (X → Y)}
    (hsep : HasCountablePointwiseDense (lossClass ℓ ℋ))
    (hmeas : ∀ h ∈ ℋ, Measurable (ℓ h)) (hbdd : ∀ h ∈ ℋ, ∀ z, ℓ h z ∈ Icc (0 : ℝ) 1)
    {hHat : (Fin n → X × Y) → (X → Y)} (herm : ∀ T, IsEmpiricalRiskMinimizer ℓ ℋ T (hHat T))
    {hStar : X → Y} (hStar_mem : hStar ∈ ℋ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) :
    ∃ E : Set (Fin n → X × Y), MeasurableSet E ∧ (Measure.pi fun _ : Fin n ↦ P).real E ≤ δ ∧
      {T | rademacherPACEpsilon n P ℓ ℋ δ ≤ excessRisk P ℓ (hHat T) hStar} ⊆ E ∧
      Eᶜ ⊆ {T | excessRisk P ℓ (hHat T) hStar ≤ rademacherPACEpsilon n P ℓ ℋ δ} := by
  let Pn : Measure (Fin n → X × Y) := Measure.pi fun _ : Fin n ↦ P
  have : IsProbabilityMeasure Pn := by dsimp [Pn]; infer_instance
  let 𝒜 : Set (X × Y → ℝ) := lossClass ℓ ℋ
  let u : ℝ := √(2 * Real.log (2 / δ) / (n : ℝ)) / 2
  let E₁ : Set (Fin n → X × Y) :=
    {T | (∫ T', generalizationSupExcess P ℓ ℋ T' ∂Pn) + u ≤ generalizationSupExcess P ℓ ℋ T}
  let E₂ : Set (Fin n → X × Y) :=
    {T | u ≤ empiricalSupExcess P 𝒜 T - ∫ T', empiricalSupExcess P 𝒜 T' ∂Pn}
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have hm𝒜 : ∀ f ∈ 𝒜, Measurable f := by rintro _ ⟨h, hh, rfl⟩; exact hmeas h hh
  have hosc𝒜 := osc_of_mem_lossClass hbdd
  have habs𝒜 : ∀ h ∈ ℋ, ∀ z : X × Y, |ℓ h z| ≤ 1 := fun h hh z ↦ by
    rw [abs_of_nonneg (hbdd h hh z).1]; exact (hbdd h hh z).2
  have habs𝒜' : ∀ f ∈ 𝒜, ∀ z : X × Y, |f z| ≤ 1 := by rintro _ ⟨h, hh, rfl⟩ z; exact habs𝒜 h hh z
  have hsym₁ := integral_generalizationSupExcess_le_two_mul_rademacher (κ := Fin n)
    P ℓ hsep hmeas zero_le_one habs𝒜
  have hsym₂ := integral_empiricalSupExcess_le_two_mul_of_pointwiseDense (κ := Fin n)
    P hsep hm𝒜 zero_le_one habs𝒜'
  have hu_nn : 0 ≤ u := div_nonneg (Real.sqrt_nonneg _) zero_le_two
  have hexp_u : Real.exp (-2 * (n : ℝ) * u ^ 2) = δ / 2 := by
    have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg ((one_le_div hδ).mpr hδ2)
    have hu_sq : u ^ 2 = (2 * Real.log (2 / δ) / (n : ℝ)) / 4 := by
      dsimp [u]; rw [div_pow, Real.sq_sqrt (div_nonneg (by positivity) hn_pos.le)]; norm_num
    rw [show -2 * (n : ℝ) * u ^ 2 = -Real.log (2 / δ) by rw [hu_sq]; field_simp [hn_pos.ne']; ring,
      Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ), inv_div]
  have htail₁ : Pn.real E₁ ≤ δ / 2 := (measureReal_generalizationSupExcess_ge_integral_add_le
    P hn ℓ hsep hmeas habs𝒜 (fun h hh ↦ hosc𝒜 (ℓ h) ⟨h, hh, rfl⟩) hu_nn).trans_eq hexp_u
  have htail₂ : Pn.real E₂ ≤ δ / 2 := (measureReal_empiricalSupExcess_sub_ge_le_of_pointwiseDense
    P hn hsep hm𝒜 habs𝒜' hosc𝒜 hu_nn).trans_eq hexp_u
  have hmE₁ : MeasurableSet E₁ := measurableSet_le measurable_const
    (measurable_empiricalSupExcess_of_pointwiseDense P hsep.neg
      (by rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩; exact (hmeas h hh).neg) (C := 1)
      (by rintro _ ⟨_, ⟨h, hh, rfl⟩, rfl⟩ z; simpa only [Pi.neg_apply, abs_neg] using habs𝒜 h hh z))
  have hmE₂ : MeasurableSet E₂ := measurableSet_le measurable_const
    ((measurable_empiricalSupExcess_of_pointwiseDense P hsep hm𝒜 habs𝒜').sub measurable_const)
  have hlt : ∀ T, T ∉ E₁ ∪ E₂ →
      excessRisk P ℓ (hHat T) hStar < rademacherPACEpsilon n P ℓ ℋ δ := fun T hT ↦ by
    rw [mem_union, not_or] at hT
    dsimp only [E₁, E₂, mem_ofPred_eq] at hT
    have hexcess := excessRisk_le_generalizationSupExcess_add_empiricalSupExcess
      P hn ℓ hmeas hbdd herm hStar_mem T
    rw [rademacherPACEpsilon_def, show √(2 * Real.log (2 / δ) / (n : ℝ)) = 2 * u by dsimp [u]; ring]
    linarith [not_le.mp hT.1, not_le.mp hT.2]
  refine ⟨E₁ ∪ E₂, hmE₁.union hmE₂,
    (measureReal_union_le E₁ E₂).trans ((add_le_add htail₁ htail₂).trans_eq (add_halves δ)),
    fun T hT ↦ by_contra fun hnot ↦ not_lt_of_ge (by simpa only [mem_ofPred_eq] using hT)
      (hlt T hnot),
    fun T hT ↦ (hlt T hT).le⟩

/-- **Rademacher PAC generalization bound for infinite hypothesis classes** (Section 3.3.3,
lines 251–258): for any (possibly uncountable) hypothesis class `ℋ` whose loss class $\mathcal{A}$
is pointwise-separable with measurable $[0, 1]$-valued losses, any ERM selector `hHat`, any
`hStar ∈ ℋ`, and any $\delta \in (0, 2]$,
$\mathbb{P}_{T \sim P^{\otimes n}}\left(L_P(\hat{h}(T)) - L_P(h^*) \ge
  4 R_n(\mathcal{A}) + \sqrt{\frac{2\log(2/\delta)}{n}}\right) \le \delta$. -/
theorem measureReal_excessRisk_ge_rademacher_pac_le
    (P : Measure (X × Y)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (ℓ : (X → Y) → X × Y → ℝ) {ℋ : Set (X → Y)}
    (hsep : HasCountablePointwiseDense (lossClass ℓ ℋ))
    (hmeas : ∀ h ∈ ℋ, Measurable (ℓ h)) (hbdd : ∀ h ∈ ℋ, ∀ z, ℓ h z ∈ Icc (0 : ℝ) 1)
    {hHat : (Fin n → X × Y) → (X → Y)}
    (herm : ∀ T, IsEmpiricalRiskMinimizer ℓ ℋ T (hHat T))
    {hStar : X → Y} (hStar_mem : hStar ∈ ℋ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) :
    (Measure.pi fun _ : Fin n ↦ P).real
        {T : Fin n → X × Y |
          rademacherPACEpsilon n P ℓ ℋ δ ≤ excessRisk P ℓ (hHat T) hStar} ≤ δ := by
  obtain ⟨E, _, hE_le, hsub, _⟩ := exists_measurable_rademacher_bad_event
    P hn ℓ hsep hmeas hbdd herm hStar_mem hδ hδ2
  exact (measureReal_mono hsub (measure_ne_top (Measure.pi fun _ : Fin n ↦ P) _)).trans hE_le

/-- **PAC-bound form (Definition 1) for infinite pointwise-separable hypothesis classes**
(Section 3.3.3, line 253): any ERM selector `hHat` on `ℋ` satisfies `IsPACBound` at
$\varepsilon = 4 R_n(\mathcal{A}) + \sqrt{2 \log(2/\delta) / n}$. -/
theorem isPACBound_rademacher
    (P : Measure (X × Y)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (ℓ : (X → Y) → X × Y → ℝ) {ℋ : Set (X → Y)}
    (hsep : HasCountablePointwiseDense (lossClass ℓ ℋ))
    (hmeas : ∀ h ∈ ℋ, Measurable (ℓ h)) (hbdd : ∀ h ∈ ℋ, ∀ z, ℓ h z ∈ Icc (0 : ℝ) 1)
    {hHat : (Fin n → X × Y) → (X → Y)}
    (herm : ∀ T, IsEmpiricalRiskMinimizer ℓ ℋ T (hHat T))
    {hStar : X → Y} (hStar_mem : hStar ∈ ℋ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) :
    IsPACBound P ℓ hStar hHat (rademacherPACEpsilon n P ℓ ℋ δ) δ := by
  have hsub : {T : Fin n → X × Y |
      rademacherPACEpsilon n P ℓ ℋ δ < excessRisk P ℓ (hHat T) hStar} ⊆
      {T : Fin n → X × Y |
        rademacherPACEpsilon n P ℓ ℋ δ ≤ excessRisk P ℓ (hHat T) hStar} :=
    fun _ hT ↦ le_of_lt (by simpa only [mem_ofPred_eq] using hT)
  exact (measureReal_mono hsub (measure_ne_top (Measure.pi fun _ : Fin n ↦ P) _)).trans
    (measureReal_excessRisk_ge_rademacher_pac_le
      P hn ℓ hsep hmeas hbdd herm hStar_mem hδ hδ2)

/-- **Confidence form ($1 - \delta$) of the Rademacher PAC generalization bound** (Section 3.3.3,
line 253): under the hypotheses of `measureReal_excessRisk_ge_rademacher_pac_le`, with
probability at least $1 - \delta$,
$L_P(\hat{h}(T)) - L_P(h^*) \le 4 R_n(\mathcal{A}) + \sqrt{\frac{2\log(2/\delta)}{n}}$. -/
theorem measureReal_excessRisk_le_rademacher_pac_ge_one_sub_delta
    (P : Measure (X × Y)) [IsProbabilityMeasure P] {n : ℕ} (hn : 0 < n)
    (ℓ : (X → Y) → X × Y → ℝ) {ℋ : Set (X → Y)}
    (hsep : HasCountablePointwiseDense (lossClass ℓ ℋ))
    (hmeas : ∀ h ∈ ℋ, Measurable (ℓ h)) (hbdd : ∀ h ∈ ℋ, ∀ z, ℓ h z ∈ Icc (0 : ℝ) 1)
    {hHat : (Fin n → X × Y) → (X → Y)}
    (herm : ∀ T, IsEmpiricalRiskMinimizer ℓ ℋ T (hHat T))
    {hStar : X → Y} (hStar_mem : hStar ∈ ℋ) {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {T : Fin n → X × Y |
        excessRisk P ℓ (hHat T) hStar ≤ rademacherPACEpsilon n P ℓ ℋ δ} := by
  let Pn : Measure (Fin n → X × Y) := Measure.pi fun _ : Fin n ↦ P
  have : IsProbabilityMeasure Pn := by dsimp [Pn]; infer_instance
  obtain ⟨E, hmE, hE_le, _, hcompl_sub⟩ := exists_measurable_rademacher_bad_event
    P hn ℓ hsep hmeas hbdd herm hStar_mem hδ hδ2
  have hcompl_eq : Pn.real Eᶜ = 1 - Pn.real E := probReal_compl_eq_one_sub hmE
  exact (sub_le_sub_left hE_le 1).trans
    (hcompl_eq.symm.trans_le (measureReal_mono hcompl_sub (measure_ne_top Pn _)))

end McDiarmidAndRademacher

/-! ### 3. Concrete Uncountable Infinite Hypothesis-Class Witness -/

section UncountableWitness

/-- **Intended-domain witness for infinite uncountable hypothesis classes** (Section 3.3):
on `ℝ × ℝ` equipped with the non-degenerate product Rademacher distribution, the continuum-sized
linear model class $\mathcal{H} = \{x \mapsto \theta x : \theta \in [0, 1]\}$ under truncated
absolute loss $l((x, y), h) = \min(1, |y - h(x)|)$ is uncountable, has a pointwise-separable
loss class, admits an empirical risk minimizer for every sample size $n \ge 1$, and satisfies
both `IsPACBound` and the $1 - \delta$ Rademacher PAC confidence bound for all $\delta \in (0, 2]$.
-/
theorem exists_uncountable_rademacher_pac_witness :
    ∃ (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P)
      (ℓ : (ℝ → ℝ) → ℝ × ℝ → ℝ) (ℋ : Set (ℝ → ℝ)) (hStar : ℝ → ℝ),
      ¬ ℋ.Countable ∧
      HasCountablePointwiseDense (lossClass ℓ ℋ) ∧
      hStar ∈ ℋ ∧
      ∀ (n : ℕ), 0 < n →
        ∃ hHat : (Fin n → ℝ × ℝ) → (ℝ → ℝ),
          (∀ T, IsEmpiricalRiskMinimizer ℓ ℋ T (hHat T)) ∧
          ∀ (δ : ℝ), 0 < δ → δ ≤ 2 →
            IsPACBound (n := n) P ℓ hStar hHat (rademacherPACEpsilon n P ℓ ℋ δ) δ ∧
            1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
              {T : Fin n → ℝ × ℝ |
                excessRisk P ℓ (hHat T) hStar ≤ rademacherPACEpsilon n P ℓ ℋ δ} := by
  let P : Measure (ℝ × ℝ) :=
    TauCeti.Probability.rademacherMeasure.prod TauCeti.Probability.rademacherMeasure
  let ℓ : (ℝ → ℝ) → ℝ × ℝ → ℝ := fun h z ↦ min 1 |z.2 - h z.1|
  let ℋ : Set (ℝ → ℝ) := (fun (θ : ℝ) (x : ℝ) ↦ θ * x) '' Icc (0 : ℝ) 1
  let hStar : ℝ → ℝ := fun x ↦ (0 : ℝ) * x
  have hunc : ¬ ℋ.Countable := fun hcnt ↦ by
    have himg : (fun f : ℝ → ℝ ↦ f 1) '' ℋ = Icc (0 : ℝ) 1 := by
      ext θ; simp only [ℋ, mem_image]
      exact ⟨fun ⟨_, ⟨t, ht, rfl⟩, h⟩ ↦ by simpa [← h] using ht,
        fun hθ ↦ ⟨fun x ↦ θ * x, ⟨θ, hθ, rfl⟩, mul_one θ⟩⟩
    have hle : Cardinal.mk (Icc (0 : ℝ) 1) ≤ Cardinal.aleph0 :=
      (himg ▸ hcnt.image (fun f ↦ f 1)).le_aleph0
    rw [Cardinal.mk_Icc_real zero_lt_one] at hle
    exact not_lt_of_ge hle Cardinal.aleph0_lt_continuum
  have hsep : HasCountablePointwiseDense (lossClass ℓ ℋ) := by
    rw [show lossClass ℓ ℋ = (fun θ (z : ℝ × ℝ) ↦ min 1 |z.2 - θ * z.1|) '' Icc (0 : ℝ) 1 by
      rw [lossClass_def, ← image_comp]; rfl]
    exact hasCountablePointwiseDense_image_of_continuous (Icc (0 : ℝ) 1) _ fun z ↦
      continuous_const.min ((continuous_const.sub (continuous_id.mul continuous_const)).abs)
  have hmeas : ∀ h ∈ ℋ, Measurable (ℓ h) := by
    rintro _ ⟨θ, _, rfl⟩
    exact (continuous_const.min
      ((continuous_snd.sub (continuous_const.mul continuous_fst)).abs)).measurable
  have hbdd : ∀ h ∈ ℋ, ∀ z : ℝ × ℝ, ℓ h z ∈ Icc (0 : ℝ) 1 := fun h _ z ↦
    ⟨le_min zero_le_one (abs_nonneg _), min_le_left _ _⟩
  have hStar_mem : hStar ∈ ℋ := ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
  refine ⟨P, inferInstance, ℓ, ℋ, hStar, hunc, hsep, hStar_mem, fun n hn ↦ ?_⟩
  have hex_erm : ∀ T : Fin n → ℝ × ℝ, ∃ hHat : ℝ → ℝ, IsEmpiricalRiskMinimizer ℓ ℋ T hHat :=
    fun T ↦ by
      have hcont : Continuous (fun θ : ℝ ↦ empiricalRisk ℓ T (fun x ↦ θ * x)) := by
        simp_rw [empiricalRisk_eq_sum]
        exact continuous_const.mul (continuous_finsetSum _ fun i _ ↦
          continuous_const.min ((continuous_const.sub (continuous_id.mul continuous_const)).abs))
      obtain ⟨θ₀, hθ₀_mem, hθ₀_min⟩ :=
        isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr zero_le_one) hcont.continuousOn
      exact ⟨fun x ↦ θ₀ * x, ⟨θ₀, hθ₀_mem, rfl⟩, by rintro _ ⟨θ, hθ, rfl⟩; exact hθ₀_min hθ⟩
  choose hHat herm using hex_erm
  exact ⟨hHat, herm, fun δ hδ hδ2 ↦ ⟨
    isPACBound_rademacher P hn ℓ hsep hmeas hbdd herm hStar_mem hδ hδ2,
    measureReal_excessRisk_le_rademacher_pac_ge_one_sub_delta
      P hn ℓ hsep hmeas hbdd herm hStar_mem hδ hδ2⟩⟩

end UncountableWitness

end Papers.arxiv_2402_14759
