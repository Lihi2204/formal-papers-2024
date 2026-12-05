module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lasse Leskelä, "Information Divergences and
   Likelihood Ratios of Poisson Processes and Point Patterns", arXiv:2404.00294 (v2),
   https://arxiv.org/abs/2404.00294, DOI: https://doi.org/10.1109/tit.2024.3472448. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_00294.TsallisDivergence

import Mathlib.Probability.Kernel.Composition.WithDensity
import Mathlib.Probability.Kernel.RadonNikodym

/-!
# Disintegration of Generalized Tsallis Divergences

Disintegration formulas for generalized Tsallis divergences $T_\alpha(\lambda \otimes K \Vert
\mu \otimes L)$ of composition-products of $\sigma$-finite base measures $\lambda, \mu$ on $S_1$
with probability (Markov) kernels $K, L$ from $S_1$ into $S_2$, together with separable /
countably generated corollaries requiring no auxiliary dominating kernel, in Lasse Leskelä,
*"Information divergences and likelihood ratios of Poisson processes and point patterns"*
(`arXiv:2404.00294v2`).

## Main declarations

* **Disintegration under joint kernel densities (`\label{the:TsallisKernel}`)**:
  * `measurable_tsallisDiv_kernel_of_densities`: measurability of
    $t \mapsto T_\alpha(K_t \Vert L_t)$ under joint measurable densities relative to an arbitrary
    (not necessarily s-finite) kernel $M$.
  * `tsallisDiv_zero_compProd_of_densities`: order-zero disintegration
    $T_0(\lambda \otimes K \Vert \mu \otimes L) = T_0(\lambda \Vert \mu) +
    \int_{\{f \ne 0\}} T_0(K_t \Vert L_t) \, \mu(dt)$.
  * `tsallisDiv_one_compProd_of_densities`: unit-order (Kullback–Leibler)
    disintegration $T_1(\lambda \otimes K \Vert \mu \otimes L) = T_1(\lambda \Vert \mu) +
    \int_{S_1} T_1(K_t \Vert L_t) \, \lambda(dt)$.
  * `tsallisDiv_ne_zero_one_compProd_of_densities`: generic-order
    ($\alpha \notin \{0, 1\}$) disintegration
    $T_\alpha(\lambda \otimes K \Vert \mu \otimes L) = T_\alpha(\lambda \Vert \mu) +
    \int_{S_1} T_\alpha(K_t \Vert L_t) \, f_t^\alpha g_t^{1 - \alpha} \, \nu(dt)$.
  * `tsallisDiv_compProd_of_densities`: unified all-order disintegration formula
    matching `\eqref{eq:TsallisKernel}`.
  * `tsallisDiv_compProd_of_kernel_densities`: canonical $\nu$-free disintegration
    in terms of Radon–Nikodym derivatives against $\lambda + \mu$.
* **Disintegration for countably generated target spaces**:
  * `measurable_tsallisDiv_kernel`,
    `tsallisDiv_zero_compProd`,
    `tsallisDiv_one_compProd`,
    `tsallisDiv_ne_zero_one_compProd`,
    `tsallisDiv_compProd`,
    `tsallisDiv_zero_compProd_of_measure_densities`,
    `tsallisDiv_ne_zero_one_compProd_of_measure_densities`,
    `tsallisDiv_compProd_of_measure_densities`.
* **Intended-domain infinite-measure benchmark**:
  * `exists_tsallisDiv_compProd_volume_real`.

## Source correspondence

Anchored to `MemoWithLeftovers-v2.01-clean.tex`
(Section 3.5 and Section 7.2, lines 678–754 and 1870–1986):

* `\label{the:TsallisKernel}`, `\label{eq:TsallisKernelMeasurable}`, `\label{eq:TsallisKernel}`
  (Theorem 3.12, `lines 708–739`, proof in `\label{sec:TsallisKernelProof}`, `lines 1870–1986`):
  `measurable_tsallisDiv_kernel_of_densities`,
  `tsallisDiv_zero_compProd_of_densities`,
  `tsallisDiv_one_compProd_of_densities`,
  `tsallisDiv_ne_zero_one_compProd_of_densities`,
  `tsallisDiv_compProd_of_densities`,
  `tsallisDiv_compProd_of_kernel_densities`.
* Separable / countably generated sufficiency remark (`lines 744–750`):
  `measurable_tsallisDiv_kernel`, `tsallisDiv_zero_compProd`, `tsallisDiv_one_compProd`,
  `tsallisDiv_ne_zero_one_compProd`, `tsallisDiv_compProd`,
  `tsallisDiv_zero_compProd_of_measure_densities`,
  `tsallisDiv_ne_zero_one_compProd_of_measure_densities`,
  `tsallisDiv_compProd_of_measure_densities`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2404_00294

open MeasureTheory ProbabilityTheory Set Filter InformationTheory
open scoped ENNReal NNReal ProbabilityTheory


/-! ### 1. Disintegration of Tsallis divergences under joint kernel densities -/

section KernelDensityDisintegration

variable {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]

private lemma sigmaFinite_compProd (μ : Measure S₁) [SigmaFinite μ]
    (κ : Kernel S₁ S₂) [IsFiniteKernel κ] : SigmaFinite (μ ⊗ₘ κ) := by
  refine ⟨⟨{
    set := fun n ↦ spanningSets μ n ×ˢ (Set.univ : Set S₂)
    set_mem := fun _ ↦ trivial
    finite := fun n ↦ by
      rw [Measure.compProd_apply_prod (measurableSet_spanningSets μ n) MeasurableSet.univ]
      calc
        ∫⁻ a in spanningSets μ n, κ a Set.univ ∂μ
          ≤ ∫⁻ _ in spanningSets μ n, κ.bound ∂μ :=
            setLIntegral_mono' (measurableSet_spanningSets μ n) fun a _ ↦
              κ.measure_le_bound a Set.univ
        _ = κ.bound * μ (spanningSets μ n) := by
            rw [setLIntegral_const]
        _ < ∞ := ENNReal.mul_lt_top κ.bound_lt_top (measure_spanningSets_lt_top μ n)
    spanning := by
      rw [← Set.iUnion_prod_const, iUnion_spanningSets μ, Set.univ_prod_univ] }⟩⟩

private lemma nnreal_div_add_mul_self (a b : ℝ≥0) : (a / (a + b)) * (a + b) = a := by
  rcases eq_or_ne (a + b) 0 with hab | hab
  · have ha : a = 0 := (add_eq_zero.1 hab).1
    simp [ha]
  · exact div_mul_cancel₀ a hab

private lemma normalized_kernel_densities {K L M : Kernel S₁ S₂}
    {k ℓ : S₁ × S₂ → ℝ≥0} (hk : Measurable k) (hℓ : Measurable ℓ)
    (hK : ∀ t, K t = (M t).withDensity (fun x ↦ (k (t, x) : ℝ≥0∞)))
    (hL : ∀ t, L t = (M t).withDensity (fun x ↦ (ℓ (t, x) : ℝ≥0∞))) :
    let k' : S₁ × S₂ → ℝ≥0 := fun p ↦ k p / (k p + ℓ p)
    let ℓ' : S₁ × S₂ → ℝ≥0 := fun p ↦ ℓ p / (k p + ℓ p)
    Measurable k' ∧ Measurable ℓ' ∧
      (∀ t, K t = ((K + L) t).withDensity (fun x ↦ (k' (t, x) : ℝ≥0∞))) ∧
      (∀ t, L t = ((K + L) t).withDensity (fun x ↦ (ℓ' (t, x) : ℝ≥0∞))) := by
  intro k' ℓ'
  have hk' : Measurable k' := hk.div (hk.add hℓ)
  have hℓ' : Measurable ℓ' := hℓ.div (hk.add hℓ)
  refine ⟨hk', hℓ', fun t ↦ ?_, fun t ↦ ?_⟩
  · ext s hs
    have hk_meas : Measurable (fun x : S₂ ↦ (k (t, x) : ℝ≥0∞)) := by fun_prop
    have hsum_meas : Measurable (fun x : S₂ ↦ ((k (t, x) + ℓ (t, x) : ℝ≥0) : ℝ≥0∞)) := by fun_prop
    have hk'_meas : Measurable (fun x : S₂ ↦ (k' (t, x) : ℝ≥0∞)) :=
      (hk'.comp measurable_prodMk_left).coe_nnreal_ennreal
    have hKLt : (K + L) t =
        (M t).withDensity (fun x ↦ ((k (t, x) + ℓ (t, x) : ℝ≥0) : ℝ≥0∞)) := by
      change K t + L t = _
      rw [hK t, hL t, ← withDensity_add_left hk_meas]
      rfl
    rw [withDensity_apply _ hs, hKLt,
      setLIntegral_withDensity_eq_setLIntegral_mul (M t) hsum_meas hk'_meas hs,
      hK t, withDensity_apply _ hs]
    refine setLIntegral_congr_fun hs fun x _ ↦ ?_
    dsimp only [Pi.mul_apply, k']
    rw [← ENNReal.coe_mul, mul_comm, nnreal_div_add_mul_self]
  · ext s hs
    have hk_meas : Measurable (fun x : S₂ ↦ (k (t, x) : ℝ≥0∞)) := by fun_prop
    have hsum_meas : Measurable (fun x : S₂ ↦ ((k (t, x) + ℓ (t, x) : ℝ≥0) : ℝ≥0∞)) := by fun_prop
    have hℓ'_meas : Measurable (fun x : S₂ ↦ (ℓ' (t, x) : ℝ≥0∞)) :=
      (hℓ'.comp measurable_prodMk_left).coe_nnreal_ennreal
    have hKLt : (K + L) t =
        (M t).withDensity (fun x ↦ ((k (t, x) + ℓ (t, x) : ℝ≥0) : ℝ≥0∞)) := by
      change K t + L t = _
      rw [hK t, hL t, ← withDensity_add_left hk_meas]
      rfl
    rw [withDensity_apply _ hs, hKLt,
      setLIntegral_withDensity_eq_setLIntegral_mul (M t) hsum_meas hℓ'_meas hs,
      hL t, withDensity_apply _ hs]
    refine setLIntegral_congr_fun hs fun x _ ↦ ?_
    dsimp only [Pi.mul_apply, ℓ']
    rw [← ENNReal.coe_mul, mul_comm, add_comm (k (t, x)) (ℓ (t, x)), nnreal_div_add_mul_self]

/-- **Measurability of fiberwise Tsallis divergence**: if finite kernels $K, L$ from $S_1$ into
$S_2$ admit jointly measurable densities $k, \ell : S_1 \times S_2 \to \mathbb{R}_+$ with respect to
an arbitrary kernel $M$, then $t \mapsto T_\alpha(K_t \Vert L_t)$ is measurable on $S_1$ for every
order $\alpha \in \mathbb{R}_+$. -/
theorem measurable_tsallisDiv_kernel_of_densities (α : ℝ≥0)
    {K L M : Kernel S₁ S₂} [IsFiniteKernel K] [IsFiniteKernel L]
    {k ℓ : S₁ × S₂ → ℝ≥0} (hk : Measurable k) (hℓ : Measurable ℓ)
    (hK : ∀ t, K t = (M t).withDensity (fun x ↦ (k (t, x) : ℝ≥0∞)))
    (hL : ∀ t, L t = (M t).withDensity (fun x ↦ (ℓ (t, x) : ℝ≥0∞))) :
    Measurable (fun t : S₁ ↦ tsallisDiv α (K t) (L t)) := by
  obtain ⟨hk', hℓ', hK', hL'⟩ := normalized_kernel_densities hk hℓ hK hL
  let k' : S₁ × S₂ → ℝ≥0 := fun p ↦ k p / (k p + ℓ p)
  let ℓ' : S₁ × S₂ → ℝ≥0 := fun p ↦ ℓ p / (k p + ℓ p)
  have heq : (fun t : S₁ ↦ tsallisDiv α (K t) (L t)) =
      fun t : S₁ ↦ ∫⁻ x, tsallisIntegrand α (k' (t, x)) (ℓ' (t, x)) ∂((K + L) t) := by
    ext t
    exact tsallisDiv_eq_lintegral_of_densities α
      (hk'.comp measurable_prodMk_left) (hℓ'.comp measurable_prodMk_left) (hK' t) (hL' t)
  rw [heq]
  have hmeas_int : Measurable (fun p : S₁ × S₂ ↦ tsallisIntegrand α (k' p) (ℓ' p)) :=
    (measurable_tsallisIntegrand α).comp (hk'.prodMk hℓ')
  exact hmeas_int.lintegral_kernel_prod_right'

private lemma tsallisDiv_compProd_eq_lintegral_add (α : ℝ≥0)
    {la μ ν : Measure S₁} [SigmaFinite la] [SigmaFinite μ] [SigmaFinite ν]
    {K L M : Kernel S₁ S₂} [IsFiniteKernel K] [IsFiniteKernel L]
    {f g : S₁ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hla : la = ν.withDensity (fun t ↦ (f t : ℝ≥0∞)))
    (hmu : μ = ν.withDensity (fun t ↦ (g t : ℝ≥0∞)))
    {k ℓ : S₁ × S₂ → ℝ≥0} (hk : Measurable k) (hℓ : Measurable ℓ)
    (hK : ∀ t, K t = (M t).withDensity (fun x ↦ (k (t, x) : ℝ≥0∞)))
    (hL : ∀ t, L t = (M t).withDensity (fun x ↦ (ℓ (t, x) : ℝ≥0∞))) :
    let k' : S₁ × S₂ → ℝ≥0 := fun p ↦ k p / (k p + ℓ p)
    let ℓ' : S₁ × S₂ → ℝ≥0 := fun p ↦ ℓ p / (k p + ℓ p)
    tsallisDiv α (la ⊗ₘ K) (μ ⊗ₘ L) =
      ∫⁻ t, (∫⁻ x, tsallisIntegrand α (f t * k' (t, x)) (g t * ℓ' (t, x)) ∂((K + L) t)) ∂ν := by
  intro k' ℓ'
  obtain ⟨hk', hℓ', hK', hL'⟩ := normalized_kernel_densities hk hℓ hK hL
  have h_sf_laK : SigmaFinite (la ⊗ₘ K) := sigmaFinite_compProd la K
  have h_sf_muL : SigmaFinite (μ ⊗ₘ L) := sigmaFinite_compProd μ L
  have h_sf_nuM : SigmaFinite (ν ⊗ₘ (K + L)) := sigmaFinite_compProd ν (K + L)
  have hK_ker : K = Kernel.withDensity (K + L) (fun t x ↦ (k' (t, x) : ℝ≥0∞)) := by
    ext t : 1
    rw [Kernel.withDensity_apply _ hk'.coe_nnreal_ennreal]
    exact hK' t
  have hL_ker : L = Kernel.withDensity (K + L) (fun t x ↦ (ℓ' (t, x) : ℝ≥0∞)) := by
    ext t : 1
    rw [Kernel.withDensity_apply _ hℓ'.coe_nnreal_ennreal]
    exact hL' t
  have hlaK_wd : la ⊗ₘ K =
      (ν ⊗ₘ (K + L)).withDensity (fun p ↦ ((f p.1 * k' p : ℝ≥0) : ℝ≥0∞)) := by
    conv_lhs => rw [hla, hK_ker]
    rw [Measure.withDensity_compProd_withDensity hf.coe_nnreal_ennreal hk'.coe_nnreal_ennreal]
    simp_rw [ENNReal.coe_mul]
  have hmuL_wd : μ ⊗ₘ L =
      (ν ⊗ₘ (K + L)).withDensity (fun p ↦ ((g p.1 * ℓ' p : ℝ≥0) : ℝ≥0∞)) := by
    conv_lhs => rw [hmu, hL_ker]
    rw [Measure.withDensity_compProd_withDensity hg.coe_nnreal_ennreal hℓ'.coe_nnreal_ennreal]
    simp_rw [ENNReal.coe_mul]
  have hfk_meas : Measurable (fun p : S₁ × S₂ ↦ f p.1 * k' p) := (hf.comp measurable_fst).mul hk'
  have hgℓ_meas : Measurable (fun p : S₁ × S₂ ↦ g p.1 * ℓ' p) := (hg.comp measurable_fst).mul hℓ'
  have hint_meas :
      Measurable (fun p : S₁ × S₂ ↦ tsallisIntegrand α (f p.1 * k' p) (g p.1 * ℓ' p)) :=
    (measurable_tsallisIntegrand α).comp (hfk_meas.prodMk hgℓ_meas)
  rw [tsallisDiv_eq_lintegral_of_densities α hfk_meas hgℓ_meas hlaK_wd hmuL_wd,
    Measure.lintegral_compProd hint_meas]

private lemma tsallisIntegrand_zero_left_all (α t : ℝ≥0) :
    tsallisIntegrand α 0 t = (t : ℝ≥0∞) := by
  rcases eq_or_ne α 0 with rfl | hα0
  · simp
  rcases eq_or_ne α 1 with rfl | hα1
  · simp
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · rw [tsallisIntegrand_of_lt_one (pos_iff_ne_zero.2 hα0) hlt]
    have h1a : (1 : ℝ) - (α : ℝ) ≠ 0 := (sub_pos.2 (NNReal.coe_lt_coe.2 hlt)).ne'
    simp [Real.zero_rpow (NNReal.coe_ne_zero.2 hα0), mul_div_cancel_left₀ _ h1a,
      ENNReal.ofReal_coe_nnreal]
  · simp [tsallisIntegrand_of_one_lt hgt]

private lemma lintegral_prob_density_eq_one {m : Measure S₂} {P : Measure S₂}
    [IsProbabilityMeasure P] {u : S₂ → ℝ≥0}
    (hP : P = m.withDensity (fun x ↦ (u x : ℝ≥0∞))) :
    ∫⁻ x, (u x : ℝ≥0∞) ∂m = 1 := by
  rw [← setLIntegral_univ, ← withDensity_apply _ MeasurableSet.univ, ← hP, measure_univ]

private lemma lintegral_ofReal_linear_prob_densities {m : Measure S₂} {P Q : Measure S₂}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {u v : S₂ → ℝ≥0}
    (hu : Measurable u) (hv : Measurable v)
    (hP : P = m.withDensity (fun x ↦ (u x : ℝ≥0∞)))
    (hQ : Q = m.withDensity (fun x ↦ (v x : ℝ≥0∞)))
    {c₁ c₂ : ℝ} (hc₁ : 0 ≤ c₁) (hc₂ : 0 ≤ c₂) :
    ∫⁻ x, ENNReal.ofReal (c₁ * (u x : ℝ) + c₂ * (v x : ℝ)) ∂m =
      ENNReal.ofReal (c₁ + c₂) := by
  have hsplit : (fun x : S₂ ↦ ENNReal.ofReal (c₁ * (u x : ℝ) + c₂ * (v x : ℝ))) =
      fun x : S₂ ↦ ENNReal.ofReal c₁ * (u x : ℝ≥0∞) + ENNReal.ofReal c₂ * (v x : ℝ≥0∞) := by
    ext x
    rw [ENNReal.ofReal_add (mul_nonneg hc₁ (u x).coe_nonneg) (mul_nonneg hc₂ (v x).coe_nonneg),
      ENNReal.ofReal_mul hc₁, ENNReal.ofReal_mul hc₂, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_coe_nnreal]
  rw [hsplit, lintegral_add_left (hu.coe_nnreal_ennreal.const_mul _),
    lintegral_const_mul _ hu.coe_nnreal_ennreal, lintegral_const_mul _ hv.coe_nnreal_ennreal,
    lintegral_prob_density_eq_one hP, lintegral_prob_density_eq_one hQ, mul_one, mul_one,
    ← ENNReal.ofReal_add hc₁ hc₂]

private lemma lintegral_eq_of_shifted_prob_densities {m : Measure S₂} {P Q : Measure S₂}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {u v : S₂ → ℝ≥0}
    (hu : Measurable u) (hv : Measurable v)
    (hP : P = m.withDensity (fun x ↦ (u x : ℝ≥0∞)))
    (hQ : Q = m.withDensity (fun x ↦ (v x : ℝ≥0∞)))
    {F G : S₂ → ℝ≥0∞} (hF : Measurable F) (hG : Measurable G)
    {a₁ a₂ : ℝ} (ha : 0 ≤ a₁ + a₂)
    (hpt : ∀ (c₁ c₂ : ℝ), 0 ≤ c₁ → 0 ≤ c₂ → 0 ≤ a₁ + c₁ → 0 ≤ a₂ + c₂ →
      ∀ x : S₂, F x + ENNReal.ofReal (c₁ * (u x : ℝ) + c₂ * (v x : ℝ)) =
        G x + ENNReal.ofReal ((a₁ + c₁) * (u x : ℝ) + (a₂ + c₂) * (v x : ℝ))) :
    ∫⁻ x, F x ∂m = ENNReal.ofReal (a₁ + a₂) + ∫⁻ x, G x ∂m := by
  let C₁ : ℝ := max (-a₁) 0
  let C₂ : ℝ := max (-a₂) 0
  have hC₁ : 0 ≤ C₁ := le_max_right _ _
  have hC₂ : 0 ≤ C₂ := le_max_right _ _
  have ha₁C₁ : 0 ≤ a₁ + C₁ := by dsimp [C₁]; linarith [le_max_left (-a₁) 0]
  have ha₂C₂ : 0 ≤ a₂ + C₂ := by dsimp [C₂]; linarith [le_max_left (-a₂) 0]
  have hint_eq :
      ∫⁻ x, (F x + ENNReal.ofReal (C₁ * (u x : ℝ) + C₂ * (v x : ℝ))) ∂m =
        ∫⁻ x, (G x + ENNReal.ofReal ((a₁ + C₁) * (u x : ℝ) + (a₂ + C₂) * (v x : ℝ))) ∂m :=
    lintegral_congr (hpt C₁ C₂ hC₁ hC₂ ha₁C₁ ha₂C₂)
  rw [lintegral_add_left hF, lintegral_add_left hG,
    lintegral_ofReal_linear_prob_densities hu hv hP hQ hC₁ hC₂,
    lintegral_ofReal_linear_prob_densities hu hv hP hQ ha₁C₁ ha₂C₂,
    show (a₁ + C₁) + (a₂ + C₂) = (a₁ + a₂) + (C₁ + C₂) by ring,
    ENNReal.ofReal_add ha (add_nonneg hC₁ hC₂), ← add_assoc,
    add_comm (∫⁻ x, G x ∂m) (ENNReal.ofReal (a₁ + a₂))] at hint_eq
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 hint_eq

private lemma lintegral_eq_top_of_prob_density {m : Measure S₂} {P : Measure S₂}
    [IsProbabilityMeasure P] {u : S₂ → ℝ≥0} (hu : Measurable u)
    (hP : P = m.withDensity (fun x ↦ (u x : ℝ≥0∞)))
    {F : S₂ → ℝ≥0∞} (hF : ∀ x, u x ≠ 0 → F x = ∞) :
    ∫⁻ x, F x ∂m = ∞ := by
  have hpos : m {x | u x ≠ 0} ≠ 0 := by
    intro hm0
    have hP0 : P {x | u x = 0} = 0 := hP ▸ withDensity_coe_apply_eq_zero_set hu
    have hPpos : P {x | u x ≠ 0} = 0 := hP ▸ withDensity_absolutelyContinuous m _ hm0
    have hcov : (Set.univ : Set S₂) = {x | u x = 0} ∪ {x | u x ≠ 0} := by
      ext x; exact iff_of_true trivial (em (u x = 0))
    have huniv : P Set.univ = 0 := hcov ▸ measure_union_null hP0 hPpos
    exact one_ne_zero (measure_univ (μ := P) ▸ huniv)
  refine top_le_iff.1 ?_
  calc
    (∞ : ℝ≥0∞) = ∞ * m {x | u x ≠ 0} := (ENNReal.top_mul hpos).symm
    _ = ∫⁻ _ in {x | u x ≠ 0}, ∞ ∂m := (setLIntegral_const _ ∞).symm
    _ ≤ ∫⁻ x in {x | u x ≠ 0}, F x ∂m :=
        setLIntegral_mono' (measurableSet_eq_fun hu measurable_const).compl
          fun x hx ↦ (hF x hx).ge
    _ ≤ ∫⁻ x, F x ∂m := setLIntegral_le_lintegral _ _

/-- **Order-zero disintegration of Tsallis divergence**: for $\sigma$-finite measures
$\lambda, \mu, \nu$ on $S_1$ with measurable densities $f, g : S_1 \to \mathbb{R}_+$ relative to
$\nu$, and probability kernels $K, L$ from $S_1$ into $S_2$ with jointly measurable densities
$k, \ell : S_1 \times S_2 \to \mathbb{R}_+$ relative to an arbitrary kernel $M$,
$T_0(\lambda \otimes K \Vert \mu \otimes L) = T_0(\lambda \Vert \mu) +
\int_{\{t \mid f(t) \ne 0\}} T_0(K_t \Vert L_t) \, \mu(dt)$. -/
theorem tsallisDiv_zero_compProd_of_densities
    {la μ ν : Measure S₁} [SigmaFinite la] [SigmaFinite μ] [SigmaFinite ν]
    {K L M : Kernel S₁ S₂} [IsMarkovKernel K] [IsMarkovKernel L]
    {f g : S₁ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hla : la = ν.withDensity (fun t ↦ (f t : ℝ≥0∞)))
    (hmu : μ = ν.withDensity (fun t ↦ (g t : ℝ≥0∞)))
    {k ℓ : S₁ × S₂ → ℝ≥0} (hk : Measurable k) (hℓ : Measurable ℓ)
    (hK : ∀ t, K t = (M t).withDensity (fun x ↦ (k (t, x) : ℝ≥0∞)))
    (hL : ∀ t, L t = (M t).withDensity (fun x ↦ (ℓ (t, x) : ℝ≥0∞))) :
    tsallisDiv 0 (la ⊗ₘ K) (μ ⊗ₘ L) =
      tsallisDiv 0 la μ + ∫⁻ t in {t | f t ≠ 0}, tsallisDiv 0 (K t) (L t) ∂μ := by
  obtain ⟨hk', hℓ', hK', hL'⟩ := normalized_kernel_densities hk hℓ hK hL
  let k' : S₁ × S₂ → ℝ≥0 := fun p ↦ k p / (k p + ℓ p)
  let ℓ' : S₁ × S₂ → ℝ≥0 := fun p ↦ ℓ p / (k p + ℓ p)
  rw [tsallisDiv_compProd_eq_lintegral_add 0 hf hg hla hmu hk hℓ hK hL]
  have hZ : MeasurableSet {t : S₁ | f t = 0} := measurableSet_eq_fun hf measurable_const
  rw [← lintegral_add_compl _ hZ]
  congr 1
  · rw [tsallisDiv_zero_eq_measure hf hg hla hmu, hmu, withDensity_apply _ hZ]
    refine setLIntegral_congr_fun hZ fun t ht ↦ ?_
    have hft : f t = 0 := ht
    have h_inner : (fun x : S₂ ↦ tsallisIntegrand 0 (f t * k' (t, x)) (g t * ℓ' (t, x))) =
        fun x : S₂ ↦ (g t : ℝ≥0∞) * (ℓ' (t, x) : ℝ≥0∞) := by
      ext x
      simp [hft, ENNReal.coe_mul]
    have hℓ'_t : Measurable (fun x : S₂ ↦ (ℓ' (t, x) : ℝ≥0∞)) :=
      (hℓ'.comp measurable_prodMk_left).coe_nnreal_ennreal
    rw [h_inner, lintegral_const_mul _ hℓ'_t,
      lintegral_prob_density_eq_one (hL' t), mul_one]
  · have hZ_ne : MeasurableSet {t : S₁ | f t ≠ 0} := hZ.compl
    have hcompl : ({t : S₁ | f t = 0})ᶜ = {t : S₁ | f t ≠ 0} := rfl
    rw [hcompl]
    have hmeas_div : Measurable (fun t : S₁ ↦ tsallisDiv 0 (K t) (L t)) :=
      measurable_tsallisDiv_kernel_of_densities 0 hk hℓ hK hL
    conv_rhs =>
      rw [hmu, setLIntegral_withDensity_eq_setLIntegral_mul ν hg.coe_nnreal_ennreal
        hmeas_div hZ_ne]
    refine setLIntegral_congr_fun hZ_ne fun t ht ↦ ?_
    have hft : f t ≠ 0 := ht
    have hk'_t : Measurable (fun x : S₂ ↦ k' (t, x)) := hk'.comp measurable_prodMk_left
    have hℓ'_t : Measurable (fun x : S₂ ↦ ℓ' (t, x)) := hℓ'.comp measurable_prodMk_left
    have hint_t : Measurable (fun x : S₂ ↦ tsallisIntegrand 0 (k' (t, x)) (ℓ' (t, x))) :=
      (measurable_tsallisIntegrand 0).comp (hk'_t.prodMk hℓ'_t)
    have h_inner : (fun x : S₂ ↦ tsallisIntegrand 0 (f t * k' (t, x)) (g t * ℓ' (t, x))) =
        fun x : S₂ ↦ (g t : ℝ≥0∞) * tsallisIntegrand 0 (k' (t, x)) (ℓ' (t, x)) := by
      ext x
      simp only [tsallisIntegrand_zero, mul_eq_zero, hft, false_or]
      split_ifs <;> simp [ENNReal.coe_mul]
    dsimp only [Pi.mul_apply]
    rw [h_inner, lintegral_const_mul _ hint_t,
      ← tsallisDiv_eq_lintegral_of_densities 0 hk'_t hℓ'_t (hK' t) (hL' t)]

private lemma fiber_lintegral_tsallisIntegrand_one {m : Measure S₂} [SigmaFinite m]
    {P Q : Measure S₂} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {u v : S₂ → ℝ≥0} (hu : Measurable u) (hv : Measurable v)
    (hP : P = m.withDensity (fun x ↦ (u x : ℝ≥0∞)))
    (hQ : Q = m.withDensity (fun x ↦ (v x : ℝ≥0∞))) (s r : ℝ≥0) :
    ∫⁻ x, tsallisIntegrand 1 (s * u x) (r * v x) ∂m =
      tsallisIntegrand 1 s r + (s : ℝ≥0∞) * tsallisDiv 1 P Q := by
  rcases eq_or_ne s 0 with rfl | hs0
  · simp only [zero_mul, ENNReal.coe_zero, add_zero, tsallisIntegrand_one, ↓reduceIte]
    have h_eq : (fun x : S₂ ↦ ((r * v x : ℝ≥0) : ℝ≥0∞)) =
        fun x : S₂ ↦ (r : ℝ≥0∞) * (v x : ℝ≥0∞) := funext fun x ↦ ENNReal.coe_mul r (v x)
    rw [h_eq, lintegral_const_mul _ hv.coe_nnreal_ennreal, lintegral_prob_density_eq_one hQ,
      mul_one]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [tsallisIntegrand_one, hs0, ↓reduceIte, top_add]
    exact lintegral_eq_top_of_prob_density hu hP fun x hx ↦ by
      simp [mul_ne_zero hs0 hx]
  · have hs_pos : 0 < s := pos_iff_ne_zero.2 hs0
    have hr_pos : 0 < r := pos_iff_ne_zero.2 hr0
    have hs_rpos : 0 < (s : ℝ) := NNReal.coe_pos.2 hs_pos
    have hr_rpos : 0 < (r : ℝ) := NNReal.coe_pos.2 hr_pos
    let a₁ : ℝ := (s : ℝ) * Real.log ((s : ℝ) / (r : ℝ))
    let a₂ : ℝ := (r : ℝ) - (s : ℝ)
    have ha_nn : 0 ≤ a₁ + a₂ := by dsimp [a₁, a₂]; linarith [tsallisKLReal_nonneg hs_pos hr_pos]
    have hF_meas : Measurable (fun x : S₂ ↦ tsallisIntegrand 1 (s * u x) (r * v x)) :=
      (measurable_tsallisIntegrand 1).comp ((hu.const_mul s).prodMk (hv.const_mul r))
    have hG_meas : Measurable (fun x : S₂ ↦ (s : ℝ≥0∞) * tsallisIntegrand 1 (u x) (v x)) :=
      ((measurable_tsallisIntegrand 1).comp (hu.prodMk hv)).const_mul (s : ℝ≥0∞)
    have hshift := lintegral_eq_of_shifted_prob_densities hu hv hP hQ hF_meas hG_meas ha_nn
      fun c₁ c₂ hc₁ hc₂ ha₁c₁ ha₂c₂ x ↦ by
        rcases eq_or_ne (u x) 0 with hux | hux
        · simp only [hux, mul_zero, NNReal.coe_zero, zero_add, tsallisIntegrand_one, ↓reduceIte]
          simp_rw [← ENNReal.ofReal_coe_nnreal]
          rw [← ENNReal.ofReal_mul hs_rpos.le,
            ← ENNReal.ofReal_add (by positivity) (mul_nonneg hc₂ (v x).coe_nonneg),
            ← ENNReal.ofReal_add (mul_nonneg hs_rpos.le (v x).coe_nonneg)
              (mul_nonneg ha₂c₂ (v x).coe_nonneg), NNReal.coe_mul]
          congr 1; dsimp [a₂]; ring
        · rcases eq_or_ne (v x) 0 with hvx | hvx
          · have hsu : s * u x ≠ 0 := mul_ne_zero hs0 hux
            simp [hux, hvx, hsu, ENNReal.mul_top (ENNReal.coe_ne_zero.2 hs0)]
          · have hu_pos : 0 < u x := pos_iff_ne_zero.2 hux
            have hv_pos : 0 < v x := pos_iff_ne_zero.2 hvx
            have hu_rpos : 0 < (u x : ℝ) := NNReal.coe_pos.2 hu_pos
            have hv_rpos : 0 < (v x : ℝ) := NNReal.coe_pos.2 hv_pos
            rw [tsallisIntegrand_one, ite_eq_right (mul_ne_zero hs0 hux),
              ite_eq_right (mul_ne_zero hr0 hvx), tsallisIntegrand_one, ite_eq_right hux,
              ite_eq_right hvx, ← ENNReal.ofReal_coe_nnreal (p := s),
              ← ENNReal.ofReal_mul hs_rpos.le,
              ← ENNReal.ofReal_add
                (tsallisKLReal_nonneg (mul_pos hs_pos hu_pos) (mul_pos hr_pos hv_pos))
                (add_nonneg (mul_nonneg hc₁ hu_rpos.le) (mul_nonneg hc₂ hv_rpos.le)),
              ← ENNReal.ofReal_add (mul_nonneg hs_rpos.le (tsallisKLReal_nonneg hu_pos hv_pos))
                (add_nonneg (mul_nonneg ha₁c₁ hu_rpos.le) (mul_nonneg ha₂c₂ hv_rpos.le))]
            congr 1
            have hdiv : ((s * u x : ℝ≥0) : ℝ) / ((r * v x : ℝ≥0) : ℝ) =
                ((s : ℝ) / (r : ℝ)) * ((u x : ℝ) / (v x : ℝ)) := by
              simp only [NNReal.coe_mul]; ring
            rw [hdiv, Real.log_mul (div_pos hs_rpos hr_rpos).ne' (div_pos hu_rpos hv_rpos).ne']
            simp only [NNReal.coe_mul, a₁, a₂]; ring
    have h_uv_meas : Measurable (fun x : S₂ ↦ tsallisIntegrand 1 (u x) (v x)) :=
      (measurable_tsallisIntegrand 1).comp (hu.prodMk hv)
    rw [hshift, lintegral_const_mul _ h_uv_meas,
      ← tsallisDiv_eq_lintegral_of_densities 1 hu hv hP hQ,
      tsallisIntegrand_one, ite_eq_right hs0, ite_eq_right hr0]
    dsimp [a₁, a₂]; rw [add_sub_assoc]

private lemma withDensity_rnDeriv_add_pair (la μ : Measure S₁)
    [SigmaFinite la] [SigmaFinite μ] :
    la = (la + μ).withDensity (fun t ↦ ((la.rnDeriv (la + μ) t).toNNReal : ℝ≥0∞)) ∧
      μ = (la + μ).withDensity (fun t ↦ ((μ.rnDeriv (la + μ) t).toNNReal : ℝ≥0∞)) := by
  have hla_ac : la ≪ la + μ := Measure.AbsolutelyContinuous.rfl.add_right μ
  have hmu_ac : μ ≪ la + μ := Measure.AbsolutelyContinuous.rfl.add_right' la
  refine ⟨(Measure.withDensity_rnDeriv_eq la (la + μ) hla_ac).symm.trans (withDensity_congr_ae ?_),
    (Measure.withDensity_rnDeriv_eq μ (la + μ) hmu_ac).symm.trans (withDensity_congr_ae ?_)⟩
  · filter_upwards [Measure.rnDeriv_ne_top la (la + μ)] with t ht
      using (ENNReal.coe_toNNReal ht).symm
  · filter_upwards [Measure.rnDeriv_ne_top μ (la + μ)] with t ht
      using (ENNReal.coe_toNNReal ht).symm

/-- **Unit-order (Kullback–Leibler) disintegration of Tsallis divergence**: for $\sigma$-finite
measures $\lambda, \mu$ on $S_1$ and probability kernels $K, L$ from $S_1$ into $S_2$ with jointly
measurable densities $k, \ell : S_1 \times S_2 \to \mathbb{R}_+$ relative to an arbitrary kernel
$M$, $T_1(\lambda \otimes K \Vert \mu \otimes L) = T_1(\lambda \Vert \mu) +
\int_{S_1} T_1(K_t \Vert L_t) \, \lambda(dt)$. -/
theorem tsallisDiv_one_compProd_of_densities
    (la μ : Measure S₁) [SigmaFinite la] [SigmaFinite μ]
    {K L M : Kernel S₁ S₂} [IsMarkovKernel K] [IsMarkovKernel L]
    {k ℓ : S₁ × S₂ → ℝ≥0} (hk : Measurable k) (hℓ : Measurable ℓ)
    (hK : ∀ t, K t = (M t).withDensity (fun x ↦ (k (t, x) : ℝ≥0∞)))
    (hL : ∀ t, L t = (M t).withDensity (fun x ↦ (ℓ (t, x) : ℝ≥0∞))) :
    tsallisDiv 1 (la ⊗ₘ K) (μ ⊗ₘ L) =
      tsallisDiv 1 la μ + ∫⁻ t, tsallisDiv 1 (K t) (L t) ∂la := by
  let ν : Measure S₁ := la + μ
  let f : S₁ → ℝ≥0 := fun t ↦ (la.rnDeriv ν t).toNNReal
  let g : S₁ → ℝ≥0 := fun t ↦ (μ.rnDeriv ν t).toNNReal
  have hf : Measurable f := (Measure.measurable_rnDeriv la ν).ennreal_toNNReal
  have hg : Measurable g := (Measure.measurable_rnDeriv μ ν).ennreal_toNNReal
  obtain ⟨hla, hmu⟩ := withDensity_rnDeriv_add_pair la μ
  obtain ⟨hk', hℓ', hK', hL'⟩ := normalized_kernel_densities hk hℓ hK hL
  rw [tsallisDiv_compProd_eq_lintegral_add 1 hf hg hla hmu hk hℓ hK hL]
  have hfib : ∀ t : S₁,
      ∫⁻ x, tsallisIntegrand 1
          (f t * (k (t, x) / (k (t, x) + ℓ (t, x))))
          (g t * (ℓ (t, x) / (k (t, x) + ℓ (t, x)))) ∂((K + L) t) =
        tsallisIntegrand 1 (f t) (g t) + (f t : ℝ≥0∞) * tsallisDiv 1 (K t) (L t) := fun t ↦
    fiber_lintegral_tsallisIntegrand_one
      (hk'.comp measurable_prodMk_left) (hℓ'.comp measurable_prodMk_left) (hK' t) (hL' t)
      (f t) (g t)
  simp_rw [hfib]
  have hm_base : Measurable (fun t : S₁ ↦ tsallisIntegrand 1 (f t) (g t)) :=
    (measurable_tsallisIntegrand 1).comp (hf.prodMk hg)
  have hm_ker : Measurable (fun t : S₁ ↦ tsallisDiv 1 (K t) (L t)) :=
    measurable_tsallisDiv_kernel_of_densities 1 hk hℓ hK hL
  rw [lintegral_add_left hm_base, ← tsallisDiv_eq_lintegral_of_densities 1 hf hg hla hmu]
  congr 1
  conv_rhs => rw [hla, lintegral_withDensity_eq_lintegral_mul ν hf.coe_nnreal_ennreal hm_ker]
  rfl

private lemma fiber_lintegral_tsallisIntegrand_lt_one {α : ℝ≥0} (hα0 : 0 < α) (hα1 : α < 1)
    {m : Measure S₂} [SigmaFinite m]
    {P Q : Measure S₂} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {u v : S₂ → ℝ≥0} (hu : Measurable u) (hv : Measurable v)
    (hP : P = m.withDensity (fun x ↦ (u x : ℝ≥0∞)))
    (hQ : Q = m.withDensity (fun x ↦ (v x : ℝ≥0∞))) (s r : ℝ≥0) :
    ∫⁻ x, tsallisIntegrand α (s * u x) (r * v x) ∂m =
      tsallisIntegrand α s r +
        tsallisDiv α P Q * ((s : ℝ≥0∞) ^ (α : ℝ) * (r : ℝ≥0∞) ^ (1 - (α : ℝ))) := by
  have hα_rpos : 0 < (α : ℝ) := NNReal.coe_pos.2 hα0
  have h1α_rpos : 0 < 1 - (α : ℝ) := sub_pos.2 (NNReal.coe_lt_coe.2 hα1)
  let w : ℝ := (s : ℝ) ^ (α : ℝ) * (r : ℝ) ^ (1 - (α : ℝ))
  have hw_nn : 0 ≤ w := mul_nonneg (Real.rpow_nonneg s.coe_nonneg _)
    (Real.rpow_nonneg r.coe_nonneg _)
  have hw_enn : (s : ℝ≥0∞) ^ (α : ℝ) * (r : ℝ≥0∞) ^ (1 - (α : ℝ)) = ENNReal.ofReal w := by
    rw [← ENNReal.ofReal_coe_nnreal (p := s), ← ENNReal.ofReal_coe_nnreal (p := r),
      ENNReal.ofReal_rpow_of_nonneg s.coe_nonneg hα_rpos.le,
      ENNReal.ofReal_rpow_of_nonneg r.coe_nonneg h1α_rpos.le,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg s.coe_nonneg _)]
  let a₁ : ℝ := ((α : ℝ) / (1 - (α : ℝ))) * ((s : ℝ) - w)
  let a₂ : ℝ := (r : ℝ) - w
  have ha_eq : a₁ + a₂ = (((α : ℝ) * (s : ℝ) + (1 - (α : ℝ)) * (r : ℝ) -
      (s : ℝ) ^ (α : ℝ) * (r : ℝ) ^ (1 - (α : ℝ))) / (1 - (α : ℝ))) := by
    dsimp [a₁, a₂, w]; field_simp [h1α_rpos.ne']; ring
  have ha_nn : 0 ≤ a₁ + a₂ := ha_eq ▸ tsallisReal_nonneg_of_lt_one hα1 s r
  have hF_meas : Measurable (fun x : S₂ ↦ tsallisIntegrand α (s * u x) (r * v x)) :=
    (measurable_tsallisIntegrand α).comp ((hu.const_mul s).prodMk (hv.const_mul r))
  have hG_meas : Measurable (fun x : S₂ ↦ ENNReal.ofReal w * tsallisIntegrand α (u x) (v x)) :=
    ((measurable_tsallisIntegrand α).comp (hu.prodMk hv)).const_mul (ENNReal.ofReal w)
  have hshift := lintegral_eq_of_shifted_prob_densities hu hv hP hQ hF_meas hG_meas ha_nn
    fun c₁ c₂ hc₁ hc₂ ha₁c₁ ha₂c₂ x ↦ by
      rw [tsallisIntegrand_of_lt_one hα0 hα1, tsallisIntegrand_of_lt_one hα0 hα1,
        ← ENNReal.ofReal_mul hw_nn,
        ← ENNReal.ofReal_add (tsallisReal_nonneg_of_lt_one hα1 _ _)
          (add_nonneg (mul_nonneg hc₁ (u x).coe_nonneg) (mul_nonneg hc₂ (v x).coe_nonneg)),
        ← ENNReal.ofReal_add (mul_nonneg hw_nn (tsallisReal_nonneg_of_lt_one hα1 _ _))
          (add_nonneg (mul_nonneg ha₁c₁ (u x).coe_nonneg) (mul_nonneg ha₂c₂ (v x).coe_nonneg))]
      congr 1
      simp only [NNReal.coe_mul]
      rw [Real.mul_rpow s.coe_nonneg (u x).coe_nonneg,
        Real.mul_rpow r.coe_nonneg (v x).coe_nonneg]
      dsimp [a₁, a₂, w]; field_simp [h1α_rpos.ne']; ring
  have h_uv_meas : Measurable (fun x : S₂ ↦ tsallisIntegrand α (u x) (v x)) :=
    (measurable_tsallisIntegrand α).comp (hu.prodMk hv)
  rw [hshift, ha_eq, ← tsallisIntegrand_of_lt_one hα0 hα1,
    lintegral_const_mul _ h_uv_meas,
    ← tsallisDiv_eq_lintegral_of_densities α hu hv hP hQ, hw_enn, mul_comm]

private lemma fiber_lintegral_tsallisIntegrand_one_lt {α : ℝ≥0} (hα1 : 1 < α)
    {m : Measure S₂} [SigmaFinite m]
    {P Q : Measure S₂} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {u v : S₂ → ℝ≥0} (hu : Measurable u) (hv : Measurable v)
    (hP : P = m.withDensity (fun x ↦ (u x : ℝ≥0∞)))
    (hQ : Q = m.withDensity (fun x ↦ (v x : ℝ≥0∞))) (s r : ℝ≥0) :
    ∫⁻ x, tsallisIntegrand α (s * u x) (r * v x) ∂m =
      tsallisIntegrand α s r +
        tsallisDiv α P Q * ((s : ℝ≥0∞) ^ (α : ℝ) * (r : ℝ≥0∞) ^ (1 - (α : ℝ))) := by
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hα_rpos : 0 < (α : ℝ) := NNReal.coe_pos.2 hα0
  have h1α_ne : (1 : ℝ) - (α : ℝ) ≠ 0 := (sub_neg.2 (NNReal.coe_lt_coe.2 hα1)).ne
  rcases eq_or_ne s 0 with rfl | hs0
  · simp only [zero_mul, ENNReal.coe_zero, ENNReal.zero_rpow_of_pos hα_rpos, mul_zero, add_zero,
      tsallisIntegrand_zero_left_all]
    have h_eq : (fun x : S₂ ↦ ((r * v x : ℝ≥0) : ℝ≥0∞)) =
        fun x : S₂ ↦ (r : ℝ≥0∞) * (v x : ℝ≥0∞) := funext fun x ↦ ENNReal.coe_mul r (v x)
    rw [h_eq, lintegral_const_mul _ hv.coe_nnreal_ennreal, lintegral_prob_density_eq_one hQ,
      mul_one]
  rcases eq_or_ne r 0 with rfl | hr0
  · simp only [tsallisIntegrand_of_one_lt hα1, hs0, ↓reduceIte, top_add]
    exact lintegral_eq_top_of_prob_density hu hP fun x hx ↦ by
      simp [mul_ne_zero hs0 hx]
  · have hs_pos : 0 < s := pos_iff_ne_zero.2 hs0
    have hr_pos : 0 < r := pos_iff_ne_zero.2 hr0
    have hs_rpos : 0 < (s : ℝ) := NNReal.coe_pos.2 hs_pos
    have hr_rpos : 0 < (r : ℝ) := NNReal.coe_pos.2 hr_pos
    let w : ℝ := (s : ℝ) ^ (α : ℝ) * (r : ℝ) ^ (1 - (α : ℝ))
    have hw_pos : 0 < w := mul_pos (Real.rpow_pos_of_pos hs_rpos _)
      (Real.rpow_pos_of_pos hr_rpos _)
    have hw_enn : (s : ℝ≥0∞) ^ (α : ℝ) * (r : ℝ≥0∞) ^ (1 - (α : ℝ)) = ENNReal.ofReal w := by
      rw [← ENNReal.ofReal_coe_nnreal (p := s), ← ENNReal.ofReal_coe_nnreal (p := r),
        ENNReal.ofReal_rpow_of_pos hs_rpos, ENNReal.ofReal_rpow_of_pos hr_rpos,
        ← ENNReal.ofReal_mul (Real.rpow_pos_of_pos hs_rpos _).le]
    let a₁ : ℝ := ((α : ℝ) / (1 - (α : ℝ))) * ((s : ℝ) - w)
    let a₂ : ℝ := (r : ℝ) - w
    have ha_eq : a₁ + a₂ = (((α : ℝ) * (s : ℝ) + (1 - (α : ℝ)) * (r : ℝ) -
        (s : ℝ) ^ (α : ℝ) * (r : ℝ) ^ (1 - (α : ℝ))) / (1 - (α : ℝ))) := by
      dsimp [a₁, a₂, w]; field_simp [h1α_ne]; ring
    have ha_nn : 0 ≤ a₁ + a₂ := ha_eq ▸ tsallisReal_nonneg_of_one_lt hα1 hr_pos
    have hF_meas : Measurable (fun x : S₂ ↦ tsallisIntegrand α (s * u x) (r * v x)) :=
      (measurable_tsallisIntegrand α).comp ((hu.const_mul s).prodMk (hv.const_mul r))
    have hG_meas : Measurable (fun x : S₂ ↦ ENNReal.ofReal w * tsallisIntegrand α (u x) (v x)) :=
      ((measurable_tsallisIntegrand α).comp (hu.prodMk hv)).const_mul (ENNReal.ofReal w)
    have hshift := lintegral_eq_of_shifted_prob_densities hu hv hP hQ hF_meas hG_meas ha_nn
      fun c₁ c₂ hc₁ hc₂ ha₁c₁ ha₂c₂ x ↦ by
        rcases eq_or_ne (u x) 0 with hux | hux
        · simp only [hux, mul_zero, NNReal.coe_zero, zero_add, tsallisIntegrand_of_one_lt hα1,
            ↓reduceIte]
          simp_rw [← ENNReal.ofReal_coe_nnreal]
          rw [← ENNReal.ofReal_mul hw_pos.le,
            ← ENNReal.ofReal_add (by positivity) (mul_nonneg hc₂ (v x).coe_nonneg),
            ← ENNReal.ofReal_add (mul_nonneg hw_pos.le (v x).coe_nonneg)
              (mul_nonneg ha₂c₂ (v x).coe_nonneg), NNReal.coe_mul]
          congr 1; dsimp [a₂]; ring
        · rcases eq_or_ne (v x) 0 with hvx | hvx
          · have hsu : s * u x ≠ 0 := mul_ne_zero hs0 hux
            rw [tsallisIntegrand_of_one_lt hα1, tsallisIntegrand_of_one_lt hα1]
            simp [hux, hvx, hsu, ENNReal.mul_top (ENNReal.ofReal_pos.2 hw_pos).ne']
          · have hv_pos : 0 < v x := pos_iff_ne_zero.2 hvx
            rw [tsallisIntegrand_of_one_lt hα1, ite_eq_right (mul_ne_zero hs0 hux),
              ite_eq_right (mul_ne_zero hr0 hvx), tsallisIntegrand_of_one_lt hα1,
              ite_eq_right hux, ite_eq_right hvx, ← ENNReal.ofReal_mul hw_pos.le,
              ← ENNReal.ofReal_add (tsallisReal_nonneg_of_one_lt hα1 (mul_pos hr_pos hv_pos))
                (add_nonneg (mul_nonneg hc₁ (u x).coe_nonneg) (mul_nonneg hc₂ (v x).coe_nonneg)),
              ← ENNReal.ofReal_add (mul_nonneg hw_pos.le (tsallisReal_nonneg_of_one_lt hα1 hv_pos))
                (add_nonneg (mul_nonneg ha₁c₁ (u x).coe_nonneg)
                  (mul_nonneg ha₂c₂ (v x).coe_nonneg))]
            congr 1
            simp only [NNReal.coe_mul]
            rw [Real.mul_rpow hs_rpos.le (u x).coe_nonneg,
              Real.mul_rpow hr_rpos.le (v x).coe_nonneg]
            dsimp [a₁, a₂, w]; field_simp [h1α_ne]; ring
    have h_uv_meas : Measurable (fun x : S₂ ↦ tsallisIntegrand α (u x) (v x)) :=
      (measurable_tsallisIntegrand α).comp (hu.prodMk hv)
    rw [hshift, ha_eq, lintegral_const_mul _ h_uv_meas,
      ← tsallisDiv_eq_lintegral_of_densities α hu hv hP hQ, hw_enn,
      mul_comm (ENNReal.ofReal w) (tsallisDiv α P Q),
      tsallisIntegrand_of_one_lt hα1, ite_eq_right hs0, ite_eq_right hr0]

/-- **Generic-order ($\alpha \notin \{0, 1\}$) disintegration of Tsallis divergence**: for
$\alpha \notin \{0, 1\}$, $\sigma$-finite measures $\lambda, \mu, \nu$ on $S_1$ with measurable
densities $f, g : S_1 \to \mathbb{R}_+$ relative to $\nu$, and probability kernels $K, L$ from $S_1$
into $S_2$ with jointly measurable densities $k, \ell : S_1 \times S_2 \to \mathbb{R}_+$ relative to
an arbitrary kernel $M$,
$T_\alpha(\lambda \otimes K \Vert \mu \otimes L) = T_\alpha(\lambda \Vert \mu) +
\int_{S_1} T_\alpha(K_t \Vert L_t) \, f(t)^\alpha g(t)^{1 - \alpha} \, \nu(dt)$. -/
theorem tsallisDiv_ne_zero_one_compProd_of_densities {α : ℝ≥0} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    {la μ ν : Measure S₁} [SigmaFinite la] [SigmaFinite μ] [SigmaFinite ν]
    {K L M : Kernel S₁ S₂} [IsMarkovKernel K] [IsMarkovKernel L]
    {f g : S₁ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hla : la = ν.withDensity (fun t ↦ (f t : ℝ≥0∞)))
    (hmu : μ = ν.withDensity (fun t ↦ (g t : ℝ≥0∞)))
    {k ℓ : S₁ × S₂ → ℝ≥0} (hk : Measurable k) (hℓ : Measurable ℓ)
    (hK : ∀ t, K t = (M t).withDensity (fun x ↦ (k (t, x) : ℝ≥0∞)))
    (hL : ∀ t, L t = (M t).withDensity (fun x ↦ (ℓ (t, x) : ℝ≥0∞))) :
    tsallisDiv α (la ⊗ₘ K) (μ ⊗ₘ L) =
      tsallisDiv α la μ +
        ∫⁻ t, tsallisDiv α (K t) (L t) *
          ((f t : ℝ≥0∞) ^ (α : ℝ) * (g t : ℝ≥0∞) ^ (1 - (α : ℝ))) ∂ν := by
  obtain ⟨hk', hℓ', hK', hL'⟩ := normalized_kernel_densities hk hℓ hK hL
  rw [tsallisDiv_compProd_eq_lintegral_add α hf hg hla hmu hk hℓ hK hL]
  have hfib : ∀ t : S₁,
      ∫⁻ x, tsallisIntegrand α
          (f t * (k (t, x) / (k (t, x) + ℓ (t, x))))
          (g t * (ℓ (t, x) / (k (t, x) + ℓ (t, x)))) ∂((K + L) t) =
        tsallisIntegrand α (f t) (g t) +
          tsallisDiv α (K t) (L t) *
            ((f t : ℝ≥0∞) ^ (α : ℝ) * (g t : ℝ≥0∞) ^ (1 - (α : ℝ))) := fun t ↦ by
    rcases lt_or_gt_of_ne hα1 with hlt | hgt
    · exact fiber_lintegral_tsallisIntegrand_lt_one (pos_iff_ne_zero.2 hα0) hlt
        (hk'.comp measurable_prodMk_left) (hℓ'.comp measurable_prodMk_left) (hK' t) (hL' t)
        (f t) (g t)
    · exact fiber_lintegral_tsallisIntegrand_one_lt hgt
        (hk'.comp measurable_prodMk_left) (hℓ'.comp measurable_prodMk_left) (hK' t) (hL' t)
        (f t) (g t)
  simp_rw [hfib]
  have hm_base : Measurable (fun t : S₁ ↦ tsallisIntegrand α (f t) (g t)) :=
    (measurable_tsallisIntegrand α).comp (hf.prodMk hg)
  rw [lintegral_add_left hm_base, ← tsallisDiv_eq_lintegral_of_densities α hf hg hla hmu]

/-- **Disintegration of generalized Tsallis divergences**: for $\sigma$-finite measures
$\lambda, \mu, \nu$ on $S_1$ with measurable densities $f, g : S_1 \to \mathbb{R}_+$ relative to
$\nu$ and probability kernels $K, L$ from $S_1$ into $S_2$ with jointly measurable densities
$k, \ell : S_1 \times S_2 \to \mathbb{R}_+$ relative to an arbitrary kernel $M$,
$T_\alpha(\lambda \otimes K \Vert \mu \otimes L)$ equals
$T_0(\lambda \Vert \mu) + \int_{\{t \mid f(t) \ne 0\}} T_0(K_t \Vert L_t) \, \mu(dt)$ for
$\alpha = 0$, $T_1(\lambda \Vert \mu) + \int_{S_1} T_1(K_t \Vert L_t) \, \lambda(dt)$ for
$\alpha = 1$, and $T_\alpha(\lambda \Vert \mu) + \int_{S_1} T_\alpha(K_t \Vert L_t) \,
f(t)^\alpha g(t)^{1 - \alpha} \, \nu(dt)$ for $\alpha \notin \{0, 1\}$. -/
theorem tsallisDiv_compProd_of_densities (α : ℝ≥0)
    {la μ ν : Measure S₁} [SigmaFinite la] [SigmaFinite μ] [SigmaFinite ν]
    {K L M : Kernel S₁ S₂} [IsMarkovKernel K] [IsMarkovKernel L]
    {f g : S₁ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hla : la = ν.withDensity (fun t ↦ (f t : ℝ≥0∞)))
    (hmu : μ = ν.withDensity (fun t ↦ (g t : ℝ≥0∞)))
    {k ℓ : S₁ × S₂ → ℝ≥0} (hk : Measurable k) (hℓ : Measurable ℓ)
    (hK : ∀ t, K t = (M t).withDensity (fun x ↦ (k (t, x) : ℝ≥0∞)))
    (hL : ∀ t, L t = (M t).withDensity (fun x ↦ (ℓ (t, x) : ℝ≥0∞))) :
    tsallisDiv α (la ⊗ₘ K) (μ ⊗ₘ L) =
      if α = 0 then
        tsallisDiv 0 la μ + ∫⁻ t in {t | f t ≠ 0}, tsallisDiv 0 (K t) (L t) ∂μ
      else if α = 1 then
        tsallisDiv 1 la μ + ∫⁻ t, tsallisDiv 1 (K t) (L t) ∂la
      else
        tsallisDiv α la μ +
          ∫⁻ t, tsallisDiv α (K t) (L t) *
            ((f t : ℝ≥0∞) ^ (α : ℝ) * (g t : ℝ≥0∞) ^ (1 - (α : ℝ))) ∂ν := by
  rcases eq_or_ne α 0 with rfl | hα0
  · rw [ite_eq_left rfl]
    exact tsallisDiv_zero_compProd_of_densities hf hg hla hmu hk hℓ hK hL
  rw [ite_eq_right hα0]
  rcases eq_or_ne α 1 with rfl | hα1
  · rw [ite_eq_left rfl]
    exact tsallisDiv_one_compProd_of_densities la μ hk hℓ hK hL
  · rw [ite_eq_right hα1]
    exact tsallisDiv_ne_zero_one_compProd_of_densities hα0 hα1 hf hg hla hmu hk hℓ hK hL

/-- **Canonical reference-measure-free disintegration under kernel densities**: for $\sigma$-finite
measures $\lambda, \mu$ on $S_1$ and probability kernels $K, L$ from $S_1$ into $S_2$ admitting
jointly measurable densities $k, \ell : S_1 \times S_2 \to \mathbb{R}_+$ relative to an arbitrary
kernel $M$, $T_\alpha(\lambda \otimes K \Vert \mu \otimes L)$ equals
$T_0(\lambda \Vert \mu) + \int_{\{t \mid \frac{d\lambda}{d(\lambda + \mu)}(t) \ne 0\}}
T_0(K_t \Vert L_t) \, \mu(dt)$ for $\alpha = 0$,
$T_1(\lambda \Vert \mu) + \int_{S_1} T_1(K_t \Vert L_t) \, \lambda(dt)$ for $\alpha = 1$, and
$T_\alpha(\lambda \Vert \mu) + \int_{S_1} T_\alpha(K_t \Vert L_t)
\left(\frac{d\lambda}{d(\lambda + \mu)}(t)\right)^\alpha
\left(\frac{d\mu}{d(\lambda + \mu)}(t)\right)^{1 - \alpha} \, d(\lambda + \mu)$ for
$\alpha \notin \{0, 1\}$. -/
theorem tsallisDiv_compProd_of_kernel_densities (α : ℝ≥0)
    (la μ : Measure S₁) [SigmaFinite la] [SigmaFinite μ]
    {K L M : Kernel S₁ S₂} [IsMarkovKernel K] [IsMarkovKernel L]
    {k ℓ : S₁ × S₂ → ℝ≥0} (hk : Measurable k) (hℓ : Measurable ℓ)
    (hK : ∀ t, K t = (M t).withDensity (fun x ↦ (k (t, x) : ℝ≥0∞)))
    (hL : ∀ t, L t = (M t).withDensity (fun x ↦ (ℓ (t, x) : ℝ≥0∞))) :
    tsallisDiv α (la ⊗ₘ K) (μ ⊗ₘ L) =
      if α = 0 then
        tsallisDiv 0 la μ +
          ∫⁻ t in {t | la.rnDeriv (la + μ) t ≠ 0}, tsallisDiv 0 (K t) (L t) ∂μ
      else if α = 1 then
        tsallisDiv 1 la μ + ∫⁻ t, tsallisDiv 1 (K t) (L t) ∂la
      else
        tsallisDiv α la μ +
          ∫⁻ t, tsallisDiv α (K t) (L t) *
            (la.rnDeriv (la + μ) t ^ (α : ℝ) *
              μ.rnDeriv (la + μ) t ^ (1 - (α : ℝ))) ∂(la + μ) := by
  let ν : Measure S₁ := la + μ
  let f : S₁ → ℝ≥0 := fun t ↦ (la.rnDeriv ν t).toNNReal
  let g : S₁ → ℝ≥0 := fun t ↦ (μ.rnDeriv ν t).toNNReal
  have hf : Measurable f := (Measure.measurable_rnDeriv la ν).ennreal_toNNReal
  have hg : Measurable g := (Measure.measurable_rnDeriv μ ν).ennreal_toNNReal
  have hmu_ac : μ ≪ ν := Measure.AbsolutelyContinuous.rfl.add_right' la
  obtain ⟨hla, hmu⟩ := withDensity_rnDeriv_add_pair la μ
  rw [tsallisDiv_compProd_of_densities α hf hg hla hmu hk hℓ hK hL]
  rcases eq_or_ne α 0 with rfl | hα0
  · simp only [↓reduceIte]
    congr 1
    refine setLIntegral_congr ?_
    filter_upwards [hmu_ac (Measure.rnDeriv_ne_top la ν)] with t ht
    constructor
    · intro h h0
      dsimp only [f, ν] at h
      simp [h0] at h
    · intro h h0
      dsimp only [f, ν] at h0 ht
      exact h (by rw [← ENNReal.coe_toNNReal ht, h0, ENNReal.coe_zero])
  rcases eq_or_ne α 1 with rfl | hα1
  · simp
  · simp only [hα0, hα1, ↓reduceIte]
    congr 1
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.rnDeriv_ne_top la ν, Measure.rnDeriv_ne_top μ ν] with t ht_la ht_mu
    dsimp only [f, g, ν]
    rw [ENNReal.coe_toNNReal ht_la, ENNReal.coe_toNNReal ht_mu]

end KernelDensityDisintegration

/-! ### 2. Disintegration for countably generated target spaces without dominating kernels -/

section CountablyGeneratedDisintegration

variable {S₁ S₂ : Type*} [MeasurableSpace S₁] [MeasurableSpace S₂]
  [MeasurableSpace.CountableOrCountablyGenerated S₁ S₂]

private lemma exists_kernel_densities_add (K L : Kernel S₁ S₂)
    [IsFiniteKernel K] [IsFiniteKernel L] :
    ∃ k ℓ : S₁ × S₂ → ℝ≥0, Measurable k ∧ Measurable ℓ ∧
      (∀ t, K t = ((K + L) t).withDensity (fun x ↦ (k (t, x) : ℝ≥0∞))) ∧
      (∀ t, L t = ((K + L) t).withDensity (fun x ↦ (ℓ (t, x) : ℝ≥0∞))) := by
  let k : S₁ × S₂ → ℝ≥0 := fun p ↦ (K.rnDeriv (K + L) p.1 p.2).toNNReal
  let ℓ : S₁ × S₂ → ℝ≥0 := fun p ↦ (L.rnDeriv (K + L) p.1 p.2).toNNReal
  have hk : Measurable k := (K.measurable_rnDeriv (K + L)).ennreal_toNNReal
  have hℓ : Measurable ℓ := (L.measurable_rnDeriv (K + L)).ennreal_toNNReal
  refine ⟨k, ℓ, hk, hℓ, fun t ↦ ?_, fun t ↦ ?_⟩
  · have hac : K t ≪ (K + L) t :=
      Measure.absolutelyContinuous_of_le ((le_add_of_nonneg_right bot_le : K ≤ K + L) t)
    rw [← Kernel.withDensity_rnDeriv_eq hac,
      Kernel.withDensity_apply _ (K.measurable_rnDeriv (K + L))]
    refine withDensity_congr_ae ?_
    filter_upwards [K.rnDeriv_ne_top (K + L)] with x hx
    exact (ENNReal.coe_toNNReal hx).symm
  · have hac : L t ≪ (K + L) t :=
      Measure.absolutelyContinuous_of_le ((le_add_of_nonneg_left bot_le : L ≤ K + L) t)
    rw [← Kernel.withDensity_rnDeriv_eq hac,
      Kernel.withDensity_apply _ (L.measurable_rnDeriv (K + L))]
    refine withDensity_congr_ae ?_
    filter_upwards [L.rnDeriv_ne_top (K + L)] with x hx
    exact (ENNReal.coe_toNNReal hx).symm

/-- **Measurability of fiberwise Tsallis divergence on countably generated spaces**: when $S_1$ is
countable or $\mathcal{S}_2$ is countably generated, $t \mapsto T_\alpha(K_t \Vert L_t)$ is
measurable for any finite kernels $K, L : \mathrm{Kernel}\, S_1\, S_2$ and order
$\alpha \in \mathbb{R}_+$, with no auxiliary dominating kernel required. -/
theorem measurable_tsallisDiv_kernel (α : ℝ≥0) (K L : Kernel S₁ S₂)
    [IsFiniteKernel K] [IsFiniteKernel L] :
    Measurable (fun t : S₁ ↦ tsallisDiv α (K t) (L t)) := by
  obtain ⟨k, ℓ, hk, hℓ, hK, hL⟩ := exists_kernel_densities_add K L
  exact measurable_tsallisDiv_kernel_of_densities α hk hℓ hK hL

/-- **Order-zero disintegration for countably generated target spaces with base densities**:
under `MeasurableSpace.CountableOrCountablyGenerated S₁ S₂`, for $\sigma$-finite measures
$\lambda, \mu, \nu$ with measurable densities $f, g : S_1 \to \mathbb{R}_+$ relative to $\nu$ and
probability kernels $K, L$,
$T_0(\lambda \otimes K \Vert \mu \otimes L) = T_0(\lambda \Vert \mu) +
\int_{\{t \mid f(t) \ne 0\}} T_0(K_t \Vert L_t) \, \mu(dt)$. -/
theorem tsallisDiv_zero_compProd_of_measure_densities
    {la μ ν : Measure S₁} [SigmaFinite la] [SigmaFinite μ] [SigmaFinite ν]
    (K L : Kernel S₁ S₂) [IsMarkovKernel K] [IsMarkovKernel L]
    {f g : S₁ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hla : la = ν.withDensity (fun t ↦ (f t : ℝ≥0∞)))
    (hmu : μ = ν.withDensity (fun t ↦ (g t : ℝ≥0∞))) :
    tsallisDiv 0 (la ⊗ₘ K) (μ ⊗ₘ L) =
      tsallisDiv 0 la μ + ∫⁻ t in {t | f t ≠ 0}, tsallisDiv 0 (K t) (L t) ∂μ := by
  obtain ⟨k, ℓ, hk, hℓ, hK, hL⟩ := exists_kernel_densities_add K L
  exact tsallisDiv_zero_compProd_of_densities hf hg hla hmu hk hℓ hK hL

/-- **Generic-order ($\alpha \notin \{0, 1\}$) disintegration for countably generated target spaces
with base densities**: under `MeasurableSpace.CountableOrCountablyGenerated S₁ S₂`, for
$\alpha \notin \{0, 1\}$, $\sigma$-finite measures $\lambda, \mu, \nu$ with measurable densities
$f, g : S_1 \to \mathbb{R}_+$ relative to $\nu$, and probability kernels $K, L$,
$T_\alpha(\lambda \otimes K \Vert \mu \otimes L) = T_\alpha(\lambda \Vert \mu) +
\int_{S_1} T_\alpha(K_t \Vert L_t) \, f(t)^\alpha g(t)^{1 - \alpha} \, \nu(dt)$. -/
theorem tsallisDiv_ne_zero_one_compProd_of_measure_densities
    {α : ℝ≥0} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    {la μ ν : Measure S₁} [SigmaFinite la] [SigmaFinite μ] [SigmaFinite ν]
    (K L : Kernel S₁ S₂) [IsMarkovKernel K] [IsMarkovKernel L]
    {f g : S₁ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hla : la = ν.withDensity (fun t ↦ (f t : ℝ≥0∞)))
    (hmu : μ = ν.withDensity (fun t ↦ (g t : ℝ≥0∞))) :
    tsallisDiv α (la ⊗ₘ K) (μ ⊗ₘ L) =
      tsallisDiv α la μ +
        ∫⁻ t, tsallisDiv α (K t) (L t) *
          ((f t : ℝ≥0∞) ^ (α : ℝ) * (g t : ℝ≥0∞) ^ (1 - (α : ℝ))) ∂ν := by
  obtain ⟨k, ℓ, hk, hℓ, hK, hL⟩ := exists_kernel_densities_add K L
  exact tsallisDiv_ne_zero_one_compProd_of_densities hα0 hα1 hf hg hla hmu hk hℓ hK hL

/-- **All-order disintegration for countably generated target spaces with base densities**:
under `MeasurableSpace.CountableOrCountablyGenerated S₁ S₂`, for any $\sigma$-finite measures
$\lambda, \mu, \nu$ on $S_1$ with measurable densities $f, g : S_1 \to \mathbb{R}_+$ relative to
$\nu$ and any probability kernels $K, L$ from $S_1$ into $S_2$,
$T_\alpha(\lambda \otimes K \Vert \mu \otimes L)$ equals
$T_0(\lambda \Vert \mu) + \int_{\{t \mid f(t) \ne 0\}} T_0(K_t \Vert L_t) \, \mu(dt)$ for
$\alpha = 0$, $T_1(\lambda \Vert \mu) + \int_{S_1} T_1(K_t \Vert L_t) \, \lambda(dt)$ for
$\alpha = 1$, and $T_\alpha(\lambda \Vert \mu) + \int_{S_1} T_\alpha(K_t \Vert L_t) \,
f(t)^\alpha g(t)^{1 - \alpha} \, \nu(dt)$ for $\alpha \notin \{0, 1\}$, without assuming an
auxiliary kernel $M$. -/
theorem tsallisDiv_compProd_of_measure_densities (α : ℝ≥0)
    {la μ ν : Measure S₁} [SigmaFinite la] [SigmaFinite μ] [SigmaFinite ν]
    (K L : Kernel S₁ S₂) [IsMarkovKernel K] [IsMarkovKernel L]
    {f g : S₁ → ℝ≥0} (hf : Measurable f) (hg : Measurable g)
    (hla : la = ν.withDensity (fun t ↦ (f t : ℝ≥0∞)))
    (hmu : μ = ν.withDensity (fun t ↦ (g t : ℝ≥0∞))) :
    tsallisDiv α (la ⊗ₘ K) (μ ⊗ₘ L) =
      if α = 0 then
        tsallisDiv 0 la μ + ∫⁻ t in {t | f t ≠ 0}, tsallisDiv 0 (K t) (L t) ∂μ
      else if α = 1 then
        tsallisDiv 1 la μ + ∫⁻ t, tsallisDiv 1 (K t) (L t) ∂la
      else
        tsallisDiv α la μ +
          ∫⁻ t, tsallisDiv α (K t) (L t) *
            ((f t : ℝ≥0∞) ^ (α : ℝ) * (g t : ℝ≥0∞) ^ (1 - (α : ℝ))) ∂ν := by
  obtain ⟨k, ℓ, hk, hℓ, hK, hL⟩ := exists_kernel_densities_add K L
  exact tsallisDiv_compProd_of_densities α hf hg hla hmu hk hℓ hK hL

/-- **Canonical all-order disintegration for countably generated target spaces**: under
`MeasurableSpace.CountableOrCountablyGenerated S₁ S₂`, for any $\sigma$-finite measures
$\lambda, \mu$ on $S_1$ and probability kernels $K, L$ from $S_1$ into $S_2$,
$T_\alpha(\lambda \otimes K \Vert \mu \otimes L)$ equals
$T_0(\lambda \Vert \mu) + \int_{\{t \mid \frac{d\lambda}{d(\lambda + \mu)}(t) \ne 0\}}
T_0(K_t \Vert L_t) \, \mu(dt)$ for $\alpha = 0$,
$T_1(\lambda \Vert \mu) + \int_{S_1} T_1(K_t \Vert L_t) \, \lambda(dt)$ for $\alpha = 1$, and
$T_\alpha(\lambda \Vert \mu) + \int_{S_1} T_\alpha(K_t \Vert L_t)
\left(\frac{d\lambda}{d(\lambda + \mu)}(t)\right)^\alpha
\left(\frac{d\mu}{d(\lambda + \mu)}(t)\right)^{1 - \alpha} \, d(\lambda + \mu)$ for
$\alpha \notin \{0, 1\}$, with zero auxiliary reference measure or dominating kernel parameters. -/
theorem tsallisDiv_compProd (α : ℝ≥0) (la μ : Measure S₁) [SigmaFinite la] [SigmaFinite μ]
    (K L : Kernel S₁ S₂) [IsMarkovKernel K] [IsMarkovKernel L] :
    tsallisDiv α (la ⊗ₘ K) (μ ⊗ₘ L) =
      if α = 0 then
        tsallisDiv 0 la μ +
          ∫⁻ t in {t | la.rnDeriv (la + μ) t ≠ 0}, tsallisDiv 0 (K t) (L t) ∂μ
      else if α = 1 then
        tsallisDiv 1 la μ + ∫⁻ t, tsallisDiv 1 (K t) (L t) ∂la
      else
        tsallisDiv α la μ +
          ∫⁻ t, tsallisDiv α (K t) (L t) *
            (la.rnDeriv (la + μ) t ^ (α : ℝ) *
              μ.rnDeriv (la + μ) t ^ (1 - (α : ℝ))) ∂(la + μ) := by
  obtain ⟨k, ℓ, hk, hℓ, hK, hL⟩ := exists_kernel_densities_add K L
  exact tsallisDiv_compProd_of_kernel_densities α la μ hk hℓ hK hL

/-- **Canonical order-zero disintegration for countably generated target spaces**:
under `MeasurableSpace.CountableOrCountablyGenerated S₁ S₂`, for $\sigma$-finite measures
$\lambda, \mu$ and probability kernels $K, L$,
$T_0(\lambda \otimes K \Vert \mu \otimes L) = T_0(\lambda \Vert \mu) +
\int_{\{t \mid \frac{d\lambda}{d(\lambda + \mu)}(t) \ne 0\}} T_0(K_t \Vert L_t) \, \mu(dt)$. -/
theorem tsallisDiv_zero_compProd (la μ : Measure S₁) [SigmaFinite la] [SigmaFinite μ]
    (K L : Kernel S₁ S₂) [IsMarkovKernel K] [IsMarkovKernel L] :
    tsallisDiv 0 (la ⊗ₘ K) (μ ⊗ₘ L) =
      tsallisDiv 0 la μ +
        ∫⁻ t in {t | la.rnDeriv (la + μ) t ≠ 0}, tsallisDiv 0 (K t) (L t) ∂μ := by
  simpa using tsallisDiv_compProd 0 la μ K L

/-- **Canonical unit-order (Kullback–Leibler) disintegration for countably generated target
spaces**: under `MeasurableSpace.CountableOrCountablyGenerated S₁ S₂`, for $\sigma$-finite measures
$\lambda, \mu$ and probability kernels $K, L$,
$T_1(\lambda \otimes K \Vert \mu \otimes L) = T_1(\lambda \Vert \mu) +
\int_{S_1} T_1(K_t \Vert L_t) \, \lambda(dt)$. -/
theorem tsallisDiv_one_compProd (la μ : Measure S₁) [SigmaFinite la] [SigmaFinite μ]
    (K L : Kernel S₁ S₂) [IsMarkovKernel K] [IsMarkovKernel L] :
    tsallisDiv 1 (la ⊗ₘ K) (μ ⊗ₘ L) =
      tsallisDiv 1 la μ + ∫⁻ t, tsallisDiv 1 (K t) (L t) ∂la := by
  simpa using tsallisDiv_compProd 1 la μ K L

/-- **Canonical generic-order ($\alpha \notin \{0, 1\}$) disintegration for countably generated
target spaces**: under `MeasurableSpace.CountableOrCountablyGenerated S₁ S₂`, for
$\alpha \notin \{0, 1\}$, $\sigma$-finite measures $\lambda, \mu$, and probability kernels $K, L$,
$T_\alpha(\lambda \otimes K \Vert \mu \otimes L) = T_\alpha(\lambda \Vert \mu) +
\int_{S_1} T_\alpha(K_t \Vert L_t) \left(\frac{d\lambda}{d(\lambda + \mu)}(t)\right)^\alpha
\left(\frac{d\mu}{d(\lambda + \mu)}(t)\right)^{1 - \alpha} \, d(\lambda + \mu)$. -/
theorem tsallisDiv_ne_zero_one_compProd {α : ℝ≥0} (hα0 : α ≠ 0) (hα1 : α ≠ 1)
    (la μ : Measure S₁) [SigmaFinite la] [SigmaFinite μ]
    (K L : Kernel S₁ S₂) [IsMarkovKernel K] [IsMarkovKernel L] :
    tsallisDiv α (la ⊗ₘ K) (μ ⊗ₘ L) =
      tsallisDiv α la μ +
        ∫⁻ t, tsallisDiv α (K t) (L t) *
          (la.rnDeriv (la + μ) t ^ (α : ℝ) *
            μ.rnDeriv (la + μ) t ^ (1 - (α : ℝ))) ∂(la + μ) := by
  have h := tsallisDiv_compProd α la μ K L
  rwa [ite_eq_right hα0, ite_eq_right hα1] at h

end CountablyGeneratedDisintegration

/-! ### 3. Intended-domain infinite-measure benchmark on ℝ × ℝ -/

section Benchmark

/-- **Intended-domain infinite-measure disintegration witness on $\mathbb{R} \times \mathbb{R}$**:
taking $\lambda = \mathrm{Leb}$, $\mu = (1 + 3 \cdot \mathbf{1}_{[0, 1]}) \, \mathrm{Leb}$, and
distinct probability kernels $K \ne L$ on $\mathbb{R}$ yields infinite $\sigma$-finite base measures
($\lambda(\mathbb{R}) = \mu(\mathbb{R}) = \infty$) with finite, strictly positive disintegrated
order-$1/2$ Tsallis divergence strictly exceeding the base divergence:
$0 < T_{1/2}(\lambda \Vert \mu) < T_{1/2}(\lambda \otimes K \Vert \mu \otimes L) < \infty$. -/
theorem exists_tsallisDiv_compProd_volume_real :
    ∃ (la μ : Measure ℝ) (K L : Kernel ℝ ℝ),
      SigmaFinite la ∧ SigmaFinite μ ∧ IsMarkovKernel K ∧ IsMarkovKernel L ∧
      la = volume ∧ la Set.univ = ∞ ∧ μ Set.univ = ∞ ∧ K ≠ L ∧
      0 < tsallisDiv (1 / 2) (la ⊗ₘ K) (μ ⊗ₘ L) ∧
      tsallisDiv (1 / 2) (la ⊗ₘ K) (μ ⊗ₘ L) < ∞ ∧
      tsallisDiv (1 / 2) la μ < tsallisDiv (1 / 2) (la ⊗ₘ K) (μ ⊗ₘ L) := by
  classical
  let A : Set ℝ := Icc (0 : ℝ) 1
  have hA : MeasurableSet A := measurableSet_Icc
  let f : ℝ → ℝ≥0 := fun _ ↦ 1
  let g : ℝ → ℝ≥0 := fun t ↦ if t ∈ A then 4 else 1
  have hf : Measurable f := measurable_const
  have hg : Measurable g := Measurable.ite hA measurable_const measurable_const
  let la : Measure ℝ := volume
  let μ : Measure ℝ := volume.withDensity (fun t ↦ (g t : ℝ≥0∞))
  have hla_wd : la = volume.withDensity (fun t ↦ (f t : ℝ≥0∞)) := by simp [la, f]
  have hμ_wd : μ = volume.withDensity (fun t ↦ (g t : ℝ≥0∞)) := rfl
  have hla_top : la Set.univ = ∞ := by simp [la]
  have hμ_ge : la ≤ μ := by
    rw [Measure.le_iff]
    intro B hB
    calc
      la B = ∫⁻ _ in B, 1 ∂volume := (setLIntegral_one B).symm
      _ ≤ ∫⁻ t in B, (g t : ℝ≥0∞) ∂volume := setLIntegral_mono' hB fun t _ ↦ by
          dsimp [g]; split_ifs <;> norm_num
      _ = μ B := (withDensity_apply' _ B).symm
  have hμ_top : μ Set.univ = ∞ := top_le_iff.1 (hla_top ▸ hμ_ge Set.univ)
  let K : Kernel ℝ ℝ := Kernel.const ℝ (Measure.dirac (0 : ℝ))
  let L : Kernel ℝ ℝ := Kernel.piecewise hA
    (Kernel.const ℝ (Measure.dirac (1 : ℝ)))
    (Kernel.const ℝ (Measure.dirac (0 : ℝ)))
  have hKL_ne : K ≠ L := by
    intro hEq
    have h0 : K 0 ({0} : Set ℝ) = L 0 ({0} : Set ℝ) := by rw [hEq]
    have hmem0 : (0 : ℝ) ∈ A := ⟨le_rfl, zero_le_one⟩
    simp [K, L, Kernel.piecewise_apply, hmem0] at h0
  have hvolA : volume A = 1 := by simp [A]
  have hbase : tsallisDiv (1 / 2) la μ = 1 := by
    rw [tsallisDiv_eq_lintegral_of_densities (1 / 2) hf hg hla_wd hμ_wd]
    have hint_eq : (fun t : ℝ ↦ tsallisIntegrand (1 / 2) (f t) (g t)) = A.indicator 1 := by
      ext t
      by_cases ht : t ∈ A
      · rw [indicator_of_mem ht, Pi.one_apply, tsallisIntegrand_half]
        simp only [f, g, ht, ↓reduceIte, NNReal.coe_one, Real.sqrt_one]
        have hsq4 : Real.sqrt ((4 : ℝ≥0) : ℝ) = 2 := by
          rw [show ((4 : ℝ≥0) : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        rw [hsq4]
        norm_num
      · simp [f, g, ht, indicator_of_notMem]
    rw [hint_eq, lintegral_indicator_one hA, hvolA]
  have hdirac_div : tsallisDiv (1 / 2) (Measure.dirac (0 : ℝ)) (Measure.dirac (1 : ℝ)) = 2 := by
    let ν₀ : Measure ℝ := Measure.dirac (0 : ℝ) + Measure.dirac (1 : ℝ)
    let p₀ : ℝ → ℝ≥0 := fun x ↦ if x = 0 then 1 else 0
    let p₁ : ℝ → ℝ≥0 := fun x ↦ if x = 1 then 1 else 0
    have hp₀ : Measurable p₀ := Measurable.ite (measurableSet_singleton 0)
      measurable_const measurable_const
    have hp₁ : Measurable p₁ := Measurable.ite (measurableSet_singleton 1)
      measurable_const measurable_const
    have hd₀ : (Measure.dirac (0 : ℝ)) = ν₀.withDensity (fun x ↦ (p₀ x : ℝ≥0∞)) := by
      dsimp only [ν₀]
      rw [withDensity_add_measure, dirac_withDensity, dirac_withDensity]
      simp [p₀, zero_ne_one.symm]
    have hd₁ : (Measure.dirac (1 : ℝ)) = ν₀.withDensity (fun x ↦ (p₁ x : ℝ≥0∞)) := by
      dsimp only [ν₀]
      rw [withDensity_add_measure, dirac_withDensity, dirac_withDensity]
      simp [p₁, zero_ne_one]
    rw [tsallisDiv_eq_lintegral_of_densities (1 / 2) hp₀ hp₁ hd₀ hd₁,
      lintegral_add_measure, lintegral_dirac, lintegral_dirac]
    simp [p₀, p₁, zero_ne_one]
    norm_num
  have hcomp : tsallisDiv (1 / 2) (la ⊗ₘ K) (μ ⊗ₘ L) = 5 := by
    rw [tsallisDiv_ne_zero_one_compProd_of_measure_densities (by norm_num) (by norm_num)
      K L hf hg hla_wd hμ_wd, hbase]
    have hker_int :
        (fun t : ℝ ↦ tsallisDiv (1 / 2) (K t) (L t) *
          ((f t : ℝ≥0∞) ^ ((1 / 2 : ℝ≥0) : ℝ) *
            (g t : ℝ≥0∞) ^ (1 - ((1 / 2 : ℝ≥0) : ℝ)))) =
        A.indicator (fun _ ↦ (4 : ℝ≥0∞)) := by
      ext t
      by_cases ht : t ∈ A
      · rw [indicator_of_mem ht]
        simp only [K, L, Kernel.const_apply, Kernel.piecewise_apply, ht, ↓reduceIte,
          hdirac_div, f, g, ENNReal.coe_one, ENNReal.one_rpow, one_mul]
        have hexp : (1 : ℝ) - ((1 / 2 : ℝ≥0) : ℝ) = 1 / 2 := by norm_num
        have h4 : ((4 : ℝ≥0) : ℝ≥0∞) ^ (1 / 2 : ℝ) = 2 := by
          rw [← ENNReal.ofReal_coe_nnreal,
            ENNReal.ofReal_rpow_of_pos (by norm_num : (0 : ℝ) < ((4 : ℝ≥0) : ℝ)),
            ← Real.sqrt_eq_rpow, show ((4 : ℝ≥0) : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]
          norm_num
        rw [hexp, h4]
        norm_num
      · simp [K, L, Kernel.piecewise_apply, ht, indicator_of_notMem]
    rw [hker_int, lintegral_indicator_const hA, hvolA, mul_one]
    norm_num
  refine ⟨la, μ, K, L, inferInstance, inferInstance, inferInstance, inferInstance,
    rfl, hla_top, hμ_top, hKL_ne, ?_, ?_, ?_⟩
  · rw [hcomp]; norm_num
  · rw [hcomp]; exact ENNReal.ofNat_lt_top
  · rw [hbase, hcomp]; norm_num

end Benchmark

end Papers.arxiv_2404_00294

end
