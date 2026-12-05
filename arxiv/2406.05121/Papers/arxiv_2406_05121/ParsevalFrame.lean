module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartmut Führ, Max Getter, "Energy
   Propagation in Scattering Convolution Networks Can Be Arbitrarily Slow", arXiv:2406.05121v2,
   https://arxiv.org/abs/2406.05121, DOI: https://doi.org/10.1016/j.acha.2025.101790. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_05121.Defs
import Papers.arxiv_2406_05121.FourierOperators

/-!
# Semi-Discrete Parseval Frames, Littlewood–Paley Identity, and Reconstruction

Characterization of semi-discrete Parseval frames via the almost-everywhere Littlewood–Paley
identity, uniform frequency bounds, $L^2(\mathbb{R}^d)$ signal reconstruction, automatic
infinitude of high-pass filter banks for $d \ge 1$, and constructors for scattering filter banks
in `arXiv:2406.05121v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05121.hasSum_iff_tsum_ofReal_eq`, `hasSum_equiv_sigma_nonneg`,
  `hasSum_equiv_prod_nonneg`: non-negative real `HasSum` Tonelli helpers.
* `Papers.arxiv_2406_05121.isSemiDiscreteParsevalFrame_iff_littlewoodPaley`,
  `isSemiDiscreteParsevalFrame_insert`, `littlewoodPaley_ae`, `norm_fourier_window_le_one`,
  `norm_fourier_filter_le_one`: Parseval/Littlewood–Paley equivalence and frequency bounds.
* `Papers.arxiv_2406_05121.hasSum_reconstruction`, `infinite_filters`, `nonempty_filters`,
  `isScatteringFilterBank_of_littlewoodPaley`, `isScatteringFilterBank_range_union`:
  reconstruction, infinitude of $\Psi$, and filter-bank constructors.

## Source correspondence

* Section 1.5 (`ACHA_FuGe25.tex`, lines 335–350): semi-discrete Parseval frame, Littlewood–Paley
  condition, reconstruction, and infinitude of $\Psi$.

## Formalization notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_05121

open MeasureTheory Complex Set Filter FourierTransform
open scoped Topology Matrix FourierTransform InnerProductSpace ENNReal Convolution

/-! ### Non-negative `HasSum` Tonelli Helpers -/

/-- Characterization of unconditional convergence of a non-negative real family via
`ENNReal.ofReal` sums. -/
theorem hasSum_iff_tsum_ofReal_eq {ι : Type*} {a : ι → ℝ} {r : ℝ}
    (ha : ∀ i, 0 ≤ a i) (hr : 0 ≤ r) :
    HasSum a r ↔ ∑' i, ENNReal.ofReal (a i) = ENNReal.ofReal r := by
  constructor
  · intro h
    have h' : HasSum (fun i ↦ ENNReal.ofReal (a i)) (ENNReal.ofReal r) := by
      simpa only [HasSum, ENNReal.ofReal_sum_of_nonneg fun i _ ↦ ha i] using
        ENNReal.tendsto_ofReal h
    exact h'.tsum_eq
  · intro h
    have hsum : HasSum (fun i ↦ ENNReal.ofReal (a i)) (ENNReal.ofReal r) :=
      h ▸ CompleteLattice.summable.hasSum
    have hto := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp hsum
    rw [ENNReal.toReal_ofReal hr] at hto
    refine hto.congr fun s ↦ ?_
    rw [Function.comp_apply, ENNReal.toReal_sum fun i _ ↦ ENNReal.ofReal_ne_top]
    exact Finset.sum_congr rfl fun i _ ↦ ENNReal.toReal_ofReal (ha i)

/-- Fubini/Tonelli `HasSum` decomposition over a sigma-type equivalence for non-negative real
functions. -/
theorem hasSum_equiv_sigma_nonneg {α : Type*} {β : α → Type*} {γ : Type*}
    (e : (Σ a, β a) ≃ γ) {g : γ → ℝ} (hg : ∀ c, 0 ≤ g c)
    (hb : ∀ a, Summable (fun b ↦ g (e ⟨a, b⟩)))
    (ha : Summable (fun a ↦ ∑' b, g (e ⟨a, b⟩))) :
    HasSum g (∑' a, ∑' b, g (e ⟨a, b⟩)) := by
  refine (hasSum_iff_tsum_ofReal_eq hg
    (tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦ hg _)).mpr ?_
  rw [← e.tsum_eq, tsum_sigma (fun a b ↦ ENNReal.ofReal (g (e ⟨a, b⟩)))]
  have hinner : ∀ a, (∑' b, ENNReal.ofReal (g (e ⟨a, b⟩))) =
      ENNReal.ofReal (∑' b, g (e ⟨a, b⟩)) := fun a ↦
    (hasSum_iff_tsum_ofReal_eq (fun _ ↦ hg _) (tsum_nonneg fun _ ↦ hg _)).mp (hb a).hasSum
  simp_rw [hinner]
  exact (hasSum_iff_tsum_ofReal_eq (fun _ ↦ tsum_nonneg fun _ ↦ hg _)
    (tsum_nonneg fun _ ↦ tsum_nonneg fun _ ↦ hg _)).mp ha.hasSum

/-- Fubini/Tonelli `HasSum` decomposition over a product equivalence for non-negative real
functions. -/
theorem hasSum_equiv_prod_nonneg {α β γ : Type*} (e : α × β ≃ γ) {g : γ → ℝ}
    (hg : ∀ c, 0 ≤ g c) (hb : ∀ a, Summable (fun b ↦ g (e (a, b))))
    (ha : Summable (fun a ↦ ∑' b, g (e (a, b)))) :
    HasSum g (∑' a, ∑' b, g (e (a, b))) :=
  hasSum_equiv_sigma_nonneg ((Equiv.sigmaEquivProd α β).trans e) hg hb ha

/-! ### Parseval Frames, Littlewood–Paley Identity, Reconstruction, and Infinitude -/

/-- Equivalence between the semi-discrete Parseval frame condition and the almost-everywhere
Littlewood–Paley identity $\sum_{\psi \in \Phi} |\widehat{\psi}(\xi)|^2 = 1$ for any countable
filter collection $\Phi \subseteq L^1(\mathbb{R}^d) \cap L^2(\mathbb{R}^d)$. -/
theorem isSemiDiscreteParsevalFrame_iff_littlewoodPaley {d : ℕ} (Φ : Set (FilterFun d))
    (hcnt : Φ.Countable) :
    IsSemiDiscreteParsevalFrame Φ ↔
      ∀ᵐ ξ : Eucl d ∂volume, HasSum (fun ψ : Φ ↦ ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2) 1 := by
  rw [isSemiDiscreteParsevalFrame_iff]
  have : Countable Φ := hcnt.to_subtype
  have hmeas_term : ∀ ψ : Φ,
      Measurable (fun ξ : Eucl d ↦ ENNReal.ofReal (‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2)) :=
    fun ψ ↦ ENNReal.continuous_ofReal.measurable.comp
      (((continuous_fourier_filter ψ.1).norm.pow 2).measurable)
  have htonelli : ∀ f : L2Signal d,
      (∑' ψ : Φ, ENNReal.ofReal (‖convL2 f ψ.1‖ ^ 2)) =
        ∫⁻ ξ : Eucl d, ENNReal.ofReal (‖(𝓕 f : L2Signal d) ξ‖ ^ 2) *
          ∑' ψ : Φ, ENNReal.ofReal (‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2) := by
    intro f
    have hf_int : Integrable (fun ξ : Eucl d ↦ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2) volume :=
      integrable_norm_sq_l2Signal (𝓕 f)
    have hf_aemeas :
        AEMeasurable (fun ξ : Eucl d ↦ ENNReal.ofReal (‖(𝓕 f : L2Signal d) ξ‖ ^ 2)) volume :=
      ENNReal.continuous_ofReal.measurable.comp_aemeasurable
        hf_int.aestronglyMeasurable.aemeasurable
    have hterm : ∀ ψ : Φ, ENNReal.ofReal (‖convL2 f ψ.1‖ ^ 2) =
        ∫⁻ ξ : Eucl d, ENNReal.ofReal (‖(𝓕 f : L2Signal d) ξ‖ ^ 2) *
          ENNReal.ofReal (‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2) := fun ψ ↦ by
      rw [norm_convL2_sq,
        ofReal_integral_eq_lintegral_ofReal (integrable_fourier_sq_mul_filter_sq f ψ.1)
          (Eventually.of_forall fun _ ↦ by positivity)]
      exact lintegral_congr fun ξ ↦ ENNReal.ofReal_mul (by positivity)
    simp_rw [hterm]
    have hae_mul : ∀ ψ : Φ, AEMeasurable (fun ξ : Eucl d ↦
        ENNReal.ofReal (‖(𝓕 f : L2Signal d) ξ‖ ^ 2) *
          ENNReal.ofReal (‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2)) volume :=
      fun ψ ↦ hf_aemeas.mul (hmeas_term ψ).aemeasurable
    rw [← lintegral_tsum hae_mul]
    exact lintegral_congr fun _ ↦ ENNReal.tsum_mul_left
  constructor
  · rintro ⟨_, hframe⟩
    let S : Eucl d → ℝ≥0∞ := fun ξ ↦ ∑' ψ : Φ, ENNReal.ofReal (‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2)
    have hS_ae : S =ᵐ[volume] fun _ ↦ (1 : ℝ≥0∞) := by
      refine ae_eq_of_forall_setLIntegral_eq_of_sigmaFinite (Measurable.tsum hmeas_term)
        measurable_const fun E hE hE_lt ↦ ?_
      rw [setLIntegral_one E]
      let g : L2Signal d := indicatorConstLp 2 hE hE_lt.ne (1 : ℂ)
      let f : L2Signal d := 𝓕⁻ g
      have hFf : 𝓕 f = g := fourier_fourierInv_eq g
      have hparseval :=
        (hasSum_iff_tsum_ofReal_eq (fun _ ↦ sq_nonneg _) (sq_nonneg _)).mp (hframe f)
      have hg_ae : (g : Eucl d → ℂ) =ᵐ[volume] E.indicator (fun _ ↦ (1 : ℂ)) :=
        indicatorConstLp_coeFn
      have hnorm_g : ENNReal.ofReal (‖f‖ ^ 2) = volume E := by
        have hfg : ‖f‖ = ‖g‖ := by rw [← Lp.norm_fourier_eq f, hFf]
        rw [hfg, norm_sq_l2Signal, ofReal_integral_eq_lintegral_ofReal
          (integrable_norm_sq_l2Signal g) (Eventually.of_forall fun _ ↦ by positivity)]
        have hcongr : (∫⁻ ξ : Eucl d, ENNReal.ofReal (‖g ξ‖ ^ 2)) =
            ∫⁻ ξ : Eucl d, E.indicator 1 ξ := by
          refine lintegral_congr_ae (hg_ae.mono fun ξ hξ ↦ ?_)
          dsimp only; rw [hξ]; by_cases hmem : ξ ∈ E <;> simp [hmem]
        rw [hcongr, lintegral_indicator_one hE]
      rw [htonelli f, hFf, hnorm_g] at hparseval
      have hcongr : (∫⁻ ξ : Eucl d, ENNReal.ofReal (‖g ξ‖ ^ 2) * S ξ) =
          ∫⁻ ξ : Eucl d, E.indicator S ξ := by
        refine lintegral_congr_ae (hg_ae.mono fun ξ hξ ↦ ?_)
        dsimp only; rw [hξ]; by_cases hmem : ξ ∈ E <;> simp [hmem]
      rwa [hcongr, lintegral_indicator hE] at hparseval
    filter_upwards [hS_ae] with ξ hξ
    dsimp only [S] at hξ
    exact (hasSum_iff_tsum_ofReal_eq (fun _ ↦ sq_nonneg _) zero_le_one).mpr
      (hξ.trans ENNReal.ofReal_one.symm)
  · intro hlp
    refine ⟨hcnt, fun f ↦ ?_⟩
    rw [hasSum_iff_tsum_ofReal_eq (fun _ ↦ sq_nonneg _) (sq_nonneg _), htonelli f]
    have hcongr : (∫⁻ ξ : Eucl d, ENNReal.ofReal (‖(𝓕 f : L2Signal d) ξ‖ ^ 2) *
        ∑' ψ : Φ, ENNReal.ofReal (‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2)) =
        ∫⁻ ξ : Eucl d, ENNReal.ofReal (‖(𝓕 f : L2Signal d) ξ‖ ^ 2) := by
      refine lintegral_congr_ae (hlp.mono fun ξ hξ ↦ ?_)
      dsimp only
      rw [(hasSum_iff_tsum_ofReal_eq (fun _ ↦ sq_nonneg _) zero_le_one).mp hξ,
        ENNReal.ofReal_one, mul_one]
    rw [hcongr, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_norm_sq_l2Signal (𝓕 f)) (Eventually.of_forall fun _ ↦ by positivity),
      ← norm_sq_l2Signal, Lp.norm_fourier_eq]

/-- Any scattering filter bank $\mathfrak{F} = \{\chi\} \cup \Psi$ forms a semi-discrete Parseval
frame. -/
theorem isSemiDiscreteParsevalFrame_insert {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] :
    IsSemiDiscreteParsevalFrame (insert χ Ψ) := by
  rw [isSemiDiscreteParsevalFrame_iff]
  refine ⟨(IsScatteringFilterBank.countable_filters (χ := χ)).insert χ, fun f ↦ ?_⟩
  have hΨ := IsScatteringFilterBank.hasSum_filter_norm_sq (χ := χ) (Ψ := Ψ) f
  have hnn : 0 ≤ ‖f‖ ^ 2 - ‖convL2 f χ‖ ^ 2 := hΨ.nonneg fun _ ↦ sq_nonneg _
  rw [hasSum_iff_tsum_ofReal_eq (fun _ ↦ sq_nonneg _) (sq_nonneg _),
    tsum_insert (f := fun φ : FilterFun d ↦ ENNReal.ofReal (‖convL2 f φ‖ ^ 2))
      (IsScatteringFilterBank.window_not_mem (χ := χ) (Ψ := Ψ)),
    (hasSum_iff_tsum_ofReal_eq (fun _ ↦ sq_nonneg _) hnn).mp hΨ,
    ← ENNReal.ofReal_add (sq_nonneg _) hnn, add_sub_cancel]

private lemma norm_fourier_le_one_of_mem_insert {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {ψ : FilterFun d} (hψ : ψ ∈ insert χ Ψ) (ξ : Eucl d) :
    ‖𝓕 (⇑ψ.1) ξ‖ ≤ 1 := by
  have hfull := (isSemiDiscreteParsevalFrame_iff_littlewoodPaley (insert χ Ψ)
    ((IsScatteringFilterBank.countable_filters (χ := χ)).insert χ)).mp
      (isSemiDiscreteParsevalFrame_insert χ Ψ)
  have hae : ∀ᵐ ζ : Eucl d ∂volume, ‖𝓕 (⇑ψ.1) ζ‖ ≤ 1 := by
    filter_upwards [hfull] with ζ hζ
    let φ₀ : (insert χ Ψ : Set (FilterFun d)) := ⟨ψ, hψ⟩
    have hsq : ‖𝓕 (⇑ψ.1) ζ‖ ^ 2 ≤ 1 ^ 2 := by
      rw [one_pow]
      exact (Finset.sum_singleton (f := fun φ : (insert χ Ψ : Set (FilterFun d)) ↦
        ‖𝓕 (⇑φ.1.1) ζ‖ ^ 2) φ₀) ▸ sum_le_hasSum ({φ₀} : Finset _) (fun _ _ ↦ sq_nonneg _) hζ
    exact le_of_sq_le_sq hsq zero_le_one
  by_contra! hgt
  have hopen : IsOpen {ζ : Eucl d | 1 < ‖𝓕 (⇑ψ.1) ζ‖} :=
    isOpen_lt continuous_const (continuous_fourier_filter ψ).norm
  have hpos : volume {ζ : Eucl d | 1 < ‖𝓕 (⇑ψ.1) ζ‖} ≠ 0 :=
    hopen.measure_ne_zero volume ⟨ξ, hgt⟩
  have hae' : ∀ᵐ ζ : Eucl d ∂volume, ζ ∉ {ζ : Eucl d | 1 < ‖𝓕 (⇑ψ.1) ζ‖} :=
    hae.mono fun _ hζ hlt ↦ not_lt_of_ge hζ hlt
  exact hpos (by simpa [Set.compl_ofPred] using mem_ae_iff.mp hae')

/-- Pointwise frequency bound $\|\widehat{\chi}(\xi)\| \le 1$ everywhere on $\mathbb{R}^d$ for the
window filter of a scattering filter bank. -/
theorem norm_fourier_window_le_one {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] (ξ : Eucl d) :
    ‖𝓕 (⇑χ.1) ξ‖ ≤ 1 :=
  norm_fourier_le_one_of_mem_insert χ Ψ (mem_insert χ Ψ) ξ

/-- Pointwise frequency bound $\|\widehat{\psi}(\xi)\| \le 1$ everywhere on $\mathbb{R}^d$ for
every high-pass filter $\psi \in \Psi$ of a scattering filter bank. -/
theorem norm_fourier_filter_le_one {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] {ψ : FilterFun d} (hψ : ψ ∈ Ψ) (ξ : Eucl d) :
    ‖𝓕 (⇑ψ.1) ξ‖ ≤ 1 :=
  norm_fourier_le_one_of_mem_insert χ Ψ (mem_insert_of_mem χ hψ) ξ

/-- Almost-everywhere Littlewood–Paley identity
$|\widehat{\chi}(\xi)|^2 + \sum_{\psi \in \Psi} |\widehat{\psi}(\xi)|^2 = 1$ for a scattering
filter bank $\mathfrak{F} = \{\chi\} \cup \Psi$. -/
theorem littlewoodPaley_ae {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] :
    ∀ᵐ ξ : Eucl d ∂volume,
      HasSum (fun ψ : Ψ ↦ ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2) (1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2) := by
  have hfull := (isSemiDiscreteParsevalFrame_iff_littlewoodPaley (insert χ Ψ)
    ((IsScatteringFilterBank.countable_filters (χ := χ)).insert χ)).mp
      (isSemiDiscreteParsevalFrame_insert χ Ψ)
  filter_upwards [hfull] with ξ hξ
  have hχ_sq : ‖𝓕 (⇑χ.1) ξ‖ ^ 2 ≤ 1 := by
    simpa using pow_le_pow_left₀ (norm_nonneg _) (norm_fourier_window_le_one χ Ψ ξ) 2
  have hnn : 0 ≤ 1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2 := sub_nonneg.mpr hχ_sq
  rw [hasSum_iff_tsum_ofReal_eq (fun _ ↦ sq_nonneg _) hnn]
  have h1 := (hasSum_iff_tsum_ofReal_eq (fun _ ↦ sq_nonneg _) zero_le_one).mp hξ
  rw [tsum_insert (f := fun φ : FilterFun d ↦ ENNReal.ofReal (‖𝓕 (⇑φ.1) ξ‖ ^ 2))
    (IsScatteringFilterBank.window_not_mem (χ := χ) (Ψ := Ψ))] at h1
  have h2 : ENNReal.ofReal 1 =
      ENNReal.ofReal (‖𝓕 (⇑χ.1) ξ‖ ^ 2) + ENNReal.ofReal (1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2) := by
    rw [← ENNReal.ofReal_add (sq_nonneg _) hnn, add_sub_cancel]
  rw [h2, add_comm, add_comm (ENNReal.ofReal (‖𝓕 (⇑χ.1) ξ‖ ^ 2))] at h1
  exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp h1

private lemma fourier_convL2_involution {d : ℕ} (f : L2Signal d) (ψ : FilterFun d) :
    (𝓕 (convL2 (convL2 f ψ) (involutionFilter ψ)) : L2Signal d) =ᵐ[volume]
      fun ξ : Eucl d ↦ ((‖𝓕 (⇑ψ.1) ξ‖ ^ 2 : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ := by
  filter_upwards [fourier_convL2 (convL2 f ψ) (involutionFilter ψ),
    fourier_convL2 f ψ] with ξ h1 h2
  rw [h1, h2, fourier_involutionFilter, mul_assoc, Complex.mul_conj', mul_comm]
  push_cast; rfl

/-- Unconditional $L^2(\mathbb{R}^d)$ signal reconstruction identity
$\sum_{\psi \in \Psi} (f * \psi) * \psi^* = f - (f * \chi) * \chi^*$ for any scattering filter
bank $\mathfrak{F} = \{\chi\} \cup \Psi$. -/
theorem hasSum_reconstruction {d : ℕ} (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] (f : L2Signal d) :
    HasSum (fun ψ : Ψ ↦ convL2 (convL2 f ψ.1) (involutionFilter ψ.1))
      (f - convL2 (convL2 f χ) (involutionFilter χ)) := by
  rw [HasSum, tendsto_iff_norm_sub_tendsto_zero]
  have hsq_tendsto :
      Tendsto (fun s : Finset Ψ ↦
        (‖f‖ ^ 2 - ‖convL2 f χ‖ ^ 2) - ∑ ψ ∈ s, ‖convL2 f ψ.1‖ ^ 2)
        (SummationFilter.unconditional Ψ).filter (𝓝 0) := by
    convert (tendsto_const_nhds (x := ‖f‖ ^ 2 - ‖convL2 f χ‖ ^ 2)).sub
      (IsScatteringFilterBank.hasSum_filter_norm_sq (χ := χ) (Ψ := Ψ) f) using 1
    rw [sub_self]
  have hbound : ∀ s : Finset Ψ,
      ‖(∑ ψ ∈ s, convL2 (convL2 f ψ.1) (involutionFilter ψ.1)) -
        (f - convL2 (convL2 f χ) (involutionFilter χ))‖ ^ 2 ≤
        (‖f‖ ^ 2 - ‖convL2 f χ‖ ^ 2) - ∑ ψ ∈ s, ‖convL2 f ψ.1‖ ^ 2 := by
    intro s
    let g : L2Signal d := (f - convL2 (convL2 f χ) (involutionFilter χ)) -
      ∑ ψ ∈ s, convL2 (convL2 f ψ.1) (involutionFilter ψ.1)
    rw [norm_sub_rev]
    change ‖g‖ ^ 2 ≤ _
    have hFg_eq : 𝓕 g = 𝓕 f - 𝓕 (convL2 (convL2 f χ) (involutionFilter χ)) -
        ∑ ψ ∈ s, 𝓕 (convL2 (convL2 f ψ.1) (involutionFilter ψ.1)) := by
      dsimp only [g]
      rw [← FourierTransform.fourierCLM_apply (R := ℂ)
        (f - convL2 (convL2 f χ) (involutionFilter χ) -
          ∑ ψ ∈ s, convL2 (convL2 f ψ.1) (involutionFilter ψ.1)),
        map_sub, map_sub, map_sum]
      rfl
    have hae_sum : ∀ᵐ ξ : Eucl d ∂volume, ∀ ψ ∈ s,
        (𝓕 (convL2 (convL2 f ψ.1) (involutionFilter ψ.1)) : L2Signal d) ξ =
          ((‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 : ℝ) : ℂ) * (𝓕 f : L2Signal d) ξ :=
      (ae_ball_iff s.countable_toSet).mpr fun ψ _ ↦ fourier_convL2_involution f ψ.1
    have hae_Fg : (𝓕 g : L2Signal d) =ᵐ[volume] fun ξ : Eucl d ↦
        (((1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2 - ∑ ψ ∈ s, ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 : ℝ) : ℂ)) *
          (𝓕 f : L2Signal d) ξ := by
      rw [hFg_eq]
      filter_upwards [Lp.coeFn_sub (𝓕 f - 𝓕 (convL2 (convL2 f χ) (involutionFilter χ)))
          (∑ ψ ∈ s, 𝓕 (convL2 (convL2 f ψ.1) (involutionFilter ψ.1))),
        Lp.coeFn_sub (𝓕 f) (𝓕 (convL2 (convL2 f χ) (involutionFilter χ))),
        fourier_convL2_involution f χ,
        coeFn_finset_sum_l2 s (fun ψ : Ψ ↦ 𝓕 (convL2 (convL2 f ψ.1) (involutionFilter ψ.1))),
        hae_sum] with ξ hsub1 hsub2 hχ hsum hψs
      rw [hsub1, Pi.sub_apply, hsub2, Pi.sub_apply, hχ, hsum,
        Finset.sum_congr rfl fun ψ hψ ↦ hψs ψ hψ, ← Finset.sum_mul]
      push_cast; ring
    have hf_int : Integrable (fun ξ : Eucl d ↦ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2) volume :=
      integrable_norm_sq_l2Signal (𝓕 f)
    have hχ_int := integrable_fourier_sq_mul_filter_sq f χ
    have hsum_int : Integrable (fun ξ : Eucl d ↦
        ∑ ψ ∈ s, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2) volume :=
      integrable_finsetSum s fun ψ _ ↦ integrable_fourier_sq_mul_filter_sq f ψ.1
    have hfun_eq : (fun ξ : Eucl d ↦
        (1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2 - ∑ ψ ∈ s, ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2) *
          ‖(𝓕 f : L2Signal d) ξ‖ ^ 2) =
        fun ξ ↦ (‖(𝓕 f : L2Signal d) ξ‖ ^ 2 -
          ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑χ.1) ξ‖ ^ 2) -
          ∑ ψ ∈ s, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 := by
      ext ξ; rw [← Finset.mul_sum]; ring
    have hrhs_int : Integrable (fun ξ : Eucl d ↦
        (1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2 - ∑ ψ ∈ s, ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2) *
          ‖(𝓕 f : L2Signal d) ξ‖ ^ 2) volume := by
      rw [hfun_eq]; exact (hf_int.sub hχ_int).sub hsum_int
    have hrhs_eq : (‖f‖ ^ 2 - ‖convL2 f χ‖ ^ 2) - ∑ ψ ∈ s, ‖convL2 f ψ.1‖ ^ 2 =
        ∫ ξ : Eucl d, (1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2 - ∑ ψ ∈ s, ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2) *
          ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 := by
      have hint_eq := congr_arg (integral volume) hfun_eq
      have hsub1 : (∫ ξ : Eucl d, (‖(𝓕 f : L2Signal d) ξ‖ ^ 2 -
          ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑χ.1) ξ‖ ^ 2) -
          ∑ ψ ∈ s, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2) =
          (∫ ξ : Eucl d, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 -
            ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑χ.1) ξ‖ ^ 2) -
          ∫ ξ : Eucl d, ∑ ψ ∈ s, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2 :=
        integral_sub (hf_int.sub hχ_int) hsum_int
      have hsub2 : (∫ ξ : Eucl d, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 -
          ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑χ.1) ξ‖ ^ 2) =
          (∫ ξ : Eucl d, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2) -
          ∫ ξ : Eucl d, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑χ.1) ξ‖ ^ 2 :=
        integral_sub hf_int hχ_int
      have hsum_eq := integral_finsetSum s fun ψ _ ↦ integrable_fourier_sq_mul_filter_sq f ψ.1
      rw [hint_eq, hsub1, hsub2, hsum_eq, ← norm_sq_l2Signal, Lp.norm_fourier_eq,
        ← norm_convL2_sq]
      congr 1; exact Finset.sum_congr rfl fun ψ _ ↦ norm_convL2_sq f ψ.1
    rw [← Lp.norm_fourier_eq g, norm_sq_l2Signal, hrhs_eq]
    refine integral_mono_ae (integrable_norm_sq_l2Signal (𝓕 g)) hrhs_int ?_
    filter_upwards [hae_Fg, littlewoodPaley_ae χ Ψ] with ξ hFg hlp
    rw [hFg, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hpart := sum_le_hasSum s (fun _ _ ↦ sq_nonneg _) hlp
    let r : ℝ := 1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2 - ∑ ψ ∈ s, ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2
    have hr0 : 0 ≤ r := sub_nonneg.mpr hpart
    have hr1 : r ≤ 1 := by
      linarith [Finset.sum_nonneg fun (ψ : Ψ) (_ : ψ ∈ s) ↦ sq_nonneg ‖𝓕 (⇑ψ.1.1) ξ‖,
        sq_nonneg ‖𝓕 (⇑χ.1) ξ‖]
    exact mul_le_mul_of_nonneg_right (by nlinarith : r ^ 2 ≤ r) (sq_nonneg _)
  have hnorm_sq := squeeze_zero (fun _ ↦ sq_nonneg _) hbound hsq_tendsto
  have hsqrt := (Real.continuous_sqrt.tendsto' 0 0 Real.sqrt_zero).comp hnorm_sq
  exact hsqrt.congr fun s ↦ by rw [Function.comp_apply, Real.sqrt_sq (norm_nonneg _)]

/-- For $d \ge 1$, the high-pass filter set $\Psi$ of any scattering filter bank
$\mathfrak{F} = \{\chi\} \cup \Psi$ is automatically infinite (by the Riemann–Lebesgue lemma and
the Littlewood–Paley identity). -/
theorem infinite_filters {d : ℕ} [NeZero d] (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] :
    Ψ.Infinite := by
  intro hfin
  let F : Set (FilterFun d) := insert χ Ψ
  have hFfin : F.Finite := hfin.insert χ
  let _inst : Fintype F := hFfin.fintype
  have htend :
      Tendsto (fun ξ : Eucl d ↦ ∑ φ : F, ‖𝓕 (⇑φ.1.1) ξ‖ ^ 2) (cocompact (Eucl d)) (𝓝 0) := by
    have h := tendsto_finsetSum (Finset.univ : Finset F) (a := fun _ : F ↦ (0 : ℝ))
      fun φ _ ↦ ((continuous_norm.pow 2).tendsto' (0 : ℂ) 0 (by simp)).comp
        (tendsto_fourier_filter_cocompact φ.1)
    rw [Finset.sum_const_zero] at h
    exact h
  obtain ⟨K, hK_comp, hK_sub⟩ := mem_cocompact.mp (htend.eventually (Iio_mem_nhds zero_lt_one))
  obtain ⟨R, hR⟩ := hK_comp.isBounded.subset_closedBall (0 : Eucl d)
  let i₀ : Fin d := ⟨0, NeZero.pos d⟩
  let v : Eucl d := WithLp.toLp 2 (fun _ : Fin d ↦ max R 0 + 1)
  have hv_norm : R < ‖v‖ := by
    have hle : ‖v i₀‖ ≤ ‖v‖ := PiLp.norm_apply_le (p := 2) v i₀
    have hv0 : ‖v i₀‖ = max R 0 + 1 := Real.norm_of_nonneg (by positivity)
    linarith [le_max_left R 0]
  have hv_not_K : v ∉ K := fun hvK ↦
    not_le_of_gt hv_norm (by simpa [Metric.mem_closedBall] using hR hvK)
  have hK_compl_pos : volume Kᶜ ≠ 0 :=
    hK_comp.isClosed.isOpen_compl.measure_ne_zero volume ⟨v, hv_not_K⟩
  have hlp := (isSemiDiscreteParsevalFrame_iff_littlewoodPaley F hFfin.countable).mp
    (isSemiDiscreteParsevalFrame_insert χ Ψ)
  have hnull : volume {ξ : Eucl d | ¬ HasSum (fun φ : F ↦ ‖𝓕 (⇑φ.1.1) ξ‖ ^ 2) 1} = 0 :=
    mem_ae_iff.mp hlp
  have hsub : Kᶜ ⊆ {ξ : Eucl d | ¬ HasSum (fun φ : F ↦ ‖𝓕 (⇑φ.1.1) ξ‖ ^ 2) 1} := by
    intro ξ hξ hsum
    have hlt : (∑ φ : F, ‖𝓕 (⇑φ.1.1) ξ‖ ^ 2) < 1 := hK_sub hξ
    have heq : (∑ φ : F, ‖𝓕 (⇑φ.1.1) ξ‖ ^ 2) = 1 := (hasSum_fintype _).unique hsum
    linarith
  exact hK_compl_pos (measure_mono_null hsub hnull)

/-- For $d \ge 1$, the high-pass filter set $\Psi$ of any scattering filter bank is nonempty. -/
theorem nonempty_filters {d : ℕ} [NeZero d] (χ : FilterFun d) (Ψ : Set (FilterFun d))
    [IsScatteringFilterBank χ Ψ] :
    Ψ.Nonempty :=
  (infinite_filters χ Ψ).nonempty

/-! ### Scattering Filter Bank Constructors from Littlewood–Paley Identities -/

/-- Construct an `IsScatteringFilterBank χ Ψ` instance from countability of $\Psi$, disjointness
$\chi \notin \Psi$, and the almost-everywhere Littlewood–Paley identity
$\sum_{\psi \in \Psi} |\widehat{\psi}(\xi)|^2 = 1 - |\widehat{\chi}(\xi)|^2$. -/
theorem isScatteringFilterBank_of_littlewoodPaley {d : ℕ} (χ : FilterFun d)
    (Ψ : Set (FilterFun d)) (hcount : Ψ.Countable) (hnotmem : χ ∉ Ψ)
    (hlp : ∀ᵐ ξ : Eucl d ∂volume,
      HasSum (fun ψ : Ψ ↦ ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2) (1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2)) :
    IsScatteringFilterBank χ Ψ := by
  have : Countable Ψ := hcount.to_subtype
  refine { countable_filters := hcount, window_not_mem := hnotmem, hasSum_filter_norm_sq := ?_ }
  intro f
  let F : Ψ → Eucl d → ℝ≥0∞ :=
    fun ψ ξ ↦ ENNReal.ofReal (‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑ψ.1.1) ξ‖ ^ 2)
  have hF_meas : ∀ ψ : Ψ, AEMeasurable (F ψ) volume := fun ψ ↦
    ENNReal.measurable_ofReal.comp_aemeasurable
      (((Lp.aestronglyMeasurable (𝓕 f)).norm.pow 2).mul
        ((continuous_fourier_filter ψ.1).norm.pow 2).aestronglyMeasurable).aemeasurable
  have hsum_ae : (fun ξ : Eucl d ↦ ∑' ψ : Ψ, F ψ ξ) =ᵐ[volume]
      fun ξ : Eucl d ↦
        ENNReal.ofReal (‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2)) := by
    filter_upwards [hlp] with ξ hξ
    have hmul := hξ.mul_left (‖(𝓕 f : L2Signal d) ξ‖ ^ 2)
    rw [← hmul.tsum_eq, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hmul.summable]
  have hf_int : Integrable (fun ξ : Eucl d ↦ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2) volume :=
    integrable_norm_sq_l2Signal (𝓕 f)
  have hprod_int : ∀ φ' : FilterFun d,
      Integrable (fun ξ : Eucl d ↦ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑φ'.1) ξ‖ ^ 2) volume :=
    fun φ' ↦ integrable_fourier_sq_mul_filter_sq f φ'
  have hrhs_fun : (fun ξ : Eucl d ↦ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2)) =
      fun ξ : Eucl d ↦ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 -
        ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * ‖𝓕 (⇑χ.1) ξ‖ ^ 2 := by
    ext ξ; ring
  have hrhs_int : Integrable
      (fun ξ : Eucl d ↦ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2)) volume := by
    rw [hrhs_fun]; exact hf_int.sub (hprod_int χ)
  have hrhs_nonneg : 0 ≤ᵐ[volume]
      fun ξ : Eucl d ↦ ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2) := by
    filter_upwards [hlp] with ξ hξ
    exact mul_nonneg (sq_nonneg _) (hξ.nonneg fun _ ↦ sq_nonneg _)
  have hrhs_val : ∫ ξ : Eucl d, ‖(𝓕 f : L2Signal d) ξ‖ ^ 2 * (1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2) =
      ‖f‖ ^ 2 - ‖convL2 f χ‖ ^ 2 := by
    have hint_eq := congr_arg (integral volume) hrhs_fun
    rw [hint_eq, integral_sub hf_int (hprod_int χ), ← norm_sq_l2Signal (𝓕 f),
      Lp.norm_fourier_eq f, ← norm_convL2_sq f χ]
  have hlint : ∑' ψ : Ψ, ENNReal.ofReal (‖convL2 f ψ.1‖ ^ 2) =
      ENNReal.ofReal (‖f‖ ^ 2 - ‖convL2 f χ‖ ^ 2) := by
    have hterm : ∀ ψ : Ψ, ENNReal.ofReal (‖convL2 f ψ.1‖ ^ 2) = ∫⁻ ξ, F ψ ξ ∂volume :=
      fun ψ ↦ by
        rw [norm_convL2_sq f ψ.1,
          ofReal_integral_eq_lintegral_ofReal (hprod_int ψ.1)
            (Eventually.of_forall fun _ ↦ by positivity)]
    simp_rw [hterm]
    rw [← lintegral_tsum hF_meas, lintegral_congr_ae hsum_ae,
      ← ofReal_integral_eq_lintegral_ofReal hrhs_int hrhs_nonneg, hrhs_val]
  have hne_top : (∑' ψ : Ψ, ENNReal.ofReal (‖convL2 f ψ.1‖ ^ 2)) ≠ ⊤ := by
    rw [hlint]; exact ENNReal.ofReal_ne_top
  have hsummable_nn : Summable (fun ψ : Ψ ↦ Real.toNNReal (‖convL2 f ψ.1‖ ^ 2)) :=
    ENNReal.tsum_coe_ne_top_iff_summable.mp hne_top
  have hsummable : Summable (fun ψ : Ψ ↦ ‖convL2 f ψ.1‖ ^ 2) :=
    (NNReal.summable_coe.mpr hsummable_nn).congr fun _ ↦ Real.coe_toNNReal _ (sq_nonneg _)
  have hnonneg_rhs : 0 ≤ ‖f‖ ^ 2 - ‖convL2 f χ‖ ^ 2 := by
    rw [← hrhs_val]; exact integral_nonneg_of_ae hrhs_nonneg
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hsummable] at hlint
  have htsum : ∑' ψ : Ψ, ‖convL2 f ψ.1‖ ^ 2 = ‖f‖ ^ 2 - ‖convL2 f χ‖ ^ 2 :=
    (ENNReal.ofReal_eq_ofReal_iff (tsum_nonneg fun _ ↦ sq_nonneg _) hnonneg_rhs).mp hlint
  rw [← htsum]
  exact hsummable.hasSum

/-- Construct an `IsScatteringFilterBank χ Ψ` instance when $\Psi = \mathrm{range}(p) \cup
\mathrm{range}(q)$ is the injective union of two $\mathbb{N}$-indexed filter families satisfying
the pairwise Littlewood–Paley identity almost everywhere. -/
theorem isScatteringFilterBank_range_union {d : ℕ} (χ : FilterFun d)
    (p q : ℕ → FilterFun d) (Ψ : Set (FilterFun d))
    (hΨ : Ψ = Set.range p ∪ Set.range q)
    (hinj : Function.Injective (Sum.elim p q)) (hnotmem : χ ∉ Ψ)
    (hlp : ∀ᵐ ξ : Eucl d ∂volume,
      HasSum (fun n : ℕ ↦ ‖𝓕 (⇑(p n).1) ξ‖ ^ 2 + ‖𝓕 (⇑(q n).1) ξ‖ ^ 2)
        (1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2)) :
    IsScatteringFilterBank χ Ψ := by
  have hrange : Set.range (Sum.elim p q) = Ψ := by rw [hΨ, Sum.elim_range]
  let e : (ℕ ⊕ ℕ) ≃ ↥Ψ :=
    (Equiv.ofInjective (Sum.elim p q) hinj).trans (Set.equivOfEq hrange)
  have hcount : Ψ.Countable := by
    rw [hΨ]; exact (countable_range p).union (countable_range q)
  refine isScatteringFilterBank_of_littlewoodPaley χ Ψ hcount hnotmem ?_
  filter_upwards [hlp] with ξ hξ
  rw [← e.hasSum_iff]
  let f₁ : ℕ → ℝ := fun n ↦ ‖𝓕 (⇑(p n).1) ξ‖ ^ 2
  let f₂ : ℕ → ℝ := fun n ↦ ‖𝓕 (⇑(q n).1) ξ‖ ^ 2
  have hf₁ : Summable f₁ :=
    hξ.summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun _ ↦
      le_add_of_nonneg_right (sq_nonneg _)
  have hf₂ : Summable f₂ :=
    hξ.summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) fun _ ↦
      le_add_of_nonneg_left (sq_nonneg _)
  have hadd : ∑' n : ℕ, f₁ n + ∑' n : ℕ, f₂ n = 1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2 :=
    (hf₁.hasSum.add hf₂.hasSum).unique hξ
  have helim : HasSum (Sum.elim f₁ f₂) (1 - ‖𝓕 (⇑χ.1) ξ‖ ^ 2) := by
    rw [← hadd]; exact hf₁.hasSum.sum hf₂.hasSum
  refine helim.congr_fun fun x ↦ ?_
  have he_val : (e x).1 = Sum.elim p q x := by
    simp [e, Set.equivOfEq_apply, Equiv.ofInjective_apply]
  rw [Function.comp_apply, he_val]
  cases x <;> rfl

end Papers.arxiv_2406_05121
