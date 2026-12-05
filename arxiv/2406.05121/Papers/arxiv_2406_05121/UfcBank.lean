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
import Papers.arxiv_2406_05121.ParsevalFrame
import Papers.arxiv_2406_05121.SmoothWavelets

/-!
# Smooth Uniform-Bandwidth UFC Filter Bank in Dimension 1

Concrete $C_c^\infty$-bandlimited Schwartz construction of a smooth uniform-bandwidth frequency
partition (`ufcFather`, `ufcPosFilter`, `ufcNegFilter`, `ufcBank`) for arbitrary bandwidth step
$s > 0$ in dimension $d = 1$ with flat unit plateaus, witnessing `IsScatteringFilterBank`,
`IsSemiDiscreteParsevalFrame`, and `HasUniformFreqConcentration` with `ufcBound ≤ s` for
`arXiv:2406.05121v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2406_05121.ufcScale`, `Papers.arxiv_2406_05121.ufcFather`,
  `Papers.arxiv_2406_05121.ufcPosFilter`, `Papers.arxiv_2406_05121.ufcNegFilter`,
  `Papers.arxiv_2406_05121.ufcBank`: arithmetic frequency scale sequence and smooth UFC filter
  bank.
* `Papers.arxiv_2406_05121.isScatteringFilterBank_ufc`,
  `Papers.arxiv_2406_05121.isSemiDiscreteParsevalFrame_ufc`: scattering filter-bank and
  Parseval-frame theorems for `(ufcFather s hs, ufcBank s hs)`.
* `Papers.arxiv_2406_05121.ufcBound_ufcBank_le`,
  `Papers.arxiv_2406_05121.hasUniformFreqConcentration_ufcBank`: uniform circumradius bound
  $D_{\Psi_s} \le s$ and `HasUniformFreqConcentration`.

## Source correspondence

* Section 4.1 (`\label{sec: Scattering with UFC filters}`, `ACHA_FuGe25.tex`,
  lines 1547–1550)

## Formalization notes

None in this module.
-/

public section
noncomputable section

namespace Papers.arxiv_2406_05121

open MeasureTheory Complex Set Filter
open scoped Topology Matrix FourierTransform InnerProductSpace ENNReal

/-! ### Uniform-Bandwidth Smooth UFC Filter Bank (`s > 0`) in Dimension `d = 1` -/

/-- Arithmetic frequency scale sequence $r_j = 1 + (j - 1) s$ with step $s > 0$. -/
def ufcScale (s : ℝ) (j : ℕ) : ℝ :=
  1 + ((j : ℝ) - 1) * s

/-- Definitional unfolding of `ufcScale`. -/
theorem ufcScale_def (s : ℝ) (j : ℕ) : ufcScale s j = 1 + ((j : ℝ) - 1) * s := by
  rfl

private def ufcCutoff (s : ℝ) (hs : 0 < s) (k : ℕ) : ℝ → ℝ :=
  bumpSin (1 + (k : ℝ) * s) (1 + (k : ℝ) * s + s / 2) (by positivity) (by linarith)

private def ufcPosProfile (s : ℝ) (hs : 0 < s) (k : ℕ) : ℝ → ℝ :=
  windowCosSin (1 + (k : ℝ) * s) (1 + (k : ℝ) * s + s / 2)
    (1 + ((k : ℝ) + 1) * s) (1 + ((k : ℝ) + 1) * s + s / 2)
    (by positivity) (by linarith) (by linarith) (by linarith)

/-- Smooth low-pass UFC scaling filter $\chi_s \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$ for
bandwidth step $s > 0$, equal to $1$ in frequency on $\|\xi\| \le 1$ and supported in
$\overline{B_{1 + s/2}(0)}$. -/
def ufcFather (s : ℝ) (hs : 0 < s) : FilterFun 1 :=
  smoothRealFreqFilter1D (ufcCutoff s hs 0)
    (contDiff_bumpSin _ _ _ _) (hasCompactSupport_bumpSin _ _ _ _)

/-- Positive-frequency smooth UFC filter $\psi_{s, k}^+ \in L^1(\mathbb{R}) \cap L^2(\mathbb{R})$
for $k \in \mathbb{N}$, supported in $[1 + k s, 1 + (k + 1) s + s / 2]$ with flat unit plateau on
$[1 + k s + s / 2, 1 + (k + 1) s]$. -/
def ufcPosFilter (s : ℝ) (hs : 0 < s) (k : ℕ) : FilterFun 1 :=
  smoothRealFreqFilter1D (ufcPosProfile s hs k)
    (contDiff_windowCosSin _ _ _ _ _ _ _ _) (hasCompactSupport_windowCosSin _ _ _ _ _ _ _ _)

/-- Negative-frequency smooth UFC filter $\psi_{s, k}^- = \psi_{s, k}^+ \circ (-\mathrm{id})$ for
$k \in \mathbb{N}$. -/
def ufcNegFilter (s : ℝ) (hs : 0 < s) (k : ℕ) : FilterFun 1 :=
  reflectFilter (ufcPosFilter s hs k)

/-- High-pass uniform-bandwidth smooth UFC filter bank
$\Psi_s = \{\psi_{s, k}^+ \mid k \in \mathbb{N}\} \cup \{\psi_{s, k}^- \mid k \in \mathbb{N}\}$. -/
def ufcBank (s : ℝ) (hs : 0 < s) : Set (FilterFun 1) :=
  Set.range (ufcPosFilter s hs) ∪ Set.range (ufcNegFilter s hs)

/-- Definitional unfolding of `ufcBank`. -/
theorem ufcBank_def (s : ℝ) (hs : 0 < s) :
    ufcBank s hs = Set.range (ufcPosFilter s hs) ∪ Set.range (ufcNegFilter s hs) := by
  rfl

private lemma fourier_ufcFather_apply (s : ℝ) (hs : 0 < s) (ξ : Eucl 1) :
    𝓕 (⇑(ufcFather s hs).1) ξ = ((ufcCutoff s hs 0 (ξ 0) : ℝ) : ℂ) :=
  fourier_smoothRealFreqFilter1D _ _ _ ξ

private lemma fourier_ufcPosFilter_apply (s : ℝ) (hs : 0 < s) (k : ℕ) (ξ : Eucl 1) :
    𝓕 (⇑(ufcPosFilter s hs k).1) ξ = ((ufcPosProfile s hs k (ξ 0) : ℝ) : ℂ) :=
  fourier_smoothRealFreqFilter1D _ _ _ ξ

/-- The Fourier transform of `ufcFather s hs` equals $1$ on $\|\xi\| \le 1$. -/
theorem fourier_ufcFather_eq_one (s : ℝ) (hs : 0 < s) {ξ : Eucl 1} (hξ : ‖ξ‖ ≤ 1) :
    𝓕 (⇑(ufcFather s hs).1) ξ = 1 := by
  rw [fourier_ufcFather_apply, ufcCutoff]
  have hle : |ξ 0| ≤ 1 + ((0 : ℕ) : ℝ) * s := by simpa [norm_eucl1_eq] using hξ
  rw [bumpSin_eq_one _ _ _ _ hle, Complex.ofReal_one]

/-- The Fourier transform of `ufcFather s hs` is bounded in modulus by $1$ everywhere. -/
theorem norm_fourier_ufcFather_le_one (s : ℝ) (hs : 0 < s) (ξ : Eucl 1) :
    ‖𝓕 (⇑(ufcFather s hs).1) ξ‖ ≤ 1 := by
  rw [fourier_ufcFather_apply, ufcCutoff, Complex.norm_real,
    Real.norm_of_nonneg (bumpSin_nonneg _ _ _ _ _)]
  exact bumpSin_le_one _ _ _ _ _

/-- The frequency topological support of `ufcFather s hs` is contained in
$\overline{B_{1 + s/2}(0)}$. -/
theorem tsupport_fourier_ufcFather_subset (s : ℝ) (hs : 0 < s) :
    tsupport (𝓕 (⇑(ufcFather s hs).1)) ⊆ Metric.closedBall 0 (1 + s / 2) := by
  refine closure_minimal (fun ξ hξ ↦ ?_) Metric.isClosed_closedBall
  rw [Function.mem_support, fourier_ufcFather_apply] at hξ
  rw [Metric.mem_closedBall, dist_zero_right, norm_eucl1_eq]
  by_contra hlt
  have hge : 1 + ((0 : ℕ) : ℝ) * s + s / 2 ≤ |ξ 0| := by simpa using le_of_not_ge hlt
  exact hξ (by rw [ufcCutoff, bumpSin_eq_zero _ _ _ _ hge, Complex.ofReal_zero])

/-- Flat-plateau property for `ufcPosFilter s hs k` on $[1 + k s + s/2, 1 + (k + 1) s]$. -/
theorem fourier_ufcPosFilter_eq_one (s : ℝ) (hs : 0 < s) (k : ℕ) {ξ : Eucl 1}
    (hlo : 1 + (k : ℝ) * s + s / 2 ≤ ξ 0) (hhi : ξ 0 ≤ 1 + ((k : ℝ) + 1) * s) :
    𝓕 (⇑(ufcPosFilter s hs k).1) ξ = 1 := by
  rw [fourier_ufcPosFilter_apply, ufcPosProfile,
    windowCosSin_eq_one _ _ _ _ _ _ _ _ hlo hhi, Complex.ofReal_one]

/-- Frequency support enclosure for `ufcPosFilter s hs k`. -/
theorem tsupport_fourier_ufcPosFilter_subset (s : ℝ) (hs : 0 < s) (k : ℕ) :
    tsupport (𝓕 (⇑(ufcPosFilter s hs k).1)) ⊆
      {ξ : Eucl 1 | 1 + (k : ℝ) * s ≤ ξ 0 ∧ ξ 0 ≤ 1 + ((k : ℝ) + 1) * s + s / 2} := by
  have hcont : Continuous fun ξ : Eucl 1 ↦ ξ 0 := PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0
  refine closure_minimal (fun ξ hξ ↦ ?_)
    ((isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const))
  rw [Function.mem_support, fourier_ufcPosFilter_apply] at hξ
  have hmem : ξ 0 ∈ tsupport (ufcPosProfile s hs k) :=
    subset_tsupport _ (Function.mem_support.mpr fun h0 ↦ hξ (by simp [h0]))
  exact tsupport_windowCosSin_subset _ _ _ _ _ _ _ _ hmem

/-- Flat-plateau property for `ufcNegFilter s hs k` on $[-(1 + (k + 1) s), -(1 + k s + s/2)]$. -/
theorem fourier_ufcNegFilter_eq_one (s : ℝ) (hs : 0 < s) (k : ℕ) {ξ : Eucl 1}
    (hlo : -(1 + ((k : ℝ) + 1) * s) ≤ ξ 0) (hhi : ξ 0 ≤ -(1 + (k : ℝ) * s + s / 2)) :
    𝓕 (⇑(ufcNegFilter s hs k).1) ξ = 1 := by
  rw [ufcNegFilter, fourier_reflectFilter]
  exact fourier_ufcPosFilter_eq_one s hs k (by change _ ≤ -ξ 0; linarith)
    (by change -ξ 0 ≤ _; linarith)

/-- Frequency support enclosure for `ufcNegFilter s hs k`. -/
theorem tsupport_fourier_ufcNegFilter_subset (s : ℝ) (hs : 0 < s) (k : ℕ) :
    tsupport (𝓕 (⇑(ufcNegFilter s hs k).1)) ⊆
      {ξ : Eucl 1 | -(1 + ((k : ℝ) + 1) * s + s / 2) ≤ ξ 0 ∧ ξ 0 ≤ -(1 + (k : ℝ) * s)} := by
  intro ξ hξ
  rw [ufcNegFilter, tsupport_fourier_reflectFilter] at hξ
  rcases tsupport_fourier_ufcPosFilter_subset s hs k hξ with ⟨hlo, hhi⟩
  change 1 + (k : ℝ) * s ≤ -ξ 0 at hlo
  change -ξ 0 ≤ 1 + ((k : ℝ) + 1) * s + s / 2 at hhi
  exact ⟨by linarith, by linarith⟩

private lemma injective_ufc_elim (s : ℝ) (hs : 0 < s) :
    Function.Injective (Sum.elim (ufcPosFilter s hs) (ufcNegFilter s hs)) := by
  have hpos_inj : Function.Injective (ufcPosFilter s hs) := by
    intro k₁ k₂ heq
    by_contra hne
    let ξ := eucl1CLE.symm (1 + (k₁ : ℝ) * s + (3 / 4 : ℝ) * s)
    have hf := congr_fun (congr_arg (fun ψ : FilterFun 1 ↦ 𝓕 (⇑ψ.1)) heq) ξ
    have h1 : 𝓕 (⇑(ufcPosFilter s hs k₁).1) ξ = 1 :=
      fourier_ufcPosFilter_eq_one s hs k₁ (by simp only [ξ, eucl1CLE_symm_apply]; linarith)
        (by simp only [ξ, eucl1CLE_symm_apply]; linarith)
    have h0 : 𝓕 (⇑(ufcPosFilter s hs k₂).1) ξ = 0 := by
      rw [fourier_ufcPosFilter_apply, ufcPosProfile]
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ξ 0 ≤ 1 + (k₂ : ℝ) * s := by
          have hk : (k₁ : ℝ) + 1 ≤ (k₂ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
          simp only [ξ, eucl1CLE_symm_apply]; nlinarith
        rw [windowCosSin_eq_zero_of_le _ _ _ _ _ _ _ _ hle, Complex.ofReal_zero]
      · have hge : 1 + ((k₂ : ℝ) + 1) * s + s / 2 ≤ ξ 0 := by
          have hk : (k₂ : ℝ) + 1 ≤ (k₁ : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
          simp only [ξ, eucl1CLE_symm_apply]; nlinarith
        rw [windowCosSin_eq_zero_of_ge _ _ _ _ _ _ _ _ hge, Complex.ofReal_zero]
    rw [h1, h0] at hf
    exact one_ne_zero hf
  have hdisj : ∀ {k₁ k₂ : ℕ}, ufcPosFilter s hs k₁ ≠ ufcNegFilter s hs k₂ := by
    intro k₁ k₂ heq
    let ξ := eucl1CLE.symm (1 + (k₁ : ℝ) * s + (3 / 4 : ℝ) * s)
    have hf := congr_fun (congr_arg (fun ψ : FilterFun 1 ↦ 𝓕 (⇑ψ.1)) heq) ξ
    have h1 : 𝓕 (⇑(ufcPosFilter s hs k₁).1) ξ = 1 :=
      fourier_ufcPosFilter_eq_one s hs k₁ (by simp only [ξ, eucl1CLE_symm_apply]; linarith)
        (by simp only [ξ, eucl1CLE_symm_apply]; linarith)
    have h0 : 𝓕 (⇑(ufcNegFilter s hs k₂).1) ξ = 0 := by
      rw [ufcNegFilter, fourier_reflectFilter, fourier_ufcPosFilter_apply, ufcPosProfile,
        windowCosSin_eq_zero_of_le _ _ _ _ _ _ _ _
          (by simp only [ξ, PiLp.neg_apply, eucl1CLE_symm_apply]; nlinarith),
        Complex.ofReal_zero]
    rw [h1, h0] at hf
    exact one_ne_zero hf
  rintro (k₁ | k₁) (k₂ | k₂) heq
  · exact congr_arg Sum.inl (hpos_inj heq)
  · exact absurd heq hdisj
  · exact absurd heq.symm hdisj
  · congr 1
    apply hpos_inj; apply filterFun_ext_of_fourier_eq; ext ξ
    have hf := congr_fun (congr_arg (fun ψ : FilterFun 1 ↦ 𝓕 (⇑ψ.1)) heq) (-ξ)
    simpa [ufcNegFilter, fourier_reflectFilter] using hf

/-- `(ufcFather s hs, ufcBank s hs)` forms a scattering filter bank (`IsScatteringFilterBank`). -/
theorem isScatteringFilterBank_ufc (s : ℝ) (hs : 0 < s) :
    IsScatteringFilterBank (ufcFather s hs) (ufcBank s hs) := by
  have hnotmem : ufcFather s hs ∉ ufcBank s hs := by
    rw [ufcBank_def]
    rintro (⟨k, heq⟩ | ⟨k, heq⟩)
    · have hf := congr_fun (congr_arg (fun ψ : FilterFun 1 ↦ 𝓕 (⇑ψ.1)) heq) 0
      rw [fourier_ufcFather_eq_one s hs (by simp), fourier_ufcPosFilter_apply, ufcPosProfile,
        windowCosSin_eq_zero_of_le _ _ _ _ _ _ _ _ (by change (0 : ℝ) ≤ _; positivity),
        Complex.ofReal_zero] at hf
      exact zero_ne_one hf
    · have hf := congr_fun (congr_arg (fun ψ : FilterFun 1 ↦ 𝓕 (⇑ψ.1)) heq) 0
      rw [fourier_ufcFather_eq_one s hs (by simp), ufcNegFilter, fourier_reflectFilter, neg_zero,
        fourier_ufcPosFilter_apply, ufcPosProfile,
        windowCosSin_eq_zero_of_le _ _ _ _ _ _ _ _ (by change (0 : ℝ) ≤ _; positivity),
        Complex.ofReal_zero] at hf
      exact zero_ne_one hf
  refine isScatteringFilterBank_range_union (ufcFather s hs) (ufcPosFilter s hs)
    (ufcNegFilter s hs) (ufcBank s hs) rfl (injective_ufc_elim s hs) hnotmem
    (Eventually.of_forall fun ξ ↦ ?_)
  have htele := hasSum_telescoping_profiles (ufcCutoff s hs) (ufcPosProfile s hs)
    (fun k t ↦ bumpSin_neg _ _ _ _ t)
    (bumpSin_eq_one _ _ _ _ (by simp))
    (fun t ↦ by
      rcases exists_nat_ge (|t| / s) with ⟨N, hN⟩
      refine ⟨N, fun n hn ↦ bumpSin_eq_one _ _ _ _ ?_⟩
      have hmul : |t| ≤ (n : ℝ) * s := (div_le_iff₀ hs).mp (hN.trans (Nat.cast_le.mpr hn))
      linarith)
    (fun k {t} ht ↦ windowCosSin_eq_zero_of_le _ _ _ _ _ _ _ _
      (by nlinarith [show (0 : ℝ) ≤ (k : ℝ) * s by positivity]))
    (fun k {t} ht ↦ by
      dsimp only [ufcPosProfile, ufcCutoff]
      rw [windowCosSin_sq_of_pos _ _ _ _ _ _ _ _ ht]
      push_cast; rfl)
    (ξ 0)
  have hrhs : 1 - ufcCutoff s hs 0 (ξ 0) ^ 2 = 1 - ‖𝓕 (⇑(ufcFather s hs).1) ξ‖ ^ 2 := by
    rw [fourier_ufcFather_apply, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hrhs] at htele
  refine htele.congr_fun fun k ↦ ?_
  rw [ufcNegFilter, fourier_reflectFilter, fourier_ufcPosFilter_apply, fourier_ufcPosFilter_apply,
    Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  rfl

/-- Semi-discrete Parseval-frame theorem for `insert (ufcFather s hs) (ufcBank s hs)`. -/
theorem isSemiDiscreteParsevalFrame_ufc (s : ℝ) (hs : 0 < s) :
    IsSemiDiscreteParsevalFrame (insert (ufcFather s hs) (ufcBank s hs)) := by
  let _ := isScatteringFilterBank_ufc s hs
  exact isSemiDiscreteParsevalFrame_insert _ _

private lemma freqRadius_mem_ufcBank_le (s : ℝ) (hs : 0 < s) {ψ : FilterFun 1}
    (hψ : ψ ∈ ufcBank s hs) : freqRadius ψ ≤ s := by
  rw [ufcBank_def] at hψ
  rcases hψ with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · refine freqRadius_le_of_tsupport_subset_closedBall _
      (eucl1CLE.symm (1 + ((k : ℝ) + 1) * s)) hs.le fun ξ hξ ↦ ?_
    rcases tsupport_fourier_ufcPosFilter_subset s hs k hξ with ⟨hlo, hhi⟩
    rw [Metric.mem_closedBall, dist_eq_norm, norm_eucl1_eq]
    simp only [PiLp.sub_apply, eucl1CLE_symm_apply]
    rw [abs_le]; constructor <;> linarith
  · refine freqRadius_le_of_tsupport_subset_closedBall _
      (eucl1CLE.symm (-(1 + ((k : ℝ) + 1) * s))) hs.le fun ξ hξ ↦ ?_
    rcases tsupport_fourier_ufcNegFilter_subset s hs k hξ with ⟨hlo, hhi⟩
    rw [Metric.mem_closedBall, dist_eq_norm, norm_eucl1_eq]
    simp only [PiLp.sub_apply, eucl1CLE_symm_apply]
    rw [abs_le]; constructor <;> linarith

/-- Uniform frequency radius bound $D_{\Psi_s} = \sup_{\psi \in \Psi_s} d_\psi \le s$. -/
theorem ufcBound_ufcBank_le (s : ℝ) (hs : 0 < s) :
    ufcBound (ufcBank s hs) ≤ s := by
  rw [ufcBound_def]
  have hne : (freqRadius '' ufcBank s hs).Nonempty :=
    ⟨freqRadius (ufcPosFilter s hs 0), ufcPosFilter s hs 0, Or.inl ⟨0, rfl⟩, rfl⟩
  refine csSup_le hne ?_
  rintro _ ⟨ψ, hψ, rfl⟩
  exact freqRadius_mem_ufcBank_le s hs hψ

/-- `ufcBank s hs` satisfies uniform frequency concentration (`HasUniformFreqConcentration`) with
$\kappa = 2$, arithmetic scale sequence `ufcScale s`, $\gamma = 1 / (1 + 2 s)$, and $\rho = 0$. -/
theorem hasUniformFreqConcentration_ufcBank (s : ℝ) (hs : 0 < s) :
    HasUniformFreqConcentration (ufcBank s hs) 2 (ufcScale s) (1 / (1 + 2 * s)) 0 := by
  rw [hasUniformFreqConcentration_def]
  refine ⟨?_, ⟨s, ?_⟩⟩
  · have hr_pos : ∀ j ≥ 1, 0 < ufcScale s j := fun j hj ↦ by
      rw [ufcScale_def]
      have hj' : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj
      nlinarith
    have hr_mono : StrictMonoOn (ufcScale s) (Ici 1) := fun i _ j _ hij ↦ by
      rw [ufcScale_def, ufcScale_def]
      have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
      nlinarith
    have hγ_eq : 1 / (1 + 2 * s) =
        sInf ((fun j : ℕ ↦ ufcScale s j / ufcScale s (j + 2)) '' Ici 1) := by
      symm; apply IsLeast.csInf_eq
      refine ⟨⟨1, mem_Ici.mpr le_rfl, ?_⟩, ?_⟩
      · dsimp only
        rw [ufcScale_def, ufcScale_def]
        push_cast; ring
      · rintro _ ⟨j, hj, rfl⟩
        rw [mem_Ici] at hj
        have hj' : 0 ≤ ((j : ℝ) - 1) * s :=
          mul_nonneg (sub_nonneg.mpr (Nat.one_le_cast.mpr hj)) hs.le
        have hden : 0 < 1 + ((j : ℝ) - 1) * s + 2 * s := by linarith
        have heq : ufcScale s (j + 2) = 1 + ((j : ℝ) - 1) * s + 2 * s := by
          rw [ufcScale_def]; push_cast; ring
        dsimp only
        rw [ufcScale_def, heq, div_le_div_iff₀ (by positivity) hden]
        nlinarith
    refine isConeAnnulusLocalized_of_pos_neg_range (ufcPosFilter s hs) (ufcBank s hs) (ufcScale s)
      (1 / (1 + 2 * s)) rfl (injective_ufc_elim s hs) hr_pos hr_mono hγ_eq (by positivity)
      fun k ξ hξ ↦ ?_
    rcases tsupport_fourier_ufcPosFilter_subset s hs k hξ with ⟨hlo, hhi⟩
    refine ⟨?_, ?_⟩
    · rw [ufcScale_def]; push_cast; linarith
    · rw [ufcScale_def]; push_cast; linarith
  · rintro _ ⟨ψ, hψ, rfl⟩
    exact freqRadius_mem_ufcBank_le s hs hψ

end Papers.arxiv_2406_05121
