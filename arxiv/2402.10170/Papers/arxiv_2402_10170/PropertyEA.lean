module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvis Aponte, Lourival Lima, José Sanabria,
   "The property $(E_A)$ and local spectral theory", arXiv:2402.10170 (v1),
   https://arxiv.org/abs/2402.10170v1. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10170.SVEP

import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Property $(E_A)$, Equivalent Characterizations, Sufficient Conditions, and Contrapositives

This module formalizes under standard Lean axioms the spectral difference sets, properties
$(E_A)$, $(gE_A)$, and $(bz)$, their spectral characterizations, sufficient conditions via
connectedness and non-accumulation, the repaired B-Fredholm spectral decomposition, and the seven
contrapositive conclusions of `arXiv:2402.10170v1`.

## Main declarations

- `deltaUF`, `capDeltaUF`, `deltaUBF`, `capDeltaUBF`, `capDeltaUW`, `piA00`,
  `sigmaDiffUpperSemiFredholm`, `upperSemiFredholmResolvent`
- `HasPropertyEA`, `HasPropertyGEA`, `HasPropertyBZ`
- `hasPropertyEA_of_forall_mem_deltaUF_hasSVEPAt`, `HasSVEP.hasPropertyEA`,
  `hasPropertyEA_of_interior_approximatePointSpectrum_eq_empty`,
  `hasPropertyEA_of_approximatePointSpectrum_eq_frontier_spectrum`
- `hasPropertyEA_iff_upperSemiFredholmSpectrum_eq_upperSemiWeylSpectrum`,
  `hasPropertyGEA_iff_upperSemiBFredholmSpectrum_eq_upperSemiBWeylSpectrum`,
  `not_hasPropertyEA_iff_exists_isUpperSemiFredholm_and_pos_extendedIndex`,
  `hasPropertyEA_dualOp_iff`,
- `upperSemiFredholmSpectrum_eq_upperSemiWeylSpectrum_iff_bFredholm_eq_bWeyl`,
  `hasPropertyEA_iff_hasPropertyGEA`
- `hasPropertyBZ_iff_upperSemiFredholmSpectrum_eq_upperSemiBrowderSpectrum`,
  `HasPropertyBZ.hasPropertyEA`, `hasPropertyBZ_iff_interior_deltaUF_eq_empty`
- `hasPropertyBZ_of_isConnected_upperSemiFredholmResolvent`,
  `hasPropertyEA_of_isConnected_upperSemiFredholmResolvent`,
  `hasPropertyEA_of_derivedSet_approximatePointSpectrum_subset`,
  `nonempty_derivedSet_spectrum_of_not_hasPropertyEA_or_dualOp`
- `upperSemiFredholmSpectrum_eq_bFredholm_union_derivedSet_union_isolated_nullity_top`,
  `upperSemiFredholmSpectrum_eq_bWeyl_union_derived_union_iso_of_hasPropertyEA`,
  `upperSemiWeylSpectrum_eq_bFredholm_union_derivedSet_of_hasPropertyEA`,
  `upperSemiWeylSpectrum_eq_bFredholm_union_derivedSet_of_derivedSet_subset`,
  `hasPropertyBZ_of_approximatePointSpectrum_eq_upperSemiFredholmSpectrum`,
  `hasPropertyEA_of_approximatePointSpectrum_eq_upperSemiFredholmSpectrum`
- Contrapositive consequences of `¬ HasPropertyEA T` (e.g.
  `upperSemiFredholmSpectrum_ne_upperSemiWeylSpectrum_of_not_hasPropertyEA`)

## Source correspondence

- `main.tex`, Section 3 (lines 298--426): spectral differences
  $\delta_{uf}(T)$, $\Delta_{uf}(T)$, $\delta_{ubf}(T)$, $\Delta_{ubf}(T)$, $\Delta_{uw}(T)$,
  $\mathcal{P}_{00}^a(T)$, literal $\rho_{uf}(T)$ formula, Definition of $(E_A)$ and $(gE_A)$,
  line 346 SVEP sufficiency, Theorem 3.5, Corollary 3.7, Lemma 3.8, and Theorem 3.9.
- `main.tex`, Section 4 (lines 440--527): property $(bz)$,
  Theorem 4.1, Corollary 4.2, Theorem 4.4, line 477 remark, Corollary 4.5
  (i)--(iv), Theorem 4.7, Corollary 4.8, Theorem 4.9, and Corollary 4.10.
- `main.tex`, Section 5 (lines 535--554): positive-index witness
  characterization and conclusions (i)--(vii).

## Formalization Notes

1. `main.tex` line 316 defines $\rho_{uf}(T) := \mathfrak{S}(T) \setminus \mathfrak{S}_{uf}(T)$
   (formalized here as `sigmaDiffUpperSemiFredholm T`), whereas the connectedness proof in Section 4
   (Theorem 4.1, lines 448--449) requires the upper semi-Fredholm resolvent
   $\mathbb{C} \setminus \mathfrak{S}_{uf}(T)$ (`upperSemiFredholmResolvent T`). For the unilateral
   left shift, $\mathfrak{S}(L) \setminus \mathfrak{S}_{uf}(L) = \mathbb{D}(0, 1)$ is connected yet
   $L$ fails $(E_A)$ and $(bz)$.
2. Theorem 4.7 (lines 504--510) and Corollary 4.8 (lines 511--513) assert $\mathfrak{S}_{uf}(T) =
   \mathfrak{S}_{ubf}(T) \cup \mathrm{Acc}(\mathfrak{S}_{uf}(T))$, omitting isolated points of
   $\mathfrak{S}_{uf}(T)$ where $\alpha(\mu I - T) = \infty$ (the proof applies Aiena's
   Theorem 3.55 to $\mathfrak{S}_{uw}(T)$ rather than $\mathfrak{S}_{uf}(T)$, missing the
   infinite-nullity difference). The unconditional decomposition and repaired statements under
   finite nullity on $\mathrm{iso}(\mathfrak{S}_{uf}(T))$ are proved here.
-/

@[expose] public noncomputable section

open Filter Function Module Set Submodule Topology

namespace Papers.arxiv_2402_10170

/-! ### 1. Spectral Differences and Properties $(E_A)$, $(gE_A)$ -/

section SpectralDifferences

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]

/-- The spectral difference $\delta_{uf}(T) = \mathfrak{S}_a(T) \setminus \mathfrak{S}_{uf}(T)$. -/
def deltaUF (T : X →L[ℂ] X) : Set ℂ :=
  T.approximatePointSpectrum \ T.upperSemiFredholmSpectrum ℂ
/-- Definitional expansion of `deltaUF`. -/
theorem deltaUF_def (T : X →L[ℂ] X) :
    deltaUF T = T.approximatePointSpectrum \ T.upperSemiFredholmSpectrum ℂ := rfl
/-- Membership characterization of `deltaUF`. -/
@[simp, grind =] theorem mem_deltaUF_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ deltaUF T ↔
      μ ∈ T.approximatePointSpectrum ∧ μ ∉ T.upperSemiFredholmSpectrum ℂ := Iff.rfl

/-- The spectral difference $\Delta_{uf}(T) = \mathfrak{S}_a(T) \setminus \mathfrak{S}_{uw}(T)$. -/
def capDeltaUF (T : X →L[ℂ] X) : Set ℂ :=
  T.approximatePointSpectrum \ T.upperSemiWeylSpectrum ℂ
/-- Definitional expansion of `capDeltaUF`. -/
theorem capDeltaUF_def (T : X →L[ℂ] X) :
    capDeltaUF T = T.approximatePointSpectrum \ T.upperSemiWeylSpectrum ℂ := rfl
/-- Membership characterization of `capDeltaUF`. -/
@[simp, grind =] theorem mem_capDeltaUF_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ capDeltaUF T ↔ μ ∈ T.approximatePointSpectrum ∧ μ ∉ T.upperSemiWeylSpectrum ℂ := Iff.rfl

/-- The spectral difference $\delta_{ubf}(T) = \mathfrak{S}_a(T) \setminus
\mathfrak{S}_{ubf}(T)$. -/
def deltaUBF (T : X →L[ℂ] X) : Set ℂ :=
  T.approximatePointSpectrum \ upperSemiBFredholmSpectrum T
/-- Definitional expansion of `deltaUBF`. -/
theorem deltaUBF_def (T : X →L[ℂ] X) :
    deltaUBF T = T.approximatePointSpectrum \ upperSemiBFredholmSpectrum T := rfl
/-- Membership characterization of `deltaUBF`. -/
@[simp, grind =] theorem mem_deltaUBF_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ deltaUBF T ↔ μ ∈ T.approximatePointSpectrum ∧ μ ∉ upperSemiBFredholmSpectrum T := Iff.rfl

/-- The spectral difference $\Delta_{ubf}(T) = \mathfrak{S}_a(T) \setminus
\mathfrak{S}_{ubw}(T)$. -/
def capDeltaUBF (T : X →L[ℂ] X) : Set ℂ :=
  T.approximatePointSpectrum \ upperSemiBWeylSpectrum T
/-- Definitional expansion of `capDeltaUBF`. -/
theorem capDeltaUBF_def (T : X →L[ℂ] X) :
    capDeltaUBF T = T.approximatePointSpectrum \ upperSemiBWeylSpectrum T := rfl
/-- Membership characterization of `capDeltaUBF`. -/
@[simp, grind =] theorem mem_capDeltaUBF_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ capDeltaUBF T ↔ μ ∈ T.approximatePointSpectrum ∧ μ ∉ upperSemiBWeylSpectrum T := Iff.rfl

/-- The spectral difference $\Delta_{uw}(T) = \mathfrak{S}(T) \setminus \mathfrak{S}_{uw}(T)$. -/
def capDeltaUW (T : X →L[ℂ] X) : Set ℂ :=
  spectrum ℂ T \ T.upperSemiWeylSpectrum ℂ
/-- Definitional expansion of `capDeltaUW`. -/
theorem capDeltaUW_def (T : X →L[ℂ] X) :
    capDeltaUW T = spectrum ℂ T \ T.upperSemiWeylSpectrum ℂ := rfl
/-- Membership characterization of `capDeltaUW`. -/
@[simp, grind =] theorem mem_capDeltaUW_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ capDeltaUW T ↔ μ ∈ spectrum ℂ T ∧ μ ∉ T.upperSemiWeylSpectrum ℂ := Iff.rfl

/-- The spectral difference $\mathcal{P}_{00}^a(T) = \mathfrak{S}_a(T) \setminus
\mathfrak{S}_{ub}(T)$. -/
def piA00 (T : X →L[ℂ] X) : Set ℂ :=
  T.approximatePointSpectrum \ upperSemiBrowderSpectrum T
/-- Definitional expansion of `piA00`. -/
theorem piA00_def (T : X →L[ℂ] X) :
    piA00 T = T.approximatePointSpectrum \ upperSemiBrowderSpectrum T := rfl
/-- Membership characterization of `piA00`. -/
@[simp, grind =] theorem mem_piA00_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ piA00 T ↔ μ ∈ T.approximatePointSpectrum ∧ μ ∉ upperSemiBrowderSpectrum T := Iff.rfl

/-- The spectral difference $\mathfrak{S}(T) \setminus \mathfrak{S}_{uf}(T)$. -/
def sigmaDiffUpperSemiFredholm (T : X →L[ℂ] X) : Set ℂ :=
  spectrum ℂ T \ T.upperSemiFredholmSpectrum ℂ
/-- Definitional expansion of `sigmaDiffUpperSemiFredholm`. -/
theorem sigmaDiffUpperSemiFredholm_def (T : X →L[ℂ] X) :
    sigmaDiffUpperSemiFredholm T = spectrum ℂ T \ T.upperSemiFredholmSpectrum ℂ := rfl
/-- Membership characterization of `sigmaDiffUpperSemiFredholm`. -/
@[simp, grind =] theorem mem_sigmaDiffUpperSemiFredholm_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ sigmaDiffUpperSemiFredholm T ↔
      μ ∈ spectrum ℂ T ∧ μ ∉ T.upperSemiFredholmSpectrum ℂ := Iff.rfl

/-- The upper semi-Fredholm resolvent set $\mathbb{C} \setminus \mathfrak{S}_{uf}(T)$. -/
def upperSemiFredholmResolvent (T : X →L[ℂ] X) : Set ℂ :=
  (T.upperSemiFredholmSpectrum ℂ)ᶜ
/-- Definitional expansion of `upperSemiFredholmResolvent`. -/
theorem upperSemiFredholmResolvent_def (T : X →L[ℂ] X) :
    upperSemiFredholmResolvent T = (T.upperSemiFredholmSpectrum ℂ)ᶜ := rfl
/-- Membership characterization of `upperSemiFredholmResolvent`. -/
@[simp, grind =] theorem mem_upperSemiFredholmResolvent_iff {T : X →L[ℂ] X} {μ : ℂ} :
    μ ∈ upperSemiFredholmResolvent T ↔ μ ∉ T.upperSemiFredholmSpectrum ℂ := Iff.rfl

/-- Inclusion $\Delta_{uf}(T) \subseteq \delta_{uf}(T)$. -/
theorem capDeltaUF_subset_deltaUF (T : X →L[ℂ] X) : capDeltaUF T ⊆ deltaUF T :=
  fun _ ⟨ha, huw⟩ ↦
    ⟨ha, fun huf ↦ huw (T.upperSemiFredholmSpectrum_subset_upperSemiWeylSpectrum huf)⟩

/-- Inclusion $\Delta_{ubf}(T) \subseteq \delta_{ubf}(T)$. -/
theorem capDeltaUBF_subset_deltaUBF (T : X →L[ℂ] X) : capDeltaUBF T ⊆ deltaUBF T :=
  fun _ ⟨ha, hubw⟩ ↦
    ⟨ha, fun hubf ↦ hubw (upperSemiBFredholmSpectrum_subset_upperSemiBWeylSpectrum T hubf)⟩

/-- Property $(E_A)$ for $T \in \mathcal{L}(X)$: $\delta_{uf}(T) = \Delta_{uf}(T)$. -/
def HasPropertyEA (T : X →L[ℂ] X) : Prop := deltaUF T = capDeltaUF T
/-- Definitional expansion of `HasPropertyEA`. -/
theorem hasPropertyEA_def (T : X →L[ℂ] X) :
    HasPropertyEA T = (deltaUF T = capDeltaUF T) := rfl
/-- Equivalence characterization of `HasPropertyEA`. -/
@[simp, grind =] theorem hasPropertyEA_iff (T : X →L[ℂ] X) :
    HasPropertyEA T ↔ deltaUF T = capDeltaUF T := Iff.rfl

/-- Generalized property $(E_A)$, denoted $(gE_A)$, for $T \in \mathcal{L}(X)$:
$\delta_{ubf}(T) = \Delta_{ubf}(T)$. -/
def HasPropertyGEA (T : X →L[ℂ] X) : Prop := deltaUBF T = capDeltaUBF T
/-- Definitional expansion of `HasPropertyGEA`. -/
theorem hasPropertyGEA_def (T : X →L[ℂ] X) :
    HasPropertyGEA T = (deltaUBF T = capDeltaUBF T) := rfl
/-- Equivalence characterization of `HasPropertyGEA`. -/
@[simp, grind =] theorem hasPropertyGEA_iff (T : X →L[ℂ] X) :
    HasPropertyGEA T ↔ deltaUBF T = capDeltaUBF T := Iff.rfl

/-- Property $(bz)$ for $T \in \mathcal{L}(X)$: $\delta_{uf}(T) = \mathcal{P}_{00}^a(T)$. -/
def HasPropertyBZ (T : X →L[ℂ] X) : Prop := deltaUF T = piA00 T
/-- Definitional expansion of `HasPropertyBZ`. -/
theorem hasPropertyBZ_def (T : X →L[ℂ] X) :
    HasPropertyBZ T = (deltaUF T = piA00 T) := rfl
/-- Equivalence characterization of `HasPropertyBZ`. -/
@[simp, grind =] theorem hasPropertyBZ_iff (T : X →L[ℂ] X) :
    HasPropertyBZ T ↔ deltaUF T = piA00 T := Iff.rfl

/-- On a complex Banach space, if $T$ has SVEP at every $\mu \in \delta_{uf}(T)$, then $T$ has
property $(E_A)$. -/
theorem hasPropertyEA_of_forall_mem_deltaUF_hasSVEPAt [CompleteSpace X] {T : X →L[ℂ] X}
    (hsvep : ∀ μ ∈ deltaUF T, HasSVEPAt T μ) : HasPropertyEA T := by
  refine Subset.antisymm (fun μ hμ ↦ ?_) (capDeltaUF_subset_deltaUF T)
  have huf : (μ • (1 : X →L[ℂ] X) - T).IsUpperSemiFredholm := by
    have hmem := hμ.2
    rwa [mem_upperSemiFredholmSpectrum_iff_smul_one_sub, not_not] at hmem
  have hasc : Module.End.HasFiniteAscent
      ((μ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) :=
    (hasSVEPAt_iff_hasFiniteAscent_of_isUpperSemiFredholm huf).mp (hsvep μ hμ)
  have hle : (μ • (1 : X →L[ℂ] X) - T).nullity ≤ (μ • (1 : X →L[ℂ] X) - T).deficiency :=
    LinearMap.nullity_le_deficiency_of_hasFiniteAscent hasc
  refine ⟨hμ.1, fun huw ↦ ?_⟩
  rw [mem_upperSemiWeylSpectrum_iff_smul_one_sub] at huw
  exact huw ((ContinuousLinearMap.isUpperSemiWeyl_iff_nullity_le_deficiency _).mpr ⟨huf, hle⟩)

/-- If $T$ has global SVEP on a complex Banach space, then $T$ has property $(E_A)$. -/
theorem HasSVEP.hasPropertyEA [CompleteSpace X] {T : X →L[ℂ] X} (hsvep : HasSVEP T) :
    HasPropertyEA T :=
  hasPropertyEA_of_forall_mem_deltaUF_hasSVEPAt fun μ _ ↦ hsvep μ

/-- If $\mathrm{int}(\mathfrak{S}_a(T)) = \emptyset$ on a complex Banach space, then $T$ has
property $(E_A)$. -/
theorem hasPropertyEA_of_interior_approximatePointSpectrum_eq_empty [CompleteSpace X]
    {T : X →L[ℂ] X} (hint : interior T.approximatePointSpectrum = ∅) : HasPropertyEA T :=
  (hasSVEP_of_interior_approximatePointSpectrum_eq_empty hint).hasPropertyEA

/-- If $\mathfrak{S}_a(T) = \partial(\mathfrak{S}(T))$ on a complex Banach space, then $T$ has
property $(E_A)$. -/
theorem hasPropertyEA_of_approximatePointSpectrum_eq_frontier_spectrum [CompleteSpace X]
    {T : X →L[ℂ] X} (heq : T.approximatePointSpectrum = frontier (spectrum ℂ T)) :
    HasPropertyEA T :=
  (hasSVEP_of_approximatePointSpectrum_eq_frontier_spectrum heq).hasPropertyEA

end SpectralDifferences

/-! ### 2. Spectral Characterizations of $(E_A)$, $(gE_A)$, and Duality -/

section Characterizations

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- $T \in \mathcal{L}(X)$ has property $(E_A)$ if and only if
$\mathfrak{S}_{uf}(T) = \mathfrak{S}_{uw}(T)$. -/
theorem hasPropertyEA_iff_upperSemiFredholmSpectrum_eq_upperSemiWeylSpectrum (T : X →L[ℂ] X) :
    HasPropertyEA T ↔ T.upperSemiFredholmSpectrum ℂ = T.upperSemiWeylSpectrum ℂ := by
  refine ⟨fun h ↦ Subset.antisymm (T.upperSemiFredholmSpectrum_subset_upperSemiWeylSpectrum) ?_,
    fun h ↦ ?_⟩
  · intro μ hμ
    by_contra hnot_uf
    by_cases ha : μ ∈ T.approximatePointSpectrum
    · have hmem : μ ∈ deltaUF T := ⟨ha, hnot_uf⟩
      rw [h, mem_capDeltaUF_iff] at hmem
      exact hmem.2 hμ
    · exact ha (upperSemiWeylSpectrum_subset_approximatePointSpectrum T hμ)
  · rw [hasPropertyEA_iff, deltaUF_def, capDeltaUF_def, h]

/-- $T \in \mathcal{L}(X)$ has property $(gE_A)$ if and only if
$\mathfrak{S}_{ubf}(T) = \mathfrak{S}_{ubw}(T)$. -/
theorem hasPropertyGEA_iff_upperSemiBFredholmSpectrum_eq_upperSemiBWeylSpectrum (T : X →L[ℂ] X) :
    HasPropertyGEA T ↔ upperSemiBFredholmSpectrum T = upperSemiBWeylSpectrum T := by
  refine ⟨fun h ↦ Subset.antisymm (upperSemiBFredholmSpectrum_subset_upperSemiBWeylSpectrum T) ?_,
    fun h ↦ ?_⟩
  · intro μ hμ
    by_contra hnot_ubf
    by_cases ha : μ ∈ T.approximatePointSpectrum
    · have hmem : μ ∈ deltaUBF T := ⟨ha, hnot_ubf⟩
      rw [h, mem_capDeltaUBF_iff] at hmem
      exact hmem.2 hμ
    · exact ha (upperSemiWeylSpectrum_subset_approximatePointSpectrum T
        (upperSemiBWeylSpectrum_subset_upperSemiWeylSpectrum T hμ))
  · rw [hasPropertyGEA_iff, deltaUBF_def, capDeltaUBF_def, h]

/-- Failure of property $(E_A)$ is equivalent to the existence of $\mu \in \mathbb{C}$ such that
$\mu I - T \in \Phi_+(X)$ and $\mathrm{ind}(\mu I - T) > 0$. -/
theorem not_hasPropertyEA_iff_exists_isUpperSemiFredholm_and_pos_extendedIndex (T : X →L[ℂ] X) :
    ¬ HasPropertyEA T ↔
      ∃ μ : ℂ, (μ • (1 : X →L[ℂ] X) - T).IsUpperSemiFredholm ∧
        (0 : EReal) < (μ • (1 : X →L[ℂ] X) - T).extendedIndex := by
  rw [hasPropertyEA_iff_upperSemiFredholmSpectrum_eq_upperSemiWeylSpectrum]
  refine ⟨fun hne ↦ ?_, fun ⟨μ, huf, hpos⟩ heq ↦ ?_⟩
  · have hss : ¬ T.upperSemiWeylSpectrum ℂ ⊆ T.upperSemiFredholmSpectrum ℂ := fun hsub ↦
      hne (Subset.antisymm T.upperSemiFredholmSpectrum_subset_upperSemiWeylSpectrum hsub)
    obtain ⟨μ, huw, hnot_uf⟩ := Set.not_subset.mp hss
    rw [mem_upperSemiFredholmSpectrum_iff_smul_one_sub, not_not] at hnot_uf
    rw [mem_upperSemiWeylSpectrum_iff_smul_one_sub] at huw
    refine ⟨μ, hnot_uf, lt_of_not_ge fun hle ↦ huw ⟨hnot_uf, hle⟩⟩
  · have huw : μ ∈ T.upperSemiWeylSpectrum ℂ := by
      rw [mem_upperSemiWeylSpectrum_iff_smul_one_sub]
      intro hW
      exact hpos.not_ge hW.extendedIndex_le_zero
    rw [← heq, mem_upperSemiFredholmSpectrum_iff_smul_one_sub] at huw
    exact huw huf

/-- The dual operator $T^*$ has property $(E_A)$ if and only if
$\mathfrak{S}_{lf}(T) = \mathfrak{S}_{lw}(T)$. -/
theorem hasPropertyEA_dualOp_iff (T : X →L[ℂ] X) :
    HasPropertyEA (dualOp T) ↔
      banachLowerSemiFredholmSpectrum T = banachLowerSemiWeylSpectrum T := by
  rw [hasPropertyEA_iff_upperSemiFredholmSpectrum_eq_upperSemiWeylSpectrum,
    upperSemiFredholmSpectrum_dualOp, upperSemiWeylSpectrum_dualOp]

/-- Equality of upper semi-Fredholm and upper semi-Weyl spectra is equivalent to equality of
upper semi B-Fredholm and upper semi B-Weyl spectra. -/
theorem upperSemiFredholmSpectrum_eq_upperSemiWeylSpectrum_iff_bFredholm_eq_bWeyl
    (T : X →L[ℂ] X) :
    T.upperSemiFredholmSpectrum ℂ = T.upperSemiWeylSpectrum ℂ ↔
      upperSemiBFredholmSpectrum T = upperSemiBWeylSpectrum T := by
  refine ⟨fun h ↦ Subset.antisymm (upperSemiBFredholmSpectrum_subset_upperSemiBWeylSpectrum T) ?_,
    fun h ↦ Subset.antisymm T.upperSemiFredholmSpectrum_subset_upperSemiWeylSpectrum ?_⟩
  · intro μ₀ hBW
    by_contra hnotBF
    rw [mem_upperSemiBFredholmSpectrum_iff_sub_smul_one, not_not] at hnotBF
    obtain ⟨n, hc, hAn⟩ := hnotBF
    obtain ⟨ε, hε, hball⟩ :=
      IsUpperSemiBFredholm.exists_pos_punctured_isUpperSemiFredholm_and_extendedIndex_eq hc hAn
    have hW_punct : ∀ μ : ℂ, 0 < ‖μ‖ → ‖μ‖ < ε →
        (T - μ₀ • (1 : X →L[ℂ] X) - μ • (1 : X →L[ℂ] X)).IsUpperSemiWeyl := by
      intro μ hpos hlt
      have hUF_shift : (T - (μ₀ + μ) • (1 : X →L[ℂ] X)).IsUpperSemiFredholm := by
        simpa [add_smul, sub_sub] using (hball μ hpos hlt).1
      have hnotUF : μ₀ + μ ∉ T.upperSemiFredholmSpectrum ℂ := by
        rw [ContinuousLinearMap.mem_upperSemiFredholmSpectrum_iff, not_not]; exact hUF_shift
      rw [h, ContinuousLinearMap.mem_upperSemiWeylSpectrum_iff, not_not] at hnotUF
      simpa [add_smul, sub_sub] using hnotUF
    rw [mem_upperSemiBWeylSpectrum_iff_sub_smul_one] at hBW
    exact hBW (IsUpperSemiBFredholm.isUpperSemiBWeyl_of_punctured_isUpperSemiWeyl ⟨n, hc, hAn⟩
      ⟨ε, hε, hW_punct⟩)
  · intro μ₀ hUW
    by_contra hnotUF
    rw [mem_upperSemiFredholmSpectrum_iff_smul_one_sub, not_not] at hnotUF
    have hnotBW : μ₀ ∉ upperSemiBWeylSpectrum T := by
      rw [← h, mem_upperSemiBFredholmSpectrum_iff, not_not]
      exact Papers.arxiv_2402_10170.IsUpperSemiFredholm.isUpperSemiBFredholm hnotUF
    rw [mem_upperSemiBWeylSpectrum_iff, not_not] at hnotBW
    rw [mem_upperSemiWeylSpectrum_iff_smul_one_sub] at hUW
    exact hUW (Papers.arxiv_2402_10170.IsUpperSemiFredholm.isUpperSemiWeyl_of_isUpperSemiBWeyl
      hnotUF hnotBW)

/-- Equivalence of properties $(E_A)$ and $(gE_A)$ on a complex Banach space. -/
theorem hasPropertyEA_iff_hasPropertyGEA (T : X →L[ℂ] X) :
    HasPropertyEA T ↔ HasPropertyGEA T := by
  rw [hasPropertyEA_iff_upperSemiFredholmSpectrum_eq_upperSemiWeylSpectrum,
    hasPropertyGEA_iff_upperSemiBFredholmSpectrum_eq_upperSemiBWeylSpectrum]
  exact upperSemiFredholmSpectrum_eq_upperSemiWeylSpectrum_iff_bFredholm_eq_bWeyl T

end Characterizations

/-! ### 3. Property $(bz)$, Sufficient Conditions, and Repaired Spectral Decompositions -/

section SufficientConditions

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- Property $(bz)$ holds if and only if $\mathfrak{S}_{uf}(T) = \mathfrak{S}_{ub}(T)$. -/
theorem hasPropertyBZ_iff_upperSemiFredholmSpectrum_eq_upperSemiBrowderSpectrum (T : X →L[ℂ] X) :
    HasPropertyBZ T ↔ T.upperSemiFredholmSpectrum ℂ = upperSemiBrowderSpectrum T := by
  refine ⟨fun h ↦ Subset.antisymm
      ((T.upperSemiFredholmSpectrum_subset_upperSemiWeylSpectrum).trans
        (upperSemiWeylSpectrum_subset_upperSemiBrowderSpectrum T)) ?_,
    fun h ↦ ?_⟩
  · intro μ hUB
    by_contra hnotUF
    by_cases ha : μ ∈ T.approximatePointSpectrum
    · have hmem : μ ∈ deltaUF T := ⟨ha, hnotUF⟩
      rw [h, mem_piA00_iff] at hmem
      exact hmem.2 hUB
    · exact ha (upperSemiBrowderSpectrum_subset_approximatePointSpectrum T hUB)
  · rw [hasPropertyBZ_iff, deltaUF_def, piA00_def, h]

/-- Property $(bz)$ implies property $(E_A)$. -/
theorem HasPropertyBZ.hasPropertyEA {T : X →L[ℂ] X} (h : HasPropertyBZ T) :
    HasPropertyEA T := by
  rw [hasPropertyEA_iff_upperSemiFredholmSpectrum_eq_upperSemiWeylSpectrum]
  rw [hasPropertyBZ_iff_upperSemiFredholmSpectrum_eq_upperSemiBrowderSpectrum] at h
  refine Subset.antisymm T.upperSemiFredholmSpectrum_subset_upperSemiWeylSpectrum ?_
  calc T.upperSemiWeylSpectrum ℂ
      ⊆ upperSemiBrowderSpectrum T := upperSemiWeylSpectrum_subset_upperSemiBrowderSpectrum T
    _ = T.upperSemiFredholmSpectrum ℂ := h.symm

/-- Topological characterization of property $(bz)$: $T$ has property $(bz)$ if and only if
$\mathrm{int}(\delta_{uf}(T)) = \emptyset$. -/
theorem hasPropertyBZ_iff_interior_deltaUF_eq_empty (T : X →L[ℂ] X) :
    HasPropertyBZ T ↔ interior (deltaUF T) = ∅ := by
  rw [hasPropertyBZ_iff_upperSemiFredholmSpectrum_eq_upperSemiBrowderSpectrum]
  refine ⟨fun h ↦ ?_, fun hint ↦ ?_⟩
  · rw [Set.eq_empty_iff_forall_notMem]
    intro μ₀ hμ₀
    have hmem_nhds : deltaUF T ∈ 𝓝 μ₀ := mem_interior_iff_mem_nhds.mp hμ₀
    obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp hmem_nhds
    have hμ₀_mem : μ₀ ∈ deltaUF T := hball (Metric.mem_ball_self hr)
    have hUF : (μ₀ • (1 : X →L[ℂ] X) - T).IsUpperSemiFredholm := by
      have hm := hμ₀_mem.2
      rwa [mem_upperSemiFredholmSpectrum_iff_smul_one_sub, not_not] at hm
    have hnot_UB : μ₀ ∉ upperSemiBrowderSpectrum T := h ▸ hμ₀_mem.2
    rw [mem_upperSemiBrowderSpectrum_iff, not_not] at hnot_UB
    have hsvep : HasSVEPAt T μ₀ := hasSVEPAt_of_hasFiniteAscent hnot_UB.2
    have hnot_acc : μ₀ ∉ derivedSet T.approximatePointSpectrum :=
      (hasSVEPAt_iff_notMem_derivedSet_approximatePointSpectrum_of_isUpperSemiFredholm hUF).mp
        hsvep
    rw [notMem_derivedSet_iff_exists_pos] at hnot_acc
    obtain ⟨ε, hε, hne_ap⟩ := hnot_acc
    let d : ℝ := min r ε / 2
    have hd_pos : 0 < d := half_pos (lt_min hr hε)
    let μ₁ : ℂ := μ₀ + (d : ℂ)
    have hdist : ‖μ₁ - μ₀‖ = d := by
      simp [μ₁, Complex.norm_real, Real.norm_of_nonneg hd_pos.le]
    have hmem_ball : μ₁ ∈ Metric.ball μ₀ r := by
      rw [Metric.mem_ball, dist_eq_norm, hdist]
      exact (half_lt_self (lt_min hr hε)).trans_le (min_le_left _ _)
    have hmem_ap : μ₁ ∈ T.approximatePointSpectrum := (hball hmem_ball).1
    exact hne_ap μ₁ (hdist ▸ hd_pos)
      (hdist ▸ (half_lt_self (lt_min hr hε)).trans_le (min_le_right _ _)) hmem_ap
  · refine Subset.antisymm
      ((T.upperSemiFredholmSpectrum_subset_upperSemiWeylSpectrum).trans
        (upperSemiWeylSpectrum_subset_upperSemiBrowderSpectrum T)) ?_
    intro μ₀ hUB
    by_contra hnotUF
    have hUF : (μ₀ • (1 : X →L[ℂ] X) - T).IsUpperSemiFredholm := by
      rwa [mem_upperSemiFredholmSpectrum_iff_smul_one_sub, not_not] at hnotUF
    have hnot_asc : ¬ Module.End.HasFiniteAscent
        ((μ₀ • (1 : X →L[ℂ] X) - T : X →L[ℂ] X) : Module.End ℂ X) := fun hasc ↦
      hUB ⟨hUF, hasc⟩
    obtain ⟨r₁, hr₁, hball_ap⟩ :=
      exists_ball_subset_approxPointSpectrum_of_isUpperSemiFredholm_not_finiteAscent
        hUF hnot_asc
    obtain ⟨r₂, hr₂, hball_uf⟩ := Metric.mem_nhds_iff.mp
      ((isClosed_upperSemiFredholmSpectrum T).isOpen_compl.mem_nhds hnotUF)
    have hsub : Metric.ball μ₀ (min r₁ r₂) ⊆ deltaUF T := fun μ hμ ↦
      ⟨hball_ap (Metric.ball_subset_ball (min_le_left _ _) hμ),
       hball_uf (Metric.ball_subset_ball (min_le_right _ _) hμ)⟩
    have hmem_int : μ₀ ∈ interior (deltaUF T) :=
      interior_maximal hsub Metric.isOpen_ball (Metric.mem_ball_self (lt_min hr₁ hr₂))
    rw [hint] at hmem_int
    exact hmem_int

/-- For any bounded linear operator $T \in \mathcal{L}(X)$ on a complex Banach space (including
when `X` is trivial), $\mathbb{C} \setminus \mathfrak{S}(T)$ is nonempty. -/
theorem nonempty_compl_spectrum (T : X →L[ℂ] X) : ((spectrum ℂ T)ᶜ).Nonempty := by
  refine ⟨((‖T‖ + 1 : ℝ) : ℂ), ?_⟩
  intro hmem
  have hle : ‖((‖T‖ + 1 : ℝ) : ℂ)‖ ≤ ‖T‖ * ‖(1 : X →L[ℂ] X)‖ := by
    have hcb := Metric.mem_closedBall.mp (spectrum.subset_closedBall_norm_mul T hmem)
    rwa [dist_zero_right] at hcb
  have hnorm : ‖((‖T‖ + 1 : ℝ) : ℂ)‖ = ‖T‖ + 1 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hone : ‖T‖ * ‖(1 : X →L[ℂ] X)‖ ≤ ‖T‖ := by
    change ‖T‖ * ‖ContinuousLinearMap.id ℂ X‖ ≤ ‖T‖
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_id_le (𝕜 := ℂ) (E := X)) (norm_nonneg T)
  linarith

/-- The upper semi-Fredholm resolvent $\mathbb{C} \setminus \mathfrak{S}_{uf}(T)$ is nonempty. -/
theorem nonempty_upperSemiFredholmResolvent (T : X →L[ℂ] X) :
    (upperSemiFredholmResolvent T).Nonempty := by
  obtain ⟨μ, hμ⟩ := nonempty_compl_spectrum T
  refine ⟨μ, fun huf ↦ hμ ?_⟩
  exact T.approximatePointSpectrum_subset_spectrum
    (upperSemiFredholmSpectrum_subset_approximatePointSpectrum T huf)

/-- If $\mathbb{C} \setminus \mathfrak{S}_{uf}(T)$ is preconnected, then $T$ has property $(bz)$. -/
theorem hasPropertyBZ_of_isPreconnected_upperSemiFredholmResolvent {T : X →L[ℂ] X}
    (hpre : IsPreconnected (upperSemiFredholmResolvent T)) : HasPropertyBZ T := by
  rw [hasPropertyBZ_iff_upperSemiFredholmSpectrum_eq_upperSemiBrowderSpectrum]
  refine Subset.antisymm
    ((T.upperSemiFredholmSpectrum_subset_upperSemiWeylSpectrum).trans
      (upperSemiWeylSpectrum_subset_upperSemiBrowderSpectrum T)) ?_
  intro μ hUB
  by_contra hnotUF
  obtain ⟨μ₀, hμ₀_res⟩ := nonempty_compl_spectrum T
  have hμ₀_uf : μ₀ ∈ upperSemiFredholmResolvent T := fun huf ↦
    hμ₀_res (T.approximatePointSpectrum_subset_spectrum
      (upperSemiFredholmSpectrum_subset_approximatePointSpectrum T huf))
  have hsvep₀ : HasSVEPAt T μ₀ := hasSVEPAt_of_notMem_spectrum hμ₀_res
  have hsvepμ : HasSVEPAt T μ :=
    hasSVEPAt_on_isPreconnected_compl_upperSemiFredholmSpectrum hpre Subset.rfl hμ₀_uf hsvep₀ μ
      hnotUF
  have hUF : (μ • (1 : X →L[ℂ] X) - T).IsUpperSemiFredholm := by
    rwa [mem_upperSemiFredholmSpectrum_iff_smul_one_sub, not_not] at hnotUF
  exact hUB ⟨hUF, (hasSVEPAt_iff_hasFiniteAscent_of_isUpperSemiFredholm hUF).mp hsvepμ⟩

/-- If $\mathbb{C} \setminus \mathfrak{S}_{uf}(T)$ is connected, then $T$ has property $(bz)$. -/
theorem hasPropertyBZ_of_isConnected_upperSemiFredholmResolvent {T : X →L[ℂ] X}
    (hconn : IsConnected (upperSemiFredholmResolvent T)) : HasPropertyBZ T :=
  hasPropertyBZ_of_isPreconnected_upperSemiFredholmResolvent hconn.isPreconnected

/-- If $\mathbb{C} \setminus \mathfrak{S}_{uf}(T)$ is preconnected, then $T$ has property
$(E_A)$. -/
theorem hasPropertyEA_of_isPreconnected_upperSemiFredholmResolvent {T : X →L[ℂ] X}
    (hpre : IsPreconnected (upperSemiFredholmResolvent T)) : HasPropertyEA T :=
  (hasPropertyBZ_of_isPreconnected_upperSemiFredholmResolvent hpre).hasPropertyEA

/-- If $\mathbb{C} \setminus \mathfrak{S}_{uf}(T)$ is connected, then $T$ has property $(E_A)$. -/
theorem hasPropertyEA_of_isConnected_upperSemiFredholmResolvent {T : X →L[ℂ] X}
    (hconn : IsConnected (upperSemiFredholmResolvent T)) : HasPropertyEA T :=
  (hasPropertyBZ_of_isConnected_upperSemiFredholmResolvent hconn).hasPropertyEA

/-- If $\mathrm{Acc}(\mathfrak{S}_a(T)) \subseteq \mathfrak{S}_{uf}(T)$, then $T$ has property
$(E_A)$. -/
theorem hasPropertyEA_of_derivedSet_approximatePointSpectrum_subset {T : X →L[ℂ] X}
    (hsub : derivedSet T.approximatePointSpectrum ⊆ T.upperSemiFredholmSpectrum ℂ) :
    HasPropertyEA T := by
  refine hasPropertyEA_of_forall_mem_deltaUF_hasSVEPAt fun μ hμ ↦ ?_
  exact hasSVEPAt_of_notMem_derivedSet_approximatePointSpectrum fun hacc ↦ hμ.2 (hsub hacc)

/-- Dual condition: if $\mathrm{Acc}(\mathfrak{S}_s(T)) \subseteq \mathfrak{S}_{lf}(T)$, then
$T^*$ has property $(E_A)$. -/
theorem hasPropertyEA_dualOp_of_derivedSet_surjectiveSpectrum_subset {T : X →L[ℂ] X}
    (hsub : derivedSet (surjectiveSpectrum T) ⊆ banachLowerSemiFredholmSpectrum T) :
    HasPropertyEA (dualOp T) := by
  refine hasPropertyEA_of_derivedSet_approximatePointSpectrum_subset ?_
  rwa [approximatePointSpectrum_dualOp, upperSemiFredholmSpectrum_dualOp]

/-- Dual condition: if $\mathrm{Acc}(\mathfrak{S}_s(T)) = \emptyset$, then $T^*$ has property
$(E_A)$. -/
theorem hasPropertyEA_dualOp_of_derivedSet_surjectiveSpectrum_eq_empty {T : X →L[ℂ] X}
    (heq : derivedSet (surjectiveSpectrum T) = ∅) : HasPropertyEA (dualOp T) :=
  hasPropertyEA_dualOp_of_derivedSet_surjectiveSpectrum_subset (heq ▸ Set.empty_subset _)

/-- If $\mathrm{Acc}(\mathfrak{S}_a(T)) = \emptyset$, then $T$ has property $(E_A)$. -/
theorem hasPropertyEA_of_derivedSet_approximatePointSpectrum_eq_empty {T : X →L[ℂ] X}
    (heq : derivedSet T.approximatePointSpectrum = ∅) : HasPropertyEA T :=
  hasPropertyEA_of_derivedSet_approximatePointSpectrum_subset (heq ▸ Set.empty_subset _)

/-- If $\mathrm{Acc}(\mathfrak{S}(T)) = \emptyset$, then both $T$ and $T^*$ have property
$(E_A)$. -/
theorem hasPropertyEA_and_dualOp_of_derivedSet_spectrum_eq_empty {T : X →L[ℂ] X}
    (heq : derivedSet (spectrum ℂ T) = ∅) : HasPropertyEA T ∧ HasPropertyEA (dualOp T) := by
  have ha : derivedSet T.approximatePointSpectrum = ∅ :=
    Set.eq_empty_of_subset (derivedSet_mono _ _ T.approximatePointSpectrum_subset_spectrum) heq
  have hs : derivedSet (surjectiveSpectrum T) = ∅ :=
    Set.eq_empty_of_subset (derivedSet_mono _ _ (surjectiveSpectrum_subset_spectrum T)) heq
  exact ⟨hasPropertyEA_of_derivedSet_approximatePointSpectrum_eq_empty ha,
    hasPropertyEA_dualOp_of_derivedSet_surjectiveSpectrum_eq_empty hs⟩

/-- Contrapositive remark: if either $T$ or $T^*$ fails property $(E_A)$, then
$\mathrm{Acc}(\mathfrak{S}(T)) \neq \emptyset$. -/
theorem nonempty_derivedSet_spectrum_of_not_hasPropertyEA_or_dualOp {T : X →L[ℂ] X}
    (h : ¬ HasPropertyEA T ∨ ¬ HasPropertyEA (dualOp T)) :
    (derivedSet (spectrum ℂ T)).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro heq
  have both := hasPropertyEA_and_dualOp_of_derivedSet_spectrum_eq_empty heq
  rcases h with hT | hTstar
  · exact hT both.1
  · exact hTstar both.2

/-- Unconditional inclusion $\mathfrak{S}_{ubf}(T) \cup \mathrm{Acc}(\mathfrak{S}_{uf}(T))
\subseteq \mathfrak{S}_{uf}(T)$. -/
theorem upperSemiBFredholmSpectrum_union_derivedSet_subset_upperSemiFredholmSpectrum
    (T : X →L[ℂ] X) :
    upperSemiBFredholmSpectrum T ∪ derivedSet (T.upperSemiFredholmSpectrum ℂ) ⊆
      T.upperSemiFredholmSpectrum ℂ :=
  Set.union_subset (upperSemiBFredholmSpectrum_subset_upperSemiFredholmSpectrum T)
    ((isClosed_iff_derivedSet_subset (T.upperSemiFredholmSpectrum ℂ)).mp
      (isClosed_upperSemiFredholmSpectrum T))

/-- Exact unconditional decomposition of the upper semi-Fredholm spectrum:
$\mathfrak{S}_{uf}(T) = \mathfrak{S}_{ubf}(T) \cup \mathrm{Acc}(\mathfrak{S}_{uf}(T)) \cup
\{\mu \in \mathrm{iso}(\mathfrak{S}_{uf}(T)) : \alpha(\mu I - T) = \infty\}$. -/
theorem
    upperSemiFredholmSpectrum_eq_bFredholm_union_derivedSet_union_isolated_nullity_top
    (T : X →L[ℂ] X) :
    T.upperSemiFredholmSpectrum ℂ =
      upperSemiBFredholmSpectrum T ∪ derivedSet (T.upperSemiFredholmSpectrum ℂ) ∪
        {μ ∈ isolatedPoints (T.upperSemiFredholmSpectrum ℂ) |
          (μ • (1 : X →L[ℂ] X) - T).nullity = ⊤} := by
  refine Subset.antisymm (fun μ hμ ↦ ?_) ?_
  · rw [upperSemiFredholmSpectrum_eq_upperSemiBFredholmSpectrum_union_nullity_eq_top] at hμ
    rcases hμ with hBF | htop
    · exact Or.inl (Or.inl hBF)
    · by_cases hacc : μ ∈ derivedSet (T.upperSemiFredholmSpectrum ℂ)
      · exact Or.inl (Or.inr hacc)
      · exact Or.inr
          ⟨⟨(upperSemiFredholmSpectrum_eq_upperSemiBFredholmSpectrum_union_nullity_eq_top T) ▸
            Or.inr htop, hacc⟩, htop⟩
  · refine Set.union_subset
      (upperSemiBFredholmSpectrum_union_derivedSet_subset_upperSemiFredholmSpectrum T) ?_
    rintro μ ⟨⟨hiso, -⟩, -⟩
    exact hiso

/-- Unconditional characterization of when $\mathfrak{S}_{uf}(T) = \mathfrak{S}_{ubf}(T) \cup
\mathrm{Acc}(\mathfrak{S}_{uf}(T))$ holds: it holds if and only if every isolated point of
$\mathfrak{S}_{uf}(T)$ with infinite nullity already lies in $\mathfrak{S}_{ubf}(T)$ (equivalently,
is not upper semi-B-Fredholm). -/
theorem upperSemiFredholmSpectrum_eq_upperSemiBFredholmSpectrum_union_derivedSet_iff
    (T : X →L[ℂ] X) :
    T.upperSemiFredholmSpectrum ℂ =
        upperSemiBFredholmSpectrum T ∪ derivedSet (T.upperSemiFredholmSpectrum ℂ) ↔
      ∀ μ ∈ isolatedPoints (T.upperSemiFredholmSpectrum ℂ),
        (μ • (1 : X →L[ℂ] X) - T).nullity = ⊤ → μ ∈ upperSemiBFredholmSpectrum T := by
  refine ⟨fun heq μ hμ _ ↦ ?_, fun hiso ↦ ?_⟩
  · have hmem := heq ▸ hμ.1
    exact hmem.resolve_right hμ.2
  · conv_lhs =>
      rw [upperSemiFredholmSpectrum_eq_bFredholm_union_derivedSet_union_isolated_nullity_top]
    refine Subset.antisymm (Set.union_subset Subset.rfl ?_) Set.subset_union_left
    rintro μ ⟨hμ_iso, htop⟩
    exact Or.inl (hiso μ hμ_iso htop)

/-- Repaired B-Weyl/B-Fredholm decomposition under property $(E_A)$: if $T$ has property $(E_A)$,
then $\mathfrak{S}_{uf}(T) = \mathfrak{S}_{ubw}(T) \cup \mathrm{Acc}(\mathfrak{S}_{uw}(T)) \cup
\{\mu \in \mathrm{iso}(\mathfrak{S}_{uf}(T)) : \alpha(\mu I - T) = \infty\}$. -/
theorem upperSemiFredholmSpectrum_eq_bWeyl_union_derived_union_iso_of_hasPropertyEA
    {T : X →L[ℂ] X} (hEA : HasPropertyEA T) :
    T.upperSemiFredholmSpectrum ℂ =
      upperSemiBWeylSpectrum T ∪ derivedSet (T.upperSemiWeylSpectrum ℂ) ∪
        {μ ∈ isolatedPoints (T.upperSemiFredholmSpectrum ℂ) |
          (μ • (1 : X →L[ℂ] X) - T).nullity = ⊤} := by
  have huf_eq : T.upperSemiFredholmSpectrum ℂ = T.upperSemiWeylSpectrum ℂ :=
    (hasPropertyEA_iff_upperSemiFredholmSpectrum_eq_upperSemiWeylSpectrum T).mp hEA
  have hubf_eq : upperSemiBFredholmSpectrum T = upperSemiBWeylSpectrum T :=
    (hasPropertyGEA_iff_upperSemiBFredholmSpectrum_eq_upperSemiBWeylSpectrum T).mp
      ((hasPropertyEA_iff_hasPropertyGEA T).mp hEA)
  rw [← huf_eq, ← hubf_eq]
  exact upperSemiFredholmSpectrum_eq_bFredholm_union_derivedSet_union_isolated_nullity_top T

/-- Repaired spectral decomposition under property $(E_A)$ and finite nullity on
$\mathrm{iso}(\mathfrak{S}_{uf}(T))$: $\mathfrak{S}_{uw}(T) = \mathfrak{S}_{ubf}(T) \cup
\mathrm{Acc}(\mathfrak{S}_{uf}(T))$ and $\mathfrak{S}_{uf}(T) = \mathfrak{S}_{ubw}(T) \cup
\mathrm{Acc}(\mathfrak{S}_{uw}(T))$. -/
theorem upperSemiWeylSpectrum_eq_bFredholm_union_derivedSet_of_hasPropertyEA
    {T : X →L[ℂ] X} (hEA : HasPropertyEA T)
    (hfin : ∀ μ ∈ isolatedPoints (T.upperSemiFredholmSpectrum ℂ),
      (μ • (1 : X →L[ℂ] X) - T).nullity < ⊤) :
    T.upperSemiWeylSpectrum ℂ =
        upperSemiBFredholmSpectrum T ∪ derivedSet (T.upperSemiFredholmSpectrum ℂ) ∧
      T.upperSemiFredholmSpectrum ℂ =
        upperSemiBWeylSpectrum T ∪ derivedSet (T.upperSemiWeylSpectrum ℂ) := by
  have huf_eq : T.upperSemiFredholmSpectrum ℂ = T.upperSemiWeylSpectrum ℂ :=
    (hasPropertyEA_iff_upperSemiFredholmSpectrum_eq_upperSemiWeylSpectrum T).mp hEA
  have hubf_eq : upperSemiBFredholmSpectrum T = upperSemiBWeylSpectrum T :=
    (hasPropertyGEA_iff_upperSemiBFredholmSpectrum_eq_upperSemiBWeylSpectrum T).mp
      ((hasPropertyEA_iff_hasPropertyGEA T).mp hEA)
  have hbase : T.upperSemiFredholmSpectrum ℂ =
      upperSemiBFredholmSpectrum T ∪ derivedSet (T.upperSemiFredholmSpectrum ℂ) :=
    (upperSemiFredholmSpectrum_eq_upperSemiBFredholmSpectrum_union_derivedSet_iff T).mpr
      fun μ hμ htop ↦ absurd htop (hfin μ hμ).ne
  refine ⟨huf_eq ▸ hbase, ?_⟩
  rw [← huf_eq, ← hubf_eq]
  exact hbase

/-- Repaired corollary under $\mathrm{Acc}(\mathfrak{S}_a(T)) \subseteq \mathfrak{S}_{uf}(T)$
and finite nullity on $\mathrm{iso}(\mathfrak{S}_{uf}(T))$:
$\mathfrak{S}_{uw}(T) = \mathfrak{S}_{ubf}(T) \cup \mathrm{Acc}(\mathfrak{S}_{uf}(T))$, and
$\mathfrak{S}_{uf}(T) = \mathfrak{S}_{ubw}(T) \cup \mathrm{Acc}(\mathfrak{S}_{uw}(T))$. -/
theorem upperSemiWeylSpectrum_eq_bFredholm_union_derivedSet_of_derivedSet_subset
    {T : X →L[ℂ] X} (hAcc : derivedSet T.approximatePointSpectrum ⊆ T.upperSemiFredholmSpectrum ℂ)
    (hfin : ∀ μ ∈ isolatedPoints (T.upperSemiFredholmSpectrum ℂ),
      (μ • (1 : X →L[ℂ] X) - T).nullity < ⊤) :
    T.upperSemiWeylSpectrum ℂ =
        upperSemiBFredholmSpectrum T ∪ derivedSet (T.upperSemiFredholmSpectrum ℂ) ∧
      T.upperSemiFredholmSpectrum ℂ =
        upperSemiBWeylSpectrum T ∪ derivedSet (T.upperSemiWeylSpectrum ℂ) :=
  upperSemiWeylSpectrum_eq_bFredholm_union_derivedSet_of_hasPropertyEA
    (hasPropertyEA_of_derivedSet_approximatePointSpectrum_subset hAcc) hfin

/-- Exact-decomposition corollary under $\mathrm{Acc}(\mathfrak{S}_a(T)) \subseteq
\mathfrak{S}_{uf}(T)$ with no finite-nullity hypothesis. -/
theorem upperSemiFredholmSpectrum_eq_bWeyl_union_derived_union_iso_of_derived_subset
    {T : X →L[ℂ] X}
    (hAcc : derivedSet T.approximatePointSpectrum ⊆ T.upperSemiFredholmSpectrum ℂ) :
    T.upperSemiFredholmSpectrum ℂ =
      upperSemiBWeylSpectrum T ∪ derivedSet (T.upperSemiWeylSpectrum ℂ) ∪
        {μ ∈ isolatedPoints (T.upperSemiFredholmSpectrum ℂ) |
          (μ • (1 : X →L[ℂ] X) - T).nullity = ⊤} :=
  upperSemiFredholmSpectrum_eq_bWeyl_union_derived_union_iso_of_hasPropertyEA
    (hasPropertyEA_of_derivedSet_approximatePointSpectrum_subset hAcc)

/-- If $\mathfrak{S}_a(T) = \mathfrak{S}_{uf}(T)$, then $T$ has property $(bz)$. -/
theorem hasPropertyBZ_of_approximatePointSpectrum_eq_upperSemiFredholmSpectrum {T : X →L[ℂ] X}
    (heq : T.approximatePointSpectrum = T.upperSemiFredholmSpectrum ℂ) : HasPropertyBZ T := by
  rw [hasPropertyBZ_iff_upperSemiFredholmSpectrum_eq_upperSemiBrowderSpectrum]
  exact Subset.antisymm
    ((T.upperSemiFredholmSpectrum_subset_upperSemiWeylSpectrum).trans
      (upperSemiWeylSpectrum_subset_upperSemiBrowderSpectrum T))
    ((upperSemiBrowderSpectrum_subset_approximatePointSpectrum T).trans_eq heq)

/-- If $\mathfrak{S}_a(T) = \mathfrak{S}_{uf}(T)$, then $T$ has property $(E_A)$. -/
theorem hasPropertyEA_of_approximatePointSpectrum_eq_upperSemiFredholmSpectrum {T : X →L[ℂ] X}
    (heq : T.approximatePointSpectrum = T.upperSemiFredholmSpectrum ℂ) : HasPropertyEA T :=
  (hasPropertyBZ_of_approximatePointSpectrum_eq_upperSemiFredholmSpectrum heq).hasPropertyEA

end SufficientConditions

/-! ### 4. Contrapositives When Property $(E_A)$ Fails -/

section Contrapositives

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]

/-- If $T$ fails property $(E_A)$, then $\mathfrak{S}_{uf}(T) \neq \mathfrak{S}_{uw}(T)$. -/
theorem upperSemiFredholmSpectrum_ne_upperSemiWeylSpectrum_of_not_hasPropertyEA {T : X →L[ℂ] X}
    (h : ¬ HasPropertyEA T) : T.upperSemiFredholmSpectrum ℂ ≠ T.upperSemiWeylSpectrum ℂ :=
  fun heq ↦ h ((hasPropertyEA_iff_upperSemiFredholmSpectrum_eq_upperSemiWeylSpectrum T).mpr heq)

/-- If $T$ fails property $(E_A)$, then $\mathfrak{S}_{ubf}(T) \neq \mathfrak{S}_{ubw}(T)$. -/
theorem upperSemiBFredholmSpectrum_ne_upperSemiBWeylSpectrum_of_not_hasPropertyEA {T : X →L[ℂ] X}
    (h : ¬ HasPropertyEA T) : upperSemiBFredholmSpectrum T ≠ upperSemiBWeylSpectrum T :=
  fun heq ↦ h ((hasPropertyEA_iff_hasPropertyGEA T).mpr
    ((hasPropertyGEA_iff_upperSemiBFredholmSpectrum_eq_upperSemiBWeylSpectrum T).mpr heq))

/-- If $T$ fails property $(E_A)$, then $\mathfrak{S}_a(T) \neq \mathfrak{S}_{uf}(T)$. -/
theorem approximatePointSpectrum_ne_upperSemiFredholmSpectrum_of_not_hasPropertyEA {T : X →L[ℂ] X}
    (h : ¬ HasPropertyEA T) : T.approximatePointSpectrum ≠ T.upperSemiFredholmSpectrum ℂ :=
  fun heq ↦ h (hasPropertyEA_of_approximatePointSpectrum_eq_upperSemiFredholmSpectrum heq)

/-- If $T$ fails property $(E_A)$, then the upper semi-Fredholm resolvent
$\mathbb{C} \setminus \mathfrak{S}_{uf}(T)$ is not connected. -/
theorem not_isConnected_upperSemiFredholmResolvent_of_not_hasPropertyEA {T : X →L[ℂ] X}
    (h : ¬ HasPropertyEA T) : ¬ IsConnected (upperSemiFredholmResolvent T) :=
  fun hconn ↦ h (hasPropertyEA_of_isConnected_upperSemiFredholmResolvent hconn)

/-- If $T$ fails property $(E_A)$, then $\mathrm{Acc}(\mathfrak{S}_a(T)) \cap (\mathbb{C} \setminus
\mathfrak{S}_{uf}(T)) \neq \emptyset$. -/
theorem nonempty_derivedSet_inter_upperSemiFredholmResolvent_of_not_hasPropertyEA
    {T : X →L[ℂ] X} (h : ¬ HasPropertyEA T) :
    (derivedSet T.approximatePointSpectrum ∩ upperSemiFredholmResolvent T).Nonempty := by
  rw [Set.nonempty_iff_ne_empty]
  intro hempty
  refine h (hasPropertyEA_of_derivedSet_approximatePointSpectrum_subset fun μ hacc ↦ ?_)
  by_contra hnotUF
  have hmem : μ ∈ derivedSet T.approximatePointSpectrum ∩ upperSemiFredholmResolvent T :=
    ⟨hacc, hnotUF⟩
  rw [hempty] at hmem
  exact hmem

/-- If $T$ fails property $(E_A)$, then $\mathrm{Acc}(\mathfrak{S}_a(T)) \cap (\mathfrak{S}(T)
\setminus \mathfrak{S}_{uf}(T)) \neq \emptyset$. -/
theorem nonempty_derivedSet_approxPoint_inter_sigmaDiffUF_of_not_hasPropertyEA
    {T : X →L[ℂ] X} (h : ¬ HasPropertyEA T) :
    (derivedSet T.approximatePointSpectrum ∩ sigmaDiffUpperSemiFredholm T).Nonempty := by
  obtain ⟨μ, hacc, hnotUF⟩ :=
    nonempty_derivedSet_inter_upperSemiFredholmResolvent_of_not_hasPropertyEA h
  have hspec : μ ∈ spectrum ℂ T :=
    (isClosed_iff_derivedSet_subset (spectrum ℂ T)).mp (spectrum.isClosed T)
      (derivedSet_mono _ _ T.approximatePointSpectrum_subset_spectrum hacc)
  exact ⟨μ, hacc, ⟨hspec, hnotUF⟩⟩

/-- If $T$ fails property $(E_A)$, then $\mathrm{Acc}(\mathfrak{S}_a(T)) \neq \emptyset$. -/
theorem nonempty_derivedSet_approximatePointSpectrum_of_not_hasPropertyEA {T : X →L[ℂ] X}
    (h : ¬ HasPropertyEA T) : (derivedSet T.approximatePointSpectrum).Nonempty :=
  let ⟨μ, hacc, _⟩ :=
    nonempty_derivedSet_inter_upperSemiFredholmResolvent_of_not_hasPropertyEA h
  ⟨μ, hacc⟩

/-- If $T$ fails property $(E_A)$, then $T$ fails property $(bz)$. -/
theorem not_hasPropertyBZ_of_not_hasPropertyEA {T : X →L[ℂ] X} (h : ¬ HasPropertyEA T) :
    ¬ HasPropertyBZ T :=
  fun hbz ↦ h hbz.hasPropertyEA

end Contrapositives

end Papers.arxiv_2402_10170

