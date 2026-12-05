module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Elias Zikkos, "On exact systems
{t^α · e^{2πint}}_{n ∈ ℤ \ A} in L^2(0,1) which are not Schauder Bases and their
generalizations", arXiv:2406.14260 (v1), https://arxiv.org/abs/2406.14260v1. Original paper
copyright (c) 2024 Elias Zikkos, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See Papers/arxiv_2406_14260/README.md.
-/

public import PaperLib.Analysis.InnerProductSpace.ExactSystem
public import Papers.arxiv_2406_14260.TrigPoly
public import Papers.arxiv_2406_14260.UnitInterval

/-!
# Weighted Excised Exponential Systems in $L^2(0, 1)$

Formalization of Elias Zikkos, *On exact systems $\{t^\alpha \cdot e^{2\pi i n t}\}_{n \in
\mathbb{Z} \setminus A}$ in $L^2(0, 1)$ which are not Schauder Bases and their generalizations*
(`arXiv:2406.14260v1`), under standard Lean axioms. For an exponential Schauder basis
$\{e^{i \xi_n t}\}_{n \in \mathbb{Z}}$ of $L^2(0, 1)$ with dual Schauder basis
$\{r_n\}_{n \in \mathbb{Z}}$, finite $A \subset \mathbb{Z}$ with $|A| = M > 0$, and $\alpha \ge 0$,
$\{t^\alpha \cdot r_n\}_{n \in \mathbb{Z} \setminus A}$ is complete iff $\alpha \ge M - 1/2$,
minimal iff $\alpha < M + 1/2$, and exact iff $\alpha \in [M - 1/2, M + 1/2)$, while never forming a
Riesz basis or Hilbert frame; $\{t^\alpha \cdot e^{2\pi i n t}\}_{n \in \mathbb{Z} \setminus A}$ is
exact iff $\alpha \in [M - 1/2, M + 1/2)$, yet fails to be a Schauder basis for $L^2(0, 1)$.

## Main declarations

- **Weighted excised systems (`Fourier`)**: `weightedSystem`, `weightedSystem_def`,
  `weightedSystem_apply`, `weightedTrigSystem`, `weightedTrigSystem_def`,
  `weightedTrigSystem_apply`.
- **Frequencies (`Fourier`)**: `injective_of_isMinimalFamily_expUnitLp`,
  `tendsto_abs_cofinite_atTop_of_isBiorthogonal_expUnitLp`,
  `tendsto_abs_atTop_atTop_of_isBiorthogonal_expUnitLp`, `excisedFreqs`, `excisedFreqs_def`,
  `excisedFreqs_apply`, `strictMono_excisedFreqs`, `injective_excisedFreqs`.
- **Completeness, biorthogonal dual, and minimality (`Fourier`)**:
  `isCompleteFamily_weightedSystem_of_le`, `weightedBiorthogonalDual`,
  `weightedBiorthogonalDual_def`, `weightedBiorthogonalDual_apply`,
  `coeFn_weightedBiorthogonalDual`, `isBiorthogonal_weightedSystem`,
  `isMinimalFamily_weightedSystem_of_lt`, `inner_weightedBiorthogonalDual_weightMulCLM`.
- **Sharp necessity and exactness equivalences (`Fourier`)**:
  `not_isCompleteFamily_weightedSystem_of_lt`, `not_isMinimalFamily_weightedSystem_of_ge`,
  `isCompleteFamily_weightedSystem_iff_of_isBiorthogonal`,
  `isMinimalFamily_weightedSystem_iff_of_isBiorthogonal`,
  `isExactFamily_weightedSystem_iff_of_isBiorthogonal`, `isCompleteFamily_weightedSystem_iff`,
  `isMinimalFamily_weightedSystem_iff`, `isExactFamily_weightedSystem_iff`.
- **Non-basis theorems, main theorem, examples, integer corollary, and Kadec witness (`Fourier`)**:
  `not_isRieszBasis_weightedSystem_of_lt`, `not_isHilbertFrame_weightedSystem_of_lt`,
  `not_isRieszBasis_weightedSystem`, `not_isHilbertFrame_weightedSystem`,
  `norm_weightMulCLM_trigExpUnitLp_ne_one`, `isCompleteFamily_weightedTrigSystem_iff`,
  `isMinimalFamily_weightedTrigSystem_iff`, `isExactFamily_weightedTrigSystem_iff`,
  `not_isRieszBasis_weightedTrigSystem`, `not_isHilbertFrame_weightedTrigSystem`,
  `not_isHilbertSchauderBasis_weightedTrigSystem`,
  `not_isHilbertSchauderBasis_weightedTrigSystem_nat`,
  `weightedSystem_exact_and_not_rieszBasis_and_not_frame`,
  `weightedTrigSystem_exact_and_not_schauderBasis`, `weightedTrigSystem_card_eq_one`,
  `weightedTrigSystem_card_eq_two`, `weightedTrigSystem_card_eq_three`,
  `isExactFamily_weightedTrigSystem_natCast_iff`, `kadecDualBasis`, `kadecDualBasis_def`,
  `weightedSystem_kadecDualBasis_exact_and_not_rieszBasis_and_not_frame`.

## Source correspondence

From `main.tex` (`arXiv:2406.14260v1`):
- `\label{system}`, `\label{system1}`: `weightedSystem`, `weightedTrigSystem`.
- Sections 3.1–3.3 (`\label{trigpol2}`, `\label{Mc}`, `\label{inequality}`): `excisedFreqs`,
  `isCompleteFamily_weightedSystem_of_le`, `weightedBiorthogonalDual`,
  `isBiorthogonal_weightedSystem`, `isMinimalFamily_weightedSystem_of_lt`,
  `not_isCompleteFamily_weightedSystem_of_lt`, `not_isMinimalFamily_weightedSystem_of_ge`,
  `isCompleteFamily_weightedSystem_iff`, `isMinimalFamily_weightedSystem_iff`,
  `isExactFamily_weightedSystem_iff`.
- Section 3.4 (`\label{basisseries}`, `\label{tozero}`, `\label{tozero1}`, `\label{delta}`):
  `injective_of_isMinimalFamily_expUnitLp`,
  `tendsto_abs_cofinite_atTop_of_isBiorthogonal_expUnitLp`,
  `inner_weightedBiorthogonalDual_weightMulCLM`, `not_isRieszBasis_weightedSystem`,
  `not_isHilbertFrame_weightedSystem`.
- Section 3.5, `\label{theorem}`, examples, and Heil–Yoon corollary:
  `norm_weightMulCLM_trigExpUnitLp_ne_one`, `not_isHilbertSchauderBasis_weightedTrigSystem`,
  `not_isHilbertSchauderBasis_weightedTrigSystem_nat`,
  `weightedSystem_exact_and_not_rieszBasis_and_not_frame`,
  `weightedTrigSystem_exact_and_not_schauderBasis`, `weightedTrigSystem_card_eq_one`,
  `weightedTrigSystem_card_eq_two`, `weightedTrigSystem_card_eq_three`,
  `isExactFamily_weightedTrigSystem_natCast_iff`,
  `weightedSystem_kadecDualBasis_exact_and_not_rieszBasis_and_not_frame`.
-/

public noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace ComplexConjugate

namespace Papers.arxiv_2406_14260

namespace Fourier

/-! ### Canonical weighted excised systems -/

section WeightedSystems

/-- Excised power-weighted system $\{t^\alpha \cdot r_n\}_{n \in \mathbb{Z} \setminus A}$ in
$L^2(0, 1)$ for finite $A \subset \mathbb{Z}$ and $\alpha \ge 0$. -/
def weightedSystem (r : ℤ → L2Unit) (A : Finset ℤ) (α : ℝ) (hα : 0 ≤ α) (n : ↥((A : Set ℤ)ᶜ)) :
    L2Unit := weightMulCLM α hα (r n.1)

/-- Definitional equation for `Fourier.weightedSystem`. -/
theorem weightedSystem_def (r : ℤ → L2Unit) (A : Finset ℤ) (α : ℝ) (hα : 0 ≤ α) :
    weightedSystem r A α hα = fun n : ↥((A : Set ℤ)ᶜ) ↦ weightMulCLM α hα (r n.1) := by rfl

@[simp, grind =]
theorem weightedSystem_apply (r : ℤ → L2Unit) (A : Finset ℤ) (α : ℝ) (hα : 0 ≤ α)
    (n : ↥((A : Set ℤ)ᶜ)) : weightedSystem r A α hα n = weightMulCLM α hα (r n.1) := by rfl

/-- Excised power-weighted trigonometric system
$\{t^\alpha \cdot e^{2\pi i n t}\}_{n \in \mathbb{Z} \setminus A}$ in $L^2(0, 1)$. -/
def weightedTrigSystem (A : Finset ℤ) (α : ℝ) (hα : 0 ≤ α) (n : ↥((A : Set ℤ)ᶜ)) : L2Unit :=
  weightedSystem trigExpUnitLp A α hα n

/-- Definitional equation for `Fourier.weightedTrigSystem`. -/
theorem weightedTrigSystem_def (A : Finset ℤ) (α : ℝ) (hα : 0 ≤ α) :
    weightedTrigSystem A α hα = weightedSystem trigExpUnitLp A α hα := by rfl

@[simp, grind =]
theorem weightedTrigSystem_apply (A : Finset ℤ) (α : ℝ) (hα : 0 ≤ α) (n : ↥((A : Set ℤ)ᶜ)) :
    weightedTrigSystem A α hα n = weightMulCLM α hα (trigExpUnitLp n.1) := by rfl
end WeightedSystems

/-! ### Frequency injectivity, cofinite divergence, and sorted excised frequencies -/

section FrequencyProperties

/-- Any minimal family of complex exponentials $\{e^{i \xi_n t}\}$ in $L^2(0, 1)$ has pairwise
distinct frequencies. -/
theorem injective_of_isMinimalFamily_expUnitLp {ι : Type*} {ξ : ι → ℝ}
    (hm : InnerProductSpace.IsMinimalFamily ℂ (fun n : ι ↦ expUnitLp (ξ n))) :
    Function.Injective ξ := fun _ _ h ↦ hm.injective (congrArg expUnitLp h)

/-- If $\{e^{i \xi_n t}\}_{n \in \mathbb{Z}}$ and $\{r_n\}_{n \in \mathbb{Z}}$ are biorthogonal in
$L^2(0, 1)$ and $\{r_n\}_{n \in \mathbb{Z}}$ is complete in $L^2(0, 1)$, then $|\xi_n| \to \infty$
along `Filter.cofinite` on $\mathbb{Z}$. -/
theorem tendsto_abs_cofinite_atTop_of_isBiorthogonal_expUnitLp {ξ : ℤ → ℝ} {r : ℤ → L2Unit}
    (hbio : InnerProductSpace.IsBiorthogonal ℂ (fun n : ℤ ↦ expUnitLp (ξ n)) r)
    (hr : InnerProductSpace.IsCompleteFamily ℂ r) :
    Tendsto (fun n : ℤ ↦ |ξ n|) Filter.cofinite Filter.atTop := by
  rw [Filter.tendsto_atTop]; intro K; rw [Filter.eventually_cofinite]; by_contra hinf
  set K' : ℝ := max K 0
  let S : Set ℤ := {n : ℤ | |ξ n| ≤ K'}
  have hS : S.Infinite := Set.Infinite.mono
    (fun _ hn ↦ (not_le.mp hn).le.trans (le_max_left K 0)) (Set.not_finite.mp hinf)
  let φ : ℕ ↪ ℤ := (Set.Infinite.natEmbedding S hS).trans (Function.Embedding.subtype _)
  have hφ_mem : ∀ k : ℕ, ξ (φ k) ∈ Set.Icc (-K') K' := fun k ↦
    abs_le.mp (Set.Infinite.natEmbedding S hS k).2
  obtain ⟨ξ₀, _, ψ, hψ_mono, hψ_lim⟩ := isCompact_Icc.isSeqCompact hφ_mem
  let η : ℕ → ℤ := fun k ↦ φ (ψ k)
  have hη_inj : Function.Injective η := φ.injective.comp hψ_mono.injective
  have hexp_lim : Tendsto (fun k : ℕ ↦ expUnitLp (ξ (η k))) atTop (𝓝 (expUnitLp ξ₀)) :=
    (continuous_expUnitLp.tendsto ξ₀).comp hψ_lim
  have horth : ∀ m : ℤ, ⟪r m, expUnitLp ξ₀⟫_ℂ = 0 := fun m ↦ by
    have hev_ne : ∀ᶠ k : ℕ in atTop, η k ≠ m := by
      by_cases hex : ∃ k₀ : ℕ, η k₀ = m
      · obtain ⟨k₀, hk₀⟩ := hex
        exact (eventually_gt_atTop k₀).mono fun k hk h_eq ↦ hk.ne' (hη_inj (h_eq.trans hk₀.symm))
      · push Not at hex; exact Eventually.of_forall hex
    have hev_zero : ∀ᶠ k : ℕ in atTop, ⟪r m, expUnitLp (ξ (η k))⟫_ℂ = 0 :=
      hev_ne.mono fun k hk ↦ hbio.symm.inner_ne (Ne.symm hk)
    have hinner_lim : Tendsto (fun k : ℕ ↦ ⟪r m, expUnitLp (ξ (η k))⟫_ℂ) atTop
        (𝓝 ⟪r m, expUnitLp ξ₀⟫_ℂ) :=
      ((continuous_const.inner continuous_id).tendsto (expUnitLp ξ₀)).comp hexp_lim
    exact tendsto_nhds_unique hinner_lim
      (tendsto_const_nhds.congr' (hev_zero.mono fun _ h ↦ h.symm))
  exact expUnitLp_ne_zero ξ₀
    (InnerProductSpace.isCompleteFamily_iff_forall_inner_eq_zero.mp hr (expUnitLp ξ₀) horth)

/-- If $\{e^{i \xi_n t}\}_{n \in \mathbb{Z}}$ and $\{r_n\}_{n \in \mathbb{Z}}$ are biorthogonal in
$L^2(0, 1)$ and $\{r_n\}_{n \in \mathbb{Z}}$ is complete, then $|\xi_n| \to \infty$ as
$n \to +\infty$ in $\mathbb{Z}$. -/
theorem tendsto_abs_atTop_atTop_of_isBiorthogonal_expUnitLp {ξ : ℤ → ℝ} {r : ℤ → L2Unit}
    (hbio : InnerProductSpace.IsBiorthogonal ℂ (fun n : ℤ ↦ expUnitLp (ξ n)) r)
    (hr : InnerProductSpace.IsCompleteFamily ℂ r) :
    Tendsto (fun n : ℤ ↦ |ξ n|) Filter.atTop Filter.atTop :=
  (tendsto_abs_cofinite_atTop_of_isBiorthogonal_expUnitLp hbio hr).mono_left
    Filter.atTop_le_cofinite

private lemma isCompleteFamily_of_isHilbertSchauderBasis_isBiorthogonal
    {L : SummationFilter ℤ} [L.NeBot] [L.LeAtTop] {v r : ℤ → L2Unit}
    (hb : InnerProductSpace.IsHilbertSchauderBasis ℂ L v)
    (hbio : InnerProductSpace.IsBiorthogonal ℂ v r) :
    InnerProductSpace.IsCompleteFamily ℂ r := by
  have hcomp :=
    (hb.isExactFamily.isMarkushevichBasis_iff_isCompleteFamily_biorthogonalDual).mp
      hb.isMarkushevichBasis
  rwa [← hb.isExactFamily.eq_biorthogonalDual_of_isBiorthogonal hbio] at hcomp

/-- Canonical strictly increasing enumeration $\Lambda_1 < \Lambda_2 < \dots < \Lambda_M$ of
$\{\xi_m : m \in A\}$ for injective $\xi : \mathbb{Z} \to \mathbb{R}$ and $|A| = M$. -/
def excisedFreqs {ξ : ℤ → ℝ} (hξ : Function.Injective ξ) (A : Finset ℤ) {M : ℕ}
    (hA : A.card = M) (j : Fin M) : ℝ :=
  (A.map ⟨ξ, hξ⟩).orderEmbOfFin ((Finset.card_map _).trans hA) j

/-- Definitional equation for `Fourier.excisedFreqs`. -/
theorem excisedFreqs_def {ξ : ℤ → ℝ} (hξ : Function.Injective ξ) (A : Finset ℤ) {M : ℕ}
    (hA : A.card = M) : excisedFreqs hξ A hA =
      fun j : Fin M ↦ (A.map ⟨ξ, hξ⟩).orderEmbOfFin ((Finset.card_map _).trans hA) j := by rfl

@[simp, grind =]
theorem excisedFreqs_apply {ξ : ℤ → ℝ} (hξ : Function.Injective ξ) (A : Finset ℤ) {M : ℕ}
    (hA : A.card = M) (j : Fin M) : excisedFreqs hξ A hA j =
      (A.map ⟨ξ, hξ⟩).orderEmbOfFin ((Finset.card_map _).trans hA) j := by rfl

/-- Strict monotonicity $\Lambda_1 < \Lambda_2 < \dots < \Lambda_M$ of `Fourier.excisedFreqs`. -/
theorem strictMono_excisedFreqs {ξ : ℤ → ℝ} (hξ : Function.Injective ξ) (A : Finset ℤ) {M : ℕ}
    (hA : A.card = M) : StrictMono (excisedFreqs hξ A hA) :=
  ((A.map ⟨ξ, hξ⟩).orderEmbOfFin ((Finset.card_map _).trans hA)).strictMono

/-- Injectivity of `Fourier.excisedFreqs`. -/
theorem injective_excisedFreqs {ξ : ℤ → ℝ} (hξ : Function.Injective ξ) (A : Finset ℤ) {M : ℕ}
    (hA : A.card = M) : Function.Injective (excisedFreqs hξ A hA) :=
  (strictMono_excisedFreqs hξ A hA).injective

private lemma range_excisedFreqs {ξ : ℤ → ℝ} (hξ : Function.Injective ξ) (A : Finset ℤ) {M : ℕ}
    (hA : A.card = M) : Set.range (excisedFreqs hξ A hA) = ξ '' (A : Set ℤ) := by
  rw [excisedFreqs_def]
  change Set.range ⇑((A.map ⟨ξ, hξ⟩).orderEmbOfFin ((Finset.card_map _).trans hA)) = _
  rw [Finset.range_orderEmbOfFin, Finset.coe_map, Function.Embedding.coeFn_mk]

private lemma exists_mem_eq_excisedFreqs {ξ : ℤ → ℝ} (hξ : Function.Injective ξ) (A : Finset ℤ)
    {M : ℕ} (hA : A.card = M) (j : Fin M) : ∃ m ∈ A, excisedFreqs hξ A hA j = ξ m := by
  have hmem : excisedFreqs hξ A hA j ∈ ξ '' (A : Set ℤ) := range_excisedFreqs hξ A hA ▸ ⟨j, rfl⟩
  obtain ⟨m, hm, h_eq⟩ := hmem; exact ⟨m, hm, h_eq.symm⟩

private lemma exists_excisedFreqs_eq {ξ : ℤ → ℝ} (hξ : Function.Injective ξ) (A : Finset ℤ)
    {M : ℕ} (hA : A.card = M) {m : ℤ} (hm : m ∈ A) : ∃ j : Fin M, excisedFreqs hξ A hA j = ξ m := by
  rw [← Set.mem_range, range_excisedFreqs hξ A hA]; exact ⟨m, hm, rfl⟩
end FrequencyProperties

/-! ### Completeness sufficiency ($\alpha \ge M - 1/2$) -/

section CompletenessSufficiency

private lemma coeFn_finset_sum_smul_expUnitLp {ι : Type*} (s : Finset ι)
    (Λ : ι → ℝ) (a : ι → ℂ) :
    ((∑ j ∈ s, a j • expUnitLp (Λ j) : L2Unit) : ℝ → ℂ)
      =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ ∑ j ∈ s, a j * Complex.exp (Complex.I * (Λ j : ℂ) * (t : ℂ)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    rw [Finset.sum_empty]
    filter_upwards [Lp.coeFn_zero ℂ 2 (volume.restrict (Set.Ioo (0 : ℝ) 1))] with t ht
    rw [ht, Pi.zero_apply, Finset.sum_empty]
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    filter_upwards [Lp.coeFn_add (a i • expUnitLp (Λ i)) (∑ j ∈ s, a j • expUnitLp (Λ j)),
      Lp.coeFn_smul (a i) (expUnitLp (Λ i)), coeFn_expUnitLp (Λ i), ih] with t hadd hsm hexp hs
    rw [hadd, Pi.add_apply, hsm, Pi.smul_apply, smul_eq_mul, hexp, hs, Finset.sum_insert hi]

private lemma coeFn_sum_smul_expUnitLp {M : ℕ} (Λ : Fin M → ℝ) (a : Fin M → ℂ) :
    ((∑ j : Fin M, a j • expUnitLp (Λ j) : L2Unit) : ℝ → ℂ)
      =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] trigPoly Λ a := by
  filter_upwards [coeFn_finset_sum_smul_expUnitLp Finset.univ Λ a] with t ht
  rw [ht, trigPoly_apply]

/-- **Completeness of weighted excised dual exponential systems for $\alpha \ge M - 1/2$**. -/
theorem isCompleteFamily_weightedSystem_of_le {L : SummationFilter ℤ} [L.NeBot] [L.LeAtTop]
    {ξ : ℤ → ℝ} {r : ℤ → L2Unit} {A : Finset ℤ} {M : ℕ} {α : ℝ}
    (hb : InnerProductSpace.IsHilbertSchauderBasis ℂ L (fun n : ℤ ↦ expUnitLp (ξ n)))
    (hbio : InnerProductSpace.IsBiorthogonal ℂ (fun n : ℤ ↦ expUnitLp (ξ n)) r)
    (hA : A.card = M) (hα : 0 ≤ α) (hα_ge : (M : ℝ) - 1 / 2 ≤ α) :
    InnerProductSpace.IsCompleteFamily ℂ (weightedSystem r A α hα) := by
  rw [InnerProductSpace.isCompleteFamily_iff_forall_inner_eq_zero]; intro h horth
  set w : L2Unit := weightMulCLM α hα h
  have hzero_compl : ∀ n : ℤ, n ∉ A → ⟪r n, w⟫_ℂ = 0 := fun n hn ↦ by
    rw [← inner_weightMulCLM_left α hα (r n) h]; exact horth ⟨n, hn⟩
  have hsum_L := hb.hasSum_inner_biorthogonal hbio w
  have hsum_fin : HasSum (fun n : ℤ ↦ ⟪r n, w⟫_ℂ • expUnitLp (ξ n))
      (∑ m ∈ A, ⟪r m, w⟫_ℂ • expUnitLp (ξ m)) L :=
    hasSum_sum_of_ne_finset_zero fun n hn ↦ by rw [hzero_compl n hn, zero_smul]
  have hw_eq : w = ∑ m ∈ A, ⟪r m, w⟫_ℂ • expUnitLp (ξ m) := hsum_L.unique hsum_fin
  have hξ := injective_of_isMinimalFamily_expUnitLp hb.isExactFamily.isMinimalFamily
  let eA : Fin M ≃ ↥A := (A.equivFinOfCardEq hA).symm
  let Λ : Fin M → ℝ := fun j ↦ ξ (eA j).1
  have hΛ : Function.Injective Λ := hξ.comp (Subtype.val_injective.comp eA.injective)
  let a : Fin M → ℂ := fun j ↦ ⟪r (eA j).1, w⟫_ℂ
  have hw_fin : w = ∑ j : Fin M, a j • expUnitLp (Λ j) := by
    rw [hw_eq, ← Finset.sum_coe_sort A, ← eA.sum_comp]
  by_cases ha : a = 0
  · have hw0 : weightMulCLM α hα h = 0 := by change w = 0; rw [hw_fin, ha]; simp
    exact injective_weightMulCLM α hα (hw0.trans (map_zero (weightMulCLM α hα)).symm)
  · have hae : (fun t : ℝ ↦ ((t ^ α : ℝ) : ℂ) * h t)
        =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] trigPoly Λ a := by
      refine (coeFn_weightMulCLM α hα h).symm.trans ?_
      change (w : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] trigPoly Λ a
      rw [hw_fin]; exact coeFn_sum_smul_expUnitLp Λ a
    exact (not_ae_eq_trigPoly_of_memLp_two h hΛ ha hα_ge hae).elim

end CompletenessSufficiency

/-! ### Explicit biorthogonal dual family and minimality sufficiency ($\alpha < M + 1/2$) -/

section BiorthogonalDualAndMinimality

private lemma inner_weightMulCLM_toLp_rpow_neg_mul {α : ℝ} (hα : 0 ≤ α)
    (f G_lp : L2Unit) {G : ℝ → ℂ}
    (hG : (G_lp : ℝ → ℂ) =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] G)
    (hw : MemLp (fun t : ℝ ↦ ((t ^ (-α) : ℝ) : ℂ) * G t) 2
      (volume.restrict (Set.Ioo (0 : ℝ) 1))) :
    ⟪weightMulCLM α hα f,
      hw.toLp (fun t : ℝ ↦ ((t ^ (-α) : ℝ) : ℂ) * G t)⟫_ℂ = ⟪f, G_lp⟫_ℂ := by
  rw [L2.inner_def, L2.inner_def]; refine integral_congr_ae ?_
  filter_upwards [coeFn_weightMulCLM α hα f, hw.coeFn_toLp, hG,
    ae_restrict_mem measurableSet_Ioo] with t hf hw_ae hG_ae ht
  have hrpow : ((t ^ α : ℝ) : ℂ) * ((t ^ (-α) : ℝ) : ℂ) = 1 := by
    rw [← Complex.ofReal_mul, ← Real.rpow_add ht.1, add_neg_cancel, Real.rpow_zero,
      Complex.ofReal_one]
  rw [hf, hw_ae, hG_ae, RCLike.inner_apply, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
  linear_combination (G t * conj (f t)) * hrpow

private lemma coeFn_expUnitLp_add_sum_vandermonde {M : ℕ} (Λ : Fin M → ℝ) (μ : ℝ) :
    ((expUnitLp μ +
        ∑ j : Fin M, (vandermondeInterpCoeff Λ μ j : ℂ) • expUnitLp (Λ j) : L2Unit) : ℝ → ℂ)
      =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)] interpTrigPoly Λ μ := by
  filter_upwards [Lp.coeFn_add (expUnitLp μ)
      (∑ j : Fin M, (vandermondeInterpCoeff Λ μ j : ℂ) • expUnitLp (Λ j)),
    coeFn_expUnitLp μ,
    coeFn_sum_smul_expUnitLp Λ (fun j ↦ (vandermondeInterpCoeff Λ μ j : ℂ))] with
    t hadd hexp hsum
  rw [hadd, Pi.add_apply, hexp, hsum, interpTrigPoly_apply]

/-- Explicit biorthogonal dual vector family $n \mapsto t^{-\alpha} f_{\xi_n}(t)$ in $L^2(0, 1)$
constructed from `Fourier.interpTrigPoly` for $\alpha < M + 1/2$. -/
def weightedBiorthogonalDual {M : ℕ} (Λ : Fin M → ℝ) (hΛ : Function.Injective Λ)
    (ξ : ℤ → ℝ) (A : Finset ℤ) (α : ℝ) (hα_lt : α < (M : ℝ) + 1 / 2)
    (n : ↥((A : Set ℤ)ᶜ)) : L2Unit :=
  (memLp_rpow_neg_mul_interpTrigPoly hΛ (ξ n.1) hα_lt).toLp
    (fun t : ℝ ↦ ((t ^ (-α) : ℝ) : ℂ) * interpTrigPoly Λ (ξ n.1) t)

/-- Definitional equation for `Fourier.weightedBiorthogonalDual`. -/
theorem weightedBiorthogonalDual_def {M : ℕ} (Λ : Fin M → ℝ) (hΛ : Function.Injective Λ)
    (ξ : ℤ → ℝ) (A : Finset ℤ) (α : ℝ) (hα_lt : α < (M : ℝ) + 1 / 2) :
    weightedBiorthogonalDual Λ hΛ ξ A α hα_lt = fun n : ↥((A : Set ℤ)ᶜ) ↦
      (memLp_rpow_neg_mul_interpTrigPoly hΛ (ξ n.1) hα_lt).toLp
        (fun t : ℝ ↦ ((t ^ (-α) : ℝ) : ℂ) * interpTrigPoly Λ (ξ n.1) t) := by rfl

@[simp, grind =]
theorem weightedBiorthogonalDual_apply {M : ℕ} (Λ : Fin M → ℝ) (hΛ : Function.Injective Λ)
    (ξ : ℤ → ℝ) (A : Finset ℤ) (α : ℝ) (hα_lt : α < (M : ℝ) + 1 / 2) (n : ↥((A : Set ℤ)ᶜ)) :
    weightedBiorthogonalDual Λ hΛ ξ A α hα_lt n =
      (memLp_rpow_neg_mul_interpTrigPoly hΛ (ξ n.1) hα_lt).toLp
        (fun t : ℝ ↦ ((t ^ (-α) : ℝ) : ℂ) * interpTrigPoly Λ (ξ n.1) t) := by rfl

/-- Almost-everywhere evaluation of `Fourier.weightedBiorthogonalDual` on $(0, 1)$. -/
theorem coeFn_weightedBiorthogonalDual {M : ℕ} (Λ : Fin M → ℝ) (hΛ : Function.Injective Λ)
    (ξ : ℤ → ℝ) (A : Finset ℤ) (α : ℝ) (hα_lt : α < (M : ℝ) + 1 / 2) (n : ↥((A : Set ℤ)ᶜ)) :
    (weightedBiorthogonalDual Λ hΛ ξ A α hα_lt n : ℝ → ℂ)
      =ᵐ[volume.restrict (Set.Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ ((t ^ (-α) : ℝ) : ℂ) * interpTrigPoly Λ (ξ n.1) t :=
  (memLp_rpow_neg_mul_interpTrigPoly hΛ (ξ n.1) hα_lt).coeFn_toLp

private lemma inner_weightMulCLM_weightedBiorthogonalDual {M : ℕ} {Λ : Fin M → ℝ}
    (hΛ : Function.Injective Λ) {ξ : ℤ → ℝ} {r : ℤ → L2Unit} {A : Finset ℤ} {α : ℝ}
    (hα : 0 ≤ α) (hα_lt : α < (M : ℝ) + 1 / 2) (m : ℤ) (n : ↥((A : Set ℤ)ᶜ)) :
    ⟪weightMulCLM α hα (r m), weightedBiorthogonalDual Λ hΛ ξ A α hα_lt n⟫_ℂ =
      ⟪r m, expUnitLp (ξ n.1)⟫_ℂ +
        ∑ j : Fin M, (vandermondeInterpCoeff Λ (ξ n.1) j : ℂ) * ⟪r m, expUnitLp (Λ j)⟫_ℂ := by
  rw [weightedBiorthogonalDual_apply,
    inner_weightMulCLM_toLp_rpow_neg_mul hα (r m) _ (coeFn_expUnitLp_add_sum_vandermonde Λ (ξ n.1))
      (memLp_rpow_neg_mul_interpTrigPoly hΛ (ξ n.1) hα_lt),
    inner_add_right, inner_sum]
  exact congrArg _ (Finset.sum_congr rfl fun j _ ↦ inner_smul_right _ _ _)

private lemma isBiorthogonal_weightedSystem_of_forall_exists_mem {M : ℕ} {Λ : Fin M → ℝ}
    (hΛ : Function.Injective Λ) {ξ : ℤ → ℝ} {r : ℤ → L2Unit} {A : Finset ℤ} {α : ℝ}
    (hbio : InnerProductSpace.IsBiorthogonal ℂ (fun n : ℤ ↦ expUnitLp (ξ n)) r)
    (hΛ_mem : ∀ j : Fin M, ∃ m ∈ A, Λ j = ξ m) (hα : 0 ≤ α) (hα_lt : α < (M : ℝ) + 1 / 2) :
    InnerProductSpace.IsBiorthogonal ℂ (weightedSystem r A α hα)
      (weightedBiorthogonalDual Λ hΛ ξ A α hα_lt) := by
  rw [InnerProductSpace.isBiorthogonal_iff]; intro m n
  rw [weightedSystem_apply, inner_weightMulCLM_weightedBiorthogonalDual hΛ hα hα_lt m.1 n]
  have hsum_zero :
      ∑ j : Fin M, (vandermondeInterpCoeff Λ (ξ n.1) j : ℂ) * ⟪r m.1, expUnitLp (Λ j)⟫_ℂ = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    obtain ⟨k, hkA, hk_eq⟩ := hΛ_mem j
    have hmk : m.1 ≠ k := fun h_eq ↦ m.2 (h_eq ▸ hkA)
    rw [hk_eq, hbio.symm.inner_ne hmk, mul_zero]
  rw [hsum_zero, add_zero]; split_ifs with hmn
  · subst hmn; exact hbio.symm.inner_self m.1
  · exact hbio.symm.inner_ne (Subtype.ext_iff.ne.mp hmn)

/-- **Biorthogonality of `Fourier.weightedSystem` and its explicit dual family**. -/
theorem isBiorthogonal_weightedSystem {ξ : ℤ → ℝ} {r : ℤ → L2Unit} {A : Finset ℤ} {M : ℕ} {α : ℝ}
    (hξ : Function.Injective ξ)
    (hbio : InnerProductSpace.IsBiorthogonal ℂ (fun n : ℤ ↦ expUnitLp (ξ n)) r)
    (hA : A.card = M) (hα : 0 ≤ α) (hα_lt : α < (M : ℝ) + 1 / 2) :
    InnerProductSpace.IsBiorthogonal ℂ (weightedSystem r A α hα)
      (weightedBiorthogonalDual (excisedFreqs hξ A hA) (injective_excisedFreqs hξ A hA)
        ξ A α hα_lt) :=
  isBiorthogonal_weightedSystem_of_forall_exists_mem (injective_excisedFreqs hξ A hA) hbio
    (exists_mem_eq_excisedFreqs hξ A hA) hα hα_lt

/-- **Minimality of weighted excised dual exponential systems for $\alpha < M + 1/2$**. -/
theorem isMinimalFamily_weightedSystem_of_lt {ξ : ℤ → ℝ} {r : ℤ → L2Unit} {A : Finset ℤ}
    {M : ℕ} {α : ℝ} (hξ : Function.Injective ξ)
    (hbio : InnerProductSpace.IsBiorthogonal ℂ (fun n : ℤ ↦ expUnitLp (ξ n)) r)
    (hA : A.card = M) (hα : 0 ≤ α) (hα_lt : α < (M : ℝ) + 1 / 2) :
    InnerProductSpace.IsMinimalFamily ℂ (weightedSystem r A α hα) :=
  (isBiorthogonal_weightedSystem hξ hbio hA hα hα_lt).isMinimalFamily

/-- **Excised biorthogonal pairing identity**: for $m \in A$ with $\Lambda_j = \xi_m$ and
$n \in \mathbb{Z} \setminus A$, pairing `weightedBiorthogonalDual` at $n$ with $t^\alpha r_m$ gives
`vandermondeInterpCoeff Λ (ξ n.1) j`. -/
theorem inner_weightedBiorthogonalDual_weightMulCLM {M : ℕ} {Λ : Fin M → ℝ}
    (hΛ : Function.Injective Λ) {ξ : ℤ → ℝ} {r : ℤ → L2Unit} {A : Finset ℤ} {α : ℝ}
    (hbio : InnerProductSpace.IsBiorthogonal ℂ (fun n : ℤ ↦ expUnitLp (ξ n)) r)
    (hΛ_mem : ∀ i : Fin M, ∃ k ∈ A, Λ i = ξ k) (hα : 0 ≤ α) (hα_lt : α < (M : ℝ) + 1 / 2)
    {m : ℤ} (hm : m ∈ A) {j : Fin M} (hj : Λ j = ξ m) (n : ↥((A : Set ℤ)ᶜ)) :
    ⟪weightedBiorthogonalDual Λ hΛ ξ A α hα_lt n, weightMulCLM α hα (r m)⟫_ℂ =
      (vandermondeInterpCoeff Λ (ξ n.1) j : ℂ) := by
  have hmn : m ≠ n.1 := fun h_eq ↦ n.2 (h_eq ▸ hm)
  have hright : ⟪weightMulCLM α hα (r m), weightedBiorthogonalDual Λ hΛ ξ A α hα_lt n⟫_ℂ =
      (vandermondeInterpCoeff Λ (ξ n.1) j : ℂ) := by
    rw [inner_weightMulCLM_weightedBiorthogonalDual hΛ hα hα_lt m n,
      hbio.symm.inner_ne hmn, zero_add]
    have hsum : ∑ i : Fin M, (vandermondeInterpCoeff Λ (ξ n.1) i : ℂ) * ⟪r m, expUnitLp (Λ i)⟫_ℂ =
        ∑ i : Fin M, if i = j then (vandermondeInterpCoeff Λ (ξ n.1) j : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hij : i = j
      · subst hij; simp [hj, hbio.symm.inner_self m]
      · obtain ⟨k, _, hk_eq⟩ := hΛ_mem i
        have hmk : m ≠ k := fun h_eq ↦ hij (hΛ (hk_eq.trans (h_eq ▸ hj.symm)))
        simp [hij, hk_eq, hbio.symm.inner_ne hmk]
    rw [hsum, Finset.sum_ite_eq' Finset.univ j]; simp
  rw [← inner_conj_symm, hright, Complex.conj_ofReal]
end BiorthogonalDualAndMinimality

/-! ### Sharp necessity and exactness equivalence ($\alpha \in [M - 1/2, M + 1/2)$) -/

section NecessityAndExactness

/-- **Incompleteness for $\alpha < M - 1/2$**: when $M > 0$, $\xi$ is injective,
$(\{e^{i \xi_n t}\}, \{r_n\})$ is biorthogonal, $|A| = M$, and $0 \le \alpha < M - 1/2$,
$\{t^\alpha \cdot r_n\}_{n \in \mathbb{Z} \setminus A}$ is not complete in $L^2(0, 1)$. -/
theorem not_isCompleteFamily_weightedSystem_of_lt {ξ : ℤ → ℝ} {r : ℤ → L2Unit} {A : Finset ℤ}
    {M : ℕ} {α : ℝ} (hξ : Function.Injective ξ)
    (hbio : InnerProductSpace.IsBiorthogonal ℂ (fun n : ℤ ↦ expUnitLp (ξ n)) r)
    (hA : A.card = M) (hM : 0 < M) (hα : 0 ≤ α) (hα_lt : α < (M : ℝ) - 1 / 2) :
    ¬ InnerProductSpace.IsCompleteFamily ℂ (weightedSystem r A α hα) := by
  intro hc
  let Λ : Fin M → ℝ := excisedFreqs hξ A hA
  obtain ⟨a, _, _, hmem⟩ :=
    exists_real_coeff_trigPoly_vanish_pred hM (injective_excisedFreqs hξ A hA)
  obtain ⟨hw, hw_ne⟩ := hmem α hα_lt
  set w : L2Unit :=
    hw.toLp (fun t : ℝ ↦ ((t ^ (-α) : ℝ) : ℂ) * trigPoly Λ (fun j ↦ (a j : ℂ)) t)
  refine hw_ne (InnerProductSpace.isCompleteFamily_iff_forall_inner_eq_zero.mp hc w fun n ↦ ?_)
  let H_lp : L2Unit := ∑ j : Fin M, (a j : ℂ) • expUnitLp (Λ j)
  rw [weightedSystem_apply,
    inner_weightMulCLM_toLp_rpow_neg_mul hα (r n.1) H_lp
      (coeFn_sum_smul_expUnitLp Λ (fun j ↦ (a j : ℂ))) hw]
  dsimp only [H_lp]; rw [inner_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  obtain ⟨k, hkA, hk_eq⟩ := exists_mem_eq_excisedFreqs hξ A hA j
  have hnk : n.1 ≠ k := fun h_eq ↦ n.2 (h_eq ▸ hkA)
  change ⟪r n.1, (a j : ℂ) • expUnitLp (excisedFreqs hξ A hA j)⟫_ℂ = 0
  rw [inner_smul_right, hk_eq, hbio.symm.inner_ne hnk, mul_zero]

/-- **Failure of minimality for $\alpha \ge M + 1/2$**: if $\{e^{i \xi_n t}\}_{n \in \mathbb{Z}}$
is a Hilbert Schauder basis of $L^2(0, 1)$ along a nontrivial filter $L \le \mathrm{atTop}$ with
biorthogonal partner $\{r_n\}_{n \in \mathbb{Z}}$, $|A| = M$, and $\alpha \ge M + 1/2$
($\alpha \ge 0$), then $\{t^\alpha \cdot r_n\}_{n \in \mathbb{Z} \setminus A}$ is not minimal. -/
theorem not_isMinimalFamily_weightedSystem_of_ge {L : SummationFilter ℤ} [L.NeBot] [L.LeAtTop]
    {ξ : ℤ → ℝ} {r : ℤ → L2Unit} {A : Finset ℤ} {M : ℕ} {α : ℝ}
    (hb : InnerProductSpace.IsHilbertSchauderBasis ℂ L (fun n : ℤ ↦ expUnitLp (ξ n)))
    (hbio : InnerProductSpace.IsBiorthogonal ℂ (fun n : ℤ ↦ expUnitLp (ξ n)) r)
    (hA : A.card = M) (hα : 0 ≤ α) (hα_ge : (M : ℝ) + 1 / 2 ≤ α) :
    ¬ InnerProductSpace.IsMinimalFamily ℂ (weightedSystem r A α hα) := by
  classical
  intro hm
  obtain ⟨τ, hτ⟩ := Infinite.exists_notMem_finset A
  let C : Finset ℤ := insert τ A
  have hC : C.card = M + 1 := by rw [Finset.card_insert_of_notMem hτ, hA]
  have hcomp_C := isCompleteFamily_weightedSystem_of_le hb hbio hC hα (by push_cast; linarith)
  let i₀ : ↥((A : Set ℤ)ᶜ) := ⟨τ, hτ⟩
  have hsub : Set.range (weightedSystem r C α hα) ⊆
      weightedSystem r A α hα '' {j : ↥((A : Set ℤ)ᶜ) | j ≠ i₀} := by
    rintro _ ⟨k, rfl⟩
    have hk_not_C : k.1 ∉ C := k.2
    rw [Finset.mem_insert, not_or] at hk_not_C
    exact ⟨⟨k.1, hk_not_C.2⟩, fun h_eq ↦ hk_not_C.1 (congrArg Subtype.val h_eq), rfl⟩
  have htop : (Submodule.span ℂ
      (weightedSystem r A α hα '' {j : ↥((A : Set ℤ)ᶜ) | j ≠ i₀})).topologicalClosure = ⊤ :=
    top_unique <| by
      rw [← InnerProductSpace.isCompleteFamily_iff_topologicalClosure_eq_top.mp hcomp_C]
      exact Submodule.topologicalClosure_mono (Submodule.span_mono hsub)
  refine InnerProductSpace.isMinimalFamily_iff.mp hm i₀ ?_
  rw [htop]; exact Submodule.mem_top

/-- Completeness characterization for `weightedSystem` along $L \le \mathrm{atTop}$ ($M > 0$). -/
theorem isCompleteFamily_weightedSystem_iff_of_isBiorthogonal
    {L : SummationFilter ℤ} [L.NeBot] [L.LeAtTop] {ξ : ℤ → ℝ} {r : ℤ → L2Unit} {A : Finset ℤ}
    {M : ℕ} {α : ℝ} (hb : InnerProductSpace.IsHilbertSchauderBasis ℂ L (fun n ↦ expUnitLp (ξ n)))
    (hbio : InnerProductSpace.IsBiorthogonal ℂ (fun n ↦ expUnitLp (ξ n)) r)
    (hA : A.card = M) (hM : 0 < M) (hα : 0 ≤ α) :
    InnerProductSpace.IsCompleteFamily ℂ (weightedSystem r A α hα) ↔ (M : ℝ) - 1 / 2 ≤ α :=
  ⟨fun hc ↦ le_of_not_gt fun hlt ↦ not_isCompleteFamily_weightedSystem_of_lt
      (injective_of_isMinimalFamily_expUnitLp hb.isExactFamily.isMinimalFamily)
      hbio hA hM hα hlt hc,
    isCompleteFamily_weightedSystem_of_le hb hbio hA hα⟩

/-- Minimality characterization for `weightedSystem` along $L \le \mathrm{atTop}$. -/
theorem isMinimalFamily_weightedSystem_iff_of_isBiorthogonal
    {L : SummationFilter ℤ} [L.NeBot] [L.LeAtTop] {ξ : ℤ → ℝ} {r : ℤ → L2Unit} {A : Finset ℤ}
    {M : ℕ} {α : ℝ} (hb : InnerProductSpace.IsHilbertSchauderBasis ℂ L (fun n ↦ expUnitLp (ξ n)))
    (hbio : InnerProductSpace.IsBiorthogonal ℂ (fun n ↦ expUnitLp (ξ n)) r)
    (hA : A.card = M) (hα : 0 ≤ α) :
    InnerProductSpace.IsMinimalFamily ℂ (weightedSystem r A α hα) ↔ α < (M : ℝ) + 1 / 2 :=
  ⟨fun hm ↦ lt_of_not_ge fun hge ↦ not_isMinimalFamily_weightedSystem_of_ge hb hbio hA hα hge hm,
    isMinimalFamily_weightedSystem_of_lt
      (injective_of_isMinimalFamily_expUnitLp hb.isExactFamily.isMinimalFamily) hbio hA hα⟩

/-- Exactness characterization for `weightedSystem` along $L \le \mathrm{atTop}$ ($M > 0$). -/
theorem isExactFamily_weightedSystem_iff_of_isBiorthogonal
    {L : SummationFilter ℤ} [L.NeBot] [L.LeAtTop] {ξ : ℤ → ℝ} {r : ℤ → L2Unit} {A : Finset ℤ}
    {M : ℕ} {α : ℝ} (hb : InnerProductSpace.IsHilbertSchauderBasis ℂ L (fun n ↦ expUnitLp (ξ n)))
    (hbio : InnerProductSpace.IsBiorthogonal ℂ (fun n ↦ expUnitLp (ξ n)) r)
    (hA : A.card = M) (hM : 0 < M) (hα : 0 ≤ α) :
    InnerProductSpace.IsExactFamily ℂ (weightedSystem r A α hα) ↔
      α ∈ Set.Ico ((M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2) := by
  rw [InnerProductSpace.isExactFamily_iff,
    isCompleteFamily_weightedSystem_iff_of_isBiorthogonal hb hbio hA hM hα,
    isMinimalFamily_weightedSystem_iff_of_isBiorthogonal hb hbio hA hα, Set.mem_Ico]

/-- **Completeness characterization for `weightedSystem`** (`SummationFilter.conditional ℤ`). -/
theorem isCompleteFamily_weightedSystem_iff {ξ : ℤ → ℝ} {r : ℤ → L2Unit} {A : Finset ℤ}
    {M : ℕ} {α : ℝ}
    (hb : InnerProductSpace.IsHilbertSchauderBasis ℂ (SummationFilter.conditional ℤ)
      (fun n : ℤ ↦ expUnitLp (ξ n)))
    (hr : InnerProductSpace.IsDualHilbertSchauderBasis ℂ (SummationFilter.conditional ℤ)
      (fun n : ℤ ↦ expUnitLp (ξ n)) r) (hA : A.card = M) (hM : 0 < M) (hα : 0 ≤ α) :
    InnerProductSpace.IsCompleteFamily ℂ (weightedSystem r A α hα) ↔ (M : ℝ) - 1 / 2 ≤ α :=
  isCompleteFamily_weightedSystem_iff_of_isBiorthogonal hb hr.isBiorthogonal hA hM hα

/-- **Minimality characterization for `weightedSystem`** (`SummationFilter.conditional ℤ`). -/
theorem isMinimalFamily_weightedSystem_iff {ξ : ℤ → ℝ} {r : ℤ → L2Unit} {A : Finset ℤ}
    {M : ℕ} {α : ℝ}
    (hb : InnerProductSpace.IsHilbertSchauderBasis ℂ (SummationFilter.conditional ℤ)
      (fun n : ℤ ↦ expUnitLp (ξ n)))
    (hr : InnerProductSpace.IsDualHilbertSchauderBasis ℂ (SummationFilter.conditional ℤ)
      (fun n : ℤ ↦ expUnitLp (ξ n)) r) (hA : A.card = M) (hα : 0 ≤ α) :
    InnerProductSpace.IsMinimalFamily ℂ (weightedSystem r A α hα) ↔ α < (M : ℝ) + 1 / 2 :=
  isMinimalFamily_weightedSystem_iff_of_isBiorthogonal hb hr.isBiorthogonal hA hα

/-- **Exactness characterization for `weightedSystem`** (`SummationFilter.conditional ℤ`). -/
theorem isExactFamily_weightedSystem_iff {ξ : ℤ → ℝ} {r : ℤ → L2Unit} {A : Finset ℤ}
    {M : ℕ} {α : ℝ}
    (hb : InnerProductSpace.IsHilbertSchauderBasis ℂ (SummationFilter.conditional ℤ)
      (fun n : ℤ ↦ expUnitLp (ξ n)))
    (hr : InnerProductSpace.IsDualHilbertSchauderBasis ℂ (SummationFilter.conditional ℤ)
      (fun n : ℤ ↦ expUnitLp (ξ n)) r) (hA : A.card = M) (hM : 0 < M) (hα : 0 ≤ α) :
    InnerProductSpace.IsExactFamily ℂ (weightedSystem r A α hα) ↔
      α ∈ Set.Ico ((M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2) :=
  isExactFamily_weightedSystem_iff_of_isBiorthogonal hb hr.isBiorthogonal hA hM hα

end NecessityAndExactness

/-! ### Non-Riesz-basis and non-frame theorems -/

section NonRieszAndNonFrame

private lemma exists_isBiorthogonal_and_cofinite_le_norm_inner
    {L : SummationFilter ℤ} [L.NeBot] [L.LeAtTop] {ξ : ℤ → ℝ} {r : ℤ → L2Unit} {A : Finset ℤ}
    {M : ℕ} {α : ℝ} (hb : InnerProductSpace.IsHilbertSchauderBasis ℂ L (fun n ↦ expUnitLp (ξ n)))
    (hbio : InnerProductSpace.IsBiorthogonal ℂ (fun n ↦ expUnitLp (ξ n)) r)
    (hA : A.card = M) (hM : 0 < M) (hα : 0 ≤ α) (hα_lt : α < (M : ℝ) + 1 / 2) :
    ∃ (g : ↥((A : Set ℤ)ᶜ) → L2Unit) (x : L2Unit) (δ : ℝ),
      0 < δ ∧ InnerProductSpace.IsBiorthogonal ℂ (weightedSystem r A α hα) g ∧
      ∀ᶠ n : ↥((A : Set ℤ)ᶜ) in Filter.cofinite, δ ≤ ‖⟪g n, x⟫_ℂ‖ := by
  have hξ := injective_of_isMinimalFamily_expUnitLp hb.isExactFamily.isMinimalFamily
  have hr_comp := isCompleteFamily_of_isHilbertSchauderBasis_isBiorthogonal hb hbio
  let Λ : Fin M → ℝ := excisedFreqs hξ A hA
  have hΛ : Function.Injective Λ := injective_excisedFreqs hξ A hA
  obtain ⟨m, hmA⟩ := Finset.card_pos.mp (hA ▸ hM)
  obtain ⟨j, hj⟩ := exists_excisedFreqs_eq hξ A hA hmA
  obtain ⟨δ, hδ_pos, R, _, hbound⟩ := exists_pos_vandermondeInterpCoeff_lower_bound hM hΛ
  refine ⟨weightedBiorthogonalDual Λ hΛ ξ A α hα_lt, weightMulCLM α hα (r m), δ, hδ_pos,
    isBiorthogonal_weightedSystem hξ hbio hA hα hα_lt, ?_⟩
  have hev_Z : ∀ᶠ k : ℤ in Filter.cofinite, max R 1 ≤ |ξ k| :=
    (Filter.tendsto_atTop.mp
      (tendsto_abs_cofinite_atTop_of_isBiorthogonal_expUnitLp hbio hr_comp)) (max R 1)
  refine (Subtype.coe_injective.tendsto_cofinite.eventually hev_Z).mono fun n hn ↦ ?_
  have hinner := inner_weightedBiorthogonalDual_weightMulCLM hΛ hbio
    (exists_mem_eq_excisedFreqs hξ A hA) hα hα_lt hmA hj n
  rw [hinner, Complex.norm_real, Real.norm_eq_abs]
  calc δ = δ * 1 := (mul_one δ).symm
    _ ≤ δ * |ξ n.1| ^ (M - 1) :=
        mul_le_mul_of_nonneg_left (one_le_pow₀ ((le_max_right R 1).trans hn)) hδ_pos.le
    _ ≤ |vandermondeInterpCoeff Λ (ξ n.1) j| := hbound (ξ n.1) ((le_max_left R 1).trans hn) j

/-- For any Hilbert Schauder basis $\{e^{i \xi_n t}\}$ along $L \le \mathrm{atTop}$ with
biorthogonal partner $\{r_n\}$, $|A| = M > 0$, and $0 \le \alpha < M + 1/2$,
`weightedSystem r A α hα` is not a Riesz basis of $L^2(0, 1)$. -/
theorem not_isRieszBasis_weightedSystem_of_lt {L : SummationFilter ℤ} [L.NeBot] [L.LeAtTop]
    {ξ : ℤ → ℝ} {r : ℤ → L2Unit} {A : Finset ℤ} {M : ℕ} {α : ℝ}
    (hb : InnerProductSpace.IsHilbertSchauderBasis ℂ L (fun n : ℤ ↦ expUnitLp (ξ n)))
    (hbio : InnerProductSpace.IsBiorthogonal ℂ (fun n : ℤ ↦ expUnitLp (ξ n)) r)
    (hA : A.card = M) (hM : 0 < M) (hα : 0 ≤ α) (hα_lt : α < (M : ℝ) + 1 / 2) (pA pB : ℝ) :
    ¬ InnerProductSpace.IsRieszBasis ℂ (weightedSystem r A α hα) pA pB := by
  intro hrb
  obtain ⟨g, x, δ, hδ_pos, hbio_w, hev_lb⟩ :=
    exists_isBiorthogonal_and_cofinite_le_norm_inner hb hbio hA hM hα hα_lt
  obtain ⟨p, _, hp_pos, _, hp_lt⟩ := hrb.exists_pos_lt_norm_lt
  have ht0 := hrb.tendsto_norm_inner_mul_norm_cofinite hbio_w x
  have hev_ub : ∀ᶠ n : ↥((A : Set ℤ)ᶜ) in Filter.cofinite,
      ‖⟪g n, x⟫_ℂ‖ * ‖weightedSystem r A α hα n‖ < δ * p := by
    refine ((Metric.tendsto_nhds.mp ht0) (δ * p) (mul_pos hδ_pos hp_pos)).mono fun n hn ↦ ?_
    rwa [Real.dist_0_eq_abs, abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] at hn
  have : Infinite ↥((A : Set ℤ)ᶜ) := A.finite_toSet.infinite_compl.to_subtype
  obtain ⟨n, hlb, hub⟩ := (hev_lb.and hev_ub).exists
  linarith [mul_le_mul hlb (hp_lt n).1.le hp_pos.le (norm_nonneg _)]

/-- For any Hilbert Schauder basis $\{e^{i \xi_n t}\}$ along $L \le \mathrm{atTop}$ with
biorthogonal partner $\{r_n\}$, $|A| = M > 0$, and $0 \le \alpha < M + 1/2$,
`weightedSystem r A α hα` is not a Hilbert frame of $L^2(0, 1)$. -/
theorem not_isHilbertFrame_weightedSystem_of_lt {L : SummationFilter ℤ} [L.NeBot] [L.LeAtTop]
    {ξ : ℤ → ℝ} {r : ℤ → L2Unit} {A : Finset ℤ} {M : ℕ} {α : ℝ}
    (hb : InnerProductSpace.IsHilbertSchauderBasis ℂ L (fun n : ℤ ↦ expUnitLp (ξ n)))
    (hbio : InnerProductSpace.IsBiorthogonal ℂ (fun n : ℤ ↦ expUnitLp (ξ n)) r)
    (hA : A.card = M) (hM : 0 < M) (hα : 0 ≤ α) (hα_lt : α < (M : ℝ) + 1 / 2) (pA pB : ℝ) :
    ¬ InnerProductSpace.IsHilbertFrame ℂ (weightedSystem r A α hα) pA pB := fun hf ↦
  not_isRieszBasis_weightedSystem_of_lt hb hbio hA hM hα hα_lt pA pB
    (hf.isRieszBasis_of_isMinimalFamily (isMinimalFamily_weightedSystem_of_lt
      (injective_of_isMinimalFamily_expUnitLp hb.isExactFamily.isMinimalFamily) hbio hA hα hα_lt))

/-- **Non-Riesz-basicity of exact weighted excised dual exponential systems**. -/
theorem not_isRieszBasis_weightedSystem {ξ : ℤ → ℝ} {r : ℤ → L2Unit} {A : Finset ℤ} {M : ℕ} {α : ℝ}
    (hb : InnerProductSpace.IsHilbertSchauderBasis ℂ (SummationFilter.conditional ℤ)
      (fun n : ℤ ↦ expUnitLp (ξ n)))
    (hr : InnerProductSpace.IsDualHilbertSchauderBasis ℂ (SummationFilter.conditional ℤ)
      (fun n : ℤ ↦ expUnitLp (ξ n)) r)
    (hA : A.card = M) (hM : 0 < M) (hα : 0 ≤ α)
    (hα_mem : α ∈ Set.Ico ((M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2)) (pA pB : ℝ) :
    ¬ InnerProductSpace.IsRieszBasis ℂ (weightedSystem r A α hα) pA pB :=
  not_isRieszBasis_weightedSystem_of_lt hb hr.isBiorthogonal hA hM hα hα_mem.2 pA pB

/-- **Non-frame property of exact weighted excised dual exponential systems**. -/
theorem not_isHilbertFrame_weightedSystem {ξ : ℤ → ℝ} {r : ℤ → L2Unit} {A : Finset ℤ}
    {M : ℕ} {α : ℝ}
    (hb : InnerProductSpace.IsHilbertSchauderBasis ℂ (SummationFilter.conditional ℤ)
      (fun n : ℤ ↦ expUnitLp (ξ n)))
    (hr : InnerProductSpace.IsDualHilbertSchauderBasis ℂ (SummationFilter.conditional ℤ)
      (fun n : ℤ ↦ expUnitLp (ξ n)) r)
    (hA : A.card = M) (hM : 0 < M) (hα : 0 ≤ α)
    (hα_mem : α ∈ Set.Ico ((M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2)) (pA pB : ℝ) :
    ¬ InnerProductSpace.IsHilbertFrame ℂ (weightedSystem r A α hα) pA pB :=
  not_isHilbertFrame_weightedSystem_of_lt hb hr.isBiorthogonal hA hM hα hα_mem.2 pA pB

end NonRieszAndNonFrame

/-! ### Weighted trigonometric system, main theorem, examples, and Kadec witness -/

section TrigonometricAndMainTheorem

private lemma isHilbertSchauderBasis_trigExpUnitLp {L : SummationFilter ℤ} [L.NeBot] [L.LeAtTop] :
    InnerProductSpace.IsHilbertSchauderBasis ℂ L (fun n : ℤ ↦ expUnitLp (2 * Real.pi * (n : ℝ))) :=
  by
  have hb := trigHilbertBasis.isHilbertSchauderBasis (L := L)
  rwa [coe_trigHilbertBasis, (funext trigExpUnitLp_def : trigExpUnitLp = _)] at hb

private lemma isDualHilbertSchauderBasis_trigExpUnitLp
    {L : SummationFilter ℤ} [L.NeBot] [L.LeAtTop] :
    InnerProductSpace.IsDualHilbertSchauderBasis ℂ L
      (fun n : ℤ ↦ expUnitLp (2 * Real.pi * (n : ℝ))) trigExpUnitLp := by
  have hd := trigHilbertBasis.isDualHilbertSchauderBasis_self (L := L)
  rw [coe_trigHilbertBasis] at hd
  exact (funext trigExpUnitLp_def : trigExpUnitLp = _) ▸ hd

/-- For $\alpha > 0$ and $n \in \mathbb{Z}$, $\|t^\alpha e^{2\pi i n t}\|_{L^2(0, 1)} \neq 1$. -/
theorem norm_weightMulCLM_trigExpUnitLp_ne_one {α : ℝ} (hα : 0 < α) (n : ℤ) :
    ‖weightMulCLM α hα.le (trigExpUnitLp n)‖ ≠ 1 := fun h1 ↦ by
  have hsq := norm_weightMulCLM_trigExpUnitLp_sq α hα.le n
  rw [h1, one_pow] at hsq; linarith [inv_eq_one.mp hsq.symm]

/-- Completeness characterization for `Fourier.weightedTrigSystem` when $|A| = M > 0$. -/
theorem isCompleteFamily_weightedTrigSystem_iff {A : Finset ℤ} {M : ℕ} {α : ℝ}
    (hA : A.card = M) (hM : 0 < M) (hα : 0 ≤ α) :
    InnerProductSpace.IsCompleteFamily ℂ (weightedTrigSystem A α hα) ↔ (M : ℝ) - 1 / 2 ≤ α :=
  weightedTrigSystem_def A α hα ▸ isCompleteFamily_weightedSystem_iff
    isHilbertSchauderBasis_trigExpUnitLp isDualHilbertSchauderBasis_trigExpUnitLp hA hM hα

/-- Minimality characterization for `Fourier.weightedTrigSystem` when $|A| = M$. -/
theorem isMinimalFamily_weightedTrigSystem_iff {A : Finset ℤ} {M : ℕ} {α : ℝ}
    (hA : A.card = M) (hα : 0 ≤ α) :
    InnerProductSpace.IsMinimalFamily ℂ (weightedTrigSystem A α hα) ↔ α < (M : ℝ) + 1 / 2 :=
  weightedTrigSystem_def A α hα ▸ isMinimalFamily_weightedSystem_iff
    isHilbertSchauderBasis_trigExpUnitLp isDualHilbertSchauderBasis_trigExpUnitLp hA hα

/-- Exactness characterization for `Fourier.weightedTrigSystem` when $|A| = M > 0$. -/
theorem isExactFamily_weightedTrigSystem_iff {A : Finset ℤ} {M : ℕ} {α : ℝ}
    (hA : A.card = M) (hM : 0 < M) (hα : 0 ≤ α) :
    InnerProductSpace.IsExactFamily ℂ (weightedTrigSystem A α hα) ↔
      α ∈ Set.Ico ((M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2) :=
  weightedTrigSystem_def A α hα ▸ isExactFamily_weightedSystem_iff
    isHilbertSchauderBasis_trigExpUnitLp isDualHilbertSchauderBasis_trigExpUnitLp hA hM hα

/-- Exact `Fourier.weightedTrigSystem` is not a Riesz basis of $L^2(0, 1)$. -/
theorem not_isRieszBasis_weightedTrigSystem {A : Finset ℤ} {M : ℕ} {α : ℝ}
    (hA : A.card = M) (hM : 0 < M) (hα : 0 ≤ α)
    (hα_mem : α ∈ Set.Ico ((M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2)) (pA pB : ℝ) :
    ¬ InnerProductSpace.IsRieszBasis ℂ (weightedTrigSystem A α hα) pA pB :=
  weightedTrigSystem_def A α hα ▸ not_isRieszBasis_weightedSystem
    isHilbertSchauderBasis_trigExpUnitLp isDualHilbertSchauderBasis_trigExpUnitLp hA hM hα hα_mem
    pA pB

/-- Exact `Fourier.weightedTrigSystem` is not a Hilbert frame of $L^2(0, 1)$. -/
theorem not_isHilbertFrame_weightedTrigSystem {A : Finset ℤ} {M : ℕ} {α : ℝ}
    (hA : A.card = M) (hM : 0 < M) (hα : 0 ≤ α)
    (hα_mem : α ∈ Set.Ico ((M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2)) (pA pB : ℝ) :
    ¬ InnerProductSpace.IsHilbertFrame ℂ (weightedTrigSystem A α hα) pA pB :=
  weightedTrigSystem_def A α hα ▸ not_isHilbertFrame_weightedSystem
    isHilbertSchauderBasis_trigExpUnitLp isDualHilbertSchauderBasis_trigExpUnitLp hA hM hα hα_mem
    pA pB

private lemma norm_weightedTrigSystem_eq_zero_mode (A : Finset ℤ) (α : ℝ) (hα : 0 ≤ α)
    (n : ↥((A : Set ℤ)ᶜ)) :
    ‖weightedTrigSystem A α hα n‖ = ‖weightMulCLM α hα (trigExpUnitLp 0)‖ := by
  have hsq : ‖weightedTrigSystem A α hα n‖ ^ 2 = ‖weightMulCLM α hα (trigExpUnitLp 0)‖ ^ 2 := by
    rw [weightedTrigSystem_apply, norm_weightMulCLM_trigExpUnitLp_sq,
      norm_weightMulCLM_trigExpUnitLp_sq]
  nlinarith [norm_nonneg (weightedTrigSystem A α hα n),
    norm_nonneg (weightMulCLM α hα (trigExpUnitLp 0))]

/-- **Non-Schauder-basicity of the exact weighted trigonometric system (two-sided conditional
summation on $\mathbb{Z} \setminus A$)**. -/
theorem not_isHilbertSchauderBasis_weightedTrigSystem {A : Finset ℤ} {M : ℕ} {α : ℝ}
    (hA : A.card = M) (hM : 0 < M) (hα : 0 ≤ α)
    (hα_mem : α ∈ Set.Ico ((M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2)) :
    ¬ InnerProductSpace.IsHilbertSchauderBasis ℂ
      ((SummationFilter.conditional ℤ).comap (Function.Embedding.subtype (· ∈ (A : Set ℤ)ᶜ)))
      (weightedTrigSystem A α hα) := by
  intro hbs
  obtain ⟨g, x, δ, hδ_pos, hbio_w, hev_lb⟩ :=
    exists_isBiorthogonal_and_cofinite_le_norm_inner
      (isHilbertSchauderBasis_trigExpUnitLp (L := SummationFilter.conditional ℤ))
      (isDualHilbertSchauderBasis_trigExpUnitLp (L := SummationFilter.conditional ℤ)).isBiorthogonal
      hA hM hα hα_mem.2
  rw [← weightedTrigSystem_def] at hbio_w
  have ht0 := hbs.tendsto_norm_inner_mul_norm_comap_int hbio_w (by simp) x
  set c : ℝ := ‖weightMulCLM α hα (trigExpUnitLp 0)‖
  have hc_pos : 0 < c := norm_weightMulCLM_trigExpUnitLp_pos α hα 0
  obtain ⟨s, hs_atTop, hs_sub⟩ := Filter.mem_comap.mp
    ((Metric.tendsto_nhds.mp ht0) (δ * c) (mul_pos hδ_pos hc_pos))
  have hB_fin := (Filter.eventually_cofinite.mp hev_lb).image Subtype.val
  have hev_out : ((A : Set ℤ) ∪ Subtype.val '' {n : ↥((A : Set ℤ)ᶜ) | ¬ δ ≤ ‖⟪g n, x⟫_ℂ‖})ᶜ ∈
      (atTop : Filter ℤ) :=
    Filter.atTop_le_cofinite (A.finite_toSet.union hB_fin).compl_mem_cofinite
  obtain ⟨k, hk_s, hk_out⟩ := Filter.nonempty_of_mem (Filter.inter_mem hs_atTop hev_out)
  rw [Set.mem_compl_iff, Set.mem_union, not_or] at hk_out
  let n : ↥((A : Set ℤ)ᶜ) := ⟨k, hk_out.1⟩
  have hlb : δ ≤ ‖⟪g n, x⟫_ℂ‖ := by by_contra hnot; exact hk_out.2 ⟨n, hnot, rfl⟩
  have hub : ‖⟪g n, x⟫_ℂ‖ * ‖weightedTrigSystem A α hα n‖ < δ * c := by
    simpa only [Set.mem_ofPred_eq, Real.dist_0_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using hs_sub hk_s
  rw [norm_weightedTrigSystem_eq_zero_mode A α hα n] at hub
  linarith [mul_le_mul_of_nonneg_right hlb hc_pos.le]

/-- **Non-Schauder-basicity of the exact weighted trigonometric system under arbitrary
$\mathbb{N}$-enumerations** $\sigma : \mathbb{N} \simeq \mathbb{Z} \setminus A$. -/
theorem not_isHilbertSchauderBasis_weightedTrigSystem_nat {A : Finset ℤ} {M : ℕ} {α : ℝ}
    (hA : A.card = M) (hM : 0 < M) (hα : 0 ≤ α)
    (hα_mem : α ∈ Set.Ico ((M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2)) (σ : ℕ ≃ ↥((A : Set ℤ)ᶜ)) :
    ¬ InnerProductSpace.IsHilbertSchauderBasis ℂ (SummationFilter.conditional ℕ)
      (weightedTrigSystem A α hα ∘ σ) := by
  intro hbs
  obtain ⟨g, x, δ, hδ_pos, hbio_w, hev_lb⟩ :=
    exists_isBiorthogonal_and_cofinite_le_norm_inner
      (isHilbertSchauderBasis_trigExpUnitLp (L := SummationFilter.conditional ℤ))
      (isDualHilbertSchauderBasis_trigExpUnitLp (L := SummationFilter.conditional ℤ)).isBiorthogonal
      hA hM hα hα_mem.2
  rw [← weightedTrigSystem_def] at hbio_w
  have hbio_σ : InnerProductSpace.IsBiorthogonal ℂ (weightedTrigSystem A α hα ∘ σ) (g ∘ σ) := by
    rw [InnerProductSpace.isBiorthogonal_iff]; intro k₁ k₂; simp only [Function.comp_apply]
    split_ifs with hk
    · subst hk; exact hbio_w.inner_self (σ k₁)
    · exact hbio_w.inner_ne (σ.injective.ne hk)
  have ht0 := hbs.tendsto_norm_inner_mul_norm_nat hbio_σ x
  set c : ℝ := ‖weightMulCLM α hα (trigExpUnitLp 0)‖
  have hc_pos : 0 < c := norm_weightMulCLM_trigExpUnitLp_pos α hα 0
  have hev_ub : ∀ᶠ k : ℕ in atTop,
      ‖⟪g (σ k), x⟫_ℂ‖ * ‖weightedTrigSystem A α hα (σ k)‖ < δ * c := by
    refine ((Metric.tendsto_nhds.mp ht0) (δ * c) (mul_pos hδ_pos hc_pos)).mono fun k hk ↦ ?_
    simpa only [Function.comp_apply, Real.dist_0_eq_abs,
      abs_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))] using hk
  have hev_lb_nat : ∀ᶠ k : ℕ in atTop, δ ≤ ‖⟪g (σ k), x⟫_ℂ‖ :=
    Nat.cofinite_eq_atTop ▸ σ.injective.tendsto_cofinite.eventually hev_lb
  obtain ⟨k, hub, hlb⟩ := (hev_ub.and hev_lb_nat).exists
  rw [norm_weightedTrigSystem_eq_zero_mode A α hα (σ k)] at hub
  linarith [mul_le_mul_of_nonneg_right hlb hc_pos.le]

/-- **Main theorem for general dual exponential Schauder bases**: for an exponential Schauder basis
$\{e^{i \xi_n t}\}_{n \in \mathbb{Z}}$ of $L^2(0, 1)$ along `SummationFilter.conditional ℤ` with
dual Schauder basis $\{r_n\}_{n \in \mathbb{Z}}$, $|A| = M > 0$, and $\alpha \ge 0$,
$\{t^\alpha \cdot r_n\}_{n \in \mathbb{Z} \setminus A}$ is exact iff
$\alpha \in [M - 1/2, M + 1/2)$, and for such $\alpha$ it is neither a Riesz basis nor a frame. -/
theorem weightedSystem_exact_and_not_rieszBasis_and_not_frame
    {ξ : ℤ → ℝ} {r : ℤ → L2Unit} {A : Finset ℤ} {M : ℕ} {α : ℝ}
    (hb : InnerProductSpace.IsHilbertSchauderBasis ℂ (SummationFilter.conditional ℤ)
      (fun n : ℤ ↦ expUnitLp (ξ n)))
    (hr : InnerProductSpace.IsDualHilbertSchauderBasis ℂ (SummationFilter.conditional ℤ)
      (fun n : ℤ ↦ expUnitLp (ξ n)) r) (hA : A.card = M) (hM : 0 < M) (hα : 0 ≤ α) :
    (InnerProductSpace.IsExactFamily ℂ (weightedSystem r A α hα) ↔
      α ∈ Set.Ico ((M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2)) ∧
    (α ∈ Set.Ico ((M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2) →
      (∀ pA pB : ℝ, ¬ InnerProductSpace.IsRieszBasis ℂ (weightedSystem r A α hα) pA pB) ∧
      (∀ pA pB : ℝ, ¬ InnerProductSpace.IsHilbertFrame ℂ (weightedSystem r A α hα) pA pB)) :=
  ⟨isExactFamily_weightedSystem_iff hb hr hA hM hα,
    fun hα_mem ↦ ⟨not_isRieszBasis_weightedSystem hb hr hA hM hα hα_mem,
      not_isHilbertFrame_weightedSystem hb hr hA hM hα hα_mem⟩⟩

/-- **Main theorem for the weighted trigonometric system**: for $|A| = M > 0$ and $\alpha \ge 0$,
$\{t^\alpha \cdot e^{2\pi i n t}\}_{n \in \mathbb{Z} \setminus A}$ is exact in $L^2(0, 1)$ iff
$\alpha \in [M - 1/2, M + 1/2)$, and for such $\alpha$ it is not a Schauder basis (neither under
two-sided conditional summation on $\mathbb{Z} \setminus A$ nor under any $\mathbb{N}$-ordering). -/
theorem weightedTrigSystem_exact_and_not_schauderBasis
    {A : Finset ℤ} {M : ℕ} {α : ℝ} (hA : A.card = M) (hM : 0 < M) (hα : 0 ≤ α) :
    (InnerProductSpace.IsExactFamily ℂ (weightedTrigSystem A α hα) ↔
      α ∈ Set.Ico ((M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2)) ∧
    (α ∈ Set.Ico ((M : ℝ) - 1 / 2) ((M : ℝ) + 1 / 2) →
      ¬ InnerProductSpace.IsHilbertSchauderBasis ℂ
        ((SummationFilter.conditional ℤ).comap (Function.Embedding.subtype (· ∈ (A : Set ℤ)ᶜ)))
        (weightedTrigSystem A α hα) ∧
      (∀ σ : ℕ ≃ ↥((A : Set ℤ)ᶜ),
        ¬ InnerProductSpace.IsHilbertSchauderBasis ℂ (SummationFilter.conditional ℕ)
          (weightedTrigSystem A α hα ∘ σ))) :=
  ⟨isExactFamily_weightedTrigSystem_iff hA hM hα,
    fun hα_mem ↦ ⟨not_isHilbertSchauderBasis_weightedTrigSystem hA hM hα hα_mem,
      not_isHilbertSchauderBasis_weightedTrigSystem_nat hA hM hα hα_mem⟩⟩

/-- Single-mode excision (`|A| = 1`): exact iff $1/2 \le \alpha < 3/2$, never a Schauder basis. -/
theorem weightedTrigSystem_card_eq_one {A : Finset ℤ} {α : ℝ} (hA : A.card = 1) (hα : 0 ≤ α) :
    (InnerProductSpace.IsExactFamily ℂ (weightedTrigSystem A α hα) ↔ 1 / 2 ≤ α ∧ α < 3 / 2) ∧
    (1 / 2 ≤ α ∧ α < 3 / 2 → ¬ InnerProductSpace.IsHilbertSchauderBasis ℂ
      ((SummationFilter.conditional ℤ).comap (Function.Embedding.subtype (· ∈ (A : Set ℤ)ᶜ)))
      (weightedTrigSystem A α hα)) := by
  have hmem : α ∈ Set.Ico ((1 : ℕ) - (1 / 2 : ℝ)) ((1 : ℕ) + (1 / 2 : ℝ)) ↔
      1 / 2 ≤ α ∧ α < 3 / 2 := by rw [Set.mem_Ico]; norm_num
  exact ⟨(isExactFamily_weightedTrigSystem_iff hA zero_lt_one hα).trans hmem,
    fun h ↦ not_isHilbertSchauderBasis_weightedTrigSystem hA zero_lt_one hα (hmem.mpr h)⟩

/-- Two-mode excision (`|A| = 2`): exact iff $3/2 \le \alpha < 5/2$, never a Schauder basis. -/
theorem weightedTrigSystem_card_eq_two {A : Finset ℤ} {α : ℝ} (hA : A.card = 2) (hα : 0 ≤ α) :
    (InnerProductSpace.IsExactFamily ℂ (weightedTrigSystem A α hα) ↔ 3 / 2 ≤ α ∧ α < 5 / 2) ∧
    (3 / 2 ≤ α ∧ α < 5 / 2 → ¬ InnerProductSpace.IsHilbertSchauderBasis ℂ
      ((SummationFilter.conditional ℤ).comap (Function.Embedding.subtype (· ∈ (A : Set ℤ)ᶜ)))
      (weightedTrigSystem A α hα)) := by
  have hmem : α ∈ Set.Ico ((2 : ℕ) - (1 / 2 : ℝ)) ((2 : ℕ) + (1 / 2 : ℝ)) ↔
      3 / 2 ≤ α ∧ α < 5 / 2 := by rw [Set.mem_Ico]; norm_num
  exact ⟨(isExactFamily_weightedTrigSystem_iff hA zero_lt_two hα).trans hmem,
    fun h ↦ not_isHilbertSchauderBasis_weightedTrigSystem hA zero_lt_two hα (hmem.mpr h)⟩

/-- Three-mode excision (`|A| = 3`): exact iff $5/2 \le \alpha < 7/2$, never a Schauder basis. -/
theorem weightedTrigSystem_card_eq_three {A : Finset ℤ} {α : ℝ} (hA : A.card = 3) (hα : 0 ≤ α) :
    (InnerProductSpace.IsExactFamily ℂ (weightedTrigSystem A α hα) ↔ 5 / 2 ≤ α ∧ α < 7 / 2) ∧
    (5 / 2 ≤ α ∧ α < 7 / 2 → ¬ InnerProductSpace.IsHilbertSchauderBasis ℂ
      ((SummationFilter.conditional ℤ).comap (Function.Embedding.subtype (· ∈ (A : Set ℤ)ᶜ)))
      (weightedTrigSystem A α hα)) := by
  have h3 : 0 < 3 := by decide
  have hmem : α ∈ Set.Ico ((3 : ℕ) - (1 / 2 : ℝ)) ((3 : ℕ) + (1 / 2 : ℝ)) ↔
      5 / 2 ≤ α ∧ α < 7 / 2 := by rw [Set.mem_Ico]; norm_num
  exact ⟨(isExactFamily_weightedTrigSystem_iff hA h3 hα).trans hmem,
    fun h ↦ not_isHilbertSchauderBasis_weightedTrigSystem hA h3 hα (hmem.mpr h)⟩

/-- **Heil–Yoon integer-exponent corollary**: for $|A| = M$ and $J \in \mathbb{N}$,
$\{t^J \cdot e^{2\pi i n t}\}_{n \in \mathbb{Z} \setminus A}$ is exact iff $J = M$. -/
theorem isExactFamily_weightedTrigSystem_natCast_iff {A : Finset ℤ} {M J : ℕ} (hA : A.card = M) :
    InnerProductSpace.IsExactFamily ℂ (weightedTrigSystem A (J : ℝ) (Nat.cast_nonneg J)) ↔
      J = M := by
  rcases Nat.eq_zero_or_pos M with rfl | hM
  · rw [InnerProductSpace.isExactFamily_iff,
      isMinimalFamily_weightedTrigSystem_iff hA (Nat.cast_nonneg J)]
    have hcomp : InnerProductSpace.IsCompleteFamily ℂ
        (weightedTrigSystem A (J : ℝ) (Nat.cast_nonneg J)) :=
      weightedTrigSystem_def A (J : ℝ) (Nat.cast_nonneg J) ▸ isCompleteFamily_weightedSystem_of_le
        (isHilbertSchauderBasis_trigExpUnitLp (L := SummationFilter.conditional ℤ))
        (isDualHilbertSchauderBasis_trigExpUnitLp
          (L := SummationFilter.conditional ℤ)).isBiorthogonal
        hA (Nat.cast_nonneg J) (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) J])
    rw [and_iff_right hcomp]
    refine ⟨fun hlt ↦ ?_, fun hJ ↦ by subst hJ; norm_num⟩
    by_contra hne
    have h1 : (1 : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hne
    push_cast at hlt; linarith
  · rw [isExactFamily_weightedTrigSystem_iff hA hM (Nat.cast_nonneg J), Set.mem_Ico]
    refine ⟨fun ⟨hle, hlt⟩ ↦ ?_, fun hJ ↦ by subst hJ; constructor <;> linarith⟩
    have h1 : (2 * M : ℤ) - 1 ≤ (2 * J : ℤ) := by
      exact_mod_cast (by linarith : 2 * (M : ℝ) - 1 ≤ 2 * (J : ℝ))
    have h2 : (2 * J : ℤ) < (2 * M : ℤ) + 1 := by
      exact_mod_cast (by linarith : 2 * (J : ℝ) < 2 * (M : ℝ) + 1)
    omega

/-- Canonical dual Riesz/Schauder basis of `{expUnitLp (kadecUnitFreqSeq n) : n ∈ ℤ}` in
$L^2(0, 1)$. -/
def kadecDualBasis : ℤ → L2Unit :=
  isRieszBasis_expUnitLp_kadecUnitFreqSeq.isHilbertFrame.dualFamily

/-- Definitional equation for `Fourier.kadecDualBasis`. -/
theorem kadecDualBasis_def :
    kadecDualBasis = isRieszBasis_expUnitLp_kadecUnitFreqSeq.isHilbertFrame.dualFamily := by rfl

/-- **Non-vacuity witness on a genuinely nonharmonic exponential basis**: `kadecUnitFreqSeq`
($\lambda_0 = \pi/4 \neq 0$) and `kadecDualBasis` jointly satisfy all hypotheses of the main
theorem, and at $A = \{0, 1\}$ ($M = 2$), $\alpha = 7/4 \in [3/2, 5/2)$ the weighted dual system is
exact in $L^2(0, 1)$ and neither a Riesz basis nor a Hilbert frame. -/
theorem weightedSystem_kadecDualBasis_exact_and_not_rieszBasis_and_not_frame :
    kadecUnitFreqSeq ≠ (fun n : ℤ ↦ 2 * Real.pi * (n : ℝ)) ∧
    InnerProductSpace.IsHilbertSchauderBasis ℂ (SummationFilter.conditional ℤ)
      (fun n : ℤ ↦ expUnitLp (kadecUnitFreqSeq n)) ∧
    InnerProductSpace.IsDualHilbertSchauderBasis ℂ (SummationFilter.conditional ℤ)
      (fun n : ℤ ↦ expUnitLp (kadecUnitFreqSeq n)) kadecDualBasis ∧
    ({0, 1} : Finset ℤ).card = 2 ∧
    InnerProductSpace.IsExactFamily ℂ
      (weightedSystem kadecDualBasis ({0, 1} : Finset ℤ) (7 / 4) (by norm_num)) ∧
    (∀ pA pB : ℝ, ¬ InnerProductSpace.IsRieszBasis ℂ
      (weightedSystem kadecDualBasis ({0, 1} : Finset ℤ) (7 / 4) (by norm_num)) pA pB) ∧
    (∀ pA pB : ℝ, ¬ InnerProductSpace.IsHilbertFrame ℂ
      (weightedSystem kadecDualBasis ({0, 1} : Finset ℤ) (7 / 4) (by norm_num)) pA pB) := by
  have hb := isRieszBasis_expUnitLp_kadecUnitFreqSeq.isHilbertSchauderBasis
    (L := SummationFilter.conditional ℤ)
  have hr : InnerProductSpace.IsDualHilbertSchauderBasis ℂ (SummationFilter.conditional ℤ)
      (fun n : ℤ ↦ expUnitLp (kadecUnitFreqSeq n)) kadecDualBasis := by
    rw [kadecDualBasis_def]
    exact isRieszBasis_expUnitLp_kadecUnitFreqSeq.isDualHilbertSchauderBasis_dualFamily
  have hA : ({0, 1} : Finset ℤ).card = 2 := by decide
  have hα_mem : (7 / 4 : ℝ) ∈ Set.Ico ((2 : ℕ) - (1 / 2 : ℝ)) ((2 : ℕ) + (1 / 2 : ℝ)) := by
    rw [Set.mem_Ico]; norm_num
  obtain ⟨hexact_iff, hnot⟩ := weightedSystem_exact_and_not_rieszBasis_and_not_frame
    hb hr hA (by decide) (by norm_num : (0 : ℝ) ≤ 7 / 4)
  exact ⟨kadecUnitFreqSeq_ne_harmonic, hb, hr, hA, hexact_iff.mpr hα_mem, (hnot hα_mem).1,
    (hnot hα_mem).2⟩
end TrigonometricAndMainTheorem

end Fourier

end Papers.arxiv_2406_14260
