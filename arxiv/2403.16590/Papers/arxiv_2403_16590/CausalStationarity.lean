module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleanor D'Arcy, Jonathan A Tawn, "Extremal
   properties of max-autoregressive moving average processes for modelling extreme river flows",
   arXiv:2403.16590 (v1), https://arxiv.org/abs/2403.16590. Original paper copyright (c) 2024
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16590.Stationarity

import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Causal Solution: Recursion, Future Independence, Two-Sided Stationarity, and Existence

Verification that the infinite moving-maximum construction `causalMaxArma` satisfies the
`Max-ARMA(p, q)` recursion, future-innovation independence, and two-sided strict stationarity,
together with canonical existence on `Measure.infinitePi`.

## Main declarations

* `Papers.«arxiv-2403.16590».isMaxArmaRecursion_causalMaxArma`,
  `Papers.«arxiv-2403.16590».indepFun_causalMaxArma_of_lt`,
  `Papers.«arxiv-2403.16590».isMaxArmaProcess_causalMaxArma`: recursion and future independence.
* `Papers.«arxiv-2403.16590».isTwoSidedStationary_causalMaxArma`,
  `Papers.«arxiv-2403.16590».exists_stationary_maxArmaProcess`: two-sided strict stationarity
  and canonical `Measure.infinitePi` realization.

## Source correspondence

`arXiv:2403.16590v1`:
* `Sections/definition.tex` (`\label{Max-ARMA:eq::Max-ARMA_definition}`):
  `isMaxArmaRecursion_causalMaxArma`, `indepFun_causalMaxArma_of_lt`,
  `isMaxArmaProcess_causalMaxArma`.
* `Sections/marginal.tex` (`\label{Max-ARMA:rmk::gamma}`):
  `isTwoSidedStationary_causalMaxArma`, `exists_stationary_maxArmaProcess`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal Topology

namespace Papers.arxiv_2403_16590

private lemma frechet_ae_pos_of_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Z : Ω → ℝ} {γ : ℝ}
    (hZ : HasLaw Z (frechetScaleMeasure 1 γ) P) : ∀ᵐ ω ∂P, 0 < Z ω := by
  have hr : P.real {ω | Z ω ≤ 0} = 0 := by
    rw [hZ.measureReal_eq (p := fun y ↦ y ≤ 0) measurableSet_Iic]
    change (frechetScaleMeasure 1 γ).real (Iic 0) = 0
    rw [measureReal_def, frechetScaleMeasure_Iic_zero, ENNReal.toReal_zero]
  have hz : P {ω | ¬ 0 < Z ω} = 0 := by
    simpa only [not_lt] using (measureReal_eq_zero_iff (measure_ne_top P _)).mp hr
  exact ae_iff.mpr hz

private lemma causalMaxArma_le_of_dp_bound {Ω : Type*} {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (hc : IsMaxArmaCoeffs hp α β) {Z : ℤ → Ω → ℝ} {t : ℤ} {ω : Ω}
    (hZpos : ∀ s : ℤ, 0 < Z s ω)
    (hbdd : ∀ s : ℤ, BddAbove (Set.range fun τ : ℕ ↦ gammaSeq hp α β τ * Z (s - τ) ω)) :
    causalMaxArma hp α β Z t ω ≤
      max (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
          fun i : Fin p ↦ α i * causalMaxArma hp α β Z (t - (i.1 + 1)) ω)
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (q + 1) ↦ β j * Z (t - j.1) ω) := by
  rw [causalMaxArma_apply, ciSup_le_iff (hbdd t)]
  intro τ
  rcases Nat.eq_zero_or_pos τ with rfl | hτ
  · rw [gammaSeq_zero, Nat.cast_zero, sub_zero]
    have h0 : β 0 * Z t ω = β 0 * Z (t - ((0 : Fin (q + 1)).1 : ℤ)) ω := by simp
    exact le_max_of_le_right (h0 ▸ Finset.le_sup'
      (f := fun j : Fin (q + 1) ↦ β j * Z (t - j.1) ω) (Finset.mem_univ 0))
  · rw [gammaSeq_eq_max_dp hc hτ]
    have hZ_nn : 0 ≤ Z (t - τ) ω := (hZpos (t - τ)).le
    rcases le_total (maCoeff β τ)
        ((Finset.univ.filter (fun i : Fin p ↦ i.1 + 1 ≤ τ)).sup'
          ⟨⟨0, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩⟩
          (fun i ↦ α i * gammaSeq hp α β (τ - (i.1 + 1)))) with hle | hge
    · rw [max_eq_right hle]
      set S := Finset.univ.filter (fun i : Fin p ↦ i.1 + 1 ≤ τ)
      have hS_ne : S.Nonempty := ⟨⟨0, hp⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hτ⟩⟩
      obtain ⟨i, hiS, hi_eq⟩ := Finset.exists_mem_eq_sup' hS_ne
        (fun i : Fin p ↦ α i * gammaSeq hp α β (τ - (i.1 + 1)))
      have hi_le : i.1 + 1 ≤ τ := (Finset.mem_filter.mp hiS).2
      rw [hi_eq, mul_assoc]
      refine le_max_of_le_left (le_trans ?_ (Finset.le_sup'
        (f := fun k : Fin p ↦ α k * causalMaxArma hp α β Z (t - (k.1 + 1)) ω)
        (Finset.mem_univ i)))
      refine mul_le_mul_of_nonneg_left ?_ (hc.alpha_nonneg i)
      have hsub : t - (τ : ℤ) = (t - ((i.1 : ℤ) + 1)) - ((τ - (i.1 + 1) : ℕ) : ℤ) := by
        rw [Nat.cast_sub hi_le]; push_cast; ring
      rw [hsub, causalMaxArma_apply]
      exact le_ciSup (hbdd (t - ((i.1 : ℤ) + 1))) (τ - (i.1 + 1))
    · rw [max_eq_left hge]
      refine le_max_of_le_right ?_
      by_cases hτq : τ ≤ q
      · rw [maCoeff_of_le β hτq]
        exact Finset.le_sup' (f := fun j : Fin (q + 1) ↦ β j * Z (t - j.1) ω)
          (Finset.mem_univ ⟨τ, Nat.lt_succ_of_le hτq⟩)
      · rw [maCoeff_of_gt β (not_le.mp hτq), zero_mul]
        have hb0 : 0 ≤ β 0 * Z (t - ((0 : Fin (q + 1)).1 : ℤ)) ω := by
          rw [hc.beta_zero, Fin.val_zero, Nat.cast_zero, sub_zero, one_mul]
          exact (hZpos t).le
        exact hb0.trans (Finset.le_sup' (f := fun j : Fin (q + 1) ↦ β j * Z (t - j.1) ω)
          (Finset.mem_univ 0))

private lemma dp_bound_le_causalMaxArma {Ω : Type*} {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ}
    {β : Fin (q + 1) → ℝ} (hc : IsMaxArmaCoeffs hp α β) {Z : ℤ → Ω → ℝ} {t : ℤ} {ω : Ω}
    (hZpos : ∀ s : ℤ, 0 < Z s ω)
    (hbdd : ∀ s : ℤ, BddAbove (Set.range fun τ : ℕ ↦ gammaSeq hp α β τ * Z (s - τ) ω)) :
    max (Finset.univ.sup' ⟨⟨0, hp⟩, Finset.mem_univ _⟩
          fun i : Fin p ↦ α i * causalMaxArma hp α β Z (t - (i.1 + 1)) ω)
        (Finset.univ.sup' Finset.univ_nonempty fun j : Fin (q + 1) ↦ β j * Z (t - j.1) ω) ≤
      causalMaxArma hp α β Z t ω := by
  have hY_nn : 0 ≤ causalMaxArma hp α β Z t ω := by
    have h0 : β 0 * Z (t - (0 : ℕ)) ω ≤ causalMaxArma hp α β Z t ω := by
      rw [causalMaxArma_apply, ← gammaSeq_zero hp α β]
      exact le_ciSup (hbdd t) 0
    have hz : 0 ≤ β 0 * Z (t - (0 : ℕ)) ω := by
      rw [hc.beta_zero, Nat.cast_zero, sub_zero, one_mul]; exact (hZpos t).le
    exact hz.trans h0
  refine max_le (Finset.sup'_le _ _ fun i _ ↦ ?_) (Finset.sup'_le _ _ fun j _ ↦ ?_)
  · rcases (hc.alpha_nonneg i).eq_or_lt with h0 | hpos
    · rw [← h0, zero_mul]; exact hY_nn
    · rw [← le_div_iff₀' hpos, causalMaxArma_apply, ciSup_le_iff (hbdd _)]
      intro s
      rw [le_div_iff₀' hpos, ← mul_assoc]
      have hstep : α i * gammaSeq hp α β s ≤ gammaSeq hp α β (s + (i.1 + 1)) :=
        alpha_mul_gammaSeq_le hp α β i s
      have hsub : t - ((i.1 : ℤ) + 1) - (s : ℤ) = t - ((s + (i.1 + 1) : ℕ) : ℤ) := by
        push_cast; ring
      have hZ_nn : 0 ≤ Z (t - ((s + (i.1 + 1) : ℕ) : ℤ)) ω := (hZpos _).le
      rw [hsub]
      calc (α i * gammaSeq hp α β s) * Z (t - ((s + (i.1 + 1) : ℕ) : ℤ)) ω
          ≤ gammaSeq hp α β (s + (i.1 + 1)) * Z (t - ((s + (i.1 + 1) : ℕ) : ℤ)) ω :=
            mul_le_mul_of_nonneg_right hstep hZ_nn
        _ ≤ causalMaxArma hp α β Z t ω := by
            rw [causalMaxArma_apply]; exact le_ciSup (hbdd t) (s + (i.1 + 1))
  · have hβ_le : β j ≤ gammaSeq hp α β j.1 := by
      simpa [maCoeff_fin] using maCoeff_le_gammaSeq hc j.1
    have hZ_nn : 0 ≤ Z (t - (j.1 : ℤ)) ω := (hZpos _).le
    calc β j * Z (t - (j.1 : ℤ)) ω
        ≤ gammaSeq hp α β j.1 * Z (t - (j.1 : ℕ)) ω := mul_le_mul_of_nonneg_right hβ_le hZ_nn
      _ ≤ causalMaxArma hp α β Z t ω := by
          rw [causalMaxArma_apply]; exact le_ciSup (hbdd t) j.1

/-- Under stationary coefficients `IsStationaryMaxArmaCoeffs`, the causal moving-maximum
construction `causalMaxArma` satisfies `IsMaxArmaRecursion`. -/
theorem isMaxArmaRecursion_causalMaxArma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) {Z : ℤ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 γ) P) :
    IsMaxArmaRecursion P (causalMaxArma hp α β Z) Z hp α β := by
  have hc : IsMaxArmaCoeffs hp α β := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  have hZpos : ∀ᵐ ω ∂P, ∀ s : ℤ, 0 < Z s ω :=
    ae_all_iff.mpr fun s ↦ frechet_ae_pos_of_hasLaw (hZ s)
  have hbdd : ∀ᵐ ω ∂P, ∀ s : ℤ,
      BddAbove (Set.range fun τ : ℕ ↦ gammaSeq hp α β τ * Z (s - τ) ω) :=
    ae_all_iff.mpr fun s ↦ ae_bddAbove_causalMaxArma_terms h hγ hZ s
  rw [isMaxArmaRecursion_iff]
  intro t
  filter_upwards [hZpos, hbdd] with ω hω_pos hω_bdd
  exact le_antisymm
    (causalMaxArma_le_of_dp_bound hc hω_pos hω_bdd)
    (dp_bound_le_causalMaxArma hc hω_pos hω_bdd)

/-- Future innovation independence for `causalMaxArma`: `causalMaxArma hp α β Z t` is
independent of `Z s` whenever `t < s`. -/
theorem indepFun_causalMaxArma_of_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ) {Z : ℤ → Ω → ℝ}
    (hZm : ∀ s : ℤ, AEMeasurable (Z s) P) (hind : iIndepFun Z P) {t s : ℤ} (hts : t < s) :
    IndepFun (causalMaxArma hp α β Z t) (Z s) P := by
  let Zmk : ℤ → Ω → ℝ := fun r ↦ (hZm r).mk (Z r)
  have hZmk_ae : ∀ r : ℤ, Z r =ᵐ[P] Zmk r := fun r ↦ (hZm r).ae_eq_mk
  have hZmk_meas : ∀ r : ℤ, Measurable (Zmk r) := fun r ↦ (hZm r).measurable_mk
  have hZmk_ind : iIndepFun Zmk P := (iIndepFun_congr hZmk_ae).mp hind
  let S : Set ℤ := Set.Iic t
  let T : Set ℤ := {s}
  have hdisj : Disjoint S T := by
    rw [Set.disjoint_singleton_right]
    intro hmem
    exact hts.not_ge hmem
  let Φ : (S → ℝ) → ℝ := fun y ↦
    causalMaxArma hp α β (fun r (w : S → ℝ) ↦ if hr : r ∈ S then w ⟨r, hr⟩ else 0) t y
  have hΦ_meas : Measurable Φ := by
    refine measurable_causalMaxArma hp α β (fun r ↦ ?_) t
    by_cases hr : r ∈ S
    · simp only [hr, ↓reduceDIte]; exact measurable_pi_apply (⟨r, hr⟩ : S)
    · simp only [hr, ↓reduceDIte]; exact measurable_const
  have hfac : causalMaxArma hp α β Zmk t = fun ω ↦ Φ (fun u : S ↦ Zmk u.1 ω) := by
    ext ω
    simp only [Φ, causalMaxArma_apply]
    congr 1
    ext τ
    have hmem : t - (τ : ℤ) ∈ S := by simp only [S, Set.mem_Iic]; omega
    simp [hmem]
  have hf_meas : Measurable[TauCeti.Probability.blockSigma Zmk S]
      (causalMaxArma hp α β Zmk t) := by
    rw [TauCeti.Probability.blockSigma_eq_comap_restrict, hfac]
    exact hΦ_meas.comp (Measurable.of_comap_le le_rfl)
  have hg_meas : Measurable[TauCeti.Probability.blockSigma Zmk T] (Zmk s) :=
    TauCeti.Probability.measurable_blockSigma_of_mem (Set.mem_singleton s)
  have hind_sub : iIndepFun (fun r : ↥(S ∪ T) ↦ Zmk r.1) P :=
    hZmk_ind.precomp Subtype.coe_injective
  have hind_mk : IndepFun (causalMaxArma hp α β Zmk t) (Zmk s) P :=
    TauCeti.Probability.indepFun_of_measurable_blockSigma hind_sub
      (fun r _ ↦ hZmk_meas r) hdisj hf_meas hg_meas
  exact hind_mk.congr (causalMaxArma_ae_eq hp α β (fun r ↦ (hZmk_ae r).symm) t)
    (hZmk_ae s).symm

/-- Complete `IsMaxArmaProcess` package for the causal moving-maximum `causalMaxArma`. -/
theorem isMaxArmaProcess_causalMaxArma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : ℕ} {hp : 1 ≤ p} {α : Fin p → ℝ} {β : Fin (q + 1) → ℝ}
    (h : IsStationaryMaxArmaCoeffs hp α β) {Z : ℤ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hind : iIndepFun Z P) (hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 γ) P) :
    IsMaxArmaProcess P (causalMaxArma hp α β Z) Z hp α β γ := by
  have hc : IsMaxArmaCoeffs hp α β := ((isStationaryMaxArmaCoeffs_iff hp α β).mp h).1
  rw [isMaxArmaProcess_iff]
  exact ⟨inferInstance, hc, hγ, hind, hZ,
    fun t ↦ aemeasurable_causalMaxArma hp α β (fun s ↦ (hZ s).aemeasurable) t,
    isMaxArmaRecursion_causalMaxArma h hγ hZ,
    fun _ _ hts ↦ indepFun_causalMaxArma_of_lt hp α β (fun s ↦ (hZ s).aemeasurable) hind hts⟩

private lemma blockLaw_causalMaxArma_eq_infinitePi {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) {Z : ℤ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ) (hind : iIndepFun Z P)
    (hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 γ) P) {n : ℕ} (k : Fin n → ℤ) :
    TauCeti.Probability.blockLaw P (causalMaxArma hp α β Z) k =
      TauCeti.Probability.blockLaw (Measure.infinitePi fun _ : ℤ ↦ frechetScaleMeasure 1 γ)
        (causalMaxArma hp α β (fun s (z : ℤ → ℝ) ↦ z s)) k := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure 1 γ) :=
    isProbabilityMeasure_frechetScaleMeasure one_pos hγ
  let Zmk : ℤ → Ω → ℝ := fun s ↦ (hZ s).aemeasurable.mk (Z s)
  have hZmk_ae : ∀ s : ℤ, Z s =ᵐ[P] Zmk s := fun s ↦ (hZ s).aemeasurable.ae_eq_mk
  have hZmk_meas : ∀ s : ℤ, Measurable (Zmk s) := fun s ↦ (hZ s).aemeasurable.measurable_mk
  have hZmk_ind : iIndepFun Zmk P := (iIndepFun_congr hZmk_ae).mp hind
  have hZmk_map : ∀ s : ℤ, P.map (Zmk s) = frechetScaleMeasure 1 γ := fun s ↦ by
    rw [← Measure.map_congr (hZmk_ae s), (hZ s).map_eq]
  have hpi : P.map (fun ω s ↦ Zmk s ω) =
      Measure.infinitePi (fun _ : ℤ ↦ frechetScaleMeasure 1 γ) := by
    rw [hZmk_ind.map_fun_eq_infinitePi_map hZmk_meas]
    simp_rw [hZmk_map]
  let Φ : (ℤ → ℝ) → (Fin n → ℝ) :=
    fun z i ↦ causalMaxArma hp α β (fun s (w : ℤ → ℝ) ↦ w s) (k i) z
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun i ↦
    measurable_causalMaxArma hp α β (fun s ↦ measurable_pi_apply s) (k i)
  have hZ_all_meas : Measurable (fun ω s ↦ Zmk s ω) := measurable_pi_iff.mpr hZmk_meas
  have hc_ae : ∀ t : ℤ, causalMaxArma hp α β Z t =ᵐ[P] causalMaxArma hp α β Zmk t :=
    fun t ↦ causalMaxArma_ae_eq hp α β hZmk_ae t
  rw [TauCeti.Probability.blockLaw_congr hc_ae k, TauCeti.Probability.blockLaw_def,
    TauCeti.Probability.blockLaw_def]
  have hcomp : (fun ω (i : Fin n) ↦ causalMaxArma hp α β Zmk (k i) ω) =
      Φ ∘ (fun ω s ↦ Zmk s ω) := by
    ext ω i; simp [Φ, causalMaxArma_apply]
  rw [hcomp, ← Measure.map_map hΦ_meas hZ_all_meas, hpi]

/-- `causalMaxArma` is strictly two-sided stationary (`IsTwoSidedStationary`). -/
theorem isTwoSidedStationary_causalMaxArma {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ) (β : Fin (q + 1) → ℝ)
    {Z : ℤ → Ω → ℝ} {γ : ℝ} (hγ : 0 < γ) (hind : iIndepFun Z P)
    (hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 γ) P) :
    IsTwoSidedStationary P (causalMaxArma hp α β Z) := by
  let _ : IsProbabilityMeasure (frechetScaleMeasure 1 γ) :=
    isProbabilityMeasure_frechetScaleMeasure one_pos hγ
  rw [isTwoSidedStationary_iff]
  refine ⟨inferInstance,
    fun t ↦ aemeasurable_causalMaxArma hp α β (fun s ↦ (hZ s).aemeasurable) t,
    fun m n k ↦ ?_⟩
  rw [blockLaw_causalMaxArma_eq_infinitePi hp α β hγ hind hZ (fun i ↦ m + k i),
    blockLaw_causalMaxArma_eq_infinitePi hp α β hγ hind hZ k]
  let ρ : Measure (ℤ → ℝ) := Measure.infinitePi fun _ : ℤ ↦ frechetScaleMeasure 1 γ
  let Φ : (ℤ → ℝ) → (Fin n → ℝ) :=
    fun z i ↦ causalMaxArma hp α β (fun s (w : ℤ → ℝ) ↦ w s) (k i) z
  have hΦ_meas : Measurable Φ := measurable_pi_iff.mpr fun i ↦
    measurable_causalMaxArma hp α β (fun s ↦ measurable_pi_apply s) (k i)
  let shiftZ : (ℤ → ℝ) → (ℤ → ℝ) := fun z s ↦ z (m + s)
  have hshift_meas : Measurable shiftZ :=
    measurable_pi_iff.mpr fun s ↦ measurable_pi_apply (m + s)
  have hshift_inj : Function.Injective (fun s : ℤ ↦ m + s) := fun _ _ hab ↦ add_left_cancel hab
  have hρ_shift : ρ.map shiftZ = ρ := by
    simpa [ρ, shiftZ] using Measure.map_infinitePi_infinitePi_of_inj
      (P := fun _ : ℤ ↦ frechetScaleMeasure 1 γ) hshift_inj
  have hLHS : (fun z (i : Fin n) ↦ causalMaxArma hp α β (fun s (w : ℤ → ℝ) ↦ w s) (m + k i) z) =
      Φ ∘ shiftZ := by
    ext z i
    simp only [Function.comp_apply, Φ, shiftZ, causalMaxArma_apply]
    congr 1
    ext τ
    have heq : m + k i - (τ : ℤ) = m + (k i - (τ : ℤ)) := by ring
    rw [heq]
  rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def, hLHS,
    ← Measure.map_map hΦ_meas hshift_meas, hρ_shift]

/-- Canonical existence of a stationary `Max-ARMA(p, q)` process with `frechetScaleMeasure 1 σ`
marginals on `Measure.infinitePi` for any `IsStationaryMaxArmaCoeffs` and `0 < σ`. -/
theorem exists_stationary_maxArmaProcess {p q : ℕ} (hp : 1 ≤ p) (α : Fin p → ℝ)
    (β : Fin (q + 1) → ℝ) (h : IsStationaryMaxArmaCoeffs hp α β) {σ : ℝ} (hσ : 0 < σ) :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (X Z : ℤ → Ω → ℝ),
      IsMaxArmaProcess P X Z hp α β (gammaParam hp α β σ) ∧
      IsTwoSidedStationary P X ∧
      (∀ t : ℤ, HasLaw (X t) (frechetScaleMeasure 1 σ) P) := by
  let γ := gammaParam hp α β σ
  have hγ : 0 < γ := gammaParam_pos h hσ
  let _ : IsProbabilityMeasure (frechetScaleMeasure 1 γ) :=
    isProbabilityMeasure_frechetScaleMeasure one_pos hγ
  let Ω := ℤ → ℝ
  let P : Measure Ω := Measure.infinitePi fun _ : ℤ ↦ frechetScaleMeasure 1 γ
  let Z : ℤ → Ω → ℝ := fun s ω ↦ ω s
  let X : ℤ → Ω → ℝ := causalMaxArma hp α β Z
  have hind : iIndepFun Z P :=
    TauCeti.Probability.iIndepFun_eval_infinitePi (fun _ : ℤ ↦ frechetScaleMeasure 1 γ)
  have hZ : ∀ s : ℤ, HasLaw (Z s) (frechetScaleMeasure 1 γ) P := fun s ↦ by
    refine ⟨(measurable_pi_apply s).aemeasurable, ?_⟩
    exact Measure.infinitePi_map_eval (fun _ : ℤ ↦ frechetScaleMeasure 1 γ) s
  exact ⟨Ω, inferInstance, P, X, Z,
    isMaxArmaProcess_causalMaxArma h hγ hind hZ,
    isTwoSidedStationary_causalMaxArma hp α β hγ hind hZ,
    fun t ↦ hasLaw_causalMaxArma_of_gammaParam h hσ hind hZ t⟩

end Papers.arxiv_2403_16590
