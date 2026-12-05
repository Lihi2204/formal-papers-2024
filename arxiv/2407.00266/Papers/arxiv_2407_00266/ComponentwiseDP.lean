module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Igor Cialenco, Gabriela Kováčová,
   "Vector-valued robust stochastic control", arXiv:2407.00266 (v1),
   https://arxiv.org/abs/2407.00266, DOI: https://doi.org/10.1137/24m1673930. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2407_00266.BellmanPreorder

import Mathlib.Analysis.Normed.Lp.MeasurableSpace
import Mathlib.MeasureTheory.SpecificCodomains.WithLp

/-!
# Dynamic Programming Under the Component-Wise Partial Order for `arXiv:2407.00266`

Formalization under standard Lean axioms of Section 4 of
Cialenco and Kováčová, *Vector-valued robust stochastic control* (`arXiv:2407.00266v1`):
component-wise dynamic suprema and `orthantSel`; scalar dynamic
supremum `lpRealSup`, `IsMRectangular` (`\label{def:rectangle-1d}`, `\eqref{eq:rect-1d}`), and
equivalence with `IsPreorderRectangular`; component-wise Bellman principles; and dynamic upper
image `upperImageValueSet` together with
general continuous-selector and component-wise Bellman principles (`\label{prop:Bellman-comp2}`,
`\eqref{eq:P1}`, `\eqref{eq:P2}`).

## Formalization Notes

Proposition `\label{prop:Bellman-comp2}` requires `BoundedDensityRatio P Q` (mere equivalence
`Q θ ~ P` fails in `L¹`), and its proof via `L¹`-continuity of `orthantSel` composed with
`condExpQ` avoids invoking the interior of `lpMeasCone` in `L¹` (empty on atomless spaces).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal Pointwise

namespace Papers.arxiv_2407_00266

/-! ### Continuous Linear Action on `lpMeas` and Commutation with `condExpQ` -/

section ContinuousLinearHelpers

private def mapLpMeas {Ω E F : Type*} {m m_amb : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure[m_amb] Ω} (L : E →L[ℝ] F) (X : lpMeas E ℝ m 1 P) : lpMeas F ℝ m 1 P :=
  ⟨L.compLp (X : Lp E 1 P), by
    obtain ⟨f, hf_sm, hf_ae⟩ := mem_lpMeas_iff_aestronglyMeasurable.mp X.2
    refine mem_lpMeas_iff_aestronglyMeasurable.mpr
      ⟨fun ω ↦ L (f ω), L.continuous.comp_stronglyMeasurable hf_sm, ?_⟩
    filter_upwards [L.coeFn_compLp (X : Lp E 1 P), hf_ae] with ω hL hf; rw [hL, hf]⟩

private lemma coe_mapLpMeas {Ω E F : Type*} {m m_amb : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure[m_amb] Ω} (L : E →L[ℝ] F) (X : lpMeas E ℝ m 1 P) :
    ((mapLpMeas L X : lpMeas F ℝ m 1 P) : Lp F 1 P) = L.compLp (X : Lp E 1 P) := rfl

private lemma coeFn_mapLpMeas_ae {Ω E F : Type*} {m m_amb : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {P : Measure[m_amb] Ω} (L : E →L[ℝ] F) (X : lpMeas E ℝ m 1 P) :
    (((mapLpMeas L X : lpMeas F ℝ m 1 P) : Lp F 1 P) : Ω → F) =ᵐ[P]
      fun ω ↦ L (((X : Lp E 1 P) : Ω → E) ω) := L.coeFn_compLp (X : Lp E 1 P)

private lemma mapLpMeas_condExpQ {Ω E F Θ : Type*} {m_amb : MeasurableSpace Ω}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (𝔽 : Filtration ℕ m_amb) {P : Measure[m_amb] Ω} [IsFiniteMeasure P]
    {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    (L : E →L[ℝ] F) (θ : Θ) (s : ℕ) (X : Lp E 1 P) :
    mapLpMeas L (condExpQ 𝔽 hQ θ s X) = condExpQ 𝔽 hQ θ s (L.compLp X) := by
  obtain ⟨c₁, c₂, hc₁, h₁, h₂⟩ := hQ θ
  have hQ_fin : IsFiniteMeasure (Q θ) := isFiniteMeasure_of_le (c₂ • P) h₂
  have hQP : Q θ ≪ P := Measure.absolutelyContinuous_of_le_smul (c := (c₂ : ℝ≥0∞)) h₂
  have hPQ : P ≪ Q θ := Measure.absolutelyContinuous_of_pos_smul_le hc₁ h₁
  have hX_Q : Integrable (X : Ω → E) (Q θ) :=
    ((L1.integrable_coeFn X).smul_measure ENNReal.coe_ne_top).mono_measure h₂
  have h_comm := hPQ.ae_eq (L.comp_condExp_comm (m := 𝔽 s) hX_Q)
  have h_rhs : (((condExpQ 𝔽 hQ θ s (L.compLp X) : lpMeas F ℝ (𝔽 s) 1 P) : Lp F 1 P) :
      Ω → F) =ᵐ[P] (Q θ)[L ∘ (X : Ω → E) | 𝔽 s] :=
    (condExpQ_ae_eq hQ θ s (L.compLp X)).trans
      (hPQ.ae_eq (condExp_congr_ae (hQP.ae_eq (L.coeFn_compLp X))))
  have h_lhs : (((mapLpMeas L (condExpQ 𝔽 hQ θ s X) : lpMeas F ℝ (𝔽 s) 1 P) : Lp F 1 P) :
      Ω → F) =ᵐ[P] fun ω ↦ L ((Q θ)[(X : Ω → E) | 𝔽 s] ω) := by
    filter_upwards [coeFn_mapLpMeas_ae L (condExpQ 𝔽 hQ θ s X),
      condExpQ_ae_eq hQ θ s X] with ω h1 h2; rw [h1, h2]
  exact Subtype.ext (Lp.ext (h_lhs.trans (h_comm.trans h_rhs.symm)))

private abbrev euclProjCLM {d : ℕ} (i : Fin d) : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ :=
  EuclideanSpace.proj (𝕜 := ℝ) i

private def euclSingleCLM {d : ℕ} (i : Fin d) : ℝ →L[ℝ] EuclideanSpace ℝ (Fin d) :=
  (ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))

@[simp]
private lemma euclSingleCLM_ofLp_self {d : ℕ} (i : Fin d) (r : ℝ) :
    (euclSingleCLM i r).ofLp i = r := by simp [euclSingleCLM]

private lemma euclProj_euclSingle_self {d : ℕ} (i : Fin d) (r : ℝ) :
    euclProjCLM i (euclSingleCLM i r) = r := by simp [euclProjCLM]

private lemma mapLpMeas_proj_single {Ω : Type*} {m m_amb : MeasurableSpace Ω}
    {P : Measure[m_amb] Ω} {d : ℕ} (i : Fin d) (X : lpMeas ℝ ℝ m 1 P) :
    mapLpMeas (euclProjCLM i) (mapLpMeas (euclSingleCLM i) X) = X := by
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_mapLpMeas_ae (euclProjCLM i) (mapLpMeas (euclSingleCLM i) X),
    coeFn_mapLpMeas_ae (euclSingleCLM i) X] with ω h1 h2
  rw [h1, h2, euclProj_euclSingle_self]

private lemma lpMeas_eucl_ext {Ω : Type*} {m m_amb : MeasurableSpace Ω}
    {P : Measure[m_amb] Ω} {d : ℕ} {X Y : lpMeas (EuclideanSpace ℝ (Fin d)) ℝ m 1 P}
    (h : ∀ i : Fin d, mapLpMeas (euclProjCLM i) X = mapLpMeas (euclProjCLM i) Y) : X = Y := by
  have hae : ∀ i : Fin d, ∀ᵐ ω ∂P,
      (((X : Lp (EuclideanSpace ℝ (Fin d)) 1 P) : Ω → EuclideanSpace ℝ (Fin d)) ω).ofLp i =
      (((Y : Lp (EuclideanSpace ℝ (Fin d)) 1 P) : Ω → EuclideanSpace ℝ (Fin d)) ω).ofLp i := by
    intro i
    have hi := congrArg (fun Z : lpMeas ℝ ℝ m 1 P ↦ ((Z : Lp ℝ 1 P) : Ω → ℝ)) (h i)
    filter_upwards [coeFn_mapLpMeas_ae (euclProjCLM i) X,
      coeFn_mapLpMeas_ae (euclProjCLM i) Y] with ω hX hY
    exact hX.symm.trans ((congrFun hi ω).trans hY)
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [ae_all_iff.mpr hae] with ω hω; ext i; exact hω i

private lemma measurableSet_nonnegOrthant (d : ℕ) :
    MeasurableSet ((ProperCone.nonnegOrthant (Fin d)).toPointedCone :
      Set (EuclideanSpace ℝ (Fin d))) :=
  (ProperCone.nonnegOrthant (Fin d)).isClosed.measurableSet

private lemma salient_nonnegOrthant (d : ℕ) :
    ((ProperCone.nonnegOrthant (Fin d)).toPointedCone :
      ConvexCone ℝ (EuclideanSpace ℝ (Fin d))).Salient :=
  ProperCone.isSalient_iff_salient_toConvexCone.mp
    (ProperCone.isRegular_nonnegOrthant (Fin d)).isSalient

end ContinuousLinearHelpers

/-! ### Component-Wise Dynamic Supremum -/

section OrthantSupremum
variable {Ω Θ : Type*} {m m_amb : MeasurableSpace Ω}

/-- **Lemma (`\label{eq:vsup-component}`, existence and uniqueness)**:
`lpOrthantVsup P X` is the unique dynamic ideal-point supremum of `X` for
`nonnegOrthant (Fin d)`. -/
theorem orthant_lpVsupSet_eq_singleton [Finite Θ] [Nonempty Θ] (P : Measure[m_amb] Ω)
    {d : ℕ} (X : Θ → lpMeas (EuclideanSpace ℝ (Fin d)) ℝ m 1 P) :
    lpVsupSet m P (ProperCone.nonnegOrthant (Fin d)).toPointedCone X = {lpOrthantVsup P X} := by
  ext V; rw [mem_lpVsupSet_iff, lpIsVectorSup_nonnegOrthant_iff, Set.mem_singleton_iff]

/-- **Lemma (`\label{eq:vsup-component}`, coordinate-wise formula)**:
Almost everywhere under `P`, each coordinate `i` of `lpOrthantVsup P X` equals the pointwise
maximum over `θ ∈ Θ` of the `i`-th coordinates of `X θ`. -/
theorem orthant_vsup_coord_ae [Fintype Θ] [Nonempty Θ] (P : Measure[m_amb] Ω) {d : ℕ}
    (X : Θ → lpMeas (EuclideanSpace ℝ (Fin d)) ℝ m 1 P) :
    ∀ᵐ ω ∂P, ∀ i : Fin d,
      (((lpOrthantVsup P X : Lp (EuclideanSpace ℝ (Fin d)) 1 P) :
        Ω → EuclideanSpace ℝ (Fin d)) ω).ofLp i =
        Finset.univ.sup' Finset.univ_nonempty (fun θ ↦
          (((X θ : Lp (EuclideanSpace ℝ (Fin d)) 1 P) :
            Ω → EuclideanSpace ℝ (Fin d)) ω).ofLp i) := by
  filter_upwards [lpOrthantVsup_coeFn_ae P X] with ω hω
  intro i; rw [hω, PointedCone.orthantVsup_apply]

/-- Canonical dynamic supremum selector for `ProperCone.nonnegOrthant (Fin d)` along `𝔽`. -/
def orthantSel {𝔽 : Filtration ℕ m_amb} (P : Measure[m_amb] Ω) [Finite Θ] [Nonempty Θ]
    (d : ℕ) (s : ℕ) (X : Θ → lpMeas (EuclideanSpace ℝ (Fin d)) ℝ (𝔽 s) 1 P) :
    lpMeas (EuclideanSpace ℝ (Fin d)) ℝ (𝔽 s) 1 P := lpOrthantVsup P X

/-- Definitional formula for `orthantSel`. -/
lemma orthantSel_def {𝔽 : Filtration ℕ m_amb} (P : Measure[m_amb] Ω) [Finite Θ] [Nonempty Θ]
    (d : ℕ) : orthantSel (𝔽 := 𝔽) (Θ := Θ) P d = fun _s X ↦ lpOrthantVsup P X := by rfl

/-- Evaluation of `orthantSel` at step `s` and family `X`. -/
@[simp, grind =]
lemma orthantSel_apply {𝔽 : Filtration ℕ m_amb} (P : Measure[m_amb] Ω) [Finite Θ] [Nonempty Θ]
    (d : ℕ) (s : ℕ) (X : Θ → lpMeas (EuclideanSpace ℝ (Fin d)) ℝ (𝔽 s) 1 P) :
    orthantSel P d s X = lpOrthantVsup P X := by rfl

/-- At every step `s`, `orthantSel P d s X` belongs to `lpVsupSet` for `nonnegOrthant (Fin d)`. -/
theorem orthantSel_mem {𝔽 : Filtration ℕ m_amb} (P : Measure[m_amb] Ω) [Finite Θ] [Nonempty Θ]
    (d : ℕ) (s : ℕ) (X : Θ → lpMeas (EuclideanSpace ℝ (Fin d)) ℝ (𝔽 s) 1 P) :
    orthantSel P d s X ∈
      lpVsupSet (𝔽 s) P (ProperCone.nonnegOrthant (Fin d)).toPointedCone X := by
  rw [orthant_lpVsupSet_eq_singleton]; rfl

/-- Unconditional validity of `AssumVSup` for `nonnegOrthant (Fin d)`. -/
theorem orthant_assumVSup (T : ℕ) (𝔽 : Filtration ℕ m_amb) (P : Measure[m_amb] Ω) (d : ℕ)
    (Θ : Type*) [Finite Θ] [Nonempty Θ] :
    AssumVSup T 𝔽 P (ProperCone.nonnegOrthant (Fin d)).toPointedCone Θ :=
  fun s _ X ↦ ⟨orthantSel P d s X, orthantSel_mem P d s X⟩

end OrthantSupremum

/-! ### Scalar Dynamic Supremum and `$m$-Rectangularity` -/

section ScalarAndRectangularity
variable {Ω Θ : Type*} {m m_amb : MeasurableSpace Ω}

/-- Existence of an `lpMeas ℝ ℝ m 1 P` representative for the pointwise finite scalar maximum. -/
theorem exists_lpMeas_realSup [Finite Θ] [Nonempty Θ] (P : Measure[m_amb] Ω)
    (X : Θ → lpMeas ℝ ℝ m 1 P) :
    ∃ V : lpMeas ℝ ℝ m 1 P,
      let _ := Fintype.ofFinite Θ
      (((V : lpMeas ℝ ℝ m 1 P) : Lp ℝ 1 P) : Ω → ℝ) =ᵐ[P]
        fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun θ ↦
          (((X θ : lpMeas ℝ ℝ m 1 P) : Lp ℝ 1 P) : Ω → ℝ) ω) := by
  let _ := Fintype.ofFinite Θ
  let Y : Θ → lpMeas (EuclideanSpace ℝ (Fin 1)) ℝ m 1 P :=
    fun θ ↦ mapLpMeas (euclSingleCLM (0 : Fin 1)) (X θ)
  refine ⟨mapLpMeas (euclProjCLM (0 : Fin 1)) (lpOrthantVsup P Y), ?_⟩
  have hY : ∀ᵐ ω ∂P, ∀ θ : Θ,
      (((Y θ : Lp (EuclideanSpace ℝ (Fin 1)) 1 P) : Ω → EuclideanSpace ℝ (Fin 1)) ω).ofLp 0 =
        (((X θ : Lp ℝ 1 P) : Ω → ℝ) ω) := ae_all_iff.mpr fun θ ↦ by
    filter_upwards [coeFn_mapLpMeas_ae (euclSingleCLM (0 : Fin 1)) (X θ)] with ω hω
    simpa only [euclSingleCLM_ofLp_self] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v.ofLp 0) hω
  filter_upwards [coeFn_mapLpMeas_ae (euclProjCLM (0 : Fin 1)) (lpOrthantVsup P Y),
    orthant_vsup_coord_ae P Y, hY] with ω hproj hsup hYω
  have hproj' : (((mapLpMeas (euclProjCLM (0 : Fin 1)) (lpOrthantVsup P Y) :
      lpMeas ℝ ℝ m 1 P) : Lp ℝ 1 P) : Ω → ℝ) ω =
      (((lpOrthantVsup P Y : Lp (EuclideanSpace ℝ (Fin 1)) 1 P) :
        Ω → EuclideanSpace ℝ (Fin 1)) ω).ofLp 0 := hproj
  rw [hproj', hsup (0 : Fin 1)]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun θ _ ↦ hYω θ

/-- Scalar dynamic finite supremum in `lpMeas ℝ ℝ m 1 P`. -/
def lpRealSup [Finite Θ] [Nonempty Θ] (P : Measure[m_amb] Ω)
    (X : Θ → lpMeas ℝ ℝ m 1 P) : lpMeas ℝ ℝ m 1 P := (exists_lpMeas_realSup P X).choose

/-- Definitional formula for `lpRealSup`. -/
lemma lpRealSup_def [Finite Θ] [Nonempty Θ] (P : Measure[m_amb] Ω)
    (X : Θ → lpMeas ℝ ℝ m 1 P) : lpRealSup P X = (exists_lpMeas_realSup P X).choose := by rfl

/-- Almost-everywhere pointwise maximum formula for `lpRealSup`. -/
theorem lpRealSup_coeFn_ae [Fintype Θ] [Nonempty Θ] (P : Measure[m_amb] Ω)
    (X : Θ → lpMeas ℝ ℝ m 1 P) :
    (((lpRealSup P X : lpMeas ℝ ℝ m 1 P) : Lp ℝ 1 P) : Ω → ℝ) =ᵐ[P]
      fun ω ↦ Finset.univ.sup' Finset.univ_nonempty (fun θ ↦
        (((X θ : lpMeas ℝ ℝ m 1 P) : Lp ℝ 1 P) : Ω → ℝ) ω) := by
  have hft : Fintype.ofFinite Θ = ‹Fintype Θ› := Subsingleton.elim _ _
  have hspec := (exists_lpMeas_realSup P X).choose_spec
  rwa [← lpRealSup_def, hft] at hspec

private lemma lpConeLe_positive_real_iff {P : Measure[m_amb] Ω} {X Y : lpMeas ℝ ℝ m 1 P} :
    lpConeLe m P (PointedCone.positive ℝ ℝ) X Y ↔
      ∀ᵐ ω ∂P, (((X : Lp ℝ 1 P) : Ω → ℝ) ω) ≤ (((Y : Lp ℝ 1 P) : Ω → ℝ) ω) := by
  rw [lpConeLe_iff_ae]
  refine Filter.eventually_congr (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [← PointedCone.orderingCone_eq_positive, PointedCone.coneLe_orderingCone_iff]

/-- `lpRealSup P X` is the unique dynamic ideal-point supremum of `X` in `lpMeas ℝ ℝ m 1 P`
with respect to the standard nonnegative ray `PointedCone.positive ℝ ℝ = {r : ℝ | 0 ≤ r}`. -/
theorem lpIsVectorSup_nonneg_real_iff [Finite Θ] [Nonempty Θ] {P : Measure[m_amb] Ω}
    {X : Θ → lpMeas ℝ ℝ m 1 P} {V : lpMeas ℝ ℝ m 1 P} :
    lpIsVectorSup m P (PointedCone.positive ℝ ℝ) X V ↔ V = lpRealSup P X := by
  let _ := Fintype.ofFinite Θ
  have hsup : lpIsVectorSup m P (PointedCone.positive ℝ ℝ) X (lpRealSup P X) := by
    rw [lpIsVectorSup_iff]
    refine ⟨fun θ ↦ ?_, fun A hA ↦ ?_⟩
    · rw [lpConeLe_positive_real_iff]
      filter_upwards [lpRealSup_coeFn_ae P X] with ω hω
      rw [hω]; exact Finset.le_sup' (fun θ' ↦ ((X θ' : Lp ℝ 1 P) : Ω → ℝ) ω) (Finset.mem_univ θ)
    · rw [lpConeLe_positive_real_iff]
      filter_upwards [lpRealSup_coeFn_ae P X,
        ae_all_iff.mpr fun θ ↦ lpConeLe_positive_real_iff.mp (hA θ)] with ω hω hAω
      rw [hω, Finset.sup'_le_iff]; exact fun θ _ ↦ hAω θ
  refine ⟨fun hV ↦ ?_, fun hV ↦ hV ▸ hsup⟩
  have hsal : ((PointedCone.positive ℝ ℝ : PointedCone ℝ ℝ) : ConvexCone ℝ ℝ).Salient := by
    rw [← PointedCone.orderingCone_eq_positive]
    exact PointedCone.salient_orderingCone_iff.mpr fun _ _ ↦ le_antisymm
  have hmem : V ∈ lpVsupSet m P (PointedCone.positive ℝ ℝ) X := hV
  rwa [lpVsupSet_eq_singleton_of_salient hsal hsup, Set.mem_singleton_iff] at hmem

/-- Singleton form of `lpVsupSet` for `PointedCone.positive ℝ ℝ` in `lpMeas ℝ ℝ m 1 P`. -/
theorem lpVsupSet_nonneg_real_eq_singleton [Finite Θ] [Nonempty Θ] (P : Measure[m_amb] Ω)
    (X : Θ → lpMeas ℝ ℝ m 1 P) :
    lpVsupSet m P (PointedCone.positive ℝ ℝ) X = {lpRealSup P X} := by
  ext V; rw [mem_lpVsupSet_iff, lpIsVectorSup_nonneg_real_iff, Set.mem_singleton_iff]

private lemma mapLpMeas_proj_lpOrthantVsup [Finite Θ] [Nonempty Θ] (P : Measure[m_amb] Ω)
    {d : ℕ} (i : Fin d) (X : Θ → lpMeas (EuclideanSpace ℝ (Fin d)) ℝ m 1 P) :
    mapLpMeas (euclProjCLM i) (lpOrthantVsup P X) =
      lpRealSup P (fun θ ↦ mapLpMeas (euclProjCLM i) (X θ)) := by
  let _ := Fintype.ofFinite Θ
  refine Subtype.ext (Lp.ext ?_)
  filter_upwards [coeFn_mapLpMeas_ae (euclProjCLM i) (lpOrthantVsup P X),
    orthant_vsup_coord_ae P X, lpRealSup_coeFn_ae P (fun θ ↦ mapLpMeas (euclProjCLM i) (X θ)),
    ae_all_iff.mpr fun θ ↦ coeFn_mapLpMeas_ae (euclProjCLM i) (X θ)] with ω hproj hvsup hreal hXω
  have hproj' : (((mapLpMeas (euclProjCLM i) (lpOrthantVsup P X) : lpMeas ℝ ℝ m 1 P) :
      Lp ℝ 1 P) : Ω → ℝ) ω =
      (((lpOrthantVsup P X : Lp (EuclideanSpace ℝ (Fin d)) 1 P) :
        Ω → EuclideanSpace ℝ (Fin d)) ω).ofLp i := hproj
  rw [hproj', hvsup i, hreal]
  exact Finset.sup'_congr Finset.univ_nonempty rfl fun θ _ ↦ (hXω θ).symm

/-- Coordinate projection commutes `P`-almost everywhere with `condExpQ` on `ℝ^d`. -/
theorem coord_condExpQ_ae {𝔽 : Filtration ℕ m_amb} {P : Measure[m_amb] Ω} [IsFiniteMeasure P]
    {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q) {d : ℕ} (i : Fin d)
    (θ : Θ) (s : ℕ) (X : Lp (EuclideanSpace ℝ (Fin d)) 1 P) :
    (fun ω ↦ (((condExpQ 𝔽 hQ θ s X : lpMeas (EuclideanSpace ℝ (Fin d)) ℝ (𝔽 s) 1 P) :
        Lp (EuclideanSpace ℝ (Fin d)) 1 P) : Ω → EuclideanSpace ℝ (Fin d)) ω |>.ofLp i) =ᵐ[P]
      (((condExpQ 𝔽 hQ θ s ((EuclideanSpace.proj (𝕜 := ℝ) i :
          EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).compLp X) : lpMeas ℝ ℝ (𝔽 s) 1 P) :
        Lp ℝ 1 P) : Ω → ℝ) := by
  have hae := coeFn_mapLpMeas_ae (euclProjCLM i) (condExpQ 𝔽 hQ θ s X)
  rw [mapLpMeas_condExpQ 𝔽 hQ (euclProjCLM i) θ s X] at hae
  filter_upwards [hae.symm] with _ hω; exact hω

/-- **Definition (`\label{def:rectangle-1d}`, `\eqref{eq:rect-1d}`)**:
Scalar `$m$-rectangularity` of the model family `Q` along filtration `𝔽`. -/
def IsMRectangular (T : ℕ) (𝔽 : Filtration ℕ m_amb) {P : Measure[m_amb] Ω}
    [IsFiniteMeasure P] {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    [Finite Θ] [Nonempty Θ] : Prop :=
  ∀ t < T, ∀ X : lpMeas ℝ ℝ (𝔽 T) 1 P,
    lpRealSup P (fun θ ↦ condExpQ 𝔽 hQ θ t
      ((lpRealSup P (fun θ' ↦ condExpQ 𝔽 hQ θ' (t + 1) (X : Lp ℝ 1 P)) :
        lpMeas ℝ ℝ (𝔽 (t + 1)) 1 P) : Lp ℝ 1 P)) =
      lpRealSup P (fun θ ↦ condExpQ 𝔽 hQ θ t (X : Lp ℝ 1 P))

/-- Definitional equality for `IsMRectangular`. -/
lemma isMRectangular_def (T : ℕ) (𝔽 : Filtration ℕ m_amb) {P : Measure[m_amb] Ω}
    [IsFiniteMeasure P] {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    [Finite Θ] [Nonempty Θ] : IsMRectangular T 𝔽 hQ = (∀ t < T, ∀ X : lpMeas ℝ ℝ (𝔽 T) 1 P,
      lpRealSup P (fun θ ↦ condExpQ 𝔽 hQ θ t
        ((lpRealSup P (fun θ' ↦ condExpQ 𝔽 hQ θ' (t + 1) (X : Lp ℝ 1 P)) :
          lpMeas ℝ ℝ (𝔽 (t + 1)) 1 P) : Lp ℝ 1 P)) =
        lpRealSup P (fun θ ↦ condExpQ 𝔽 hQ θ t (X : Lp ℝ 1 P))) := by rfl

/-- Characterization of `IsMRectangular`. -/
@[simp, grind =]
lemma isMRectangular_iff {T : ℕ} {𝔽 : Filtration ℕ m_amb} {P : Measure[m_amb] Ω}
    [IsFiniteMeasure P] {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    [Finite Θ] [Nonempty Θ] : IsMRectangular T 𝔽 hQ ↔ ∀ t < T, ∀ X : lpMeas ℝ ℝ (𝔽 T) 1 P,
      lpRealSup P (fun θ ↦ condExpQ 𝔽 hQ θ t
        ((lpRealSup P (fun θ' ↦ condExpQ 𝔽 hQ θ' (t + 1) (X : Lp ℝ 1 P)) :
          lpMeas ℝ ℝ (𝔽 (t + 1)) 1 P) : Lp ℝ 1 P)) =
        lpRealSup P (fun θ ↦ condExpQ 𝔽 hQ θ t (X : Lp ℝ 1 P)) := by rfl

private lemma mapLpMeas_proj_vsup_condExpQ {𝔽 : Filtration ℕ m_amb} {P : Measure[m_amb] Ω}
    [IsFiniteMeasure P] {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
    [Finite Θ] [Nonempty Θ] {d : ℕ} (i : Fin d) (s r : ℕ)
    (Z : lpMeas (EuclideanSpace ℝ (Fin d)) ℝ (𝔽 r) 1 P) :
    mapLpMeas (euclProjCLM i) (lpOrthantVsup P (fun θ ↦ condExpQ 𝔽 hQ θ s ↑Z)) =
      lpRealSup P (fun θ ↦ condExpQ 𝔽 hQ θ s ↑(mapLpMeas (euclProjCLM i) Z)) := by
  rw [mapLpMeas_proj_lpOrthantVsup]
  have h : (fun θ ↦ mapLpMeas (euclProjCLM i) (condExpQ 𝔽 hQ θ s ↑Z)) =
      fun θ ↦ condExpQ 𝔽 hQ θ s ↑(mapLpMeas (euclProjCLM i) Z) := by
    ext θ; rw [mapLpMeas_condExpQ, ← coe_mapLpMeas]
  rw [h]

/-- Scalar `$m$-rectangularity` implies `IsPreorderRectangular` for
`ProperCone.nonnegOrthant (Fin d)` in arbitrary dimension `d : ℕ` (including `d = 0`). -/
theorem IsPreorderRectangular.of_isMRectangular {T : ℕ} {𝔽 : Filtration ℕ m_amb}
    {P : Measure[m_amb] Ω} [IsFiniteMeasure P] {Q : Θ → Measure[m_amb] Ω}
    {hQ : BoundedDensityRatio P Q} [Finite Θ] [Nonempty Θ]
    (hM : IsMRectangular T 𝔽 hQ) (d : ℕ) :
    IsPreorderRectangular T 𝔽 hQ (ProperCone.nonnegOrthant (Fin d)).toPointedCone := by
  rw [isPreorderRectangular_iff]
  intro t ht X V₁ hV₁ V₀ hV₀ W₀ hW₀
  rw [orthant_lpVsupSet_eq_singleton, Set.mem_singleton_iff] at hV₁ hV₀ hW₀
  suffices hEq : V₀ = W₀ by rw [hEq]; exact lpConeLe_refl (𝔽 t) P _ _
  refine lpMeas_eucl_ext fun i ↦ ?_
  rw [hV₀, hW₀, mapLpMeas_proj_vsup_condExpQ, hV₁, mapLpMeas_proj_vsup_condExpQ,
    mapLpMeas_proj_vsup_condExpQ]
  exact hM t ht (mapLpMeas (euclProjCLM i) X)

/-- For positive dimension `[NeZero d]`, the model family `Q` is `$m$-rectangular` if and only if
it satisfies `IsPreorderRectangular` for `ProperCone.nonnegOrthant (Fin d)`. -/
theorem isMRectangular_iff_isPreorderRectangular {T : ℕ} {𝔽 : Filtration ℕ m_amb}
    {P : Measure[m_amb] Ω} [IsFiniteMeasure P] {Q : Θ → Measure[m_amb] Ω}
    (hQ : BoundedDensityRatio P Q) [Finite Θ] [Nonempty Θ] (d : ℕ) [NeZero d] :
    IsMRectangular T 𝔽 hQ ↔
      IsPreorderRectangular T 𝔽 hQ (ProperCone.nonnegOrthant (Fin d)).toPointedCone := by
  refine ⟨fun hM ↦ IsPreorderRectangular.of_isMRectangular hM d, fun hP t ht X ↦ ?_⟩
  let i₀ : Fin d := 0
  let Xv : lpMeas (EuclideanSpace ℝ (Fin d)) ℝ (𝔽 T) 1 P := mapLpMeas (euclSingleCLM i₀) X
  let V₁ : lpMeas (EuclideanSpace ℝ (Fin d)) ℝ (𝔽 (t + 1)) 1 P :=
    lpOrthantVsup P (fun θ' ↦ condExpQ 𝔽 hQ θ' (t + 1) ↑Xv)
  let V₀ : lpMeas (EuclideanSpace ℝ (Fin d)) ℝ (𝔽 t) 1 P :=
    lpOrthantVsup P (fun θ ↦ condExpQ 𝔽 hQ θ t ↑V₁)
  let W₀ : lpMeas (EuclideanSpace ℝ (Fin d)) ℝ (𝔽 t) 1 P :=
    lpOrthantVsup P (fun θ ↦ condExpQ 𝔽 hQ θ t ↑Xv)
  have hWV : W₀ = V₀ := isPreorderRectangular_eq_of_salient hQ
    (measurableSet_nonnegOrthant d) (salient_nonnegOrthant d) hP ht Xv
    (by rw [orthant_lpVsupSet_eq_singleton]; rfl)
    (by rw [orthant_lpVsupSet_eq_singleton]; rfl)
    (by rw [orthant_lpVsupSet_eq_singleton]; rfl)
  have h := congrArg (mapLpMeas (euclProjCLM i₀)) hWV.symm
  simpa only [V₀, W₀, V₁, Xv, mapLpMeas_proj_vsup_condExpQ, mapLpMeas_proj_single] using h

end ScalarAndRectangularity

/-! ### Component-Wise Dynamic Programming -/

section ComponentwiseBellman
variable {Ω State Act Noise Θ : Type*} {m_amb : MeasurableSpace Ω}
  (𝔽 : Filtration ℕ m_amb) {P : Measure[m_amb] Ω} [IsFiniteMeasure P]
  {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
  (admStep : ℕ → (Ω → State) → Set (Ω → Act)) (F : ℕ → State → Act → Noise → State)
  (Z : ℕ → Ω → Noise)

/-- **Corollary (`\label{prop:Bellman-comp}`, `SetPreLe`)**: `\cV_t(S) ≼^t \cB_t(S)`. -/
theorem bellman_comp_preLe [Finite Θ] [Nonempty Θ] {d : ℕ}
    (ℓ : State → EuclideanSpace ℝ (Fin d)) (T : ℕ) (t : ℕ) (S : Ω → State) :
    (lpMeasCone (𝔽 t) P (ProperCone.nonnegOrthant (Fin d)).toPointedCone).SetPreLe
      (valueSet 𝔽 hQ admStep F Z ℓ T (orthantSel P d) t S)
      (backwardValueSet 𝔽 hQ admStep F Z ℓ T (orthantSel P d) t S) :=
  bellman0_1_preLe 𝔽 hQ admStep F Z (ProperCone.nonnegOrthant (Fin d)).toPointedCone
    (measurableSet_nonnegOrthant d) ℓ T (orthantSel P d) (orthantSel P d)
    (fun s _ X ↦ orthantSel_mem P d s X) (fun s _ X ↦ orthantSel_mem P d s X) t S

/-- **Corollary (`\label{prop:Bellman-comp}`, `SetCurlyLe`)**: `\cV_t(S) ≼*_t \cB_t(S)`. -/
theorem bellman_comp_curlyLe [Finite Θ] [Nonempty Θ] {d : ℕ}
    (ℓ : State → EuclideanSpace ℝ (Fin d)) (T : ℕ) (t : ℕ) (S : Ω → State) :
    (lpMeasCone (𝔽 t) P (ProperCone.nonnegOrthant (Fin d)).toPointedCone).SetCurlyLe
      (valueSet 𝔽 hQ admStep F Z ℓ T (orthantSel P d) t S)
      (backwardValueSet 𝔽 hQ admStep F Z ℓ T (orthantSel P d) t S) :=
  bellman0_1_curlyLe 𝔽 hQ admStep F Z (ProperCone.nonnegOrthant (Fin d)).toPointedCone
    (measurableSet_nonnegOrthant d) ℓ T (orthantSel P d) (orthantSel P d)
    (fun s _ X ↦ orthantSel_mem P d s X) (fun s _ X ↦ orthantSel_mem P d s X) t S

/-- **Corollary (`\label{prop:Bellman-comp}`, weak inclusions)**:
`\cB_t(S) ⊆ \cV_t(S) + ℒ_t(ℝ^d_+)` and `\cV_t(S) ⊆ \cB_t(S) - ℒ_t(ℝ^d_+)` hold without
`AssumVSup`. -/
theorem bellman_comp_weak [Finite Θ] [Nonempty Θ] {d : ℕ}
    (ℓ : State → EuclideanSpace ℝ (Fin d)) (T : ℕ) (t : ℕ) (S : Ω → State) :
    backwardValueSet 𝔽 hQ admStep F Z ℓ T (orthantSel P d) t S ⊆
        valueSet 𝔽 hQ admStep F Z ℓ T (orthantSel P d) t S +
          (lpMeasCone (𝔽 t) P (ProperCone.nonnegOrthant (Fin d)).toPointedCone :
            Set (lpMeas (EuclideanSpace ℝ (Fin d)) ℝ (𝔽 t) 1 P)) ∧
      valueSet 𝔽 hQ admStep F Z ℓ T (orthantSel P d) t S ⊆
        backwardValueSet 𝔽 hQ admStep F Z ℓ T (orthantSel P d) t S -
          (lpMeasCone (𝔽 t) P (ProperCone.nonnegOrthant (Fin d)).toPointedCone :
            Set (lpMeas (EuclideanSpace ℝ (Fin d)) ℝ (𝔽 t) 1 P)) :=
  ⟨PointedCone.setPreLe_iff.mp (bellman_comp_preLe 𝔽 hQ admStep F Z ℓ T t S),
   PointedCone.setCurlyLe_iff.mp (bellman_comp_curlyLe 𝔽 hQ admStep F Z ℓ T t S)⟩

/-- **Corollary (`\label{prop:Bellman-comp}`, strong Bellman equalities)**:
Under `IsMRectangular T 𝔽 hQ`, `\cV_t(S) = \cB_t(S) = \cR_t(S, \cV_{t+1})` for every `t < T`. -/
theorem bellman_comp_strong [Finite Θ] [Nonempty Θ] {d : ℕ}
    (ℓ : State → EuclideanSpace ℝ (Fin d)) {T : ℕ} (hM : IsMRectangular T 𝔽 hQ)
    {t : ℕ} (ht : t < T) (S : Ω → State) :
    valueSet 𝔽 hQ admStep F Z ℓ T (orthantSel P d) t S =
        backwardValueSet 𝔽 hQ admStep F Z ℓ T (orthantSel P d) t S ∧
      backwardValueSet 𝔽 hQ admStep F Z ℓ T (orthantSel P d) t S =
        oneStepRecSet 𝔽 hQ admStep F Z (orthantSel P d) t S
          (valueSet 𝔽 hQ admStep F Z ℓ T (orthantSel P d) (t + 1)) := by
  have h := bellman4 𝔽 hQ admStep F Z (measurableSet_nonnegOrthant d) (salient_nonnegOrthant d)
    ℓ T (IsPreorderRectangular.of_isMRectangular hM d)
    (orthantSel P d) (orthantSel P d) (orthantSel P d)
    (fun s _ X ↦ orthantSel_mem P d s X) (fun s _ X ↦ orthantSel_mem P d s X)
    (fun s _ X ↦ orthantSel_mem P d s X) ht S
  exact ⟨h.1.trans h.2, h.2.symm⟩

end ComponentwiseBellman

/-! ### Upper Image `\cP_t(S)` and Proposition 4.7 -/

section UpperImageBellman
variable {Ω State Act Noise E Θ : Type*} {m_amb : MeasurableSpace Ω}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  (𝔽 : Filtration ℕ m_amb) {P : Measure[m_amb] Ω} [IsFiniteMeasure P]
  {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
  (admStep : ℕ → (Ω → State) → Set (Ω → Act)) (F : ℕ → State → Act → Noise → State)
  (Z : ℕ → Ω → Noise)

section CompleteUpperImage
variable [CompleteSpace E]

/-- Dynamic upper image `\cP_t(S) = cl(\cV_t(S) + ℒ_t(C))` in `lpMeas E ℝ (𝔽 t) 1 P`. -/
def upperImageValueSet (C : PointedCone ℝ E) (ℓ : State → E) (T : ℕ)
    (sel : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P)
    (t : ℕ) (S : Ω → State) : Set (lpMeas E ℝ (𝔽 t) 1 P) :=
  closure (valueSet 𝔽 hQ admStep F Z ℓ T sel t S +
    (lpMeasCone (𝔽 t) P C : Set (lpMeas E ℝ (𝔽 t) 1 P)))

/-- Definitional formula for `upperImageValueSet`. -/
lemma upperImageValueSet_def (C : PointedCone ℝ E) (ℓ : State → E) (T : ℕ)
    (sel : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P)
    (t : ℕ) (S : Ω → State) :
    upperImageValueSet 𝔽 hQ admStep F Z C ℓ T sel t S =
      closure (valueSet 𝔽 hQ admStep F Z ℓ T sel t S +
        (lpMeasCone (𝔽 t) P C : Set (lpMeas E ℝ (𝔽 t) 1 P))) := by rfl

/-- `upperImageValueSet` is closed in `lpMeas E ℝ (𝔽 t) 1 P`. -/
theorem isClosed_upperImageValueSet (C : PointedCone ℝ E) (ℓ : State → E) (T : ℕ)
    (sel : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P)
    (t : ℕ) (S : Ω → State) :
    IsClosed (upperImageValueSet 𝔽 hQ admStep F Z C ℓ T sel t S) := isClosed_closure

/-- Selector invariance of `upperImageValueSet` across any two valid supremum selectors. -/
theorem upperImageValueSet_congr_sel (C : PointedCone ℝ E) (ℓ : State → E) (T : ℕ)
    {sel₁ sel₂ : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P}
    (hsel₁ : ∀ s ≤ T, ∀ X, sel₁ s X ∈ lpVsupSet (𝔽 s) P C X)
    (hsel₂ : ∀ s ≤ T, ∀ X, sel₂ s X ∈ lpVsupSet (𝔽 s) P C X)
    (t : ℕ) (S : Ω → State) :
    upperImageValueSet 𝔽 hQ admStep F Z C ℓ T sel₁ t S =
      upperImageValueSet 𝔽 hQ admStep F Z C ℓ T sel₂ t S := by
  rw [upperImageValueSet_def, upperImageValueSet_def,
    valueSet_add_cone_eq 𝔽 hQ admStep F Z C ℓ T hsel₁ hsel₂ t S]

/-- Equivalent representation of `\cP_t(S)` as the closure of conditional-expectation upper
bounds over all admissible policies. -/
theorem upperImageValueSet_eq_closure_upperBounds (C : PointedCone ℝ E) (ℓ : State → E)
    {T : ℕ} {sel : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P}
    (hsel : ∀ s ≤ T, ∀ X, sel s X ∈ lpVsupSet (𝔽 s) P C X)
    {t : ℕ} (ht : t < T) (S : Ω → State) :
    upperImageValueSet 𝔽 hQ admStep F Z C ℓ T sel t S =
      closure {X : lpMeas E ℝ (𝔽 t) 1 P |
        ∃ φ, IsAdmissibleFrom admStep F Z T t S φ ∧
          ∃ (hsm : StronglyMeasurable[𝔽 T] (fun ω ↦ ℓ (rollout F Z t S φ (T - t) ω)))
            (hint : Integrable (fun ω ↦ ℓ (rollout F Z t S φ (T - t) ω)) P),
            ∀ θ : Θ, lpConeLe (𝔽 t) P C
              (condExpQ 𝔽 hQ θ t
                ((toLpMeas (𝔽 T) P hsm hint : lpMeas E ℝ (𝔽 T) 1 P) : Lp E 1 P)) X} := by
  rw [upperImageValueSet_def]
  congr 1; ext X
  rw [PointedCone.mem_add_coe_iff, valueSet_lt 𝔽 hQ admStep F Z ℓ ht sel S]
  simp only [Set.mem_ofPred_eq, ← lpConeLe_def]
  constructor
  · rintro ⟨V, ⟨φ, hφ, hsm, hint, hV⟩, hVX⟩
    subst hV
    let Y : Θ → lpMeas E ℝ (𝔽 t) 1 P := fun θ ↦
      condExpQ 𝔽 hQ θ t ((toLpMeas (𝔽 T) P hsm hint : lpMeas E ℝ (𝔽 T) 1 P) : Lp E 1 P)
    have hsup := lpIsVectorSup_iff.mp (mem_lpVsupSet_iff.mp (hsel t ht.le Y))
    exact ⟨φ, hφ, hsm, hint, fun θ ↦ lpConeLe_trans (hsup.1 θ) hVX⟩
  · rintro ⟨φ, hφ, hsm, hint, hθ⟩
    let Y : Θ → lpMeas E ℝ (𝔽 t) 1 P := fun θ ↦
      condExpQ 𝔽 hQ θ t ((toLpMeas (𝔽 T) P hsm hint : lpMeas E ℝ (𝔽 T) 1 P) : Lp E 1 P)
    have hsup := lpIsVectorSup_iff.mp (mem_lpVsupSet_iff.mp (hsel t ht.le Y))
    exact ⟨sel t Y, ⟨φ, hφ, hsm, hint, rfl⟩, hsup.2 X hθ⟩

end CompleteUpperImage

section GeneralPreorderUpperImage
variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

private lemma oneStepRecSet_valueSet_add_cone_subset (C : PointedCone ℝ E)
    (hCm : MeasurableSet (C : Set E)) (ℓ : State → E) {T : ℕ}
    {selV selR : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P}
    (hselV : ∀ s ≤ T, ∀ X, selV s X ∈ lpVsupSet (𝔽 s) P C X)
    (hselR : ∀ s ≤ T, ∀ X, selR s X ∈ lpVsupSet (𝔽 s) P C X)
    {t : ℕ} (ht : t < T) (S : Ω → State) :
    oneStepRecSet 𝔽 hQ admStep F Z selR t S
        (fun S' ↦ valueSet 𝔽 hQ admStep F Z ℓ T selV (t + 1) S' +
          (lpMeasCone (𝔽 (t + 1)) P C : Set (lpMeas E ℝ (𝔽 (t + 1)) 1 P))) ⊆
      valueSet 𝔽 hQ admStep F Z ℓ T selV t S +
        (lpMeasCone (𝔽 t) P C : Set (lpMeas E ℝ (𝔽 t) 1 P)) := by
  intro R hR; rw [mem_oneStepRecSet_iff] at hR; obtain ⟨u, hu, X, hX, rfl⟩ := hR
  obtain ⟨W, hW, hWX⟩ := PointedCone.mem_add_coe_iff.mp hX; rw [← lpConeLe_def] at hWX
  have hR₀_mem : selR t (fun θ ↦ condExpQ 𝔽 hQ θ t (W : Lp E 1 P)) ∈
      oneStepRecSet 𝔽 hQ admStep F Z selR t S (valueSet 𝔽 hQ admStep F Z ℓ T selV (t + 1)) := by
    rw [mem_oneStepRecSet_iff]; exact ⟨u, hu, W, hW, rfl⟩
  obtain ⟨V, hV, hVR₀⟩ := PointedCone.setPreLe_iff_forall_exists.mp
    (bellman1_preLe 𝔽 hQ admStep F Z C hCm ℓ T selV selR hselV hselR ht S) _ hR₀_mem
  rw [← lpConeLe_def] at hVR₀
  have hR₀R := vsup_mono (𝔽 t) P C (fun θ ↦ condExpQ_mono_pointedCone hQ C hCm hWX θ)
    (hselR t ht.le _) (hselR t ht.le _)
  exact PointedCone.mem_add_coe_iff.mpr ⟨V, hV, lpConeLe_trans hVR₀ hR₀R⟩

/-- **General Preorder Upper-Image Weak Bellman Inclusion**:
whenever `X ↦ selR t (𝔼_t[X])` is `L¹`-continuous, `\cR_t(S, \cP_{t+1}) ⊆ \cP_t(S)`. -/
theorem upperImage_bellman_subset (C : PointedCone ℝ E) (hCm : MeasurableSet (C : Set E))
    (ℓ : State → E) {T : ℕ}
    {selV selR : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P}
    (hselV : ∀ s ≤ T, ∀ X, selV s X ∈ lpVsupSet (𝔽 s) P C X)
    (hselR : ∀ s ≤ T, ∀ X, selR s X ∈ lpVsupSet (𝔽 s) P C X)
    {t : ℕ} (ht : t < T)
    (hcont : Continuous (fun X : lpMeas E ℝ (𝔽 (t + 1)) 1 P ↦
      selR t (fun θ ↦ condExpQ 𝔽 hQ θ t (X : Lp E 1 P))))
    (S : Ω → State) :
    oneStepRecSet 𝔽 hQ admStep F Z selR t S
        (upperImageValueSet 𝔽 hQ admStep F Z C ℓ T selV (t + 1)) ⊆
      upperImageValueSet 𝔽 hQ admStep F Z C ℓ T selV t S := by
  intro R hR; rw [mem_oneStepRecSet_iff] at hR; obtain ⟨u, hu, X, hX, rfl⟩ := hR
  let A := valueSet 𝔽 hQ admStep F Z ℓ T selV (t + 1) (nextState F Z t S u) +
    (lpMeasCone (𝔽 (t + 1)) P C : Set (lpMeas E ℝ (𝔽 (t + 1)) 1 P))
  let f := fun Y : lpMeas E ℝ (𝔽 (t + 1)) 1 P ↦ selR t (fun θ ↦ condExpQ 𝔽 hQ θ t (Y : Lp E 1 P))
  have hfA : f '' A ⊆ upperImageValueSet 𝔽 hQ admStep F Z C ℓ T selV t S := by
    rintro _ ⟨Y, hY, rfl⟩
    refine subset_closure
      (oneStepRecSet_valueSet_add_cone_subset 𝔽 hQ admStep F Z C hCm ℓ hselV hselR ht S ?_)
    rw [mem_oneStepRecSet_iff]; exact ⟨u, hu, Y, hY, rfl⟩
  have hmem : f X ∈ f '' closure A := ⟨X, by rwa [upperImageValueSet_def] at hX, rfl⟩
  exact (closure_minimal hfA (isClosed_upperImageValueSet 𝔽 hQ admStep F Z C ℓ T selV t S))
    (image_closure_subset_closure_image hcont hmem)

/-- **General Preorder Upper-Image Strong Bellman Equality**:
when `C` is salient, `Q` satisfies `IsPreorderRectangular`, and `X ↦ selR t (𝔼_t[X])` is
`L¹`-continuous, `\cP_t(S) = cl(\cR_t(S, \cP_{t+1}))`. -/
theorem upperImage_bellman_eq {C : PointedCone ℝ E} (hCm : MeasurableSet (C : Set E))
    (hC : (C : ConvexCone ℝ E).Salient) (ℓ : State → E) {T : ℕ}
    (hrect : IsPreorderRectangular T 𝔽 hQ C)
    {selV selR : ∀ s, (Θ → lpMeas E ℝ (𝔽 s) 1 P) → lpMeas E ℝ (𝔽 s) 1 P}
    (hselV : ∀ s ≤ T, ∀ X, selV s X ∈ lpVsupSet (𝔽 s) P C X)
    (hselR : ∀ s ≤ T, ∀ X, selR s X ∈ lpVsupSet (𝔽 s) P C X)
    {t : ℕ} (ht : t < T)
    (hcont : Continuous (fun X : lpMeas E ℝ (𝔽 (t + 1)) 1 P ↦
      selR t (fun θ ↦ condExpQ 𝔽 hQ θ t (X : Lp E 1 P))))
    (S : Ω → State) :
    upperImageValueSet 𝔽 hQ admStep F Z C ℓ T selV t S =
      closure (oneStepRecSet 𝔽 hQ admStep F Z selR t S
        (upperImageValueSet 𝔽 hQ admStep F Z C ℓ T selV (t + 1))) := by
  rw [upperImageValueSet_def]
  refine Set.Subset.antisymm (closure_minimal ?_ isClosed_closure)
    (closure_minimal (by
        rw [← upperImageValueSet_def]
        exact upperImage_bellman_subset 𝔽 hQ admStep F Z C hCm ℓ hselV hselR ht hcont S)
      isClosed_closure)
  rintro Z₀ ⟨V, hV, c, hc, rfl⟩
  rw [(bellman4 𝔽 hQ admStep F Z hCm hC ℓ T hrect selV selR selV hselV hselR hselV ht S).1,
    mem_oneStepRecSet_iff] at hV
  obtain ⟨u, hu, W, hW, rfl⟩ := hV
  let c' : lpMeas E ℝ (𝔽 (t + 1)) 1 P := lpMeasIncl (𝔽.mono (Nat.le_succ t)) c
  have hc' : c' ∈ lpMeasCone (𝔽 (t + 1)) P C :=
    (mem_lpMeasCone_lpMeasIncl_iff (𝔽.mono (Nat.le_succ t)) c).mpr hc
  have hWc' : W + c' ∈ upperImageValueSet 𝔽 hQ admStep F Z C ℓ T selV (t + 1)
      (nextState F Z t S u) := by
    rw [upperImageValueSet_def]; exact subset_closure ⟨W, hW, c', hc', rfl⟩
  refine subset_closure ?_; rw [mem_oneStepRecSet_iff]; refine ⟨u, hu, W + c', hWc', ?_⟩
  have hce : (fun θ ↦ condExpQ 𝔽 hQ θ t (((W + c' : lpMeas E ℝ (𝔽 (t + 1)) 1 P) : Lp E 1 P))) =
      fun θ ↦ condExpQ 𝔽 hQ θ t (W : Lp E 1 P) + c := by
    ext θ; rw [Submodule.coe_add, coe_lpMeasIncl, condExpQ_add_lpMeas]
  rw [hce]
  have hmem1 : selR t (fun θ ↦ condExpQ 𝔽 hQ θ t (W : Lp E 1 P)) + c ∈
      lpVsupSet (𝔽 t) P C (fun θ ↦ condExpQ 𝔽 hQ θ t (W : Lp E 1 P) + c) := by
    rw [invariantSup_d_lpMeas]; exact ⟨_, hselR t ht.le _, c, rfl, rfl⟩
  exact invariantSup_c (𝔽 t) P hC hmem1 (hselR t ht.le _)

end GeneralPreorderUpperImage
end UpperImageBellman

/-! ### Component-Wise Upper-Image Continuity and Bellman Principles -/

section OrthantUpperImageBellman
variable {Ω State Act Noise Θ : Type*} {m_amb : MeasurableSpace Ω}
  (𝔽 : Filtration ℕ m_amb) {P : Measure[m_amb] Ω} [IsFiniteMeasure P]
  {Q : Θ → Measure[m_amb] Ω} (hQ : BoundedDensityRatio P Q)
  (admStep : ℕ → (Ω → State) → Set (Ω → Act)) (F : ℕ → State → Act → Noise → State)
  (Z : ℕ → Ω → Noise)

/-- Explicit `L¹` Lipschitz bound for `X ↦ orthantSel P d t (fun θ ↦ condExpQ 𝔽 hQ θ t X)`. -/
theorem norm_orthantSel_condExpQ_sub_le [Fintype Θ] [Nonempty Θ] {d : ℕ} (t s : ℕ)
    (X Y : lpMeas (EuclideanSpace ℝ (Fin d)) ℝ (𝔽 s) 1 P) :
    ‖orthantSel P d t (fun θ ↦ condExpQ 𝔽 hQ θ t
        (X : Lp (EuclideanSpace ℝ (Fin d)) 1 P)) -
      orthantSel P d t (fun θ ↦ condExpQ 𝔽 hQ θ t
        (Y : Lp (EuclideanSpace ℝ (Fin d)) 1 P))‖ ≤
      (∑ θ : Θ, (((hQ θ).choose_spec.choose : ℝ) / ((hQ θ).choose : ℝ))) * ‖X - Y‖ := by
  let EX : Θ → lpMeas (EuclideanSpace ℝ (Fin d)) ℝ (𝔽 t) 1 P :=
    fun θ ↦ condExpQ 𝔽 hQ θ t (X : Lp (EuclideanSpace ℝ (Fin d)) 1 P)
  let EY : Θ → lpMeas (EuclideanSpace ℝ (Fin d)) ℝ (𝔽 t) 1 P :=
    fun θ ↦ condExpQ 𝔽 hQ θ t (Y : Lp (EuclideanSpace ℝ (Fin d)) 1 P)
  change ‖orthantSel P d t EX - orthantSel P d t EY‖ ≤ _
  rw [orthantSel_apply, orthantSel_apply, ← Submodule.norm_coe, Submodule.coe_sub]
  calc ‖(lpOrthantVsup P EX : Lp (EuclideanSpace ℝ (Fin d)) 1 P) -
        (lpOrthantVsup P EY : Lp (EuclideanSpace ℝ (Fin d)) 1 P)‖
      ≤ ∑ θ : Θ, ‖(EX θ : Lp (EuclideanSpace ℝ (Fin d)) 1 P) -
          (EY θ : Lp (EuclideanSpace ℝ (Fin d)) 1 P)‖ :=
        norm_lpOrthantVsup_sub_lpOrthantVsup_le P EX EY
    _ ≤ ∑ θ : Θ, (((hQ θ).choose_spec.choose : ℝ) / ((hQ θ).choose : ℝ)) *
          ‖(X : Lp (EuclideanSpace ℝ (Fin d)) 1 P) -
            (Y : Lp (EuclideanSpace ℝ (Fin d)) 1 P)‖ :=
        Finset.sum_le_sum fun θ _ ↦ norm_condExpQ_sub_le hQ θ t (hQ θ).choose_spec.choose_spec.1
          (hQ θ).choose_spec.choose_spec.2.1 (hQ θ).choose_spec.choose_spec.2.2 _ _
    _ = (∑ θ : Θ, (((hQ θ).choose_spec.choose : ℝ) / ((hQ θ).choose : ℝ))) * ‖X - Y‖ := by
        rw [← Submodule.coe_sub, Submodule.norm_coe, Finset.sum_mul]

/-- `L¹`-norm continuity of `X ↦ orthantSel P d t (fun θ ↦ condExpQ 𝔽 hQ θ t X)`. -/
theorem continuous_orthantSel_condExpQ [Finite Θ] [Nonempty Θ] {d : ℕ} (t s : ℕ) :
    Continuous (fun X : lpMeas (EuclideanSpace ℝ (Fin d)) ℝ (𝔽 s) 1 P ↦
      orthantSel P d t (fun θ ↦ condExpQ 𝔽 hQ θ t
        (X : Lp (EuclideanSpace ℝ (Fin d)) 1 P))) := by
  let _ := Fintype.ofFinite Θ
  let K : ℝ≥0 := ∑ θ : Θ, (hQ θ).choose_spec.choose / (hQ θ).choose
  refine (LipschitzWith.of_dist_le_mul (K := K) fun X Y ↦ ?_).continuous
  rw [dist_eq_norm, dist_eq_norm]
  have hK : (K : ℝ) = ∑ θ : Θ, (((hQ θ).choose_spec.choose : ℝ) / ((hQ θ).choose : ℝ)) := by
    simp [K, NNReal.coe_sum, NNReal.coe_div]
  rw [hK]; exact norm_orthantSel_condExpQ_sub_le 𝔽 hQ t s X Y

/-- **Proposition (`\label{prop:Bellman-comp2}`, `\eqref{eq:P1}`)**:
`\cR_t(S, \cP_{t+1}) ⊆ \cP_t(S)` for every `t < T` under `orthantSel`. -/
theorem bellman_comp2_subset [Finite Θ] [Nonempty Θ] {d : ℕ}
    (ℓ : State → EuclideanSpace ℝ (Fin d)) {T t : ℕ} (ht : t < T) (S : Ω → State) :
    oneStepRecSet 𝔽 hQ admStep F Z (orthantSel P d) t S
        (upperImageValueSet 𝔽 hQ admStep F Z
          (ProperCone.nonnegOrthant (Fin d)).toPointedCone ℓ T (orthantSel P d) (t + 1)) ⊆
      upperImageValueSet 𝔽 hQ admStep F Z
        (ProperCone.nonnegOrthant (Fin d)).toPointedCone ℓ T (orthantSel P d) t S :=
  upperImage_bellman_subset 𝔽 hQ admStep F Z (ProperCone.nonnegOrthant (Fin d)).toPointedCone
    (measurableSet_nonnegOrthant d) ℓ
    (fun s _ X ↦ orthantSel_mem P d s X) (fun s _ X ↦ orthantSel_mem P d s X)
    ht (continuous_orthantSel_condExpQ 𝔽 hQ t (t + 1)) S

/-- **Proposition (`\label{prop:Bellman-comp2}`, `\eqref{eq:P2}`)**:
Under `IsMRectangular T 𝔽 hQ`, `\cP_t(S) = cl(\cR_t(S, \cP_{t+1}))` for every `t < T`. -/
theorem bellman_comp2_eq_of_isMRectangular [Finite Θ] [Nonempty Θ] {d : ℕ}
    (ℓ : State → EuclideanSpace ℝ (Fin d)) {T : ℕ} (hM : IsMRectangular T 𝔽 hQ)
    {t : ℕ} (ht : t < T) (S : Ω → State) :
    upperImageValueSet 𝔽 hQ admStep F Z
        (ProperCone.nonnegOrthant (Fin d)).toPointedCone ℓ T (orthantSel P d) t S =
      closure (oneStepRecSet 𝔽 hQ admStep F Z (orthantSel P d) t S
        (upperImageValueSet 𝔽 hQ admStep F Z
          (ProperCone.nonnegOrthant (Fin d)).toPointedCone ℓ T (orthantSel P d) (t + 1))) :=
  upperImage_bellman_eq 𝔽 hQ admStep F Z (measurableSet_nonnegOrthant d) (salient_nonnegOrthant d)
    ℓ (IsPreorderRectangular.of_isMRectangular hM d)
    (fun s _ X ↦ orthantSel_mem P d s X) (fun s _ X ↦ orthantSel_mem P d s X)
    ht (continuous_orthantSel_condExpQ 𝔽 hQ t (t + 1)) S

end OrthantUpperImageBellman

end Papers.arxiv_2407_00266
