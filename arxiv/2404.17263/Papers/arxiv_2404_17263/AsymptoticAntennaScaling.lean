module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Elfiatoure, Mohammadali Mohammadi,
   Hien Quoc Ngo, Hyundong Shin, Michail Matthaiou, "Multiple-Target Detection in Cell-Free
   Massive MIMO-Assisted ISAC", arXiv:2404.17263 (v2), https://arxiv.org/abs/2404.17263.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.StrongLaw
public import Papers.arxiv_2404_17263.UplinkGaussianLaws

import PaperLib.Probability.Independence.BorelCantelli
import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Complex.Euclidean.Space
import TauCeti.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Affine
import TauCeti.Probability.Distributions.Gaussian.ProperComplex.Moments
import TauCeti.Probability.Independence.InfinitePi
import TauCeti.Probability.StrongLaw

/-!
# Asymptotic Antenna Scaling Analysis (Case II: $N \to \infty$, Fixed $M_c, M_s$)

Formalization of the Case II large-antenna asymptotic analysis from Section III-B of the paper under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- Canonical infinite-antenna probability space `InfiniteAntennaPilotSpace`, product probability
  measure `infiniteAntennaPilotMeasure`, finite-antenna prefix projections `truncAntenna`, and
  exact measure-preservation `measurePreserving_truncAntenna` onto `uplinkPilotMeasure`.
- Per-antenna channel and MMSE estimate coordinates `antG` and `antGHat`, exact inner-product
  decompositions, and single-antenna expectation identities.
- Strong-law almost-sure convergence for the desired communication signal (`Eq. (35)`) and
  inter-user interference (`Eq. (36a)`) via `TauCeti.Probability.strong_law_ae_infinitePi`.
- General fourth-moment Borel–Cantelli strong law
  `tendsto_ae_div_nat_zero_of_iIndepFun_bounded_fourth_moment` for independent centered complex
  sequences, yielding almost-sure vanishing of deterministic LoS sensing interference (`Eq. (36b)`).
- Full Case II received-signal convergence `tendsto_ae_caseII_receivedSignal` (`Eq. (37)`,
  `L995–1000`) and its product-space version `tendsto_ae_caseII_receivedSignal_prod`.

## Main declarations

- `Papers.arxiv_2404_17263.InfiniteAntennaPilotSpace`,
  `Papers.arxiv_2404_17263.infiniteAntennaPilotMeasure`,
  `Papers.arxiv_2404_17263.truncAntenna`,
  `Papers.arxiv_2404_17263.measurePreserving_truncAntenna`
- `Papers.arxiv_2404_17263.antG`, `Papers.arxiv_2404_17263.antGHat`,
  `Papers.arxiv_2404_17263.ebarFin`
- `Papers.arxiv_2404_17263.tendsto_ae_div_nat_zero_of_iIndepFun_bounded_fourth_moment`
- `Papers.arxiv_2404_17263.tendsto_ae_caseII_desiredSignal`,
  `Papers.arxiv_2404_17263.tendsto_ae_caseII_interUserInterference`,
  `Papers.arxiv_2404_17263.tendsto_ae_caseII_sensingInterference`,
  `Papers.arxiv_2404_17263.caseIIMrReceivedSignal`,
  `Papers.arxiv_2404_17263.tendsto_ae_caseII_receivedSignal`,
  `Papers.arxiv_2404_17263.tendsto_ae_caseII_receivedSignal_prod`

## Source correspondence

- `Final.tex` (`arXiv:2404.17263v2`):
  - Section III (`L891–904`), Eq. `(29)`: `caseIIEqualPowerCom`,
    `caseIIEqualPowerSen`, `ebarFin`.
  - Section III-B (`L968–1003`):
    - Eq. `(35)` (`\label{eq:lyk}`, `L975–978`): `tendsto_ae_caseII_desiredSignal`.
    - Eq. `(36a)` (`\label{eq:IUI}`, `L986`): `tendsto_ae_caseII_interUserInterference`.
    - Eq. `(36b)` (`\label{eq:IUI}`, `L988`): `tendsto_ae_caseII_sensingInterference`.
    - Eq. `(37)` (`L995–1000`): `caseIIMrReceivedSignal`, `tendsto_ae_caseII_receivedSignal`,
      `tendsto_ae_caseII_receivedSignal_prod`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2404_17263

open MeasureTheory ProbabilityTheory Filter TauCeti TauCeti.Probability
open scoped BigOperators ComplexOrder ENNReal Matrix Topology

/-! ### Section 1: Infinite-Antenna Sample Space, Measure, and Truncations -/

/-- Canonical single-antenna slice measure across `M` APs, with `K` complex fading entries and `τt`
complex pilot noise entries per AP. -/
noncomputable def antSliceMeasure (M K τt : ℕ) :
    Measure (Fin M → (Fin K → ℂ) × (Fin τt → ℂ)) :=
  Measure.pi fun _ : Fin M ↦
    (properComplexGaussianMeasure (0 : Fin K → ℂ) 1).prod
      (properComplexGaussianMeasure (0 : Fin τt → ℂ) 1)

lemma antSliceMeasure_def (M K τt : ℕ) :
    antSliceMeasure M K τt =
      Measure.pi fun _ : Fin M ↦
        (properComplexGaussianMeasure (0 : Fin K → ℂ) 1).prod
          (properComplexGaussianMeasure (0 : Fin τt → ℂ) 1) :=
  (rfl)

instance isProbabilityMeasure_antSliceMeasure (M K τt : ℕ) :
    IsProbabilityMeasure (antSliceMeasure M K τt) := by
  rw [antSliceMeasure_def]
  infer_instance

/-- Canonical infinite-antenna probability space indexing antenna elements `n : ℕ` across fixed
`M` APs, `K` UEs, and pilot length `τt`. -/
abbrev InfiniteAntennaPilotSpace (M K τt : ℕ) : Type :=
  ℕ → Fin M → (Fin K → ℂ) × (Fin τt → ℂ)

/-- Canonical product probability measure `Measure.infinitePi` over antenna index `n : ℕ`. -/
noncomputable def infiniteAntennaPilotMeasure (M K τt : ℕ) :
    Measure (InfiniteAntennaPilotSpace M K τt) :=
  Measure.infinitePi fun _ : ℕ ↦ antSliceMeasure M K τt

lemma infiniteAntennaPilotMeasure_def (M K τt : ℕ) :
    infiniteAntennaPilotMeasure M K τt =
      Measure.infinitePi fun _ : ℕ ↦ antSliceMeasure M K τt :=
  (rfl)

instance isProbabilityMeasure_infiniteAntennaPilotMeasure (M K τt : ℕ) :
    IsProbabilityMeasure (infiniteAntennaPilotMeasure M K τt) := by
  rw [infiniteAntennaPilotMeasure_def]
  infer_instance

/-- Finite-antenna prefix projection from `InfiniteAntennaPilotSpace M K τt` onto
`UplinkPilotSpace M K τt N`. -/
def truncAntenna {M K τt : ℕ} (N : ℕ) (ω : InfiniteAntennaPilotSpace M K τt) :
    UplinkPilotSpace M K τt N :=
  fun m ↦ (fun k n ↦ (ω n.val m).1 k, Matrix.of fun n t ↦ (ω n.val m).2 t)

lemma truncAntenna_def {M K τt : ℕ} (N : ℕ) (ω : InfiniteAntennaPilotSpace M K τt) :
    truncAntenna N ω =
      fun m ↦ (fun k n ↦ (ω n.val m).1 k, Matrix.of fun n t ↦ (ω n.val m).2 t) :=
  (rfl)

@[simp]
lemma truncAntenna_apply {M K τt : ℕ} (N : ℕ) (ω : InfiniteAntennaPilotSpace M K τt)
    (m : Fin M) :
    truncAntenna N ω m =
      (fun k n ↦ (ω n.val m).1 k, Matrix.of fun n t ↦ (ω n.val m).2 t) :=
  (rfl)

@[fun_prop]
lemma measurable_truncAntenna (M K τt N : ℕ) :
    Measurable (truncAntenna N : InfiniteAntennaPilotSpace M K τt → UplinkPilotSpace M K τt N) := by
  refine measurable_pi_iff.mpr fun m ↦ Measurable.prodMk ?_ ?_
  · refine measurable_pi_iff.mpr fun k ↦ measurable_pi_iff.mpr fun n ↦ ?_
    exact (measurable_pi_apply k).comp (measurable_fst.comp ((measurable_pi_apply m).comp
      (measurable_pi_apply n.val)))
  · refine Measurable.of_eval_matrix _ fun n t ↦ ?_
    exact (measurable_pi_apply t).comp (measurable_snd.comp ((measurable_pi_apply m).comp
      (measurable_pi_apply n.val)))

private lemma map_star_properComplexGaussianMeasure_one_ant {ι : Type*} [Fintype ι]
    [DecidableEq ι] :
    (properComplexGaussianMeasure (0 : ι → ℂ) 1).map (fun z : ι → ℂ ↦ star z) =
      properComplexGaussianMeasure (0 : ι → ℂ) 1 := by
  let D : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
    Matrix.diagonal (Sum.elim (fun _ : ι ↦ (1 : ℝ)) (fun _ : ι ↦ (-1 : ℝ)))
  have hDcov : D * complexGaussianRealCovariance (1 : Matrix ι ι ℂ) * D.transpose =
      complexGaussianRealCovariance (1 : Matrix ι ι ℂ) := by
    ext a b
    rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]
    rcases a with i | i <;> rcases b with j | j <;> by_cases hij : i = j <;> simp [hij]
  have hmap := map_affine_multivariateGaussian (complexToRealEuclidean ι (0 : ι → ℂ))
    ((posSemidef_complexGaussianRealCovariance_iff (1 : Matrix ι ι ℂ)).2
      Matrix.PosDef.one.posSemidef) D 0
  simp only [map_zero, add_zero, hDcov] at hmap
  have hcomp : (fun z : ι → ℂ ↦ star z) ∘ (complexToRealEuclidean ι).symm =
      (complexToRealEuclidean ι).symm ∘ D.toEuclideanLin := by
    funext x
    apply (complexToRealEuclidean ι).injective
    ext k
    rcases k with i | i <;> simp [D, Matrix.mulVec_diagonal]
  have hm1 : Measurable (fun z : ι → ℂ ↦ star z) :=
    Measurable.of_eval fun i ↦ continuous_star.measurable.comp (measurable_pi_apply i)
  rw [properComplexGaussianMeasure_def, Measure.map_map hm1 (by fun_prop), hcomp,
    ← Measure.map_map (by fun_prop) (by fun_prop)]
  simp only [map_zero] at hmap ⊢
  rw [hmap]

private lemma measurePreserving_matrixOf_pi_properComplexGaussian (N τt : ℕ) :
    MeasurePreserving (fun q : Fin N → Fin τt → ℂ ↦ Matrix.of fun n t ↦ q n t)
      (Measure.pi fun _ : Fin N ↦ properComplexGaussianMeasure (0 : Fin τt → ℂ) 1)
      (stdComplexGaussianMatrix N τt) := by
  have hm_of : Measurable (fun q : Fin N → Fin τt → ℂ ↦ Matrix.of fun n t ↦ q n t) :=
    Measurable.of_eval_matrix _ fun n t ↦ (measurable_pi_apply t).comp (measurable_pi_apply n)
  refine ⟨hm_of, ?_⟩
  have hm_star : Measurable (fun z : Fin τt → ℂ ↦ star z) :=
    Measurable.of_eval fun t ↦ continuous_star.measurable.comp (measurable_pi_apply t)
  have hpi_star : (Measure.pi fun _ : Fin N ↦ properComplexGaussianMeasure (0 : Fin τt → ℂ) 1).map
      (fun q n ↦ star (q n)) =
      Measure.pi fun _ : Fin N ↦ properComplexGaussianMeasure (0 : Fin τt → ℂ) 1 := by
    rw [Measure.pi_map_pi fun _ ↦ hm_star.aemeasurable]
    congr 1
    funext _
    exact map_star_properComplexGaussianMeasure_one_ant
  have hm_pi_star : Measurable (fun q : Fin N → Fin τt → ℂ ↦ fun n ↦ star (q n)) :=
    measurable_pi_iff.mpr fun n ↦ hm_star.comp (measurable_pi_apply n)
  rw [stdComplexGaussianMatrix_def, complexGaussianMatrix_def]
  calc (Measure.pi fun _ : Fin N ↦ properComplexGaussianMeasure (0 : Fin τt → ℂ) 1).map
        (fun q : Fin N → Fin τt → ℂ ↦ Matrix.of fun n t ↦ q n t)
      = ((Measure.pi fun _ : Fin N ↦ properComplexGaussianMeasure (0 : Fin τt → ℂ) 1).map
          (fun q n ↦ star (q n))).map
          (fun q : Fin N → Fin τt → ℂ ↦ Matrix.of fun n t ↦ q n t) := by rw [hpi_star]
    _ = (Measure.pi fun _ : Fin N ↦ properComplexGaussianMeasure (0 : Fin τt → ℂ) 1).map
          ((fun q : Fin N → Fin τt → ℂ ↦ Matrix.of fun n t ↦ q n t) ∘
            fun q n ↦ star (q n)) := Measure.map_map hm_of hm_pi_star
    _ = _ := by congr 1; funext q; ext n t; simp

private noncomputable def uncurryFunEquiv (A B : ℕ) :
    (Fin A → Fin B → ℂ) ≃ᵐ (Fin A × Fin B → ℂ) where
  toFun q p := q p.1 p.2
  invFun v a b := v (a, b)
  left_inv _ := rfl
  right_inv _ := rfl
  measurable_toFun :=
    Measurable.of_eval fun p ↦ (measurable_pi_apply p.2).comp (measurable_pi_apply p.1)
  measurable_invFun :=
    Measurable.of_eval fun a ↦ Measurable.of_eval fun b ↦ measurable_pi_apply (a, b)

private lemma measurePreserving_uncurry_pi_properComplexGaussian (A B : ℕ) :
    MeasurePreserving (uncurryFunEquiv A B)
      (Measure.pi fun _ : Fin A ↦ properComplexGaussianMeasure (0 : Fin B → ℂ) 1)
      (properComplexGaussianMeasure (0 : Fin A × Fin B → ℂ) 1) := by
  refine ⟨(uncurryFunEquiv A B).measurable, ?_⟩
  have hm_vec : Measurable (fun X : Matrix (Fin A) (Fin B) ℂ ↦ (Xᴴ).vec) :=
    Measurable.of_eval fun _ ↦ continuous_star.measurable.comp Matrix.measurable_apply
  have hm_mat : Measurable (fun q : Fin A → Fin B → ℂ ↦
      (0 : Matrix (Fin A) (Fin B) ℂ) + Matrix.of fun r c ↦ star (q r c)) :=
    Measurable.of_eval_matrix _ fun r c ↦ measurable_const.add
      (continuous_star.measurable.comp ((measurable_pi_apply c).comp (measurable_pi_apply r)))
  have hvec := map_vec_conjTranspose_stdComplexGaussianMatrix A B
  rw [stdComplexGaussianMatrix_def, complexGaussianMatrix_def,
    Measure.map_map hm_vec hm_mat] at hvec
  rw [← hvec]
  congr 1
  funext q
  ext ⟨a, b⟩
  simp [uncurryFunEquiv]

private lemma measurePreserving_transpose_pi_properComplexGaussian (N K : ℕ) :
    MeasurePreserving (fun (q : Fin N → Fin K → ℂ) (k : Fin K) (n : Fin N) ↦ q n k)
      (Measure.pi fun _ : Fin N ↦ properComplexGaussianMeasure (0 : Fin K → ℂ) 1)
      (Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1) := by
  have hm_swap : Measurable (fun v : Fin N × Fin K → ℂ ↦ v ∘ Prod.swap) :=
    Measurable.of_eval fun p ↦ measurable_pi_apply p.swap
  have hswap : MeasurePreserving (fun v : Fin N × Fin K → ℂ ↦ v ∘ Prod.swap)
      (properComplexGaussianMeasure (0 : Fin N × Fin K → ℂ) 1)
      (properComplexGaussianMeasure (0 : Fin K × Fin N → ℂ) 1) := by
    refine ⟨hm_swap, ?_⟩
    have hsub : (1 : Matrix (Fin N × Fin K) (Fin N × Fin K) ℂ).submatrix Prod.swap Prod.swap =
        1 := by
      ext i j
      simp [Matrix.one_apply, Prod.swap_inj]
    simpa [hsub] using map_comp_properComplexGaussianMeasure (0 : Fin N × Fin K → ℂ)
      Matrix.PosDef.one.posSemidef (Prod.swap : Fin K × Fin N → Fin N × Fin K)
  have hcomp := ((measurePreserving_uncurry_pi_properComplexGaussian K N).symm.comp
    (hswap.comp (measurePreserving_uncurry_pi_properComplexGaussian N K)))
  exact hcomp

private lemma measurePreserving_swapFinPi {α : Type*} [MeasurableSpace α] (P : Measure α)
    [IsProbabilityMeasure P] (N M : ℕ) :
    MeasurePreserving (fun (x : Fin N → Fin M → α) (m : Fin M) (n : Fin N) ↦ x n m)
      (Measure.pi fun _ : Fin N ↦ Measure.pi fun _ : Fin M ↦ P)
      (Measure.pi fun _ : Fin M ↦ Measure.pi fun _ : Fin N ↦ P) := by
  let e : ((n : Fin N) × (fun _ : Fin N ↦ Fin M) n) ≃
      ((m : Fin M) × (fun _ : Fin M ↦ Fin N) m) :=
    (Equiv.sigmaEquivProd (Fin N) (Fin M)).trans
      ((Equiv.prodComm (Fin N) (Fin M)).trans (Equiv.sigmaEquivProd (Fin M) (Fin N)).symm)
  have h1 := (measurePreserving_piCurry (fun (_ : Fin N) (_ : Fin M) ↦ P)).symm
  have h2 := measurePreserving_piCongrLeft (fun (_ : (m : Fin M) × (fun _ : Fin M ↦ Fin N) m) ↦ P) e
  have h3 := measurePreserving_piCurry (fun (_ : Fin M) (_ : Fin N) ↦ P)
  exact h3.comp (h2.comp h1)

/-- Truncating `infiniteAntennaPilotMeasure` to the first `N` antennas preserves the measure
onto `uplinkPilotMeasure M K τt N`. -/
theorem measurePreserving_truncAntenna (M K τt N : ℕ) :
    MeasurePreserving (truncAntenna N)
      (infiniteAntennaPilotMeasure M K τt) (uplinkPilotMeasure M K τt N) := by
  have h_pref : MeasurePreserving
      (fun (ω : InfiniteAntennaPilotSpace M K τt) (n : Fin N) ↦ ω n.val)
      (infiniteAntennaPilotMeasure M K τt)
      (Measure.pi fun _ : Fin N ↦ antSliceMeasure M K τt) := by
    refine ⟨measurable_pi_iff.mpr fun n ↦ measurable_pi_apply n.val, ?_⟩
    rw [infiniteAntennaPilotMeasure_def,
      ← Measure.infinitePi_eq_pi (μ := fun _ : Fin N ↦ antSliceMeasure M K τt)]
    exact Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective
  have h_swap : MeasurePreserving
      (fun (x : Fin N → Fin M → (Fin K → ℂ) × (Fin τt → ℂ)) (m : Fin M) (n : Fin N) ↦ x n m)
      (Measure.pi fun _ : Fin N ↦ antSliceMeasure M K τt)
      (Measure.pi fun _ : Fin M ↦ Measure.pi fun _ : Fin N ↦
        (properComplexGaussianMeasure (0 : Fin K → ℂ) 1).prod
          (properComplexGaussianMeasure (0 : Fin τt → ℂ) 1)) := by
    rw [antSliceMeasure_def]
    exact measurePreserving_swapFinPi _ N M
  have h_ap : MeasurePreserving
      (fun (q : Fin N → (Fin K → ℂ) × (Fin τt → ℂ)) ↦
        (fun k n ↦ (q n).1 k, Matrix.of fun n t ↦ (q n).2 t))
      (Measure.pi fun _ : Fin N ↦
        (properComplexGaussianMeasure (0 : Fin K → ℂ) 1).prod
          (properComplexGaussianMeasure (0 : Fin τt → ℂ) 1))
      ((Measure.pi fun _ : Fin K ↦ properComplexGaussianMeasure (0 : Fin N → ℂ) 1).prod
        (stdComplexGaussianMatrix N τt)) :=
    ((measurePreserving_transpose_pi_properComplexGaussian N K).prod
      (measurePreserving_matrixOf_pi_properComplexGaussian N τt)).comp
      (measurePreserving_arrowProdEquivProdArrow (Fin K → ℂ) (Fin τt → ℂ) (Fin N) _ _)
  rw [uplinkPilotMeasure_def]
  exact (measurePreserving_pi _ _ (fun _ ↦ h_ap)).comp (h_swap.comp h_pref)

/-! ### Section 2: Per-Antenna Channel and Estimate Coordinates -/

/-- Per-antenna channel coordinate `g_{mk,n} = √β_{mk} h_{mk,n}` extracted from an antenna slice. -/
noncomputable def antG {M K τt : ℕ} (β : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K)
    (slice : Fin M → (Fin K → ℂ) × (Fin τt → ℂ)) : ℂ :=
  (Real.sqrt (β m k) : ℂ) * (slice m).1 k

lemma antG_def {M K τt : ℕ} (β : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K)
    (slice : Fin M → (Fin K → ℂ) × (Fin τt → ℂ)) :
    antG β m k slice = (Real.sqrt (β m k) : ℂ) * (slice m).1 k :=
  (rfl)

@[fun_prop]
lemma measurable_antG {M K τt : ℕ} (β : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K) :
    Measurable (antG (τt := τt) β m k) :=
  measurable_const.mul ((measurable_pi_apply k).comp (measurable_fst.comp (measurable_pi_apply m)))

/-- Per-antenna MMSE channel estimate coordinate `ĝ_{mk,n}` under orthonormal pilots `Φᴴ * Φ = 1`.
-/
noncomputable def antGHat {M K τt : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (m : Fin M) (k : Fin K)
    (slice : Fin M → (Fin K → ℂ) × (Fin τt → ℂ)) : ℂ :=
  (mmseWeight (τt : ℝ) ρt (β m k) : ℂ) *
      ((Real.sqrt ((τt : ℝ) * ρt) * Real.sqrt (β m k) : ℝ) : ℂ) * (slice m).1 k +
    (mmseWeight (τt : ℝ) ρt (β m k) : ℂ) * ∑ t : Fin τt, (slice m).2 t * Φ t k

lemma antGHat_def {M K τt : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ) (Φ : Matrix (Fin τt) (Fin K) ℂ)
    (m : Fin M) (k : Fin K) (slice : Fin M → (Fin K → ℂ) × (Fin τt → ℂ)) :
    antGHat ρt β Φ m k slice =
      (mmseWeight (τt : ℝ) ρt (β m k) : ℂ) *
          ((Real.sqrt ((τt : ℝ) * ρt) * Real.sqrt (β m k) : ℝ) : ℂ) * (slice m).1 k +
        (mmseWeight (τt : ℝ) ρt (β m k) : ℂ) * ∑ t : Fin τt, (slice m).2 t * Φ t k :=
  (rfl)

@[fun_prop]
lemma measurable_antGHat {M K τt : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (m : Fin M) (k : Fin K) :
    Measurable (antGHat ρt β Φ m k) := by
  have hm1 : Measurable (fun slice : Fin M → (Fin K → ℂ) × (Fin τt → ℂ) ↦ (slice m).1 k) :=
    (measurable_pi_apply k).comp (measurable_fst.comp (measurable_pi_apply m))
  have hm2 (t : Fin τt) :
      Measurable (fun slice : Fin M → (Fin K → ℂ) × (Fin τt → ℂ) ↦ (slice m).2 t * Φ t k) :=
    ((measurable_pi_apply t).comp (measurable_snd.comp (measurable_pi_apply m))).mul_const _
  exact (measurable_const.mul hm1).add
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun t _ ↦ hm2 t))

/-- Exact decomposition of the inner product `g_{mk}^† ĝ_{mk'}` at `N` antennas as a finite sum
of i.i.d. per-antenna products. -/
theorem channelVec_dotProduct_gHat_truncAntenna_eq {M K τt : ℕ} (ρt : ℝ)
    (β : Fin M → Fin K → ℝ) {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (N : ℕ)
    (ω : InfiniteAntennaPilotSpace M K τt) (m : Fin M) (k k' : Fin K) :
    star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ
        gHat ρt β Φ (truncAntenna N ω) m k' =
      ∑ n ∈ Finset.range N, star (antG β m k (ω n)) * antGHat ρt β Φ m k' (ω n) := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun n _ ↦ congrArg₂ (· * ·) ?_ ?_
  · rw [channelVec_apply, truncAntenna_apply, antG_def]
  · have hg := congrFun (gHat_eq_linear ρt β hΦ (truncAntenna N ω) m k') n
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, truncAntenna_apply, Matrix.mul_apply,
      Matrix.of_apply] at hg
    rw [hg, antGHat_def]
    push_cast
    ring

private lemma memLp_slice_fading {M K τt : ℕ} (m : Fin M) (k : Fin K) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun s : Fin M → (Fin K → ℂ) × (Fin τt → ℂ) ↦ (s m).1 k) p
      (antSliceMeasure M K τt) := by
  have hmp : MeasurePreserving
      (fun s : Fin M → (Fin K → ℂ) × (Fin τt → ℂ) ↦ (s m).1)
      (antSliceMeasure M K τt) (properComplexGaussianMeasure (0 : Fin K → ℂ) 1) := by
    rw [antSliceMeasure_def]
    exact measurePreserving_fst.comp (measurePreserving_eval _ m)
  exact hmp.hasLaw.memLp_comp (memLp_apply_properComplexGaussianMeasure 0 1 k p hp)

private lemma memLp_slice_noise {M K τt : ℕ} (m : Fin M) (t : Fin τt) (p : ℝ≥0∞) (hp : p ≠ ∞) :
    MemLp (fun s : Fin M → (Fin K → ℂ) × (Fin τt → ℂ) ↦ (s m).2 t) p
      (antSliceMeasure M K τt) := by
  have hmp : MeasurePreserving
      (fun s : Fin M → (Fin K → ℂ) × (Fin τt → ℂ) ↦ (s m).2)
      (antSliceMeasure M K τt) (properComplexGaussianMeasure (0 : Fin τt → ℂ) 1) := by
    rw [antSliceMeasure_def]
    exact measurePreserving_snd.comp (measurePreserving_eval _ m)
  exact hmp.hasLaw.memLp_comp (memLp_apply_properComplexGaussianMeasure 0 1 t p hp)

/-- Integrability of `star (antG β m k) * antGHat ρt β Φ m k'` under `antSliceMeasure`. -/
theorem integrable_antG_mul_antGHat {M K τt : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (m : Fin M) (k k' : Fin K) :
    Integrable (fun s ↦ star (antG β m k s) * antGHat ρt β Φ m k' s)
      (antSliceMeasure M K τt) := by
  have hg : MemLp (antG (τt := τt) β m k) 2 (antSliceMeasure M K τt) :=
    (memLp_slice_fading m k 2 (by simp)).const_mul _
  have h1 : MemLp (fun s : Fin M → (Fin K → ℂ) × (Fin τt → ℂ) ↦
      (mmseWeight (τt : ℝ) ρt (β m k') : ℂ) *
        ((Real.sqrt ((τt : ℝ) * ρt) * Real.sqrt (β m k') : ℝ) : ℂ) * (s m).1 k') 2
      (antSliceMeasure M K τt) :=
    (memLp_slice_fading m k' 2 (by simp)).const_mul _
  have h2 : MemLp (fun s : Fin M → (Fin K → ℂ) × (Fin τt → ℂ) ↦
      (mmseWeight (τt : ℝ) ρt (β m k') : ℂ) * ∑ t : Fin τt, (s m).2 t * Φ t k') 2
      (antSliceMeasure M K τt) := by
    refine (memLp_finsetSum Finset.univ fun t _ ↦
      (memLp_slice_noise m t 2 (by simp)).mul_const _).const_mul _
  exact hg.star.integrable_mul (h1.add h2)

private lemma integral_eval_properComplexGaussianMeasure_zero {ι : Type*} [Fintype ι]
    [DecidableEq ι] (i : ι) :
    ∫ z : ι → ℂ, z i ∂properComplexGaussianMeasure (0 : ι → ℂ) 1 = 0 := by
  have hc := (ContinuousLinearMap.proj i : (ι → ℂ) →L[ℝ] ℂ).integral_comp_comm
    (IsGaussian.integrable_id (μ := properComplexGaussianMeasure (0 : ι → ℂ) 1))
  simpa [integral_id_properComplexGaussianMeasure] using hc

private lemma integral_slice_fading_mul_conj {M K τt : ℕ} (m : Fin M) (k k' : Fin K) :
    ∫ s : Fin M → (Fin K → ℂ) × (Fin τt → ℂ), (s m).1 k' * star ((s m).1 k)
      ∂antSliceMeasure M K τt = if k' = k then 1 else 0 := by
  have hmp : MeasurePreserving
      (fun s : Fin M → (Fin K → ℂ) × (Fin τt → ℂ) ↦ (s m).1)
      (antSliceMeasure M K τt) (properComplexGaussianMeasure (0 : Fin K → ℂ) 1) := by
    rw [antSliceMeasure_def]
    exact measurePreserving_fst.comp (measurePreserving_eval _ m)
  have hm : AEStronglyMeasurable (fun z : Fin K → ℂ ↦ z k' * star (z k))
      (properComplexGaussianMeasure (0 : Fin K → ℂ) 1) :=
    Continuous.aestronglyMeasurable
      ((continuous_apply k').mul (continuous_star.comp (continuous_apply k)))
  have hcov := integral_mul_conj_sub_properComplexGaussianMeasure (0 : Fin K → ℂ)
    (C := 1) Matrix.PosDef.one.posSemidef k' k
  simp only [Pi.zero_apply, sub_zero, Matrix.one_apply] at hcov
  simpa [Function.comp_def] using (hmp.hasLaw.integral_comp hm).trans hcov

private lemma integral_slice_conj_fading_mul_noise {M K τt : ℕ} (m : Fin M) (k : Fin K)
    (t : Fin τt) :
    ∫ s : Fin M → (Fin K → ℂ) × (Fin τt → ℂ), star ((s m).1 k) * (s m).2 t
      ∂antSliceMeasure M K τt = 0 := by
  have hmp : MeasurePreserving
      (fun s : Fin M → (Fin K → ℂ) × (Fin τt → ℂ) ↦ s m)
      (antSliceMeasure M K τt)
      ((properComplexGaussianMeasure (0 : Fin K → ℂ) 1).prod
        (properComplexGaussianMeasure (0 : Fin τt → ℂ) 1)) := by
    rw [antSliceMeasure_def]
    exact measurePreserving_eval _ m
  have hm : AEStronglyMeasurable (fun p : (Fin K → ℂ) × (Fin τt → ℂ) ↦ star (p.1 k) * p.2 t)
      ((properComplexGaussianMeasure (0 : Fin K → ℂ) 1).prod
        (properComplexGaussianMeasure (0 : Fin τt → ℂ) 1)) :=
    Continuous.aestronglyMeasurable
      ((continuous_star.comp ((continuous_apply k).comp continuous_fst)).mul
        ((continuous_apply t).comp continuous_snd))
  calc
    ∫ s : Fin M → (Fin K → ℂ) × (Fin τt → ℂ), star ((s m).1 k) * (s m).2 t
        ∂antSliceMeasure M K τt
        = ∫ p : (Fin K → ℂ) × (Fin τt → ℂ), star (p.1 k) * p.2 t
            ∂(properComplexGaussianMeasure (0 : Fin K → ℂ) 1).prod
              (properComplexGaussianMeasure (0 : Fin τt → ℂ) 1) := hmp.hasLaw.integral_comp hm
    _ = (∫ x : Fin K → ℂ, star (x k) ∂properComplexGaussianMeasure (0 : Fin K → ℂ) 1) *
          (∫ y : Fin τt → ℂ, y t ∂properComplexGaussianMeasure (0 : Fin τt → ℂ) 1) :=
          integral_prod_mul (fun x : Fin K → ℂ ↦ star (x k)) (fun y : Fin τt → ℂ ↦ y t)
    _ = 0 := by rw [integral_eval_properComplexGaussianMeasure_zero t, mul_zero]

private lemma integral_antG_mul_antGHat_eq_ite {M K τt : ℕ} (ρt : ℝ)
    (β : Fin M → Fin K → ℝ) (Φ : Matrix (Fin τt) (Fin K) ℂ) (m : Fin M) (k k' : Fin K) :
    ∫ s, star (antG β m k s) * antGHat ρt β Φ m k' s ∂antSliceMeasure M K τt =
      if k' = k then
        ((Real.sqrt (β m k) * (mmseWeight (τt : ℝ) ρt (β m k') *
          Real.sqrt ((τt : ℝ) * ρt) * Real.sqrt (β m k')) : ℝ) : ℂ)
      else 0 := by
  let μ := antSliceMeasure M K τt
  let c₀ : ℂ := star (Real.sqrt (β m k) : ℂ) *
    ((mmseWeight (τt : ℝ) ρt (β m k') : ℂ) *
      ((Real.sqrt ((τt : ℝ) * ρt) * Real.sqrt (β m k') : ℝ) : ℂ))
  let c₁ : ℂ := star (Real.sqrt (β m k) : ℂ) * (mmseWeight (τt : ℝ) ρt (β m k') : ℂ)
  have hsplit : (fun s : Fin M → (Fin K → ℂ) × (Fin τt → ℂ) ↦
      star (antG β m k s) * antGHat ρt β Φ m k' s) =
      fun s ↦ c₀ * ((s m).1 k' * star ((s m).1 k)) +
        c₁ * ∑ t : Fin τt, Φ t k' * (star ((s m).1 k) * (s m).2 t) := by
    funext s
    simp only [antG_def, antGHat_def, star_mul, mul_add, Finset.mul_sum]
    refine congrArg₂ (· + ·) (by ring) (Finset.sum_congr rfl fun t _ ↦ by ring)
  have hi1 : Integrable (fun s : Fin M → (Fin K → ℂ) × (Fin τt → ℂ) ↦
      c₀ * ((s m).1 k' * star ((s m).1 k))) μ :=
    ((memLp_slice_fading m k' 2 (by simp)).integrable_mul
      (memLp_slice_fading m k 2 (by simp)).star).const_mul c₀
  have hi2t (t : Fin τt) : Integrable (fun s : Fin M → (Fin K → ℂ) × (Fin τt → ℂ) ↦
      Φ t k' * (star ((s m).1 k) * (s m).2 t)) μ :=
    ((memLp_slice_fading m k 2 (by simp)).star.integrable_mul
      (memLp_slice_noise m t 2 (by simp))).const_mul (Φ t k')
  have hi2 : Integrable (fun s : Fin M → (Fin K → ℂ) × (Fin τt → ℂ) ↦
      c₁ * ∑ t : Fin τt, Φ t k' * (star ((s m).1 k) * (s m).2 t)) μ :=
    (integrable_finsetSum Finset.univ fun t _ ↦ hi2t t).const_mul c₁
  change ∫ s, star (antG β m k s) * antGHat ρt β Φ m k' s ∂μ = _
  rw [hsplit, integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    integral_finsetSum Finset.univ fun t _ ↦ hi2t t]
  have hnoise : ∑ t : Fin τt, ∫ s, Φ t k' * (star ((s m).1 k) * (s m).2 t) ∂μ = 0 := by
    refine Finset.sum_eq_zero fun t _ ↦ ?_
    rw [integral_const_mul, integral_slice_conj_fading_mul_noise, mul_zero]
  rw [hnoise, mul_zero, add_zero, integral_slice_fading_mul_conj]
  by_cases hkk : k' = k
  · simp [hkk, c₀, mul_assoc]
  · simp [hkk]

/-- Single-antenna expectation `𝔼[g_{mk,n}^* ĝ_{mk,n}] = γ_{mk}`. -/
theorem integral_antG_mul_antGHat_self {M K τt : ℕ} {ρt : ℝ} {β : Fin M → Fin K → ℝ}
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (hρ : 0 ≤ ρt) {m : Fin M} {k : Fin K} (hβ : 0 ≤ β m k) :
    ∫ s, star (antG β m k s) * antGHat ρt β Φ m k s ∂antSliceMeasure M K τt =
      (mmseGain (τt : ℝ) ρt (β m k) : ℂ) := by
  rw [integral_antG_mul_antGHat_eq_ite]
  simp only [↓reduceIte]
  congr 1
  have hsq : Real.sqrt (β m k) * Real.sqrt (β m k) = β m k := Real.mul_self_sqrt hβ
  have hw := mmseWeight_mul_sqrt_eq (Nat.cast_nonneg τt) hρ (β := β m k)
  calc
    Real.sqrt (β m k) * (mmseWeight (τt : ℝ) ρt (β m k) * Real.sqrt ((τt : ℝ) * ρt) *
        Real.sqrt (β m k))
        = (mmseWeight (τt : ℝ) ρt (β m k) * Real.sqrt ((τt : ℝ) * ρt)) *
            (Real.sqrt (β m k) * Real.sqrt (β m k)) := by ring
    _ = ((τt : ℝ) * ρt * β m k / ((τt : ℝ) * ρt * β m k + 1)) * β m k := by rw [hw, hsq]
    _ = mmseGain (τt : ℝ) ρt (β m k) := by rw [mmseGain_def]; ring

/-- Single-antenna cross-UE expectation `𝔼[g_{mk,n}^* ĝ_{mk',n}] = 0` for `k' ≠ k`. -/
theorem integral_antG_mul_antGHat_of_ne {M K τt : ℕ} (ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (m : Fin M) {k k' : Fin K} (hne : k' ≠ k) :
    ∫ s, star (antG β m k s) * antGHat ρt β Φ m k' s ∂antSliceMeasure M K τt = 0 := by
  rw [integral_antG_mul_antGHat_eq_ite]
  simp [hne]

/-- `antG β m k` belongs to `L^p` under `antSliceMeasure` for every `p ≠ ∞`. -/
theorem memLp_antG {M K τt : ℕ} (β : Fin M → Fin K → ℝ) (m : Fin M) (k : Fin K) (p : ℝ≥0∞)
    (hp : p ≠ ∞) :
    MemLp (antG (τt := τt) β m k) p (antSliceMeasure M K τt) :=
  (memLp_slice_fading m k p hp).const_mul _

/-! ### Section 3: Normalized Energy, Equal Power Control, and ULA Coordinates -/

/-- Normalized per-AP effective communication energy `Ē_m = a_m E / ∑_{k'} γ_{mk'}` for fixed
`M` APs. -/
noncomputable def ebarFin {M K : ℕ} (E : ℝ) (β : Fin M → Fin K → ℝ) (τt : ℕ) (ρt : ℝ)
    (a : Fin M → ℝ) (m : Fin M) : ℝ :=
  a m * E / ∑ k' : Fin K, mmseGain (τt : ℝ) ρt (β m k')

lemma ebarFin_def {M K : ℕ} (E : ℝ) (β : Fin M → Fin K → ℝ) (τt : ℕ) (ρt : ℝ)
    (a : Fin M → ℝ) (m : Fin M) :
    ebarFin E β τt ρt a m = a m * E / ∑ k' : Fin K, mmseGain (τt : ℝ) ρt (β m k') :=
  (rfl)

theorem ebarFin_nonneg {M K : ℕ} {E ρt : ℝ} {β : Fin M → Fin K → ℝ} {a : Fin M → ℝ}
    (hE : 0 ≤ E) (hρ : 0 ≤ ρt) (hβ : ∀ m k', 0 ≤ β m k') (ha : ∀ m, 0 ≤ a m) (τt : ℕ)
    (m : Fin M) :
    0 ≤ ebarFin E β τt ρt a m := by
  rw [ebarFin_def]
  have hsum : 0 ≤ ∑ k' : Fin K, mmseGain (τt : ℝ) ρt (β m k') :=
    Finset.sum_nonneg fun k' _ ↦ mmseGain_nonneg (Nat.cast_nonneg τt) hρ (hβ m k')
  have ham := ha m
  positivity

/-- Equal communication power control coefficient `η̄^c_{mk} = 1 / (N ∑_{k'} γ_{mk'})` from
Eq. `(29)`. -/
noncomputable def caseIIEqualPowerCom {M K : ℕ} (β : Fin M → Fin K → ℝ) (τt : ℕ) (ρt : ℝ)
    (N : ℕ) (m : Fin M) (_k : Fin K) : ℝ :=
  1 / ((N : ℝ) * ∑ k' : Fin K, mmseGain (τt : ℝ) ρt (β m k'))

lemma caseIIEqualPowerCom_def {M K : ℕ} (β : Fin M → Fin K → ℝ) (τt : ℕ) (ρt : ℝ) (N : ℕ) :
    caseIIEqualPowerCom β τt ρt N =
      fun m _ ↦ 1 / ((N : ℝ) * ∑ k' : Fin K, mmseGain (τt : ℝ) ρt (β m k')) :=
  (rfl)

@[simp]
lemma caseIIEqualPowerCom_apply {M K : ℕ} (β : Fin M → Fin K → ℝ) (τt : ℕ) (ρt : ℝ) (N : ℕ)
    (m : Fin M) (k : Fin K) :
    caseIIEqualPowerCom β τt ρt N m k =
      1 / ((N : ℝ) * ∑ k' : Fin K, mmseGain (τt : ℝ) ρt (β m k')) :=
  (rfl)

theorem caseIIEqualPowerCom_nonneg {M K : ℕ} {β : Fin M → Fin K → ℝ} {ρt : ℝ} (τt N : ℕ)
    (hρ : 0 ≤ ρt) (hβ : ∀ m k', 0 ≤ β m k') (m : Fin M) (k : Fin K) :
    0 ≤ caseIIEqualPowerCom β τt ρt N m k := by
  rw [caseIIEqualPowerCom_apply]
  have hsum : 0 ≤ ∑ k' : Fin K, mmseGain (τt : ℝ) ρt (β m k') :=
    Finset.sum_nonneg fun k' _ ↦ mmseGain_nonneg (Nat.cast_nonneg τt) hρ (hβ m k')
  positivity

/-- Equal sensing power control coefficient `η̄^s_{ml} = 1 / (N L)` from Eq. `(29)`. -/
noncomputable def caseIIEqualPowerSen (N L : ℕ) : ℝ :=
  1 / ((N : ℝ) * (L : ℝ))

lemma caseIIEqualPowerSen_def (N L : ℕ) :
    caseIIEqualPowerSen N L = 1 / ((N : ℝ) * (L : ℝ)) :=
  (rfl)

theorem caseIIEqualPowerSen_nonneg (N L : ℕ) : 0 ≤ caseIIEqualPowerSen N L := by
  rw [caseIIEqualPowerSen_def]
  positivity

/-- Under MR precoding (`S m = ∅`, `W m = Finset.univ`), mode-gated Case II equal power control
satisfies `IsPowerFeasible`. -/
theorem isPowerFeasible_caseII_equalPower_mr {M K L τt N : ℕ} {S W : Fin M → Finset (Fin K)}
    {β : Fin M → Fin K → ℝ} {ρt : ℝ} (a : Fin M → ℝ)
    (hS : ∀ m, S m = ∅) (hW : ∀ m, W m = Finset.univ) (hN : 0 < N) (hL : 0 < L)
    (hγ : ∀ m, 0 < ∑ k' : Fin K, mmseGain (τt : ℝ) ρt (β m k')) :
    IsPowerFeasible (L := L) S W N (fun m k ↦ mmseGain (τt : ℝ) ρt (β m k)) a
      (fun m k ↦ a m * caseIIEqualPowerCom β τt ρt N m k)
      (fun m _ ↦ (1 - a m) * caseIIEqualPowerSen N L) := by
  rw [isPowerFeasible_iff]
  have hNne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hLne : (L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hL.ne'
  refine ⟨fun m ↦ ?_, fun m ↦ ?_⟩
  · have hν (k : Fin K) : νCoeff S W N m k = (N : ℝ) := by simp [νCoeff_def, hS m, hW m]
    rw [cAPPowerSum_def]
    simp_rw [hν, caseIIEqualPowerCom_apply]
    have hterm : (fun k : Fin K ↦
        a m * (1 / ((N : ℝ) * ∑ k', mmseGain (τt : ℝ) ρt (β m k'))) *
          mmseGain (τt : ℝ) ρt (β m k) * (N : ℝ)) =
        fun k ↦ (a m / ∑ k', mmseGain (τt : ℝ) ρt (β m k')) *
          mmseGain (τt : ℝ) ρt (β m k) := by
      funext k
      field_simp [hNne]
    rw [hterm, ← Finset.mul_sum, div_mul_cancel₀ _ (hγ m).ne']
  · rw [sAPPowerSum_def]
    simp only [caseIIEqualPowerSen_def, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    field_simp [hNne, hLne]
    exact le_rfl

/-- `n`-th coordinate of the ULA steering vector `a_N(θ)` indexed by `n : ℕ`. -/
noncomputable def ulaEntry (d lam θ : ℝ) (n : ℕ) : ℂ :=
  Complex.exp (Complex.I * ((2 * Real.pi * d / lam * (n : ℝ) * Real.sin θ : ℝ) : ℂ))

lemma ulaEntry_def (d lam θ : ℝ) (n : ℕ) :
    ulaEntry d lam θ n =
      Complex.exp (Complex.I * ((2 * Real.pi * d / lam * (n : ℝ) * Real.sin θ : ℝ) : ℂ)) :=
  (rfl)

@[simp]
theorem norm_ulaEntry (d lam θ : ℝ) (n : ℕ) : ‖ulaEntry d lam θ n‖ = 1 := by
  rw [ulaEntry_def, mul_comm Complex.I]
  exact Complex.norm_exp_ofReal_mul_I _

lemma ulaResponse_apply_eq_ulaEntry (d lam θ : ℝ) (N : ℕ) (n : Fin N) :
    ulaResponse d lam θ N n = ulaEntry d lam θ n.val := by
  rw [ulaResponse_apply, ulaEntry_def]

/-- Exact finite-sum representation of `g_{mk}^† a_N(θ_{ml})` under `truncAntenna N`. -/
theorem channelVec_dotProduct_ulaResponse_truncAntenna_eq {M K L τt : ℕ}
    (β : Fin M → Fin K → ℝ) (d lam : ℝ) (θ : Fin M → Fin L → ℝ) (N : ℕ)
    (ω : InfiniteAntennaPilotSpace M K τt) (m : Fin M) (k : Fin K) (l : Fin L) :
    star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ ulaResponse d lam (θ m l) N =
      ∑ n ∈ Finset.range N, star (antG β m k (ω n)) * ulaEntry d lam (θ m l) n := by
  rw [← Fin.sum_univ_eq_sum_range]
  simp only [dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [channelVec_apply, truncAntenna_apply, antG_def, ulaResponse_apply_eq_ulaEntry]

/-! ### Section 4: Fourth-Moment Borel–Cantelli Strong Law -/

private def hasUniqueIdx (i j p q : ℕ) : Prop :=
  (i ≠ j ∧ i ≠ p ∧ i ≠ q) ∨ (j ≠ i ∧ j ≠ p ∧ j ≠ q) ∨
    (p ≠ i ∧ p ≠ j ∧ p ≠ q) ∨ (q ≠ i ∧ q ≠ j ∧ q ≠ p)

private lemma eq_pairs_of_not_hasUniqueIdx {i j p q : ℕ} (h : ¬ hasUniqueIdx i j p q) :
    (i = j ∧ p = q) ∨ (i = p ∧ j = q) ∨ (i = q ∧ j = p) := by
  simp only [hasUniqueIdx, not_or, not_and, not_ne_iff] at h
  omega

private lemma memLp_mul_two_of_memLp_four {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f g : Ω → ℝ} (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) :
    MemLp (fun ω ↦ f ω * g ω) 2 μ := by
  have htriple : ENNReal.HolderTriple (4 : ℝ≥0∞) 4 2 := ⟨by
    have h4 : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
    rw [h4, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)), ← two_mul,
      ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
  exact hf.mul hg

private lemma integrable_mul4_of_memLp_four {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f₁ f₂ f₃ f₄ : Ω → ℝ} (h1 : MemLp f₁ 4 μ) (h2 : MemLp f₂ 4 μ) (h3 : MemLp f₃ 4 μ)
    (h4 : MemLp f₄ 4 μ) :
    Integrable (fun ω ↦ f₁ ω * f₂ ω * f₃ ω * f₄ ω) μ := by
  have h12 := memLp_mul_two_of_memLp_four h1 h2
  have h34 := memLp_mul_two_of_memLp_four h3 h4
  exact (h12.integrable_mul h34).congr (ae_of_all μ fun ω ↦ by simp [Pi.mul_apply, mul_assoc])

private lemma integrable_pow_four_of_memLp {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 4 μ) : Integrable (fun ω ↦ (f ω) ^ 4) μ := by
  refine (hf.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)).congr (ae_of_all μ fun ω ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]

private lemma integral_mul4_eq_zero_of_unique_first {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun X μ) (hX_mem : ∀ n, MemLp (X n) 4 μ)
    (hX_mean : ∀ n, ∫ ω, X n ω ∂μ = 0) {a b c d : ℕ} (hab : a ≠ b) (hac : a ≠ c)
    (had : a ≠ d) :
    ∫ ω, X a ω * X b ω * X c ω * X d ω ∂μ = 0 := by
  let S : Finset ℕ := {a}
  let T : Finset ℕ := {b, c, d}
  have hST : Disjoint S T := by simp [S, T, hab, hac, had]
  have hind := hX_indep.indepFun_finset₀ S T hST
    fun n ↦ (hX_mem n).aestronglyMeasurable.aemeasurable
  have hφ : Measurable (fun f : ↥S → ℝ ↦ f (⟨a, by simp [S]⟩ : ↥S)) :=
    measurable_pi_apply (⟨a, by simp [S]⟩ : ↥S)
  have hψ : Measurable (fun g : ↥T → ℝ ↦
      g (⟨b, by simp [T]⟩ : ↥T) * g (⟨c, by simp [T]⟩ : ↥T) * g (⟨d, by simp [T]⟩ : ↥T)) :=
    ((measurable_pi_apply (⟨b, by simp [T]⟩ : ↥T)).fun_mul
      (measurable_pi_apply (⟨c, by simp [T]⟩ : ↥T))).fun_mul
      (measurable_pi_apply (⟨d, by simp [T]⟩ : ↥T))
  have hind_prod : X a ⟂ᵢ[μ] (fun ω ↦ X b ω * X c ω * X d ω) := hind.comp hφ hψ
  have hae1 : AEStronglyMeasurable (X a) μ := (hX_mem a).aestronglyMeasurable
  have hae2 : AEStronglyMeasurable (fun ω ↦ X b ω * X c ω * X d ω) μ :=
    ((hX_mem b).aestronglyMeasurable.mul (hX_mem c).aestronglyMeasurable).mul
      (hX_mem d).aestronglyMeasurable
  rw [show (fun ω ↦ X a ω * X b ω * X c ω * X d ω) =
      fun ω ↦ X a ω * (X b ω * X c ω * X d ω) from funext fun ω ↦ by ring,
    hind_prod.integral_fun_mul_eq_mul_integral hae1 hae2, hX_mean a, zero_mul]

private lemma integral_mul4_eq_zero_of_hasUniqueIdx {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℕ → Ω → ℝ}
    (hX_indep : iIndepFun X μ) (hX_mem : ∀ n, MemLp (X n) 4 μ)
    (hX_mean : ∀ n, ∫ ω, X n ω ∂μ = 0) {i j p q : ℕ} (h : hasUniqueIdx i j p q) :
    ∫ ω, X i ω * X j ω * X p ω * X q ω ∂μ = 0 := by
  rcases h with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact integral_mul4_eq_zero_of_unique_first hX_indep hX_mem hX_mean h1 h2 h3
  · rw [show (fun ω ↦ X i ω * X j ω * X p ω * X q ω) =
      fun ω ↦ X j ω * X i ω * X p ω * X q ω from funext fun ω ↦ by ring]
    exact integral_mul4_eq_zero_of_unique_first hX_indep hX_mem hX_mean h1 h2 h3
  · rw [show (fun ω ↦ X i ω * X j ω * X p ω * X q ω) =
      fun ω ↦ X p ω * X i ω * X j ω * X q ω from funext fun ω ↦ by ring]
    exact integral_mul4_eq_zero_of_unique_first hX_indep hX_mem hX_mean h1 h2 h3
  · rw [show (fun ω ↦ X i ω * X j ω * X p ω * X q ω) =
      fun ω ↦ X q ω * X i ω * X j ω * X p ω from funext fun ω ↦ by ring]
    exact integral_mul4_eq_zero_of_unique_first hX_indep hX_mem hX_mean h1 h2 h3

private lemma integral_sq_mul_sq_le_fourth {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {f g : Ω → ℝ} {C : ℝ}
    (hf : MemLp f 4 μ) (hg : MemLp g 4 μ)
    (hfB : ∫ ω, (f ω) ^ 4 ∂μ ≤ C) (hgB : ∫ ω, (g ω) ^ 4 ∂μ ≤ C) :
    ∫ ω, f ω ^ 2 * g ω ^ 2 ∂μ ≤ C := by
  have hi4f : Integrable (fun ω ↦ (f ω) ^ 4) μ := integrable_pow_four_of_memLp hf
  have hi4g : Integrable (fun ω ↦ (g ω) ^ 4) μ := integrable_pow_four_of_memLp hg
  have hi2fg : Integrable (fun ω ↦ f ω ^ 2 * g ω ^ 2) μ := by
    simpa [sq, mul_assoc] using integrable_mul4_of_memLp_four hf hf hg hg
  have hle : (fun ω ↦ f ω ^ 2 * g ω ^ 2) ≤ᵐ[μ] fun ω ↦ ((f ω) ^ 4 + (g ω) ^ 4) / 2 :=
    ae_of_all μ fun ω ↦ by nlinarith [sq_nonneg (f ω ^ 2 - g ω ^ 2)]
  have hint := integral_mono_ae hi2fg ((hi4f.add hi4g).div_const 2) hle
  simp only [Pi.add_apply] at hint
  rw [integral_div, integral_add hi4f hi4g] at hint
  linarith

private lemma integral_sum_pow_four_le_of_iIndepFun {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {X : ℕ → Ω → ℝ} {C : ℝ}
    (hX_indep : iIndepFun X μ) (hX_mem : ∀ n, MemLp (X n) 4 μ)
    (hX_mean : ∀ n, ∫ ω, X n ω ∂μ = 0) (hX_bound : ∀ n, ∫ ω, (X n ω) ^ 4 ∂μ ≤ C)
    (N : ℕ) :
    ∫ ω, (∑ n ∈ Finset.range N, X n ω) ^ 4 ∂μ ≤ 3 * C * (N : ℝ) ^ 2 := by
  classical
  have hC : 0 ≤ C :=
    (integral_nonneg fun ω ↦ show (0 : ℝ) ≤ (X 0 ω) ^ 4 by positivity).trans (hX_bound 0)
  let s := Finset.range N
  have hexp (ω : Ω) : (∑ n ∈ s, X n ω) ^ 4 =
      ∑ i ∈ s, ∑ j ∈ s, ∑ p ∈ s, ∑ q ∈ s, X i ω * X j ω * X p ω * X q ω := by
    have h2 : (∑ n ∈ s, X n ω) ^ 2 = ∑ i ∈ s, ∑ j ∈ s, X i ω * X j ω := by
      rw [sq, Finset.sum_mul]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
    calc (∑ n ∈ s, X n ω) ^ 4
        = (∑ n ∈ s, X n ω) ^ 2 * (∑ n ∈ s, X n ω) ^ 2 := by ring
      _ = (∑ i ∈ s, ∑ j ∈ s, X i ω * X j ω) * (∑ p ∈ s, ∑ q ∈ s, X p ω * X q ω) := by rw [h2]
      _ = ∑ i ∈ s, ∑ j ∈ s, ∑ p ∈ s, ∑ q ∈ s, X i ω * X j ω * X p ω * X q ω := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun q _ ↦ (mul_assoc _ _ _).symm
  have hint4 (i j p q : ℕ) : Integrable (fun ω ↦ X i ω * X j ω * X p ω * X q ω) μ :=
    integrable_mul4_of_memLp_four (hX_mem i) (hX_mem j) (hX_mem p) (hX_mem q)
  have hint3 (i j p : ℕ) : Integrable (fun ω ↦ ∑ q ∈ s, X i ω * X j ω * X p ω * X q ω) μ :=
    integrable_finsetSum s fun q _ ↦ hint4 i j p q
  have hint2 (i j : ℕ) :
      Integrable (fun ω ↦ ∑ p ∈ s, ∑ q ∈ s, X i ω * X j ω * X p ω * X q ω) μ :=
    integrable_finsetSum s fun p _ ↦ hint3 i j p
  have hint1 (i : ℕ) :
      Integrable (fun ω ↦ ∑ j ∈ s, ∑ p ∈ s, ∑ q ∈ s, X i ω * X j ω * X p ω * X q ω) μ :=
    integrable_finsetSum s fun j _ ↦ hint2 i j
  have h_int_eq : ∫ ω, (∑ n ∈ s, X n ω) ^ 4 ∂μ =
      ∑ i ∈ s, ∑ j ∈ s, ∑ p ∈ s, ∑ q ∈ s, ∫ ω, X i ω * X j ω * X p ω * X q ω ∂μ := by
    simp_rw [hexp, integral_finsetSum s fun i _ ↦ hint1 i]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [integral_finsetSum s fun j _ ↦ hint2 i j]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [integral_finsetSum s fun p _ ↦ hint3 i j p]
    exact Finset.sum_congr rfl fun p _ ↦ integral_finsetSum s fun q _ ↦ hint4 i j p q
  have hite (P : Prop) [Decidable P] : 0 ≤ if P then C else 0 := by split_ifs <;> linarith
  have hterm_le (i j p q : ℕ) :
      ∫ ω, X i ω * X j ω * X p ω * X q ω ∂μ ≤
        (if i = j ∧ p = q then C else 0) + (if i = p ∧ j = q then C else 0) +
          (if i = q ∧ j = p then C else 0) := by
    by_cases hu : hasUniqueIdx i j p q
    · rw [integral_mul4_eq_zero_of_hasUniqueIdx hX_indep hX_mem hX_mean hu]; positivity
    · rcases eq_pairs_of_not_hasUniqueIdx hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · have hle := integral_sq_mul_sq_le_fourth (hX_mem i) (hX_mem p) (hX_bound i) (hX_bound p)
        simp only [and_self, ↓reduceIte]
        rw [show (fun ω ↦ X i ω * X i ω * X p ω * X p ω) =
          fun ω ↦ X i ω ^ 2 * X p ω ^ 2 from funext fun ω ↦ by ring]
        linarith [hle, hite (i = p)]
      · have hle := integral_sq_mul_sq_le_fourth (hX_mem i) (hX_mem j) (hX_bound i) (hX_bound j)
        simp only [and_self, ↓reduceIte]
        rw [show (fun ω ↦ X i ω * X j ω * X i ω * X j ω) =
          fun ω ↦ X i ω ^ 2 * X j ω ^ 2 from funext fun ω ↦ by ring]
        linarith [hle, hite (i = j), hite (i = j ∧ j = i)]
      · have hle := integral_sq_mul_sq_le_fourth (hX_mem i) (hX_mem j) (hX_bound i) (hX_bound j)
        simp only [and_self, ↓reduceIte]
        rw [show (fun ω ↦ X i ω * X j ω * X j ω * X i ω) =
          fun ω ↦ X i ω ^ 2 * X j ω ^ 2 from funext fun ω ↦ by ring]
        linarith [hle, hite (i = j ∧ j = i)]
  have hsum_le :
      (∑ i ∈ s, ∑ j ∈ s, ∑ p ∈ s, ∑ q ∈ s, ∫ ω, X i ω * X j ω * X p ω * X q ω ∂μ) ≤
        ∑ i ∈ s, ∑ j ∈ s, ∑ p ∈ s, ∑ q ∈ s,
          ((if i = j ∧ p = q then C else 0) + (if i = p ∧ j = q then C else 0) +
            (if i = q ∧ j = p then C else 0)) :=
    Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦
      Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun q _ ↦ hterm_le i j p q
  have h1 : (∑ i ∈ s, ∑ j ∈ s, ∑ p ∈ s, ∑ q ∈ s,
      if i = j ∧ p = q then C else 0) = C * (N : ℝ) ^ 2 := by
    have hq (i j p : ℕ) (hp : p ∈ s) :
        (∑ q ∈ s, if i = j ∧ p = q then C else 0) = if i = j then C else 0 := by
      by_cases hij : i = j <;> simp [hij, hp]
    have h2' (i j : ℕ) : (∑ p ∈ s, ∑ q ∈ s, if i = j ∧ p = q then C else 0) =
        (N : ℝ) * (if i = j then C else 0) := by
      rw [Finset.sum_congr rfl fun p hp ↦ hq i j p hp, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul]
    have h3' (i : ℕ) (hi : i ∈ s) :
        (∑ j ∈ s, ∑ p ∈ s, ∑ q ∈ s, if i = j ∧ p = q then C else 0) = (N : ℝ) * C := by
      simp_rw [h2', ← Finset.mul_sum]; simp [hi]
    rw [Finset.sum_congr rfl h3', Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have h2 : (∑ i ∈ s, ∑ j ∈ s, ∑ p ∈ s, ∑ q ∈ s,
      if i = p ∧ j = q then C else 0) = C * (N : ℝ) ^ 2 := by
    have hq (i j p : ℕ) (hj : j ∈ s) :
        (∑ q ∈ s, if i = p ∧ j = q then C else 0) = if i = p then C else 0 := by
      by_cases hip : i = p <;> simp [hip, hj]
    have h2' (i j : ℕ) (hj : j ∈ s) :
        (∑ p ∈ s, ∑ q ∈ s, if i = p ∧ j = q then C else 0) = if i ∈ s then C else 0 := by
      rw [Finset.sum_congr rfl fun p _ ↦ hq i j p hj]; simp
    have h3' (i : ℕ) (hi : i ∈ s) :
        (∑ j ∈ s, ∑ p ∈ s, ∑ q ∈ s, if i = p ∧ j = q then C else 0) = (N : ℝ) * C := by
      rw [Finset.sum_congr rfl fun j hj ↦ h2' i j hj]; simp [s, hi]
    rw [Finset.sum_congr rfl h3', Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  have h3 : (∑ i ∈ s, ∑ j ∈ s, ∑ p ∈ s, ∑ q ∈ s,
      if i = q ∧ j = p then C else 0) = C * (N : ℝ) ^ 2 := by
    have hq (i j p : ℕ) : (∑ q ∈ s, if i = q ∧ j = p then C else 0) =
        if j = p ∧ i ∈ s then C else 0 := by by_cases hjp : j = p <;> simp [hjp]
    have h2' (i j : ℕ) (hi : i ∈ s) (hj : j ∈ s) :
        (∑ p ∈ s, ∑ q ∈ s, if i = q ∧ j = p then C else 0) = C := by
      rw [Finset.sum_congr rfl fun p _ ↦ hq i j p]; simp [hi, hj]
    have h3' (i : ℕ) (hi : i ∈ s) :
        (∑ j ∈ s, ∑ p ∈ s, ∑ q ∈ s, if i = q ∧ j = p then C else 0) = (N : ℝ) * C := by
      rw [Finset.sum_congr rfl fun j hj ↦ h2' i j hi hj]; simp [s]
    rw [Finset.sum_congr rfl h3', Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
  rw [h_int_eq]; refine hsum_le.trans_eq ?_
  simp only [Finset.sum_add_distrib]; rw [h1, h2, h3]; ring

private lemma integral_pow_four_le_of_abs_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} {f : Ω → ℝ} {g : Ω → ℂ} {C : ℝ}
    (hf : MemLp f 4 μ) (hg : MemLp g 4 μ) (hfg : ∀ ω, |f ω| ≤ ‖g ω‖)
    (hgB : ∫ ω, ‖g ω‖ ^ 4 ∂μ ≤ C) :
    ∫ ω, (f ω) ^ 4 ∂μ ≤ C := by
  refine (integral_mono (integrable_pow_four_of_memLp hf)
    (hg.integrable_norm_pow (by norm_num : (4 : ℕ) ≠ 0)) fun ω ↦ ?_).trans hgB
  rw [show (f ω) ^ 4 = |f ω| ^ 4 by
    simp only [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs]]
  exact pow_le_pow_left₀ (abs_nonneg _) (hfg ω) 4

/-- Almost-sure convergence `(∑ n ∈ Finset.range N, Z n ω) / (N : ℂ) → 0` for independent
centered complex random variables with uniformly bounded fourth moments. -/
theorem tendsto_ae_div_nat_zero_of_iIndepFun_bounded_fourth_moment
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : ℕ → Ω → ℂ} {C : ℝ}
    (hZ_indep : iIndepFun Z μ) (hZ_mem : ∀ n, MemLp (Z n) 4 μ)
    (hZ_mean : ∀ n, ∫ ω, Z n ω ∂μ = 0) (hZ_bound : ∀ n, ∫ ω, ‖Z n ω‖ ^ 4 ∂μ ≤ C) :
    ∀ᵐ ω ∂μ, Tendsto (fun N : ℕ ↦ (∑ n ∈ Finset.range N, Z n ω) / (N : ℂ)) atTop (𝓝 0) := by
  let Xre : ℕ → Ω → ℝ := fun n ω ↦ (Z n ω).re
  let Xim : ℕ → Ω → ℝ := fun n ω ↦ (Z n ω).im
  have hre_ind : iIndepFun Xre μ :=
    hZ_indep.comp (fun _ z ↦ z.re) fun _ ↦ Complex.continuous_re.measurable
  have him_ind : iIndepFun Xim μ :=
    hZ_indep.comp (fun _ z ↦ z.im) fun _ ↦ Complex.continuous_im.measurable
  have hre_mem (n : ℕ) : MemLp (Xre n) 4 μ := by
    simpa [RCLike.re_eq_complex_re] using (hZ_mem n).re
  have him_mem (n : ℕ) : MemLp (Xim n) 4 μ := by
    simpa [RCLike.im_eq_complex_im] using (hZ_mem n).im
  have hre_mean (n : ℕ) : ∫ ω, Xre n ω ∂μ = 0 := by
    simpa [Xre, Complex.reCLM_apply, hZ_mean n] using
      Complex.reCLM.integral_comp_comm ((hZ_mem n).integrable (by norm_num))
  have him_mean (n : ℕ) : ∫ ω, Xim n ω ∂μ = 0 := by
    simpa [Xim, Complex.imCLM_apply, hZ_mean n] using
      Complex.imCLM.integral_comp_comm ((hZ_mem n).integrable (by norm_num))
  have hre_bound (n : ℕ) : ∫ ω, (Xre n ω) ^ 4 ∂μ ≤ C :=
    integral_pow_four_le_of_abs_le (hre_mem n) (hZ_mem n)
      (fun ω ↦ Complex.abs_re_le_norm (Z n ω)) (hZ_bound n)
  have him_bound (n : ℕ) : ∫ ω, (Xim n ω) ^ 4 ∂μ ≤ C :=
    integral_pow_four_le_of_abs_le (him_mem n) (hZ_mem n)
      (fun ω ↦ Complex.abs_im_le_norm (Z n ω)) (hZ_bound n)
  have hmoment (N : ℕ) :
      ∫ ω, ‖∑ n ∈ Finset.range N, Z n ω‖ ^ 4 ∂μ ≤ 12 * C * (N : ℝ) ^ 2 := by
    let Sr : Ω → ℝ := fun ω ↦ ∑ n ∈ Finset.range N, Xre n ω
    let Si : Ω → ℝ := fun ω ↦ ∑ n ∈ Finset.range N, Xim n ω
    have hiSz : Integrable (fun ω ↦ ‖∑ n ∈ Finset.range N, Z n ω‖ ^ 4) μ :=
      (memLp_finsetSum (Finset.range N) fun n _ ↦ hZ_mem n).integrable_norm_pow
        (by norm_num : (4 : ℕ) ≠ 0)
    have hiSr := integrable_pow_four_of_memLp (memLp_finsetSum (Finset.range N) fun n _ ↦ hre_mem n)
    have hiSi := integrable_pow_four_of_memLp (memLp_finsetSum (Finset.range N) fun n _ ↦ him_mem n)
    have hpt (ω : Ω) : ‖∑ n ∈ Finset.range N, Z n ω‖ ^ 4 ≤ 2 * ((Sr ω) ^ 4 + (Si ω) ^ 4) := by
      have hsq : ‖∑ n ∈ Finset.range N, Z n ω‖ ^ 2 = Sr ω ^ 2 + Si ω ^ 2 := by
        rw [Complex.sq_norm, Complex.normSq_apply, Complex.re_sum, Complex.im_sum, sq, sq]
      calc ‖∑ n ∈ Finset.range N, Z n ω‖ ^ 4
          = (‖∑ n ∈ Finset.range N, Z n ω‖ ^ 2) ^ 2 := by ring
        _ = (Sr ω ^ 2 + Si ω ^ 2) ^ 2 := by rw [hsq]
        _ ≤ 2 * (Sr ω ^ 4 + Si ω ^ 4) := by nlinarith [sq_nonneg (Sr ω ^ 2 - Si ω ^ 2)]
    have h1 := integral_mono hiSz ((hiSr.add hiSi).const_mul 2) hpt
    simp only [Pi.add_apply] at h1
    rw [integral_const_mul, integral_add hiSr hiSi] at h1
    have hr := integral_sum_pow_four_le_of_iIndepFun hre_ind hre_mem hre_mean hre_bound N
    have hi := integral_sum_pow_four_le_of_iIndepFun him_ind him_mem him_mean him_bound N
    linarith
  have heps (r : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ N in atTop,
      ‖(∑ n ∈ Finset.range N, Z n ω) / (N : ℂ)‖ < 1 / ((r : ℝ) + 1) := by
    let ε : ℝ := 1 / ((r : ℝ) + 1)
    have hε : 0 < ε := by positivity
    let E : ℕ → Set Ω := fun N ↦ {ω | ε ≤ ‖(∑ n ∈ Finset.range N, Z n ω) / (N : ℂ)‖}
    have hC : 0 ≤ C := (integral_nonneg fun ω ↦ pow_nonneg (norm_nonneg _) 4).trans (hZ_bound 0)
    have hmeas_le (N : ℕ) : μ.real (E N) ≤ (12 * C / ε ^ 4) * (1 / (N : ℝ) ^ 2) := by
      by_cases hN : N = 0
      · subst hN
        have hE0 : E 0 = ∅ := by ext ω; simp [E, hε.not_ge]
        simp [hE0]
      · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
        have hiSz : Integrable (fun ω ↦ ‖∑ n ∈ Finset.range N, Z n ω‖ ^ 4) μ :=
          (memLp_finsetSum (Finset.range N) fun n _ ↦ hZ_mem n).integrable_norm_pow
            (by norm_num : (4 : ℕ) ≠ 0)
        have hmkv := mul_meas_ge_le_integral_of_nonneg
          (ae_of_all μ fun ω ↦ pow_nonneg (norm_nonneg (∑ n ∈ Finset.range N, Z n ω)) 4)
          hiSz ((ε * (N : ℝ)) ^ 4)
        have hsub : E N ⊆ {ω | (ε * (N : ℝ)) ^ 4 ≤ ‖∑ n ∈ Finset.range N, Z n ω‖ ^ 4} := by
          intro ω hω
          change ε ≤ ‖(∑ n ∈ Finset.range N, Z n ω) / (N : ℂ)‖ at hω
          rw [norm_div, Complex.norm_natCast, le_div_iff₀ hNpos] at hω
          exact pow_le_pow_left₀ (by positivity) hω 4
        have hmono : μ.real (E N) ≤
            μ.real {ω | (ε * (N : ℝ)) ^ 4 ≤ ‖∑ n ∈ Finset.range N, Z n ω‖ ^ 4} :=
          measureReal_mono hsub (measure_ne_top μ _)
        have hεN_pos : 0 < (ε * (N : ℝ)) ^ 4 := by positivity
        have hchain : (ε * (N : ℝ)) ^ 4 * μ.real (E N) ≤ 12 * C * (N : ℝ) ^ 2 :=
          ((mul_le_mul_of_nonneg_left hmono hεN_pos.le).trans hmkv).trans (hmoment N)
        rw [← le_div_iff₀' hεN_pos] at hchain
        refine hchain.trans_eq ?_
        field_simp [hε.ne', hNpos.ne']
    have hsumm : Summable (fun N : ℕ ↦ μ.real (E N)) :=
      Summable.of_nonneg_of_le (fun _ ↦ measureReal_nonneg) hmeas_le
        ((Real.summable_one_div_nat_pow.mpr (by norm_num : (1 : ℕ) < 2)).mul_left _)
    have hlim0 : μ (limsup E atTop) = 0 :=
      measure_limsup_eq_zero_of_summable_measureReal hsumm
    have hnot : ∀ᵐ ω ∂μ, ω ∉ limsup E atTop := compl_mem_ae_iff.mpr (by simpa using hlim0)
    filter_upwards [hnot] with ω hω
    rw [Filter.limsup_eq_iInf_iSup_of_nat, Set.iInf_eq_iInter, Set.mem_iInter, not_forall] at hω
    obtain ⟨M, hM⟩ := hω
    rw [Filter.eventually_atTop]
    refine ⟨M, fun N hN ↦ ?_⟩
    simp only [Set.iSup_eq_iUnion, Set.mem_iUnion, not_exists, E, Set.mem_ofPred_eq,
      not_le] at hM
    exact hM N hN
  filter_upwards [ae_all_iff.mpr heps] with ω hω
  rw [Metric.tendsto_atTop]
  intro δ hδ
  obtain ⟨r, hr⟩ := exists_nat_one_div_lt hδ
  obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hω r)
  refine ⟨M, fun N hN ↦ ?_⟩
  simpa [Complex.dist_eq] using (hM N hN).trans hr

/-! ### Section 5: Case II Almost-Sure Convergence (Eqs. (35)–(37)) -/

private lemma tendsto_finset_sum_complex {ι : Type*} (s : Finset ι) (f : ι → ℕ → ℂ)
    (g : ι → ℂ) (hf : ∀ i ∈ s, Tendsto (f i) atTop (𝓝 (g i))) :
    Tendsto (fun N ↦ ∑ i ∈ s, f i N) atTop (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact tendsto_const_nhds
  | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-- Eq. `(35)`: almost-sure convergence of the desired communication signal gain
as the per-AP antenna count `N → ∞`. -/
theorem tendsto_ae_caseII_desiredSignal {M K τt : ℕ} (E ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (a : Fin M → ℝ) (hρ : 0 ≤ ρt)
    (hβ : ∀ m k', 0 ≤ β m k') (k : Fin K) :
    ∀ᵐ ω ∂infiniteAntennaPilotMeasure M K τt,
      Tendsto (fun N : ℕ ↦ ∑ m : Fin M,
          ((Real.sqrt (ebarFin E β τt ρt a m) / (N : ℝ) : ℝ) : ℂ) *
            (star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ
              gHat ρt β Φ (truncAntenna N ω) m k))
        atTop
        (𝓝 (∑ m : Fin M,
          ((Real.sqrt (ebarFin E β τt ρt a m) * mmseGain (τt : ℝ) ρt (β m k) : ℝ) : ℂ))) := by
  have hm (m : Fin M) :
      ∀ᵐ ω ∂infiniteAntennaPilotMeasure M K τt,
        Tendsto (fun N : ℕ ↦
            ((Real.sqrt (ebarFin E β τt ρt a m) / (N : ℝ) : ℝ) : ℂ) *
              (star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ
                gHat ρt β Φ (truncAntenna N ω) m k))
          atTop
          (𝓝 ((Real.sqrt (ebarFin E β τt ρt a m) * mmseGain (τt : ℝ) ρt (β m k) : ℝ) : ℂ)) := by
    have hsl := strong_law_ae_infinitePi (antSliceMeasure M K τt)
      (integrable_antG_mul_antGHat ρt β Φ m k k)
    rw [integral_antG_mul_antGHat_self Φ hρ (hβ m k)] at hsl
    rw [infiniteAntennaPilotMeasure_def]
    filter_upwards [hsl] with ω hω
    have hmul := (tendsto_const_nhds (x := (Real.sqrt (ebarFin E β τt ρt a m) : ℂ))).mul hω
    have hlim : (Real.sqrt (ebarFin E β τt ρt a m) : ℂ) *
        (mmseGain (τt : ℝ) ρt (β m k) : ℂ) =
        ((Real.sqrt (ebarFin E β τt ρt a m) * mmseGain (τt : ℝ) ρt (β m k) : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hlim] at hmul
    refine hmul.congr fun N ↦ ?_
    rw [channelVec_dotProduct_gHat_truncAntenna_eq ρt β hΦ N ω m k k, Complex.real_smul]
    simp only [Complex.ofReal_div, Complex.ofReal_inv]; ring
  filter_upwards [ae_all_iff.mpr hm] with ω hω
  exact tendsto_finset_sum_complex Finset.univ _ _ fun m _ ↦ hω m

/-- Eq. `(36a)`: almost-sure vanishing of inter-user interference for `k' ≠ k`
as the per-AP antenna count `N → ∞`. -/
theorem tendsto_ae_caseII_interUserInterference {M K τt : ℕ} (E ρt : ℝ)
    (β : Fin M → Fin K → ℝ) {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1)
    (a : Fin M → ℝ) {k k' : Fin K} (hne : k' ≠ k) :
    ∀ᵐ ω ∂infiniteAntennaPilotMeasure M K τt,
      Tendsto (fun N : ℕ ↦ ∑ m : Fin M,
          ((Real.sqrt (ebarFin E β τt ρt a m) / (N : ℝ) : ℝ) : ℂ) *
            (star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ
              gHat ρt β Φ (truncAntenna N ω) m k'))
        atTop (𝓝 0) := by
  have hm (m : Fin M) :
      ∀ᵐ ω ∂infiniteAntennaPilotMeasure M K τt,
        Tendsto (fun N : ℕ ↦
            ((Real.sqrt (ebarFin E β τt ρt a m) / (N : ℝ) : ℝ) : ℂ) *
              (star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ
                gHat ρt β Φ (truncAntenna N ω) m k'))
          atTop (𝓝 0) := by
    have hsl := strong_law_ae_infinitePi (antSliceMeasure M K τt)
      (integrable_antG_mul_antGHat ρt β Φ m k k')
    rw [integral_antG_mul_antGHat_of_ne ρt β Φ m hne] at hsl
    rw [infiniteAntennaPilotMeasure_def]
    filter_upwards [hsl] with ω hω
    have hmul := (tendsto_const_nhds (x := (Real.sqrt (ebarFin E β τt ρt a m) : ℂ))).mul hω
    rw [mul_zero] at hmul
    refine hmul.congr fun N ↦ ?_
    rw [channelVec_dotProduct_gHat_truncAntenna_eq ρt β hΦ N ω m k k', Complex.real_smul]
    simp only [Complex.ofReal_div, Complex.ofReal_inv]; ring
  filter_upwards [ae_all_iff.mpr hm] with ω hω
  have hs := tendsto_finset_sum_complex Finset.univ _ (fun _ : Fin M ↦ (0 : ℂ)) fun m _ ↦ hω m
  simpa only [Finset.sum_const_zero] using hs

private lemma tendsto_ae_caseII_sensingCoord {M K L τt : ℕ} (β : Fin M → Fin K → ℝ)
    (d lam : ℝ) (θ : Fin M → Fin L → ℝ) (m : Fin M) (k : Fin K) (l : Fin L) :
    ∀ᵐ ω ∂infiniteAntennaPilotMeasure M K τt,
      Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℂ) *
          (star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ ulaResponse d lam (θ m l) N))
        atTop (𝓝 0) := by
  let P := infiniteAntennaPilotMeasure M K τt
  let μs := antSliceMeasure M K τt
  let Z : ℕ → InfiniteAntennaPilotSpace M K τt → ℂ :=
    fun n ω ↦ star (antG β m k (ω n)) * ulaEntry d lam (θ m l) n
  have hZ_indep : iIndepFun Z P := by
    dsimp [P]; rw [infiniteAntennaPilotMeasure_def]
    exact (iIndepFun_eval_infinitePi (fun _ : ℕ ↦ μs)).comp
      (fun n s ↦ star (antG β m k s) * ulaEntry d lam (θ m l) n)
      fun n ↦ (continuous_star.measurable.comp (measurable_antG β m k)).mul_const _
  have heval (n : ℕ) : MeasurePreserving
      (fun ω : InfiniteAntennaPilotSpace M K τt ↦ ω n) P μs := by
    dsimp [P]; rw [infiniteAntennaPilotMeasure_def]
    exact measurePreserving_eval_infinitePi (fun _ : ℕ ↦ μs) n
  have hZ_mem (n : ℕ) : MemLp (Z n) 4 P :=
    (heval n).hasLaw.memLp_comp ((memLp_antG β m k 4 (by simp)).star.mul_const _)
  have hZ_mean (n : ℕ) : ∫ ω, Z n ω ∂P = 0 := by
    have hm_s : AEStronglyMeasurable
        (fun s ↦ star (antG (τt := τt) β m k s) * ulaEntry d lam (θ m l) n) μs :=
      ((continuous_star.measurable.comp (measurable_antG β m k)).mul_const _).aestronglyMeasurable
    rw [show (fun ω ↦ Z n ω) =
        (fun s ↦ star (antG (τt := τt) β m k s) * ulaEntry d lam (θ m l) n) ∘
          (fun ω : InfiniteAntennaPilotSpace M K τt ↦ ω n) from rfl,
      (heval n).hasLaw.integral_comp hm_s]
    have hstar : ∫ s, star (antG (τt := τt) β m k s) ∂μs = 0 := by
      have hmp : MeasurePreserving
          (fun s : Fin M → (Fin K → ℂ) × (Fin τt → ℂ) ↦ (s m).1)
          μs (properComplexGaussianMeasure (0 : Fin K → ℂ) 1) := by
        dsimp [μs]; rw [antSliceMeasure_def]
        exact measurePreserving_fst.comp (measurePreserving_eval _ m)
      have hs_int : ∫ s, antG (τt := τt) β m k s ∂μs = 0 := by
        have hm_z : AEStronglyMeasurable (fun z : Fin K → ℂ ↦ (Real.sqrt (β m k) : ℂ) * z k)
            (properComplexGaussianMeasure (0 : Fin K → ℂ) 1) :=
          (continuous_const.mul (continuous_apply k)).aestronglyMeasurable
        change ∫ s, ((fun z : Fin K → ℂ ↦ (Real.sqrt (β m k) : ℂ) * z k) ∘
          fun s : Fin M → (Fin K → ℂ) × (Fin τt → ℂ) ↦ (s m).1) s ∂μs = 0
        rw [hmp.hasLaw.integral_comp hm_z, integral_const_mul,
          integral_eval_properComplexGaussianMeasure_zero k, mul_zero]
      have hconj := Complex.conjCLE.toContinuousLinearMap.integral_comp_comm
        ((memLp_antG (τt := τt) β m k 1 (by simp)).integrable le_rfl)
      simpa [μs, hs_int] using hconj
    rw [integral_mul_const, hstar, zero_mul]
  let C : ℝ := ∫ s, ‖antG (τt := τt) β m k s‖ ^ 4 ∂μs
  have hZ_bound (n : ℕ) : ∫ ω, ‖Z n ω‖ ^ 4 ∂P ≤ C := by
    have hn_eq (ω : InfiniteAntennaPilotSpace M K τt) :
        ‖Z n ω‖ ^ 4 = ‖antG (τt := τt) β m k (ω n)‖ ^ 4 := by simp [Z, norm_ulaEntry]
    have hm4 : AEStronglyMeasurable (fun s ↦ ‖antG (τt := τt) β m k s‖ ^ 4) μs :=
      ((measurable_antG β m k).norm.pow_const 4).aestronglyMeasurable
    simp_rw [hn_eq]
    rw [show (fun ω ↦ ‖antG (τt := τt) β m k (ω n)‖ ^ 4) =
        (fun s ↦ ‖antG (τt := τt) β m k s‖ ^ 4) ∘
          (fun ω : InfiniteAntennaPilotSpace M K τt ↦ ω n) from rfl,
      (heval n).hasLaw.integral_comp hm4]
  have ht := tendsto_ae_div_nat_zero_of_iIndepFun_bounded_fourth_moment
    hZ_indep hZ_mem hZ_mean hZ_bound
  filter_upwards [ht] with ω hω
  refine hω.congr fun N ↦ ?_
  rw [channelVec_dotProduct_ulaResponse_truncAntenna_eq β d lam θ N ω m k l, div_eq_inv_mul]
  push_cast; rfl

private lemma tendsto_sensingInterference_sum {M K L τt : ℕ} (E : ℝ) (β : Fin M → Fin K → ℝ)
    (d lam : ℝ) (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (xr : Fin M → Fin L → ℂ)
    (ω : InfiniteAntennaPilotSpace M K τt) (k : Fin K)
    (hsen : ∀ p : Fin M × Fin L, Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℂ) *
        (star (channelVec β (truncAntenna N ω) p.1 k) ⬝ᵥ ulaResponse d lam (θ p.1 p.2) N))
      atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦ ∑ m : Fin M, ∑ l : Fin L,
        ((Real.sqrt ((1 - a m) * E / (L : ℝ)) / (N : ℝ) : ℝ) : ℂ) *
          (star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ ulaResponse d lam (θ m l) N) *
          xr m l)
      atTop (𝓝 0) := by
  have hterm (m : Fin M) (l : Fin L) : Tendsto (fun N : ℕ ↦
      ((Real.sqrt ((1 - a m) * E / (L : ℝ)) / (N : ℝ) : ℝ) : ℂ) *
        (star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ ulaResponse d lam (θ m l) N) *
        xr m l)
      atTop (𝓝 0) := by
    have ht := ((tendsto_const_nhds (x := (Real.sqrt ((1 - a m) * E / (L : ℝ)) : ℂ))).mul
      (hsen (m, l))).mul_const (xr m l)
    rw [mul_zero, zero_mul] at ht
    refine ht.congr fun N ↦ ?_
    simp only [Complex.ofReal_div]; ring
  have hm (m : Fin M) : Tendsto (fun N : ℕ ↦ ∑ l : Fin L,
      ((Real.sqrt ((1 - a m) * E / (L : ℝ)) / (N : ℝ) : ℝ) : ℂ) *
        (star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ ulaResponse d lam (θ m l) N) *
        xr m l)
      atTop (𝓝 0) := by
    have hs := tendsto_finset_sum_complex Finset.univ _ (fun _ : Fin L ↦ (0 : ℂ))
      fun l _ ↦ hterm m l
    simpa only [Finset.sum_const_zero] using hs
  have hfull := tendsto_finset_sum_complex Finset.univ _ (fun _ : Fin M ↦ (0 : ℂ))
    fun m _ ↦ hm m
  simpa only [Finset.sum_const_zero] using hfull

/-- Eq. `(36b)`: almost-sure vanishing of deterministic LoS sensing
interference as the per-AP antenna count `N → ∞`. -/
theorem tendsto_ae_caseII_sensingInterference {M K L τt : ℕ} (E : ℝ) (β : Fin M → Fin K → ℝ)
    (d lam : ℝ) (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (k : Fin K) :
    ∀ᵐ ω ∂infiniteAntennaPilotMeasure M K τt,
      Tendsto (fun N : ℕ ↦ ∑ m : Fin M, ∑ l : Fin L,
          ((Real.sqrt ((1 - a m) * E / (L : ℝ)) / (N : ℝ) : ℝ) : ℂ) *
            (star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ ulaResponse d lam (θ m l) N))
        atTop (𝓝 0) := by
  have hml (p : Fin M × Fin L) := tendsto_ae_caseII_sensingCoord (τt := τt) β d lam θ p.1 k p.2
  filter_upwards [ae_all_iff.mpr hml] with ω hω
  simpa only [mul_one] using tendsto_sensingInterference_sum E β d lam θ a (fun _ _ ↦ 1) ω k hω

/-! ### Section 6: Full Case II Received Signal Convergence -/

/-- Downlink received signal at UE `k` under MR precoding, Case II power scaling `ρ = E / N`,
and equal power control `(29)` along the infinite-antenna sample `truncAntenna N ω`. -/
noncomputable def caseIIMrReceivedSignal {M K L τt : ℕ} (E ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (d lam : ℝ) (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ)
    (ω : InfiniteAntennaPilotSpace M K τt) (xc : Fin K → ℂ) (xr : Fin M → Fin L → ℂ)
    (nk : ℂ) (N : ℕ) (k : Fin K) : ℂ :=
  let ρ := E / (N : ℝ)
  let ηc := caseIIEqualPowerCom β τt ρt N
  let ηs := fun (_ : Fin M) (_ : Fin L) ↦ caseIIEqualPowerSen N L
  let ωN := truncAntenna N ω
  (∑ m : Fin M, ((Real.sqrt (a m * ρ * ηc m k) : ℂ) *
    (star (channelVec β ωN m k) ⬝ᵥ gHat ρt β Φ ωN m k))) * xc k +
  ∑ k' ∈ Finset.univ.erase k,
    (∑ m : Fin M, ((Real.sqrt (a m * ρ * ηc m k') : ℂ) *
      (star (channelVec β ωN m k) ⬝ᵥ gHat ρt β Φ ωN m k'))) * xc k' +
  ∑ m : Fin M, ∑ l : Fin L,
    ((Real.sqrt ((1 - a m) * ρ * ηs m l) : ℂ) *
      (star (channelVec β ωN m k) ⬝ᵥ ulaResponse d lam (θ m l) N)) * xr m l +
  nk

lemma caseIIMrReceivedSignal_def {M K L τt : ℕ} (E ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (d lam : ℝ) (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ)
    (ω : InfiniteAntennaPilotSpace M K τt) (xc : Fin K → ℂ) (xr : Fin M → Fin L → ℂ)
    (nk : ℂ) (N : ℕ) (k : Fin K) :
    caseIIMrReceivedSignal E ρt β Φ d lam θ a ω xc xr nk N k =
      (∑ m : Fin M, ((Real.sqrt (a m * (E / (N : ℝ)) *
          caseIIEqualPowerCom β τt ρt N m k) : ℂ) *
        (star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ
          gHat ρt β Φ (truncAntenna N ω) m k))) * xc k +
      ∑ k' ∈ Finset.univ.erase k,
        (∑ m : Fin M, ((Real.sqrt (a m * (E / (N : ℝ)) *
            caseIIEqualPowerCom β τt ρt N m k') : ℂ) *
          (star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ
            gHat ρt β Φ (truncAntenna N ω) m k'))) * xc k' +
      ∑ m : Fin M, ∑ l : Fin L,
        ((Real.sqrt ((1 - a m) * (E / (N : ℝ)) * caseIIEqualPowerSen N L) : ℂ) *
          (star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ
            ulaResponse d lam (θ m l) N)) * xr m l +
      nk :=
  (rfl)

/-- Algebraic expansion of `caseIIMrReceivedSignal` under `ρ = E / N` and equal power control
`(29)`. -/
theorem caseIIMrReceivedSignal_eq {M K L τt : ℕ} (E ρt : ℝ) (β : Fin M → Fin K → ℝ)
    (Φ : Matrix (Fin τt) (Fin K) ℂ) (d lam : ℝ) (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ)
    (ω : InfiniteAntennaPilotSpace M K τt) (xc : Fin K → ℂ) (xr : Fin M → Fin L → ℂ)
    (nk : ℂ) (N : ℕ) (k : Fin K) (hE : 0 ≤ E) (hρ : 0 ≤ ρt) (hβ : ∀ m k', 0 ≤ β m k')
    (ha : ∀ m, a m = 0 ∨ a m = 1) :
    caseIIMrReceivedSignal E ρt β Φ d lam θ a ω xc xr nk N k =
      (∑ m : Fin M, ((Real.sqrt (ebarFin E β τt ρt a m) / (N : ℝ) : ℝ) : ℂ) *
        (star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ
          gHat ρt β Φ (truncAntenna N ω) m k)) * xc k +
      ∑ k' ∈ Finset.univ.erase k,
        (∑ m : Fin M, ((Real.sqrt (ebarFin E β τt ρt a m) / (N : ℝ) : ℝ) : ℂ) *
          (star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ
            gHat ρt β Φ (truncAntenna N ω) m k')) * xc k' +
      ∑ m : Fin M, ∑ l : Fin L,
        ((Real.sqrt ((1 - a m) * E / (L : ℝ)) / (N : ℝ) : ℝ) : ℂ) *
          (star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ
            ulaResponse d lam (θ m l) N) * xr m l +
      nk := by
  have ha01 (m : Fin M) : 0 ≤ a m ∧ 0 ≤ 1 - a m := by
    rcases ha m with h0 | h1 <;> [rw [h0]; rw [h1]] <;> norm_num
  have hcom (m : Fin M) (k' : Fin K) :
      Real.sqrt (a m * (E / (N : ℝ)) * caseIIEqualPowerCom β τt ρt N m k') =
        Real.sqrt (ebarFin E β τt ρt a m) / (N : ℝ) := by
    rw [caseIIEqualPowerCom_apply, ebarFin_def]
    by_cases hN : N = 0
    · subst hN; simp
    · have hsum : 0 ≤ ∑ j : Fin K, mmseGain (τt : ℝ) ρt (β m j) :=
        Finset.sum_nonneg fun j _ ↦ mmseGain_nonneg (Nat.cast_nonneg τt) hρ (hβ m j)
      have hnum : 0 ≤ a m * E / ∑ j : Fin K, mmseGain (τt : ℝ) ρt (β m j) := by
        have := (ha01 m).1; positivity
      rw [show a m * (E / (N : ℝ)) * (1 / ((N : ℝ) * ∑ j : Fin K, mmseGain (τt : ℝ) ρt (β m j))) =
          (a m * E / ∑ j : Fin K, mmseGain (τt : ℝ) ρt (β m j)) / (N : ℝ) ^ 2 by ring,
        Real.sqrt_div hnum, Real.sqrt_sq (Nat.cast_nonneg N)]
  have hsen (m : Fin M) :
      Real.sqrt ((1 - a m) * (E / (N : ℝ)) * caseIIEqualPowerSen N L) =
        Real.sqrt ((1 - a m) * E / (L : ℝ)) / (N : ℝ) := by
    rw [caseIIEqualPowerSen_def]
    by_cases hN : N = 0
    · subst hN; simp
    · have hnum : 0 ≤ (1 - a m) * E / (L : ℝ) := by have := (ha01 m).2; positivity
      rw [show (1 - a m) * (E / (N : ℝ)) * (1 / ((N : ℝ) * (L : ℝ))) =
          ((1 - a m) * E / (L : ℝ)) / (N : ℝ) ^ 2 by ring,
        Real.sqrt_div hnum, Real.sqrt_sq (Nat.cast_nonneg N)]
  rw [caseIIMrReceivedSignal_def]; simp_rw [hcom, hsen]

private lemma ae_caseII_pilotComponents {M K L τt : ℕ} (E ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (d lam : ℝ) (θ : Fin M → Fin L → ℝ)
    (a : Fin M → ℝ) (k : Fin K) (hρ : 0 ≤ ρt) (hβ : ∀ m k', 0 ≤ β m k') :
    ∀ᵐ ω ∂infiniteAntennaPilotMeasure M K τt,
      Tendsto (fun N : ℕ ↦ ∑ m : Fin M,
          ((Real.sqrt (ebarFin E β τt ρt a m) / (N : ℝ) : ℝ) : ℂ) *
            (star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ
              gHat ρt β Φ (truncAntenna N ω) m k))
        atTop (𝓝 (∑ m : Fin M,
          ((Real.sqrt (ebarFin E β τt ρt a m) * mmseGain (τt : ℝ) ρt (β m k) : ℝ) : ℂ))) ∧
      (∀ k' ∈ Finset.univ.erase k, Tendsto (fun N : ℕ ↦ ∑ m : Fin M,
          ((Real.sqrt (ebarFin E β τt ρt a m) / (N : ℝ) : ℝ) : ℂ) *
            (star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ
              gHat ρt β Φ (truncAntenna N ω) m k')) atTop (𝓝 0)) ∧
      (∀ p : Fin M × Fin L, Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℂ) *
          (star (channelVec β (truncAntenna N ω) p.1 k) ⬝ᵥ
            ulaResponse d lam (θ p.1 p.2) N)) atTop (𝓝 0)) := by
  have hds := tendsto_ae_caseII_desiredSignal E ρt β hΦ a hρ hβ k
  have hiui : ∀ᵐ ω ∂infiniteAntennaPilotMeasure M K τt, ∀ k' ∈ Finset.univ.erase k,
      Tendsto (fun N : ℕ ↦ ∑ m : Fin M,
          ((Real.sqrt (ebarFin E β τt ρt a m) / (N : ℝ) : ℝ) : ℂ) *
            (star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ
              gHat ρt β Φ (truncAntenna N ω) m k'))
        atTop (𝓝 0) := by
    simp_rw [← Finset.mem_coe]
    rw [ae_ball_iff (Finset.countable_toSet _)]
    intro k' hk'
    exact tendsto_ae_caseII_interUserInterference E ρt β hΦ a (Finset.ne_of_mem_erase hk')
  have hsen : ∀ᵐ ω ∂infiniteAntennaPilotMeasure M K τt, ∀ p : Fin M × Fin L,
      Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℂ) *
          (star (channelVec β (truncAntenna N ω) p.1 k) ⬝ᵥ ulaResponse d lam (θ p.1 p.2) N))
        atTop (𝓝 0) :=
    ae_all_iff.mpr fun p ↦ tendsto_ae_caseII_sensingCoord β d lam θ p.1 k p.2
  filter_upwards [hds, hiui, hsen] with ω hds_ω hiui_ω hsen_ω
  exact ⟨hds_ω, hiui_ω, hsen_ω⟩

private lemma tendsto_caseII_receivedSignal_of_components {M K L τt : ℕ} (E ρt : ℝ)
    (β : Fin M → Fin K → ℝ) (Φ : Matrix (Fin τt) (Fin K) ℂ) (d lam : ℝ)
    (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (ω : InfiniteAntennaPilotSpace M K τt)
    (xc : Fin K → ℂ) (xr : Fin M → Fin L → ℂ) (nk : ℂ) (k : Fin K)
    (hE : 0 ≤ E) (hρ : 0 ≤ ρt) (hβ : ∀ m k', 0 ≤ β m k') (ha : ∀ m, a m = 0 ∨ a m = 1)
    (hds_ω : Tendsto (fun N : ℕ ↦ ∑ m : Fin M,
        ((Real.sqrt (ebarFin E β τt ρt a m) / (N : ℝ) : ℝ) : ℂ) *
          (star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ
            gHat ρt β Φ (truncAntenna N ω) m k))
      atTop (𝓝 (∑ m : Fin M,
        ((Real.sqrt (ebarFin E β τt ρt a m) * mmseGain (τt : ℝ) ρt (β m k) : ℝ) : ℂ))))
    (hiui_ω : ∀ k' ∈ Finset.univ.erase k, Tendsto (fun N : ℕ ↦ ∑ m : Fin M,
        ((Real.sqrt (ebarFin E β τt ρt a m) / (N : ℝ) : ℝ) : ℂ) *
          (star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ
            gHat ρt β Φ (truncAntenna N ω) m k')) atTop (𝓝 0))
    (hsen_ω : ∀ p : Fin M × Fin L, Tendsto (fun N : ℕ ↦ ((N : ℝ)⁻¹ : ℂ) *
        (star (channelVec β (truncAntenna N ω) p.1 k) ⬝ᵥ
          ulaResponse d lam (θ p.1 p.2) N)) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ ↦
        caseIIMrReceivedSignal E ρt β Φ d lam θ a ω xc xr nk N k -
          (∑ m : Fin M,
            ((Real.sqrt (ebarFin E β τt ρt a m) * mmseGain (τt : ℝ) ρt (β m k) : ℝ) : ℂ)) *
            xc k - nk)
      atTop (𝓝 0) := by
  let dsLimit : ℂ := ∑ m : Fin M,
    ((Real.sqrt (ebarFin E β τt ρt a m) * mmseGain (τt : ℝ) ρt (β m k) : ℝ) : ℂ)
  have ht_ds : Tendsto (fun N : ℕ ↦
      ((∑ m : Fin M, ((Real.sqrt (ebarFin E β τt ρt a m) / (N : ℝ) : ℝ) : ℂ) *
        (star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ
          gHat ρt β Φ (truncAntenna N ω) m k)) - dsLimit) * xc k) atTop (𝓝 0) := by
    have ht := (hds_ω.sub (tendsto_const_nhds (x := dsLimit))).mul_const (xc k)
    rwa [show dsLimit = ∑ m : Fin M,
        ((Real.sqrt (ebarFin E β τt ρt a m) * mmseGain (τt : ℝ) ρt (β m k) : ℝ) : ℂ) from rfl,
      sub_self, zero_mul] at ht
  have hiui_t (k' : Fin K) (hk' : k' ∈ Finset.univ.erase k) : Tendsto (fun N : ℕ ↦
      (∑ m : Fin M, ((Real.sqrt (ebarFin E β τt ρt a m) / (N : ℝ) : ℝ) : ℂ) *
        (star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ
          gHat ρt β Φ (truncAntenna N ω) m k')) * xc k') atTop (𝓝 0) := by
    have ht := (hiui_ω k' hk').mul_const (xc k')
    rwa [zero_mul] at ht
  have ht_iui : Tendsto (fun N : ℕ ↦ ∑ k' ∈ Finset.univ.erase k,
      (∑ m : Fin M, ((Real.sqrt (ebarFin E β τt ρt a m) / (N : ℝ) : ℝ) : ℂ) *
        (star (channelVec β (truncAntenna N ω) m k) ⬝ᵥ
          gHat ρt β Φ (truncAntenna N ω) m k')) * xc k') atTop (𝓝 0) := by
    have hs := tendsto_finset_sum_complex (Finset.univ.erase k) _ (fun _ : Fin K ↦ (0 : ℂ))
      hiui_t
    simpa only [Finset.sum_const_zero] using hs
  have ht_sen := tendsto_sensingInterference_sum E β d lam θ a xr ω k hsen_ω
  have htot := (ht_ds.add ht_iui).add ht_sen
  rw [add_zero, add_zero] at htot
  refine htot.congr fun N ↦ ?_
  rw [caseIIMrReceivedSignal_eq E ρt β Φ d lam θ a ω xc xr nk N k hE hρ hβ ha]
  dsimp only [dsLimit]; ring

/-- Full Case II received-signal convergence (`Eq. (37)`, `L995–1000`):
`y_k(N) - (∑ m, √(Ē_m) γ_{mk}) x_{c,k} - n_k → 0` almost surely under
`infiniteAntennaPilotMeasure` as `N → ∞`, for any fixed `(xc, xr, nk)`. -/
theorem tendsto_ae_caseII_receivedSignal {M K L τt : ℕ} (E ρt : ℝ) (β : Fin M → Fin K → ℝ)
    {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1) (d lam : ℝ) (θ : Fin M → Fin L → ℝ)
    (a : Fin M → ℝ) (xc : Fin K → ℂ) (xr : Fin M → Fin L → ℂ) (nk : ℂ) (k : Fin K)
    (hE : 0 ≤ E) (hρ : 0 ≤ ρt) (hβ : ∀ m k', 0 ≤ β m k') (ha : ∀ m, a m = 0 ∨ a m = 1) :
    ∀ᵐ ω ∂infiniteAntennaPilotMeasure M K τt,
      Tendsto (fun N : ℕ ↦
          caseIIMrReceivedSignal E ρt β Φ d lam θ a ω xc xr nk N k -
            (∑ m : Fin M,
              ((Real.sqrt (ebarFin E β τt ρt a m) * mmseGain (τt : ℝ) ρt (β m k) : ℝ) : ℂ)) *
              xc k - nk)
        atTop (𝓝 0) := by
  filter_upwards [ae_caseII_pilotComponents E ρt β hΦ d lam θ a k hρ hβ]
    with ω ⟨hds_ω, hiui_ω, hsen_ω⟩
  exact tendsto_caseII_receivedSignal_of_components E ρt β Φ d lam θ a ω xc xr nk k
    hE hρ hβ ha hds_ω hiui_ω hsen_ω

/-- Canonical infinite-antenna full-network sample space coupling `InfiniteAntennaPilotSpace` with
communication symbols `x_c`, sensing symbols `x_r`, and UE noise `n`. -/
abbrev InfiniteAntennaSpace (M K L τt : ℕ) : Type :=
  InfiniteAntennaPilotSpace M K τt × (Fin K → ℂ) × (Fin M → Fin L → ℂ) × (Fin K → ℂ)

/-- Product probability measure on `InfiniteAntennaSpace M K L τt`. -/
noncomputable def infiniteAntennaMeasure (M K L τt : ℕ) (μxc : Measure (Fin K → ℂ))
    (μxr : Measure (Fin M → Fin L → ℂ)) : Measure (InfiniteAntennaSpace M K L τt) :=
  (infiniteAntennaPilotMeasure M K τt).prod
    (μxc.prod (μxr.prod (properComplexGaussianMeasure (0 : Fin K → ℂ) 1)))

lemma infiniteAntennaMeasure_def (M K L τt : ℕ) (μxc : Measure (Fin K → ℂ))
    (μxr : Measure (Fin M → Fin L → ℂ)) :
    infiniteAntennaMeasure M K L τt μxc μxr =
      (infiniteAntennaPilotMeasure M K τt).prod
        (μxc.prod (μxr.prod (properComplexGaussianMeasure (0 : Fin K → ℂ) 1))) :=
  (rfl)

instance isProbabilityMeasure_infiniteAntennaMeasure (M K L τt : ℕ)
    (μxc : Measure (Fin K → ℂ)) (μxr : Measure (Fin M → Fin L → ℂ))
    [IsProbabilityMeasure μxc] [IsProbabilityMeasure μxr] :
    IsProbabilityMeasure (infiniteAntennaMeasure M K L τt μxc μxr) := by
  rw [infiniteAntennaMeasure_def]
  infer_instance

/-- Full Case II received-signal convergence on the joint network probability space
`InfiniteAntennaSpace M K L τt` for arbitrary symbol probability laws `μxc` and `μxr`. -/
theorem tendsto_ae_caseII_receivedSignal_prod {M K L τt : ℕ} (E ρt : ℝ)
    (β : Fin M → Fin K → ℝ) {Φ : Matrix (Fin τt) (Fin K) ℂ} (hΦ : Φᴴ * Φ = 1)
    (d lam : ℝ) (θ : Fin M → Fin L → ℝ) (a : Fin M → ℝ) (μxc : Measure (Fin K → ℂ))
    (μxr : Measure (Fin M → Fin L → ℂ)) [IsProbabilityMeasure μxc] [IsProbabilityMeasure μxr]
    (k : Fin K) (hE : 0 ≤ E) (hρ : 0 ≤ ρt) (hβ : ∀ m k', 0 ≤ β m k')
    (ha : ∀ m, a m = 0 ∨ a m = 1) :
    ∀ᵐ s ∂infiniteAntennaMeasure M K L τt μxc μxr,
      Tendsto (fun N : ℕ ↦
          caseIIMrReceivedSignal E ρt β Φ d lam θ a s.1 s.2.1 s.2.2.1 (s.2.2.2 k) N k -
            (∑ m : Fin M,
              ((Real.sqrt (ebarFin E β τt ρt a m) * mmseGain (τt : ℝ) ρt (β m k) : ℝ) : ℂ)) *
              s.2.1 k - s.2.2.2 k)
        atTop (𝓝 0) := by
  let μsym := μxc.prod (μxr.prod (properComplexGaussianMeasure (0 : Fin K → ℂ) 1))
  have hmp : MeasurePreserving Prod.fst
      ((infiniteAntennaPilotMeasure M K τt).prod μsym)
      (infiniteAntennaPilotMeasure M K τt) :=
    measurePreserving_fst
  have hcomp := hmp.quasiMeasurePreserving.ae
    (ae_caseII_pilotComponents E ρt β hΦ d lam θ a k hρ hβ)
  rw [infiniteAntennaMeasure_def]
  filter_upwards [hcomp] with s ⟨hds_s, hiui_s, hsen_s⟩
  exact tendsto_caseII_receivedSignal_of_components E ρt β Φ d lam θ a s.1 s.2.1 s.2.2.1
    (s.2.2.2 k) k hE hρ hβ ha hds_s hiui_s hsen_s

end Papers.arxiv_2404_17263
