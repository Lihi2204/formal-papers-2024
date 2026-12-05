module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emil Dare, Markus Kiderlen, Christoph
   Thäle, "A Blaschke–Petkantschin formula for linear and affine subspaces with application to
   intersection probabilities", arXiv:2404.14253, https://arxiv.org/abs/2404.14253, DOI:
   https://doi.org/10.1016/j.na.2024.113672. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2404_14253.Defs
public import Papers.arxiv_2404_14253.RotationalReduction
public import Papers.arxiv_2404_14253.MainFormula
public import Papers.arxiv_2404_14253.MainFormulaBochner
public import PaperLib.Geometry.BlaschkePetkantschin.AffineBlaschkePetkantschin

/-!
# Sections 4.2–4.4 & Section 7.2: Corollaries and Multiple Intersections

Formalization of Corollaries 4.2–4.4 and Section 7.2 of Emil Dare, Markus Kiderlen, and
Christoph Thäle (`arXiv:2404.14253`), under standard Lean axioms.
-/

public section
noncomputable section

namespace Papers.arxiv_2404_14253

open MeasureTheory EuclideanSpace ProbabilityTheory
open scoped ENNReal InnerProductSpace EuclideanSpace.AffineGrassmannian

private abbrev dist0 (n : ℕ) (E : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) E

/-! ### 1. Corollary 4.2: Ball-Hitting Restriction (`\label{cor:Hindicator}`) -/
section CorollaryHIndicator

private lemma ballHittingSet_ind_eq {n p : ℕ} {h : ℝ} (hh : 0 ≤ h) {α : Type*} [Zero α] [One α]
    (E : AffineGrassmannian n p) :
    (AffineGrassmannian.ballHittingSet n p h).indicator (1 : AffineGrassmannian n p → α) E =
      (Set.Iic h).indicator (1 : ℝ → α) (dist0 n (E : Set _)) := by
  have hS := AffineGrassmannian.ballHittingSet_eq_setOf_infDist_le n p hh
  by_cases hE : E ∈ AffineGrassmannian.ballHittingSet n p h
  · rw [Set.indicator_of_mem hE, Set.indicator_of_mem (show _ ∈ Set.Iic h from hS.subset hE)]; rfl
  · rw [Set.indicator_of_notMem hE,
      Set.indicator_of_notMem (show _ ∉ Set.Iic h from fun hle ↦ hE (hS.superset hle))]

/-- **Corollary 4.2 (`\label{cor:Hindicator}`, `EmilMarkusChristoph.tex:443–454`) — `ℝ≥0∞`**. -/
theorem corollary_hIndicator_lintegral {n q γ : ℕ} (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n)
    (hγq : γ < q) {h : ℝ} (hh : 0 < h) {f : AffineGrassmannian n γ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ L : Grassmannian n q, ∫⁻ E in AffineGrassmannian.ballHittingSet n (n - q + γ) h,
        f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L)
        ∂AffineGrassmannian.measure n (n - q + γ) (by omega)
      ∂Grassmannian.probMeasure n q hqn.le) =
    ENNReal.ofReal (bpConst n q γ) * ∫⁻ E : AffineGrassmannian n γ, f E *
        ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
            (-((n - q : ℕ) : ℝ)) *
          jhBallWeight n q h (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)))
        ∂AffineGrassmannian.measure n γ (by omega) := by
  have hS := (AffineGrassmannian.isClosed_ballHittingSet n (n - q + γ) hh.le).measurableSet
  have hlhs : (∫⁻ L : Grassmannian n q, ∫⁻ E in AffineGrassmannian.ballHittingSet n (n - q + γ) h,
        f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L)
        ∂AffineGrassmannian.measure n (n - q + γ) (by omega)
      ∂Grassmannian.probMeasure n q hqn.le) =
      ∫⁻ L : Grassmannian n q, ∫⁻ E : AffineGrassmannian n (n - q + γ),
        f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L) *
          (AffineGrassmannian.ballHittingSet n (n - q + γ) h).indicator 1 E
        ∂AffineGrassmannian.measure n (n - q + γ) (by omega)
      ∂Grassmannian.probMeasure n q hqn.le := lintegral_congr fun L ↦ by
    rw [← lintegral_indicator hS]; exact lintegral_congr fun E ↦ by
      by_cases hE : E ∈ AffineGrassmannian.ballHittingSet n (n - q + γ) h <;> simp [hE]
  rw [hlhs, theorem_general_lintegral (H_I := (Set.Iic h).indicator 1) hn hq1 hqn hγq
    (measurable_const.indicator measurableSet_Iic) (fun E ↦ ballHittingSet_ind_eq hh.le E) hf]
  congr 1; exact lintegral_congr fun E ↦ by
    rw [mul_assoc, jhWeightENNReal_ballIndicator hqn hh Metric.infDist_nonneg,
      ← ENNReal.ofReal_mul (Real.rpow_nonneg Metric.infDist_nonneg _)]

/-- **Corollary 4.2 (`\label{cor:Hindicator}`, `EmilMarkusChristoph.tex:443–454`) — Bochner**. -/
theorem corollary_hIndicator {n q γ : ℕ} (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (hγq : γ < q)
    {h : ℝ} (hh : 0 < h) {f : AffineGrassmannian n γ → ℝ} (hf : Measurable f)
    (h_int : Integrable (Function.uncurry fun (L : Grassmannian n q)
        (E : AffineGrassmannian n (n - q + γ)) ↦
          f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L))
      ((Grassmannian.probMeasure n q hqn.le).prod
        ((AffineGrassmannian.measure n (n - q + γ) (by omega)).restrict
          (AffineGrassmannian.ballHittingSet n (n - q + γ) h)))) :
    Integrable (fun E : AffineGrassmannian n γ ↦ f E *
        Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^ (-((n - q : ℕ) : ℝ)) *
        jhBallWeight n q h (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)))
      (AffineGrassmannian.measure n γ (by omega)) ∧
    (∫ L : Grassmannian n q, ∫ E in AffineGrassmannian.ballHittingSet n (n - q + γ) h,
        f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L)
        ∂AffineGrassmannian.measure n (n - q + γ) (by omega)
      ∂Grassmannian.probMeasure n q hqn.le) =
    bpConst n q γ * ∫ E : AffineGrassmannian n γ, f E *
        Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^ (-((n - q : ℕ) : ℝ)) *
        jhBallWeight n q h (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
        ∂AffineGrassmannian.measure n γ (by omega) := by
  have hS := (AffineGrassmannian.isClosed_ballHittingSet n (n - q + γ) hh.le).measurableSet
  let H_I : ℝ → ℝ := (Set.Iic h).indicator 1
  let H : AffineGrassmannian n (n - q + γ) → ℝ :=
    (AffineGrassmannian.ballHittingSet n (n - q + γ) h).indicator 1
  have hH_I : Measurable H_I := measurable_const.indicator measurableSet_Iic
  have h_int' : Integrable (Function.uncurry fun L E ↦
      f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L) * H E)
      ((Grassmannian.probMeasure n q hqn.le).prod
        (AffineGrassmannian.measure n (n - q + γ) (by omega))) := by
    rw [show (Grassmannian.probMeasure n q hqn.le).prod
        ((AffineGrassmannian.measure n (n - q + γ) (by omega)).restrict _) =
        ((Grassmannian.probMeasure n q hqn.le).prod
          (AffineGrassmannian.measure n (n - q + γ) (by omega))).restrict
          (Set.univ ×ˢ AffineGrassmannian.ballHittingSet n (n - q + γ) h) from by
      rw [← Measure.prod_restrict, Measure.restrict_univ]] at h_int
    refine ((integrable_indicator_iff (MeasurableSet.univ.prod hS)).mpr h_int).congr
      (Filter.Eventually.of_forall fun p ↦ ?_)
    by_cases hp2 : p.2 ∈ AffineGrassmannian.ballHittingSet n (n - q + γ) h <;>
      simp [Function.uncurry, H, hp2, Set.mem_prod]
  have heq_rhs : (fun E : AffineGrassmannian n γ ↦ f E * dist0 n (E : Set _) ^
      (-((n - q : ℕ) : ℝ)) * jhWeight n q H_I (dist0 n (E : Set _))) = fun E ↦ f E *
      dist0 n (E : Set _) ^ (-((n - q : ℕ) : ℝ)) * jhBallWeight n q h (dist0 n (E : Set _)) :=
    funext fun E ↦ by rw [jhWeight_ballIndicator hqn hh Metric.infDist_nonneg]
  refine ⟨heq_rhs ▸ integrable_jhWeight_mul_of_integrable_interLinear
    hn hq1 hqn hγq hH_I (fun E ↦ ballHittingSet_ind_eq hh.le E) hf h_int', ?_⟩
  have hlhs : (∫ L : Grassmannian n q, ∫ E in AffineGrassmannian.ballHittingSet n (n - q + γ) h,
        f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L)
        ∂AffineGrassmannian.measure n (n - q + γ) (by omega)
      ∂Grassmannian.probMeasure n q hqn.le) = ∫ L : Grassmannian n q,
        ∫ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L) * H E
        ∂AffineGrassmannian.measure n (n - q + γ) (by omega) ∂Grassmannian.probMeasure n q hqn.le :=
    integral_congr_ae (Filter.Eventually.of_forall fun L ↦ by
      dsimp only; rw [← integral_indicator hS]
      exact integral_congr_ae (Filter.Eventually.of_forall fun E ↦ by
        by_cases hE : E ∈ AffineGrassmannian.ballHittingSet n (n - q + γ) h <;> simp [H, hE]))
  rw [hlhs, theorem_general hn hq1 hqn hγq hH_I (fun E ↦ ballHittingSet_ind_eq hh.le E)
    hf h_int', heq_rhs]

end CorollaryHIndicator

/-! ### 2. Corollary 4.3: Constant Density `H ≡ 1` (`\label{thm:Hconstant}`) -/
section CorollaryHConstant

/-- Evaluation of `jhWeightENNReal n q 1 r` for `q < n`. -/
theorem jhWeightENNReal_one {n q : ℕ} (hqn : q < n) (r : ℝ) :
    jhWeightENNReal n q (1 : ℝ → ℝ≥0∞) r =
      ENNReal.ofReal (sphereArea (n + 1) / (sphereArea (q + 1) * sphereArea (n - q))) := by
  have hb : 0 < ((n - q : ℕ) : ℝ) / 2 := div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hqn)) two_pos
  have hq : ((q : ℝ) + 1) / 2 = ((q + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
  rw [jhWeightENNReal_apply]; simp_rw [Pi.one_apply, one_mul]
  rw [ProbabilityTheory.setLIntegral_Ioo_pow_mul_one_sub_sq_rpow q hb ⟨zero_le_one, le_rfl⟩,
    one_pow, hq, ProbabilityTheory.incompleteBeta_one (by positivity) hb,
    ProbabilityTheory.beta_half_natCast (Nat.succ_pos q) (Nat.sub_pos_of_lt hqn),
    show (q + 1) + (n - q) = n + 1 by omega]; congr 1; ring

/-- Evaluation of `jhWeight n q 1 r` for `q < n`. -/
theorem jhWeight_one {n q : ℕ} (hqn : q < n) (r : ℝ) : jhWeight n q (1 : ℝ → ℝ) r =
    sphereArea (n + 1) / (sphereArea (q + 1) * sphereArea (n - q)) := by
  have hb : 0 < ((n - q : ℕ) : ℝ) / 2 := div_pos (Nat.cast_pos.mpr (Nat.sub_pos_of_lt hqn)) two_pos
  have hq : ((q : ℝ) + 1) / 2 = ((q + 1 : ℕ) : ℝ) / 2 := by push_cast; ring
  rw [jhWeight_apply, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]; simp_rw [Pi.one_apply, one_mul]
  rw [ProbabilityTheory.setIntegral_Ioo_pow_mul_one_sub_sq_rpow q hb ⟨zero_le_one, le_rfl⟩,
    one_pow, hq, ProbabilityTheory.incompleteBeta_one (by positivity) hb,
    ProbabilityTheory.beta_half_natCast (Nat.succ_pos q) (Nat.sub_pos_of_lt hqn),
    show (q + 1) + (n - q) = n + 1 by omega]; ring

/-- Constant identity `D(n, q, γ) * (ω_{n+1} / (ω_{q+1} ω_{n-q})) = \tilde D(n, q, γ)`. -/
theorem bpConst_mul_jhWeight_one {n q : ℕ} (hqn : q < n) (γ : ℕ) :
    bpConst n q γ * (sphereArea (n + 1) / (sphereArea (q + 1) * sphereArea (n - q))) =
      bpTildeConst n q γ := by
  rw [bpConst_def, bpTildeConst_def]; field_simp [sphereArea_ne_zero (Nat.sub_pos_of_lt hqn)]

/-- **Corollary 4.3 (`\label{thm:Hconstant}`, `EmilMarkusChristoph.tex:464–482`) — `ℝ≥0∞`**. -/
theorem corollary_hConstant_lintegral {n q γ : ℕ} (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n)
    (hγq : γ < q) {f : AffineGrassmannian n γ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ L : Grassmannian n q, ∫⁻ E : AffineGrassmannian n (n - q + γ),
        f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L)
        ∂AffineGrassmannian.measure n (n - q + γ) (by omega)
      ∂Grassmannian.probMeasure n q hqn.le) =
    ENNReal.ofReal (bpTildeConst n q γ) * ∫⁻ E : AffineGrassmannian n γ,
        f E * ENNReal.ofReal (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^
            (-((n - q : ℕ) : ℝ)))
        ∂AffineGrassmannian.measure n γ (by omega) := by
  have hlhs : (∫⁻ L : Grassmannian n q, ∫⁻ E : AffineGrassmannian n (n - q + γ),
        f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L)
        ∂AffineGrassmannian.measure n (n - q + γ) (by omega)
      ∂Grassmannian.probMeasure n q hqn.le) = ∫⁻ L : Grassmannian n q,
        ∫⁻ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L) *
          (1 : AffineGrassmannian n (n - q + γ) → ℝ≥0∞) E
        ∂AffineGrassmannian.measure n (n - q + γ) (by omega) ∂Grassmannian.probMeasure n q hqn.le :=
    by simp only [Pi.one_apply, mul_one]
  rw [hlhs, theorem_general_lintegral (H := (1 : AffineGrassmannian n (n - q + γ) → ℝ≥0∞))
    (H_I := (1 : ℝ → ℝ≥0∞)) hn hq1 hqn hγq measurable_const (fun _ ↦ rfl) hf]
  simp_rw [jhWeightENNReal_one hqn]
  have hm_int : Measurable fun E : AffineGrassmannian n γ ↦ f E *
      ENNReal.ofReal (dist0 n (E : Set _) ^ (-((n - q : ℕ) : ℝ))) :=
    hf.mul (((AffineGrassmannian.continuous_infDist_zero n γ).measurable.pow_const
      (-((n - q : ℕ) : ℝ))).ennreal_ofReal)
  rw [lintegral_mul_const _ hm_int, ← mul_assoc, mul_comm (ENNReal.ofReal (bpConst n q γ)),
    mul_assoc, ← ENNReal.ofReal_mul (bpConst_pos hqn hγq).le, bpConst_mul_jhWeight_one hqn,
    mul_comm]

/-- **Corollary 4.3 (`\label{thm:Hconstant}`, `EmilMarkusChristoph.tex:464–482`) — Bochner**. -/
theorem corollary_hConstant {n q γ : ℕ} (hn : 2 ≤ n) (hq1 : 1 ≤ q) (hqn : q < n) (hγq : γ < q)
    {f : AffineGrassmannian n γ → ℝ} (hf : Measurable f)
    (h_int : Integrable (Function.uncurry fun (L : Grassmannian n q)
        (E : AffineGrassmannian n (n - q + γ)) ↦
          f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L))
      ((Grassmannian.probMeasure n q hqn.le).prod
        (AffineGrassmannian.measure n (n - q + γ) (by omega)))) :
    Integrable (fun E : AffineGrassmannian n γ ↦ f E *
        Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^ (-((n - q : ℕ) : ℝ)))
      (AffineGrassmannian.measure n γ (by omega)) ∧
    (∫ L : Grassmannian n q, ∫ E : AffineGrassmannian n (n - q + γ),
        f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L)
        ∂AffineGrassmannian.measure n (n - q + γ) (by omega)
      ∂Grassmannian.probMeasure n q hqn.le) =
    bpTildeConst n q γ * ∫ E : AffineGrassmannian n γ, f E *
        Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^ (-((n - q : ℕ) : ℝ))
        ∂AffineGrassmannian.measure n γ (by omega) := by
  let c : ℝ := sphereArea (n + 1) / (sphereArea (q + 1) * sphereArea (n - q))
  have hc_pos : 0 < c := div_pos (sphereArea_pos (Nat.succ_pos n))
    (mul_pos (sphereArea_pos (Nat.succ_pos q)) (sphereArea_pos (Nat.sub_pos_of_lt hqn)))
  have h_int' : Integrable (Function.uncurry fun L E ↦
      f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E L) *
        (1 : AffineGrassmannian n (n - q + γ) → ℝ) E)
      ((Grassmannian.probMeasure n q hqn.le).prod
        (AffineGrassmannian.measure n (n - q + γ) (by omega))) := by
    simpa only [Pi.one_apply, mul_one] using h_int
  have hint_c : Integrable (fun E : AffineGrassmannian n γ ↦ (f E *
      dist0 n (E : Set _) ^ (-((n - q : ℕ) : ℝ))) * c)
      (AffineGrassmannian.measure n γ (by omega)) := by
    simpa only [jhWeight_one hqn] using integrable_jhWeight_mul_of_integrable_interLinear
      (H := (1 : AffineGrassmannian n (n - q + γ) → ℝ)) (H_I := (1 : ℝ → ℝ))
      hn hq1 hqn hγq measurable_const (fun _ ↦ rfl) hf h_int'
  refine ⟨by simpa [mul_assoc, mul_inv_cancel₀ hc_pos.ne'] using hint_c.mul_const c⁻¹, ?_⟩
  have heq := theorem_general (H := (1 : AffineGrassmannian n (n - q + γ) → ℝ))
    (H_I := (1 : ℝ → ℝ)) hn hq1 hqn hγq measurable_const (fun _ ↦ rfl) hf h_int'
  simp_rw [Pi.one_apply, mul_one, jhWeight_one hqn] at heq
  rw [heq, integral_mul_const, ← mul_assoc, mul_comm (bpConst n q γ), mul_assoc,
    bpConst_mul_jhWeight_one hqn, mul_comm]

end CorollaryHConstant

/-! ### 3. Corollary 4.4: Multiple Intersections -/
section CorollaryMultipleIntersections

/-- Recursive dimension `∑ i, ds i - k * n` of intersecting `k + 1` subspaces in `ℝ^n`. -/
def interDimFin (n : ℕ) : (k : ℕ) → (Fin (k + 1) → ℕ) → ℕ
  | 0, ds => ds 0
  | k + 1, ds => ds 0 + interDimFin n k (Fin.tail ds) - n

private lemma interDimFin_le (n : ℕ) :
    ∀ (k : ℕ) (ds : Fin (k + 1) → ℕ), (∀ i, ds i ≤ n) → interDimFin n k ds ≤ n
  | 0, ds, hds => hds 0
  | k + 1, ds, hds => by
      have := interDimFin_le n k (Fin.tail ds) fun i ↦ hds i.succ
      have := hds 0; dsimp only [interDimFin]; omega

/-- Closed form for `interDimFin` when the sum of dimensions is at least `k * n`. -/
theorem interDimFin_eq (n : ℕ) :
    ∀ (k : ℕ) (ds : Fin (k + 1) → ℕ), (∀ i, ds i ≤ n) → k * n ≤ ∑ i, ds i →
      interDimFin n k ds = (∑ i, ds i) - k * n
  | 0, ds, _, _ => by simp [interDimFin]
  | k + 1, ds, hds, hsum => by
      have hs : ∑ i, ds i = ds 0 + ∑ i, Fin.tail ds i := Fin.sum_univ_succ ds
      have ht : k * n ≤ ∑ i : Fin (k + 1), Fin.tail ds i := by
        have := hds 0; rw [hs, Nat.succ_mul] at hsum; omega
      have ih := interDimFin_eq n k (Fin.tail ds) (fun i ↦ hds i.succ) ht
      dsimp only [interDimFin]; rw [ih, hs, Nat.succ_mul]; omega

private lemma interDimFin_succ_step (n k : ℕ) (ds : Fin (k + 2) → ℕ)
    (hds : ∀ i, ds i ≤ n) (hsum : (k + 1) * n ≤ ∑ i, ds i) :
    k * n ≤ ∑ i, Fin.tail ds i ∧ n ≤ ds 0 + interDimFin n k (Fin.tail ds) := by
  have hs : ∑ i, ds i = ds 0 + ∑ i, Fin.tail ds i := Fin.sum_univ_succ ds
  have ht : k * n ≤ ∑ i : Fin (k + 1), Fin.tail ds i := by
    have := hds 0; rw [hs, Nat.succ_mul] at hsum; omega
  have heq := interDimFin_eq n k (Fin.tail ds) (fun i ↦ hds i.succ) ht
  rw [hs, Nat.succ_mul] at hsum; exact ⟨ht, by omega⟩

/-- Transport a `Grassmannian n a` along `a = b`. -/
def castGrassmannian {n a b : ℕ} (h : a = b) (L : Grassmannian n a) : Grassmannian n b :=
  ⟨L.toSubmodule, L.finrank_eq.trans h⟩

/-- Transport an `AffineGrassmannian n a` along `a = b`. -/
def castAffine {n a b : ℕ} (h : a = b) (E : AffineGrassmannian n a) : AffineGrassmannian n b :=
  ⟨E.toAffineSubspace, E.nonempty, E.finrank_direction.trans h⟩

/-- Recursive transverse intersection of `k + 1` linear subspaces. -/
def multiInterGrassmannian {n : ℕ} :
    (k : ℕ) → (qs : Fin (k + 1) → ℕ) → (∀ i, qs i ≤ n) →
    (∀ i, Grassmannian n (qs i)) → Grassmannian n (interDimFin n k qs)
  | 0, _, _, Ls => Ls 0
  | k + 1, qs, hq, Ls => Grassmannian.interGrassmannian (interDimFin_le n (k + 1) qs hq)
      (Ls 0) (multiInterGrassmannian k (Fin.tail qs) (fun i ↦ hq i.succ) (Fin.tail Ls))

/-- Recursive transverse intersection of `k + 1` affine subspaces. -/
def multiInterAffine {n : ℕ} :
    (k : ℕ) → (ps : Fin (k + 1) → ℕ) → (∀ i, ps i ≤ n) →
    (∀ i, AffineGrassmannian n (ps i)) → AffineGrassmannian n (interDimFin n k ps)
  | 0, _, _, Es => Es 0
  | k + 1, ps, hp, Es => AffineGrassmannian.interAffine (interDimFin_le n (k + 1) ps hp)
      (Es 0) (multiInterAffine k (Fin.tail ps) (fun i ↦ hp i.succ) (Fin.tail Es))

/-- Iterated `lintegral` over `∏_{i=0}^k Grassmannian n (qs i)` wrt `ν_{qs i}`. -/
def lintegralGrassmannianTuple (n : ℕ) :
    (k : ℕ) → (qs : Fin (k + 1) → ℕ) → (∀ i, qs i ≤ n) →
    ((∀ i, Grassmannian n (qs i)) → ℝ≥0∞) → ℝ≥0∞
  | 0, qs, hq, F => ∫⁻ L₀ : Grassmannian n (qs 0),
      F (Fin.cases (motive := fun i ↦ Grassmannian n (qs i)) L₀ fun i ↦ Fin.elim0 i)
      ∂Grassmannian.probMeasure n (qs 0) (hq 0)
  | k + 1, qs, hq, F => ∫⁻ L₀ : Grassmannian n (qs 0),
      lintegralGrassmannianTuple n k (Fin.tail qs) (fun i ↦ hq i.succ)
        (fun Ls ↦ F (Fin.cases (motive := fun i ↦ Grassmannian n (qs i)) L₀ Ls))
      ∂Grassmannian.probMeasure n (qs 0) (hq 0)

/-- Iterated `lintegral` over `∏_{i=0}^k AffineGrassmannian n (ps i)` wrt `μ_{ps i}`. -/
def lintegralAffineTuple (n : ℕ) :
    (k : ℕ) → (ps : Fin (k + 1) → ℕ) → (∀ i, ps i ≤ n) →
    ((∀ i, AffineGrassmannian n (ps i)) → ℝ≥0∞) → ℝ≥0∞
  | 0, ps, hp, F => ∫⁻ E₀ : AffineGrassmannian n (ps 0),
      F (Fin.cases (motive := fun i ↦ AffineGrassmannian n (ps i)) E₀ fun i ↦ Fin.elim0 i)
      ∂AffineGrassmannian.measure n (ps 0) (hp 0)
  | k + 1, ps, hp, F => ∫⁻ E₀ : AffineGrassmannian n (ps 0),
      lintegralAffineTuple n k (Fin.tail ps) (fun i ↦ hp i.succ)
        (fun Es ↦ F (Fin.cases (motive := fun i ↦ AffineGrassmannian n (ps i)) E₀ Es))
      ∂AffineGrassmannian.measure n (ps 0) (hp 0)

private lemma lintegralGrassmannianTuple_multiInterGrassmannian {n : ℕ} (hn : 2 ≤ n) :
    ∀ (k : ℕ) (qs : Fin (k + 1) → ℕ) (hq : ∀ i, qs i ≤ n) (_hsum : k * n ≤ ∑ i, qs i)
      {g : Grassmannian n (interDimFin n k qs) → ℝ≥0∞}, Measurable g →
      lintegralGrassmannianTuple n k qs hq (fun Ls ↦ g (multiInterGrassmannian k qs hq Ls)) =
        ∫⁻ L : Grassmannian n (interDimFin n k qs), g L
          ∂Grassmannian.probMeasure n (interDimFin n k qs) (interDimFin_le n k qs hq)
  | 0, _, _, _, _, _ => lintegral_congr fun _ ↦ by
      dsimp only [multiInterGrassmannian]; rw [Fin.cases_zero]
  | k + 1, qs, hq, hsum, g, hg => by
      have hs := interDimFin_succ_step n k qs hq hsum
      have hds : qs 0 + interDimFin n k (Fin.tail qs) = n + interDimFin n (k + 1) qs := by
        dsimp only [interDimFin]; have := hs.2; omega
      let hqt : ∀ i, Fin.tail qs i ≤ n := fun i ↦ hq i.succ
      have hmi := Grassmannian.measurable_interGrassmannian (interDimFin_le n (k + 1) qs hq) hds
      dsimp only [lintegralGrassmannianTuple, multiInterGrassmannian]
      have hin : ∀ L₀, lintegralGrassmannianTuple n k (Fin.tail qs) (fun i ↦ hq i.succ)
          (fun Ls ↦ g (Grassmannian.interGrassmannian _
            ((Fin.cases (motive := fun i ↦ Grassmannian n (qs i)) L₀ Ls) 0)
            (multiInterGrassmannian k (Fin.tail qs) (fun i ↦ hq i.succ)
              (Fin.tail (Fin.cases (motive := fun i ↦ Grassmannian n (qs i)) L₀ Ls))))) =
          ∫⁻ R, g (Grassmannian.interGrassmannian (interDimFin_le n (k + 1) qs hq) L₀ R)
            ∂Grassmannian.probMeasure n _ (interDimFin_le n k (Fin.tail qs) hqt) :=
        fun L₀ ↦ by
          change lintegralGrassmannianTuple n k (Fin.tail qs) hqt
              (fun Ls ↦ g (Grassmannian.interGrassmannian _ L₀
                (multiInterGrassmannian k (Fin.tail qs) hqt Ls))) = _
          exact lintegralGrassmannianTuple_multiInterGrassmannian hn k (Fin.tail qs)
            hqt hs.1 (hg.comp (hmi.comp (measurable_const.prodMk measurable_id)))
      simp_rw [hin]
      rw [show (∫⁻ L₀, ∫⁻ R, g (Grassmannian.interGrassmannian
              (interDimFin_le n (k + 1) qs hq) L₀ R)
            ∂Grassmannian.probMeasure n _ (interDimFin_le n k (Fin.tail qs) hqt)
            ∂Grassmannian.probMeasure n (qs 0) (hq 0)) =
          ∫⁻ p : Grassmannian n (qs 0) × Grassmannian n (interDimFin n k (Fin.tail qs)),
            g (Function.uncurry (Grassmannian.interGrassmannian (interDimFin_le n (k + 1) qs hq)) p)
            ∂((Grassmannian.probMeasure n (qs 0) (hq 0)).prod
              (Grassmannian.probMeasure n _ (interDimFin_le n k (Fin.tail qs) hqt))) from
          (lintegral_prod (fun p ↦ g (Function.uncurry
            (Grassmannian.interGrassmannian (interDimFin_le n (k + 1) qs hq)) p))
            (hg.comp hmi).aemeasurable).symm]
      rw [← lintegral_map hg hmi,
        Grassmannian.map_prod_interGrassmannian hn (hq 0)
          (interDimFin_le n k (Fin.tail qs) hqt)
          (interDimFin_le n (k + 1) qs hq) hds]

private lemma lintegralAffineTuple_multiInterAffine {n : ℕ} (hn : 1 ≤ n) :
    ∀ (k : ℕ) (ps : Fin (k + 1) → ℕ) (hp : ∀ i, ps i ≤ n) (_hsum : k * n ≤ ∑ i, ps i)
      {f : AffineGrassmannian n (interDimFin n k ps) → ℝ≥0∞}, Measurable f →
      lintegralAffineTuple n k ps hp (fun Es ↦ f (multiInterAffine k ps hp Es)) =
        ENNReal.ofReal ((sphereArea (interDimFin n k ps + 1) * sphereArea (n + 1) ^ (k + 1)) /
            (sphereArea (n + 1) * ∏ i : Fin (k + 1), sphereArea (ps i + 1))) *
          ∫⁻ E : AffineGrassmannian n (interDimFin n k ps), f E
            ∂AffineGrassmannian.measure n (interDimFin n k ps) (interDimFin_le n k ps hp)
  | 0, ps, hp, _, _, _ => by
      dsimp only [lintegralAffineTuple, multiInterAffine, interDimFin]
      have hc : (sphereArea (ps 0 + 1) * sphereArea (n + 1) ^ 1) /
          (sphereArea (n + 1) * ∏ i : Fin 1, sphereArea (ps i + 1)) = 1 := by
        rw [Fin.prod_univ_one, pow_one, mul_comm (sphereArea (ps 0 + 1))]
        exact div_self (mul_ne_zero (sphereArea_ne_zero (Nat.succ_pos n))
          (sphereArea_ne_zero (Nat.succ_pos _)))
      rw [hc, ENNReal.ofReal_one, one_mul]; exact lintegral_congr fun _ ↦ by rw [Fin.cases_zero]
  | k + 1, ps, hp, hsum, f, hf => by
      have hs := interDimFin_succ_step n k ps hp hsum
      have hds : ps 0 + interDimFin n k (Fin.tail ps) = n + interDimFin n (k + 1) ps := by
        dsimp only [interDimFin]; have := hs.2; omega
      let hpt : ∀ i, Fin.tail ps i ≤ n := fun i ↦ hp i.succ
      have hmi := AffineGrassmannian.measurable_interAffine (interDimFin_le n (k + 1) ps hp) hds
      let c_t : ℝ := (sphereArea (interDimFin n k (Fin.tail ps) + 1) *
        sphereArea (n + 1) ^ (k + 1)) /
        (sphereArea (n + 1) * ∏ i : Fin (k + 1), sphereArea (Fin.tail ps i + 1))
      have hc_nn : 0 ≤ c_t := div_nonneg
        (mul_nonneg (sphereArea_nonneg _) (pow_nonneg (sphereArea_nonneg _) _))
        (mul_nonneg (sphereArea_nonneg _) (Finset.prod_nonneg fun _ _ ↦ sphereArea_nonneg _))
      dsimp only [lintegralAffineTuple, multiInterAffine]
      have hin : ∀ E₀, lintegralAffineTuple n k (Fin.tail ps) (fun i ↦ hp i.succ)
          (fun Es ↦ f (AffineGrassmannian.interAffine _
            ((Fin.cases (motive := fun i ↦ AffineGrassmannian n (ps i)) E₀ Es) 0)
            (multiInterAffine k (Fin.tail ps) (fun i ↦ hp i.succ)
              (Fin.tail (Fin.cases (motive := fun i ↦ AffineGrassmannian n (ps i)) E₀ Es))))) =
          ENNReal.ofReal c_t * ∫⁻ R,
            f (AffineGrassmannian.interAffine (interDimFin_le n (k + 1) ps hp) E₀ R)
            ∂AffineGrassmannian.measure n _ (interDimFin_le n k (Fin.tail ps) hpt) := fun E₀ ↦ by
        change lintegralAffineTuple n k (Fin.tail ps) hpt
            (fun Es ↦ f (AffineGrassmannian.interAffine _ E₀
              (multiInterAffine k (Fin.tail ps) hpt Es))) = _
        exact lintegralAffineTuple_multiInterAffine hn k (Fin.tail ps) hpt
          hs.1 (hf.comp (hmi.comp (measurable_const.prodMk measurable_id)))
      simp_rw [hin]
      have hm_E₀ : Measurable fun E₀ ↦ ∫⁻ R,
          f (AffineGrassmannian.interAffine (interDimFin_le n (k + 1) ps hp) E₀ R)
          ∂AffineGrassmannian.measure n _ (interDimFin_le n k (Fin.tail ps) hpt) :=
        (hf.comp hmi).lintegral_prod_right'
      have hbin : (∫⁻ E₀, ∫⁻ R,
            f (AffineGrassmannian.interAffine (interDimFin_le n (k + 1) ps hp) E₀ R)
            ∂AffineGrassmannian.measure n _ (interDimFin_le n k (Fin.tail ps) hpt)
            ∂AffineGrassmannian.measure n (ps 0) (hp 0)) =
          ENNReal.ofReal ((sphereArea (n + 1) * sphereArea (interDimFin n (k + 1) ps + 1)) /
              (sphereArea (ps 0 + 1) * sphereArea (interDimFin n k (Fin.tail ps) + 1))) *
            ∫⁻ E : AffineGrassmannian n (interDimFin n (k + 1) ps), f E
              ∂AffineGrassmannian.measure n (interDimFin n (k + 1) ps)
                (interDimFin_le n (k + 1) ps hp) :=
        AffineGrassmannian.lintegral_binary_interAffine hn (hp 0)
          (interDimFin_le n k (Fin.tail ps) hpt) hs.2 hf
      rw [lintegral_const_mul _ hm_E₀, hbin, ← mul_assoc, ← ENNReal.ofReal_mul hc_nn]
      congr 2; dsimp only [c_t, Fin.tail]
      rw [Fin.prod_univ_succ (fun i ↦ sphereArea (ps i + 1)), pow_succ (sphereArea (n + 1)) (k + 1)]
      field_simp [sphereArea_ne_zero (Nat.succ_pos (interDimFin n k (Fin.tail ps))),
        sphereArea_ne_zero (Nat.succ_pos n), sphereArea_ne_zero (Nat.succ_pos (ps 0)),
        (Finset.prod_pos fun _ _ ↦ sphereArea_pos (Nat.succ_pos _)).ne']

/-- **Corollary 4.4 (`EmilMarkusChristoph.tex:487–504, 1286–1334`, corrected constant)**:
multiple-intersection Blaschke–Petkantschin formula with affine denominator
$\omega_{p_1+1}\cdots\omega_{p_m+1}$. -/
theorem corollary_multipleIntersections_lintegral {ℓ m n q γ : ℕ}
    (hq1 : 1 ≤ q) (hqn : q < n) (hγq : γ < q)
    (qs : Fin (ℓ + 1) → ℕ) (hqs_le : ∀ i, qs i ≤ n)
    (hqs_sum_ge : ℓ * n ≤ ∑ i, qs i) (hq_eq : ∑ i, qs i - ℓ * n = q)
    (ps : Fin (m + 1) → ℕ) (hps_le : ∀ i, ps i ≤ n)
    (hps_sum_ge : m * n ≤ ∑ i, ps i) (hp_eq : ∑ i, ps i - m * n = n - q + γ)
    {H : AffineGrassmannian n (n - q + γ) → ℝ≥0∞} {H_I : ℝ → ℝ≥0∞} (hH_meas : Measurable H_I)
    (hH_eq : ∀ E : AffineGrassmannian n (n - q + γ),
      H E = H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _)))
    {f : AffineGrassmannian n γ → ℝ≥0∞} (hf : Measurable f) :
    have hdim_q : interDimFin n ℓ qs = q :=
      (interDimFin_eq n ℓ qs hqs_le hqs_sum_ge).trans hq_eq
    have hdim_p : interDimFin n m ps = n - q + γ :=
      (interDimFin_eq n m ps hps_le hps_sum_ge).trans hp_eq
    lintegralGrassmannianTuple n ℓ qs hqs_le (fun Ls ↦
      lintegralAffineTuple n m ps hps_le (fun Es ↦
        let E_inter := castAffine hdim_p (multiInterAffine m ps hps_le Es)
        let L_inter := castGrassmannian hdim_q (multiInterGrassmannian ℓ qs hqs_le Ls)
        f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E_inter L_inter) * H E_inter)) =
    ENNReal.ofReal (bpConst n q γ *
        ((sphereArea (n - q + γ + 1) * sphereArea (n + 1) ^ (m + 1)) /
          (sphereArea (n + 1) * ∏ i : Fin (m + 1), sphereArea (ps i + 1)))) *
      ∫⁻ E : AffineGrassmannian n γ, f E * ENNReal.ofReal
          (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^ (-((n - q : ℕ) : ℝ))) *
          jhWeightENNReal n q H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
        ∂AffineGrassmannian.measure n γ (by omega) := by
  intro hq hp
  have hn2 : 2 ≤ n := by omega
  have hγn : γ ≤ n := by omega
  have hpn : n - q + γ ≤ n := by omega
  have hsum : (n - q + γ) + q = n + γ := by omega
  have hm_cA : Measurable (castAffine (n := n) hp) := by
    have : ∀ {a b} (h : a = b), Measurable (castAffine (n := n) h) := by
      rintro _ _ rfl; exact measurable_id
    exact this hp
  have hm_cG : Measurable (castGrassmannian (n := n) hq) := by
    have : ∀ {a b} (h : a = b), Measurable (castGrassmannian (n := n) h) := by
      rintro _ _ rfl; exact measurable_id
    exact this hq
  have hH_m : Measurable H := by
    rw [show H = fun E : AffineGrassmannian n (n - q + γ) ↦ H_I (dist0 n (E : Set _)) from
      funext hH_eq]
    exact hH_meas.comp (AffineGrassmannian.continuous_infDist_zero n (n - q + γ)).measurable
  let c_aff : ℝ := (sphereArea (interDimFin n m ps + 1) * sphereArea (n + 1) ^ (m + 1)) /
    (sphereArea (n + 1) * ∏ i : Fin (m + 1), sphereArea (ps i + 1))
  have hc_nn : 0 ≤ c_aff := div_nonneg
    (mul_nonneg (sphereArea_nonneg _) (pow_nonneg (sphereArea_nonneg _) _))
    (mul_nonneg (sphereArea_nonneg _) (Finset.prod_nonneg fun _ _ ↦ sphereArea_nonneg _))
  have hinner : ∀ Ls, lintegralAffineTuple n m ps hps_le (fun Es ↦
      f (AffineGrassmannian.interLinear hγn (castAffine hp (multiInterAffine m ps hps_le Es))
        (castGrassmannian hq (multiInterGrassmannian ℓ qs hqs_le Ls))) *
        H (castAffine hp (multiInterAffine m ps hps_le Es))) =
      ENNReal.ofReal c_aff * ∫⁻ E, f (AffineGrassmannian.interLinear hγn (castAffine hp E)
        (castGrassmannian hq (multiInterGrassmannian ℓ qs hqs_le Ls))) * H (castAffine hp E)
        ∂AffineGrassmannian.measure n _ (interDimFin_le n m ps hps_le) := fun Ls ↦
    lintegralAffineTuple_multiInterAffine (by omega) m ps hps_le hps_sum_ge
      ((hf.comp ((AffineGrassmannian.measurable_interLinear hγn hsum).comp
        (hm_cA.prodMk measurable_const))).mul (hH_m.comp hm_cA))
  simp_rw [hinner]
  let gL : Grassmannian n (interDimFin n ℓ qs) → ℝ≥0∞ := fun L ↦ ∫⁻ E,
    f (AffineGrassmannian.interLinear hγn (castAffine hp E)
      (castGrassmannian hq L)) * H (castAffine hp E)
    ∂AffineGrassmannian.measure n _ (interDimFin_le n m ps hps_le)
  have hm_L : Measurable gL := ((hf.comp ((AffineGrassmannian.measurable_interLinear hγn hsum).comp
      ((hm_cA.comp measurable_snd).prodMk (hm_cG.comp measurable_fst)))).mul
    (hH_m.comp (hm_cA.comp measurable_snd))).lintegral_prod_right'
  have hG_red := lintegralGrassmannianTuple_multiInterGrassmannian hn2 ℓ qs hqs_le hqs_sum_ge
    (g := fun L ↦ ENNReal.ofReal c_aff * gL L) (measurable_const.mul hm_L)
  change lintegralGrassmannianTuple n ℓ qs hqs_le
      (fun Ls ↦ ENNReal.ofReal c_aff * gL (multiInterGrassmannian ℓ qs hqs_le Ls)) = _
  rw [hG_red, lintegral_const_mul _ hm_L]
  have htr : (∫⁻ L, gL L ∂Grassmannian.probMeasure n _ (interDimFin_le n ℓ qs hqs_le)) =
      ∫⁻ L : Grassmannian n q, ∫⁻ E : AffineGrassmannian n (n - q + γ),
        f (AffineGrassmannian.interLinear hγn E L) * H E
        ∂AffineGrassmannian.measure n (n - q + γ) hpn ∂Grassmannian.probMeasure n q hqn.le := by
    dsimp only [gL]
    have : ∀ q' p' (hq' : q' = q) (hp' : p' = n - q + γ) hq'n hp'n,
        (∫⁻ L : Grassmannian n q', ∫⁻ E : AffineGrassmannian n p',
          f (AffineGrassmannian.interLinear hγn (castAffine hp' E) (castGrassmannian hq' L)) *
            H (castAffine hp' E)
          ∂AffineGrassmannian.measure n p' hp'n ∂Grassmannian.probMeasure n q' hq'n) =
        ∫⁻ L : Grassmannian n q, ∫⁻ E : AffineGrassmannian n (n - q + γ),
          f (AffineGrassmannian.interLinear hγn E L) * H E
          ∂AffineGrassmannian.measure n (n - q + γ) hpn ∂Grassmannian.probMeasure n q hqn.le := by
      rintro _ _ rfl rfl _ _; rfl
    exact this _ _ hq hp (interDimFin_le n ℓ qs hqs_le) (interDimFin_le n m ps hps_le)
  rw [htr, theorem_general_lintegral hn2 hq1 hqn hγq hH_meas hH_eq hf,
    ← mul_assoc, ← ENNReal.ofReal_mul hc_nn, mul_comm c_aff]; congr 2; dsimp only [c_aff]; rw [hp]

/-- **Counterexample to the published constant in Corollary 4.4
(`EmilMarkusChristoph.tex:499, 1327, 1331`)**:
the published Corollary 4.4 with denominator $\omega_{p_1}\cdots\omega_{p_m}$ is false. -/
theorem not_published_corollary_multipleIntersections_const :
    ¬ ∀ (ℓ m n q γ : ℕ) (_hq1 : 1 ≤ q) (hqn : q < n) (_hγq : γ < q)
      (qs : Fin (ℓ + 1) → ℕ) (hqs_le : ∀ i, qs i ≤ n)
      (hqs_sum_ge : ℓ * n ≤ ∑ i, qs i) (hq_eq : ∑ i, qs i - ℓ * n = q)
      (ps : Fin (m + 1) → ℕ) (hps_le : ∀ i, ps i ≤ n)
      (hps_sum_ge : m * n ≤ ∑ i, ps i) (hp_eq : ∑ i, ps i - m * n = n - q + γ)
      (H : AffineGrassmannian n (n - q + γ) → ℝ≥0∞) (H_I : ℝ → ℝ≥0∞),
      Measurable H_I →
        (∀ E, H E = H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))) →
      ∀ (f : AffineGrassmannian n γ → ℝ≥0∞), Measurable f →
        lintegralGrassmannianTuple n ℓ qs hqs_le (fun Ls ↦
          lintegralAffineTuple n m ps hps_le (fun Es ↦
            let hdim_q : interDimFin n ℓ qs = q :=
              (interDimFin_eq n ℓ qs hqs_le hqs_sum_ge).trans hq_eq
            let hdim_p : interDimFin n m ps = n - q + γ :=
              (interDimFin_eq n m ps hps_le hps_sum_ge).trans hp_eq
            let E_inter := castAffine hdim_p (multiInterAffine m ps hps_le Es)
            let L_inter := castGrassmannian hdim_q (multiInterGrassmannian ℓ qs hqs_le Ls)
            f (AffineGrassmannian.interLinear (by omega : γ ≤ n) E_inter L_inter) * H E_inter)) =
        ENNReal.ofReal (bpConst n q γ *
            ((sphereArea (n - q + γ + 1) * sphereArea (n + 1) ^ (m + 1)) /
              (sphereArea (n + 1) * ∏ i : Fin (m + 1), sphereArea (ps i)))) *
          ∫⁻ E : AffineGrassmannian n γ, f E * ENNReal.ofReal
              (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _) ^ (-((n - q : ℕ) : ℝ))) *
              jhWeightENNReal n q H_I (Metric.infDist (0 : EuclideanSpace ℝ (Fin n)) (E : Set _))
            ∂AffineGrassmannian.measure n γ (by omega) := by
  intro hpub
  let qs : Fin 1 → ℕ := ![2]; let ps : Fin 1 → ℕ := ![2]
  have hle : ∀ i : Fin 1, qs i ≤ 3 := fun i ↦ by fin_cases i; norm_num [qs]
  let f : AffineGrassmannian 3 1 → ℝ≥0∞ := (AffineGrassmannian.ballHittingSet 3 1 1).indicator 1
  have hf : Measurable f := measurable_const.indicator
    (AffineGrassmannian.isClosed_ballHittingSet 3 1 zero_le_one).measurableSet
  have h_eq := hpub 0 0 3 2 1 (by omega) (by omega) (by omega) qs hle (by simp) (by simp [qs])
    ps hle (by simp) (by simp [ps]) 1 1 measurable_const (fun _ ↦ rfl) f hf
  rw [corollary_multipleIntersections_lintegral (ℓ := 0) (m := 0) (n := 3) (q := 2) (γ := 1)
    (by omega) (by omega) (by omega) qs hle (by simp) (by simp [qs]) ps hle (by simp) (by simp [ps])
    (H := 1) (H_I := 1) measurable_const (fun _ ↦ rfl) hf] at h_eq
  let cJ := sphereArea 4 / (sphereArea 3 * sphereArea 1)
  let g : ℝ → ℝ≥0∞ := fun r ↦
    (Set.Iic (1 : ℝ)).indicator 1 r * ENNReal.ofReal (r ^ (-((3 - 2 : ℕ) : ℝ))) * ENNReal.ofReal cJ
  let R := ∫⁻ E : AffineGrassmannian 3 1, f E *
    ENNReal.ofReal (dist0 3 (E : Set _) ^ (-((3 - 2 : ℕ) : ℝ))) *
    jhWeightENNReal 3 2 1 (dist0 3 (E : Set _)) ∂AffineGrassmannian.measure 3 1 (by omega)
  have hR_eval : R = ENNReal.ofReal (sphereArea 2 * cJ) := by
    have hg : Measurable g := ((measurable_const.indicator measurableSet_Iic).mul
      ((measurable_id.pow_const _).ennreal_ofReal)).mul measurable_const
    rw [show R = ∫⁻ E : AffineGrassmannian 3 1, g (dist0 3 (E : Set _))
        ∂AffineGrassmannian.measure 3 1 (by omega) from lintegral_congr fun E ↦ by
      rw [jhWeightENNReal_one (by omega : 2 < 3)]; dsimp only [f, g,
        cJ]; rw [ballHittingSet_ind_eq zero_le_one E],
      AffineGrassmannian.lintegral_infDist_zero_measure (by omega : 1 < 3) hg]
    have hcongr : ∀ r ∈ Set.Ioi (0 : ℝ), g r * ENNReal.ofReal (r ^ (3 - 1 - 1)) =
        (Set.Ioc (0 : ℝ) 1).indicator (fun _ ↦ ENNReal.ofReal cJ) r := fun r hr ↦ by
      by_cases hr1 : r ≤ 1 <;> dsimp only [g]
      · have hexp : r ^ (-((3 - 2 : ℕ) : ℝ)) * r ^ (3 - 1 - 1) = 1 := by
          rw [show (-((3 - 2 : ℕ) : ℝ)) = -1 by norm_num, show (3 - 1 - 1 : ℕ) = 1 by norm_num,
            pow_one, Real.rpow_neg_one, inv_mul_cancel₀ hr.ne']
        rw [Set.indicator_of_mem (show r ∈ Set.Iic 1 from hr1),
          Set.indicator_of_mem (⟨hr, hr1⟩ : r ∈ Set.Ioc 0 1), Pi.one_apply, one_mul,
          mul_right_comm, ← ENNReal.ofReal_mul (Real.rpow_nonneg hr.le _), hexp, ENNReal.ofReal_one,
            one_mul]
      · rw [Set.indicator_of_notMem (show r ∉ Set.Iic 1 from hr1),
          Set.indicator_of_notMem (fun h ↦ hr1 h.2 : r ∉ Set.Ioc 0 1), zero_mul, zero_mul, zero_mul]
    rw [setLIntegral_congr_fun measurableSet_Ioi hcongr, ← lintegral_indicator measurableSet_Ioi,
      Set.indicator_indicator, Set.inter_eq_right.mpr (fun _ (hx : _ ∈ Set.Ioc (0 : ℝ) 1) ↦ hx.1),
      lintegral_indicator measurableSet_Ioc, setLIntegral_const, Real.volume_Ioc, sub_zero,
      ENNReal.ofReal_one, mul_one, show (3 - 1 : ℕ) =
        2 by norm_num, ← ENNReal.ofReal_mul (sphereArea_nonneg 2)]
  have hcR : 0 < sphereArea 2 * cJ := mul_pos (sphereArea_pos (by norm_num))
    (div_pos (sphereArea_pos (by norm_num))
      (mul_pos (sphereArea_pos (by norm_num)) (sphereArea_pos (by norm_num))))
  change ENNReal.ofReal (bpConst 3 2 1 * ((sphereArea (3 - 2 + 1 + 1) * sphereArea (3 + 1) ^ (0 +
    1)) /
      (sphereArea (3 + 1) * ∏ i : Fin 1, sphereArea (ps i + 1)))) * R =
    ENNReal.ofReal (bpConst 3 2 1 * ((sphereArea (3 - 2 + 1 + 1) * sphereArea (3 + 1) ^ (0 + 1)) /
      (sphereArea (3 + 1) * ∏ i : Fin 1, sphereArea (ps i)))) * R at h_eq
  have h_fac := (ENNReal.mul_left_inj (by rw [hR_eval]; exact (ENNReal.ofReal_pos.mpr hcR).ne')
    (by rw [hR_eval]; exact ENNReal.ofReal_ne_top)).mp h_eq
  have hc1 : bpConst 3 2 1 * ((sphereArea (3 - 2 + 1 + 1) * sphereArea (3 + 1) ^ (0 + 1)) /
      (sphereArea (3 + 1) * ∏ i : Fin 1, sphereArea (ps i + 1))) = bpConst 3 2 1 := by
    rw [Fin.prod_univ_one]
    change bpConst 3 2 1 * ((sphereArea 3 * sphereArea 4 ^ 1) / (sphereArea 4 * sphereArea 3)) = _
    rw [pow_one, mul_comm (sphereArea 3), div_self
      (mul_ne_zero (sphereArea_ne_zero (by norm_num)) (sphereArea_ne_zero (by norm_num))), mul_one]
  have hc2 : bpConst 3 2 1 * ((sphereArea (3 - 2 + 1 + 1) * sphereArea (3 + 1) ^ (0 + 1)) /
      (sphereArea (3 + 1) * ∏ i : Fin 1, sphereArea (ps i))) = 2 * bpConst 3 2 1 := by
    rw [Fin.prod_univ_one]
    change bpConst 3 2 1 * ((sphereArea 3 * sphereArea 4 ^ 1) / (sphereArea 4 * sphereArea 2)) = _
    rw [pow_one, sphereArea_three, sphereArea_two, sphereArea_four]
    have hpi := Real.pi_pos.ne'; field_simp; ring
  rw [hc1, hc2] at h_fac
  have hbp := bpConst_pos (by norm_num : 2 < 3) (by norm_num : 1 < 2)
  nlinarith [(ENNReal.ofReal_eq_ofReal_iff hbp.le (mul_pos two_pos hbp).le).mp h_fac]

end CorollaryMultipleIntersections

end Papers.arxiv_2404_14253
