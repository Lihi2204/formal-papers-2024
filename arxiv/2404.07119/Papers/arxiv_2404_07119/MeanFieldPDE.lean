module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauricio J. del Razo, Margarita Kostré,
   "Open reaction-diffusion systems: bridging probabilistic theory and simulations across
   scales", arXiv:2404.07119 (v1), https://arxiv.org/abs/2404.07119, DOI:
   https://doi.org/10.1088/1751-8121/adc520. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Basic.Real.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2404_07119.MeanFieldDefs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-! # Mean-Field Reaction-Diffusion PDEs and Doi Pair-Correlation Identity

Formalizes the mean-field PDE derivations from Sections 4.1–4.2 (`sec:PDEdegreat`,
`subsec:mutannih`) and Appendix A (`sec:CDMEtoconc`) of del Razo and Kostré (`arXiv:2404.07119v1`)
under standard Lean axioms, building on `Papers.arxiv_2404_07119.MeanFieldDefs`:
1. Dominated time-differentiability hierarchy `HasTimeDerivHierarchy` and
   `hasDerivAt_meanConcentration_of_hasTimeDeriv`.
2. Appendix A.1–A.3 exact telescoping cancellations and PDE derivations for degradation, creation,
   and mutual annihilation (`degradCDME_implies_meanConcentration_pde`,
   `creatCDME_implies_meanConcentration_pde`, `mutAnnihCDME_implies_unclosed_pde`,
   `mutAnnihReaction_doi_eq_pairCorrelation`).
3. Joint non-vacuity witness via a homogeneous decaying Poisson Fock hierarchy on `[0, 1]`
   (`degradCDME_poissonDecay_pde`, `degradCDME_poissonDecay_unit_pde`).

## Source correspondence

`CDME_opensystems.tex`: `sec:PDEdegreat` (`eq:conc_alt`), `subsec:mutannih` (`eq:CDME_annihilation`,
`eq:RDMEpreDoi`, `eq:reacterm_mutannih_integral`, `eq:RDPDEmutannihcov`), and Appendix
`sec:CDMEtoconc` (`eq:CDME_degradation`, `eq:CDME_creation`, `eq:gain_mutannih`,
`eq:loss_mutannih`, `eq:term_second_order`). Source discrepancies: None.
-/

public section

namespace Papers.arxiv_2404_07119

open Filter MeasureTheory Set
open scoped Topology

section DegradationMeanFieldPDE

/-- Dominated time-differentiability hierarchy at `(t, y)` permitting exchange of `∂_t` with
`∑' n (n + 1) ∫`. -/
def HasTimeDerivHierarchy {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (ρ ρt : ℝ → ∀ n : ℕ, (Fin n → X) → ℝ) (t : ℝ) (y : X) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∃ b : (n : ℕ) → (Fin n → X) → ℝ,
    (∀ n : ℕ, ∀ s ∈ Metric.ball t δ,
      Integrable (fun x ↦ ρ s (n + 1) (Fin.insertNth 0 y x)) (Measure.pi fun _ ↦ μ)) ∧
    (∀ n : ℕ, Integrable (b n) (Measure.pi fun _ ↦ μ)) ∧
    Summable (fun n : ℕ ↦ (n + 1 : ℝ) * ∫ x : Fin n → X, b n x ∂(Measure.pi fun _ ↦ μ)) ∧
    Summable (fun n : ℕ ↦ (n + 1 : ℝ) *
      ∫ x : Fin n → X, ρ t (n + 1) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ)) ∧
    (∀ n : ℕ, ∀ᵐ x ∂(Measure.pi fun _ ↦ μ), ∀ s ∈ Metric.ball t δ,
      HasDerivAt (fun u ↦ ρ u (n + 1) (Fin.insertNth 0 y x))
        (ρt s (n + 1) (Fin.insertNth 0 y x)) s ∧ ‖ρt s (n + 1) (Fin.insertNth 0 y x)‖ ≤ b n x)

theorem hasTimeDerivHierarchy_iff {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (ρ ρt : ℝ → ∀ n : ℕ, (Fin n → X) → ℝ) (t : ℝ) (y : X) :
    HasTimeDerivHierarchy μ ρ ρt t y ↔ ∃ δ : ℝ, 0 < δ ∧ ∃ b : (n : ℕ) → (Fin n → X) → ℝ,
      (∀ n : ℕ, ∀ s ∈ Metric.ball t δ,
        Integrable (fun x ↦ ρ s (n + 1) (Fin.insertNth 0 y x)) (Measure.pi fun _ ↦ μ)) ∧
      (∀ n : ℕ, Integrable (b n) (Measure.pi fun _ ↦ μ)) ∧
      Summable (fun n : ℕ ↦ (n + 1 : ℝ) * ∫ x : Fin n → X, b n x ∂(Measure.pi fun _ ↦ μ)) ∧
      Summable (fun n : ℕ ↦ (n + 1 : ℝ) *
        ∫ x : Fin n → X, ρ t (n + 1) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ)) ∧
      (∀ n : ℕ, ∀ᵐ x ∂(Measure.pi fun _ ↦ μ), ∀ s ∈ Metric.ball t δ,
        HasDerivAt (fun u ↦ ρ u (n + 1) (Fin.insertNth 0 y x))
          (ρt s (n + 1) (Fin.insertNth 0 y x)) s ∧
        ‖ρt s (n + 1) (Fin.insertNth 0 y x)‖ ≤ b n x) := by rfl

/-- Time derivative of `meanConcentration` under `HasTimeDerivHierarchy`. -/
theorem hasDerivAt_meanConcentration_of_hasTimeDeriv {X : Type*} [MeasurableSpace X] (μ : Measure X)
    {ρ ρt : ℝ → ∀ n : ℕ, (Fin n → X) → ℝ} {t : ℝ} {y : X}
    (ht : HasTimeDerivHierarchy μ ρ ρt t y) :
    HasDerivAt (fun s ↦ meanConcentration μ (ρ s) y)
      (∑' n : ℕ, (n + 1 : ℝ) *
        ∫ x : Fin n → X, ρt t (n + 1) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ)) t := by
  obtain ⟨δ, hδ, b, hρ_int, hb_int, hb_sum, hρ0_sum, hd⟩ := ht
  simpa only [meanConcentration_apply] using (hasDerivAt_tsum_pi_integral μ Metric.isOpen_ball
    (convex_ball t δ).isPreconnected (Metric.mem_ball_self hδ)
    (F := fun s n x ↦ ρ s (n + 1) (Fin.insertNth 0 y x))
    (F' := fun s n x ↦ ρt s (n + 1) (Fin.insertNth 0 y x)) (b := b)
    hρ_int hb_int hb_sum hρ0_sum hd).2 t (Metric.mem_ball_self hδ)

private lemma ae_insertNth_mem_Icc {m n : ℕ} {a b : Fin (m + 1) → ℝ} {y : Fin (m + 1) → ℝ}
    (hy : y ∈ Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) :
    ∀ᵐ x : Fin n → (Fin (m + 1) → ℝ) ∂(Measure.pi fun _ ↦ volume.restrict (Set.Icc a b)),
      ∀ i : Fin (n + 1),
        Fin.insertNth (α := fun _ ↦ Fin (m + 1) → ℝ) 0 y x i ∈ Set.Icc a b := by
  filter_upwards [ae_pi_mem_Icc a b n] with x hx i
  cases i using Fin.cases with
  | zero => exact ⟨fun j ↦ (hy j trivial).1.le, fun j ↦ (hy j trivial).2.le⟩
  | succ l => simpa using hx l

private lemma meanConcentration_pde_of_reaction {m : ℕ} {a b : Fin (m + 1) → ℝ} (hle : a ≤ b)
    (D : ℝ) {ρ ρt : ℝ → ∀ n : ℕ, (Fin n → (Fin (m + 1) → ℝ)) → ℝ} {t : ℝ}
    {y : Fin (m + 1) → ℝ} (hy : y ∈ Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i))
    (hreg : HasBoxDiffusionRegularity a b (ρ t))
    (ht : HasTimeDerivHierarchy (volume.restrict (Set.Icc a b)) ρ ρt t y)
    {reac : ∀ n : ℕ, (Fin (n + 1) → (Fin (m + 1) → ℝ)) → ℝ} {rhs : ℝ}
    (hreac_int : ∀ n : ℕ, Integrable (fun x : Fin n → (Fin (m + 1) → ℝ) ↦
      reac n (Fin.insertNth 0 y x)) (Measure.pi fun _ ↦ volume.restrict (Set.Icc a b)))
    (hreac_sum : Summable fun n : ℕ ↦ (n + 1 : ℝ) * ∫ x : Fin n → (Fin (m + 1) → ℝ),
      reac n (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ volume.restrict (Set.Icc a b)))
    (hreac_eq : (∑' n : ℕ, (n + 1 : ℝ) * ∫ x : Fin n → (Fin (m + 1) → ℝ),
      reac n (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ volume.restrict (Set.Icc a b))) = rhs)
    (hcdme : ∀ (n : ℕ) (z : Fin (n + 1) → (Fin (m + 1) → ℝ)), (∀ i, z i ∈ Set.Icc a b) →
      ρt t (n + 1) z = (∑ i : Fin (n + 1), D * coordLaplacianAt (ρ t (n + 1)) i z) + reac n z) :
    HasDerivAt (fun s ↦ meanConcentration (volume.restrict (Set.Icc a b)) (ρ s) y)
      (D * coordLaplacian (meanConcentration (volume.restrict (Set.Icc a b)) (ρ t)) y + rhs) t := by
  let μ := (volume : Measure (Fin (m + 1) → ℝ)).restrict (Set.Icc a b)
  have hdt := hasDerivAt_meanConcentration_of_hasTimeDeriv μ ht
  obtain ⟨hdiff_int, hdiff_sum, hdiff_eq⟩ := diffusion_coord_reduction hle hreg D hy
  have hterm (n : ℕ) : (n + 1 : ℝ) * ∫ x : Fin n → (Fin (m + 1) → ℝ),
      ρt t (n + 1) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ) =
      (n + 1 : ℝ) * ∫ x, (∑ i : Fin (n + 1),
        D * coordLaplacianAt (ρ t (n + 1)) i (Fin.insertNth 0 y x)) ∂(Measure.pi fun _ ↦ μ) +
      (n + 1 : ℝ) * ∫ x, reac n (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ) := by
    have hae : (fun x : Fin n → (Fin (m + 1) → ℝ) ↦ ρt t (n + 1) (Fin.insertNth 0 y x)) =ᵐ[
        Measure.pi fun _ ↦ μ] fun x ↦ (∑ i : Fin (n + 1),
          D * coordLaplacianAt (ρ t (n + 1)) i (Fin.insertNth 0 y x)) +
          reac n (Fin.insertNth 0 y x) :=
      (ae_insertNth_mem_Icc hy).mono fun x hx ↦ hcdme n (Fin.insertNth 0 y x) hx
    rw [integral_congr_ae hae, integral_add (hdiff_int n) (hreac_int n), mul_add]
  have hrhs : (∑' n : ℕ, (n + 1 : ℝ) * ∫ x : Fin n → (Fin (m + 1) → ℝ),
      ρt t (n + 1) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ)) =
      D * coordLaplacian (meanConcentration μ (ρ t)) y + rhs := by
    simp_rw [hterm]; rw [Summable.tsum_add hdiff_sum hreac_sum, hdiff_eq, hreac_eq]
  rwa [hrhs] at hdt

section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (lamD : X → ℝ)
  {ρ : ∀ n : ℕ, (Fin n → X) → ℝ} (hsym : ∀ n : ℕ, IsSymmetricDensity (ρ n)) (y : X)
  (hρ_int : ∀ n : ℕ, Integrable (fun x : Fin n → X ↦ ρ (n + 1) (Fin.insertNth 0 y x))
    (Measure.pi fun _ ↦ μ))
  (hlam_int : ∀ n : ℕ, Integrable (fun x : Fin (n + 1) → X ↦
    lamD (x 0) * ρ (n + 2) (Fin.insertNth 0 y x)) (Measure.pi fun _ ↦ μ))
  (hsum_ρ : Summable fun n : ℕ ↦ (n + 1 : ℝ) *
    ∫ x : Fin n → X, ρ (n + 1) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ))
  (hsum_lam : Summable fun n : ℕ ↦ (n + 1 : ℝ) * (n + 2 : ℝ) *
    ∫ x : Fin (n + 1) → X, lamD (x 0) * ρ (n + 2) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ))
include hsym hρ_int hlam_int hsum_ρ hsum_lam

private lemma degrad_series_aux :
    (∀ n : ℕ, Integrable (fun x : Fin n → X ↦ degradGain μ lamD (ρ (n + 2)) (Fin.insertNth 0 y x) -
      degradLoss lamD (ρ (n + 1)) (Fin.insertNth 0 y x)) (Measure.pi fun _ ↦ μ)) ∧
    Summable (fun n : ℕ ↦ (n + 1 : ℝ) * ∫ x : Fin n → X,
      (degradGain μ lamD (ρ (n + 2)) (Fin.insertNth 0 y x) -
        degradLoss lamD (ρ (n + 1)) (Fin.insertNth 0 y x)) ∂(Measure.pi fun _ ↦ μ)) ∧
    (∑' n : ℕ, (n + 1 : ℝ) * ∫ x : Fin n → X,
      (degradGain μ lamD (ρ (n + 2)) (Fin.insertNth 0 y x) -
        degradLoss lamD (ρ (n + 1)) (Fin.insertNth 0 y x)) ∂(Measure.pi fun _ ↦ μ)) =
      -lamD y * meanConcentration μ ρ y := by
  let A : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0
    | m + 1 => (m + 1 : ℝ) * (m + 2 : ℝ) *
      ∫ w : Fin (m + 1) → X, lamD (w 0) * ρ (m + 2) (Fin.insertNth 0 y w) ∂(Measure.pi fun _ ↦ μ)
  let B : ℕ → ℝ := fun n ↦ (n + 1 : ℝ) * (lamD y *
    ∫ x : Fin n → X, ρ (n + 1) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ))
  have hswap (n : ℕ) (z : X) (x : Fin n → X) :
      ρ (n + 2) (Fin.insertNth 0 z (Fin.insertNth 0 y x)) =
        ρ (n + 2) (Fin.insertNth 0 y (Fin.insertNth 0 z x)) := by
    rw [← isSymmetricDensity_swap (hsym (n + 2)) 0 1 (Fin.insertNth 0 z (Fin.insertNth 0 y x))]
    congr 1; ext idx
    cases idx using Fin.cases with
    | zero => simp
    | succ l => cases l using Fin.cases with
      | zero => simp
      | succ r =>
        have h0 : r.succ.succ ≠ 0 := Fin.succ_ne_zero _
        have h1 : r.succ.succ ≠ 1 := (Fin.succ_injective _).ne (Fin.succ_ne_zero _)
        simp [Equiv.swap_apply_of_ne_of_ne, h0, h1]
  have hgain_rw (n : ℕ) (x : Fin n → X) :
      degradGain μ lamD (ρ (n + 2)) (Fin.insertNth 0 y x) = (n + 2 : ℝ) *
        ∫ z : X, lamD z * ρ (n + 2) (Fin.insertNth 0 y (Fin.insertNth 0 z x)) ∂μ := by
    simp_rw [degradGain_eq_insertNth_zero μ lamD (hsym (n + 2)), hswap]; push_cast; ring
  have hloss_rw (n : ℕ) : (fun x : Fin n → X ↦
      degradLoss lamD (ρ (n + 1)) (Fin.insertNth 0 y x)) = fun x ↦
      lamD y * ρ (n + 1) (Fin.insertNth 0 y x) +
        ∑ j : Fin n, lamD (x j) * ρ (n + 1) (Fin.insertNth 0 y x) := by
    ext x; simp only [degradLoss_apply, Fin.sum_univ_succ, Fin.insertNth_zero', Fin.cons_zero,
      Fin.cons_succ, add_mul, Finset.sum_mul]
  have htail_int : ∀ (n : ℕ) (j : Fin n), Integrable (fun x : Fin n → X ↦
      lamD (x j) * ρ (n + 1) (Fin.insertNth 0 y x)) (Measure.pi fun _ ↦ μ)
    | 0, j => j.elim0
    | k + 1, j => integrable_pi_mul_of_zero μ (isSymmetricDensity_insertNth (hsym _) 0 y)
        (hlam_int k) j
  have hgain_int (n : ℕ) : Integrable (fun x : Fin n → X ↦
      degradGain μ lamD (ρ (n + 2)) (Fin.insertNth 0 y x)) (Measure.pi fun _ ↦ μ) := by
    simp_rw [hgain_rw]
    exact (integrable_pi_finSuccAbove μ 0 (hlam_int n)).integral_prod_right.const_mul _
  have hloss_int (n : ℕ) : Integrable (fun x : Fin n → X ↦
      degradLoss lamD (ρ (n + 1)) (Fin.insertNth 0 y x)) (Measure.pi fun _ ↦ μ) := by
    rw [hloss_rw]
    exact ((hρ_int n).const_mul _).add (integrable_finsetSum _ fun j _ ↦ htail_int n j)
  have hterm (n : ℕ) : (n + 1 : ℝ) * ∫ x : Fin n → X,
      (degradGain μ lamD (ρ (n + 2)) (Fin.insertNth 0 y x) -
        degradLoss lamD (ρ (n + 1)) (Fin.insertNth 0 y x)) ∂(Measure.pi fun _ ↦ μ) =
      (A (n + 1) - A n) - B n := by
    have hgain_eq : (n + 1 : ℝ) * ∫ x : Fin n → X,
        degradGain μ lamD (ρ (n + 2)) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ) =
        A (n + 1) := by
      simp_rw [hgain_rw, integral_const_mul]
      have hfub := integral_pi_finSuccAbove_swap μ 0 (hlam_int n)
      simp only [Fin.insertNth_apply_same] at hfub; rw [← hfub]; dsimp only [A]; ring
    have hloss_eq : (n + 1 : ℝ) * ∫ x : Fin n → X,
        degradLoss lamD (ρ (n + 1)) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ) = B n + A n := by
      rw [hloss_rw, integral_add ((hρ_int n).const_mul _)
        (integrable_finsetSum _ fun j _ ↦ htail_int n j), integral_const_mul, mul_add]
      congr 1; cases n with
      | zero => simp [A]
      | succ k =>
        rw [integral_finsetSum _ fun j _ ↦ htail_int (k + 1) j]
        simp_rw [integral_pi_mul_eq_zero μ (isSymmetricDensity_insertNth (hsym (k + 2)) 0 y),
          Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, A]; push_cast; ring
    rw [integral_sub (hgain_int n) (hloss_int n), mul_sub, hgain_eq, hloss_eq]; ring
  have hA : Summable A := (summable_nat_add_iff 1).mp hsum_lam
  have hA1 : Summable (fun n : ℕ ↦ A (n + 1)) := (summable_nat_add_iff 1).mpr hA
  have hBeq : B = fun n : ℕ ↦ lamD y * ((n + 1 : ℝ) *
      ∫ x : Fin n → X, ρ (n + 1) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ)) :=
    funext fun n ↦ by dsimp [B]; ring
  have hB : Summable B := hBeq ▸ hsum_ρ.mul_left (lamD y)
  simp_rw [hterm]
  refine ⟨fun n ↦ (hgain_int n).sub (hloss_int n), (hA1.sub hA).sub hB, ?_⟩
  rw [Summable.tsum_sub (hA1.sub hA) hB, Summable.tsum_sub hA1 hA, hA.tsum_eq_zero_add,
    show (∑' n : ℕ, B n) = lamD y * meanConcentration μ ρ y by
      rw [hBeq, tsum_mul_left, ← meanConcentration_apply]]
  simp [A]

/-- Summability of the degradation reaction sum (`sec:CDMEtoconc`). -/
theorem degradReactionSum_summable : Summable fun n : ℕ ↦ (n + 1 : ℝ) * ∫ x : Fin n → X,
    (degradGain μ lamD (ρ (n + 2)) (Fin.insertNth 0 y x) -
      degradLoss lamD (ρ (n + 1)) (Fin.insertNth 0 y x)) ∂(Measure.pi fun _ ↦ μ) :=
  (degrad_series_aux μ lamD hsym y hρ_int hlam_int hsum_ρ hsum_lam).2.1

/-- Exact Appendix A.1 degradation reaction telescoping identity:
`∑' n, (n + 1) ∫ (degradGain - degradLoss) = - λ_d(y) c(y)` (`sec:CDMEtoconc`). -/
theorem degradReactionSum_eq : (∑' n : ℕ, (n + 1 : ℝ) * ∫ x : Fin n → X,
    (degradGain μ lamD (ρ (n + 2)) (Fin.insertNth 0 y x) -
      degradLoss lamD (ρ (n + 1)) (Fin.insertNth 0 y x)) ∂(Measure.pi fun _ ↦ μ)) =
    -lamD y * meanConcentration μ ρ y :=
  (degrad_series_aux μ lamD hsym y hρ_int hlam_int hsum_ρ hsum_lam).2.2
end

/-- Appendix A.1 full PDE theorem (`eq:CDME_degradation`): if `ρ` solves the degradation CDME on
`[a, b]` with zero-flux Neumann BC and dominated regularity, then `meanConcentration` satisfies
`∂_t c(y, t) = D Δ c(y, t) - λ_d(y) c(y, t)`. -/
theorem degradCDME_implies_meanConcentration_pde {m : ℕ} {a b : Fin (m + 1) → ℝ} (hle : a ≤ b)
    (D : ℝ) (lamD : (Fin (m + 1) → ℝ) → ℝ)
    {ρ ρt : ℝ → ∀ n : ℕ, (Fin n → (Fin (m + 1) → ℝ)) → ℝ} {t : ℝ} {y : Fin (m + 1) → ℝ}
    (hy : y ∈ Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i))
    (hsym : ∀ n : ℕ, IsSymmetricDensity (ρ t n)) (hreg : HasBoxDiffusionRegularity a b (ρ t))
    (ht : HasTimeDerivHierarchy (volume.restrict (Set.Icc a b)) ρ ρt t y)
    (hlam_int : ∀ n : ℕ, Integrable (fun x : Fin (n + 1) → (Fin (m + 1) → ℝ) ↦
      lamD (x 0) * ρ t (n + 2) (Fin.insertNth 0 y x))
      (Measure.pi fun _ ↦ volume.restrict (Set.Icc a b)))
    (hsum_lam : Summable fun n : ℕ ↦ (n + 1 : ℝ) * (n + 2 : ℝ) *
      ∫ x : Fin (n + 1) → (Fin (m + 1) → ℝ), lamD (x 0) * ρ t (n + 2) (Fin.insertNth 0 y x)
        ∂(Measure.pi fun _ ↦ volume.restrict (Set.Icc a b)))
    (hcdme : ∀ (n : ℕ) (z : Fin (n + 1) → (Fin (m + 1) → ℝ)), (∀ i, z i ∈ Set.Icc a b) →
      ρt t (n + 1) z = (∑ i : Fin (n + 1), D * coordLaplacianAt (ρ t (n + 1)) i z) +
        (degradGain (volume.restrict (Set.Icc a b)) lamD (ρ t (n + 2)) z -
          degradLoss lamD (ρ t (n + 1)) z)) :
    HasDerivAt (fun s ↦ meanConcentration (volume.restrict (Set.Icc a b)) (ρ s) y)
      (D * coordLaplacian (meanConcentration (volume.restrict (Set.Icc a b)) (ρ t)) y -
        lamD y * meanConcentration (volume.restrict (Set.Icc a b)) (ρ t) y) t := by
  let μ := (volume : Measure (Fin (m + 1) → ℝ)).restrict (Set.Icc a b)
  have hreg' := (hasBoxDiffusionRegularity_iff a b (ρ t)).mp hreg
  obtain ⟨hri, hrs, hre⟩ := degrad_series_aux μ lamD hsym y (hreg'.1 y hy) hlam_int
    (hreg'.2.1 y hy) hsum_lam
  simpa only [sub_eq_add_neg, neg_mul] using
    meanConcentration_pde_of_reaction hle D hy hreg ht hri hrs hre hcdme

end DegradationMeanFieldPDE

section CreationMeanFieldPDE

section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (lamC : X → ℝ)
  {ρ : ∀ n : ℕ, (Fin n → X) → ℝ} (hρ : IsFockProbabilityHierarchy μ ρ)
  (hlam : Integrable lamC μ) (y : X)
  (hρ_y_int : ∀ n : ℕ, Integrable (fun x : Fin n → X ↦ ρ (n + 1) (Fin.insertNth 0 y x))
    (Measure.pi fun _ ↦ μ))
  (hsum_ρ : Summable fun n : ℕ ↦ (n + 1 : ℝ) *
    ∫ x : Fin n → X, ρ (n + 1) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ))
include hρ hlam hρ_y_int hsum_ρ

private lemma creat_series_aux :
    (∀ n : ℕ, Integrable (fun x : Fin n → X ↦
      creatGain lamC (ρ n) (Fin.insertNth 0 y x) -
        creatLoss μ lamC (ρ (n + 1)) (Fin.insertNth 0 y x)) (Measure.pi fun _ ↦ μ)) ∧
    Summable (fun n : ℕ ↦ (n + 1 : ℝ) * ∫ x : Fin n → X,
      (creatGain lamC (ρ n) (Fin.insertNth 0 y x) -
        creatLoss μ lamC (ρ (n + 1)) (Fin.insertNth 0 y x)) ∂(Measure.pi fun _ ↦ μ)) ∧
    (∑' n : ℕ, (n + 1 : ℝ) * ∫ x : Fin n → X,
      (creatGain lamC (ρ n) (Fin.insertNth 0 y x) -
        creatLoss μ lamC (ρ (n + 1)) (Fin.insertNth 0 y x)) ∂(Measure.pi fun _ ↦ μ)) = lamC y := by
  let A : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0
    | m + 1 => (m + 1 : ℝ) * (∫ z : X, lamC z ∂μ) *
      ∫ x : Fin m → X, ρ (m + 1) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ)
  let B : ℕ → ℝ := fun n ↦ lamC y * ∫ x : Fin n → X, ρ n x ∂(Measure.pi fun _ ↦ μ)
  have htail_int (m : ℕ) (j : Fin (m + 1)) : Integrable (fun x : Fin (m + 1) → X ↦
      ρ (m + 1) (Fin.insertNth 0 y (x ∘ j.succAbove)) * lamC (x j)) (Measure.pi fun _ ↦ μ) :=
    (integrable_pi_finSuccAbove_iff μ j _).2 <| by
      simp only [Fin.insertNth_apply_same, Fin.insertNth_comp_succAbove]
      exact (hlam.mul_prod (hρ_y_int m)).congr (.of_forall fun _ ↦ mul_comm _ _)
  have hgain_zero : (fun x : Fin 0 → X ↦ creatGain lamC (ρ 0) (Fin.insertNth 0 y x)) =
      fun x ↦ ρ 0 x * lamC y := by
    ext x; rw [creatGain_succ, Fin.sum_univ_one]; simp [Subsingleton.elim _ x]
  have hgain_succ (m : ℕ) : (fun x : Fin (m + 1) → X ↦
      creatGain lamC (ρ (m + 1)) (Fin.insertNth 0 y x)) = fun x ↦ ((m + 2 : ℝ)⁻¹) *
        (ρ (m + 1) x * lamC y + ∑ j : Fin (m + 1),
          ρ (m + 1) (Fin.insertNth 0 y (x ∘ j.succAbove)) * lamC (x j)) := by
    ext x; rw [creatGain_succ, Fin.sum_univ_succ]
    simp only [Fin.insertNth_apply_same, Fin.insertNth_zero', Fin.cons_succ, Fin.succAbove_zero]
    congr 1
    · push_cast; ring
    · rw [show (Fin.cons y x ∘ Fin.succ) = x from funext fun _ ↦ rfl]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show (Fin.cons y x ∘ (Fin.succ j).succAbove) = Fin.cons y (x ∘ j.succAbove)
        from funext fun idx ↦ by cases idx using Fin.cases <;> simp]
  have hgain_int : ∀ n : ℕ, Integrable (fun x : Fin n → X ↦
      creatGain lamC (ρ n) (Fin.insertNth 0 y x)) (Measure.pi fun _ ↦ μ)
    | 0 => by rw [hgain_zero]; exact (hρ.integrable 0).mul_const _
    | m + 1 => by
      rw [hgain_succ]
      exact (((hρ.integrable (m + 1)).mul_const _).add
        (integrable_finsetSum _ fun j _ ↦ htail_int m j)).const_mul _
  have hloss_int (n : ℕ) : Integrable (fun x : Fin n → X ↦
      creatLoss μ lamC (ρ (n + 1)) (Fin.insertNth 0 y x)) (Measure.pi fun _ ↦ μ) := by
    simp_rw [creatLoss_apply]; exact (hρ_y_int n).mul_const _
  have hterm (n : ℕ) : (n + 1 : ℝ) * ∫ x : Fin n → X,
      (creatGain lamC (ρ n) (Fin.insertNth 0 y x) -
        creatLoss μ lamC (ρ (n + 1)) (Fin.insertNth 0 y x)) ∂(Measure.pi fun _ ↦ μ) =
      B n + (A n - A (n + 1)) := by
    have hgain_eq : (n + 1 : ℝ) * ∫ x : Fin n → X,
        creatGain lamC (ρ n) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ) = B n + A n := by
      cases n with
      | zero => rw [hgain_zero, integral_mul_const]; simp [B, A, mul_comm]
      | succ m =>
        rw [hgain_succ]; simp_rw [integral_const_mul]
        rw [integral_add ((hρ.integrable (m + 1)).mul_const _)
          (integrable_finsetSum _ fun j _ ↦ htail_int m j), integral_mul_const]
        have heval (j : Fin (m + 1)) : (∫ x : Fin (m + 1) → X,
            ρ (m + 1) (Fin.insertNth 0 y (x ∘ j.succAbove)) * lamC (x j)
              ∂(Measure.pi fun _ ↦ μ)) = (∫ z : X, lamC z ∂μ) * ∫ x' : Fin m → X,
            ρ (m + 1) (Fin.insertNth 0 y x') ∂(Measure.pi fun _ ↦ μ) := by
          rw [integral_pi_finSuccAbove μ j (htail_int m j)]
          simp_rw [Fin.insertNth_comp_succAbove, Fin.insertNth_apply_same, mul_comm _ (lamC _),
            integral_const_mul, integral_mul_const]
        rw [integral_finsetSum _ fun j _ ↦ htail_int m j]
        simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, B, A]
        have hm2 : ((m + 2 : ℝ))⁻¹ * (m + 2 : ℝ) = 1 := inv_mul_cancel₀ (by positivity)
        push_cast; linear_combination
          (∫ x : Fin (m + 1) → X, ρ (m + 1) x ∂(Measure.pi fun _ ↦ μ)) * lamC y * hm2 +
          (m + 1 : ℝ) * (∫ z, lamC z ∂μ) *
            (∫ x' : Fin m → X, ρ (m + 1) (Fin.insertNth 0 y x') ∂(Measure.pi fun _ ↦ μ)) * hm2
    have hloss_eq : (n + 1 : ℝ) * ∫ x : Fin n → X,
        creatLoss μ lamC (ρ (n + 1)) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ) = A (n + 1) := by
      simp_rw [creatLoss_apply, integral_mul_const, A]; ring
    rw [integral_sub (hgain_int n) (hloss_int n), mul_sub, hgain_eq, hloss_eq]; ring
  have hA : Summable A := (summable_nat_add_iff 1).mp <| by
    dsimp only [A]
    rw [show (fun m : ℕ ↦ (m + 1 : ℝ) * (∫ z : X, lamC z ∂μ) * ∫ x : Fin m → X,
        ρ (m + 1) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ)) = fun m : ℕ ↦
        (∫ z : X, lamC z ∂μ) * ((m + 1 : ℝ) *
          ∫ x : Fin m → X, ρ (m + 1) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ))
      from funext fun m ↦ by ring]
    exact hsum_ρ.mul_left _
  have hA1 : Summable (fun n : ℕ ↦ A (n + 1)) := (summable_nat_add_iff 1).mpr hA
  have hB : Summable B := hρ.hasSum.summable.mul_left (lamC y)
  simp_rw [hterm]
  refine ⟨fun n ↦ (hgain_int n).sub (hloss_int n), hB.add (hA.sub hA1), ?_⟩
  rw [Summable.tsum_add hB (hA.sub hA1), Summable.tsum_sub hA hA1, hA.tsum_eq_zero_add,
    show (∑' n : ℕ, B n) = lamC y by simp only [B, tsum_mul_left, hρ.hasSum.tsum_eq, mul_one]]
  simp [A]

/-- Summability of the creation reaction sum (`sec:CDMEtoconc`). -/
theorem creatReactionSum_summable : Summable fun n : ℕ ↦ (n + 1 : ℝ) * ∫ x : Fin n → X,
    (creatGain lamC (ρ n) (Fin.insertNth 0 y x) -
      creatLoss μ lamC (ρ (n + 1)) (Fin.insertNth 0 y x)) ∂(Measure.pi fun _ ↦ μ) :=
  (creat_series_aux μ lamC hρ hlam y hρ_y_int hsum_ρ).2.1

/-- Exact Appendix A.2 creation reaction telescoping identity (`sec:CDMEtoconc`): using Fock
normalization `ρ₀ + ∑' n, ∫ ρ_{n+1} = 1`, `∑' n, (n + 1) ∫ (creatGain - creatLoss) = λ_c(y)`. -/
theorem creatReactionSum_eq : (∑' n : ℕ, (n + 1 : ℝ) * ∫ x : Fin n → X,
    (creatGain lamC (ρ n) (Fin.insertNth 0 y x) -
      creatLoss μ lamC (ρ (n + 1)) (Fin.insertNth 0 y x)) ∂(Measure.pi fun _ ↦ μ)) = lamC y :=
  (creat_series_aux μ lamC hρ hlam y hρ_y_int hsum_ρ).2.2
end

/-- Appendix A.2 full PDE theorem (`eq:CDME_creation`): if `ρ` is a Fock probability hierarchy
solving the creation CDME on `[a, b]` with zero-flux Neumann BC and dominated regularity, then
`meanConcentration` satisfies `∂_t c(y, t) = D Δ c(y, t) + λ_c(y)`. -/
theorem creatCDME_implies_meanConcentration_pde {m : ℕ} {a b : Fin (m + 1) → ℝ} (hle : a ≤ b)
    (D : ℝ) (lamC : (Fin (m + 1) → ℝ) → ℝ)
    {ρ ρt : ℝ → ∀ n : ℕ, (Fin n → (Fin (m + 1) → ℝ)) → ℝ} {t : ℝ} {y : Fin (m + 1) → ℝ}
    (hy : y ∈ Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i))
    (hρ : IsFockProbabilityHierarchy (volume.restrict (Set.Icc a b)) (ρ t))
    (hreg : HasBoxDiffusionRegularity a b (ρ t))
    (ht : HasTimeDerivHierarchy (volume.restrict (Set.Icc a b)) ρ ρt t y)
    (hlam : Integrable lamC (volume.restrict (Set.Icc a b)))
    (hcdme : ∀ (n : ℕ) (z : Fin (n + 1) → (Fin (m + 1) → ℝ)), (∀ i, z i ∈ Set.Icc a b) →
      ρt t (n + 1) z = (∑ i : Fin (n + 1), D * coordLaplacianAt (ρ t (n + 1)) i z) +
        (creatGain lamC (ρ t n) z -
          creatLoss (volume.restrict (Set.Icc a b)) lamC (ρ t (n + 1)) z)) :
    HasDerivAt (fun s ↦ meanConcentration (volume.restrict (Set.Icc a b)) (ρ s) y)
      (D * coordLaplacian (meanConcentration (volume.restrict (Set.Icc a b)) (ρ t)) y +
        lamC y) t := by
  let μ := (volume : Measure (Fin (m + 1) → ℝ)).restrict (Set.Icc a b)
  have hreg' := (hasBoxDiffusionRegularity_iff a b (ρ t)).mp hreg
  obtain ⟨hri, hrs, hre⟩ := creat_series_aux μ lamC hρ hlam y (hreg'.1 y hy) (hreg'.2.1 y hy)
  exact meanConcentration_pde_of_reaction hle D hy hreg ht hri hrs hre hcdme

end CreationMeanFieldPDE

section MutualAnnihilationAndDoi

private lemma sum_fin_lt_const : ∀ (n : ℕ) (c : ℝ),
    (∑ i : Fin (n + 2), ∑ j : Fin (n + 2), if i < j then c else 0) =
      ((n + 1 : ℝ) * (n + 2 : ℝ) / 2) * c
  | 0, c => by simp [Fin.sum_univ_two]
  | n + 1, c => by
    rw [Fin.sum_univ_succ]; simp [Fin.sum_univ_succ (n := n + 2), Fin.succ_pos,
      Fin.succ_lt_succ_iff, sum_fin_lt_const n c]; ring

section
variable {X : Type*} [MeasurableSpace X] (μ : Measure X) [SigmaFinite μ] (lamA : X → X → ℝ)
  {ρ : ∀ n : ℕ, (Fin n → X) → ℝ} (hsym : ∀ n : ℕ, IsSymmetricDensity (ρ n)) (y : X)
  (hpair_y : ∀ n : ℕ, Integrable (fun x : Fin (n + 1) → X ↦
    ρ (n + 2) (Fin.insertNth 0 y x) * lamA y (x 0)) (Measure.pi fun _ ↦ μ))
  (hpair_tail : ∀ n : ℕ, Integrable (fun w : Fin (n + 2) → X ↦
    lamA (w 0) (w 1) * ρ (n + 3) (Fin.insertNth 0 y w)) (Measure.pi fun _ ↦ μ))
  (hsum_y : Summable fun n : ℕ ↦ ((n + 2 : ℝ) * (n + 1 : ℝ)) *
    ∫ x : Fin (n + 1) → X, ρ (n + 2) (Fin.insertNth 0 y x) * lamA y (x 0)
      ∂(Measure.pi fun _ ↦ μ))
  (hsum_tail : Summable fun n : ℕ ↦ ((n + 1 : ℝ) * (n + 2 : ℝ) * (n + 3 : ℝ) / 2) *
    ∫ w : Fin (n + 2) → X, lamA (w 0) (w 1) * ρ (n + 3) (Fin.insertNth 0 y w)
      ∂(Measure.pi fun _ ↦ μ))
include hsym hpair_y hpair_tail hsum_y hsum_tail

private lemma mutAnnih_series_aux :
    (∀ n : ℕ, Integrable (fun x : Fin n → X ↦
      mutAnnihGain μ lamA (ρ (n + 3)) (Fin.insertNth 0 y x) -
        mutAnnihLoss lamA (ρ (n + 1)) (Fin.insertNth 0 y x)) (Measure.pi fun _ ↦ μ)) ∧
    Summable (fun n : ℕ ↦ (n + 1 : ℝ) * ∫ x : Fin n → X,
      (mutAnnihGain μ lamA (ρ (n + 3)) (Fin.insertNth 0 y x) -
        mutAnnihLoss lamA (ρ (n + 1)) (Fin.insertNth 0 y x)) ∂(Measure.pi fun _ ↦ μ)) ∧
    (∑' n : ℕ, (n + 1 : ℝ) * ∫ x : Fin n → X,
      (mutAnnihGain μ lamA (ρ (n + 3)) (Fin.insertNth 0 y x) -
        mutAnnihLoss lamA (ρ (n + 1)) (Fin.insertNth 0 y x)) ∂(Measure.pi fun _ ↦ μ)) =
      - ∑' n : ℕ, ((n + 2 : ℝ) * (n + 1 : ℝ)) * ∫ x : Fin (n + 1) → X,
        ρ (n + 2) (Fin.insertNth 0 y x) * lamA y (x 0) ∂(Measure.pi fun _ ↦ μ) := by
  let C : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0
    | 1 => 0
    | m + 2 => ((m + 1 : ℝ) * (m + 2 : ℝ) * (m + 3 : ℝ) / 2) *
      ∫ w : Fin (m + 2) → X, lamA (w 0) (w 1) * ρ (m + 3) (Fin.insertNth 0 y w)
        ∂(Measure.pi fun _ ↦ μ)
  let R : ℕ → ℝ := fun k ↦ match k with
    | 0 => 0
    | k + 1 => ((k + 2 : ℝ) * (k + 1 : ℝ)) *
      ∫ x : Fin (k + 1) → X, ρ (k + 2) (Fin.insertNth 0 y x) * lamA y (x 0) ∂(Measure.pi fun _ ↦ μ)
  have hperm_cycle (n : ℕ) (z₁ z₂ : X) (x : Fin n → X) :
      ρ (n + 3) (Fin.insertNth 0 z₁ (Fin.insertNth 0 z₂ (Fin.insertNth 0 y x))) =
        ρ (n + 3) (Fin.insertNth 0 y (Fin.insertNth 0 z₁ (Fin.insertNth 0 z₂ x))) := by
    let i0 : Fin (n + 3) := 0
    let i1 : Fin (n + 3) := Fin.succ 0
    let i2 : Fin (n + 3) := Fin.succ (Fin.succ 0)
    have h01 : i0 ≠ i1 := (Fin.succ_ne_zero _).symm
    have h02 : i0 ≠ i2 := (Fin.succ_ne_zero _).symm
    have h12 : i1 ≠ i2 := (Fin.succ_injective _).ne (Fin.succ_ne_zero _).symm
    rw [← isSymmetricDensity_swap (hsym (n + 3)) i1 i2,
      ← isSymmetricDensity_swap (hsym (n + 3)) i0 i1]
    congr 1; ext idx
    simp only [Fin.insertNth_zero', Function.comp_apply]
    cases idx using Fin.cases with
    | zero =>
      rw [show (0 : Fin (n + 3)) = i0 from rfl, Equiv.swap_apply_left, Equiv.swap_apply_left]
      rfl
    | succ l => cases l using Fin.cases with
      | zero =>
        rw [show (Fin.succ (0 : Fin (n + 2))) = i1 from rfl, Equiv.swap_apply_right,
          Equiv.swap_apply_of_ne_of_ne h01 h02]
        rfl
      | succ r => cases r using Fin.cases with
        | zero =>
          rw [show Fin.succ (Fin.succ (0 : Fin (n + 1))) = i2 from rfl,
            Equiv.swap_apply_of_ne_of_ne h02.symm h12.symm, Equiv.swap_apply_right]
          rfl
        | succ k =>
          have hk0 : k.succ.succ.succ ≠ i0 := Fin.succ_ne_zero _
          have hk1 : k.succ.succ.succ ≠ i1 := (Fin.succ_injective _).ne (Fin.succ_ne_zero _)
          have hk2 : k.succ.succ.succ ≠ i2 :=
            (Fin.succ_injective _).ne ((Fin.succ_injective _).ne (Fin.succ_ne_zero _))
          rw [Equiv.swap_apply_of_ne_of_ne hk0 hk1, Equiv.swap_apply_of_ne_of_ne hk1 hk2]
          simp
  have hgain_int (n : ℕ) : Integrable (fun x : Fin n → X ↦
      mutAnnihGain μ lamA (ρ (n + 3)) (Fin.insertNth 0 y x)) (Measure.pi fun _ ↦ μ) := by
    let F : (Fin (n + 2) → X) → ℝ := fun w ↦ lamA (w 0) (w 1) * ρ (n + 3) (Fin.insertNth 0 y w)
    have h1 := ((MeasurePreserving.id μ).prod (measurePreserving_piFinSuccAbove
      (fun _ : Fin (n + 1) ↦ μ) 0).symm).integrable_comp_of_integrable
        (integrable_pi_finSuccAbove μ 0 (hpair_tail n))
    have h2 : Integrable (fun p : (X × X) × (Fin n → X) ↦
        F (Fin.insertNth 0 p.1.1 (Fin.insertNth 0 p.1.2 p.2)))
        ((μ.prod μ).prod (Measure.pi fun _ ↦ μ)) :=
      ((measurePreserving_prodAssoc μ μ _).integrable_comp_of_integrable h1).congr
        (.of_forall fun ⟨⟨_, _⟩, _⟩ ↦ rfl)
    have h3 := h2.integral_prod_right.congr (h2.prod_left_ae.mono fun x hx ↦ integral_prod _ hx)
    simp_rw [mutAnnihGain_apply, hperm_cycle]; exact h3.const_mul _
  have hloss_y (k : ℕ) (j : Fin (k + 1)) : Integrable (fun x : Fin (k + 1) → X ↦
      ρ (k + 2) (Fin.insertNth 0 y x) * lamA y (x j)) (Measure.pi fun _ ↦ μ) := by
    simpa [mul_comm] using integrable_pi_mul_of_zero μ (isSymmetricDensity_insertNth (hsym _) 0 y)
      (by simpa [mul_comm] using hpair_y k) j
  have hloss_pair_if (m : ℕ) (i j : Fin (m + 2)) : Integrable (fun w : Fin (m + 2) → X ↦
      if i < j then lamA (w i) (w j) * ρ (m + 3) (Fin.insertNth 0 y w) else 0)
      (Measure.pi fun _ ↦ μ) := by
    by_cases hij : i < j
    · simpa [hij] using integrable_pi_pair_of_zero_one μ
        (isSymmetricDensity_insertNth (hsym _) 0 y) (hpair_tail m) hij.ne
    · simp [hij]
  have hloss_split (n : ℕ) : (fun x : Fin n → X ↦
      mutAnnihLoss lamA (ρ (n + 1)) (Fin.insertNth 0 y x)) = fun x ↦
      (∑ j : Fin n, ρ (n + 1) (Fin.insertNth 0 y x) * lamA y (x j)) +
        ∑ i : Fin n, ∑ j : Fin n,
          if i < j then lamA (x i) (x j) * ρ (n + 1) (Fin.insertNth 0 y x) else 0 := by
    ext x; simp only [mutAnnihLoss_apply, Fin.sum_univ_succ, Fin.insertNth_zero', Fin.cons_zero,
      Fin.cons_succ, Fin.succ_pos, ↓reduceIte, Fin.succ_lt_succ_iff, Fin.not_lt_zero,
      zero_add, Finset.mul_sum, mul_add]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    split_ifs <;> ring
  have hloss_int (n : ℕ) : Integrable (fun x : Fin n → X ↦
      mutAnnihLoss lamA (ρ (n + 1)) (Fin.insertNth 0 y x)) (Measure.pi fun _ ↦ μ) := by
    rw [hloss_split]; cases n with
    | zero => simp
    | succ k =>
      refine (integrable_finsetSum _ fun j _ ↦ hloss_y k j).add
        (integrable_finsetSum _ fun i _ ↦ integrable_finsetSum _ fun j _ ↦ ?_)
      cases k with
      | zero => rw [Fin.eq_zero i, Fin.eq_zero j]; simp
      | succ m => exact hloss_pair_if m i j
  have hterm (n : ℕ) : (n + 1 : ℝ) * ∫ x : Fin n → X,
      (mutAnnihGain μ lamA (ρ (n + 3)) (Fin.insertNth 0 y x) -
        mutAnnihLoss lamA (ρ (n + 1)) (Fin.insertNth 0 y x)) ∂(Measure.pi fun _ ↦ μ) =
      (C (n + 2) - C n) - R n := by
    have hgain_eq : (n + 1 : ℝ) * ∫ x : Fin n → X,
        mutAnnihGain μ lamA (ρ (n + 3)) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ) =
        C (n + 2) := by
      simp_rw [mutAnnihGain_apply, hperm_cycle, integral_const_mul]
      have h2 := (integral_pi_twoInsert μ (hpair_tail n)).symm
      dsimp only [C]
      simp only [Fin.insertNth_zero', Fin.cons_zero, Fin.cons_one] at h2 ⊢
      rw [h2]; push_cast; ring
    have hloss_eq : (n + 1 : ℝ) * ∫ x : Fin n → X,
        mutAnnihLoss lamA (ρ (n + 1)) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ) =
        R n + C n := by
      cases n with
      | zero => simp [R, C]
      | succ k =>
        rw [hloss_split]
        have hInt1 := integrable_finsetSum (Finset.univ : Finset (Fin (k + 1))) fun j _ ↦
          hloss_y k j
        have hInt2 : Integrable (fun x : Fin (k + 1) → X ↦ ∑ i : Fin (k + 1), ∑ j : Fin (k + 1),
            if i < j then lamA (x i) (x j) * ρ (k + 2) (Fin.insertNth 0 y x) else 0)
            (Measure.pi fun _ ↦ μ) := by
          cases k with
          | zero => simp
          | succ m =>
            exact integrable_finsetSum Finset.univ fun i _ ↦
              integrable_finsetSum Finset.univ fun j _ ↦ hloss_pair_if m i j
        rw [integral_add hInt1 hInt2, mul_add]; congr 1
        · rw [integral_finsetSum _ fun j _ ↦ hloss_y k j]
          have heval (j : Fin (k + 1)) : (∫ x : Fin (k + 1) → X,
              ρ (k + 2) (Fin.insertNth 0 y x) * lamA y (x j) ∂(Measure.pi fun _ ↦ μ)) =
              ∫ x : Fin (k + 1) → X, ρ (k + 2) (Fin.insertNth 0 y x) * lamA y (x 0)
                ∂(Measure.pi fun _ ↦ μ) := by
            simpa [mul_comm] using integral_pi_mul_eq_zero μ
              (isSymmetricDensity_insertNth (hsym (k + 2)) 0 y) (g := lamA y) j
          simp_rw [heval, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, R]
          push_cast; ring
        · cases k with
          | zero => simp [C]
          | succ m =>
            rw [integral_finsetSum Finset.univ fun i _ ↦
              integrable_finsetSum Finset.univ fun j _ ↦ hloss_pair_if m i j]
            have hinner (i : Fin (m + 2)) : (∫ w : Fin (m + 2) → X, ∑ j : Fin (m + 2),
                (if i < j then lamA (w i) (w j) * ρ (m + 3) (Fin.insertNth 0 y w) else 0)
                ∂(Measure.pi fun _ ↦ μ)) = ∑ j : Fin (m + 2), ∫ w : Fin (m + 2) → X,
                  (if i < j then lamA (w i) (w j) * ρ (m + 3) (Fin.insertNth 0 y w) else 0)
                  ∂(Measure.pi fun _ ↦ μ) :=
              integral_finsetSum Finset.univ fun j _ ↦ hloss_pair_if m i j
            have heval (i j : Fin (m + 2)) : (∫ w : Fin (m + 2) → X,
                (if i < j then lamA (w i) (w j) * ρ (m + 3) (Fin.insertNth 0 y w) else 0)
                ∂(Measure.pi fun _ ↦ μ)) = if i < j then ∫ w : Fin (m + 2) → X,
                  lamA (w 0) (w 1) * ρ (m + 3) (Fin.insertNth 0 y w) ∂(Measure.pi fun _ ↦ μ)
                else 0 := by
              by_cases hij : i < j
              · simpa [hij] using integral_pi_pair_eq_zero_one μ
                  (isSymmetricDensity_insertNth (hsym (m + 3)) 0 y) hij.ne
              · simp [hij]
            simp_rw [hinner, heval, sum_fin_lt_const, C]
            push_cast; ring
    rw [integral_sub (hgain_int n) (hloss_int n), mul_sub, hgain_eq, hloss_eq]; ring
  have hC : Summable C := (summable_nat_add_iff 2).mp hsum_tail
  have hC2 : Summable (fun n : ℕ ↦ C (n + 2)) := (summable_nat_add_iff 2).mpr hC
  have hR : Summable R := (summable_nat_add_iff 1).mp hsum_y
  simp_rw [hterm]
  refine ⟨fun n ↦ (hgain_int n).sub (hloss_int n), (hC2.sub hC).sub hR, ?_⟩
  rw [Summable.tsum_sub (hC2.sub hC) hR, Summable.tsum_sub hC2 hC, ← hC.sum_add_tsum_nat_add 2,
    Finset.sum_range_succ, Finset.sum_range_one]
  simp only [C, zero_add, sub_self, zero_sub]
  rw [hR.tsum_eq_zero_add]; simp [R]

/-- Summability of the mutual-annihilation reaction sum (`sec:CDMEtoconc`). -/
theorem mutAnnihReactionSum_summable : Summable fun n : ℕ ↦ (n + 1 : ℝ) * ∫ x : Fin n → X,
    (mutAnnihGain μ lamA (ρ (n + 3)) (Fin.insertNth 0 y x) -
      mutAnnihLoss lamA (ρ (n + 1)) (Fin.insertNth 0 y x)) ∂(Measure.pi fun _ ↦ μ) :=
  (mutAnnih_series_aux μ lamA hsym y hpair_y hpair_tail hsum_y hsum_tail).2.1

/-- Exact Appendix A.3 mutual-annihilation telescoping identity (`eq:term_second_order`):
cancels the `2 ≤ i < j` pairs against `mutAnnihGain`, leaving only pairs involving `y`. -/
theorem mutAnnihReactionSum_eq : (∑' n : ℕ, (n + 1 : ℝ) * ∫ x : Fin n → X,
    (mutAnnihGain μ lamA (ρ (n + 3)) (Fin.insertNth 0 y x) -
      mutAnnihLoss lamA (ρ (n + 1)) (Fin.insertNth 0 y x)) ∂(Measure.pi fun _ ↦ μ)) =
    - ∑' n : ℕ, ((n + 2 : ℝ) * (n + 1 : ℝ)) * ∫ x : Fin (n + 1) → X,
      ρ (n + 2) (Fin.insertNth 0 y x) * lamA y (x 0) ∂(Measure.pi fun _ ↦ μ) :=
  (mutAnnih_series_aux μ lamA hsym y hpair_y hpair_tail hsum_y hsum_tail).2.2
end

/-- Section 4.2 / Appendix A.3 unclosed mutual-annihilation PDE (`eq:CDME_annihilation`,
`eq:RDMEpreDoi`). -/
theorem mutAnnihCDME_implies_unclosed_pde {m : ℕ} {a b : Fin (m + 1) → ℝ} (hle : a ≤ b)
    (D : ℝ) (lamA : (Fin (m + 1) → ℝ) → (Fin (m + 1) → ℝ) → ℝ)
    {ρ ρt : ℝ → ∀ n : ℕ, (Fin n → (Fin (m + 1) → ℝ)) → ℝ} {t : ℝ} {y : Fin (m + 1) → ℝ}
    (hy : y ∈ Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i))
    (hsym : ∀ n : ℕ, IsSymmetricDensity (ρ t n)) (hreg : HasBoxDiffusionRegularity a b (ρ t))
    (ht : HasTimeDerivHierarchy (volume.restrict (Set.Icc a b)) ρ ρt t y)
    (hpair_y : ∀ n : ℕ, Integrable (fun x : Fin (n + 1) → (Fin (m + 1) → ℝ) ↦
      ρ t (n + 2) (Fin.insertNth 0 y x) * lamA y (x 0))
      (Measure.pi fun _ ↦ volume.restrict (Set.Icc a b)))
    (hpair_tail : ∀ n : ℕ, Integrable (fun w : Fin (n + 2) → (Fin (m + 1) → ℝ) ↦
      lamA (w 0) (w 1) * ρ t (n + 3) (Fin.insertNth 0 y w))
      (Measure.pi fun _ ↦ volume.restrict (Set.Icc a b)))
    (hsum_y : Summable fun n : ℕ ↦ ((n + 2 : ℝ) * (n + 1 : ℝ)) *
      ∫ x : Fin (n + 1) → (Fin (m + 1) → ℝ), ρ t (n + 2) (Fin.insertNth 0 y x) * lamA y (x 0)
        ∂(Measure.pi fun _ ↦ volume.restrict (Set.Icc a b)))
    (hsum_tail : Summable fun n : ℕ ↦ ((n + 1 : ℝ) * (n + 2 : ℝ) * (n + 3 : ℝ) / 2) *
      ∫ w : Fin (n + 2) → (Fin (m + 1) → ℝ), lamA (w 0) (w 1) * ρ t (n + 3) (Fin.insertNth 0 y w)
        ∂(Measure.pi fun _ ↦ volume.restrict (Set.Icc a b)))
    (hcdme : ∀ (n : ℕ) (z : Fin (n + 1) → (Fin (m + 1) → ℝ)), (∀ i, z i ∈ Set.Icc a b) →
      ρt t (n + 1) z = (∑ i : Fin (n + 1), D * coordLaplacianAt (ρ t (n + 1)) i z) +
        (mutAnnihGain (volume.restrict (Set.Icc a b)) lamA (ρ t (n + 3)) z -
          mutAnnihLoss lamA (ρ t (n + 1)) z)) :
    HasDerivAt (fun s ↦ meanConcentration (volume.restrict (Set.Icc a b)) (ρ s) y)
      (D * coordLaplacian (meanConcentration (volume.restrict (Set.Icc a b)) (ρ t)) y -
        ∑' n : ℕ, ((n + 2 : ℝ) * (n + 1 : ℝ)) * ∫ x : Fin (n + 1) → (Fin (m + 1) → ℝ),
          ρ t (n + 2) (Fin.insertNth 0 y x) * lamA y (x 0)
            ∂(Measure.pi fun _ ↦ volume.restrict (Set.Icc a b))) t := by
  let μ := (volume : Measure (Fin (m + 1) → ℝ)).restrict (Set.Icc a b)
  obtain ⟨hri, hrs, hre⟩ := mutAnnih_series_aux μ lamA hsym y hpair_y hpair_tail hsum_y hsum_tail
  simpa only [sub_eq_add_neg] using
    meanConcentration_pde_of_reaction hle D hy hreg ht hri hrs hre hcdme

/-- Doi pair-correlation identity (`eq:reacterm_mutannih_integral`, `eq:RDPDEmutannihcov`):
under `doiRate lam0 σ`, the unclosed mutual-annihilation reaction sum equals
`-lam0 * ∫ z in {z | dist y z ≤ σ}, pairCorrelation μ ρ y z ∂μ`. -/
theorem mutAnnihReaction_doi_eq_pairCorrelation {d : ℕ} (μ : Measure (EuclideanSpace ℝ (Fin d)))
    [SigmaFinite μ] (lam0 σ : ℝ) {ρ : ∀ n : ℕ, (Fin n → EuclideanSpace ℝ (Fin d)) → ℝ}
    (y : EuclideanSpace ℝ (Fin d)) (hρ_nonneg : ∀ n x, 0 ≤ ρ n x)
    (hρ_int : ∀ n : ℕ, Integrable (fun x : Fin (n + 1) → EuclideanSpace ℝ (Fin d) ↦
      ρ (n + 2) (Fin.insertNth 0 y x)) (Measure.pi fun _ ↦ μ))
    (hρ_sum : Summable fun n : ℕ ↦ ((n + 2 : ℝ) * (n + 1 : ℝ)) *
      ∫ x : Fin (n + 1) → EuclideanSpace ℝ (Fin d), ρ (n + 2) (Fin.insertNth 0 y x)
        ∂(Measure.pi fun _ ↦ μ)) :
    (- ∑' n : ℕ, ((n + 2 : ℝ) * (n + 1 : ℝ)) * ∫ x : Fin (n + 1) → EuclideanSpace ℝ (Fin d),
      ρ (n + 2) (Fin.insertNth 0 y x) * doiRate lam0 σ y (x 0) ∂(Measure.pi fun _ ↦ μ)) =
      -lam0 * ∫ z in {z | dist y z ≤ σ}, pairCorrelation μ ρ y z ∂μ := by
  let S : Set (EuclideanSpace ℝ (Fin d)) := {z | dist y z ≤ σ}
  have hS : MeasurableSet S := (isClosed_le (continuous_const.dist continuous_id)
    continuous_const).measurableSet
  let F : ℕ → EuclideanSpace ℝ (Fin d) → ℝ := fun n z ↦ ((n + 2 : ℝ) * (n + 1 : ℝ)) *
    ∫ x' : Fin n → EuclideanSpace ℝ (Fin d), ρ (n + 2) (Fin.insertNth 0 y (Fin.insertNth 0 z x'))
      ∂(Measure.pi fun _ ↦ μ)
  have hFn_int (n : ℕ) : Integrable (F n) μ :=
    (integrable_pi_finSuccAbove μ 0 (hρ_int n)).integral_prod_left.const_mul _
  have hFn_norm_sum : Summable fun n : ℕ ↦ ∫ z in S, ‖F n z‖ ∂μ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      hρ_sum
    have hnn (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ F n z :=
      mul_nonneg (by positivity) (integral_nonneg fun _ ↦ hρ_nonneg _ _)
    calc ∫ z in S, ‖F n z‖ ∂μ = ∫ z in S, F n z ∂μ :=
          integral_congr_ae (.of_forall fun z ↦ Real.norm_of_nonneg (hnn z))
      _ ≤ ∫ z, F n z ∂μ := setIntegral_le_integral (hFn_int n) (.of_forall hnn)
      _ = ((n + 2 : ℝ) * (n + 1 : ℝ)) * ∫ x : Fin (n + 1) → EuclideanSpace ℝ (Fin d),
            ρ (n + 2) (Fin.insertNth 0 y x) ∂(Measure.pi fun _ ↦ μ) := by
          dsimp only [F]; rw [integral_const_mul, ← integral_pi_finSuccAbove μ 0 (hρ_int n)]
  have hterm (n : ℕ) : ((n + 2 : ℝ) * (n + 1 : ℝ)) * ∫ x : Fin (n + 1) → EuclideanSpace ℝ (Fin d),
      ρ (n + 2) (Fin.insertNth 0 y x) * doiRate lam0 σ y (x 0) ∂(Measure.pi fun _ ↦ μ) =
      lam0 * ∫ z in S, F n z ∂μ := by
    have hint_n : Integrable (fun x : Fin (n + 1) → EuclideanSpace ℝ (Fin d) ↦
        ρ (n + 2) (Fin.insertNth 0 y x) * doiRate lam0 σ y (x 0)) (Measure.pi fun _ ↦ μ) := by
      refine ((hρ_int n).bdd_mul (c := |lam0|) (Measurable.aestronglyMeasurable ?_)
        (.of_forall fun x ↦ ?_)).congr (.of_forall fun _ ↦ mul_comm _ _)
      · simp_rw [doiRate_apply]
        exact Measurable.ite
          (measurableSet_le (continuous_const.dist (continuous_apply 0)).measurable
            measurable_const) measurable_const measurable_const
      · simp only [doiRate_apply, Real.norm_eq_abs]; split_ifs <;> simp
    rw [integral_pi_finSuccAbove μ 0 hint_n]
    simp_rw [Fin.insertNth_apply_same, integral_mul_const]
    have hrew (z : EuclideanSpace ℝ (Fin d)) :
        (∫ x' : Fin n → EuclideanSpace ℝ (Fin d),
          ρ (n + 2) (Fin.insertNth 0 y (Fin.insertNth 0 z x')) ∂(Measure.pi fun _ ↦ μ)) *
            doiRate lam0 σ y z = S.indicator (fun w ↦ lam0 *
              ∫ x' : Fin n → EuclideanSpace ℝ (Fin d),
                ρ (n + 2) (Fin.insertNth 0 y (Fin.insertNth 0 w x'))
                  ∂(Measure.pi fun _ ↦ μ)) z := by
      simp only [doiRate_apply, Set.indicator, S, Set.mem_ofPred_eq]; split_ifs <;> ring
    rw [integral_congr_ae (.of_forall hrew), integral_indicator hS, integral_const_mul]
    dsimp only [F]; rw [integral_const_mul]; ring
  simp_rw [hterm]; rw [tsum_mul_left, integral_tsum_of_summable_integral_norm
    (fun n ↦ (hFn_int n).integrableOn) hFn_norm_sum]
  simp only [pairCorrelation_apply, F]; ring

end MutualAnnihilationAndDoi

section JointNonVacuityWitness

/-- Spatially homogeneous, exponentially decaying Poisson Fock hierarchy on `Fin 1 → ℝ`:
`ρ_n(t, x) = exp(-m(t)) / n! * m(t)^n` with `m(t) = m₀ exp(-λ₀ t)`. -/
noncomputable def poissonDecayDensity (m0 lam0 t : ℝ) (n : ℕ) (_ : Fin n → (Fin 1 → ℝ)) : ℝ :=
  Real.exp (-(m0 * Real.exp (-(lam0 * t)))) / (Nat.factorial n : ℝ) *
    (m0 * Real.exp (-(lam0 * t))) ^ n
theorem poissonDecayDensity_def (m0 lam0 t : ℝ) (n : ℕ) : poissonDecayDensity m0 lam0 t n =
    fun _ ↦ Real.exp (-(m0 * Real.exp (-(lam0 * t)))) / (Nat.factorial n : ℝ) *
      (m0 * Real.exp (-(lam0 * t))) ^ n := by rfl
@[simp, grind =] theorem poissonDecayDensity_apply (m0 lam0 t : ℝ) (n : ℕ)
    (x : Fin n → (Fin 1 → ℝ)) : poissonDecayDensity m0 lam0 t n x =
      Real.exp (-(m0 * Real.exp (-(lam0 * t)))) / (Nat.factorial n : ℝ) *
        (m0 * Real.exp (-(lam0 * t))) ^ n := by rfl

private lemma unitBox_probMeasure :
    IsProbabilityMeasure ((volume : Measure (Fin 1 → ℝ)).restrict (Set.Icc 0 1)) :=
  ⟨by have hvol : volume (Set.Icc (0 : Fin 1 → ℝ) 1) = 1 := by simp [Real.volume_Icc_pi]
      simp [hvol]⟩

private lemma integral_pi_unitBox_const {n : ℕ} (c : ℝ) :
    ∫ _ : Fin n → (Fin 1 → ℝ), c
      ∂(Measure.pi fun _ ↦ volume.restrict (Set.Icc (0 : Fin 1 → ℝ) 1)) = c := by
  have := unitBox_probMeasure; simp [integral_const]

private lemma summable_succ_pow_div_fac (c m : ℝ) :
    Summable fun n : ℕ ↦ (n + 1 : ℝ) * (c / ((n + 1).factorial : ℝ) * m ^ (n + 1)) := by
  have h (n : ℕ) : (n + 1 : ℝ) * (c / ((n + 1).factorial : ℝ) * m ^ (n + 1)) =
      (c * m) * (m ^ n / (n.factorial : ℝ)) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ']
    have hn : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp [hn]
  simp_rw [h]; exact (Real.summable_pow_div_factorial m).mul_left _

/-- For `m₀ ≥ 0`, `poissonDecayDensity m₀ λ₀ t` is a Fock probability hierarchy on `[0, 1]`. -/
theorem isFockProbabilityHierarchy_poissonDecayDensity {m0 : ℝ} (hm0 : 0 ≤ m0) (lam0 t : ℝ) :
    IsFockProbabilityHierarchy (volume.restrict (Set.Icc (0 : Fin 1 → ℝ) 1))
      (poissonDecayDensity m0 lam0 t) := by
  have := unitBox_probMeasure; let m := m0 * Real.exp (-(lam0 * t))
  rw [show poissonDecayDensity m0 lam0 t = poissonFockDensity m (fun _ ↦ m) from
    funext fun n ↦ funext fun x ↦ by simp [poissonDecayDensity_apply, poissonFockDensity_apply, m]]
  exact isFockProbabilityHierarchy_poissonFockDensity _
    (fun _ ↦ mul_nonneg hm0 (Real.exp_pos _).le) (integrable_const m) (by simp)

/-- `poissonDecayDensity` has exact `meanConcentration` equal to `m₀ exp(-λ₀ t)` on `[0, 1]`. -/
theorem poissonDecayDensity_meanConcentration (m0 lam0 t : ℝ) (y : Fin 1 → ℝ) :
    meanConcentration (volume.restrict (Set.Icc (0 : Fin 1 → ℝ) 1))
      (poissonDecayDensity m0 lam0 t) y = m0 * Real.exp (-(lam0 * t)) := by
  have := unitBox_probMeasure; let m := m0 * Real.exp (-(lam0 * t))
  rw [show poissonDecayDensity m0 lam0 t = poissonFockDensity m (fun _ ↦ m) from
    funext fun n ↦ funext fun x ↦ by simp [poissonDecayDensity_apply, poissonFockDensity_apply, m]]
  exact meanConcentration_poissonFockDensity _ (by simp) y

/-- `poissonDecayDensity` satisfies `HasBoxDiffusionRegularity` on `[0, 1]`. -/
theorem hasBoxDiffusionRegularity_poissonDecayDensity (m0 lam0 t : ℝ) :
    HasBoxDiffusionRegularity (0 : Fin 1 → ℝ) 1 (poissonDecayDensity m0 lam0 t) := by
  have := unitBox_probMeasure; let m := m0 * Real.exp (-(lam0 * t))
  rw [hasBoxDiffusionRegularity_iff]
  refine ⟨fun _ _ _ ↦ integrable_const _, fun _ _ ↦ ?_, fun _ _ _ _ ↦ by simp,
    fun _ _ _ _ _ _ ↦ hasBoxNeumannBC_const _ _ _, fun _ _ _ ↦ ⟨0, 0, ?_⟩⟩
  · simpa [poissonDecayDensity_apply, integral_pi_unitBox_const] using
      summable_succ_pow_div_fac (Real.exp (-m)) m
  · refine ⟨fun _ ↦ integrable_zero _ _ _, fun _ ↦ integrable_zero _ _ _,
      by simp [summable_zero], by simp [summable_zero], fun n ↦ .of_forall fun x s _ ↦ ?_⟩
    have h0 : coordPartial (fun z ↦ poissonDecayDensity m0 lam0 t (n + 1) (Fin.insertNth 0 z x)) =
        fun _ _ ↦ 0 := by ext _ _; simp [coordPartial_apply]
    simp_rw [h0, deriv_const]
    exact ⟨hasDerivAt_const s _, by simp, hasDerivAt_const s _, by simp⟩

/-- `poissonDecayDensity` satisfies `HasTimeDerivHierarchy` on `[0, 1]` with explicit derivative
`λ₀ (m(t) - n) ρ_n(t)`. -/
theorem hasTimeDerivHierarchy_poissonDecayDensity (m0 lam0 t : ℝ) (y : Fin 1 → ℝ) :
    HasTimeDerivHierarchy (volume.restrict (Set.Icc (0 : Fin 1 → ℝ) 1))
      (poissonDecayDensity m0 lam0) (fun s n x ↦
        lam0 * (m0 * Real.exp (-(lam0 * s)) - n) * poissonDecayDensity m0 lam0 s n x) t y := by
  have := unitBox_probMeasure
  let M : ℝ := |m0| * Real.exp (|lam0| * (|t| + 1))
  have hM : 0 ≤ M := by positivity
  let b : (n : ℕ) → (Fin n → Fin 1 → ℝ) → ℝ := fun n _ ↦
    |lam0| * Real.exp M * ((M + (n + 1 : ℝ)) * M ^ (n + 1) / ((n + 1).factorial : ℝ))
  have hb_sum : Summable fun n : ℕ ↦ (n + 1 : ℝ) *
      ∫ x : Fin n → Fin 1 → ℝ, b n x ∂(Measure.pi fun _ ↦ volume.restrict (Set.Icc 0 1)) := by
    simp only [b, integral_pi_unitBox_const]
    refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
      ((Real.summable_pow_div_factorial (2 * M)).mul_left (|lam0| * Real.exp M * ((M + 1) * M)))
    have h2n : (n + 1 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.lt_two_pow_self
    have h1_2n : (1 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.one_le_two_pow
    have hboundM : M + (n + 1 : ℝ) ≤ (M + 1) * (2 : ℝ) ^ n := by nlinarith
    have hfac : (n + 1 : ℝ) * ((M + (n + 1 : ℝ)) * M ^ (n + 1) / ((n + 1).factorial : ℝ)) =
        (M + (n + 1 : ℝ)) * M * (M ^ n / (n.factorial : ℝ)) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ']
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn]
    calc (n + 1 : ℝ) * (|lam0| * Real.exp M *
          ((M + (n + 1 : ℝ)) * M ^ (n + 1) / ((n + 1).factorial : ℝ)))
        = |lam0| * Real.exp M * ((M + (n + 1 : ℝ)) * M * (M ^ n / (n.factorial : ℝ))) := by
          rw [← hfac]; ring
      _ ≤ |lam0| * Real.exp M * (((M + 1) * (2 : ℝ) ^ n) * M * (M ^ n / (n.factorial : ℝ))) := by
          gcongr
      _ = |lam0| * Real.exp M * ((M + 1) * M) * ((2 * M) ^ n / (n.factorial : ℝ)) := by
          rw [mul_pow]; ring
  have hρ0_sum : Summable fun n : ℕ ↦ (n + 1 : ℝ) * ∫ x : Fin n → Fin 1 → ℝ,
      poissonDecayDensity m0 lam0 t (n + 1) (Fin.insertNth 0 y x)
        ∂(Measure.pi fun _ ↦ volume.restrict (Set.Icc 0 1)) := by
    have heq := ((hasBoxDiffusionRegularity_iff _ _ _).mp
      (hasBoxDiffusionRegularity_poissonDecayDensity m0 lam0 t)).2.1 (fun _ ↦ 1 / 2)
      (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)
    simpa [poissonDecayDensity_apply, integral_pi_unitBox_const] using heq
  refine ⟨1, one_pos, b, fun _ _ _ ↦ integrable_const _, fun _ ↦ integrable_const _,
    hb_sum, hρ0_sum, fun n ↦ .of_forall fun x s hs ↦ ?_⟩
  have hm_deriv : HasDerivAt (fun u ↦ m0 * Real.exp (-(lam0 * u)))
      (-lam0 * (m0 * Real.exp (-(lam0 * s)))) s := by
    simpa [mul_comm, mul_assoc] using
      (((hasDerivAt_id' s).const_mul (-lam0)).exp.const_mul m0).congr_deriv (by ring)
  have hd : HasDerivAt (fun u ↦ poissonDecayDensity m0 lam0 u (n + 1) (Fin.insertNth 0 y x))
      (lam0 * (m0 * Real.exp (-(lam0 * s)) - ((n + 1 : ℕ) : ℝ)) *
        poissonDecayDensity m0 lam0 s (n + 1) (Fin.insertNth 0 y x)) s := by
    refine ((hm_deriv.neg.exp.div_const ((n + 1).factorial : ℝ)).mul
      (hm_deriv.pow (n + 1))).congr_deriv ?_
    simp only [poissonDecayDensity_apply, Nat.cast_add, Nat.cast_one]
    cases n with | zero => simp; ring | succ k => simp [pow_succ]; ring
  have hm_le : |m0 * Real.exp (-(lam0 * s))| ≤ M := by
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (abs_nonneg _)
    calc -(lam0 * s) ≤ |lam0 * s| := neg_le_abs _
      _ = |lam0| * |s| := abs_mul _ _
      _ ≤ |lam0| * (|t| + 1) := by
          refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
          have hst : |s - t| < 1 := by simpa [Real.dist_eq] using hs
          linarith [abs_sub_abs_le_abs_sub s t]
  have hnorm : ‖lam0 * (m0 * Real.exp (-(lam0 * s)) - ((n + 1 : ℕ) : ℝ)) *
      poissonDecayDensity m0 lam0 s (n + 1) (Fin.insertNth 0 y x)‖ ≤ b n x := by
    simp only [poissonDecayDensity_apply, Real.norm_eq_abs, abs_mul, abs_div,
      abs_of_pos (Real.exp_pos _), abs_of_pos (by positivity : (0 : ℝ) < ((n + 1).factorial : ℝ)),
      abs_pow, b]
    have h1 : |m0 * Real.exp (-(lam0 * s)) - ((n + 1 : ℕ) : ℝ)| ≤ M + (n + 1 : ℝ) := by
      have hcast : |((n + 1 : ℕ) : ℝ)| = (n + 1 : ℝ) := by
        rw [abs_of_nonneg (Nat.cast_nonneg _)]; push_cast; rfl
      exact (abs_sub _ _).trans (by rw [hcast]; exact add_le_add hm_le le_rfl)
    have h2 : Real.exp (-(m0 * Real.exp (-(lam0 * s)))) ≤ Real.exp M :=
      Real.exp_le_exp.mpr ((neg_le_abs _).trans hm_le)
    have h3 : (|m0| * Real.exp (-(lam0 * s))) ^ (n + 1) ≤ M ^ (n + 1) := by
      rw [← abs_of_pos (Real.exp_pos (-(lam0 * s))), ← abs_mul]
      exact pow_le_pow_left₀ (abs_nonneg _) hm_le (n + 1)
    calc |lam0| * |m0 * Real.exp (-(lam0 * s)) - ((n + 1 : ℕ) : ℝ)| *
          (Real.exp (-(m0 * Real.exp (-(lam0 * s)))) / ((n + 1).factorial : ℝ) *
            (|m0| * Real.exp (-(lam0 * s))) ^ (n + 1))
        ≤ |lam0| * (M + (n + 1 : ℝ)) * (Real.exp M / ((n + 1).factorial : ℝ) * M ^ (n + 1)) := by
          gcongr
      _ = |lam0| * Real.exp M * ((M + (n + 1 : ℝ)) * M ^ (n + 1) / ((n + 1).factorial : ℝ)) := by
          ring
  exact ⟨hd, hnorm⟩

/-- `poissonDecayDensity` solves the degradation CDME pointwise on `[0, 1]` for every `D, λ₀`. -/
theorem degradCDME_poissonDecayDensity (D m0 lam0 t : ℝ) (n : ℕ)
    (z : Fin (n + 1) → (Fin 1 → ℝ)) :
    lam0 * (m0 * Real.exp (-(lam0 * t)) - ((n + 1 : ℕ) : ℝ)) *
        poissonDecayDensity m0 lam0 t (n + 1) z =
      (∑ i : Fin (n + 1), D * coordLaplacianAt (poissonDecayDensity m0 lam0 t (n + 1)) i z) +
        (degradGain (volume.restrict (Set.Icc (0 : Fin 1 → ℝ) 1)) (fun _ ↦ lam0)
          (poissonDecayDensity m0 lam0 t (n + 2)) z -
          degradLoss (fun _ ↦ lam0) (poissonDecayDensity m0 lam0 t (n + 1)) z) := by
  have := unitBox_probMeasure
  have hlap : (∑ i : Fin (n + 1),
      D * coordLaplacianAt (poissonDecayDensity m0 lam0 t (n + 1)) i z) = 0 := by
    simp [coordLaplacianAt_apply, coordLaplacian_apply, coordPartial_apply]
  have hgain : degradGain (volume.restrict (Set.Icc (0 : Fin 1 → ℝ) 1)) (fun _ ↦ lam0)
      (poissonDecayDensity m0 lam0 t (n + 2)) z =
      lam0 * (m0 * Real.exp (-(lam0 * t))) * poissonDecayDensity m0 lam0 t (n + 1) z := by
    simp only [degradGain_apply, poissonDecayDensity_apply, integral_const_mul, integral_const,
      probReal_univ, smul_eq_mul, one_mul, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add,
      Nat.cast_one, pow_succ']
    have h1 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
    have h2 : (n : ℝ) + 1 ≠ 0 := by positivity
    have h3 : (n.factorial : ℝ) ≠ 0 := by positivity
    field_simp
  have hloss : degradLoss (fun _ ↦ lam0) (poissonDecayDensity m0 lam0 t (n + 1)) z =
      lam0 * ((n + 1 : ℕ) : ℝ) * poissonDecayDensity m0 lam0 t (n + 1) z := by
    simp only [degradLoss_apply, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_add, Nat.cast_one]; ring
  rw [hlap, zero_add, hgain, hloss]; ring

/-- Joint non-vacuity witness: `poissonDecayDensity` satisfies every hypothesis of
`degradCDME_implies_meanConcentration_pde` on `[0, 1]` and yields `∂_t c = D Δ c - λ₀ c`. -/
theorem degradCDME_poissonDecay_pde (D : ℝ) {m0 : ℝ} (hm0 : 0 ≤ m0) (lam0 t : ℝ)
    {y : Fin 1 → ℝ} (hy : y ∈ Set.pi Set.univ fun _ ↦ Set.Ioo (0 : ℝ) 1) :
    IsFockProbabilityHierarchy (volume.restrict (Set.Icc (0 : Fin 1 → ℝ) 1))
      (poissonDecayDensity m0 lam0 t) ∧
    HasDerivAt (fun s ↦ meanConcentration (volume.restrict (Set.Icc (0 : Fin 1 → ℝ) 1))
      (poissonDecayDensity m0 lam0 s) y)
      (D * coordLaplacian (meanConcentration (volume.restrict (Set.Icc (0 : Fin 1 → ℝ) 1))
        (poissonDecayDensity m0 lam0 t)) y -
        lam0 * meanConcentration (volume.restrict (Set.Icc (0 : Fin 1 → ℝ) 1))
          (poissonDecayDensity m0 lam0 t) y) t := by
  have := unitBox_probMeasure
  refine ⟨isFockProbabilityHierarchy_poissonDecayDensity hm0 lam0 t, ?_⟩
  exact degradCDME_implies_meanConcentration_pde (by norm_num) D (fun _ ↦ lam0) hy
    (isFockProbabilityHierarchy_poissonDecayDensity hm0 lam0 t).symm
    (hasBoxDiffusionRegularity_poissonDecayDensity m0 lam0 t)
    (hasTimeDerivHierarchy_poissonDecayDensity m0 lam0 t y)
    (fun _ ↦ by simp only [poissonDecayDensity_apply]; exact integrable_const _)
    (by
      simp only [poissonDecayDensity_apply, integral_pi_unitBox_const]
      let m := m0 * Real.exp (-(lam0 * t))
      have heq (n : ℕ) : (n + 1 : ℝ) * (n + 2 : ℝ) * (lam0 * (Real.exp (-m) /
          ((n + 2).factorial : ℝ) * m ^ (n + 2))) =
          (lam0 * Real.exp (-m) * m ^ 2) * (m ^ n / (n.factorial : ℝ)) := by
        rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul,
          Nat.cast_add, Nat.cast_add, Nat.cast_one]
        have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
        have hn2 : (n : ℝ) + 1 + 1 ≠ 0 := by positivity
        field_simp [hn1, hn2]; ring
      change Summable fun n : ℕ ↦ (n + 1 : ℝ) * (n + 2 : ℝ) *
        (lam0 * (Real.exp (-m) / ((n + 2).factorial : ℝ) * m ^ (n + 2)))
      simp_rw [heq]; exact (Real.summable_pow_div_factorial m).mul_left _)
    (fun n z _ ↦ degradCDME_poissonDecayDensity D m0 lam0 t n z)

/-- Concrete specialization at `D = 1, m₀ = 1, λ₀ = 1, t = 0, y = 1/2`. -/
theorem degradCDME_poissonDecay_unit_pde :
    HasDerivAt (fun s ↦ meanConcentration (volume.restrict (Set.Icc (0 : Fin 1 → ℝ) 1))
      (poissonDecayDensity 1 1 s) (fun _ ↦ 1 / 2)) (-1) 0 := by
  have hpde := (degradCDME_poissonDecay_pde 1 zero_le_one 1 0 (y := fun _ ↦ 1 / 2)
    (fun _ _ ↦ ⟨by norm_num, by norm_num⟩)).2
  have hlap : coordLaplacian (meanConcentration (volume.restrict (Set.Icc (0 : Fin 1 → ℝ) 1))
      (poissonDecayDensity 1 1 0)) (fun _ ↦ 1 / 2) = 0 := by
    have heq : meanConcentration (volume.restrict (Set.Icc (0 : Fin 1 → ℝ) 1))
        (poissonDecayDensity 1 1 0) = fun _ ↦ 1 := by
      ext z; simpa using poissonDecayDensity_meanConcentration 1 1 0 z
    simp [heq, coordLaplacian_apply, coordPartial_apply]
  rw [hlap, poissonDecayDensity_meanConcentration 1 1 0 (fun _ ↦ 1 / 2)] at hpde
  simpa using hpde

end JointNonVacuityWitness

end Papers.arxiv_2404_07119
