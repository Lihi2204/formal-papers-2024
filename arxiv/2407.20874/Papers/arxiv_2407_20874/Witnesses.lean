module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiyong Zheng, Fengxia Liu, Kun Tian, "On
   the MacWilliams Theorem over Codes and Lattices", arXiv:2407.20874,
   https://arxiv.org/abs/2407.20874. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Cslib.Probability.StatisticalDistance
public import Mathlib.Algebra.Field.ZMod
public import Papers.arxiv_2407_20874.LatticePoisson
public import Papers.arxiv_2407_20874.MacWilliamsDistribution
public import Papers.arxiv_2407_20874.MatrixFourier
public import Papers.arxiv_2407_20874.NuFunction
public import TauCeti.InformationTheory.Coding.Elementary.Basic

import CslibFrontier.Foundations.Analysis.Lattice.Periodization
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.InformationTheory.Coding.Elementary.WeightEnumerator

/-!
# Non-Degenerate Intended-Domain Witnesses

Concrete, non-degenerate joint-hypothesis non-vacuity witnesses for every headline theorem in
Zheng–Liu–Tian (`arXiv:2407.20874`):

* `witness_theorem_1`: distinct nontrivial binary linear codes (`repetitionCode` and
  `singleParityCheckCode` of length 3) satisfying Theorem 1 at `z = 1/2`.
* `witness_proposition_3_1_and_theorem_2`: the `[3, 1]` binary repetition code with `ε = 1/2` and
  `z = 9/10`, witnessing `0 < η_{1/2}(C) ≤ 9/10 < 1` and `Δ(D_C, U) ≤ 1/4`.
* `witness_lemma_4_1`: the 2D Construction A checkerboard lattice
  `A(repetitionCode (ZMod 2) (Fin 2))` (covolume `2`) and the 2D standard Gaussian
  `exp (-π ‖x‖^2)` jointly satisfying `Continuous`, (V1), (V2), (V3), and Lemma 4.1.
* `witness_theorem_3`: the `[3, 1]` binary repetition code (covolume `4`) at the symmetric
  hyperbolic point `α = β = (1/2) log (√2 + 1)` where `e^{-2β} = tanh α`, satisfying Theorem 3.
-/

public section

noncomputable section

namespace Papers.arxiv_2407_20874

open Filter MeasureTheory Module TauCeti
open scoped Cslib.Probability.PMF FourierTransform RealInnerProductSpace Topology

private theorem repetitionCode_card {n : ℕ} [NeZero n] :
    Nat.card (TauCeti.repetitionCode (ZMod 2) (Fin n)) = 2 := by
  let _ : Fintype (TauCeti.repetitionCode (ZMod 2) (Fin n)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card]
  let e : ZMod 2 ≃ TauCeti.repetitionCode (ZMod 2) (Fin n) :=
    { toFun := fun a ↦
        ⟨Function.const (Fin n) a, by rw [TauCeti.mem_repetitionCode]; exact ⟨a, rfl⟩⟩
      invFun := fun c ↦ c.1 0
      left_inv := fun _ ↦ rfl
      right_inv := fun c ↦ by
        have hc := c.2
        rw [TauCeti.mem_repetitionCode] at hc
        obtain ⟨a, ha⟩ := hc
        ext i
        simp [← ha] }
  rw [← Fintype.card_congr e, ZMod.card]

private theorem repetitionCode_ne_bot {n : ℕ} [NeZero n] :
    TauCeti.repetitionCode (ZMod 2) (Fin n) ≠ ⊥ := by
  intro h
  have hv : Function.const (Fin n) (1 : ZMod 2) ∈ TauCeti.repetitionCode (ZMod 2) (Fin n) := by
    rw [TauCeti.mem_repetitionCode]; exact ⟨1, rfl⟩
  rw [h, Submodule.mem_bot] at hv
  exact one_ne_zero (congrFun hv 0)

private theorem repetitionCode_fin3_ne_top :
    TauCeti.repetitionCode (ZMod 2) (Fin 3) ≠ ⊤ := by
  intro h
  have hv : (![1, 0, 0] : Fin 3 → ZMod 2) ∈ TauCeti.repetitionCode (ZMod 2) (Fin 3) := by
    rw [h]; exact Submodule.mem_top
  rw [TauCeti.mem_repetitionCode] at hv
  obtain ⟨a, ha⟩ := hv
  have h0 := congrFun ha 0
  have h1 := congrFun ha 1
  simp only [Function.const_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
  exact one_ne_zero (h0.symm.trans h1)

/-- Non-degenerate joint-hypothesis witness for **Theorem 1** (`mTuple_macWilliams_identity`):
a pair (`m = 2`) of distinct nontrivial binary linear codes of length `n = 3` — the repetition code
and the single-parity-check code — at `z = 1/2`. -/
theorem witness_theorem_1 :
    let C : Fin 2 → TauCeti.LinearCode (ZMod 2) (Fin 3) :=
      ![TauCeti.repetitionCode (ZMod 2) (Fin 3), TauCeti.singleParityCheckCode (ZMod 2) (Fin 3)]
    C 0 ≠ C 1 ∧ C 0 ≠ ⊥ ∧ C 0 ≠ ⊤ ∧
      (1 + ((Fintype.card (ZMod 2) : ℚ) ^ Fintype.card (Fin 2) - 1) * (1 / 2 : ℚ) ≠ 0) ∧
      effectiveWeightEnumerator (fun i ↦ (C i).euclideanDual) (1 / 2 : ℚ) =
        (Nat.card (blockCode C) : ℚ)⁻¹ *
          ((1 + ((Fintype.card (ZMod 2) : ℚ) ^ Fintype.card (Fin 2) - 1) * (1 / 2 : ℚ)) ^
              Fintype.card (Fin 3) *
            effectiveWeightEnumerator C
              ((1 - (1 / 2 : ℚ)) /
                (1 + ((Fintype.card (ZMod 2) : ℚ) ^ Fintype.card (Fin 2) - 1) * (1 / 2 : ℚ)))) := by
  intro C
  have h01 : C 0 ≠ C 1 := by
    intro h
    have hv : (![1, 1, 0] : Fin 3 → ZMod 2) ∈ C 1 := by
      simp only [C, Matrix.cons_val_one, Matrix.cons_val_zero,
        TauCeti.mem_singleParityCheckCode, Fin.sum_univ_three]
      decide
    rw [← h] at hv
    simp only [C, Matrix.cons_val_zero, TauCeti.mem_repetitionCode] at hv
    obtain ⟨a, ha⟩ := hv
    have h0 := congrFun ha 0
    have h2 := congrFun ha 2
    simp only [Function.const_apply, Matrix.cons_val_zero, Matrix.cons_val] at h0 h2
    exact one_ne_zero (h0.symm.trans h2)
  have hbot : C 0 ≠ ⊥ := repetitionCode_ne_bot
  have htop : C 0 ≠ ⊤ := repetitionCode_fin3_ne_top
  have hz : (1 + ((Fintype.card (ZMod 2) : ℚ) ^ Fintype.card (Fin 2) - 1) * (1 / 2 : ℚ) ≠ 0) := by
    simp [ZMod.card]; norm_num
  exact ⟨h01, hbot, htop, hz, mTuple_macWilliams_identity C hz⟩

/-- Non-degenerate joint-hypothesis witness for **Definition 1.1**, **Proposition 3.1**,
**Theorem 2**, and the **Conclusion lower bound**: for the `[3, 1]` binary repetition code `C`
(a proper nonzero code with `|C| = 2`, `|C⊥| = 4`) and `ε = 1/2`, we have
`0 < η_{1/2}(C) ≤ 9/10 < 1` and `Δ(D_C(9/10), U) ≤ 1/4`. -/
theorem witness_proposition_3_1_and_theorem_2 :
    let C : TauCeti.LinearCode (ZMod 2) (Fin 3) := TauCeti.repetitionCode (ZMod 2) (Fin 3)
    C ≠ ⊥ ∧ C ≠ ⊤ ∧
      0 < smoothingParameter C (1 / 2) ∧
      smoothingParameter C (1 / 2) ≤ (9 / 10 : ℝ) ∧
      ∃ (_ : Fintype ((Fin 3 → ZMod 2) ⧸ C)),
        dist (macWilliamsQuotientPMF C (by norm_num : (0 : ℝ) ≤ 9 / 10))
          (Cslib.Probability.PMF.uniformOfFintype ((Fin 3 → ZMod 2) ⧸ C)) ≤ (1 / 2 : ℝ) / 2 := by
  classical
  intro C
  have hbot : C ≠ ⊥ := repetitionCode_ne_bot
  have htop : C ≠ ⊤ := repetitionCode_fin3_ne_top
  -- Lower bound `0 < η_{1/2}(C)` from `smoothingParameter_ge_rough_bound`!
  have hfin : Module.finrank (ZMod 2) C = 1 := by
    let _ : Fintype C := Fintype.ofFinite C
    have hcard : Nat.card C = 2 := repetitionCode_card
    have hpow := Module.card_eq_pow_finrank (K := ZMod 2) (V := C)
    rw [← Nat.card_eq_fintype_card, hcard, ZMod.card] at hpow
    have h1 : (2 : ℕ) ^ 1 = 2 ^ Module.finrank (ZMod 2) C := by simpa using hpow
    exact (Nat.pow_right_injective (by norm_num : 2 ≤ 2) h1).symm
  have hpos_eta : 0 < smoothingParameter C (1 / 2) := by
    have hrb := smoothingParameter_ge_rough_bound C (ε := 1 / 2) (by norm_num)
    rw [hfin, Fintype.card_fin, ZMod.card] at hrb
    have hgt : (1 : ℝ) < ((2 : ℝ) ^ (3 - 1) / (1 + 1 / 2)) ^ ((3 : ℝ)⁻¹) := by
      have hbase : (1 : ℝ) < (2 : ℝ) ^ (3 - 1) / (1 + 1 / 2) := by norm_num
      exact Real.one_lt_rpow hbase (by norm_num)
    have hlb : (0 : ℝ) < (((2 : ℝ) ^ (3 - 1) / (1 + 1 / 2)) ^ ((3 : ℝ)⁻¹) - 1) / ((2 : ℝ) - 1) := by
      linarith
    exact lt_of_lt_of_le hlb (by simpa using hrb)
  -- Upper bound `η_{1/2}(C) ≤ 9/10` by showing `dualErrorSum C (9/10) < 1/2`.
  have hle_eta : smoothingParameter C (1 / 2) ≤ 9 / 10 := by
    refine smoothingParameter_le_of_dualErrorSum_lt C (by norm_num) (by norm_num) ?_
    -- Every nonzero codeword in `C⊥` has weight ≥ 1, so `dualErrorSum C (9/10) ≤ 8 * (1/19)`.
    have hcard_dual :
        ((C.euclideanDual : Set (Fin 3 → ZMod 2)).toFinite.toFinset.erase 0).card ≤ 8 :=
      (Finset.card_le_univ _).trans (by simp [ZMod.card])
    have hterm : ∀ x ∈ (C.euclideanDual : Set (Fin 3 → ZMod 2)).toFinite.toFinset.erase 0,
        ((1 - (9 / 10 : ℝ)) / (1 + ((Fintype.card (ZMod 2) : ℝ) - 1) * (9 / 10 : ℝ))) ^
          hammingNorm x ≤ (1 / 19 : ℝ) := by
      intro x hx
      have hne : x ≠ 0 := Finset.ne_of_mem_erase hx
      have hw : 1 ≤ hammingNorm x :=
        Nat.one_le_iff_ne_zero.mpr (by simpa [hammingNorm_eq_zero] using hne)
      have hval : (1 - (9 / 10 : ℝ)) / (1 + ((Fintype.card (ZMod 2) : ℝ) - 1) * (9 / 10 : ℝ)) =
          1 / 19 := by simp [ZMod.card]; norm_num
      rw [hval]
      calc
        (1 / 19 : ℝ) ^ hammingNorm x ≤ (1 / 19 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hw
        _ = 1 / 19 := pow_one _
    calc
      dualErrorSum C (9 / 10)
          ≤ ((C.euclideanDual : Set (Fin 3 → ZMod 2)).toFinite.toFinset.erase 0).card *
              (1 / 19 : ℝ) := dualErrorSum_le_of_forall_le C hterm
      _ ≤ (8 : ℝ) * (1 / 19 : ℝ) := by
            gcongr; exact_mod_cast hcard_dual
      _ < 1 / 2 := by norm_num
  let instFin : Fintype ((Fin 3 → ZMod 2) ⧸ C) := Fintype.ofFinite _
  refine ⟨hbot, htop, hpos_eta, hle_eta, instFin, ?_⟩
  have hprop := proposition_3_1 (C := C) (ε := 1 / 2) (z := 9 / 10)
    (by norm_num) hle_eta (by norm_num)
  exact hprop

/-- Non-degenerate joint-hypothesis witness for **Lemma 4.1** (`lattice_poisson_summation`):
the 2D Construction A checkerboard lattice `L = A(repetitionCode (ZMod 2) (Fin 2))` (covolume `2`)
and the 2D Gaussian `f(x) = exp (-π ‖x‖^2)` jointly satisfy `Continuous`, (V1), (V2), (V3), and
Lemma 4.1. -/
theorem witness_lemma_4_1 :
    let L : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
      constructionA (TauCeti.repetitionCode (ZMod 2) (Fin 2))
    let f : EuclideanSpace ℝ (Fin 2) → ℂ :=
      fun x ↦ Complex.exp (-(Real.pi : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ))
    ZLattice.covolume L = 2 ∧
      Continuous f ∧
      Integrable f ∧
      (∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K →
        TendstoUniformlyOn
          (fun (s : Finset L) (u : EuclideanSpace ℝ (Fin 2)) ↦ ∑ x ∈ s, ‖f ((x : _) + u)‖)
          (fun u : EuclideanSpace ℝ (Fin 2) ↦ ∑' x : L, ‖f ((x : _) + u)‖) atTop K) ∧
      Summable (fun w : dualLattice L ↦ ‖𝓕 f w‖) ∧
      (∑' x : L, f x) = (ZLattice.covolume L : ℂ)⁻¹ * ∑' w : dualLattice L, 𝓕 f w := by
  classical
  intro L f
  have hcard : Nat.card (TauCeti.repetitionCode (ZMod 2) (Fin 2)) = 2 := repetitionCode_card
  have hcov : ZLattice.covolume L = 2 := by
    have h45 := card_mul_covolume_constructionA (TauCeti.repetitionCode (ZMod 2) (Fin 2))
    rw [hcard, Fintype.card_fin] at h45
    norm_num at h45
    linarith
  have hcont : Continuous f :=
    Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp (continuous_norm.pow 2)))
  have hpi_re : 0 < (Real.pi : ℂ).re := by simp [Real.pi_pos]
  have hV1 : Integrable f := by
    simpa [f] using GaussianFourier.integrable_cexp_neg_mul_sq_norm_add
      (V := EuclideanSpace ℝ (Fin 2)) hpi_re 0 0
  have hdecay : ∀ (r : ℝ), f =O[cocompact (EuclideanSpace ℝ (Fin 2))] (fun x ↦ ‖x‖ ^ (-r)) := by
    intro r
    have hsq : (fun t : ℝ ↦ t ^ (r / 2)) =o[atTop] (fun t : ℝ ↦ Real.exp (Real.pi * t)) :=
      isLittleO_rpow_exp_pos_mul_atTop (r / 2) Real.pi_pos
    have hcomp := hsq.comp_tendsto (tendsto_pow_atTop (show (2 : ℕ) ≠ 0 by norm_num))
    have h1 : (fun t : ℝ ↦ Real.exp (-Real.pi * t ^ 2)) =O[atTop] (fun t : ℝ ↦ t ^ (-r)) := by
      refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
      filter_upwards [hcomp.bound zero_lt_one, eventually_gt_atTop (0 : ℝ)] with t ht ht0
      rw [Real.norm_of_nonneg (Real.exp_pos _).le,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos ht0 _).le, one_mul,
        Real.rpow_neg ht0.le, neg_mul, Real.exp_neg,
        inv_le_inv₀ (Real.exp_pos _) (Real.rpow_pos_of_pos ht0 _)]
      have hpow : (t ^ 2) ^ (r / 2) = t ^ r := by
        rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht0.le]; congr 1; ring
      simpa [Function.comp_apply, hpow,
        Real.norm_of_nonneg (Real.rpow_pos_of_pos ht0 _).le,
        Real.norm_of_nonneg (Real.exp_pos _).le] using ht
    refine (Asymptotics.IsBigO.of_bound 1 (Eventually.of_forall fun x ↦ ?_)).trans
      (h1.comp_tendsto (tendsto_norm_cocompact_atTop (E := EuclideanSpace ℝ (Fin 2))))
    dsimp only [f, Function.comp_apply]
    rw [one_mul, Complex.norm_exp, Real.norm_of_nonneg (Real.exp_pos _).le]
    have hre : (-(Real.pi : ℂ) * ((‖x‖ ^ 2 : ℝ) : ℂ)).re = -Real.pi * ‖x‖ ^ 2 := by
      rw [← Complex.ofReal_neg, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hre]
  have hV2 : ∀ K : Set (EuclideanSpace ℝ (Fin 2)), IsCompact K →
      TendstoUniformlyOn
        (fun (s : Finset L) (u : EuclideanSpace ℝ (Fin 2)) ↦ ∑ x ∈ s, ‖f ((x : _) + u)‖)
        (fun u : EuclideanSpace ℝ (Fin 2) ↦ ∑' x : L, ‖f ((x : _) + u)‖) atTop K := by
    intro K hK
    let fc : C(EuclideanSpace ℝ (Fin 2), ℂ) := ⟨f, hcont⟩
    let Kc : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin 2)) := ⟨K, hK⟩
    let M : L → ℝ := fun x ↦ ‖(fc.comp (ContinuousMap.addRight (x : _))).restrict Kc‖
    have hM : Summable M :=
      ZLattice.summable_norm_restrict_translate L fc
        (b := (Module.finrank ℤ L : ℝ) + 1) (by linarith) (hdecay _) Kc
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hhas : Tendsto (fun s : Finset L ↦ ∑ x ∈ s, M x) atTop (𝓝 (∑' x : L, M x)) :=
      hM.hasSum
    rw [Metric.tendsto_atTop] at hhas
    obtain ⟨s₀, hs₀⟩ := hhas ε hε
    refine Filter.eventually_atTop.mpr ⟨s₀, fun s hs u hu ↦ ?_⟩
    have hle : ∀ x : L, ‖f ((x : _) + u)‖ ≤ M x := by
      intro x
      have h1 := ContinuousMap.norm_coe_le_norm
        ((fc.comp (ContinuousMap.addRight (x : _))).restrict Kc) ⟨u, hu⟩
      rw [ContinuousMap.restrict_apply, ContinuousMap.comp_apply, ContinuousMap.coe_addRight] at h1
      dsimp only [fc] at h1
      rw [add_comm] at h1
      exact h1
    have hsu : Summable (fun x : L ↦ ‖f ((x : _) + u)‖) :=
      hM.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hle
    let tail : L → ℝ := fun x ↦ if x ∈ s then 0 else ‖f ((x : _) + u)‖
    let tailM : L → ℝ := fun x ↦ if x ∈ s then 0 else M x
    have htail_s : Summable tail :=
      hsu.of_nonneg_of_le (fun _ ↦ by dsimp [tail]; split_ifs <;> positivity)
        (fun x ↦ by dsimp [tail]; split_ifs <;> simp)
    have htailM_s : Summable tailM :=
      hM.of_nonneg_of_le (fun _ ↦ by dsimp [tailM]; split_ifs <;> positivity)
        (fun x ↦ by dsimp [tailM]; split_ifs <;> [exact norm_nonneg _; exact le_rfl])
    have hdiff_u :
        (∑' x : L, ‖f ((x : _) + u)‖) - ∑ x ∈ s, ‖f ((x : _) + u)‖ = ∑' x : L, tail x := by
      have hfin : Summable (fun x : L ↦ if x ∈ s then ‖f ((x : _) + u)‖ else 0) :=
        summable_of_ne_finset_zero (s := s) fun x hx ↦ ite_eq_right hx
      have hts :
          ∑' x : L, ‖f ((x : _) + u)‖ = (∑ x ∈ s, ‖f ((x : _) + u)‖) + ∑' x : L, tail x := by
        calc
          _ = ∑' x : L, ((if x ∈ s then ‖f ((x : _) + u)‖ else 0) + tail x) := by
                congr 1 with x; dsimp [tail]; split_ifs <;> simp
          _ = (∑' x : L, if x ∈ s then ‖f ((x : _) + u)‖ else 0) + ∑' x : L, tail x :=
                hfin.tsum_add htail_s
          _ = (∑ x ∈ s, ‖f ((x : _) + u)‖) + ∑' x : L, tail x := by
                rw [tsum_eq_sum (s := s) fun x hx ↦ ite_eq_right hx]; simp
      exact sub_eq_of_eq_add' hts
    have hdiff_M : (∑' x : L, M x) - ∑ x ∈ s, M x = ∑' x : L, tailM x := by
      have hfin : Summable (fun x : L ↦ if x ∈ s then M x else 0) :=
        summable_of_ne_finset_zero (s := s) fun x hx ↦ ite_eq_right hx
      have hts : ∑' x : L, M x = (∑ x ∈ s, M x) + ∑' x : L, tailM x := by
        calc
          _ = ∑' x : L, ((if x ∈ s then M x else 0) + tailM x) := by
                congr 1 with x; dsimp [tailM]; split_ifs <;> simp
          _ = (∑' x : L, if x ∈ s then M x else 0) + ∑' x : L, tailM x :=
                hfin.tsum_add htailM_s
          _ = (∑ x ∈ s, M x) + ∑' x : L, tailM x := by
                rw [tsum_eq_sum (s := s) fun x hx ↦ ite_eq_right hx]; simp
      exact sub_eq_of_eq_add' hts
    have hltM := hs₀ s hs
    rw [Real.dist_eq, abs_sub_comm, hdiff_M, abs_of_nonneg (tsum_nonneg fun x ↦ by
      dsimp [tailM]; split_ifs <;> positivity)] at hltM
    rw [Real.dist_eq, hdiff_u, abs_of_nonneg (tsum_nonneg fun x ↦ by
      dsimp [tail]; split_ifs <;> positivity)]
    have htle : ∑' x : L, tail x ≤ ∑' x : L, tailM x :=
      htail_s.tsum_le_tsum
        (fun x ↦ by dsimp [tail, tailM]; split_ifs <;> [exact le_rfl; exact hle x]) htailM_s
    exact lt_of_le_of_lt htle hltM
  have hV3 : Summable (fun w : dualLattice L ↦ ‖𝓕 f w‖) := by
    have _ : DiscreteTopology (dualLattice L) := ZLattice.discreteTopology_dualSubmodule L
    have _ : IsZLattice ℝ (dualLattice L) := ZLattice.isZLattice_dualSubmodule L
    have hF_eq : ∀ w : EuclideanSpace ℝ (Fin 2), 𝓕 f w = f w := by
      intro w
      have h := fourier_gaussian_innerProductSpace (V := EuclideanSpace ℝ (Fin 2)) hpi_re w
      have hdiv : (Real.pi : ℂ) / (Real.pi : ℂ) = 1 :=
        div_self (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)
      have hexp : -(Real.pi : ℂ) ^ 2 * ((‖w‖ : ℂ) ^ 2) / (Real.pi : ℂ) =
          -(Real.pi : ℂ) * ((‖w‖ ^ 2 : ℝ) : ℂ) := by
        have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
        rw [Complex.ofReal_pow]
        field_simp [hpi]
      have hf_fun : f = fun v ↦ Complex.exp (-(Real.pi : ℂ) * (‖v‖ : ℂ) ^ 2) :=
        funext fun v ↦ by simp [f]
      rw [hf_fun, h, hdiv, hexp]
      simp
    let fc : C(EuclideanSpace ℝ (Fin 2), ℂ) := ⟨f, hcont⟩
    let K0 : TopologicalSpace.Compacts (EuclideanSpace ℝ (Fin 2)) := ⟨{0}, isCompact_singleton⟩
    have hM : Summable (fun w : dualLattice L ↦
        ‖(fc.comp (ContinuousMap.addRight (w : _))).restrict K0‖) :=
      ZLattice.summable_norm_restrict_translate (dualLattice L) fc
        (b := (Module.finrank ℤ (dualLattice L) : ℝ) + 1) (by linarith) (hdecay _) K0
    refine hM.of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun w ↦ ?_
    rw [hF_eq]
    have hle := ContinuousMap.norm_coe_le_norm
      ((fc.comp (ContinuousMap.addRight (w : _))).restrict K0)
      ⟨0, Set.mem_singleton (0 : EuclideanSpace ℝ (Fin 2))⟩
    rw [ContinuousMap.restrict_apply, ContinuousMap.comp_apply, ContinuousMap.coe_addRight] at hle
    dsimp only [fc] at hle
    rw [zero_add] at hle
    exact hle
  exact ⟨hcov, hcont, hV1, hV2, hV3, lattice_poisson_summation L f hcont hV1 hV2 hV3⟩

/-- Non-degenerate joint-hypothesis witness for **Theorem 3** (`theorem_3`):
the `[3, 1]` binary repetition code `C` (covolume `4`, `C ≠ ⊥`, `C ≠ ⊤`) at the symmetric
hyperbolic parameters `α = β = (1/2) log (√2 + 1)`, where `e^{-2β} = tanh α = √2 - 1`. -/
theorem witness_theorem_3 :
    let C : TauCeti.LinearCode (ZMod 2) (Fin 3) := TauCeti.repetitionCode (ZMod 2) (Fin 3)
    let α : ℝ := (1 / 2) * Real.log (Real.sqrt 2 + 1)
    C ≠ ⊥ ∧ C ≠ ⊤ ∧
      ZLattice.covolume (constructionA C) = 4 ∧
      Real.exp (-2 * α) = Real.tanh α ∧
      (2 : ℝ) ^ ((Fintype.card (Fin 3) : ℝ) / 2) *
          nuFunction (dualLattice (constructionA C) : Set (EuclideanSpace ℝ (Fin 3)))
            (Real.tanh (α / 2) ^ 2) =
        ZLattice.covolume (constructionA C) *
          (Real.sinh (2 * α)) ^ ((Fintype.card (Fin 3) : ℝ) / 2) *
          nuFunction (constructionA C : Set (EuclideanSpace ℝ (Fin 3)))
            (Real.tanh (α / 2)) := by
  intro C α
  have hbot : C ≠ ⊥ := repetitionCode_ne_bot
  have htop : C ≠ ⊤ := repetitionCode_fin3_ne_top
  have hcard : Nat.card C = 2 := repetitionCode_card
  have hcov : ZLattice.covolume (constructionA C) = 4 := by
    have h45 := card_mul_covolume_constructionA C
    rw [hcard, Fintype.card_fin] at h45
    norm_num at h45
    linarith
  have hαβ : Real.exp (-2 * α) = Real.tanh α := by
    have hpos : 0 < Real.sqrt 2 + 1 := by positivity
    have he2 : Real.exp (2 * α) = Real.sqrt 2 + 1 := by
      have : 2 * α = Real.log (Real.sqrt 2 + 1) := by dsimp [α]; ring
      rw [this, Real.exp_log hpos]
    have hem2 : Real.exp (-2 * α) = Real.sqrt 2 - 1 := by
      have h1 : Real.exp (-2 * α) = (Real.exp (2 * α))⁻¹ := by
        rw [← Real.exp_neg]; congr 1; ring
      rw [h1, he2]
      have hprod : (Real.sqrt 2 + 1) * (Real.sqrt 2 - 1) = 1 := by
        nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
      field_simp [hpos.ne']
      linarith
    have htanh : Real.tanh α = (Real.exp (2 * α) - 1) / (Real.exp (2 * α) + 1) := by
      rw [Real.tanh_eq]
      have h1 : Real.exp α * Real.exp α = Real.exp (2 * α) := by
        rw [← Real.exp_add]; congr 1; ring
      have h2 : Real.exp (-α) * Real.exp α = 1 := by
        rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
      have hd1 : 0 < Real.exp α + Real.exp (-α) := by positivity
      have hd2 : 0 < Real.exp (2 * α) + 1 := by positivity
      rw [div_eq_div_iff hd1.ne' hd2.ne', ← h1]
      have hdiff : (Real.exp α - Real.exp (-α)) * (Real.exp α * Real.exp α + 1) -
          (Real.exp α * Real.exp α - 1) * (Real.exp α + Real.exp (-α)) =
          2 * Real.exp α * (1 - Real.exp (-α) * Real.exp α) := by ring
      rw [h2, sub_self, mul_zero] at hdiff
      linarith
    rw [hem2, htanh, he2]
    have hd : Real.sqrt 2 + 1 + 1 ≠ 0 := by positivity
    field_simp [hd]
    nlinarith [Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  exact ⟨hbot, htop, hcov, hαβ, theorem_3 C hαβ⟩

end Papers.arxiv_2407_20874
