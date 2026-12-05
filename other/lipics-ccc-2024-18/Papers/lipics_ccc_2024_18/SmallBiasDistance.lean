module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Harm Derksen, Peter Ivanov, Chin Ho Lee,
   Emanuele Viola, "Pseudorandomness, Symmetry, Smoothing: I", lipics-ccc-2024-18, DOI:
   https://doi.org/10.4230/LIPIcs.CCC.2024.18. Original paper copyright (c) the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.lipics_ccc_2024_18.Defs

import CslibFrontier.Foundations.BooleanAnalysis.Bonami
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Bias Distance, Hypercube Moment Bounds, and Krawtchouk Averages

This module formalizes the foundational pseudorandomness, distance-to-bounded-uniformity,
and symmetric-function / Krawtchouk results from Derksen, Ivanov, Lee, and Viola (LIPIcs CCC
2024, `doi:10.4230/LIPIcs.CCC.2024.18`) on top of `Papers.«lipics-ccc-2024-18».Defs`.
-/

public section

namespace Papers.lipics_ccc_2024_18

open Cslib Cslib.BitString Finset PaperLib.BooleanFunction
open scoped BigOperators ENNReal

private lemma expect_eq_sum {n : ℕ} (D : PMF (Fin n → Bool)) (f : (Fin n → Bool) → ℝ) :
    expect D f = ∑ x : Fin n → Bool, (D x).toReal * f x := rfl

private lemma prob_eq_expect {n : ℕ} (D : PMF (Fin n → Bool)) (P : (Fin n → Bool) → Prop)
    [DecidablePred P] : prob D P = expect D (fun x ↦ if P x then 1 else 0) := rfl

private lemma tvDist_eq_sum {n : ℕ} (D₁ D₂ : PMF (Fin n → Bool)) :
    tvDist D₁ D₂ = (1 / 2 : ℝ) * ∑ x : Fin n → Bool, |(D₁ x).toReal - (D₂ x).toReal| := rfl

private lemma signSum_eq {n : ℕ} (x : Fin n → Bool) :
    signSum x = ∑ i : Fin n, signVal (x i) := rfl

private lemma hammingWeight_eq {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = (univ.filter fun i : Fin n ↦ x i = true).card := rfl

private lemma krawtchoukBar_eq {n k : ℕ} (x : Fin n → Bool) :
    krawtchoukBar n k x = ∑ S ∈ (univ : Finset (Fin n)).powersetCard k, chi ℝ S x := rfl

/-! ### 1. Degree-k L2-L1 Inequality -/

private lemma l2_le_exp_mul_l1_delta {n k : ℕ} {q : (Fin n → Bool) → ℝ}
    (hq : ∀ S : Finset (Fin n), k < S.card → fourierCoeff q S = 0)
    (hpos : 0 < 𝔼 x, q x ^ 2) {δ : ℝ} (hδ : 0 < δ) :
    Real.sqrt (𝔼 x, q x ^ 2) ≤ (𝔼 x, |q x|) * Real.exp ((k : ℝ) * (2 + δ) / 2) := by
  set r : ℝ := 2 + δ
  set p : ℝ := (1 + δ) / δ
  set p' : ℝ := 1 + δ
  have hpq : p.HolderConjugate p' := Real.holderConjugate_iff.mpr
    ⟨by rw [one_lt_div hδ]; linarith, by simp only [p, p']; field_simp; ring⟩
  have hholder := Real.inner_le_Lp_mul_Lq_of_nonneg (univ : Finset (Fin n → Bool))
    (f := fun x ↦ |q x| ^ (δ / (1 + δ))) (g := fun x ↦ |q x| ^ ((2 + δ) / (1 + δ)))
    hpq (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
  have hfg : ∑ x : Fin n → Bool, |q x| ^ (δ / (1 + δ)) * |q x| ^ ((2 + δ) / (1 + δ)) =
      ∑ x : Fin n → Bool, q x ^ 2 := sum_congr rfl fun x _ ↦ by
    by_cases hx : q x = 0
    · simp [hx, Real.zero_rpow (by positivity : δ / (1 + δ) ≠ 0),
        Real.zero_rpow (by positivity : (2 + δ) / (1 + δ) ≠ 0)]
    · rw [← Real.rpow_add (abs_pos.mpr hx),
        show δ / (1 + δ) + (2 + δ) / (1 + δ) = 2 by field_simp; ring, Real.rpow_two, sq_abs]
  have hf_pow : ∑ x : Fin n → Bool, (|q x| ^ (δ / (1 + δ))) ^ p =
      ∑ x : Fin n → Bool, |q x| := sum_congr rfl fun x _ ↦ by
    rw [← Real.rpow_mul (abs_nonneg _), show δ / (1 + δ) * p = 1 by simp only [p]; field_simp,
      Real.rpow_one]
  have hg_pow : ∑ x : Fin n → Bool, (|q x| ^ ((2 + δ) / (1 + δ))) ^ p' =
      ∑ x : Fin n → Bool, |q x| ^ r := sum_congr rfl fun x _ ↦ by
    rw [← Real.rpow_mul (abs_nonneg _),
      show (2 + δ) / (1 + δ) * p' = r by simp only [p', r]; field_simp]
  rw [hfg, hf_pow, hg_pow] at hholder
  set N : ℝ := (Fintype.card (Fin n → Bool) : ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hE (g : (Fin n → Bool) → ℝ) : 𝔼 x, g x = N⁻¹ * ∑ x, g x := by
    rw [Fintype.expect_eq_sum_div_card, div_eq_inv_mul]
  have hholderE : 𝔼 x, q x ^ 2 ≤
      (𝔼 x, |q x|) ^ (δ / (1 + δ)) * (𝔼 x, |q x| ^ r) ^ (1 / (1 + δ)) := by
    rw [hE]
    refine (mul_le_mul_of_nonneg_left hholder (inv_nonneg.mpr hN.le)).trans_eq ?_
    rw [show 1 / p = δ / (1 + δ) by simp only [p]; field_simp, show 1 / p' = 1 / (1 + δ) from rfl,
      hE, hE, Real.mul_rpow (inv_nonneg.mpr hN.le) (by positivity),
      Real.mul_rpow (inv_nonneg.mpr hN.le) (by positivity)]
    have hNpow : N⁻¹ ^ (δ / (1 + δ)) * N⁻¹ ^ (1 / (1 + δ)) = N⁻¹ := by
      rw [← Real.rpow_add (inv_pos.mpr hN),
        show δ / (1 + δ) + 1 / (1 + δ) = 1 by field_simp; ring, Real.rpow_one]
    calc N⁻¹ * ((∑ x, |q x|) ^ (δ / (1 + δ)) * (∑ x, |q x| ^ r) ^ (1 / (1 + δ)))
        = (N⁻¹ ^ (δ / (1 + δ)) * N⁻¹ ^ (1 / (1 + δ))) * _ := by rw [hNpow]
      _ = _ := by ring
  have hbon' : lpNorm r q ≤ (1 + δ) ^ ((k : ℝ) / 2) * lpNorm 2 q := by
    refine (lpNorm_le_sqrt_pow_mul_lpNorm_two_of_fourierCoeff_eq_zero (by linarith : 2 ≤
      r) hq).trans_eq ?_
    rw [show r - 1 = 1 + δ by simp only [r]; ring, Real.sqrt_eq_rpow,
      ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    congr 2; ring
  have hr_le : (𝔼 x, |q x| ^ r) ^ (1 / (1 + δ)) ≤
      (1 + δ) ^ ((k : ℝ) * r / (2 * (1 + δ))) * lpNorm 2 q ^ (r / (1 + δ)) := by
    rw [show (𝔼 x, |q x| ^ r) ^ (1 / (1 + δ)) = lpNorm r q ^ (r / (1 + δ)) by
      rw [← lpNorm_rpow (by linarith : r ≠ 0), ← Real.rpow_mul (lpNorm_nonneg _ _)]; congr 1; ring]
    refine (Real.rpow_le_rpow (lpNorm_nonneg _ _) hbon' (by positivity)).trans_eq ?_
    rw [Real.mul_rpow (by positivity) (lpNorm_nonneg _ _), ← Real.rpow_mul (by positivity)]
    congr 1; congr 1; field_simp
  have hL2_pos : 0 < lpNorm 2 q := by rw [lpNorm_two]; exact Real.sqrt_pos.mpr hpos
  have hstep : lpNorm 2 q ^ (δ / (1 + δ)) ≤
      (𝔼 x, |q x|) ^ (δ / (1 + δ)) * (1 + δ) ^ ((k : ℝ) * r / (2 * (1 + δ))) := by
    have h1 := hholderE.trans (mul_le_mul_of_nonneg_left hr_le (by positivity))
    rw [show 𝔼 x, q x ^ 2 = lpNorm 2 q ^ (δ / (1 + δ)) * lpNorm 2 q ^ (r / (1 + δ)) by
      rw [← Real.rpow_add hL2_pos, show δ / (1 + δ) + r / (1 + δ) = 2 by
        simp only [r]; field_simp; ring, Real.rpow_two, lpNorm_two_sq]] at h1
    exact le_of_mul_le_mul_right (h1.trans_eq (by ring)) (Real.rpow_pos_of_pos hL2_pos _)
  have hfinal := Real.rpow_le_rpow (by positivity) hstep (by positivity : 0 ≤ (1 + δ) / δ)
  rw [← Real.rpow_mul (lpNorm_nonneg _ _), show δ / (1 + δ) * ((1 + δ) / δ) = 1 by field_simp,
    Real.rpow_one, Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_mul (expect_nonneg fun _ _ ↦ abs_nonneg _),
    show δ / (1 + δ) * ((1 + δ) / δ) = 1 by field_simp, Real.rpow_one,
    ← Real.rpow_mul (by positivity),
    show (k : ℝ) * r / (2 * (1 + δ)) * ((1 + δ) / δ) = (k : ℝ) * (2 + δ) / (2 * δ) by
      simp only [r]; field_simp] at hfinal
  have hexp_le : (1 + δ) ^ ((k : ℝ) * (2 + δ) / (2 * δ)) ≤
      Real.exp ((k : ℝ) * (2 + δ) / 2) := by
    have h1 : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
    refine (Real.rpow_le_rpow (by positivity) h1 (by positivity)).trans_eq ?_
    rw [← Real.exp_mul, show δ * ((k : ℝ) * (2 + δ) / (2 * δ)) = (k : ℝ) * (2 + δ) / 2 by
      field_simp]
  rw [← lpNorm_two]
  exact hfinal.trans (mul_le_mul_of_nonneg_left hexp_le (expect_nonneg fun _ _ ↦ abs_nonneg _))

/-- Degree-$k$ $L_2$-$L_1$ inequality on the Boolean hypercube: if $q$ has Fourier degree
at most $k$, then $\|q\|_2 \le e^k \|q\|_1$. -/
theorem l2_le_exp_mul_l1_of_deg_le {n k : ℕ} {q : (Fin n → Bool) → ℝ}
    (hq : ∀ S : Finset (Fin n), k < S.card → fourierCoeff q S = 0) :
    Real.sqrt (𝔼 x, q x ^ 2) ≤ Real.exp (k : ℝ) * 𝔼 x, |q x| := by
  have hnn : 0 ≤ 𝔼 x, q x ^ 2 := expect_nonneg fun _ _ ↦ sq_nonneg _
  rcases hnn.eq_or_lt with h0 | hpos
  · rw [← h0, Real.sqrt_zero]
    exact mul_nonneg (Real.exp_pos _).le (expect_nonneg fun _ _ ↦ abs_nonneg _)
  · have hc : Continuous (fun δ : ℝ ↦ (𝔼 x, |q x|) * Real.exp ((k : ℝ) * (2 + δ) / 2)) := by
      fun_prop
    have htend : Filter.Tendsto (fun δ : ℝ ↦ (𝔼 x, |q x|) * Real.exp ((k : ℝ) * (2 + δ) / 2))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds ((𝔼 x, |q x|) * Real.exp (k : ℝ))) := by
      simpa using (hc.continuousWithinAt (x := (0 : ℝ)) (s := Set.Ioi 0)).tendsto
    have hev : ∀ᶠ δ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
        Real.sqrt (𝔼 x, q x ^ 2) ≤ (𝔼 x, |q x|) * Real.exp ((k : ℝ) * (2 + δ) / 2) :=
      eventually_nhdsWithin_of_forall fun _ hδ ↦ l2_le_exp_mul_l1_delta hq hpos hδ
    linarith [ge_of_tendsto htend hev, mul_comm (Real.exp (k : ℝ)) (𝔼 x, |q x|)]

/-! ### 2. Lemma 2 (O'Donnell-Zhao Theorem 1.1) and Lemma 8 (Disproof + Repair) -/

private noncomputable def tvFn {n : ℕ} (μ : PMF (Fin n → Bool))
    (v : (Fin n → Bool) → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : Fin n → Bool, |(μ x).toReal - v x|

private def simplexSet (n : ℕ) : Set ((Fin n → Bool) → ℝ) :=
  { v | (∀ x, 0 ≤ v x) ∧ ∑ x, v x = 1 }

private lemma convex_simplexSet (n : ℕ) : Convex ℝ (simplexSet n) := by
  rintro u hu v hv a b ha hb hab
  refine ⟨fun x ↦ add_nonneg (mul_nonneg ha (hu.1 x)) (mul_nonneg hb (hv.1 x)), ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
    hu.2, hv.2, mul_one, hab]

private lemma isCompact_simplexSet (n : ℕ) : IsCompact (simplexSet n) := by
  have hsub : simplexSet n ⊆ Set.pi Set.univ fun _ ↦ Set.Icc (0 : ℝ) 1 := fun v hv x _ ↦
    ⟨hv.1 x, (Finset.single_le_sum (fun y _ ↦ hv.1 y) (mem_univ x)).trans_eq hv.2⟩
  have h1 : IsClosed { v : (Fin n → Bool) → ℝ | ∀ x, 0 ≤ v x } := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun x ↦ isClosed_le continuous_const (continuous_apply x)
  have h2 : IsClosed { v : (Fin n → Bool) → ℝ | ∑ x, v x = 1 } :=
    isClosed_eq (by fun_prop) continuous_const
  exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset (h1.inter h2) hsub

private def kWiseSet (n k : ℕ) : Set ((Fin n → Bool) → ℝ) :=
  { v | v ∈ simplexSet n ∧
    ∀ S : Finset (Fin n), 0 < S.card → S.card ≤ k → ∑ x, v x * chi ℝ S x = 0 }

private lemma uniform_mem_kWiseSet (n k : ℕ) :
    (fun x ↦ (uniformPMF n x).toReal) ∈ kWiseSet n k := by
  refine ⟨⟨fun _ ↦ ENNReal.toReal_nonneg, sum_pmf_toReal (uniformPMF n)⟩, fun S hS _ ↦ ?_⟩
  have hexp : expect (uniformPMF n) (chi ℝ S) = 0 := by
    rw [expect_uniformPMF, expect_chi, ite_eq_right_iff.mpr fun h ↦
      absurd h (Finset.card_pos.mp hS).ne_empty]
  rwa [expect_eq_sum] at hexp

private lemma convex_kWiseSet (n k : ℕ) : Convex ℝ (kWiseSet n k) := by
  rintro u hu v hv a b ha hb hab
  refine ⟨convex_simplexSet n hu.1 hv.1 ha hb hab, fun S hS1 hSk ↦ ?_⟩
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, add_mul, Finset.sum_add_distrib,
    mul_assoc, ← Finset.mul_sum, hu.2 S hS1 hSk, hv.2 S hS1 hSk, mul_zero, add_zero]

private lemma isCompact_kWiseSet (n k : ℕ) : IsCompact (kWiseSet n k) := by
  have h3 : IsClosed { v : (Fin n → Bool) → ℝ |
      ∀ S : Finset (Fin n), 0 < S.card → S.card ≤ k → ∑ x, v x * chi ℝ S x = 0 } := by
    simp_rw [Set.ofPred_forall]
    exact isClosed_iInter fun S ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_eq (by fun_prop) continuous_const
  exact (isCompact_simplexSet n).of_isClosed_subset
    ((isCompact_simplexSet n).isClosed.inter h3) (fun _ hv ↦ hv.1)

private lemma exists_min_tvDist_kWiseUniform {n : ℕ} (k : ℕ) (μ : PMF (Fin n → Bool)) :
    ∃ D' : PMF (Fin n → Bool), IsKWiseUniform D' k ∧
      ∀ v ∈ kWiseSet n k, tvDist μ D' ≤ tvFn μ v := by
  have hcont : Continuous (tvFn μ) := by unfold tvFn; fun_prop
  obtain ⟨v₀, hv₀_mem, hv₀_min⟩ := (isCompact_kWiseSet n k).exists_isMinOn
    ⟨_, uniform_mem_kWiseSet n k⟩ hcont.continuousOn
  let D' : PMF (Fin n → Bool) := PMF.ofFintype (fun x ↦ ENNReal.ofReal (v₀ x)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hv₀_mem.1.1 x), hv₀_mem.1.2, ENNReal.ofReal_one]
  have hD'_toReal : ∀ x, (D' x).toReal = v₀ x := fun x ↦ by
    simp [D', ENNReal.toReal_ofReal (hv₀_mem.1.1 x)]
  refine ⟨D', fun S hS1 hSk ↦ by
    rw [expect_eq_sum]; simp_rw [hD'_toReal, hv₀_mem.2 S hS1 hSk, abs_zero]; exact le_rfl,
    fun v hv ↦ by
    rw [tvDist_eq_sum]; simp_rw [hD'_toReal]; exact hv₀_min hv⟩

private lemma exists_test_of_tvDist_pos {n k : ℕ} {μ : PMF (Fin n → Bool)}
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v ∈ kWiseSet n k, d ≤ tvFn μ v) :
    ∃ f : (Fin n → Bool) → ℝ, (∀ x, 0 ≤ f x ∧ f x ≤ 1) ∧
      ∀ v ∈ kWiseSet n k, expect μ f - ∑ x, v x * f x ≥ d := by
  let B : Set ((Fin n → Bool) → ℝ) := { v | tvFn μ v < d }
  have hcont : Continuous (tvFn μ) := by unfold tvFn; fun_prop
  have hB_conv : Convex ℝ B := by
    rintro u hu v hv a b ha hb hab
    change tvFn μ u < d at hu; change tvFn μ v < d at hv; change tvFn μ (a • u + b • v) < d
    have htri : tvFn μ (a • u + b • v) ≤ a * tvFn μ u + b * tvFn μ v := by
      unfold tvFn
      calc (1 / 2 : ℝ) * ∑ x, |(μ x).toReal - (a * u x + b * v x)|
          ≤ (1 / 2 : ℝ) * ∑ x, (a * |(μ x).toReal - u x| + b * |(μ x).toReal - v x|) := by
            refine mul_le_mul_of_nonneg_left (sum_le_sum fun x _ ↦ ?_) (by norm_num)
            rw [show (μ x).toReal - (a * u x + b * v x) =
              a * ((μ x).toReal - u x) + b * ((μ x).toReal - v x) by
              calc (μ x).toReal - (a * u x + b * v x) =
                    (a + b) * (μ x).toReal - (a * u x + b * v x) := by rw [hab, one_mul]
                _ = _ := by ring]
            exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha,
              abs_of_nonneg hb])
        _ = a * ((1 / 2 : ℝ) * ∑ x, |(μ x).toReal - u x|) +
            b * ((1 / 2 : ℝ) * ∑ x, |(μ x).toReal - v x|) := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]; ring
    by_cases ha0 : a = 0
    · subst ha0; rw [zero_add] at hab; subst hab; linarith
    · have := mul_lt_mul_of_pos_left hu (lt_of_le_of_ne ha (Ne.symm ha0))
      have := mul_le_mul_of_nonneg_left hv.le hb
      nlinarith
  obtain ⟨L, _, hB_lt, hU_ge⟩ := geometric_hahn_banach_open hB_conv
    (isOpen_lt hcont continuous_const) (convex_kWiseSet n k)
    (Set.disjoint_left.mpr fun v hvB hvU ↦ not_lt_of_ge (hmin v hvU) hvB)
  let c : (Fin n → Bool) → ℝ := fun x ↦ L (Pi.single x (1 : ℝ))
  have hL_eq : ∀ v : (Fin n → Bool) → ℝ, L v = ∑ x, c x * v x := fun v ↦ by
    have hv : v = ∑ x : Fin n → Bool, v x • Pi.single x (1 : ℝ) := by
      ext y; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hv]
    rw [map_sum]; exact sum_congr rfl fun x _ ↦ by rw [map_smul, smul_eq_mul, mul_comm]
  have hμ_mem : (fun x ↦ (μ x).toReal) ∈ B := by
    change tvFn μ (fun x ↦ (μ x).toReal) < d; simpa [tvFn] using hd
  let M : ℝ := univ.sup' univ_nonempty fun x ↦ |c x|
  have hM_ge : ∀ x, |c x| ≤ M := fun x ↦ le_sup' (fun y ↦ |c y|) (mem_univ x)
  obtain ⟨x₀, _, hx₀⟩ := exists_mem_eq_sup' univ_nonempty (fun x ↦ |c x|)
  have hM_pos : 0 < M := by
    obtain ⟨v₀, hv₀⟩ := (⟨_, uniform_mem_kWiseSet n k⟩ : (kWiseSet n k).Nonempty)
    have hlt := (hB_lt _ hμ_mem).trans_le (hU_ge _ hv₀)
    rw [hL_eq, hL_eq] at hlt
    by_contra hle
    have hM0 : M = 0 := le_antisymm (not_lt.mp hle) (le_trans (abs_nonneg _) (hM_ge x₀))
    have hc0 : ∀ x, c x = 0 := fun x ↦ abs_eq_zero.mp
      (le_antisymm ((hM_ge x).trans_eq hM0) (abs_nonneg _))
    simp [hc0] at hlt
  have hgap : ∀ v ∈ kWiseSet n k, L (fun x ↦ (μ x).toReal) + 2 * d * M ≤ L v := fun v hv ↦ by
    refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    set t : ℝ := min d (ε / (2 * M))
    have ht_pos : 0 < t := lt_min hd (by positivity)
    set δ : ℝ := 2 * d - t
    have hδ_pos : 0 < δ := by linarith [min_le_left d (ε / (2 * M))]
    let s₀ : ℝ := if 0 ≤ c x₀ then 1 else -1
    have hs₀_abs : |s₀| = 1 := by by_cases h : 0 ≤ c x₀ <;> simp [s₀, h]
    have hs₀_mul : s₀ * c x₀ = M := by
      rw [show M = |c x₀| from hx₀]
      by_cases h : 0 ≤ c x₀
      · simp [s₀, h, abs_of_nonneg h]
      · simp [s₀, h, abs_of_neg (lt_of_not_ge h)]
    let a : (Fin n → Bool) → ℝ := (fun x ↦ (μ x).toReal) + (δ * s₀) • Pi.single x₀ (1 : ℝ)
    have ha_tv : tvFn μ a = δ / 2 := by
      unfold tvFn
      have hterm : ∀ x : Fin n → Bool, |(μ x).toReal - a x| = if x = x₀ then δ else 0 := fun x ↦ by
        by_cases hx : x = x₀
        · subst hx; simp [a, abs_mul, hs₀_abs, abs_of_pos hδ_pos]
        · simp [a, hx]
      simp only [hterm, Finset.sum_ite_eq', mem_univ, ↓reduceIte]; ring
    have hLa : L a < L v :=
      (hB_lt a (by change tvFn μ a < d; rw [ha_tv]; linarith)).trans_le (hU_ge v hv)
    have hLa_eq : L a = L (fun x ↦ (μ x).toReal) + δ * M := by
      simp only [a, map_add, map_smul, smul_eq_mul]
      have hc0 : L (Pi.single x₀ (1 : ℝ)) = c x₀ := rfl
      rw [hc0, mul_assoc, hs₀_mul]
    have hrem : t * M ≤ ε / 2 :=
      (mul_le_mul_of_nonneg_right (min_le_right d (ε / (2 * M))) hM_pos.le).trans_eq (by field_simp)
    linarith
  refine ⟨fun x ↦ (M - c x) / (2 * M), fun x ↦ ?_, fun v hv ↦ ?_⟩
  · have hcx := abs_le.mp (hM_ge x)
    exact ⟨div_nonneg (by linarith) (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩
  · have hsum_eq : ∀ w : (Fin n → Bool) → ℝ, ∑ x, w x = 1 →
        ∑ x, w x * ((M - c x) / (2 * M)) = (M - L w) / (2 * M) := fun w hw ↦ by
      rw [hL_eq]
      simp_rw [sub_div, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw, one_mul,
        ← mul_div_assoc, ← Finset.sum_div, mul_comm _ (c _)]
    rw [expect_eq_sum, hsum_eq _ (sum_pmf_toReal μ), hsum_eq v hv.1.2, ← sub_div, ge_iff_le,
      le_div_iff₀ (by positivity)]
    linarith [hgap v hv]

private lemma exists_deg_le_poly_of_tvDist_pos {n k : ℕ} {μ : PMF (Fin n → Bool)}
    {d : ℝ} (hd : 0 < d) (hmin : ∀ v ∈ kWiseSet n k, d ≤ tvFn μ v) {η : ℝ} (hη : 0 < η) :
    ∃ q : (Fin n → Bool) → ℝ,
      (∀ S : Finset (Fin n), k < S.card → fourierCoeff q S = 0) ∧
      (∀ x, 0 < q x) ∧ (𝔼 x, |q x| ≤ 1 + η) ∧
      d - η ≤ ∑ S ∈ univ.filter (fun S : Finset (Fin n) ↦ 0 < S.card ∧ S.card ≤ k),
        fourierCoeff q S * expect μ (chi ℝ S) := by
  classical
  obtain ⟨f, hf_rng, hf_gap⟩ := exists_test_of_tvDist_pos hd hmin
  let M : ℝ := expect μ f - d
  have hM_le1 : M ≤ 1 := by
    have := (expect_mono μ fun x ↦ (hf_rng x).2).trans_eq (expect_const μ 1); linarith
  let F := (Finset (Fin n) → ℝ) × ℝ
  let Φ : ((Fin n → Bool) → ℝ) →L[ℝ] F :=
    { toFun := fun v ↦
        (fun S ↦ if 0 < S.card ∧ S.card ≤ k then ∑ x, v x * chi ℝ S x else 0, ∑ x, v x * f x)
      map_add' := fun u v ↦ Prod.ext (funext fun S ↦ by
        change (if 0 < S.card ∧ S.card ≤ k then ∑ x, (u x + v x) * chi ℝ S x else 0) =
          (if 0 < S.card ∧ S.card ≤ k then ∑ x, u x * chi ℝ S x else 0) +
            (if 0 < S.card ∧ S.card ≤ k then ∑ x, v x * chi ℝ S x else 0)
        split_ifs <;> simp [add_mul, Finset.sum_add_distrib]) (by
        change ∑ x, (u x + v x) * f x = (∑ x, u x * f x) + ∑ x, v x * f x
        simp [add_mul, Finset.sum_add_distrib])
      map_smul' := fun c v ↦ Prod.ext (funext fun S ↦ by
        change (if 0 < S.card ∧ S.card ≤ k then ∑ x, (c * v x) * chi ℝ S x else 0) =
          c * (if 0 < S.card ∧ S.card ≤ k then ∑ x, v x * chi ℝ S x else 0)
        split_ifs <;> simp [mul_assoc, ← Finset.mul_sum]) (by
        change ∑ x, (c * v x) * f x = c * ∑ x, v x * f x
        simp [mul_assoc, ← Finset.mul_sum])
      cont := continuous_prodMk.mpr ⟨continuous_pi fun S ↦ by
        by_cases h : 0 < S.card ∧ S.card ≤ k
        · simp only [h, and_self, ↓reduceIte]; fun_prop
        · simp only [h, ↓reduceIte]; fun_prop, by fun_prop⟩ }
  let K : Set F := Φ '' simplexSet n
  let p : F := (0, M + η)
  have hp_notMem : p ∉ K := by
    rintro ⟨v, hv_Δ, hv_eq⟩
    have hv_kw : v ∈ kWiseSet n k := ⟨hv_Δ, fun S hS1 hSk ↦ by
      have h1 := congr_fun (congr_arg Prod.fst hv_eq) S
      change (if 0 < S.card ∧ S.card ≤ k then ∑ x, v x * chi ℝ S x else 0) = 0 at h1
      rwa [ite_eq_left_iff.mpr (fun h ↦ absurd ⟨hS1, hSk⟩ h)] at h1⟩
    have hf_eq : ∑ x, v x * f x = M + η := congr_arg Prod.snd hv_eq
    linarith [hf_gap v hv_kw]
  obtain ⟨Ψ, u₁, u₂, hK_lt, hu12, hp_gt⟩ := geometric_hahn_banach_compact_closed
    ((convex_simplexSet n).linear_image Φ.toLinearMap) ((isCompact_simplexSet n).image Φ.continuous)
    (convex_singleton p) isClosed_singleton (Set.disjoint_singleton_right.mpr hp_notMem)
  have hu_lt_p : u₁ < Ψ p := hu12.trans (hp_gt p rfl)
  let a : Finset (Fin n) → ℝ := fun S ↦ Ψ (Pi.single S (1 : ℝ), 0)
  let b : ℝ := Ψ (0, 1)
  have hΨ_eq : ∀ y : F, Ψ y = (∑ S : Finset (Fin n), a S * y.1 S) + b * y.2 := by
    rintro ⟨w, t⟩
    have hw_eq : w = ∑ S : Finset (Fin n), w S • Pi.single S (1 : ℝ) := by
      ext S; simp [Finset.sum_apply, Pi.single_apply]
    let Ψ₁ : (Finset (Fin n) → ℝ) →ₗ[ℝ] ℝ :=
      { toFun := fun v ↦ Ψ (v, 0)
        map_add' := fun u v ↦ by rw [← map_add]; exact congrArg Ψ (Prod.ext rfl (add_zero 0).symm)
        map_smul' := fun c v ↦ by
          rw [← map_smul]; exact congrArg Ψ (Prod.ext rfl (smul_zero c).symm) }
    have hsplit : Ψ (w, t) = Ψ₁ w + t * b := by
      have hpt : (w, t) = (w, 0) + t • ((0 : Finset (Fin n) → ℝ), 1) := by ext <;> simp
      rw [hpt, map_add, map_smul, smul_eq_mul]; rfl
    rw [hsplit]; conv_lhs => rw [hw_eq, map_sum]
    rw [mul_comm t b]; congr 1
    exact sum_congr rfl fun S _ ↦ by
      have hmk : (w S • Pi.single S (1 : ℝ), (0 : ℝ)) = w S • (Pi.single S (1 : ℝ), (0 : ℝ)) :=
        Prod.ext rfl (smul_zero (w S)).symm
      change Ψ (w S • Pi.single S (1 : ℝ), 0) = a S * w S
      rw [hmk, map_smul, smul_eq_mul, mul_comm]
  have hb_pos : 0 < b := by
    have hU_kw := uniform_mem_kWiseSet n k
    have hU_eq : Φ (fun x ↦ (uniformPMF n x).toReal) = (0, expect (uniformPMF n) f) := by
      ext S
      · change (if 0 < S.card ∧ S.card ≤ k then
            ∑ x, (uniformPMF n x).toReal * chi ℝ S x else 0) = 0
        split_ifs with hS <;> [exact hU_kw.2 S hS.1 hS.2; rfl]
      · exact (expect_eq_sum (uniformPMF n) f).symm
    have h1 : Ψ (Φ (fun x ↦ (uniformPMF n x).toReal)) < Ψ p :=
      (hK_lt _ ⟨_, hU_kw.1, rfl⟩).trans hu_lt_p
    rw [hU_eq, hΨ_eq, hΨ_eq] at h1
    have hM_unif : expect (uniformPMF n) f ≤ M := by
      have := hf_gap _ hU_kw
      rw [expect_eq_sum]; dsimp only [M]; linarith
    exact pos_of_mul_pos_left (by linarith) (by linarith : 0 ≤ (M + η) - expect (uniformPMF n) f)
  let u : ℝ := u₁ / b
  have hu_lt_M : u < M + η := by
    rw [div_lt_iff₀ hb_pos]
    have h2 : Ψ p = b * (M + η) := by rw [hΨ_eq]; simp [p, b]
    linarith
  let band : Finset (Finset (Fin n)) := univ.filter fun S ↦ 0 < S.card ∧ S.card ≤ k
  let coeffQ : Finset (Fin n) → ℝ := fun S ↦
    if S = ∅ then u else if S ∈ band then -(a S / b) else 0
  let q : (Fin n → Bool) → ℝ := fun x ↦ ∑ S : Finset (Fin n), coeffQ S * chi ℝ S x
  have hq_fc : ∀ S, fourierCoeff q S = coeffQ S := fun S ↦ fourierCoeff_sum_mul_chi coeffQ S
  have hq_deg : ∀ S : Finset (Fin n), k < S.card → fourierCoeff q S = 0 := fun S hS ↦ by
    rw [hq_fc]
    have hne : S ≠ ∅ := by intro h; subst h; simp at hS
    have hnb : S ∉ band := fun h ↦ absurd (mem_filter.mp h).2.2 (not_le.mpr hS)
    simp [coeffQ, hne, hnb]
  have hq_gt_f : ∀ x, f x < q x := fun x ↦ by
    let vx : (Fin n → Bool) → ℝ := Pi.single x (1 : ℝ)
    have hx_mem : vx ∈ simplexSet n := ⟨fun y ↦ by
      by_cases hy : y = x <;> simp [vx, hy], by simp [vx]⟩
    have hx_lt : Ψ (Φ vx) < u₁ := hK_lt _ ⟨_, hx_mem, rfl⟩
    have hsum_vx : ∀ g : (Fin n → Bool) → ℝ, ∑ y, vx y * g y = g x := fun g ↦ by
      simp [vx, Pi.single_apply]
    have hΦx_1 : ∀ S, (Φ vx).1 S = if 0 < S.card ∧ S.card ≤ k then chi ℝ S x else 0 := fun S ↦ by
      change (if 0 < S.card ∧ S.card ≤ k then ∑ y, vx y * chi ℝ S y else 0) = _
      rw [hsum_vx]
    have hΦx_2 : (Φ vx).2 = f x := hsum_vx f
    rw [hΨ_eq, hΦx_2] at hx_lt
    have hsum_band : ∑ S : Finset (Fin n), a S * (Φ vx).1 S = ∑ S ∈ band, a S * chi ℝ S x := by
      rw [← Finset.sum_subset (subset_univ band) fun S _ hS ↦ by
        rw [hΦx_1, ite_eq_right_iff.mpr (fun h ↦ absurd (mem_filter.mpr ⟨mem_univ S, h⟩) hS),
          mul_zero]]
      exact sum_congr rfl fun S hS ↦ by
        rw [hΦx_1, ite_eq_left_iff.mpr (fun h ↦ absurd (mem_filter.mp hS).2 h)]
    rw [hsum_band] at hx_lt
    have hdiv' : ((∑ S ∈ band, a S * chi ℝ S x) + b * f x) / b < u :=
      (div_lt_iff₀ hb_pos).mpr (by rwa [div_mul_cancel₀ _ hb_pos.ne'])
    have hdiv : (∑ S ∈ band, (a S / b) * chi ℝ S x) + f x < u := by
      refine lt_of_eq_of_lt ?_ hdiv'
      rw [add_div, Finset.sum_div, mul_div_cancel_left₀ _ hb_pos.ne']
      congr 1; exact sum_congr rfl fun S _ ↦ by rw [mul_div_right_comm]
    have hq_exp : q x = u - ∑ S ∈ band, (a S / b) * chi ℝ S x := by
      unfold q
      rw [← Finset.add_sum_erase _ _ (mem_univ (∅ : Finset (Fin n)))]
      simp only [coeffQ, ↓reduceIte, chi_empty, mul_one]
      have hband_sub : band ⊆ univ.erase ∅ := fun S hS ↦
        mem_erase.mpr ⟨(Finset.card_pos.mp (mem_filter.mp hS).2.1).ne_empty, mem_univ S⟩
      have hsub : ∑ S ∈ univ.erase ∅,
          (if S = ∅ then u else if S ∈ band then -(a S / b) else 0) * chi ℝ S x =
          -∑ S ∈ band, (a S / b) * chi ℝ S x := by
        rw [← Finset.sum_neg_distrib, ← Finset.sum_subset hband_sub]
        · exact sum_congr rfl fun S hS ↦ by
            have hne : S ≠ ∅ := (Finset.card_pos.mp (mem_filter.mp hS).2.1).ne_empty
            simp [hne, hS, neg_mul]
        · intro S hS1 hS2; simp [(mem_erase.mp hS1).1, hS2]
      linarith
    linarith
  have hq_pos : ∀ x, 0 < q x := fun x ↦ lt_of_le_of_lt (hf_rng x).1 (hq_gt_f x)
  have hq_l1 : 𝔼 x, |q x| ≤ 1 + η := by
    rw [expect_congr rfl fun x _ ↦ abs_of_pos (hq_pos x), ← fourierCoeff_empty, hq_fc]
    simp only [coeffQ, ↓reduceIte]; linarith
  have hq_dual : d - η ≤ ∑ S ∈ band, fourierCoeff q S * expect μ (chi ℝ S) := by
    have hμ_lt : expect μ f < expect μ q := by
      rw [expect_eq_sum, expect_eq_sum]
      refine Finset.sum_lt_sum (fun x _ ↦ mul_le_mul_of_nonneg_left (hq_gt_f x).le
        ENNReal.toReal_nonneg) ?_
      have hne : ∃ x : Fin n → Bool, 0 < (μ x).toReal := by
        by_contra h0; push Not at h0
        linarith [sum_pmf_toReal μ, sum_eq_zero (s := (univ : Finset (Fin n → Bool)))
          fun x _ ↦ le_antisymm (h0 x) ENNReal.toReal_nonneg]
      obtain ⟨x, hx⟩ := hne
      exact ⟨x, mem_univ x, mul_lt_mul_of_pos_left (hq_gt_f x) hx⟩
    have hsum_eq : expect μ q - u = ∑ S ∈ band, fourierCoeff q S * expect μ (chi ℝ S) := by
      rw [expect_eq_sum_fourierCoeff, ← Finset.add_sum_erase _ _ (mem_univ (∅ : Finset (Fin n)))]
      have h0 : fourierCoeff q ∅ * expect μ (chi ℝ ∅) = u := by
        have hchi0 : expect μ (chi ℝ ∅) = 1 := by
          rw [show chi ℝ (∅ : Finset (Fin n)) = fun _ ↦ 1 from funext chi_empty]
          exact expect_const μ 1
        simp only [hq_fc, hchi0, mul_one, coeffQ, ↓reduceIte]
      rw [h0, add_sub_cancel_left]
      have hband_sub : band ⊆ univ.erase ∅ := fun S hS ↦
        mem_erase.mpr ⟨(Finset.card_pos.mp (mem_filter.mp hS).2.1).ne_empty, mem_univ S⟩
      refine (Finset.sum_subset hband_sub fun S hS1 hS2 ↦ ?_).symm
      rw [hq_fc]; simp only [coeffQ]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (mem_erase.mp hS1).1),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hS2), zero_mul]
    linarith
  exact ⟨q, hq_deg, hq_pos, hq_l1, hq_dual⟩

private lemma exists_kWiseUniform_tvDist_le_of_bias_rho {n k : ℕ} (μ : PMF (Fin n → Bool))
    {ε ρ : ℝ} (hk1 : 1 ≤ k) (hkn : k ≤ n) (hε : 0 ≤ ε) (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1)
    (hguard : (k : ℝ) ≤ ρ * (n : ℝ))
    (hμ : ∀ S : Finset (Fin n), 0 < S.card → S.card ≤ k → |expect μ (chi ℝ S)| ≤ ρ ^ S.card * ε) :
    ∃ D' : PMF (Fin n → Bool),
      IsKWiseUniform D' k ∧
        tvDist μ D' ≤ (Real.exp 3 * ρ * (n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2) * ε := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (lt_of_lt_of_le hk1 hkn)
  have hchoose : ∑ j ∈ Icc 1 k, (n.choose j : ℝ) * ρ ^ j ≤
      (Real.exp 1 * ρ * (n : ℝ) / (k : ℝ)) ^ k := by
    have hle1 : (k : ℝ) / (ρ * (n : ℝ)) ≤ 1 := (div_le_one (by positivity)).mpr hguard
    have h1 : ((k : ℝ) / (ρ * (n : ℝ))) ^ k * ∑ j ∈ Icc 1 k, (n.choose j : ℝ) * ρ ^ j ≤
        ∑ j ∈ Icc 1 k, (n.choose j : ℝ) * ((k : ℝ) / (n : ℝ)) ^ j := by
      rw [Finset.mul_sum]
      refine sum_le_sum fun j hj ↦ ?_
      calc ((k : ℝ) / (ρ * (n : ℝ))) ^ k * ((n.choose j : ℝ) * ρ ^ j)
          ≤ ((k : ℝ) / (ρ * (n : ℝ))) ^ j * ((n.choose j : ℝ) * ρ ^ j) :=
            mul_le_mul_of_nonneg_right
              (pow_le_pow_of_le_one (by positivity) hle1 (mem_Icc.mp hj).2) (by positivity)
        _ = (n.choose j : ℝ) * ((k : ℝ) / (n : ℝ)) ^ j := by
            rw [div_pow, div_pow, mul_pow]; field_simp
    have h2 : ∑ j ∈ Icc 1 k, (n.choose j : ℝ) * ((k : ℝ) / (n : ℝ)) ^ j ≤ Real.exp (k : ℝ) := by
      calc ∑ j ∈ Icc 1 k, (n.choose j : ℝ) * ((k : ℝ) / (n : ℝ)) ^ j
          ≤ ∑ j ∈ range (n + 1), (n.choose j : ℝ) * ((k : ℝ) / (n : ℝ)) ^ j :=
            sum_le_sum_of_subset_of_nonneg (fun j hj ↦ mem_range.mpr (by
              have := (mem_Icc.mp hj).2; omega)) (fun _ _ _ ↦ by positivity)
        _ = (1 + (k : ℝ) / (n : ℝ)) ^ n := by
            rw [add_comm (1 : ℝ), add_pow]
            exact sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one]; ring
        _ ≤ (Real.exp ((k : ℝ) / (n : ℝ))) ^ n :=
            pow_le_pow_left₀ (by positivity)
              (by linarith [Real.add_one_le_exp ((k : ℝ) / (n : ℝ))]) n
        _ = Real.exp (k : ℝ) := by rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hn_pos.ne']
    calc ∑ j ∈ Icc 1 k, (n.choose j : ℝ) * ρ ^ j
        ≤ Real.exp (k : ℝ) * (ρ * (n : ℝ) / (k : ℝ)) ^ k := by
          have hmul := mul_le_mul_of_nonneg_left (h1.trans h2)
            (by positivity : 0 ≤ (ρ * (n : ℝ) / (k : ℝ)) ^ k)
          refine (le_of_eq ?_).trans (hmul.trans_eq (mul_comm _ _))
          rw [← mul_assoc, ← mul_pow,
            show (ρ * (n : ℝ) / (k : ℝ)) * ((k : ℝ) / (ρ * (n : ℝ))) = 1 by field_simp,
            one_pow, one_mul]
      _ = (Real.exp 1 * ρ * (n : ℝ) / (k : ℝ)) ^ k := by
          rw [show Real.exp 1 * ρ * (n : ℝ) / (k : ℝ) = Real.exp 1 * (ρ * (n : ℝ) / (k : ℝ)) by
            ring, mul_pow, ← Real.exp_nat_mul, mul_one]
  let band : Finset (Finset (Fin n)) := univ.filter fun S ↦ 0 < S.card ∧ S.card ≤ k
  let B : ℝ := (Real.exp 1 * ρ * (n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2) * ε
  have hband : ∑ S ∈ band, expect μ (chi ℝ S) ^ 2 ≤ B ^ 2 := by
    have hsum_rho : ∑ S ∈ band, ρ ^ S.card = ∑ j ∈ Icc 1 k, (n.choose j : ℝ) * ρ ^ j := by
      have hsub : band = (Icc 1 k).biUnion (univ.powersetCard) := by
        ext S
        simp only [band, mem_filter, mem_univ, true_and, mem_biUnion, mem_Icc,
          mem_powersetCard, subset_univ]
        exact ⟨fun ⟨h1, h2⟩ ↦ ⟨S.card, ⟨h1, h2⟩, rfl⟩, fun ⟨_, hj, h⟩ ↦ h ▸ hj⟩
      rw [hsub, sum_biUnion (fun i _ j _ hij ↦ Finset.disjoint_left.mpr fun S hSi hSj ↦
        hij ((mem_powersetCard.mp hSi).2 ▸ (mem_powersetCard.mp hSj).2))]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [sum_congr rfl fun S hS ↦ by rw [(mem_powersetCard.mp hS).2], sum_const,
        card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h1 : ∑ S ∈ band, expect μ (chi ℝ S) ^ 2 ≤ ∑ S ∈ band, ρ ^ S.card * ε ^ 2 := by
      refine sum_le_sum fun S hS ↦ ?_
      have hS' := (mem_filter.mp hS).2
      have hsq : expect μ (chi ℝ S) ^ 2 ≤ (ρ ^ S.card * ε) ^ 2 := sq_le_sq.mpr (by
        rw [abs_of_nonneg (mul_nonneg (pow_nonneg hρ0.le _) hε)]; exact hμ S hS'.1 hS'.2)
      have hρ_sq : (ρ ^ S.card) ^ 2 ≤ ρ ^ S.card := by
        rw [← pow_mul, mul_comm, pow_mul]
        exact pow_le_pow_left₀ (pow_nonneg hρ0.le _) (by nlinarith) S.card
      calc expect μ (chi ℝ S) ^ 2 ≤ (ρ ^ S.card) ^ 2 * ε ^ 2 := hsq.trans_eq (by ring)
        _ ≤ ρ ^ S.card * ε ^ 2 := mul_le_mul_of_nonneg_right hρ_sq (sq_nonneg _)
    have hpow_eq : (Real.exp 1 * ρ * (n : ℝ) / (k : ℝ)) ^ k =
        ((Real.exp 1 * ρ * (n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_two, ← Real.rpow_mul (by positivity)]; congr 1; ring
    calc ∑ S ∈ band, expect μ (chi ℝ S) ^ 2
        ≤ (∑ S ∈ band, ρ ^ S.card) * ε ^ 2 := by rw [Finset.sum_mul]; exact h1
      _ ≤ (Real.exp 1 * ρ * (n : ℝ) / (k : ℝ)) ^ k * ε ^ 2 := by
          rw [hsum_rho]; exact mul_le_mul_of_nonneg_right hchoose (sq_nonneg _)
      _ = B ^ 2 := by simp only [B, mul_pow, ← hpow_eq]
  obtain ⟨D', hD'_kw, hD'_min⟩ := exists_min_tvDist_kWiseUniform k μ
  refine ⟨D', hD'_kw, ?_⟩
  set d := tvDist μ D'
  have hd_nn : 0 ≤ d := mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ abs_nonneg _)
  rcases hd_nn.eq_or_lt with hd0 | hd_pos
  · rw [← hd0]; positivity
  · have hη_bound : ∀ η : ℝ, 0 < η → d - η ≤ (1 + η) * (Real.exp (k : ℝ) * B) := fun η hη ↦ by
      obtain ⟨q, hq_deg, _, hq_l1, hq_dual⟩ := exists_deg_le_poly_of_tvDist_pos hd_pos hD'_min hη
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq band (fun S ↦ fourierCoeff q S)
        (fun S ↦ expect μ (chi ℝ S))
      have hsum_q : ∑ S ∈ band, fourierCoeff q S ^ 2 ≤ 𝔼 x, q x ^ 2 := by
        rw [expect_sq_eq_sum_fourierCoeff_sq]
        exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
      have hL2_sq : 𝔼 x, q x ^ 2 ≤ (Real.exp (k : ℝ) * 𝔼 x, |q x|) ^ 2 := by
        have := pow_le_pow_left₀ (Real.sqrt_nonneg _) (l2_le_exp_mul_l1_of_deg_le hq_deg) 2
        rwa [Real.sq_sqrt (expect_nonneg fun _ _ ↦ sq_nonneg _)] at this
      have hsq : (∑ S ∈ band, fourierCoeff q S * expect μ (chi ℝ S)) ^ 2 ≤
          ((Real.exp (k : ℝ) * 𝔼 x, |q x|) * B) ^ 2 := by
        calc (∑ S ∈ band, fourierCoeff q S * expect μ (chi ℝ S)) ^ 2
            ≤ (∑ S ∈ band, fourierCoeff q S ^ 2) * ∑ S ∈ band, expect μ (chi ℝ S) ^ 2 := hcs
          _ ≤ (Real.exp (k : ℝ) * 𝔼 x, |q x|) ^ 2 * B ^ 2 :=
              mul_le_mul (hsum_q.trans hL2_sq) hband (sum_nonneg fun _ _ ↦ sq_nonneg _)
                (sq_nonneg _)
          _ = _ := by ring
      calc d - η
          ≤ ∑ S ∈ band, fourierCoeff q S * expect μ (chi ℝ S) := hq_dual
        _ ≤ (Real.exp (k : ℝ) * 𝔼 x, |q x|) * B := le_of_sq_le_sq hsq (by positivity)
        _ ≤ (1 + η) * (Real.exp (k : ℝ) * B) := by
            rw [show (Real.exp (k : ℝ) * 𝔼 x, |q x|) * B =
              (𝔼 x, |q x|) * (Real.exp (k : ℝ) * B) by ring]
            exact mul_le_mul_of_nonneg_right hq_l1 (by positivity)
    set C := Real.exp (k : ℝ) * B
    have htv_le : d ≤ C := le_of_forall_pos_lt_add fun δ hδ ↦ by
      set η := δ / (2 * (1 + C))
      have h1 := hη_bound η (by positivity)
      have h2 : η * (1 + C) = δ / 2 := by
        have hne : (1 + C) ≠ 0 := by positivity
        simp only [η]; field_simp
      linarith
    refine htv_le.trans_eq ?_
    have hek : Real.exp (k : ℝ) = (Real.exp 2) ^ ((k : ℝ) / 2) := by
      rw [← Real.exp_mul]; congr 1; ring
    have h3 : Real.exp 3 = Real.exp 2 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    calc Real.exp (k : ℝ) * B
        = (Real.exp (k : ℝ) * (Real.exp 1 * ρ * (n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2)) * ε := by
          simp only [B]; ring
      _ = (Real.exp 3 * ρ * (n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2) * ε := by
          rw [hek, ← Real.mul_rpow (Real.exp_pos _).le (by positivity), h3]
          congr 2; ring

/-- **Lemma 2 (O'Donnell--Zhao Theorem 1.1)**: any $(\varepsilon, k)$-biased distribution on
$\{-1, 1\}^n$ is $\left(\frac{e^3 n}{k}\right)^{k/2}\varepsilon$-close in total variation
distance to a $k$-wise uniform distribution. -/
theorem exists_kWiseUniform_tvDist_le {n k : ℕ} {D : PMF (Fin n → Bool)} {ε : ℝ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hε : 0 ≤ ε) (hD : IsEpsKBiased D ε k) :
    ∃ D' : PMF (Fin n → Bool),
      IsKWiseUniform D' k ∧
        tvDist D D' ≤ (Real.exp 3 * (n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2) * ε := by
  simpa using exists_kWiseUniform_tvDist_le_of_bias_rho D hk1 hkn hε one_pos le_rfl
    (by exact_mod_cast hkn.trans_eq (one_mul n).symm)
    (fun S hS1 hSk ↦ by simpa using hD S hS1 hSk)

private lemma sum_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (g : (Fin n → Bool) → ℝ) :
    ∑ x : Fin n → Bool, g (x ∘ σ) = ∑ y : Fin n → Bool, g y := by
  let e : (Fin n → Bool) ≃ (Fin n → Bool) := Equiv.piCongrLeft' (fun _ ↦ Bool) σ
  have he : ∀ x : Fin n → Bool, x ∘ σ = e.symm x := fun x ↦ by ext i; simp [e]
  simp_rw [he]
  exact Fintype.sum_equiv e.symm _ _ fun _ ↦ rfl

/-- Symmetric variant of Lemma 2: if $D$ is symmetric, the approximating $k$-wise uniform
distribution $D'$ can also be chosen symmetric. -/
theorem exists_symm_kWiseUniform_tvDist_le {n k : ℕ} {D : PMF (Fin n → Bool)} {ε : ℝ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hε : 0 ≤ ε) (hD : IsEpsKBiased D ε k)
    (hDsym : IsSymmetricDist D) :
    ∃ D' : PMF (Fin n → Bool),
      IsKWiseUniform D' k ∧ IsSymmetricDist D' ∧
        tvDist D D' ≤ (Real.exp 3 * (n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2) * ε := by
  obtain ⟨D₀, hD₀_kw, hD₀_tv⟩ := exists_kWiseUniform_tvDist_le hk1 hkn hε hD
  let N : ℝ := (Fintype.card (Equiv.Perm (Fin n)) : ℝ)
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  let fSym : (Fin n → Bool) → ℝ := fun x ↦ N⁻¹ * ∑ σ : Equiv.Perm (Fin n), (D₀ (x ∘ σ)).toReal
  have hfSym_nn : ∀ x, 0 ≤ fSym x := fun x ↦
    mul_nonneg (inv_nonneg.mpr hN_pos.le) (sum_nonneg fun _ _ ↦ ENNReal.toReal_nonneg)
  have hfSym_sum : ∑ x : Fin n → Bool, fSym x = 1 := by
    simp only [fSym, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    simp_rw [fun σ ↦ sum_comp_perm σ (fun y ↦ (D₀ y).toReal), sum_pmf_toReal,
      Finset.sum_const, card_univ, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ hN_pos.ne'
  let D' : PMF (Fin n → Bool) := PMF.ofFintype (fun x ↦ ENNReal.ofReal (fSym x)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hfSym_nn x), hfSym_sum, ENNReal.ofReal_one]
  have hD'_toReal : ∀ x, (D' x).toReal = fSym x := fun x ↦ by
    simp [D', ENNReal.toReal_ofReal (hfSym_nn x)]
  refine ⟨D', fun S hS1 hSk ↦ ?_, fun τ x ↦ ?_, le_trans ?_ hD₀_tv⟩
  · have hexp : expect D' (chi ℝ S) = 0 := by
      rw [expect_eq_sum]
      simp_rw [hD'_toReal, fSym, mul_assoc, ← Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm (s := univ) (t := (univ : Finset (Equiv.Perm (Fin n))))]
      have hterm : ∀ σ : Equiv.Perm (Fin n),
          ∑ x : Fin n → Bool, (D₀ (x ∘ σ)).toReal * chi ℝ S x = 0 := fun σ ↦ by
        have hchi : ∀ x : Fin n → Bool,
            chi ℝ S x = chi ℝ (S.map σ.symm.toEmbedding) (x ∘ σ) := fun x ↦ by
          simp only [chi_eq_prod_signVal, Finset.prod_map, Equiv.coe_toEmbedding,
            Function.comp_apply, Equiv.apply_symm_apply]
        simp_rw [hchi, sum_comp_perm σ (fun y ↦ (D₀ y).toReal * chi ℝ (S.map σ.symm.toEmbedding) y)]
        have h0 := hD₀_kw (S.map σ.symm.toEmbedding) (by simpa using hS1) (by simpa using hSk)
        rw [abs_nonpos_iff, expect_eq_sum] at h0; exact h0
      simp [hterm]
    rw [hexp, abs_zero]
  · have hreal : fSym (x ∘ τ) = fSym x := by
      simp only [fSym]; congr 1; exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ ↦ rfl
    exact (ENNReal.toReal_eq_toReal_iff' (D'.apply_ne_top _) (D'.apply_ne_top _)).mp
      (by rw [hD'_toReal, hD'_toReal, hreal])
  · rw [tvDist_eq_sum, tvDist_eq_sum]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hpt : ∀ x, |(D x).toReal - (D' x).toReal| ≤
        N⁻¹ * ∑ σ : Equiv.Perm (Fin n), |(D (x ∘ σ)).toReal - (D₀ (x ∘ σ)).toReal| := fun x ↦ by
      rw [hD'_toReal]
      have hD_eq : (D x).toReal = N⁻¹ * ∑ σ : Equiv.Perm (Fin n), (D (x ∘ σ)).toReal := by
        simp_rw [fun σ ↦ congrArg ENNReal.toReal (hDsym σ x), Finset.sum_const, card_univ,
          nsmul_eq_mul]
        rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]
      rw [hD_eq, ← mul_sub, abs_mul, abs_of_pos (inv_pos.mpr hN_pos), ← Finset.sum_sub_distrib]
      exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hN_pos.le)
    calc ∑ x : Fin n → Bool, |(D x).toReal - (D' x).toReal|
        ≤ ∑ x : Fin n → Bool, N⁻¹ * ∑ σ : Equiv.Perm (Fin n),
            |(D (x ∘ σ)).toReal - (D₀ (x ∘ σ)).toReal| := sum_le_sum fun x _ ↦ hpt x
      _ = N⁻¹ * ∑ σ : Equiv.Perm (Fin n), ∑ x : Fin n → Bool,
            |(D (x ∘ σ)).toReal - (D₀ (x ∘ σ)).toReal| := by
          rw [← Finset.mul_sum, Finset.sum_comm]
      _ = N⁻¹ * ∑ _σ : Equiv.Perm (Fin n), ∑ y : Fin n → Bool, |(D y).toReal - (D₀ y).toReal| := by
          congr 1; exact sum_congr rfl fun σ _ ↦ sum_comp_perm σ (fun y ↦ |(D y).toReal -
            (D₀ y).toReal|)
      _ = ∑ y : Fin n → Bool, |(D y).toReal - (D₀ y).toReal| := by
          simp only [Finset.sum_const, card_univ, nsmul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ hN_pos.ne', one_mul]

/-- Concrete disproof of the literal unguarded statement of Lemma 8 at $n = k = 4$,
$\varepsilon = 1/2$, $\rho = 1 / (4 e^6)$. -/
theorem not_lemma8_unguarded :
    let ρ : ℝ := 1 / (4 * Real.exp 6)
    ∃ (hρ : ρ ∈ Set.Icc (0 : ℝ) 1) (D : PMF (Fin 4 → Bool)),
      IsEpsKBiased D (1 / 2) 4 ∧
        ∀ D' : PMF (Fin 4 → Bool), IsKWiseUniform D' 4 →
          (Real.exp 3 * ρ * 4 / 4) ^ ((4 : ℝ) / 2) * (1 / 2) <
            tvDist (xorPMF D (noisePMF 4 ρ hρ)) D' := by
  intro ρ
  have hρ_pos : 0 < ρ := by positivity
  have hρ : ρ ∈ Set.Icc (0 : ℝ) 1 := ⟨hρ_pos.le, div_le_one_of_le₀
    (by nlinarith [Real.exp_pos 6, Real.add_one_le_exp (6 : ℝ)]) (by positivity)⟩
  let fD : (Fin 4 → Bool) → ℝ := fun x ↦ (if x = 0 then (1 / 2 : ℝ) else 0) + (1 / 2 : ℝ) * (1 / 16)
  have hfD_nn : ∀ x, 0 ≤ fD x := fun x ↦ by unfold fD; split_ifs <;> norm_num
  have hfD_sum : ∑ x : Fin 4 → Bool, fD x = 1 := by
    simp only [fD, Finset.sum_add_distrib, Finset.sum_ite_eq', mem_univ, ↓reduceIte,
      Finset.sum_const, card_univ, Fintype.card_pi, Fintype.card_bool, nsmul_eq_mul]
    norm_num
  let D : PMF (Fin 4 → Bool) := PMF.ofFintype (fun x ↦ ENNReal.ofReal (fD x)) <| by
    rw [← ENNReal.ofReal_sum_of_nonneg (fun x _ ↦ hfD_nn x), hfD_sum, ENNReal.ofReal_one]
  have hD_toReal : ∀ x, (D x).toReal = fD x := fun x ↦ by
    simp [D, ENNReal.toReal_ofReal (hfD_nn x)]
  have hD_exp : ∀ S : Finset (Fin 4), 0 < S.card → expect D (chi ℝ S) = 1 / 2 := fun S hS ↦ by
    rw [expect_eq_sum]
    simp only [hD_toReal, fD, add_mul, Finset.sum_add_distrib, ite_mul, zero_mul,
      Finset.sum_ite_eq', mem_univ, ↓reduceIte, chi_zero, mul_one]
    have hsum_chi : ∑ x : Fin 4 → Bool, chi ℝ S x = 0 := by
      rw [sum_chi, ite_eq_right_iff.mpr fun h ↦ absurd h (Finset.card_pos.mp hS).ne_empty]
    have hmul : ∑ x : Fin 4 → Bool, (1 / 2 : ℝ) * (1 / 16) * chi ℝ S x = 0 := by
      simp_rw [mul_assoc, ← Finset.mul_sum, hsum_chi, mul_zero]
    rw [hmul, add_zero]
  refine ⟨hρ, D, fun S hS _ ↦ by rw [hD_exp S hS]; norm_num, fun D' hD' ↦ ?_⟩
  let S₀ : Finset (Fin 4) := {0}
  have hnoise_exp : expect (xorPMF D (noisePMF 4 ρ hρ)) (chi ℝ S₀) = (1 / 2 : ℝ) * ρ := by
    rw [expect_xorPMF_chi, expect_noisePMF_chi, hD_exp S₀ (by simp [S₀]),
      show S₀.card = 1 by simp [S₀], pow_one]
  have hD'_exp : expect D' (chi ℝ S₀) = 0 := by
    have := hD' S₀ (by simp [S₀]) (by simp [S₀])
    rwa [abs_nonpos_iff] at this
  have htv := abs_expect_sub_le_two_mul_tvDist (xorPMF D (noisePMF 4 ρ hρ)) D' (f := chi ℝ S₀)
    fun x ↦ by rw [abs_chi]
  rw [hnoise_exp, hD'_exp, sub_zero, abs_of_nonneg (by positivity)] at htv
  have hrhs : (Real.exp 3 * ρ * 4 / 4) ^ ((4 : ℝ) / 2) * (1 / 2) = ρ / 8 := by
    rw [show (4 : ℝ) / 2 = (2 : ℕ) by norm_num, Real.rpow_natCast]
    have hexp6 : Real.exp 3 ^ 2 = Real.exp 6 := by rw [← Real.exp_nat_mul]; norm_num
    have hρ_eq : Real.exp 6 * ρ = 1 / 4 := by simp only [ρ]; field_simp
    calc (Real.exp 3 * ρ * 4 / 4) ^ 2 * (1 / 2) = (Real.exp 6 * ρ) * ρ * (1 / 2) := by
          rw [← hexp6]; ring
      _ = ρ / 8 := by rw [hρ_eq]; ring
  linarith

/-- **Sharp repair of Lemma 8**: under the sharp guard $\rho = 0 \lor k \le \rho n$,
for any $(\varepsilon, k)$-biased distribution $D$, $D \cdot N_\rho$ is
$\left(\frac{e^3 \rho n}{k}\right)^{k/2}\varepsilon$-close in total variation distance to a
$k$-wise uniform distribution. -/
theorem exists_kWiseUniform_noise_tvDist_le {n k : ℕ} {D : PMF (Fin n → Bool)} {ε ρ : ℝ}
    (hk1 : 1 ≤ k) (hkn : k ≤ n) (hε : 0 ≤ ε) (hρ : ρ ∈ Set.Icc (0 : ℝ) 1)
    (hD : IsEpsKBiased D ε k) (hguard : ρ = 0 ∨ (k : ℝ) ≤ ρ * (n : ℝ)) :
    ∃ D' : PMF (Fin n → Bool),
      IsKWiseUniform D' k ∧
        tvDist (xorPMF D (noisePMF n ρ hρ)) D' ≤
          (Real.exp 3 * ρ * (n : ℝ) / (k : ℝ)) ^ ((k : ℝ) / 2) * ε := by
  rcases hguard with rfl | hkρ
  · refine ⟨uniformPMF n, fun S hS _ ↦ by
      rw [expect_uniformPMF, expect_chi, ite_eq_right_iff.mpr fun h ↦
        absurd h (Finset.card_pos.mp hS).ne_empty, abs_zero], ?_⟩
    have hxor_eq : xorPMF D (noisePMF n 0 hρ) = uniformPMF n := by
      have hbool_inv (a b : Bool) : a + (a + b) = b := by cases a <;> cases b <;> rfl
      ext z
      rw [← ENNReal.toReal_eq_toReal_iff' ((xorPMF D (noisePMF n 0 hρ)).apply_ne_top z)
        ((uniformPMF n).apply_ne_top z)]
      have h1 : (xorPMF D (noisePMF n 0 hρ) z).toReal =
          expect (xorPMF D (noisePMF n 0 hρ)) (fun y ↦ if y = z then 1 else 0) := by
        rw [expect_eq_sum]; simp
      have h2 : (uniformPMF n z).toReal =
          expect (uniformPMF n) (fun y ↦ if y = z then 1 else 0) := by
        rw [expect_eq_sum]; simp
      rw [h1, h2, expect_xorPMF]
      have hnoise0 : ∀ x, expect (noisePMF n 0 hρ) (fun y ↦ if x + y = z then (1 : ℝ) else 0) =
          ((2 : ℝ) ^ n)⁻¹ := fun x ↦ by
        rw [expect_eq_sum]
        simp only [noisePMF_apply_toReal, biasedCoinWeight_zero, mul_ite, mul_one, mul_zero]
        rw [Finset.sum_eq_single (x + z)]
        · have hxx : x + (x + z) = z := by ext i; exact hbool_inv (x i) (z i)
          simp [hxx]
        · intro y _ hy
          have hne : x + y ≠ z := fun h ↦ hy (by
            have : x + (x + y) = x + z := congrArg (x + ·) h
            have hinv : x + (x + y) = y := by ext i; exact hbool_inv (x i) (y i)
            rwa [hinv] at this)
          simp [hne]
        · intro h; exact absurd (mem_univ _) h
      simp_rw [hnoise0, expect_const]
      rw [expect_uniformPMF, Fintype.expect_eq_sum_div_card]
      simp [Finset.sum_ite_eq']
    rw [hxor_eq, tvDist_eq_sum]
    simp only [sub_self, abs_zero, sum_const_zero, mul_zero]
    positivity
  · have hρ_pos : 0 < ρ := by
      by_contra hle
      have hρ0 : ρ = 0 := le_antisymm (not_lt.mp hle) hρ.1
      rw [hρ0, zero_mul] at hkρ
      linarith [show (0 : ℝ) < k by exact_mod_cast hk1]
    exact exists_kWiseUniform_tvDist_le_of_bias_rho (xorPMF D (noisePMF n ρ hρ)) hk1 hkn hε
      hρ_pos hρ.2 hkρ fun S hS1 hSk ↦ by
        rw [expect_xorPMF_chi, expect_noisePMF_chi, abs_mul,
          abs_of_nonneg (pow_nonneg hρ.1 _), mul_comm]
        exact mul_le_mul_of_nonneg_left (hD S hS1 hSk) (pow_nonneg hρ.1 _)

/-! ### 3. Fact 26: Fourier Coefficients of Symmetric Bounded Functions -/

private lemma exists_perm_image_eq {n : ℕ} {S T : Finset (Fin n)} (hST : S.card = T.card) :
    ∃ σ : Equiv.Perm (Fin n), S.map σ.toEmbedding = T := by
  classical
  have h1 : Fintype.card { i : Fin n // i ∈ S } = Fintype.card { i : Fin n // i ∈ T } := by
    simpa only [Fintype.card_coe] using hST
  have h2 : Fintype.card { i : Fin n // i ∉ S } = Fintype.card { i : Fin n // i ∉ T } := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, Fintype.card_coe,
      Fintype.card_coe, hST]
  let e1 := Fintype.equivOfCardEq h1
  let e2 := Fintype.equivOfCardEq h2
  let σ : Equiv.Perm (Fin n) :=
    { toFun := fun i ↦ if hi : i ∈ S then (e1 ⟨i, hi⟩).1 else (e2 ⟨i, hi⟩).1
      invFun := fun j ↦ if hj : j ∈ T then (e1.symm ⟨j, hj⟩).1 else (e2.symm ⟨j, hj⟩).1
      left_inv := fun i ↦ by
        by_cases hi : i ∈ S <;> [simp [hi, (e1 ⟨i, hi⟩).2]; simp [hi, (e2 ⟨i, hi⟩).2]]
      right_inv := fun j ↦ by
        by_cases hj : j ∈ T <;> [simp [hj, (e1.symm ⟨j, hj⟩).2]; simp [hj, (e2.symm ⟨j, hj⟩).2]] }
  refine ⟨σ, ?_⟩
  ext j; simp only [Finset.mem_map, Equiv.coe_toEmbedding]
  exact ⟨fun ⟨i, hi, h⟩ ↦ h ▸ by simp [σ, hi, (e1 ⟨i, hi⟩).2],
    fun hj ↦ ⟨(e1.symm ⟨j, hj⟩).1, (e1.symm ⟨j, hj⟩).2, by simp [σ, (e1.symm ⟨j, hj⟩).2]⟩⟩

/-- **Fact 26(1)**: the Fourier coefficients of a symmetric function depend only on subset
cardinality. -/
theorem fourierCoeff_eq_of_isSymmetric {n : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : BooleanFunction.IsSymmetric f) {S T : Finset (Fin n)} (hST : S.card = T.card) :
    fourierCoeff f S = fourierCoeff f T := by
  obtain ⟨σ, rfl⟩ := exists_perm_image_eq hST
  have hchi : ∀ x : Fin n → Bool, chi ℝ (S.map σ.toEmbedding) x = chi ℝ S (x ∘ σ) := fun x ↦ by
    simp only [chi_eq_prod_signVal, Finset.prod_map, Equiv.coe_toEmbedding, Function.comp_apply]
  rw [fourierCoeff_eq_sum, fourierCoeff_eq_sum]
  congr 1
  exact (sum_comp_perm σ (fun y ↦ f y * chi ℝ S y)).symm.trans
    (sum_congr rfl fun x _ ↦ by rw [hf σ x, ← hchi x])

/-- **Fact 26(2)** (squared form): for symmetric $f : \{-1, 1\}^n \to [-1, 1]$ and
$|S| = \ell$, $\binom{n}{\ell} \widehat{f}(S)^2 \le 1$. -/
theorem choose_mul_fourierCoeff_sq_le_one {n l : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : BooleanFunction.IsSymmetric f) (hf1 : ∀ x, |f x| ≤ 1)
    {S : Finset (Fin n)} (hS : S.card = l) :
    (n.choose l : ℝ) * fourierCoeff f S ^ 2 ≤ 1 := by
  have hconst : ∑ T ∈ (univ : Finset (Fin n)).powersetCard l, fourierCoeff f T ^ 2 =
      (n.choose l : ℝ) * fourierCoeff f S ^ 2 := by
    rw [sum_congr rfl fun T hT ↦ by
      rw [fourierCoeff_eq_of_isSymmetric hf ((mem_powersetCard.mp hT).2.trans hS.symm)],
      sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [← hconst]
  calc ∑ T ∈ (univ : Finset (Fin n)).powersetCard l, fourierCoeff f T ^ 2
      ≤ ∑ T : Finset (Fin n), fourierCoeff f T ^ 2 := sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _
    _ = 𝔼 x, f x ^ 2 := (expect_sq_eq_sum_fourierCoeff_sq f).symm
    _ ≤ 𝔼 _x : Fin n → Bool, (1 : ℝ) := expect_le_expect fun x _ ↦ by
        have h2 := pow_le_pow_left₀ (abs_nonneg (f x)) (hf1 x) 2
        rwa [sq_abs, one_pow] at h2
    _ = 1 := by simp

/-- **Fact 26(2)**: for symmetric $f : \{-1, 1\}^n \to [-1, 1]$ and $|S| = \ell$,
$|\widehat{f}(S)| \le \binom{n}{\ell}^{-1/2}$. -/
theorem abs_fourierCoeff_le_inv_sqrt_choose {n l : ℕ} {f : (Fin n → Bool) → ℝ}
    (hf : BooleanFunction.IsSymmetric f) (hf1 : ∀ x, |f x| ≤ 1)
    {S : Finset (Fin n)} (hS : S.card = l) :
    |fourierCoeff f S| ≤ (n.choose l : ℝ) ^ (-(1 / 2 : ℝ)) := by
  have hln : l ≤ n := hS ▸ S.card_le_univ.trans_eq (by simp)
  have hch_pos : (0 : ℝ) < n.choose l := Nat.cast_pos.mpr (Nat.choose_pos hln)
  have hsq : fourierCoeff f S ^ 2 ≤ 1 / (n.choose l : ℝ) :=
    (le_div_iff₀' hch_pos).mpr (choose_mul_fourierCoeff_sq_le_one hf hf1 hS)
  rw [one_div] at hsq
  have hsqrt := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_eq_rpow, Real.inv_rpow hch_pos.le,
    ← Real.rpow_neg hch_pos.le] at hsqrt

/-! ### 4. Lemma 27 and Corollary 28: Moment and Tail Bounds -/

private lemma two_pow_mul_factorial_le_factorial_two_mul (j : ℕ) :
    2 ^ j * j.factorial ≤ (2 * j).factorial := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc 2 ^ (j + 1) * (j + 1).factorial = (2 * (j + 1)) * (2 ^ j * j.factorial) := by
          rw [pow_succ, Nat.factorial_succ]; ring
      _ ≤ (2 * j + 2) * ((2 * j + 1) * (2 * j).factorial) :=
          Nat.mul_le_mul (by omega) (ih.trans (Nat.le_mul_of_pos_left _ (by omega)))
      _ = (2 * (j + 1)).factorial := by
          rw [show 2 * (j + 1) = 2 * j + 2 by omega, Nat.factorial_succ, Nat.factorial_succ]

private lemma expect_signSum_pow_uniform_le (n k : ℕ) :
    𝔼 x : Fin n → Bool, signSum x ^ (2 * k) ≤
      (((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) * (n : ℝ) ^ k := by
  induction n generalizing k with
  | zero =>
    have h0 : ∀ x : Fin 0 → Bool, signSum x = 0 := fun x ↦ by rw [signSum_eq]; simp
    simp_rw [h0]
    cases k with
    | zero => simp
    | succ k => simp [zero_pow (by omega : 2 * (k + 1) ≠ 0)]
  | succ n ih =>
    let eSplit : Bool × (Fin n → Bool) ≃ (Fin (n + 1) → Bool) :=
      { toFun := fun p ↦ Fin.cons p.1 p.2
        invFun := fun x ↦ (x 0, fun i ↦ x i.succ)
        left_inv := fun _ ↦ Prod.ext rfl rfl
        right_inv := fun x ↦ Fin.cons_self_tail x }
    have hsign_split : ∀ p : Bool × (Fin n → Bool),
        signSum (Fin.cons p.1 p.2) = signVal p.1 + signSum p.2 := fun ⟨b, x⟩ ↦ by
      rw [signSum_eq, signSum_eq, Fin.sum_univ_succ]; rfl
    have hpair : ∀ s : ℝ, ((s + 1) ^ (2 * k) + (s + (-1)) ^ (2 * k)) / 2 =
        ∑ j ∈ range (k + 1), ((2 * k).choose (2 * j) : ℝ) * s ^ (2 * j) := fun s ↦ by
      rw [add_pow, add_pow, ← Finset.sum_add_distrib]
      have hterm : ∑ m ∈ range (2 * k + 1),
          (s ^ m * (1 : ℝ) ^ (2 * k - m) * ((2 * k).choose m : ℝ) +
            s ^ m * (-1 : ℝ) ^ (2 * k - m) * ((2 * k).choose m : ℝ)) =
          ∑ m ∈ (range (2 * k + 1)).filter Even, 2 * (((2 * k).choose m : ℝ) * s ^ m) := by
        rw [← Finset.sum_filter_add_sum_filter_not (range (2 * k + 1)) Even]
        have hodd : ∑ m ∈ (range (2 * k + 1)).filter (fun m ↦ ¬Even m),
            (s ^ m * (1 : ℝ) ^ (2 * k - m) * ((2 * k).choose m : ℝ) +
              s ^ m * (-1 : ℝ) ^ (2 * k - m) * ((2 * k).choose m : ℝ)) = 0 :=
          sum_eq_zero fun m hm ↦ by
            have hm_lt : m < 2 * k + 1 := mem_range.mp (mem_filter.mp hm).1
            obtain ⟨r, _⟩ := Nat.not_even_iff_odd.mp (mem_filter.mp hm).2
            have hodd' : Odd (2 * k - m) := ⟨k - r - 1, by omega⟩
            rw [one_pow, hodd'.neg_one_pow]; ring
        rw [hodd, add_zero]
        exact sum_congr rfl fun m hm ↦ by
          have hm_lt : m < 2 * k + 1 := mem_range.mp (mem_filter.mp hm).1
          obtain ⟨r, _⟩ := (mem_filter.mp hm).2
          have heven' : Even (2 * k - m) := ⟨k - r, by omega⟩
          rw [one_pow, heven'.neg_one_pow]; ring
      rw [hterm, ← Finset.mul_sum, mul_div_cancel_left₀ _ two_ne_zero]
      refine (Finset.sum_bij (fun j _ ↦ 2 * j)
        (fun j hj ↦ mem_filter.mpr ⟨mem_range.mpr (by have := mem_range.mp hj; omega),
          even_two_mul j⟩) (fun _ _ _ _ h ↦ by omega)
        (fun m hm ↦ by
          obtain ⟨r, _⟩ := (mem_filter.mp hm).2
          have hm_lt : m < 2 * k + 1 := mem_range.mp (mem_filter.mp hm).1
          exact ⟨r, mem_range.mpr (by omega), by omega⟩) (fun _ _ ↦ rfl)).symm
    have hexp_eq : 𝔼 x : Fin (n + 1) → Bool, signSum x ^ (2 * k) =
        ∑ j ∈ range (k + 1), ((2 * k).choose (2 * j) : ℝ) *
          𝔼 y : Fin n → Bool, signSum y ^ (2 * j) := by
      have hsum : ∑ x : Fin (n + 1) → Bool, signSum x ^ (2 * k) =
          ∑ y : Fin n → Bool, ∑ b : Bool, signSum (Fin.cons b y) ^ (2 * k) := by
        rw [← Fintype.sum_equiv eSplit _ (fun x ↦ signSum x ^ (2 * k)) (fun _ ↦ rfl),
          Fintype.sum_prod_type, Finset.sum_comm]
        exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ rfl
      have hbool : ∀ y : Fin n → Bool,
          (∑ b : Bool, signSum (Fin.cons b y) ^ (2 * k)) / 2 =
            ∑ j ∈ range (k + 1), ((2 * k).choose (2 * j) : ℝ) * signSum y ^ (2 * j) := fun y ↦ by
        rw [Fintype.sum_bool, hsign_split (true, y), hsign_split (false, y),
          signVal_true, signVal_false, add_comm (-1) (signSum y), add_comm 1 (signSum y),
          add_comm ((signSum y + (-1)) ^ (2 * k))]
        exact hpair (signSum y)
      rw [Fintype.expect_eq_sum_div_card, hsum]
      simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin, pow_succ]
      push_cast
      rw [show (∑ y : Fin n → Bool, ∑ b : Bool, signSum (Fin.cons b y) ^ (2 * k)) /
          ((2 : ℝ) ^ n * 2) =
          ∑ y : Fin n → Bool, ((∑ b : Bool, signSum (Fin.cons b y) ^ (2 * k)) / 2) / (2 : ℝ) ^ n by
        rw [Finset.sum_div]; exact sum_congr rfl fun y _ ↦ by ring]
      simp_rw [hbool, Finset.sum_div, Finset.sum_comm (s := univ) (t := range (k + 1))]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.sum_div, ← Finset.mul_sum, mul_div_assoc, Fintype.expect_eq_sum_div_card]
      simp [Fintype.card_pi, Fintype.card_bool, Fintype.card_fin]
    have hcomb : ∀ j ≤ k, ((2 * k).choose (2 * j) : ℝ) *
        (((2 * j).factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ))) ≤
        (((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) * (k.choose j : ℝ) := by
      intro j hj
      rw [Nat.cast_choose ℝ (show 2 * j ≤ 2 * k by omega), Nat.cast_choose ℝ hj,
        show 2 * k - 2 * j = 2 * (k - j) by omega]
      have hfacR : (2 : ℝ) ^ (k - j) * ((k - j).factorial : ℝ) ≤
          ((2 * (k - j)).factorial : ℝ) := by
        exact_mod_cast two_pow_mul_factorial_le_factorial_two_mul (k - j)
      have h2k : (2 : ℝ) ^ k = (2 : ℝ) ^ j * (2 : ℝ) ^ (k - j) := by
        rw [← pow_add, Nat.add_sub_of_le hj]
      have hpos : ∀ m : ℕ, (0 : ℝ) < m.factorial := fun m ↦ Nat.cast_pos.mpr (Nat.factorial_pos m)
      calc ((2 * k).factorial : ℝ) / (((2 * j).factorial : ℝ) * ((2 * (k - j)).factorial : ℝ)) *
            (((2 * j).factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ)))
          = ((2 * k).factorial : ℝ) /
              ((2 : ℝ) ^ j * (j.factorial : ℝ) * ((2 * (k - j)).factorial : ℝ)) := by
            field_simp [(hpos (2 * j)).ne']
        _ ≤ ((2 * k).factorial : ℝ) /
              ((2 : ℝ) ^ j * (j.factorial : ℝ) * ((2 : ℝ) ^ (k - j) * ((k - j).factorial : ℝ))) :=
            div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity)
              (mul_le_mul_of_nonneg_left hfacR (by positivity))
        _ = ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) *
              ((k.factorial : ℝ) / ((j.factorial : ℝ) * ((k - j).factorial : ℝ))) := by
            rw [h2k]; field_simp [(hpos k).ne']
    rw [hexp_eq]
    calc ∑ j ∈ range (k + 1), ((2 * k).choose (2 * j) : ℝ) *
          𝔼 y : Fin n → Bool, signSum y ^ (2 * j)
        ≤ ∑ j ∈ range (k + 1), ((2 * k).choose (2 * j) : ℝ) *
            ((((2 * j).factorial : ℝ) / ((2 : ℝ) ^ j * (j.factorial : ℝ))) * (n : ℝ) ^ j) :=
          sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left (ih j) (Nat.cast_nonneg _)
      _ ≤ ∑ j ∈ range (k + 1),
            ((((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) * (k.choose j : ℝ)) *
              (n : ℝ) ^ j := sum_le_sum fun j hj ↦ by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_right (hcomb j (Nat.lt_succ_iff.mp (mem_range.mp hj)))
            (by positivity)
      _ = (((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) * ((n : ℝ) + 1) ^ k := by
          rw [add_pow, Finset.mul_sum]
          exact sum_congr rfl fun j _ ↦ by rw [one_pow, mul_one]; ring
      _ = (((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) * ((n +
        1 : ℕ) : ℝ) ^ k := by
          push_cast; rfl

private lemma factorial_two_mul_div_le_stirling (k : ℕ) :
    ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) ≤
      Real.sqrt 2 * (2 * (k : ℝ) / Real.exp 1) ^ k := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp [Real.one_le_sqrt.mpr (by norm_num : (1 : ℝ) ≤ 2)]
  · have hst := Stirling.stirlingSeq'_antitone (show k - 1 ≤ 2 * k - 1 by omega)
    simp only [Function.comp_apply, Nat.succ_eq_add_one] at hst
    rw [show k - 1 + 1 = k by omega, show 2 * k - 1 + 1 = 2 * k by omega] at hst
    have hpos_st : 0 < Stirling.stirlingSeq k :=
      lt_of_lt_of_le (Real.sqrt_pos.mpr Real.pi_pos) (Stirling.sqrt_pi_le_stirlingSeq hk.ne')
    have hnum : ((2 * k).factorial : ℝ) = Stirling.stirlingSeq (2 * k) *
        Real.sqrt (2 * (2 * (k : ℝ))) * (2 * (k : ℝ) / Real.exp 1) ^ (2 * k) := by
      unfold Stirling.stirlingSeq
      have hden : 0 < Real.sqrt (2 * (2 * (k : ℝ))) * (2 * (k : ℝ) / Real.exp 1) ^ (2 * k) := by
        positivity
      push_cast; field_simp [hden.ne']
    have hden : (k.factorial : ℝ) = Stirling.stirlingSeq k *
        Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k := by
      unfold Stirling.stirlingSeq
      have hden' : 0 < Real.sqrt (2 * (k : ℝ)) * ((k : ℝ) / Real.exp 1) ^ k := by positivity
      field_simp [hden'.ne']
    have hsqrt2 : Real.sqrt (2 * (2 * (k : ℝ))) = Real.sqrt 2 * Real.sqrt (2 * (k : ℝ)) := by
      rw [← Real.sqrt_mul (by norm_num)]
    have hpow_eq : (2 * (k : ℝ) / Real.exp 1) ^ (2 * k) /
        ((2 : ℝ) ^ k * ((k : ℝ) / Real.exp 1) ^ k) = (2 * (k : ℝ) / Real.exp 1) ^ k := by
      rw [two_mul k, pow_add, mul_div_assoc]
      have : (2 * (k : ℝ) / Real.exp 1) ^ k / ((2 : ℝ) ^ k * ((k : ℝ) / Real.exp 1) ^ k) = 1 := by
        rw [div_pow, div_pow, mul_pow]
        field_simp
      rw [this, mul_one]
    have hratio : ((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ)) =
        (Stirling.stirlingSeq (2 * k) / Stirling.stirlingSeq k) *
          Real.sqrt 2 * (2 * (k : ℝ) / Real.exp 1) ^ k := by
      rw [hnum, hden, hsqrt2]
      have hs : Real.sqrt (2 * (k : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hp : ((k : ℝ) / Real.exp 1) ^ k ≠ 0 := by positivity
      calc Stirling.stirlingSeq (2 * k) * (Real.sqrt 2 * Real.sqrt (2 * (k : ℝ))) *
            (2 * (k : ℝ) / Real.exp 1) ^ (2 * k) /
            ((2 : ℝ) ^ k * (Stirling.stirlingSeq k * Real.sqrt (2 * (k : ℝ)) *
              ((k : ℝ) / Real.exp 1) ^ k))
          = (Stirling.stirlingSeq (2 * k) / Stirling.stirlingSeq k) * Real.sqrt 2 *
              ((2 * (k : ℝ) / Real.exp 1) ^ (2 * k) /
                ((2 : ℝ) ^ k * ((k : ℝ) / Real.exp 1) ^ k)) := by field_simp
        _ = _ := by rw [hpow_eq]
    rw [hratio]
    exact mul_le_mul_of_nonneg_right
      ((mul_le_mul_of_nonneg_right ((div_le_one hpos_st).mpr hst)
        (Real.sqrt_nonneg 2)).trans_eq (one_mul _)) (by positivity)

/-- **Lemma 27**: if $D$ is $(2k)$-wise uniform on $\{-1, 1\}^n$, then
$\mathbb{E}[(1^\top D)^{2k}] \le \sqrt{2}(2kn / e)^k$. -/
theorem expect_signSum_pow_le_of_kWiseUniform {n k : ℕ} {D : PMF (Fin n → Bool)}
    (hD : IsKWiseUniform D (2 * k)) :
    expect D (fun x ↦ signSum x ^ (2 * k)) ≤
      Real.sqrt 2 * (2 * (k : ℝ) * (n : ℝ) / Real.exp 1) ^ k := by
  have hlow : (fun x : Fin n → Bool ↦ signSum x ^ (2 * k)) ∈ lowDegree ℝ (Fin n) (2 * k) := by
    have h1 : (signSum : (Fin n → Bool) → ℝ) ∈ lowDegree ℝ (Fin n) 1 := by
      have hsum : signSum = ∑ i : Fin n, chi ℝ {i} := funext fun x ↦ by
        rw [signSum_eq]; simp only [Finset.sum_apply, chi_singleton]
      rw [hsum]; exact Submodule.sum_mem _ fun i _ ↦ chi_mem_lowDegree {i}
    have hpow : ∀ m : ℕ, (fun x : Fin n → Bool ↦ signSum x ^ m) ∈ lowDegree ℝ (Fin n) m :=
      fun m ↦ by
      induction m with
      | zero => exact one_mem_lowDegree 0
      | succ m ih =>
        have hmul : (fun x : Fin n → Bool ↦ signSum x ^ (m + 1)) =
            signSum * fun x ↦ signSum x ^ m := funext fun x ↦ by simp [pow_succ']
        rw [hmul, add_comm m 1]; exact mul_mem_lowDegree h1 ih
    exact hpow (2 * k)
  have heq : expect D (fun x ↦ signSum x ^ (2 * k)) =
      expect (uniformPMF n) (fun x ↦ signSum x ^ (2 * k)) := by
    rw [expect_eq_sum_fourierCoeff, expect_eq_sum_fourierCoeff]
    refine sum_congr rfl fun S _ ↦ ?_
    by_cases hS0 : S = ∅
    · subst hS0
      have hchi0 : chi ℝ (∅ : Finset (Fin n)) = fun _ ↦ 1 := funext chi_empty
      rw [hchi0, expect_const, expect_const]
    · by_cases hSk : S.card ≤ 2 * k
      · have h0 := hD S (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hS0)) hSk
        rw [abs_nonpos_iff] at h0
        rw [h0, expect_uniformPMF, expect_chi, ite_eq_right_iff.mpr (fun h ↦ absurd h hS0),
          mul_zero]
      · simp [fourierCoeff_eq_zero_of_mem_lowDegree hlow (not_le.mp hSk)]
  rw [heq, expect_uniformPMF]
  refine (expect_signSum_pow_uniform_le n k).trans ?_
  calc (((2 * k).factorial : ℝ) / ((2 : ℝ) ^ k * (k.factorial : ℝ))) * (n : ℝ) ^ k
      ≤ (Real.sqrt 2 * (2 * (k : ℝ) / Real.exp 1) ^ k) * (n : ℝ) ^ k :=
        mul_le_mul_of_nonneg_right (factorial_two_mul_div_le_stirling k) (by positivity)
    _ = Real.sqrt 2 * (2 * (k : ℝ) * (n : ℝ) / Real.exp 1) ^ k := by
        rw [mul_assoc, ← mul_pow]; congr 2; ring

/-- **Corollary 28**: if $D$ is $(2k)$-wise uniform on $\{-1, 1\}^n$ and $t > 0$, then
$\Pr[|1^\top D| \ge t] \le \sqrt{2}(2kn / (e t^2))^k$. -/
theorem prob_abs_signSum_ge_le {n k : ℕ} {D : PMF (Fin n → Bool)} {t : ℝ}
    [DecidablePred (fun x : Fin n → Bool ↦ t ≤ |signSum x|)]
    (hD : IsKWiseUniform D (2 * k)) (ht : 0 < t) :
    prob D (fun x ↦ t ≤ |signSum x|) ≤
      Real.sqrt 2 * (2 * (k : ℝ) * (n : ℝ) / (Real.exp 1 * t ^ 2)) ^ k := by
  have hmarkov : t ^ (2 * k) * prob D (fun x ↦ t ≤ |signSum x|) ≤
      expect D (fun x ↦ signSum x ^ (2 * k)) := by
    rw [prob_eq_expect, ← expect_const_mul]
    refine expect_mono D fun x ↦ ?_
    split_ifs with hx
    · rw [mul_one, pow_mul, pow_mul, ← sq_abs (signSum x)]
      exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ ht.le hx 2) k
    · rw [mul_zero]
      rw [show signSum x ^ (2 * k) = (signSum x ^ 2) ^ k by rw [pow_mul]]; positivity
  have hle := (le_div_iff₀' (pow_pos ht (2 * k))).mpr
    (hmarkov.trans (expect_signSum_pow_le_of_kWiseUniform hD))
  refine hle.trans_eq ?_
  rw [mul_div_assoc, div_pow, div_pow, mul_pow, mul_pow, pow_mul t 2 k]; ring

/-! ### 5. Fact 29, Claim 30, and Claim 31 -/

/-- **Fact 29** (specification form): conditioning $D$ on an event $G$ of positive probability
produces a distribution $C$ with $\mathrm{TV}(D, C) \le 1 - \Pr[D \in G]$. -/
theorem tvDist_cond_le_of_spec {n : ℕ} (D C : PMF (Fin n → Bool)) (G : Finset (Fin n → Bool))
    (hG : 0 < prob D (· ∈ G))
    (hC : ∀ x, (C x).toReal = if x ∈ G then (D x).toReal / prob D (· ∈ G) else 0) :
    tvDist D C ≤ 1 - prob D (· ∈ G) := by
  set p := prob D (· ∈ G)
  have hp_prob : p = ∑ x ∈ G, (D x).toReal := by
    rw [show p = prob D (· ∈ G) from rfl, prob_eq_expect, expect_eq_sum]
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
    congr 1; ext x; simp
  have hp_le1 : p ≤ 1 := by
    rw [hp_prob, ← sum_pmf_toReal D]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ G) fun _ _ _ ↦ ENNReal.toReal_nonneg
  have hsum_in : ∑ x ∈ G, |(D x).toReal - (C x).toReal| = 1 - p := by
    have hterm : ∀ x ∈ G, |(D x).toReal - (C x).toReal| = (D x).toReal * (p⁻¹ - 1) := fun x hx ↦ by
      rw [hC x, ite_eq_left_iff.mpr (fun h ↦ absurd hx h), div_eq_mul_inv]
      have hle : (D x).toReal ≤ (D x).toReal * p⁻¹ :=
        le_mul_of_one_le_right ENNReal.toReal_nonneg ((one_le_inv₀ hG).mpr hp_le1)
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    rw [sum_congr rfl hterm, ← sum_mul, ← hp_prob]
    field_simp [hG.ne']
  have hsum_out : ∑ x ∈ univ \ G, |(D x).toReal - (C x).toReal| = 1 - p := by
    have hterm : ∀ x ∈ univ \ G, |(D x).toReal - (C x).toReal| = (D x).toReal := fun x hx ↦ by
      rw [hC x, ite_eq_right_iff.mpr (fun h ↦ absurd h (mem_sdiff.mp hx).2), sub_zero,
        abs_of_nonneg ENNReal.toReal_nonneg]
    rw [sum_congr rfl hterm, sum_sdiff_eq_sub (subset_univ G), sum_pmf_toReal, hp_prob]
  rw [tvDist_eq_sum, ← sum_sdiff (subset_univ G) (f := fun x ↦ |(D x).toReal - (C x).toReal|),
    hsum_out, hsum_in]
  linarith

/-- Conditioning a symmetric distribution on a permutation-invariant event preserves
symmetry (specification form). -/
theorem isSymmetricDist_cond_of_spec {n : ℕ} {D C : PMF (Fin n → Bool)}
    (hD : IsSymmetricDist D) {G : Finset (Fin n → Bool)}
    (hGsym : ∀ (σ : Equiv.Perm (Fin n)) (x : Fin n → Bool), x ∘ σ ∈ G ↔ x ∈ G)
    (hC : ∀ x, (C x).toReal = if x ∈ G then (D x).toReal / prob D (· ∈ G) else 0) :
    IsSymmetricDist C := by
  intro σ x
  have htoReal : (C (x ∘ σ)).toReal = (C x).toReal := by
    rw [hC (x ∘ σ), hC x]
    by_cases hx : x ∈ G
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd ((hGsym σ x).mpr hx) h),
        ite_eq_left_iff.mpr (fun h ↦ absurd hx h), hD σ x]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd ((hGsym σ x).mp h) hx),
        ite_eq_right_iff.mpr (fun h ↦ absurd h hx)]
  exact (ENNReal.toReal_eq_toReal_iff' (C.apply_ne_top _) (C.apply_ne_top _)).mp htoReal

private lemma hammingWeight_eq_card_boolSupport {n : ℕ} (x : Fin n → Bool) :
    hammingWeight x = (BooleanFunction.boolSupport x).card := by
  have hsupp : BooleanFunction.boolSupport x = univ.filter fun i : Fin n ↦ x i = true := by
    ext i; simp [BooleanFunction.mem_boolSupport_iff]
  rw [hammingWeight_eq, hsupp]

/-- **Claim 30**: the total variation distance of a symmetric distribution $D$ from uniform equals
the total variation distance of its Hamming weight from $\mathrm{Bin}(n, 1/2)$. -/
theorem tvDist_eq_weight_tvDist_of_isSymmetric {n : ℕ} {D : PMF (Fin n → Bool)}
    (hD : IsSymmetricDist D) :
    tvDist D (uniformPMF n) =
      (1 / 2 : ℝ) * ∑ w ∈ Finset.range (n + 1),
        |prob D (fun x ↦ hammingWeight x = w) -
          prob (uniformPMF n) (fun x ↦ hammingWeight x = w)| := by
  rw [tvDist_eq_sum]
  congr 1
  have hmaps : ∀ x ∈ (univ : Finset (Fin n → Bool)), hammingWeight x ∈ Finset.range (n + 1) := by
    intro x _; rw [mem_range, hammingWeight_eq]
    have hle : (univ.filter fun i : Fin n ↦ x i = true).card ≤ n := by
      simpa [Fintype.card_fin] using card_le_univ (univ.filter fun i ↦ x i = true)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine sum_congr rfl fun w hw ↦ ?_
  have hw_le : w ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hw)
  let x₀ : Fin n → Bool := BooleanFunction.weightVec n w
  have hx₀_wt : hammingWeight x₀ = w := by
    rw [hammingWeight_eq_card_boolSupport]
    exact BooleanFunction.card_boolSupport_weightVec_of_le hw_le
  have hconst : ∀ x ∈ univ.filter (fun x : Fin n → Bool ↦ hammingWeight x = w),
      (D x).toReal - (uniformPMF n x).toReal = (D x₀).toReal - (uniformPMF n x₀).toReal := by
    intro x hx
    have hD_sym : BooleanFunction.IsSymmetric (fun y ↦ (D y).toReal) := fun σ y ↦ by
      dsimp; rw [hD σ y]
    have hsupp_eq : (BooleanFunction.boolSupport x).card =
        (BooleanFunction.boolSupport x₀).card := by
      rw [← hammingWeight_eq_card_boolSupport, ← hammingWeight_eq_card_boolSupport,
        (mem_filter.mp hx).2, hx₀_wt]
    rw [(BooleanFunction.isSymmetric_iff_card_boolSupport_eq.mp hD_sym) x x₀ hsupp_eq,
      uniformPMF_apply_toReal, uniformPMF_apply_toReal]
  have habs_sum : ∑ x ∈ univ.filter (fun x : Fin n → Bool ↦ hammingWeight x = w),
      |(D x).toReal - (uniformPMF n x).toReal| =
      |∑ x ∈ univ.filter (fun x : Fin n → Bool ↦ hammingWeight x = w),
        ((D x).toReal - (uniformPMF n x).toReal)| := by
    let sw := univ.filter (fun x : Fin n → Bool ↦ hammingWeight x = w)
    have h1 : ∑ x ∈ sw, |(D x).toReal - (uniformPMF n x).toReal| =
        (sw.card : ℝ) * |(D x₀).toReal - (uniformPMF n x₀).toReal| := by
      rw [sum_congr rfl fun x hx ↦ congrArg abs (hconst x hx), sum_const, nsmul_eq_mul]
    have h2 : ∑ x ∈ sw, ((D x).toReal - (uniformPMF n x).toReal) =
        (sw.card : ℝ) * ((D x₀).toReal - (uniformPMF n x₀).toReal) := by
      rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
    have habs : |(sw.card : ℝ) * ((D x₀).toReal - (uniformPMF n x₀).toReal)| =
        (sw.card : ℝ) * |(D x₀).toReal - (uniformPMF n x₀).toReal| := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg sw.card)]
    rw [h1, h2, habs]
  rw [habs_sum, Finset.sum_sub_distrib]
  have hprob (μ : PMF (Fin n → Bool)) :
      ∑ x ∈ univ.filter (fun x : Fin n → Bool ↦ hammingWeight x = w), (μ x).toReal =
        prob μ (fun x ↦ hammingWeight x = w) := by
    rw [prob_eq_expect, expect_eq_sum]
    simp only [mul_ite, mul_one, mul_zero, ← Finset.sum_filter]
  rw [hprob D, hprob (uniformPMF n)]

/-- Uniform distribution $W_t$ on strings of Hamming weight $w \le n$. -/
noncomputable def uniformWeightPMF (n w : ℕ) (hw : w ≤ n) : PMF (Fin n → Bool) :=
  let S : Finset (Fin n → Bool) := univ.filter fun x ↦ hammingWeight x = w
  have hSne : S.Nonempty := ⟨BooleanFunction.weightVec n w, mem_filter.mpr ⟨mem_univ _, by
    rw [hammingWeight_eq_card_boolSupport]
    exact BooleanFunction.card_boolSupport_weightVec_of_le hw⟩⟩
  PMF.ofFinset (fun x ↦ if x ∈ S then (S.card : ℝ≥0∞)⁻¹ else 0) S
    (by
      rw [sum_congr rfl fun x hx ↦ ite_eq_left_iff.mpr fun h ↦ absurd hx h, sum_const,
        nsmul_eq_mul, ENNReal.mul_inv_cancel (Nat.cast_ne_zero.mpr hSne.card_pos.ne')
        (ENNReal.natCast_ne_top _)])
    (fun x hx ↦ ite_eq_right_iff.mpr fun h ↦ absurd h hx)

/-- **Claim 31**: for $w \le n$ and $|S| = \ell$,
$|\mathbb{E}[W_t^{[n] \setminus S}]| = |\mathbb{E}[W_t^S]| =
  |\bar{K}(\ell, t)| / \binom{n}{\ell}$. -/
theorem abs_expect_uniformWeightPMF_chi {n w l : ℕ} (hw : w ≤ n)
    {S : Finset (Fin n)} (hS : S.card = l) :
    |expect (uniformWeightPMF n w hw) (chi ℝ Sᶜ)| =
      |expect (uniformWeightPMF n w hw) (chi ℝ S)| ∧
    |expect (uniformWeightPMF n w hw) (chi ℝ S)| = |Krawtchouk.realEval n l (w : ℝ)| := by
  let Wt : Finset (Fin n → Bool) := univ.filter fun x ↦ hammingWeight x = w
  have hsupp : ∀ x : Fin n → Bool, x ∉ Wt → (uniformWeightPMF n w hw x).toReal = 0 := fun x hx ↦ by
    have h0 : uniformWeightPMF n w hw x = 0 := by
      change (if x ∈ Wt then (Wt.card : ℝ≥0∞)⁻¹ else 0) = 0; simp [hx]
    simp [h0]
  have hsym : IsSymmetricDist (uniformWeightPMF n w hw) := fun σ x ↦ by
    have hwt : hammingWeight (x ∘ σ) = hammingWeight x := by
      rw [hammingWeight_eq_card_boolSupport, hammingWeight_eq_card_boolSupport]
      refine Finset.card_bij (fun i _ ↦ σ i)
        (fun i hi ↦ by simpa [BooleanFunction.mem_boolSupport_iff] using hi)
        (fun _ _ _ _ h ↦ σ.injective h)
        (fun j hj ↦ ⟨σ.symm j, by simpa [BooleanFunction.mem_boolSupport_iff] using hj,
          σ.apply_symm_apply j⟩)
    change (if x ∘ σ ∈ Wt then (Wt.card : ℝ≥0∞)⁻¹ else 0) =
      if x ∈ Wt then (Wt.card : ℝ≥0∞)⁻¹ else 0
    simp only [Wt, mem_filter, mem_univ, true_and, hwt]
  constructor
  · have hcompl : expect (uniformWeightPMF n w hw) (chi ℝ Sᶜ) =
        (-1 : ℝ) ^ w * expect (uniformWeightPMF n w hw) (chi ℝ S) := by
      rw [← expect_const_mul, expect_eq_sum, expect_eq_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      by_cases hx : x ∈ Wt
      · have hwt : hammingWeight x = w := (mem_filter.mp hx).2
        have huniv : chi ℝ (univ : Finset (Fin n)) x = (-1 : ℝ) ^ w := by
          rw [chi_eq_prod_signVal, ← prod_filter_mul_prod_filter_not univ (fun i ↦ x i = true)]
          have h1 : ∏ i ∈ univ.filter (fun i : Fin n ↦ x i = true), signVal (x i) =
              (-1 : ℝ) ^ w := by
            rw [prod_congr rfl fun i hi ↦ by rw [(mem_filter.mp hi).2, signVal_true], prod_const,
              ← hwt, hammingWeight_eq]
          have h2 : ∏ i ∈ univ.filter (fun i : Fin n ↦ ¬(x i = true)), signVal (x i) = 1 :=
            prod_eq_one fun i hi ↦ by
              rw [Bool.eq_false_iff.mpr (mem_filter.mp hi).2, signVal_false]
          rw [h1, h2, mul_one]
        have hmul : chi ℝ (univ : Finset (Fin n)) x = chi ℝ Sᶜ x * chi ℝ S x := by
          rw [← chi_union disjoint_compl_left, show Sᶜ ∪ S = univ by ext i; simp]
        have hsc : chi ℝ Sᶜ x = (-1 : ℝ) ^ w * chi ℝ S x := by
          have := congrArg (· * chi ℝ S x) hmul
          rw [mul_assoc, chi_mul_self, mul_one, huniv] at this
          exact this.symm
        rw [hsc]
      · rw [hsupp x hx]; ring
    rw [hcompl, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
  · have hT_eq : ∀ T ∈ (univ : Finset (Fin n)).powersetCard l,
        expect (uniformWeightPMF n w hw) (chi ℝ T) =
          expect (uniformWeightPMF n w hw) (chi ℝ S) := by
      intro T hT
      obtain ⟨σ, hσ⟩ := exists_perm_image_eq ((mem_powersetCard.mp hT).2.trans hS.symm)
      rw [← hσ]
      have hchi : ∀ x : Fin n → Bool, chi ℝ (T.map σ.toEmbedding) x = chi ℝ T (x ∘ σ) := fun x ↦ by
        simp only [chi_eq_prod_signVal, Finset.prod_map, Equiv.coe_toEmbedding, Function.comp_apply]
      rw [expect_eq_sum, expect_eq_sum]
      exact (sum_comp_perm σ (fun y ↦ (uniformWeightPMF n w hw y).toReal * chi ℝ T y)).symm.trans
        (sum_congr rfl fun x _ ↦ by rw [hsym σ x, ← hchi x])
    have hsum_pow : (n.choose l : ℝ) * expect (uniformWeightPMF n w hw) (chi ℝ S) =
        expect (uniformWeightPMF n w hw) (krawtchoukBar n l) := by
      have hcon := sum_congr rfl hT_eq
      rw [sum_const, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul] at hcon
      rw [← hcon]
      simp_rw [expect_eq_sum, krawtchoukBar_eq, mul_sum]
      rw [Finset.sum_comm]
    have hkraw_const : expect (uniformWeightPMF n w hw) (krawtchoukBar n l) =
        (n.choose l : ℝ) * Krawtchouk.realEval n l (w : ℝ) := by
      have hpt : ∀ x, (uniformWeightPMF n w hw x).toReal * krawtchoukBar n l x =
          (uniformWeightPMF n w hw x).toReal * ((n.choose l : ℝ) * Krawtchouk.realEval n l (w : ℝ))
            := fun x ↦ by
        by_cases hx : x ∈ Wt
        · rw [krawtchoukBar_eq_choose_mul_realEval, (mem_filter.mp hx).2]
        · rw [hsupp x hx, zero_mul, zero_mul]
      rw [expect_eq_sum, sum_congr rfl fun x _ ↦ hpt x, ← sum_mul, sum_pmf_toReal, one_mul]
    have hln : l ≤ n := hS ▸ S.card_le_univ.trans_eq (by simp)
    have hch_ne : (n.choose l : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos hln).ne'
    rw [mul_left_cancel₀ hch_ne (hsum_pow.trans hkraw_const)]

end Papers.lipics_ccc_2024_18
