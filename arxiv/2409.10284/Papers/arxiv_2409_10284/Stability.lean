module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ting Du, Xianliang Xu, Wang Kong, Ye Li, and Zhongyi Huang, "Physics-Informed Tailored Finite
Point Operator Network for Parametric Interface Problems", arXiv:2409.10284 (2024-09-16),
https://arxiv.org/abs/2409.10284. Original paper copyright (c) 2024 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2409_10284.Energy

/-!
# Repaired Broken-$H^2$ Stability Estimates (Lemmas 1 and 2)

Formalizes sharp a priori stability estimates for 1D elliptic and singularly perturbed
multi-interface problems (Lemmas 1 and 2 of `appendix.tex`).

## Main declarations

* **Repaired Lemma 1 (`\label{lemma1}`)**: `stability_estimate_1d`.
* **Repaired Lemma 2 (`\label{lemma2}`)**: `singular_stability_estimate_1d_homogeneous`,
  `singular_stability_estimate_1d`.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set
open scoped Interval Topology

namespace Papers.arxiv_2409_10284
section StabilityEstimates

private lemma elliptic_flux_bound {M : ℕ} {a b cMax wMin KP Kflx Srhs E : ℝ}
    {x : Fin (M + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b)
    (hba : 0 < b - a) (hwMin_pos : 0 < wMin)
    (hwMin_le : ∀ j : Fin M, wMin ≤ cellWidth x j)
    (hKflx_eq : Kflx = 3 * (1 / wMin + (b - a) + cMax ^ 2 * (b - a) * KP + 1))
    (hSrhs_nn : 0 ≤ Srhs) (u : BrokenH2 x) (hE_eq : E = brokenH1SemiNormSq u + Srhs)
    {c f : ℝ → ℝ} (hcCont : ContinuousOn c (Set.Icc a b))
    (hfInt : ∀ j : Fin M, IntervalIntegrable f volume (x j.castSucc) (x j.succ))
    (hfSqInt : ∀ j : Fin M, IntervalIntegrable (fun t ↦ f t ^ 2) volume (x j.castSucc) (x j.succ))
    (hc_nn : ∀ t ∈ Set.Icc a b, 0 ≤ c t) (hc_le : ∀ t ∈ Set.Icc a b, c t ≤ cMax)
    (hpoinc : brokenL2NormSq u ≤ KP * E)
    (hf_le : ∀ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2 ≤ Srhs)
    (hpde : ∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
      -(TauCeti.Wkp.iteratedGradient 1 (u j) t 1) +
        c t * TauCeti.Wkp.value 2 (u j) t = f t) :
    ∀ j : Fin M, (1 * leftDerivTrace hx u j) ^ 2 ≤ Kflx * E ∧
      (1 * rightDerivTrace hx u j) ^ 2 ≤ Kflx * E := fun j ↦ by
  have hpde1 : ∀ k : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x k : Set ℝ),
      -(1 : ℝ) * TauCeti.Wkp.iteratedGradient 1 (u k) t 1 +
        c t * TauCeti.Wkp.value 2 (u k) t = f t := fun k ↦ by
    filter_upwards [hpde k] with t ht; simpa only [neg_mul, one_mul] using ht
  have hL_bd := abs_eps_leftDerivTrace_le hx zero_le_one le_rfl hcCont hfInt hfSqInt hc_nn hc_le
    hpde1 j
  have hR_bd := abs_eps_rightDerivTrace_le hx zero_le_one le_rfl hcCont hfInt hfSqInt hc_nn hc_le
    hpde1 j
  rw [Real.sqrt_one, one_mul, one_mul] at hL_bd hR_bd
  have hw_j := cellWidth_pos hx j
  have hw_le : cellWidth x j ≤ b - a := by
    rw [← sum_cellWidth_eq hx]
    exact Finset.single_le_sum (fun k _ ↦ (cellWidth_pos hx k).le) (Finset.mem_univ j)
  have hf_int_nn : 0 ≤ ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2 :=
    intervalIntegral.integral_nonneg (hx.apply_castSucc_lt_succ j).le fun t _ ↦ sq_nonneg _
  have hv_le : ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 ≤ brokenL2NormSq u := by
    rw [brokenL2NormSq_def]
    exact Finset.single_le_sum (f := fun k : Fin M ↦ ‖TauCeti.Wkp.value 2 (u k)‖ ^ 2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hg_le : ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 ≤
      brokenH1SemiNormSq u := by
    rw [brokenH1SemiNormSq_def]
    exact Finset.single_le_sum
      (f := fun k : Fin M ↦ ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u k))‖ ^ 2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hsq_bound : ∀ z : ℝ,
      |z| ≤ (1 / Real.sqrt (cellWidth x j)) *
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ +
        Real.sqrt (cellWidth x j) * Real.sqrt (∫ t in (x j.castSucc)..(x j.succ), f t ^ 2) +
        cMax * Real.sqrt (cellWidth x j) * ‖TauCeti.Wkp.value 2 (u j)‖ →
      z ^ 2 ≤ Kflx * E := fun z hz ↦ by
    have hz2 : z ^ 2 ≤
        ((1 / Real.sqrt (cellWidth x j)) *
          ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ +
          Real.sqrt (cellWidth x j) * Real.sqrt (∫ t in (x j.castSucc)..(x j.succ), f t ^ 2) +
          cMax * Real.sqrt (cellWidth x j) * ‖TauCeti.Wkp.value 2 (u j)‖) ^ 2 := by
      rw [← sq_abs z]; exact pow_le_pow_left₀ (abs_nonneg z) hz 2
    have h1 : ((1 / Real.sqrt (cellWidth x j)) *
        ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖) ^ 2 ≤
        (1 / wMin) * brokenH1SemiNormSq u := by
      rw [mul_pow, div_pow, one_pow, Real.sq_sqrt hw_j.le]
      exact mul_le_mul (div_le_div_of_nonneg_left zero_le_one hwMin_pos (hwMin_le j)) hg_le
        (sq_nonneg _) (by positivity)
    have h2 : (Real.sqrt (cellWidth x j) *
        Real.sqrt (∫ t in (x j.castSucc)..(x j.succ), f t ^ 2)) ^ 2 ≤ (b - a) * Srhs := by
      rw [mul_pow, Real.sq_sqrt hw_j.le, Real.sq_sqrt hf_int_nn]
      exact mul_le_mul hw_le (hf_le j) hf_int_nn hba.le
    have h3 : (cMax * Real.sqrt (cellWidth x j) * ‖TauCeti.Wkp.value 2 (u j)‖) ^ 2 ≤
        cMax ^ 2 * (b - a) * (KP * E) := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hw_j.le]
      have hwv : cellWidth x j * ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 ≤ (b - a) * (KP * E) :=
        mul_le_mul hw_le (hv_le.trans hpoinc) (sq_nonneg _) hba.le
      calc cMax ^ 2 * cellWidth x j * ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2
          = cMax ^ 2 * (cellWidth x j * ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2) := by ring
        _ ≤ cMax ^ 2 * ((b - a) * (KP * E)) := mul_le_mul_of_nonneg_left hwv (sq_nonneg cMax)
        _ = cMax ^ 2 * (b - a) * (KP * E) := by ring
    let A := (1 / Real.sqrt (cellWidth x j)) *
      ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖
    let B := Real.sqrt (cellWidth x j) * Real.sqrt (∫ t in (x j.castSucc)..(x j.succ), f t ^ 2)
    let D := cMax * Real.sqrt (cellWidth x j) * ‖TauCeti.Wkp.value 2 (u j)‖
    have h3sq : (A + B + D) ^ 2 ≤ 3 * (A ^ 2 + B ^ 2 + D ^ 2) := by
      have hnonneg : 0 ≤ (A - B) ^ 2 + (A - D) ^ 2 + (B - D) ^ 2 := by positivity
      have hid : 3 * (A ^ 2 + B ^ 2 + D ^ 2) - (A + B + D) ^ 2 =
          (A - B) ^ 2 + (A - D) ^ 2 + (B - D) ^ 2 := by ring
      linarith
    have hKflx_expand : Kflx * E =
        3 * ((1 / wMin) * brokenH1SemiNormSq u + (b - a) * Srhs + cMax ^ 2 * (b - a) * (KP * E) +
          ((1 / wMin) * Srhs + (b - a) * brokenH1SemiNormSq u + E)) := by
      rw [hKflx_eq, hE_eq]; ring
    have hextra : 0 ≤ (1 / wMin) * Srhs + (b - a) * brokenH1SemiNormSq u + E := by
      rw [hE_eq]
      exact add_nonneg
        (add_nonneg (mul_nonneg (div_nonneg zero_le_one hwMin_pos.le) hSrhs_nn)
          (mul_nonneg hba.le (brokenH1SemiNormSq_nonneg u)))
        (add_nonneg (brokenH1SemiNormSq_nonneg u) hSrhs_nn)
    linarith
  rw [one_mul, one_mul]
  exact ⟨hsq_bound (leftDerivTrace hx u j) hL_bd, hsq_bound (rightDerivTrace hx u j) hR_bd⟩

private lemma elliptic_jump_sum_bound {M : ℕ} {a b Ktr Kflx δ E : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b)
    (hKtr_pos : 0 < Ktr) (hKflx_pos : 0 < Kflx) (hδ_pos : 0 < δ)
    (aJump bJump : Fin (M - 1) → ℝ) (u : BrokenH2 x) (hE_pos : 0 ≤ E)
    (htr : ∀ i : Fin (M - 1), rightTrace hx u (interiorLeftCell i) ^ 2 ≤ Ktr * E)
    (hflx : ∀ j : Fin M, (1 * leftDerivTrace hx u j) ^ 2 ≤ Kflx * E ∧
      (1 * rightDerivTrace hx u j) ^ 2 ≤ Kflx * E) :
    -∑ i : Fin (M - 1),
        (aJump i * ((1 : ℝ) * leftDerivTrace hx u (interiorRightCell i)) +
          rightTrace hx u (interiorLeftCell i) * bJump i) ≤
      (M : ℝ) * δ * (Kflx + Ktr) * E +
        (1 / (4 * δ)) * ∑ i : Fin (M - 1), (aJump i ^ 2 + bJump i ^ 2) := by
  have hyoung : ∀ X Y : ℝ, -(X * Y) ≤ δ * Y ^ 2 + (1 / (4 * δ)) * X ^ 2 := fun X Y ↦ by
    have hy := sq_nonneg (X + 2 * δ * Y)
    have h4 : 4 * δ * (δ * Y ^ 2 + (1 / (4 * δ)) * X ^ 2 + X * Y) = (X + 2 * δ * Y) ^ 2 := by
      field_simp [hδ_pos.ne']; ring
    nlinarith
  rw [← Finset.sum_neg_distrib]
  have hterm : ∀ i : Fin (M - 1),
      -(aJump i * ((1 : ℝ) * leftDerivTrace hx u (interiorRightCell i)) +
        rightTrace hx u (interiorLeftCell i) * bJump i) ≤
      δ * (Kflx + Ktr) * E + (1 / (4 * δ)) * (aJump i ^ 2 + bJump i ^ 2) := fun i ↦ by
    have h1 := hyoung (aJump i) ((1 : ℝ) * leftDerivTrace hx u (interiorRightCell i))
    have h2 := hyoung (bJump i) (rightTrace hx u (interiorLeftCell i))
    have hflx_i := (hflx (interiorRightCell i)).1
    have htr_i := htr i
    have h1_scaled : δ * ((1 : ℝ) * leftDerivTrace hx u (interiorRightCell i)) ^ 2 +
        (1 / (4 * δ)) * aJump i ^ 2 ≤
        δ * (Kflx * E) + (1 / (4 * δ)) * aJump i ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left hflx_i hδ_pos.le) le_rfl
    have h2_scaled : δ * rightTrace hx u (interiorLeftCell i) ^ 2 +
        (1 / (4 * δ)) * bJump i ^ 2 ≤
        δ * (Ktr * E) + (1 / (4 * δ)) * bJump i ^ 2 :=
      add_le_add (mul_le_mul_of_nonneg_left htr_i hδ_pos.le) le_rfl
    have hsum_rhs : (δ * (Kflx * E) + (1 / (4 * δ)) * aJump i ^ 2) +
        (δ * (Ktr * E) + (1 / (4 * δ)) * bJump i ^ 2) =
        δ * (Kflx + Ktr) * E + (1 / (4 * δ)) * (aJump i ^ 2 + bJump i ^ 2) := by ring
    linarith
  calc ∑ i : Fin (M - 1),
        -(aJump i * ((1 : ℝ) * leftDerivTrace hx u (interiorRightCell i)) +
          rightTrace hx u (interiorLeftCell i) * bJump i)
      ≤ ∑ i : Fin (M - 1),
          (δ * (Kflx + Ktr) * E + (1 / (4 * δ)) * (aJump i ^ 2 + bJump i ^ 2)) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ((M - 1 : ℕ) : ℝ) * (δ * (Kflx + Ktr) * E) +
          (1 / (4 * δ)) * ∑ i : Fin (M - 1), (aJump i ^ 2 + bJump i ^ 2) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum]
    _ ≤ (M : ℝ) * δ * (Kflx + Ktr) * E +
          (1 / (4 * δ)) * ∑ i : Fin (M - 1), (aJump i ^ 2 + bJump i ^ 2) := by
        have hm1 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
        have hmul1 : ((M - 1 : ℕ) : ℝ) * (δ * (Kflx + Ktr) * E) ≤
            (M : ℝ) * (δ * (Kflx + Ktr) * E) :=
          mul_le_mul_of_nonneg_right hm1
            (mul_nonneg (mul_nonneg hδ_pos.le (add_nonneg hKflx_pos.le hKtr_pos.le)) hE_pos)
        linarith [show (M : ℝ) * (δ * (Kflx + Ktr) * E) = (M : ℝ) * δ * (Kflx + Ktr) * E by ring]

private lemma elliptic_h1_bound {M : ℕ} {a b KP Ktr Kflx δ C₁ Fsq Jsq Srhs E : ℝ}
    {x : Fin (M + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M)
    (hKP_pos : 0 < KP) (hKtr_pos : 0 < Ktr) (hKflx_pos : 0 < Kflx)
    (hδ_eq : δ = 1 / (2 * ((M : ℝ) + 3) * (KP + Ktr + Kflx + 1))) (hδ_pos : 0 < δ)
    (hC₁_eq : C₁ = 1 + 1 / (2 * δ))
    {c f : ℝ → ℝ} (hcCont : ContinuousOn c (Set.Icc a b))
    (hfInt : ∀ j : Fin M, IntervalIntegrable f volume (x j.castSucc) (x j.succ))
    (hfSqInt : ∀ j : Fin M, IntervalIntegrable (fun t ↦ f t ^ 2) volume (x j.castSucc) (x j.succ))
    (hc_nn : ∀ t ∈ Set.Icc a b, 0 ≤ c t)
    (aJump bJump : Fin (M - 1) → ℝ) (p₀ q₀ : ℝ) (u : BrokenH2 x)
    (hFsq_eq : Fsq = ∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2)
    (hJsq_eq : Jsq = ∑ i : Fin (M - 1), (aJump i ^ 2 + bJump i ^ 2))
    (hSrhs_eq : Srhs = Fsq + Jsq + p₀ ^ 2 + q₀ ^ 2)
    (hE_eq : E = brokenH1SemiNormSq u + Srhs) (hE_pos : 0 ≤ E)
    (hpoinc : brokenL2NormSq u ≤ KP * E)
    (htr : ∀ i : Fin (M - 1), rightTrace hx u (interiorLeftCell i) ^ 2 ≤ Ktr * E)
    (hflx : ∀ j : Fin M, (1 * leftDerivTrace hx u j) ^ 2 ≤ Kflx * E ∧
      (1 * rightDerivTrace hx u j) ^ 2 ≤ Kflx * E)
    (hpde : ∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
      -(TauCeti.Wkp.iteratedGradient 1 (u j) t 1) +
        c t * TauCeti.Wkp.value 2 (u j) t = f t)
    (hjmp : ∀ i : Fin (M - 1),
      interiorJump hx u i = aJump i ∧ interiorDerivJump hx u i = bJump i)
    (hL : leftBdyTrace hx hM u = p₀) (hR : rightBdyTrace hx hM u = q₀) :
    brokenH1SemiNormSq u ≤ C₁ * Srhs := by
  have hpde_eps : ∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
      -(1 : ℝ) * TauCeti.Wkp.iteratedGradient 1 (u j) t 1 +
        c t * TauCeti.Wkp.value 2 (u j) t = f t := fun j ↦ by
    filter_upwards [hpde j] with t ht; simpa only [neg_mul, one_mul] using ht
  have hjmp_eps : ∀ i : Fin (M - 1),
      interiorJump hx u i = aJump i ∧ (1 : ℝ) * interiorDerivJump hx u i = bJump i := fun i ↦
    ⟨(hjmp i).1, by rw [one_mul]; exact (hjmp i).2⟩
  have henergy := singular_energy_identity_1d hx hM hcCont hfInt hpde_eps hjmp_eps hL hR
  rw [one_mul] at henergy
  have hc_nonneg_int : 0 ≤ ∑ j : Fin M,
      ∫ t in (x j.castSucc)..(x j.succ), c t * cellRep hx u j t ^ 2 := by
    refine Finset.sum_nonneg fun j _ ↦ intervalIntegral.integral_nonneg
      (hx.apply_castSucc_lt_succ j).le fun t ht ↦ ?_
    exact mul_nonneg (hc_nn t (cellIcc_subset_Icc hx j ht)) (sq_nonneg _)
  have hf_pair : ∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t * cellRep hx u j t ≤
      δ * (KP * E) + (1 / (4 * δ)) * Fsq := by
    have hf0 := integral_f_mul_cellRep_le hx hfInt hfSqInt hδ_pos u
    have hδp : δ * brokenL2NormSq u ≤ δ * (KP * E) := mul_le_mul_of_nonneg_left hpoinc hδ_pos.le
    rw [hFsq_eq]
    linarith
  have hyoung : ∀ X Y : ℝ, - (X * Y) ≤ δ * Y ^ 2 + (1 / (4 * δ)) * X ^ 2 := fun X Y ↦ by
    have hy := sq_nonneg (X + 2 * δ * Y)
    have h4 : 4 * δ * (δ * Y ^ 2 + (1 / (4 * δ)) * X ^ 2 + X * Y) = (X + 2 * δ * Y) ^ 2 := by
      field_simp [hδ_pos.ne']; ring
    nlinarith
  have hyoung_pos : ∀ X Y : ℝ, X * Y ≤ δ * Y ^ 2 + (1 / (4 * δ)) * X ^ 2 := fun X Y ↦ by
    have hy := sq_nonneg (X - 2 * δ * Y)
    have h4 : 4 * δ * (δ * Y ^ 2 + (1 / (4 * δ)) * X ^ 2 - X * Y) = (X - 2 * δ * Y) ^ 2 := by
      field_simp [hδ_pos.ne']; ring
    nlinarith
  have hbdy_q : (1 : ℝ) * (q₀ * rightDerivTrace hx u ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩) ≤
      δ * (Kflx * E) + (1 / (4 * δ)) * q₀ ^ 2 := by
    rw [one_mul]
    exact (hyoung_pos q₀ _).trans (by
      have hflx_R := (hflx ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩).2
      rw [one_mul] at hflx_R; gcongr)
  have hbdy_p : -(1 : ℝ) * (p₀ * leftDerivTrace hx u ⟨0, hM⟩) ≤
      δ * (Kflx * E) + (1 / (4 * δ)) * p₀ ^ 2 := by
    have heq : -(1 : ℝ) * (p₀ * leftDerivTrace hx u ⟨0, hM⟩) =
        -(p₀ * leftDerivTrace hx u ⟨0, hM⟩) := by ring
    rw [heq]
    exact (hyoung p₀ _).trans (by
      have hflx_L := (hflx ⟨0, hM⟩).1
      rw [one_mul] at hflx_L; gcongr)
  have hjump_sum := elliptic_jump_sum_bound hx hKtr_pos hKflx_pos hδ_pos aJump bJump u
    hE_pos htr hflx
  rw [← hJsq_eq] at hjump_sum
  have hdelta_tot : δ * (KP * E) + δ * (Kflx * E) + δ * (Kflx * E) +
      (M : ℝ) * δ * (Kflx + Ktr) * E ≤ (1 / 2 : ℝ) * E := by
    have hcoeff : δ * (KP + 2 * Kflx + (M : ℝ) * (Kflx + Ktr)) ≤ 1 / 2 := by
      have hnum : KP + 2 * Kflx + (M : ℝ) * (Kflx + Ktr) ≤
          ((M : ℝ) + 3) * (KP + Ktr + Kflx + 1) := by
        have hrem : 0 ≤ 2 * KP + 3 * Ktr + Kflx + (M : ℝ) * KP + (M : ℝ) * 1 + 3 := by positivity
        linarith [show ((M : ℝ) + 3) * (KP + Ktr + Kflx + 1) =
          KP + 2 * Kflx + (M : ℝ) * (Kflx + Ktr) +
            (2 * KP + 3 * Ktr + Kflx + (M : ℝ) * KP + (M : ℝ) * 1 + 3) by ring]
      have hprod : δ * (((M : ℝ) + 3) * (KP + Ktr + Kflx + 1)) = 1 / 2 := by
        rw [hδ_eq]; field_simp [((by positivity : 0 < ((M : ℝ) + 3) * (KP + Ktr + Kflx +
          1))).ne']
      have := mul_le_mul_of_nonneg_left hnum hδ_pos.le
      linarith
    have hfac : δ * (KP * E) + δ * (Kflx * E) + δ * (Kflx * E) +
        (M : ℝ) * δ * (Kflx + Ktr) * E =
        (δ * (KP + 2 * Kflx + (M : ℝ) * (Kflx + Ktr))) * E := by ring
    rw [hfac]; exact mul_le_mul_of_nonneg_right hcoeff hE_pos
  have hrhs_sum : (1 / (4 * δ)) * Fsq + (1 / (4 * δ)) * q₀ ^ 2 +
      (1 / (4 * δ)) * p₀ ^ 2 + (1 / (4 * δ)) * Jsq = (1 / (4 * δ)) * Srhs := by
    rw [hSrhs_eq]; ring
  have hlin : brokenH1SemiNormSq u ≤ (1 / 2 : ℝ) * E + (1 / (4 * δ)) * Srhs := by
    linarith
  rw [hE_eq] at hlin
  have h2 : brokenH1SemiNormSq u ≤ Srhs + 2 * ((1 / (4 * δ)) * Srhs) := by
    have : (2 : ℝ) * ((1 / 2 : ℝ) * (brokenH1SemiNormSq u + Srhs) + (1 / (4 * δ)) * Srhs) =
        brokenH1SemiNormSq u + Srhs + 2 * ((1 / (4 * δ)) * Srhs) := by ring
    linarith
  have h4eq : 2 * ((1 / (4 * δ)) * Srhs) = (1 / (2 * δ)) * Srhs := by ring
  rw [hC₁_eq, add_mul, one_mul]
  linarith

private lemma elliptic_trace_bound {M : ℕ} {a b wMin KP Ktr Srhs E : ℝ}
    {x : Fin (M + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b)
    (hba : 0 < b - a) (hwMin_pos : 0 < wMin) (hwMin_le : ∀ j : Fin M, wMin ≤ cellWidth x j)
    (hKP_pos : 0 < KP) (hKtr_eq : Ktr = (4 / wMin + 6 * (b - a)) * (KP + 1))
    (hSrhs_nn : 0 ≤ Srhs) (u : BrokenH2 x) (hE_eq : E = brokenH1SemiNormSq u + Srhs)
    (hE_pos : 0 ≤ E) (hpoinc : brokenL2NormSq u ≤ KP * E) :
    ∀ i : Fin (M - 1), rightTrace hx u (interiorLeftCell i) ^ 2 ≤ Ktr * E := fun i ↦ by
  let j := interiorLeftCell i
  have hrt := rightTrace_sq_le hx u j
  have hw_le : cellWidth x j ≤ b - a := by
    rw [← sum_cellWidth_eq hx]
    exact Finset.single_le_sum (fun k _ ↦ (cellWidth_pos hx k).le) (Finset.mem_univ j)
  have hinv_le : 4 / cellWidth x j ≤ 4 / wMin :=
    div_le_div_of_nonneg_left (by norm_num) hwMin_pos (hwMin_le j)
  have hv_le : ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 ≤ brokenL2NormSq u := by
    rw [brokenL2NormSq_def]
    exact Finset.single_le_sum (f := fun k : Fin M ↦ ‖TauCeti.Wkp.value 2 (u k)‖ ^ 2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hg_le : ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 ≤
      brokenH1SemiNormSq u := by
    rw [brokenH1SemiNormSq_def]
    exact Finset.single_le_sum
      (f := fun k : Fin M ↦ ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u k))‖ ^ 2)
      (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have ht1 : (4 / cellWidth x j) * ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 ≤ (4 / wMin) * (KP * E) :=
    mul_le_mul hinv_le (hv_le.trans hpoinc) (sq_nonneg _) (by positivity)
  have hh1_E : brokenH1SemiNormSq u ≤ E := by
    rw [hE_eq]; exact le_add_of_nonneg_right hSrhs_nn
  have ht2 : 6 * cellWidth x j * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 ≤
      6 * (b - a) * E := by
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hw_le (by norm_num : (0 : ℝ) ≤ 6))
      (hg_le.trans hh1_E) (sq_nonneg _) (by positivity)
    linarith
  have hKP1 : 1 ≤ KP + 1 := by linarith
  have ht2' : 6 * (b - a) * E ≤ 6 * (b - a) * (KP + 1) * E := by
    have := mul_le_mul_of_nonneg_left hKP1
      (mul_nonneg (by positivity : (0 : ℝ) ≤ 6 * (b - a)) hE_pos)
    linarith
  have hKtr_expand : Ktr * E = (4 / wMin) * (KP * E) + (4 / wMin) * E +
      6 * (b - a) * (KP + 1) * E := by
    rw [hKtr_eq]; ring
  have h4wE : 0 ≤ (4 / wMin) * E := by positivity
  linarith

/-- **Repaired Lemma 1 (`appendix.tex:75-90`, `\label{lemma1}`): 1D Multi-Interface Elliptic
Stability Estimate.**
On a strict interval subdivision `x : Fin (M + 1) → ℝ` of `[a, b]` (`0 < M`), if `0 ≤ c(t) ≤ cMax`
on `[a, b]` and `u : BrokenH2 x` solves `-u'' + c u = f` a.e. on each cell `(x_j, x_{j+1})` with
interior jumps `[u]|_{x_{i+1}} = aJump i`, `[u']|_{x_{i+1}} = bJump i` and boundary traces
`u(a^+) = p₀`, `u(b^-) = q₀`, then there exists an explicit positive constant `C > 0`
(depending only on `a, b, cMax, M`, and the mesh widths, and completely independent of `u, f`,
`aJump, bJump, p₀, q₀`) such that:
`brokenH2NormSq u ≤ C * (∑ j, ∫_{x_j}^{x_{j+1}} f(t)^2 dt + ∑ i,
  (aJump i^2 + bJump i^2) + p₀^2 + q₀^2)`. -/
theorem stability_estimate_1d {M : ℕ} {a b cMax : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M)
    {c : ℝ → ℝ} (hcCont : ContinuousOn c (Set.Icc a b))
    (hc_nn : ∀ t ∈ Set.Icc a b, 0 ≤ c t) (hc_le : ∀ t ∈ Set.Icc a b, c t ≤ cMax) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (f : ℝ → ℝ)
        (_hfInt : ∀ j : Fin M, IntervalIntegrable f volume (x j.castSucc) (x j.succ))
        (_hfSqInt : ∀ j : Fin M,
          IntervalIntegrable (fun t ↦ f t ^ 2) volume (x j.castSucc) (x j.succ))
        (aJump bJump : Fin (M - 1) → ℝ) (p₀ q₀ : ℝ) (u : BrokenH2 x),
        (∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
          -(TauCeti.Wkp.iteratedGradient 1 (u j) t 1) +
            c t * TauCeti.Wkp.value 2 (u j) t = f t) →
        (∀ i : Fin (M - 1),
          interiorJump hx u i = aJump i ∧ interiorDerivJump hx u i = bJump i) →
        leftBdyTrace hx hM u = p₀ →
        rightBdyTrace hx hM u = q₀ →
        brokenH2NormSq u ≤
          C * ((∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2) +
            (∑ i : Fin (M - 1), (aJump i ^ 2 + bJump i ^ 2)) + p₀ ^ 2 + q₀ ^ 2) := by
  have hba : 0 < b - a := by
    rw [← sum_cellWidth_eq hx]
    exact Finset.sum_pos (fun j _ ↦ cellWidth_pos hx j) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have hab : a ≤ b := by linarith
  have hcMax_nn : 0 ≤ cMax :=
    (hc_nn a (Set.left_mem_Icc.2 hab)).trans (hc_le a (Set.left_mem_Icc.2 hab))
  obtain ⟨wMin, hwMin_eq⟩ :
      ∃ wMin : ℝ, wMin = Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (cellWidth x) := ⟨_, rfl⟩
  have hwMin_pos : 0 < wMin := by
    rw [hwMin_eq, Finset.lt_inf'_iff ⟨⟨0, hM⟩, Finset.mem_univ _⟩]
    intro j _; exact cellWidth_pos hx j
  have hwMin_le : ∀ j : Fin M, wMin ≤ cellWidth x j := fun j ↦ by
    rw [hwMin_eq]; exact Finset.inf'_le (cellWidth x) (Finset.mem_univ j)
  obtain ⟨KP, hKP_eq⟩ :
      ∃ KP : ℝ, KP = 8 * (b - a) ^ 2 + 6 * (M : ℝ) * (b - a) + 6 * (b - a) + 1 := ⟨_, rfl⟩
  have hKP_pos : 0 < KP := by rw [hKP_eq]; positivity
  obtain ⟨Ktr, hKtr_eq⟩ : ∃ Ktr : ℝ, Ktr = (4 / wMin + 6 * (b - a)) * (KP + 1) := ⟨_, rfl⟩
  have hKtr_pos : 0 < Ktr := by rw [hKtr_eq]; positivity
  obtain ⟨Kflx, hKflx_eq⟩ :
      ∃ Kflx : ℝ, Kflx = 3 * (1 / wMin + (b - a) + cMax ^ 2 * (b - a) * KP + 1) := ⟨_, rfl⟩
  have hKflx_pos : 0 < Kflx := by rw [hKflx_eq]; positivity
  obtain ⟨δ, hδ_eq⟩ : ∃ δ : ℝ, δ = 1 / (2 * ((M : ℝ) + 3) * (KP + Ktr + Kflx + 1)) := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  obtain ⟨C₁, hC₁_eq⟩ : ∃ C₁ : ℝ, C₁ = 1 + 1 / (2 * δ) := ⟨_, rfl⟩
  have hC₁_pos : 0 < C₁ := by rw [hC₁_eq]; positivity
  obtain ⟨C, hC_eq⟩ : ∃ C : ℝ, C = (KP + 1 + 2 * cMax ^ 2 * KP + 2) * (C₁ + 1) := ⟨_, rfl⟩
  have hC_pos : 0 < C := by rw [hC_eq]; positivity
  refine ⟨C, hC_pos, fun f hfInt hfSqInt aJump bJump p₀ q₀ u hpde hjmp hL hR ↦ ?_⟩
  obtain ⟨Fsq, hFsq_eq⟩ :
      ∃ Fsq : ℝ, Fsq = ∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2 := ⟨_, rfl⟩
  obtain ⟨Jsq, hJsq_eq⟩ :
      ∃ Jsq : ℝ, Jsq = ∑ i : Fin (M - 1), (aJump i ^ 2 + bJump i ^ 2) := ⟨_, rfl⟩
  obtain ⟨Srhs, hSrhs_eq⟩ : ∃ Srhs : ℝ, Srhs = Fsq + Jsq + p₀ ^ 2 + q₀ ^ 2 := ⟨_, rfl⟩
  have hFsq_nn : 0 ≤ Fsq := by
    rw [hFsq_eq]; exact Finset.sum_nonneg fun j _ ↦
      intervalIntegral.integral_nonneg (hx.apply_castSucc_lt_succ j).le fun t _ ↦ sq_nonneg _
  have hJsq_nn : 0 ≤ Jsq := by
    rw [hJsq_eq]; exact Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hSrhs_nn : 0 ≤ Srhs := by rw [hSrhs_eq]; positivity
  obtain ⟨E, hE_eq⟩ : ∃ E : ℝ, E = brokenH1SemiNormSq u + Srhs := ⟨_, rfl⟩
  have hE_pos : 0 ≤ E := by rw [hE_eq]; exact add_nonneg (brokenH1SemiNormSq_nonneg u) hSrhs_nn
  have ha_sum : ∑ i : Fin (M - 1), aJump i ^ 2 ≤ Jsq := by
    rw [hJsq_eq]; exact Finset.sum_le_sum fun i _ ↦ le_add_of_nonneg_right (sq_nonneg _)
  have hpoinc : brokenL2NormSq u ≤ KP * E := by
    have hp := brokenL2NormSq_le_poincare hx hM u
    have hjump_eq : ∑ i : Fin (M - 1), interiorJump hx u i ^ 2 =
        ∑ i : Fin (M - 1), aJump i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by rw [(hjmp i).1]
    rw [hL, hjump_eq] at hp
    have h1 : 6 * (b - a) * p₀ ^ 2 ≤ (6 * (b - a)) * Srhs :=
      mul_le_mul_of_nonneg_left
        (by rw [hSrhs_eq]; linarith [sq_nonneg q₀, hFsq_nn, hJsq_nn]) (by positivity)
    have h2 : 6 * (M : ℝ) * (b - a) * ∑ i : Fin (M - 1), aJump i ^ 2 ≤
        (6 * (M : ℝ) * (b - a)) * Srhs :=
      mul_le_mul_of_nonneg_left
        (by rw [hSrhs_eq]; linarith [sq_nonneg p₀, sq_nonneg q₀, hFsq_nn, ha_sum])
        (by positivity)
    have hKP_rhs : (6 * (b - a) + 6 * (M : ℝ) * (b - a)) * Srhs ≤ KP * Srhs :=
      mul_le_mul_of_nonneg_right (by rw [hKP_eq]; nlinarith [sq_nonneg (b - a)]) hSrhs_nn
    have hKP_h1 : (8 * (b - a) ^ 2) * brokenH1SemiNormSq u ≤ KP * brokenH1SemiNormSq u :=
      mul_le_mul_of_nonneg_right (by rw [hKP_eq]; nlinarith) (brokenH1SemiNormSq_nonneg u)
    have hE_expand : KP * E = KP * brokenH1SemiNormSq u + KP * Srhs := by
      rw [hE_eq]; ring
    linarith
  have htr := elliptic_trace_bound hx hba hwMin_pos hwMin_le hKP_pos hKtr_eq
    hSrhs_nn u hE_eq hE_pos hpoinc
  have hf_le : ∀ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2 ≤ Srhs := fun j ↦ by
    have : ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2 ≤ Fsq := by
      rw [hFsq_eq]; exact Finset.single_le_sum
        (f := fun k : Fin M ↦ ∫ t in (x k.castSucc)..(x k.succ), f t ^ 2)
        (fun k _ ↦ intervalIntegral.integral_nonneg
          (hx.apply_castSucc_lt_succ k).le fun t _ ↦ sq_nonneg _) (Finset.mem_univ j)
    rw [hSrhs_eq]; linarith [sq_nonneg p₀, sq_nonneg q₀, hJsq_nn]
  have hflx := elliptic_flux_bound hx hba hwMin_pos hwMin_le hKflx_eq
    hSrhs_nn u hE_eq hcCont hfInt hfSqInt hc_nn hc_le hpoinc hf_le hpde
  have hh1_bound := elliptic_h1_bound hx hM hKP_pos hKtr_pos hKflx_pos hδ_eq hδ_pos hC₁_eq
    hcCont hfInt hfSqInt hc_nn aJump bJump p₀ q₀ u hFsq_eq hJsq_eq hSrhs_eq
    hE_eq hE_pos hpoinc htr hflx hpde hjmp hL hR
  have hh2_semi := brokenH2SemiNormSq_le_of_ode hx hcCont hfSqInt hc_nn hc_le hpde
  have hE_le : E ≤ (C₁ + 1) * Srhs := by rw [hE_eq]; linarith
  have hFsq_le : Fsq ≤ Srhs := by rw [hSrhs_eq]; linarith [sq_nonneg p₀, sq_nonneg q₀, hJsq_nn]
  rw [brokenH2NormSq_def, ← hFsq_eq, ← hJsq_eq, ← hSrhs_eq]
  calc brokenL2NormSq u + brokenH1SemiNormSq u + brokenH2SemiNormSq u
      ≤ KP * E + C₁ * Srhs + (2 * cMax ^ 2 * (KP * E) + 2 * Fsq) := by
        have h2c : 2 * cMax ^ 2 * brokenL2NormSq u ≤ 2 * cMax ^ 2 * (KP * E) :=
          mul_le_mul_of_nonneg_left hpoinc (by positivity)
        linarith
    _ ≤ KP * ((C₁ + 1) * Srhs) + C₁ * Srhs +
          (2 * cMax ^ 2 * (KP * ((C₁ + 1) * Srhs)) + 2 * Srhs) := by
        have h1e : KP * E ≤ KP * ((C₁ + 1) * Srhs) :=
          mul_le_mul_of_nonneg_left hE_le hKP_pos.le
        have h2e : 2 * cMax ^ 2 * (KP * E) ≤ 2 * cMax ^ 2 * (KP * ((C₁ + 1) * Srhs)) :=
          mul_le_mul_of_nonneg_left h1e (by positivity)
        linarith
    _ ≤ C * Srhs := by
        have hc_ge : KP * ((C₁ + 1) * Srhs) + C₁ * Srhs +
            (2 * cMax ^ 2 * (KP * ((C₁ + 1) * Srhs)) + 2 * Srhs) ≤
            (KP + 1 + 2 * cMax ^ 2 * KP + 2) * (C₁ + 1) * Srhs := by
          have hdiff : (KP + 1 + 2 * cMax ^ 2 * KP + 2) * (C₁ + 1) * Srhs -
              (KP * ((C₁ + 1) * Srhs) + C₁ * Srhs +
                (2 * cMax ^ 2 * (KP * ((C₁ + 1) * Srhs)) + 2 * Srhs)) =
              (2 * C₁ + 1) * Srhs := by ring
          have hpos : 0 ≤ (2 * C₁ + 1) * Srhs := by positivity
          linarith
        rw [hC_eq]; exact hc_ge

/-- **Repaired Lemma 2a (`appendix.tex:183-198`, `\label{lemma2}`): $\varepsilon$-Uniform Stability
Estimate for Homogeneous Interface/Boundary Data.**
When `0 < eps ≤ 1` and `0 < c₀ ≤ c(t)` on `[a, b]`,
  any `u : BrokenH2 x` solving `-eps u'' + c u = f`
with vanishing jumps and boundary conditions satisfies:
`brokenEpsNormSq eps u ≤ (2 / (c₀ * min 1 c₀)) * ∑ j, ∫_{x_j}^{x_{j+1}} f(t)^2 dt`,
with constant completely independent of `eps`, `M`, `h`, `cMax`, and `f`. -/
theorem singular_stability_estimate_1d_homogeneous {M : ℕ} {a b c₀ : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M)
    {eps : ℝ} (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    {c f : ℝ → ℝ} (hcCont : ContinuousOn c (Set.Icc a b))
    (hfInt : ∀ j : Fin M, IntervalIntegrable f volume (x j.castSucc) (x j.succ))
    (hfSqInt : ∀ j : Fin M, IntervalIntegrable (fun t ↦ f t ^ 2) volume (x j.castSucc) (x j.succ))
    (hc_pos : ∀ t ∈ Set.Icc a b, c₀ ≤ c t) (hc₀ : 0 < c₀)
    {u : BrokenH2 x}
    (hpde : ∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
      -eps * TauCeti.Wkp.iteratedGradient 1 (u j) t 1 +
        c t * TauCeti.Wkp.value 2 (u j) t = f t)
    (hjmp : ∀ i : Fin (M - 1), interiorJump hx u i = 0 ∧ eps * interiorDerivJump hx u i = 0)
    (hL : leftBdyTrace hx hM u = 0) (hR : rightBdyTrace hx hM u = 0) :
    brokenEpsNormSq eps u ≤
      (2 / (c₀ * min 1 c₀)) * ∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2 := by
  have henergy := singular_energy_identity_1d hx hM hcCont hfInt hpde hjmp hL hR
  simp only [zero_mul, mul_zero, sub_self, Finset.sum_const_zero, add_zero, sub_zero] at henergy
  have hc_lb := integral_c_cellRep_sq_ge hx hcCont hc_pos u
  have hf_ub := integral_f_mul_cellRep_le hx hfInt hfSqInt (half_pos hc₀) u
  have hcomb : eps * brokenH1SemiNormSq u + (c₀ / 2) * brokenL2NormSq u ≤
      (1 / (2 * c₀)) * ∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2 := by
    have h4c : 1 / (4 * (c₀ / 2)) = 1 / (2 * c₀) := by field_simp [hc₀.ne']; ring
    rw [h4c] at hf_ub
    linarith
  have hmin_pos : 0 < min 1 c₀ := lt_min zero_lt_one hc₀
  have heps_norm_le : brokenEpsNormSq eps u ≤
      (4 / min 1 c₀) * (eps * brokenH1SemiNormSq u + (c₀ / 2) * brokenL2NormSq u) := by
    rw [brokenEpsNormSq_def, brokenH1NormSq_def]
    have hl2_nn : 0 ≤ brokenL2NormSq u := brokenL2NormSq_nonneg u
    have hh1_nn : 0 ≤ brokenH1SemiNormSq u := brokenH1SemiNormSq_nonneg u
    have h_l2 : (eps + 1) * brokenL2NormSq u ≤ 2 * brokenL2NormSq u := by nlinarith
    have h1 : 1 ≤ 4 / min 1 c₀ := by
      rw [le_div_iff₀ hmin_pos]; linarith [min_le_left (1 : ℝ) c₀]
    have h2 : 2 ≤ (4 / min 1 c₀) * (c₀ / 2) := by
      rw [div_mul_div_comm, le_div_iff₀ (by positivity)]
      have : min 1 c₀ ≤ c₀ := min_le_right 1 c₀
      nlinarith
    have h1_term : eps * brokenH1SemiNormSq u ≤ (4 / min 1 c₀) * (eps * brokenH1SemiNormSq u) :=
      le_mul_of_one_le_left (mul_nonneg heps0.le hh1_nn) h1
    have h2_term : 2 * brokenL2NormSq u ≤ (4 / min 1 c₀) * ((c₀ / 2) * brokenL2NormSq u) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right h2 hl2_nn
    linarith
  have hprod : (4 / min 1 c₀) * (1 / (2 * c₀)) = 2 / (c₀ * min 1 c₀) := by
    field_simp [hc₀.ne', hmin_pos.ne']; norm_num
  calc brokenEpsNormSq eps u
      ≤ (4 / min 1 c₀) * (eps * brokenH1SemiNormSq u + (c₀ / 2) * brokenL2NormSq u) := heps_norm_le
    _ ≤ (4 / min 1 c₀) * ((1 / (2 * c₀)) *
          ∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2) :=
        mul_le_mul_of_nonneg_left hcomb (by positivity)
    _ = (2 / (c₀ * min 1 c₀)) * ∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2 := by
        rw [← mul_assoc, hprod]

private lemma singular_jump_sum_bound {M : ℕ} {a b Ktr Kflx δ eps : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    (hKtr_pos : 0 < Ktr) (hKflx_pos : 0 < Kflx) (hδ_pos : 0 < δ)
    (aJump bJump : Fin (M - 1) → ℝ) (u : BrokenH2 x)
    (W E : ℝ) (hE_nn : 0 ≤ E) (hWE : W ≤ E)
    (htr : ∀ i : Fin (M - 1),
      Real.sqrt eps * rightTrace hx u (interiorLeftCell i) ^ 2 ≤ Ktr * W)
    (hflx : ∀ j : Fin M, (eps * leftDerivTrace hx u j) ^ 2 ≤ Kflx * E ∧
      (eps * rightDerivTrace hx u j) ^ 2 ≤ Kflx * E) :
    -∑ i : Fin (M - 1),
        (aJump i * (eps * leftDerivTrace hx u (interiorRightCell i)) +
          rightTrace hx u (interiorLeftCell i) * bJump i) ≤
      (M : ℝ) * δ * (Kflx + Ktr) * E +
        (1 / (4 * δ)) * ((1 / Real.sqrt eps) *
          ∑ i : Fin (M - 1), (aJump i ^ 2 + bJump i ^ 2)) := by
  have hsr_pos : 0 < Real.sqrt eps := Real.sqrt_pos.mpr heps0
  have hone_le_inv_sr : 1 ≤ 1 / Real.sqrt eps := by
    rw [le_div_iff₀ hsr_pos]
    have hsr_le : Real.sqrt eps ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt heps1
    linarith
  have hyoung : ∀ X Y : ℝ, -(X * Y) ≤ δ * Y ^ 2 + (1 / (4 * δ)) * X ^ 2 := fun X Y ↦ by
    have hy := sq_nonneg (X + 2 * δ * Y)
    have h4 : 4 * δ * (δ * Y ^ 2 + (1 / (4 * δ)) * X ^ 2 + X * Y) = (X + 2 * δ * Y) ^ 2 := by
      field_simp [hδ_pos.ne']; ring
    nlinarith
  rw [← Finset.sum_neg_distrib]
  have hterm : ∀ i : Fin (M - 1),
      -(aJump i * (eps * leftDerivTrace hx u (interiorRightCell i)) +
        rightTrace hx u (interiorLeftCell i) * bJump i) ≤
      δ * (Kflx + Ktr) * E +
        (1 / (4 * δ)) * ((1 / Real.sqrt eps) * (aJump i ^ 2 + bJump i ^ 2)) := fun i ↦ by
    have h1 := hyoung (aJump i) (eps * leftDerivTrace hx u (interiorRightCell i))
    have hsr4_pos : 0 < Real.sqrt (Real.sqrt eps) := Real.sqrt_pos.mpr hsr_pos
    have hsr4_sq : Real.sqrt (Real.sqrt eps) ^ 2 = Real.sqrt eps := Real.sq_sqrt hsr_pos.le
    have h2 := hyoung (bJump i / Real.sqrt (Real.sqrt eps))
      (Real.sqrt (Real.sqrt eps) * rightTrace hx u (interiorLeftCell i))
    have hprod_eq : (bJump i / Real.sqrt (Real.sqrt eps)) *
        (Real.sqrt (Real.sqrt eps) * rightTrace hx u (interiorLeftCell i)) =
        rightTrace hx u (interiorLeftCell i) * bJump i := by
      field_simp [hsr4_pos.ne']
    rw [hprod_eq, mul_pow, div_pow, hsr4_sq] at h2
    have ha_le : aJump i ^ 2 ≤ (1 / Real.sqrt eps) * aJump i ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hone_le_inv_sr
    have hb_eq : bJump i ^ 2 / Real.sqrt eps = (1 / Real.sqrt eps) * bJump i ^ 2 := by ring
    have hflx_i := (hflx (interiorRightCell i)).1
    have htr_i := htr i
    have htr_E : Ktr * W ≤ Ktr * E := mul_le_mul_of_nonneg_left hWE hKtr_pos.le
    rw [hb_eq] at h2
    have h1_scaled : δ * (eps * leftDerivTrace hx u (interiorRightCell i)) ^ 2 +
        (1 / (4 * δ)) * aJump i ^ 2 ≤
        δ * (Kflx * E) + (1 / (4 * δ)) * ((1 / Real.sqrt eps) * aJump i ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left hflx_i hδ_pos.le)
        (mul_le_mul_of_nonneg_left ha_le (by positivity))
    have h2_scaled : δ * (Real.sqrt eps * rightTrace hx u (interiorLeftCell i) ^ 2) +
        (1 / (4 * δ)) * ((1 / Real.sqrt eps) * bJump i ^ 2) ≤
        δ * (Ktr * E) + (1 / (4 * δ)) * ((1 / Real.sqrt eps) * bJump i ^ 2) :=
      add_le_add (mul_le_mul_of_nonneg_left (htr_i.trans htr_E) hδ_pos.le) le_rfl
    have hsum_rhs : (δ * (Kflx * E) + (1 / (4 * δ)) * ((1 / Real.sqrt eps) * aJump i ^ 2)) +
        (δ * (Ktr * E) + (1 / (4 * δ)) * ((1 / Real.sqrt eps) * bJump i ^ 2)) =
        δ * (Kflx + Ktr) * E +
          (1 / (4 * δ)) * ((1 / Real.sqrt eps) * (aJump i ^ 2 + bJump i ^ 2)) := by ring
    linarith
  calc ∑ i : Fin (M - 1),
        -(aJump i * (eps * leftDerivTrace hx u (interiorRightCell i)) +
          rightTrace hx u (interiorLeftCell i) * bJump i)
      ≤ ∑ i : Fin (M - 1),
          (δ * (Kflx + Ktr) * E +
            (1 / (4 * δ)) * ((1 / Real.sqrt eps) * (aJump i ^ 2 + bJump i ^ 2))) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = ((M - 1 : ℕ) : ℝ) * (δ * (Kflx + Ktr) * E) +
          (1 / (4 * δ)) * ((1 / Real.sqrt eps) *
            ∑ i : Fin (M - 1), (aJump i ^ 2 + bJump i ^ 2)) := by
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, ← Finset.mul_sum, ← Finset.mul_sum]
    _ ≤ (M : ℝ) * δ * (Kflx + Ktr) * E +
          (1 / (4 * δ)) * ((1 / Real.sqrt eps) *
            ∑ i : Fin (M - 1), (aJump i ^ 2 + bJump i ^ 2)) := by
        have hm1 : ((M - 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast Nat.sub_le M 1
        have hmul1 : ((M - 1 : ℕ) : ℝ) * (δ * (Kflx + Ktr) * E) ≤
            (M : ℝ) * (δ * (Kflx + Ktr) * E) :=
          mul_le_mul_of_nonneg_right hm1
            (mul_nonneg (mul_nonneg hδ_pos.le (add_nonneg hKflx_pos.le hKtr_pos.le)) hE_nn)
        calc ((M - 1 : ℕ) : ℝ) * (δ * (Kflx + Ktr) * E) +
              (1 / (4 * δ)) * ((1 / Real.sqrt eps) *
                ∑ i : Fin (M - 1), (aJump i ^ 2 + bJump i ^ 2))
            ≤ (M : ℝ) * (δ * (Kflx + Ktr) * E) +
                (1 / (4 * δ)) * ((1 / Real.sqrt eps) *
                  ∑ i : Fin (M - 1), (aJump i ^ 2 + bJump i ^ 2)) := add_le_add_left hmul1 _
          _ = (M : ℝ) * δ * (Kflx + Ktr) * E +
                (1 / (4 * δ)) * ((1 / Real.sqrt eps) *
                  ∑ i : Fin (M - 1), (aJump i ^ 2 + bJump i ^ 2)) := by ring

private lemma singular_flux_bound {M : ℕ} {a b c₀ cMax wMin Kflx eps Fsq Jsq Srhs W E : ℝ}
    {x : Fin (M + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1)
    {c f : ℝ → ℝ} (hcCont : ContinuousOn c (Set.Icc a b))
    (hfInt : ∀ j : Fin M, IntervalIntegrable f volume (x j.castSucc) (x j.succ))
    (hfSqInt : ∀ j : Fin M, IntervalIntegrable (fun t ↦ f t ^ 2) volume (x j.castSucc) (x j.succ))
    (hc_pos : ∀ t ∈ Set.Icc a b, c₀ ≤ c t) (hc_le : ∀ t ∈ Set.Icc a b, c t ≤ cMax) (hc₀ : 0 < c₀)
    (hwMin_pos : 0 < wMin) (hwMin_le : ∀ j : Fin M, wMin ≤ cellWidth x j)
    (hKflx_eq : Kflx = 3 * (1 / wMin + (b - a) + cMax ^ 2 * (b - a) + 1))
    {p₀ q₀ : ℝ} {u : BrokenH2 x}
    (hFsq_eq : Fsq = ∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2)
    (hJsq_nn : 0 ≤ Jsq)
    (hSrhs_eq : Srhs = Fsq + (1 / Real.sqrt eps) * (Jsq + p₀ ^ 2 + q₀ ^ 2))
    (hSrhs_nn : 0 ≤ Srhs)
    (hW_def : W = eps * brokenH1SemiNormSq u + brokenL2NormSq u) (hW_nn : 0 ≤ W)
    (hE_eq : E = W + Srhs)
    (hpde : ∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
      -eps * TauCeti.Wkp.iteratedGradient 1 (u j) t 1 +
        c t * TauCeti.Wkp.value 2 (u j) t = f t) :
    ∀ j : Fin M, (eps * leftDerivTrace hx u j) ^ 2 ≤ Kflx * E ∧
      (eps * rightDerivTrace hx u j) ^ 2 ≤ Kflx * E := fun j ↦ by
  have hf_le : ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2 ≤ Srhs := by
    have : ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2 ≤ Fsq := by
      rw [hFsq_eq]; exact Finset.single_le_sum
        (f := fun k : Fin M ↦ ∫ t in (x k.castSucc)..(x k.succ), f t ^ 2)
        (fun k _ ↦ intervalIntegral.integral_nonneg
          (hx.apply_castSucc_lt_succ k).le fun t _ ↦ sq_nonneg _) (Finset.mem_univ j)
    have hinv_nn : 0 ≤ 1 / Real.sqrt eps := div_nonneg zero_le_one (Real.sqrt_nonneg eps)
    rw [hSrhs_eq]
    nlinarith [sq_nonneg p₀, sq_nonneg q₀, hJsq_nn, hinv_nn]
  have hv_le : ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 ≤ W := by
    rw [hW_def, brokenL2NormSq_def]
    have : ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 ≤ ∑ k : Fin M, ‖TauCeti.Wkp.value 2 (u k)‖ ^ 2 :=
      Finset.single_le_sum (f := fun k : Fin M ↦ ‖TauCeti.Wkp.value 2 (u k)‖ ^ 2)
        (fun k _ ↦ sq_nonneg _) (Finset.mem_univ j)
    nlinarith [brokenH1SemiNormSq_nonneg u]
  have hg_le : eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 ≤ W := by
    rw [hW_def, brokenH1SemiNormSq_def, Finset.mul_sum]
    have : eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 ≤
        ∑ k : Fin M, eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u k))‖ ^ 2 :=
      Finset.single_le_sum
        (f := fun k : Fin M ↦ eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u k))‖ ^ 2)
        (fun k _ ↦ by positivity) (Finset.mem_univ j)
    nlinarith [brokenL2NormSq_nonneg u]
  rw [hKflx_eq, hE_eq]
  exact flux_sq_le_of_ode hx heps0.le heps1 hcCont hfInt hfSqInt
    (fun t ht ↦ hc₀.le.trans (hc_pos t ht)) hc_le hwMin_pos hwMin_le hW_nn hSrhs_nn hpde j
    hv_le hg_le hf_le

private lemma singular_w_bound {M : ℕ} {a b c₀ Ktr Kflx α₀ δ C₁ eps Fsq Jsq Srhs W E : ℝ}
    {x : Fin (M + 1) → ℝ} (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M)
    (heps0 : 0 < eps) (heps1 : eps ≤ 1) (hc₀ : 0 < c₀)
    (hKtr_pos : 0 < Ktr) (hKflx_pos : 0 < Kflx)
    (hα₀_eq : α₀ = min 1 (c₀ / 2)) (hα₀_pos : 0 < α₀)
    (hδ_eq : δ = α₀ / (2 * ((M : ℝ) + 3) * (Ktr + Kflx + 1))) (hδ_pos : 0 < δ)
    (hC₁_eq : C₁ = 1 / (2 * c₀) + 1 / (4 * δ))
    {c f : ℝ → ℝ} (hcCont : ContinuousOn c (Set.Icc a b))
    (hfInt : ∀ j : Fin M, IntervalIntegrable f volume (x j.castSucc) (x j.succ))
    (hfSqInt : ∀ j : Fin M, IntervalIntegrable (fun t ↦ f t ^ 2) volume (x j.castSucc) (x j.succ))
    (hc_pos : ∀ t ∈ Set.Icc a b, c₀ ≤ c t)
    (aJump bJump : Fin (M - 1) → ℝ) (p₀ q₀ : ℝ) (u : BrokenH2 x)
    (hFsq_eq : Fsq = ∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2)
    (hJsq_eq : Jsq = ∑ i : Fin (M - 1), (aJump i ^ 2 + bJump i ^ 2))
    (hSrhs_eq : Srhs = Fsq + (1 / Real.sqrt eps) * (Jsq + p₀ ^ 2 + q₀ ^ 2))
    (hFsq_nn : 0 ≤ Fsq) (hJsq_nn : 0 ≤ Jsq) (hSrhs_nn : 0 ≤ Srhs)
    (hW_def : W = eps * brokenH1SemiNormSq u + brokenL2NormSq u)
    (hE_eq : E = W + Srhs) (hE_nn : 0 ≤ E)
    (htr : ∀ i : Fin (M - 1),
      Real.sqrt eps * rightTrace hx u (interiorLeftCell i) ^ 2 ≤ Ktr * W)
    (hflx : ∀ j : Fin M, (eps * leftDerivTrace hx u j) ^ 2 ≤ Kflx * E ∧
      (eps * rightDerivTrace hx u j) ^ 2 ≤ Kflx * E)
    (hpde : ∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
      -eps * TauCeti.Wkp.iteratedGradient 1 (u j) t 1 +
        c t * TauCeti.Wkp.value 2 (u j) t = f t)
    (hjmp : ∀ i : Fin (M - 1),
      interiorJump hx u i = aJump i ∧ eps * interiorDerivJump hx u i = bJump i)
    (hL : leftBdyTrace hx hM u = p₀) (hR : rightBdyTrace hx hM u = q₀) :
    W ≤ (2 * C₁ / α₀ + 1) * Srhs := by
  have hsr_pos : 0 < Real.sqrt eps := Real.sqrt_pos.mpr heps0
  have hone_le_inv_sr : 1 ≤ 1 / Real.sqrt eps := by
    rw [le_div_iff₀ hsr_pos]
    have hsr_le : Real.sqrt eps ≤ 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt heps1
    linarith
  have henergy := singular_energy_identity_1d hx hM hcCont hfInt hpde hjmp hL hR
  have hc_lb := integral_c_cellRep_sq_ge hx hcCont hc_pos u
  have hf_ub := integral_f_mul_cellRep_le hx hfInt hfSqInt (half_pos hc₀) u
  have h4c : 1 / (4 * (c₀ / 2)) = 1 / (2 * c₀) := by field_simp [hc₀.ne']; ring
  rw [h4c] at hf_ub
  have hf_pair : ∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t * cellRep hx u j t ≤
      (c₀ / 2) * brokenL2NormSq u + (1 / (2 * c₀)) * Fsq := by
    rw [hFsq_eq]; exact hf_ub
  have hyoung : ∀ X Y : ℝ, -(X * Y) ≤ δ * Y ^ 2 + (1 / (4 * δ)) * X ^ 2 := fun X Y ↦ by
    have hy := sq_nonneg (X + 2 * δ * Y)
    have h4 : 4 * δ * (δ * Y ^ 2 + (1 / (4 * δ)) * X ^ 2 + X * Y) = (X + 2 * δ * Y) ^ 2 := by
      field_simp [hδ_pos.ne']; ring
    nlinarith
  have hyoung_pos : ∀ X Y : ℝ, X * Y ≤ δ * Y ^ 2 + (1 / (4 * δ)) * X ^ 2 := fun X Y ↦ by
    have hy := sq_nonneg (X - 2 * δ * Y)
    have h4 : 4 * δ * (δ * Y ^ 2 + (1 / (4 * δ)) * X ^ 2 - X * Y) = (X - 2 * δ * Y) ^ 2 := by
      field_simp [hδ_pos.ne']; ring
    nlinarith
  have hbdy_q : eps * (q₀ * rightDerivTrace hx u ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩) ≤
      δ * (Kflx * E) + (1 / (4 * δ)) * q₀ ^ 2 := by
    have heq : eps * (q₀ * rightDerivTrace hx u ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩) =
        q₀ * (eps * rightDerivTrace hx u ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩) := by ring
    rw [heq]
    exact (hyoung_pos q₀ _).trans (by
      have hflx_R := (hflx ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩).2; gcongr)
  have hbdy_p : -(eps * (p₀ * leftDerivTrace hx u ⟨0, hM⟩)) ≤
      δ * (Kflx * E) + (1 / (4 * δ)) * p₀ ^ 2 := by
    have heq : -(eps * (p₀ * leftDerivTrace hx u ⟨0, hM⟩)) =
        -(p₀ * (eps * leftDerivTrace hx u ⟨0, hM⟩)) := by ring
    rw [heq]
    exact (hyoung p₀ _).trans (by
      have hflx_L := (hflx ⟨0, hM⟩).1; gcongr)
  have hWE : W ≤ E := by rw [hE_eq]; exact le_add_of_nonneg_right hSrhs_nn
  have hjump_sum := singular_jump_sum_bound hx heps0 heps1 hKtr_pos hKflx_pos hδ_pos aJump bJump u
    W E hE_nn hWE htr hflx
  rw [← hJsq_eq] at hjump_sum
  have hdelta_tot : δ * (Kflx * E) + δ * (Kflx * E) +
      (M : ℝ) * δ * (Kflx + Ktr) * E ≤ (α₀ / 2) * E := by
    have hcoeff : δ * (2 * Kflx + (M : ℝ) * (Kflx + Ktr)) ≤ α₀ / 2 := by
      have hnum : 2 * Kflx + (M : ℝ) * (Kflx + Ktr) ≤
          ((M : ℝ) + 3) * (Ktr + Kflx + 1) := by
        have hM_nn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
        have hrem : 0 ≤ (M : ℝ) * 1 + 3 * Ktr + Kflx + 3 := by
          linarith [hKtr_pos, hKflx_pos]
        linarith [show ((M : ℝ) + 3) * (Ktr + Kflx + 1) =
          2 * Kflx + (M : ℝ) * (Kflx + Ktr) + ((M : ℝ) * 1 + 3 * Ktr + Kflx + 3) by ring]
      have hden_pos : 0 < 2 * ((M : ℝ) + 3) * (Ktr + Kflx + 1) :=
        mul_pos (mul_pos (by norm_num) (by linarith [(Nat.cast_nonneg M : (0 : ℝ) ≤ M)]))
          (by linarith [hKtr_pos, hKflx_pos])
      have hprod : δ * (((M : ℝ) + 3) * (Ktr + Kflx + 1)) = α₀ / 2 := by
        rw [hδ_eq]; field_simp [hden_pos.ne']
      calc δ * (2 * Kflx + (M : ℝ) * (Kflx + Ktr))
          ≤ δ * (((M : ℝ) + 3) * (Ktr + Kflx + 1)) := mul_le_mul_of_nonneg_left hnum hδ_pos.le
        _ = α₀ / 2 := hprod
    calc δ * (Kflx * E) + δ * (Kflx * E) + (M : ℝ) * δ * (Kflx + Ktr) * E
        = (δ * (2 * Kflx + (M : ℝ) * (Kflx + Ktr))) * E := by ring
      _ ≤ (α₀ / 2) * E := mul_le_mul_of_nonneg_right hcoeff hE_nn
  have hpq_le : p₀ ^ 2 + q₀ ^ 2 ≤ (1 / Real.sqrt eps) * (p₀ ^ 2 + q₀ ^ 2) :=
    le_mul_of_one_le_left (add_nonneg (sq_nonneg _) (sq_nonneg _)) hone_le_inv_sr
  have hrhs_tot : (1 / (2 * c₀)) * Fsq + (1 / (4 * δ)) * q₀ ^ 2 + (1 / (4 * δ)) * p₀ ^ 2 +
      (1 / (4 * δ)) * ((1 / Real.sqrt eps) * Jsq) ≤ C₁ * Srhs := by
    have h4d_nn : 0 ≤ 1 / (4 * δ) :=
      div_nonneg zero_le_one (mul_nonneg (by norm_num) hδ_pos.le)
    have h2c_nn : 0 ≤ 1 / (2 * c₀) :=
      div_nonneg zero_le_one (mul_nonneg (by norm_num) hc₀.le)
    have hinv_nn : 0 ≤ 1 / Real.sqrt eps :=
      div_nonneg zero_le_one hsr_pos.le
    have hC1_ge1 : 1 / (2 * c₀) ≤ C₁ := by
      rw [hC₁_eq]; exact le_add_of_nonneg_right h4d_nn
    have hC1_ge2 : 1 / (4 * δ) ≤ C₁ := by
      rw [hC₁_eq]; exact le_add_of_nonneg_left h2c_nn
    have h1 : (1 / (2 * c₀)) * Fsq ≤ C₁ * Fsq :=
      mul_le_mul_of_nonneg_right hC1_ge1 hFsq_nn
    have hq_le : q₀ ^ 2 + p₀ ^ 2 + (1 / Real.sqrt eps) * Jsq ≤
        (1 / Real.sqrt eps) * (Jsq + p₀ ^ 2 + q₀ ^ 2) := by
      calc q₀ ^ 2 + p₀ ^ 2 + (1 / Real.sqrt eps) * Jsq
          = (1 / Real.sqrt eps) * Jsq + (p₀ ^ 2 + q₀ ^ 2) := by ring
        _ ≤ (1 / Real.sqrt eps) * Jsq + (1 / Real.sqrt eps) * (p₀ ^ 2 + q₀ ^ 2) :=
            add_le_add le_rfl hpq_le
        _ = (1 / Real.sqrt eps) * (Jsq + p₀ ^ 2 + q₀ ^ 2) := by ring
    have h2 : (1 / (4 * δ)) * (q₀ ^ 2 + p₀ ^ 2 + (1 / Real.sqrt eps) * Jsq) ≤
        C₁ * ((1 / Real.sqrt eps) * (Jsq + p₀ ^ 2 + q₀ ^ 2)) :=
      (mul_le_mul_of_nonneg_left hq_le h4d_nn).trans
        (mul_le_mul_of_nonneg_right hC1_ge2
          (mul_nonneg hinv_nn (add_nonneg (add_nonneg hJsq_nn (sq_nonneg p₀)) (sq_nonneg q₀))))
    calc (1 / (2 * c₀)) * Fsq + (1 / (4 * δ)) * q₀ ^ 2 + (1 / (4 * δ)) * p₀ ^ 2 +
          (1 / (4 * δ)) * ((1 / Real.sqrt eps) * Jsq)
        = (1 / (2 * c₀)) * Fsq + (1 / (4 * δ)) * (q₀ ^ 2 + p₀ ^ 2 + (1 / Real.sqrt eps) * Jsq) := by
          ring
      _ ≤ C₁ * Fsq + C₁ * ((1 / Real.sqrt eps) * (Jsq + p₀ ^ 2 + q₀ ^ 2)) := add_le_add h1 h2
      _ = C₁ * Srhs := by rw [hSrhs_eq]; ring
  have hα₀_W : α₀ * W ≤ eps * brokenH1SemiNormSq u + (c₀ / 2) * brokenL2NormSq u := by
    have h1 : α₀ ≤ 1 := by rw [hα₀_eq]; exact min_le_left 1 (c₀ / 2)
    have h2 : α₀ ≤ c₀ / 2 := by rw [hα₀_eq]; exact min_le_right 1 (c₀ / 2)
    calc α₀ * W
        = α₀ * (eps * brokenH1SemiNormSq u) + α₀ * brokenL2NormSq u := by rw [hW_def]; ring
      _ ≤ 1 * (eps * brokenH1SemiNormSq u) + (c₀ / 2) * brokenL2NormSq u :=
          add_le_add
            (mul_le_mul_of_nonneg_right h1 (mul_nonneg heps0.le (brokenH1SemiNormSq_nonneg u)))
            (mul_le_mul_of_nonneg_right h2 (brokenL2NormSq_nonneg u))
      _ = eps * brokenH1SemiNormSq u + (c₀ / 2) * brokenL2NormSq u := by ring
  have hlin : α₀ * W ≤ (α₀ / 2) * E + C₁ * Srhs := by
    have hsub1 : α₀ * W ≤
        (∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t * cellRep hx u j t) +
          eps * (q₀ * rightDerivTrace hx u ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩) +
          -(eps * (p₀ * leftDerivTrace hx u ⟨0, hM⟩)) +
          (-∑ i : Fin (M - 1),
            (aJump i * (eps * leftDerivTrace hx u (interiorRightCell i)) +
              rightTrace hx u (interiorLeftCell i) * bJump i)) -
          (c₀ / 2) * brokenL2NormSq u := by
      linarith [hc_lb, henergy, hα₀_W]
    have hsub2 :
        (∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t * cellRep hx u j t) +
          eps * (q₀ * rightDerivTrace hx u ⟨M - 1, Nat.sub_lt hM Nat.one_pos⟩) +
          -(eps * (p₀ * leftDerivTrace hx u ⟨0, hM⟩)) +
          (-∑ i : Fin (M - 1),
            (aJump i * (eps * leftDerivTrace hx u (interiorRightCell i)) +
              rightTrace hx u (interiorLeftCell i) * bJump i)) -
          (c₀ / 2) * brokenL2NormSq u ≤
        ((c₀ / 2) * brokenL2NormSq u + (1 / (2 * c₀)) * Fsq) +
          (δ * (Kflx * E) + (1 / (4 * δ)) * q₀ ^ 2) +
          (δ * (Kflx * E) + (1 / (4 * δ)) * p₀ ^ 2) +
          ((M : ℝ) * δ * (Kflx + Ktr) * E + (1 / (4 * δ)) * ((1 / Real.sqrt eps) * Jsq)) -
          (c₀ / 2) * brokenL2NormSq u :=
      sub_le_sub_right
        (add_le_add (add_le_add (add_le_add hf_pair hbdy_q) hbdy_p) hjump_sum) _
    have hsub3 :
        ((c₀ / 2) * brokenL2NormSq u + (1 / (2 * c₀)) * Fsq) +
          (δ * (Kflx * E) + (1 / (4 * δ)) * q₀ ^ 2) +
          (δ * (Kflx * E) + (1 / (4 * δ)) * p₀ ^ 2) +
          ((M : ℝ) * δ * (Kflx + Ktr) * E + (1 / (4 * δ)) * ((1 / Real.sqrt eps) * Jsq)) -
          (c₀ / 2) * brokenL2NormSq u ≤
        (α₀ / 2) * E + C₁ * Srhs := by
      linarith [hdelta_tot, hrhs_tot]
    exact (hsub1.trans hsub2).trans hsub3
  have hE_le : E ≤ W + Srhs := hE_eq.le
  have h2 : (α₀ / 2) * W ≤ (C₁ + α₀ / 2) * Srhs := by
    have hαE : (α₀ / 2) * E ≤ (α₀ / 2) * (W + Srhs) :=
      mul_le_mul_of_nonneg_left hE_le (by positivity)
    linarith
  have hprod : (2 / α₀) * ((C₁ + α₀ / 2) * Srhs) = (2 * C₁ / α₀ + 1) * Srhs := by
    field_simp [hα₀_pos.ne']
  have hW_eq : (2 / α₀) * ((α₀ / 2) * W) = W := by field_simp [hα₀_pos.ne']
  calc W = (2 / α₀) * ((α₀ / 2) * W) := hW_eq.symm
    _ ≤ (2 / α₀) * ((C₁ + α₀ / 2) * Srhs) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = (2 * C₁ / α₀ + 1) * Srhs := hprod

/-- **Repaired Lemma 2b (`appendix.tex:183-198`, `\label{lemma2}`): General Singular Perturbation
Stability Estimate with Explicit `ε^(-1/2)` Jump Scaling.**
For `0 < eps ≤ 1` and `0 < c₀ ≤ c(t) ≤ cMax` on `[a, b]`, if `u : BrokenH2 x` solves
`-eps u'' + c u = f` with jumps `[u]|_{x_{i+1}} = aJump i`, `[eps u']|_{x_{i+1}} = bJump i`,
and boundary values `u(a^+) = p₀`, `u(b^-) = q₀`, then:
`brokenEpsNormSq eps u ≤ C * (∑ j, ∫_{x_j}^{x_{j+1}} f(t)^2 dt + (1 / √eps) * (∑ i,
  (aJump i^2 + bJump i^2) + p₀^2 + q₀^2))`,
with `C > 0` independent of `eps, f, aJump, bJump, p₀, q₀`. -/
theorem singular_stability_estimate_1d {M : ℕ} {a b c₀ cMax : ℝ} {x : Fin (M + 1) → ℝ}
    (hx : Order.IsStrictIntervalSubdivision x a b) (hM : 0 < M)
    {c : ℝ → ℝ} (hcCont : ContinuousOn c (Set.Icc a b))
    (hc_pos : ∀ t ∈ Set.Icc a b, c₀ ≤ c t) (hc_le : ∀ t ∈ Set.Icc a b, c t ≤ cMax)
    (hc₀ : 0 < c₀) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (eps : ℝ) (_heps0 : 0 < eps) (_heps1 : eps ≤ 1)
        (f : ℝ → ℝ)
        (_hfInt : ∀ j : Fin M, IntervalIntegrable f volume (x j.castSucc) (x j.succ))
        (_hfSqInt : ∀ j : Fin M,
          IntervalIntegrable (fun t ↦ f t ^ 2) volume (x j.castSucc) (x j.succ))
        (aJump bJump : Fin (M - 1) → ℝ) (p₀ q₀ : ℝ) (u : BrokenH2 x),
        (∀ j : Fin M, ∀ᵐ t ∂volume.restrict (cellInterval x j : Set ℝ),
          -eps * TauCeti.Wkp.iteratedGradient 1 (u j) t 1 +
            c t * TauCeti.Wkp.value 2 (u j) t = f t) →
        (∀ i : Fin (M - 1),
          interiorJump hx u i = aJump i ∧ eps * interiorDerivJump hx u i = bJump i) →
        leftBdyTrace hx hM u = p₀ →
        rightBdyTrace hx hM u = q₀ →
        brokenEpsNormSq eps u ≤
          C * ((∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2) +
            (1 / Real.sqrt eps) *
              ((∑ i : Fin (M - 1), (aJump i ^ 2 + bJump i ^ 2)) + p₀ ^ 2 + q₀ ^ 2)) := by
  have hba : 0 < b - a := by
    rw [← sum_cellWidth_eq hx]
    exact Finset.sum_pos (fun j _ ↦ cellWidth_pos hx j) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  have hab : a ≤ b := by linarith
  have hcMax_nn : 0 ≤ cMax :=
    (hc₀.le.trans (hc_pos a (Set.left_mem_Icc.2 hab))).trans
      (hc_le a (Set.left_mem_Icc.2 hab))
  let wMin : ℝ := Finset.univ.inf' ⟨⟨0, hM⟩, Finset.mem_univ _⟩ (cellWidth x)
  have hwMin_pos : 0 < wMin := by
    rw [Finset.lt_inf'_iff ⟨⟨0, hM⟩, Finset.mem_univ _⟩]; intro j _; exact cellWidth_pos hx j
  have hwMin_le : ∀ j : Fin M, wMin ≤ cellWidth x j := fun j ↦
    Finset.inf'_le (cellWidth x) (Finset.mem_univ j)
  obtain ⟨Ktr, hKtr_eq⟩ : ∃ Ktr : ℝ, Ktr = 1 / wMin + 2 := ⟨_, rfl⟩
  have hKtr_pos : 0 < Ktr := by rw [hKtr_eq]; positivity
  obtain ⟨Kflx, hKflx_eq⟩ :
      ∃ Kflx : ℝ, Kflx = 3 * (1 / wMin + (b - a) + cMax ^ 2 * (b - a) + 1) := ⟨_, rfl⟩
  have hKflx_pos : 0 < Kflx := by rw [hKflx_eq]; positivity
  obtain ⟨α₀, hα₀_eq⟩ : ∃ α₀ : ℝ, α₀ = min 1 (c₀ / 2) := ⟨_, rfl⟩
  have hα₀_pos : 0 < α₀ := by rw [hα₀_eq]; exact lt_min zero_lt_one (half_pos hc₀)
  obtain ⟨δ, hδ_eq⟩ : ∃ δ : ℝ, δ = α₀ / (2 * ((M : ℝ) + 3) * (Ktr + Kflx + 1)) := ⟨_, rfl⟩
  have hδ_pos : 0 < δ := by rw [hδ_eq]; positivity
  obtain ⟨C₁, hC₁_eq⟩ : ∃ C₁ : ℝ, C₁ = 1 / (2 * c₀) + 1 / (4 * δ) := ⟨_, rfl⟩
  have hC₁_pos : 0 < C₁ := by rw [hC₁_eq]; positivity
  obtain ⟨C, hC_eq⟩ : ∃ C : ℝ, C = (4 / min 1 c₀) * (2 * C₁ / α₀ + 1) := ⟨_, rfl⟩
  have hC_pos : 0 < C := by rw [hC_eq]; positivity
  refine ⟨C, hC_pos, fun eps heps0 heps1 f hfInt hfSqInt aJump bJump p₀ q₀ u hpde hjmp hL hR ↦ ?_⟩
  obtain ⟨Fsq, hFsq_eq⟩ :
      ∃ Fsq : ℝ, Fsq = ∑ j : Fin M, ∫ t in (x j.castSucc)..(x j.succ), f t ^ 2 := ⟨_, rfl⟩
  obtain ⟨Jsq, hJsq_eq⟩ :
      ∃ Jsq : ℝ, Jsq = ∑ i : Fin (M - 1), (aJump i ^ 2 + bJump i ^ 2) := ⟨_, rfl⟩
  obtain ⟨Srhs, hSrhs_eq⟩ :
      ∃ Srhs : ℝ, Srhs = Fsq + (1 / Real.sqrt eps) * (Jsq + p₀ ^ 2 + q₀ ^ 2) := ⟨_, rfl⟩
  have hFsq_nn : 0 ≤ Fsq := by
    rw [hFsq_eq]; exact Finset.sum_nonneg fun j _ ↦
      intervalIntegral.integral_nonneg (hx.apply_castSucc_lt_succ j).le fun t _ ↦ sq_nonneg _
  have hJsq_nn : 0 ≤ Jsq := by
    rw [hJsq_eq]; exact Finset.sum_nonneg fun _ _ ↦ add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hSrhs_nn : 0 ≤ Srhs := by rw [hSrhs_eq]; positivity
  obtain ⟨W, hW_def⟩ :
      ∃ W : ℝ, W = eps * brokenH1SemiNormSq u + brokenL2NormSq u := ⟨_, rfl⟩
  have hW_nn : 0 ≤ W := by
    rw [hW_def]; exact add_nonneg (mul_nonneg heps0.le (brokenH1SemiNormSq_nonneg u))
      (brokenL2NormSq_nonneg u)
  obtain ⟨E, hE_eq⟩ : ∃ E : ℝ, E = W + Srhs := ⟨_, rfl⟩
  have hE_nn : 0 ≤ E := by rw [hE_eq]; exact add_nonneg hW_nn hSrhs_nn
  have htr : ∀ i : Fin (M - 1),
      Real.sqrt eps * rightTrace hx u (interiorLeftCell i) ^ 2 ≤ Ktr * W := fun i ↦ by
    let j := interiorLeftCell i
    have hrt := sqrt_eps_mul_rightTrace_sq_le hx u j heps0 heps1
    have hinv_le : 1 / cellWidth x j + 2 ≤ Ktr := by
      rw [hKtr_eq]; gcongr; exact hwMin_le j
    have hcell_le : eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 +
        ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 ≤ W := by
      rw [hW_def, brokenH1SemiNormSq_def, brokenL2NormSq_def, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      exact Finset.single_le_sum
        (f := fun k : Fin M ↦
          eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u k))‖ ^ 2 +
            ‖TauCeti.Wkp.value 2 (u k)‖ ^ 2)
        (fun k _ ↦ by positivity) (Finset.mem_univ j)
    have hcell_nn : 0 ≤ eps * ‖TauCeti.W1p.gradient (TauCeti.Wkp.lowerOrder 1 (u j))‖ ^ 2 +
        ‖TauCeti.Wkp.value 2 (u j)‖ ^ 2 := by positivity
    exact hrt.trans (mul_le_mul hinv_le hcell_le hcell_nn hKtr_pos.le)
  have hflx := singular_flux_bound hx heps0 heps1 hcCont hfInt hfSqInt hc_pos hc_le hc₀
    hwMin_pos hwMin_le hKflx_eq hFsq_eq hJsq_nn hSrhs_eq hSrhs_nn hW_def hW_nn hE_eq hpde
  have hW_bound := singular_w_bound hx hM heps0 heps1 hc₀ hKtr_pos hKflx_pos hα₀_eq hα₀_pos
    hδ_eq hδ_pos hC₁_eq hcCont hfInt hfSqInt hc_pos aJump bJump p₀ q₀ u
    hFsq_eq hJsq_eq hSrhs_eq hFsq_nn hJsq_nn hSrhs_nn hW_def hE_eq hE_nn htr hflx hpde hjmp hL hR
  have hmin_pos : 0 < min 1 c₀ := lt_min zero_lt_one hc₀
  have heps_norm_le : brokenEpsNormSq eps u ≤ (4 / min 1 c₀) * W := by
    rw [brokenEpsNormSq_def, brokenH1NormSq_def]
    have hl2_nn : 0 ≤ brokenL2NormSq u := brokenL2NormSq_nonneg u
    have hh1_nn : 0 ≤ brokenH1SemiNormSq u := brokenH1SemiNormSq_nonneg u
    have h_l2 : (eps + 1) * brokenL2NormSq u ≤ 2 * brokenL2NormSq u := by nlinarith
    have h1 : 1 ≤ 4 / min 1 c₀ := by
      rw [le_div_iff₀ hmin_pos]; linarith [min_le_left (1 : ℝ) c₀]
    have h2 : 2 ≤ 4 / min 1 c₀ := by
      rw [le_div_iff₀ hmin_pos]; linarith [min_le_left (1 : ℝ) c₀]
    calc eps * (brokenL2NormSq u + brokenH1SemiNormSq u) + brokenL2NormSq u
        = eps * brokenH1SemiNormSq u + (eps + 1) * brokenL2NormSq u := by ring
      _ ≤ eps * brokenH1SemiNormSq u + 2 * brokenL2NormSq u := add_le_add le_rfl h_l2
      _ ≤ (4 / min 1 c₀) * (eps * brokenH1SemiNormSq u) + (4 / min 1 c₀) * brokenL2NormSq u :=
          add_le_add (le_mul_of_one_le_left (mul_nonneg heps0.le hh1_nn) h1)
            (mul_le_mul_of_nonneg_right h2 hl2_nn)
      _ = (4 / min 1 c₀) * W := by rw [hW_def]; ring
  rw [← hFsq_eq, ← hJsq_eq, ← hSrhs_eq]
  calc brokenEpsNormSq eps u
      ≤ (4 / min 1 c₀) * W := heps_norm_le
    _ ≤ (4 / min 1 c₀) * ((2 * C₁ / α₀ + 1) * Srhs) :=
        mul_le_mul_of_nonneg_left hW_bound (by positivity)
    _ = C * Srhs := by rw [hC_eq]; ring

end StabilityEstimates

end Papers.arxiv_2409_10284

end
