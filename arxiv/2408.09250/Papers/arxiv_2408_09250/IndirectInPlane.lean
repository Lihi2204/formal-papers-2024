module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seungyeop Han, Takumi Noro, and Koki Ho,
   "Analysis and Design of Satellite Constellation Spare Strategy Using Markov Chain",
   arXiv:2408.09250 (v1), https://arxiv.org/abs/2408.09250 (AAS 24-165, 2024).
   Original paper copyright (c) 2024 Seungyeop Han, Takumi Noro, and Koki Ho, licensed under
   CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2408_09250.MarkovCore
public import Papers.arxiv_2408_09250.Preliminaries

/-!
# In-Plane Orbit Markov Chain (`arxiv-2408.09250`, Section 4.1)

Formalizes Section 4.1 (*In-Plane Orbit Markov Chain*, lines 404–454 of
`AAStemplatev2_0_6.tex`, `arXiv:2408.09250v1`):
in-plane failure matrix $P_{f_i} = P_f^{k_i}$, parking availability $\kappa_j$, demand $D_i$,
replenishment matrix $P_{q_i}$, unichain stationary distributions $\pi^{q_i}, \pi^{r_i},
\pi^{\mathrm{ir}_i}$ with continuity on `standardSimplex`, and demand distribution $\eta_d$.

-/

public section

open Filter Finset Matrix ProbabilityTheory
open scoped BigOperators Matrix Topology

namespace Papers.arxiv_2408_09250

/-! ### 1. In-plane failure transition matrix $P_{f_i}$ -/

/-- In-plane failure transition matrix $P_{f_i} = P_f^{k_i}$ (Eq. (33)). -/
noncomputable def inPlaneFailureMatrix (N_bar N_sat k_i : ℕ) (lam : ℝ) :
    Matrix (Fin (N_bar + 1)) (Fin (N_bar + 1)) ℝ := failureMatrix N_bar N_sat lam ^ k_i

/-- Definitional formula for `inPlaneFailureMatrix`. -/
theorem inPlaneFailureMatrix_def (N_bar N_sat k_i : ℕ) (lam : ℝ) :
    inPlaneFailureMatrix N_bar N_sat k_i lam = failureMatrix N_bar N_sat lam ^ k_i := (rfl)

/-- Entrywise evaluation of `inPlaneFailureMatrix`. -/
@[simp, grind =] theorem inPlaneFailureMatrix_apply (N_bar N_sat k_i : ℕ) (lam : ℝ)
    (i j : Fin (N_bar + 1)) :
    inPlaneFailureMatrix N_bar N_sat k_i lam i j = (failureMatrix N_bar N_sat lam ^ k_i) i j :=
  (rfl)

/-- `inPlaneFailureMatrix` is column-stochastic whenever `0 ≤ lam`. -/
theorem inPlaneFailureMatrix_mem_colStochastic (N_bar N_sat k_i : ℕ) {lam : ℝ}
    (hlam : 0 ≤ lam) :
    inPlaneFailureMatrix N_bar N_sat k_i lam ∈ Matrix.colStochastic ℝ (Fin (N_bar + 1)) :=
  failureMatrix_pow_mem_colStochastic N_bar N_sat hlam k_i

/-- Entrywise nonnegativity of `inPlaneFailureMatrix` when `0 ≤ lam`. -/
theorem inPlaneFailureMatrix_nonneg (N_bar N_sat k_i : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (i j : Fin (N_bar + 1)) : 0 ≤ inPlaneFailureMatrix N_bar N_sat k_i lam i j :=
  Matrix.nonneg_of_mem_colStochastic (inPlaneFailureMatrix_mem_colStochastic N_bar N_sat k_i hlam)

/-- Bottom-row (`stockLevel = 0`) positivity when `1 ≤ k_i`, `N_bar ≤ k_i * N_sat`,
`1 ≤ N_sat`, and `0 < lam`. -/
theorem inPlaneFailureMatrix_bottom_pos (N_bar : ℕ) {N_sat k_i : ℕ} {lam : ℝ}
    (hk : 1 ≤ k_i) (hreach : N_bar ≤ k_i * N_sat) (hN : 1 ≤ N_sat) (hlam : 0 < lam)
    (j : Fin (N_bar + 1)) :
    0 < inPlaneFailureMatrix N_bar N_sat k_i lam (Fin.last N_bar) j :=
  failureMatrix_pow_bottom_pos N_bar hk hreach hlam hN j

/-- Diagonal positivity of `inPlaneFailureMatrix` whenever `0 ≤ lam`. -/
theorem inPlaneFailureMatrix_diag_pos (N_bar N_sat k_i : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (i : Fin (N_bar + 1)) :
    0 < inPlaneFailureMatrix N_bar N_sat k_i lam i i :=
  failureMatrix_pow_diag_pos N_bar N_sat hlam k_i i

/-- In one cycle of `inPlaneFailureMatrix`, dropping from stock level `n ≥ 1` to `n - 1` has
strictly positive probability whenever `1 ≤ k_i`, `1 ≤ N_sat`, and `0 < lam`. -/
theorem inPlaneFailureMatrix_step_down_pos {N_bar N_sat k_i : ℕ} {lam : ℝ}
    (hk : 1 ≤ k_i) (hN : 1 ≤ N_sat) (hlam : 0 < lam) {i j : Fin (N_bar + 1)}
    (hj : 1 ≤ (Fin.rev j : ℕ)) (hi : (Fin.rev i : ℕ) = (Fin.rev j : ℕ) - 1) :
    0 < inPlaneFailureMatrix N_bar N_sat k_i lam i j := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hk)
  rw [inPlaneFailureMatrix_apply, pow_succ', Matrix.mul_apply]
  refine Finset.sum_pos' (fun a _ ↦ mul_nonneg
    (failureMatrix_nonneg N_bar N_sat hlam.le i a)
    (Matrix.nonneg_of_mem_colStochastic
      (failureMatrix_pow_mem_colStochastic N_bar N_sat hlam.le m)))
    ⟨j, Finset.mem_univ j, ?_⟩
  exact mul_pos (failureMatrix_step_down_pos hlam hN hj hi)
    (failureMatrix_pow_diag_pos N_bar N_sat hlam.le m j)

/-- Continuity of `inPlaneFailureMatrix` in `lam`. -/
theorem continuous_inPlaneFailureMatrix (N_bar N_sat k_i : ℕ) :
    Continuous (fun lam : ℝ ↦ inPlaneFailureMatrix N_bar N_sat k_i lam) :=
  (continuous_failureMatrix N_bar N_sat).pow k_i

/-! ### 2. Parking availability probability $\kappa_j$ -/

/-- Parking availability $\kappa_j = \sum_{k=j}^{\bar{N}_{\mathrm{sat}_p}} \pi^{\mathrm{ir}_p}_k$
(Eq. (34)). -/
def parkingAvail (N_bar_p : ℕ) (pi_p : Fin (N_bar_p + 1) → ℝ) (j : ℕ) : ℝ :=
  ∑ k : Fin (N_bar_p + 1), if j ≤ stockLevel N_bar_p k then pi_p k else 0

/-- Definitional formula for `parkingAvail`. -/
theorem parkingAvail_def :
    parkingAvail = fun (N_bar_p : ℕ) (pi_p : Fin (N_bar_p + 1) → ℝ) (j : ℕ) ↦
      ∑ k : Fin (N_bar_p + 1), if j ≤ stockLevel N_bar_p k then pi_p k else 0 := (rfl)

/-- Evaluation formula for `parkingAvail`. -/
@[simp, grind =] theorem parkingAvail_apply (N_bar_p : ℕ) (pi_p : Fin (N_bar_p + 1) → ℝ)
    (j : ℕ) :
    parkingAvail N_bar_p pi_p j =
      ∑ k : Fin (N_bar_p + 1), if j ≤ stockLevel N_bar_p k then pi_p k else 0 := (rfl)

/-- Filtered-sum form of `parkingAvail`. -/
theorem parkingAvail_eq_sum_filter (N_bar_p : ℕ) (pi_p : Fin (N_bar_p + 1) → ℝ) (j : ℕ) :
    parkingAvail N_bar_p pi_p j =
      ∑ k ∈ Finset.univ.filter (fun k : Fin (N_bar_p + 1) ↦ j ≤ stockLevel N_bar_p k),
        pi_p k := by rw [parkingAvail_apply, Finset.sum_filter]

/-- At `j = 0`, `parkingAvail N_bar_p pi_p 0 = 1` for any probability distribution `pi_p`. -/
theorem parkingAvail_zero {N_bar_p : ℕ} {pi_p : Fin (N_bar_p + 1) → ℝ}
    (hpi : ProbabilityTheory.IsProbDist pi_p) : parkingAvail N_bar_p pi_p 0 = 1 := by
  rw [parkingAvail_apply]; simpa [Nat.zero_le] using (ProbabilityTheory.isProbDist_iff.mp hpi).2

/-- Nonnegativity of `parkingAvail` when `pi_p` is entrywise nonnegative. -/
theorem parkingAvail_nonneg {N_bar_p : ℕ} {pi_p : Fin (N_bar_p + 1) → ℝ}
    (hpi : ∀ k, 0 ≤ pi_p k) (j : ℕ) : 0 ≤ parkingAvail N_bar_p pi_p j := by
  rw [parkingAvail_apply]
  exact Finset.sum_nonneg fun k _ ↦ by split_ifs <;> [exact hpi k; exact le_rfl]

/-- `parkingAvail N_bar_p pi_p` is antitone in `j` when `pi_p` is entrywise nonnegative. -/
theorem parkingAvail_antitone {N_bar_p : ℕ} {pi_p : Fin (N_bar_p + 1) → ℝ}
    (hpi : ∀ k, 0 ≤ pi_p k) : Antitone (parkingAvail N_bar_p pi_p) := fun a b hab ↦ by
  rw [parkingAvail_apply, parkingAvail_apply]
  exact Finset.sum_le_sum fun k _ ↦ by split_ifs <;> first | exact le_rfl | exact hpi k | omega

/-- `parkingAvail N_bar_p pi_p j ≤ 1` when `pi_p` is a probability distribution. -/
theorem parkingAvail_le_one {N_bar_p : ℕ} {pi_p : Fin (N_bar_p + 1) → ℝ}
    (hpi : ProbabilityTheory.IsProbDist pi_p) (j : ℕ) : parkingAvail N_bar_p pi_p j ≤ 1 :=
  (parkingAvail_antitone (ProbabilityTheory.isProbDist_iff.mp hpi).1 (Nat.zero_le j)).trans_eq
    (parkingAvail_zero hpi)

/-- `parkingAvail N_bar_p pi_p j = 0` whenever `N_bar_p < j`. -/
theorem parkingAvail_of_gt {N_bar_p : ℕ} (pi_p : Fin (N_bar_p + 1) → ℝ) {j : ℕ}
    (hj : N_bar_p < j) : parkingAvail N_bar_p pi_p j = 0 := by
  rw [parkingAvail_apply]; refine Finset.sum_eq_zero fun k _ ↦ ?_
  have hnot : ¬ j ≤ stockLevel N_bar_p k := by have := stockLevel_lt_succ N_bar_p k; omega
  rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]

/-- Continuity of `pi_p ↦ parkingAvail N_bar_p pi_p j` for each `j : ℕ`. -/
theorem continuous_parkingAvail (N_bar_p j : ℕ) :
    Continuous (fun pi_p : Fin (N_bar_p + 1) → ℝ ↦ parkingAvail N_bar_p pi_p j) := by
  simp only [parkingAvail_def]
  exact continuous_multiset_sum _ fun k _ ↦
    if hk : j ≤ stockLevel N_bar_p k then by simpa [hk] using continuous_apply k
    else by simpa [hk] using continuous_const

/-! ### 3. In-plane spare demand random variable $D_i$ -/

/-- In-plane spare demand $D_i(x)$ (in batches of size `q_i`) (Eq. (35)). -/
def inPlaneDemand (q_i r_i x : ℕ) : ℕ := if x ≤ r_i then (r_i - x) / q_i + 1 else 0

/-- Definitional formula for `inPlaneDemand`. -/
theorem inPlaneDemand_def :
    inPlaneDemand = fun (q_i r_i x : ℕ) ↦ if x ≤ r_i then (r_i - x) / q_i + 1 else 0 := (rfl)

/-- Evaluation formula for `inPlaneDemand`. -/
@[simp, grind =] theorem inPlaneDemand_apply (q_i r_i x : ℕ) :
    inPlaneDemand q_i r_i x = if x ≤ r_i then (r_i - x) / q_i + 1 else 0 := (rfl)

/-- `inPlaneDemand q_i r_i x = 0` when `r_i < x`. -/
theorem inPlaneDemand_of_gt (q_i : ℕ) {r_i x : ℕ} (hx : r_i < x) :
    inPlaneDemand q_i r_i x = 0 := by
  rw [inPlaneDemand_apply, ite_eq_right_iff.mpr fun h ↦ (not_le.mpr hx h).elim]

/-- Explicit integer-division formula when `x ≤ r_i`. -/
theorem inPlaneDemand_of_le (q_i : ℕ) {r_i x : ℕ} (hx : x ≤ r_i) :
    inPlaneDemand q_i r_i x = (r_i - x) / q_i + 1 := by
  rw [inPlaneDemand_apply, ite_eq_left_iff.mpr fun h ↦ (h hx).elim]

/-- Exact equality with `Nat.ceil` for `1 ≤ q_i`, `x ≤ r_i`. -/
theorem inPlaneDemand_eq_nat_ceil {q_i : ℕ} (hq : 1 ≤ q_i) {r_i x : ℕ} (hx : x ≤ r_i) :
    inPlaneDemand q_i r_i x = Nat.ceil (((r_i + 1 - x : ℕ) : ℝ) / (q_i : ℝ)) := by
  rw [inPlaneDemand_of_le q_i hx]; set m := (r_i - x) / q_i + 1
  have hq_pos : (0 : ℝ) < (q_i : ℝ) := Nat.cast_pos.mpr hq
  refine ((Nat.ceil_eq_iff (Nat.succ_ne_zero _)).mpr ⟨?_, ?_⟩).symm
  · rw [lt_div_iff₀ hq_pos]; exact_mod_cast (show (m - 1) * q_i < r_i + 1 - x by
      have := Nat.div_mul_le_self (r_i - x) q_i; change ((r_i - x) / q_i) * q_i < _; omega)
  · rw [div_le_iff₀ hq_pos]; exact_mod_cast (show r_i + 1 - x ≤ m * q_i by
      have := Nat.lt_div_mul_add hq (a := r_i - x)
      change r_i + 1 - x ≤ ((r_i - x) / q_i + 1) * q_i; rw [Nat.add_one_mul]; omega)

/-- Exact equality with `Int.ceil` for `1 ≤ q_i`, `x ≤ r_i` (Eq. (35)). -/
theorem inPlaneDemand_eq_int_ceil {q_i : ℕ} (hq : 1 ≤ q_i) {r_i x : ℕ} (hx : x ≤ r_i) :
    (inPlaneDemand q_i r_i x : ℝ) =
      (Int.ceil ((((r_i : ℤ) + 1 - (x : ℤ) : ℤ) : ℝ) / (q_i : ℝ)) : ℝ) := by
  have hcast : (((r_i : ℤ) + 1 - (x : ℤ) : ℤ) : ℝ) = ((r_i + 1 - x : ℕ) : ℝ) := by
    exact_mod_cast (by omega : (r_i : ℤ) + 1 - (x : ℤ) = ((r_i + 1 - x : ℕ) : ℤ))
  rw [hcast, ← Int.natCast_ceil_eq_ceil (by positivity), Int.cast_natCast,
    ← inPlaneDemand_eq_nat_ceil hq hx]

/-- Upper bound `inPlaneDemand q_i r_i x ≤ r_i / q_i + 1`. -/
theorem inPlaneDemand_le_max (q_i r_i x : ℕ) : inPlaneDemand q_i r_i x ≤ r_i / q_i + 1 := by
  rw [inPlaneDemand_apply]; split_ifs
  · exact Nat.add_le_add_right (Nat.div_le_div_right (Nat.sub_le r_i x)) 1
  · exact Nat.zero_le _

/-- At `x = 0`, `inPlaneDemand q_i r_i 0 = r_i / q_i + 1`. -/
theorem inPlaneDemand_zero (q_i r_i : ℕ) : inPlaneDemand q_i r_i 0 = r_i / q_i + 1 := by
  rw [inPlaneDemand_of_le q_i (Nat.zero_le r_i), Nat.sub_zero]

/-- Descending block characterization: for `1 ≤ q_i` and `x ≤ q_i + r_i`, `D_i(x) = d` iff
`d * q_i ≤ (q_i + r_i) - x < (d + 1) * q_i`. -/
theorem inPlaneDemand_eq_iff {q_i : ℕ} (hq : 1 ≤ q_i) {r_i x : ℕ}
    (hx : x ≤ q_i + r_i) (d : ℕ) :
    inPlaneDemand q_i r_i x = d ↔
      d * q_i ≤ (q_i + r_i) - x ∧ (q_i + r_i) - x < (d + 1) * q_i := by
  by_cases hxr : x ≤ r_i
  · rw [inPlaneDemand_of_le q_i hxr]; cases d with
    | zero => simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, false_iff, zero_mul,
        Nat.zero_le, zero_add, one_mul, true_and, not_lt]; omega
    | succ d' =>
      rw [show (q_i + r_i) - x = q_i + (r_i - x) by omega,
        show (d' + 1) * q_i = q_i + d' * q_i by ring,
        show (d' + 1 + 1) * q_i = q_i + (d' + 1) * q_i by ring, Nat.add_right_cancel_iff]
      refine ⟨fun h ↦ by subst h; exact ⟨Nat.add_le_add_left (Nat.div_mul_le_self _ _) q_i,
        by have := Nat.lt_div_mul_add hq (a := r_i - x); rw [Nat.add_one_mul]; omega⟩,
        fun ⟨h1, h2⟩ ↦ by
          have hlo : d' ≤ (r_i - x) / q_i :=
            (Nat.le_div_iff_mul_le hq).mpr (Nat.add_le_add_iff_left.mp h1)
          have hhi : (r_i - x) / q_i < d' + 1 :=
            (Nat.div_lt_iff_lt_mul hq).mpr (by rw [Nat.add_one_mul] at h2; omega)
          omega⟩
  · rw [inPlaneDemand_of_gt q_i (Nat.lt_of_not_ge hxr)]; cases d with
    | zero => simp only [zero_mul, Nat.zero_le, zero_add, one_mul, true_and, true_iff]; omega
    | succ d' =>
      have hq_le : q_i ≤ (d' + 1) * q_i := Nat.le_mul_of_pos_left q_i (Nat.succ_pos d')
      simp only [Nat.zero_ne_add_one, false_iff, not_and]; intro; omega

/-! ### 4. In-plane replenishment matrix $P_{q_i}$ -/

/-- In-plane replenishment transition matrix $P_{q_i}$ (Eq. (36)). -/
def inPlaneReplenishMatrix (q_i r_i : ℕ) (κ : ℕ → ℝ) :
    Matrix (Fin (q_i + r_i + 1)) (Fin (q_i + r_i + 1)) ℝ :=
  Matrix.of fun (i j : Fin (q_i + r_i + 1)) ↦
    if (i : ℕ) % q_i = (j : ℕ) % q_i ∧ (i : ℕ) / q_i ≤ (j : ℕ) / q_i then
      if (i : ℕ) / q_i = 0 then κ ((j : ℕ) / q_i)
      else κ ((j : ℕ) / q_i - (i : ℕ) / q_i) - κ ((j : ℕ) / q_i - (i : ℕ) / q_i + 1)
    else 0

/-- Definitional formula for `inPlaneReplenishMatrix`. -/
theorem inPlaneReplenishMatrix_def (q_i r_i : ℕ) (κ : ℕ → ℝ) :
    inPlaneReplenishMatrix q_i r_i κ =
      Matrix.of fun (i j : Fin (q_i + r_i + 1)) ↦
        if (i : ℕ) % q_i = (j : ℕ) % q_i ∧ (i : ℕ) / q_i ≤ (j : ℕ) / q_i then
          if (i : ℕ) / q_i = 0 then κ ((j : ℕ) / q_i)
          else κ ((j : ℕ) / q_i - (i : ℕ) / q_i) - κ ((j : ℕ) / q_i - (i : ℕ) / q_i + 1)
        else 0 := (rfl)

/-- Entrywise evaluation of `inPlaneReplenishMatrix`. -/
@[simp, grind =] theorem inPlaneReplenishMatrix_apply (q_i r_i : ℕ) (κ : ℕ → ℝ)
    (i j : Fin (q_i + r_i + 1)) :
    inPlaneReplenishMatrix q_i r_i κ i j =
      if (i : ℕ) % q_i = (j : ℕ) % q_i ∧ (i : ℕ) / q_i ≤ (j : ℕ) / q_i then
        if (i : ℕ) / q_i = 0 then κ ((j : ℕ) / q_i)
        else κ ((j : ℕ) / q_i - (i : ℕ) / q_i) - κ ((j : ℕ) / q_i - (i : ℕ) / q_i + 1)
      else 0 := (rfl)

/-- Entrywise nonnegativity of `inPlaneReplenishMatrix` for nonnegative antitone `κ`. -/
theorem inPlaneReplenishMatrix_nonneg (q_i r_i : ℕ) {κ : ℕ → ℝ}
    (hκ_nonneg : ∀ k, 0 ≤ κ k) (hκ_anti : Antitone κ) (i j : Fin (q_i + r_i + 1)) :
    0 ≤ inPlaneReplenishMatrix q_i r_i κ i j := by
  rw [inPlaneReplenishMatrix_apply]; split_ifs
  · exact hκ_nonneg _
  · exact sub_nonneg.mpr (hκ_anti (Nat.le_succ _))
  · exact le_rfl

/-- Every column of `inPlaneReplenishMatrix q_i r_i κ` sums to `1` when `1 ≤ q_i`, `κ 0 = 1`. -/
theorem inPlaneReplenishMatrix_col_sum {q_i : ℕ} (hq : 1 ≤ q_i) (r_i : ℕ) {κ : ℕ → ℝ}
    (hκ0 : κ 0 = 1) (j : Fin (q_i + r_i + 1)) :
    ∑ i : Fin (q_i + r_i + 1), inPlaneReplenishMatrix q_i r_i κ i j = 1 := by
  let d := (j : ℕ) / q_i; let rem := (j : ℕ) % q_i
  have hrem_lt : rem < q_i := Nat.mod_lt (j : ℕ) hq
  have hdecomp : q_i * d + rem = (j : ℕ) := Nat.div_add_mod (j : ℕ) q_i
  let p : Fin (q_i + r_i + 1) → Prop := fun i ↦ (i : ℕ) % q_i = rem ∧ (i : ℕ) / q_i ≤ d
  let g : ℕ → ℝ := fun a ↦ if a = 0 then κ d else κ (d - a) - κ (d - a + 1)
  have hfilt : ∑ i : Fin (q_i + r_i + 1), inPlaneReplenishMatrix q_i r_i κ i j =
      ∑ i ∈ Finset.univ.filter p, g ((i : ℕ) / q_i) := by rw [Finset.sum_filter]; rfl
  have hbij : ∑ i ∈ Finset.univ.filter p, g ((i : ℕ) / q_i) = ∑ a ∈ Finset.range (d + 1), g a :=
    Finset.sum_bij (fun i _ ↦ (i : ℕ) / q_i)
      (fun _ hi ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2.2))
      (fun i₁ hi₁ i₂ hi₂ hdiv ↦ Fin.ext (by
        rw [← Nat.div_add_mod (i₁ : ℕ) q_i, hdiv, (Finset.mem_filter.mp hi₁).2.1,
          ← (Finset.mem_filter.mp hi₂).2.1, Nat.div_add_mod (i₂ : ℕ) q_i]))
      (fun a ha ↦ have ha_le : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
        ⟨⟨q_i * a + rem, (Nat.add_le_add_right (Nat.mul_le_mul_left q_i ha_le) rem).trans_lt
          (hdecomp.symm ▸ j.isLt)⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            by simpa [Nat.add_mod, Nat.mul_mod_right] using Nat.mod_eq_of_lt hrem_lt,
            by simpa [Nat.mul_add_div hq, Nat.div_eq_of_lt hrem_lt] using ha_le⟩,
          by simp [Nat.mul_add_div hq, Nat.div_eq_of_lt hrem_lt]⟩) (fun _ _ ↦ rfl)
  rw [hfilt, hbij, Finset.sum_range_succ']
  dsimp only [g]
  rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim]
  have hsucc : ∑ a ∈ Finset.range d, g (a + 1) =
      ∑ a ∈ Finset.range d, (κ (d - 1 - a) - κ (d - 1 - a + 1)) :=
    Finset.sum_congr rfl fun a ha ↦ by
      have := Finset.mem_range.mp ha
      simp only [g, Nat.succ_ne_zero a, ↓reduceIte, show d - (a + 1) = d - 1 - a by omega]
  rw [hsucc, Finset.sum_range_reflect (fun x ↦ κ x - κ (x + 1)) d,
    Finset.sum_range_sub' κ d, hκ0]; ring

/-- `inPlaneReplenishMatrix` is column-stochastic for `1 ≤ q_i`, `κ 0 = 1`, `0 ≤ κ`, and
`Antitone κ`. -/
theorem inPlaneReplenishMatrix_mem_colStochastic {q_i : ℕ} (hq : 1 ≤ q_i) (r_i : ℕ)
    {κ : ℕ → ℝ} (hκ0 : κ 0 = 1) (hκ_nonneg : ∀ k, 0 ≤ κ k) (hκ_anti : Antitone κ) :
    inPlaneReplenishMatrix q_i r_i κ ∈ Matrix.colStochastic ℝ (Fin (q_i + r_i + 1)) :=
  Matrix.mem_colStochastic_iff_sum.mpr
    ⟨inPlaneReplenishMatrix_nonneg q_i r_i hκ_nonneg hκ_anti,
      inPlaneReplenishMatrix_col_sum hq r_i hκ0⟩

/-- `ContinuousOn` for `inPlaneReplenishMatrix` composed with `κ : E → ℕ → ℝ`. -/
theorem continuousOn_inPlaneReplenishMatrix_comp {E : Type*} [TopologicalSpace E]
    (q_i r_i : ℕ) {s : Set E} {κ : E → ℕ → ℝ} (hκ : ∀ k, ContinuousOn (fun x ↦ κ x k) s) :
    ContinuousOn (fun x ↦ inPlaneReplenishMatrix q_i r_i (κ x)) s := by
  refine continuousOn_pi.mpr fun i ↦ continuousOn_pi.mpr fun j ↦ ?_
  simp only [inPlaneReplenishMatrix_apply]; split_ifs
  · exact hκ _
  · exact (hκ _).sub (hκ _)
  · exact continuousOn_const

/-- Continuity of `x ↦ inPlaneReplenishMatrix q_i r_i (κ x)`. -/
theorem continuous_inPlaneReplenishMatrix_comp {E : Type*} [TopologicalSpace E]
    (q_i r_i : ℕ) {κ : E → ℕ → ℝ} (hκ : ∀ k, Continuous (fun x ↦ κ x k)) :
    Continuous (fun x ↦ inPlaneReplenishMatrix q_i r_i (κ x)) :=
  continuousOn_univ.mp
    (continuousOn_inPlaneReplenishMatrix_comp q_i r_i fun k ↦ (hκ k).continuousOn)

/-- Continuity of `pi_p ↦ inPlaneReplenishMatrix q_i r_i (parkingAvail N_bar_p pi_p)`. -/
theorem continuous_inPlaneReplenishMatrix_parkingAvail (N_bar_p q_i r_i : ℕ) :
    Continuous (fun pi_p : Fin (N_bar_p + 1) → ℝ ↦
      inPlaneReplenishMatrix q_i r_i (parkingAvail N_bar_p pi_p)) :=
  continuous_inPlaneReplenishMatrix_comp q_i r_i (continuous_parkingAvail N_bar_p)

/-! ### 5. In-plane self-transition matrices and stationary distributions -/

/-- In-plane self-transition matrix $P_{q_i} P_{f_i}$ (Eq. (37)). -/
noncomputable def inPlaneSelfQ (q_i r_i N_sat k_i : ℕ) (lam : ℝ) (κ : ℕ → ℝ) :
    Matrix (Fin (q_i + r_i + 1)) (Fin (q_i + r_i + 1)) ℝ :=
  inPlaneReplenishMatrix q_i r_i κ * inPlaneFailureMatrix (q_i + r_i) N_sat k_i lam

/-- Definitional formula for `inPlaneSelfQ`. -/
theorem inPlaneSelfQ_def (q_i r_i N_sat k_i : ℕ) (lam : ℝ) (κ : ℕ → ℝ) :
    inPlaneSelfQ q_i r_i N_sat k_i lam κ =
      inPlaneReplenishMatrix q_i r_i κ * inPlaneFailureMatrix (q_i + r_i) N_sat k_i lam := (rfl)

/-- Entrywise evaluation of `inPlaneSelfQ`. -/
@[simp, grind =] theorem inPlaneSelfQ_apply (q_i r_i N_sat k_i : ℕ) (lam : ℝ) (κ : ℕ → ℝ)
    (i j : Fin (q_i + r_i + 1)) :
    inPlaneSelfQ q_i r_i N_sat k_i lam κ i j =
      (inPlaneReplenishMatrix q_i r_i κ * inPlaneFailureMatrix (q_i + r_i) N_sat k_i lam) i j :=
  (rfl)

/-- In-plane self-transition matrix $P_{f_i} P_{q_i}$ (Eq. (37)). -/
noncomputable def inPlaneSelfR (q_i r_i N_sat k_i : ℕ) (lam : ℝ) (κ : ℕ → ℝ) :
    Matrix (Fin (q_i + r_i + 1)) (Fin (q_i + r_i + 1)) ℝ :=
  inPlaneFailureMatrix (q_i + r_i) N_sat k_i lam * inPlaneReplenishMatrix q_i r_i κ

/-- Definitional formula for `inPlaneSelfR`. -/
theorem inPlaneSelfR_def (q_i r_i N_sat k_i : ℕ) (lam : ℝ) (κ : ℕ → ℝ) :
    inPlaneSelfR q_i r_i N_sat k_i lam κ =
      inPlaneFailureMatrix (q_i + r_i) N_sat k_i lam * inPlaneReplenishMatrix q_i r_i κ := (rfl)

/-- Entrywise evaluation of `inPlaneSelfR`. -/
@[simp, grind =] theorem inPlaneSelfR_apply (q_i r_i N_sat k_i : ℕ) (lam : ℝ) (κ : ℕ → ℝ)
    (i j : Fin (q_i + r_i + 1)) :
    inPlaneSelfR q_i r_i N_sat k_i lam κ i j =
      (inPlaneFailureMatrix (q_i + r_i) N_sat k_i lam * inPlaneReplenishMatrix q_i r_i κ) i j :=
  (rfl)

/-- `inPlaneSelfQ` is column-stochastic under valid `lam` and `κ`. -/
theorem inPlaneSelfQ_mem_colStochastic (q_i r_i N_sat k_i : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hq : 1 ≤ q_i) {κ : ℕ → ℝ} (hκ0 : κ 0 = 1) (hκ_nonneg : ∀ k, 0 ≤ κ k)
    (hκ_anti : Antitone κ) :
    inPlaneSelfQ q_i r_i N_sat k_i lam κ ∈ Matrix.colStochastic ℝ (Fin (q_i + r_i + 1)) :=
  mul_mem (inPlaneReplenishMatrix_mem_colStochastic hq r_i hκ0 hκ_nonneg hκ_anti)
    (inPlaneFailureMatrix_mem_colStochastic (q_i + r_i) N_sat k_i hlam)

/-- `inPlaneSelfR` is column-stochastic under valid `lam` and `κ`. -/
theorem inPlaneSelfR_mem_colStochastic (q_i r_i N_sat k_i : ℕ) {lam : ℝ} (hlam : 0 ≤ lam)
    (hq : 1 ≤ q_i) {κ : ℕ → ℝ} (hκ0 : κ 0 = 1) (hκ_nonneg : ∀ k, 0 ≤ κ k)
    (hκ_anti : Antitone κ) :
    inPlaneSelfR q_i r_i N_sat k_i lam κ ∈ Matrix.colStochastic ℝ (Fin (q_i + r_i + 1)) :=
  mul_mem (inPlaneFailureMatrix_mem_colStochastic (q_i + r_i) N_sat k_i hlam)
    (inPlaneReplenishMatrix_mem_colStochastic hq r_i hκ0 hκ_nonneg hκ_anti)

private lemma inPlaneReplenishMatrix_eq_one_of_one_eq_zero {q_i : ℕ} (_hq : 1 ≤ q_i) (r_i : ℕ)
    {κ : ℕ → ℝ} (hκ0 : κ 0 = 1) (hκ_nonneg : ∀ k, 0 ≤ κ k) (hκ_anti : Antitone κ)
    (hκ1 : κ 1 = 0) :
    inPlaneReplenishMatrix q_i r_i κ = 1 := by
  have hκ_ge : ∀ k : ℕ, 1 ≤ k → κ k = 0 := fun k hk ↦
    le_antisymm ((hκ_anti hk).trans_eq hκ1) (hκ_nonneg k)
  ext i j
  rw [inPlaneReplenishMatrix_apply, Matrix.one_apply]
  by_cases hij : i = j
  · subst hij
    rw [ite_eq_left rfl, ite_eq_left ⟨rfl, le_rfl⟩]
    split_ifs with h0
    · rw [h0, hκ0]
    · rw [Nat.sub_self, zero_add, hκ0, hκ1, sub_zero]
  · rw [ite_eq_right hij]
    split_ifs with hcond hdiv0
    · exact hκ_ge _ (Nat.pos_of_ne_zero fun h0 ↦ hij (Fin.ext (by
        rw [← Nat.div_add_mod (i : ℕ) q_i, hdiv0, ← Nat.div_add_mod (j : ℕ) q_i, h0, hcond.1])))
    · have hlt : (i : ℕ) / q_i < (j : ℕ) / q_i := lt_of_le_of_ne hcond.2 fun heq ↦
        hij (Fin.ext (by
          rw [← Nat.div_add_mod (i : ℕ) q_i, heq, hcond.1, Nat.div_add_mod (j : ℕ) q_i]))
      rw [hκ_ge _ (by omega), hκ_ge _ (by omega), sub_zero]
    · rfl

private lemma inPlaneReplenishMatrix_lt_pos_of_ge {q_i : ℕ} (hq : 1 ≤ q_i) (r_i : ℕ)
    {κ : ℕ → ℝ} (hκ0 : κ 0 = 1) (_hκ_nonneg : ∀ k, 0 ≤ κ k) (_hκ_anti : Antitone κ)
    (hκ1 : 0 < κ 1) {j : Fin (q_i + r_i + 1)} (hj : q_i ≤ (j : ℕ)) :
    ∃ i : Fin (q_i + r_i + 1), (i : ℕ) < (j : ℕ) ∧ 0 < inPlaneReplenishMatrix q_i r_i κ i j := by
  have hdiag : inPlaneReplenishMatrix q_i r_i κ j j = 1 - κ 1 := by
    rw [inPlaneReplenishMatrix_apply, ite_eq_left ⟨rfl, le_rfl⟩]
    have hdiv_pos : (j : ℕ) / q_i ≠ 0 := (Nat.div_pos hj hq).ne'
    rw [ite_eq_right hdiv_pos, Nat.sub_self, zero_add, hκ0]
  have hzero_gt : ∀ i : Fin (q_i + r_i + 1), (j : ℕ) < (i : ℕ) →
      inPlaneReplenishMatrix q_i r_i κ i j = 0 := by
    intro i hi
    rw [inPlaneReplenishMatrix_apply]
    refine ite_eq_right fun ⟨hmod, hdiv⟩ ↦ ?_
    have hle : (i : ℕ) ≤ (j : ℕ) := by
      calc (i : ℕ) = q_i * ((i : ℕ) / q_i) + (i : ℕ) % q_i := (Nat.div_add_mod (i : ℕ) q_i).symm
        _ ≤ q_i * ((j : ℕ) / q_i) + (j : ℕ) % q_i := by
            rw [hmod]; exact Nat.add_le_add_right (Nat.mul_le_mul_left q_i hdiv) _
        _ = (j : ℕ) := Nat.div_add_mod (j : ℕ) q_i
    omega
  have hcol := inPlaneReplenishMatrix_col_sum hq r_i hκ0 j
  have hsplit : ∑ i : Fin (q_i + r_i + 1), inPlaneReplenishMatrix q_i r_i κ i j =
      (∑ i ∈ Finset.univ.filter (fun i : Fin (q_i + r_i + 1) ↦ (i : ℕ) < (j : ℕ)),
        inPlaneReplenishMatrix q_i r_i κ i j) +
      inPlaneReplenishMatrix q_i r_i κ j j := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), add_comm]
    congr 1
    rw [Finset.sum_filter, ← Finset.add_sum_erase Finset.univ
      (fun i : Fin (q_i + r_i + 1) ↦
        if (i : ℕ) < (j : ℕ) then inPlaneReplenishMatrix q_i r_i κ i j else 0)
      (Finset.mem_univ j)]
    rw [ite_eq_right (lt_irrefl (j : ℕ)), zero_add]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    simp only [Finset.mem_erase, ne_eq, Finset.mem_univ, and_true] at hi
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
    · rw [ite_eq_left hlt]
    · rw [ite_eq_right (not_lt.mpr hgt.le), hzero_gt i hgt]
  have hlt_sum : ∑ i ∈ Finset.univ.filter (fun i : Fin (q_i + r_i + 1) ↦ (i : ℕ) < (j : ℕ)),
      inPlaneReplenishMatrix q_i r_i κ i j = κ 1 := by linarith
  by_contra hnot
  push Not at hnot
  have hnonpos :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (q_i + r_i + 1) ↦ (i : ℕ) < (j : ℕ)),
        inPlaneReplenishMatrix q_i r_i κ i j ≤ 0 :=
    Finset.sum_nonpos fun i hi ↦ hnot i (Finset.mem_filter.mp hi).2
  linarith

private lemma inPlaneSelfQ_diag_zero_pos (q_i r_i N_sat k_i : ℕ) {lam : ℝ} (hlam : 0 < lam)
    {κ : ℕ → ℝ} (hκ0 : κ 0 = 1) (hκ_nonneg : ∀ k, 0 ≤ κ k) (hκ_anti : Antitone κ) :
    0 < inPlaneSelfQ q_i r_i N_sat k_i lam κ 0 0 := by
  rw [inPlaneSelfQ_apply, Matrix.mul_apply]
  refine Finset.sum_pos' (fun m _ ↦ mul_nonneg
    (inPlaneReplenishMatrix_nonneg q_i r_i hκ_nonneg hκ_anti 0 m)
    (inPlaneFailureMatrix_nonneg (q_i + r_i) N_sat k_i hlam.le m 0))
    ⟨0, Finset.mem_univ 0, ?_⟩
  have hQ00 : inPlaneReplenishMatrix q_i r_i κ 0 0 = 1 := by
    rw [inPlaneReplenishMatrix_apply]
    simp [hκ0]
  rw [hQ00, one_mul]
  exact inPlaneFailureMatrix_diag_pos (q_i + r_i) N_sat k_i hlam.le 0

private lemma inPlaneSelfQ_reach_zero_of_lt (q_i r_i N_sat k_i : ℕ) (hq : 1 ≤ q_i)
    (hN : 1 ≤ N_sat) (hk : 1 ≤ k_i) {lam : ℝ} (hlam : 0 < lam) {κ : ℕ → ℝ}
    (hκ0 : κ 0 = 1) (hκ_nonneg : ∀ k, 0 ≤ κ k) (hκ_anti : Antitone κ) (hκ1 : 0 < κ 1) :
    ∀ (m : ℕ) (y : Fin (q_i + r_i + 1)),
      0 < (y : ℕ) → (y : ℕ) < q_i → q_i - (y : ℕ) = m →
      ∃ t : ℕ, t ≤ m ∧ 0 < (inPlaneSelfQ q_i r_i N_sat k_i lam κ ^ t) 0 y := by
  intro m
  induction m with
  | zero => intro y _ hy_lt hm; omega
  | succ d ih =>
    intro y hy_pos hy_lt hm
    let M := inPlaneSelfQ q_i r_i N_sat k_i lam κ
    have hM_nn : ∀ a b, 0 ≤ M a b := fun a b ↦
      Matrix.nonneg_of_mem_colStochastic
        (inPlaneSelfQ_mem_colStochastic q_i r_i N_sat k_i hlam.le hq hκ0 hκ_nonneg hκ_anti)
    have hM_pow_nn : ∀ t a b, 0 ≤ (M ^ t) a b := fun t a b ↦
      Matrix.nonneg_of_mem_colStochastic
        (pow_mem (inPlaneSelfQ_mem_colStochastic q_i r_i N_sat k_i hlam.le hq hκ0 hκ_nonneg hκ_anti)
          t)
    have hy_rev : 1 ≤ (Fin.rev y : ℕ) := by rw [Fin.val_rev]; omega
    let y' : Fin (q_i + r_i + 1) := ⟨(y : ℕ) + 1, by omega⟩
    have hy'_rev : (Fin.rev y' : ℕ) = (Fin.rev y : ℕ) - 1 := by
      simp [y', Fin.val_rev]; omega
    have hPf_step : 0 < inPlaneFailureMatrix (q_i + r_i) N_sat k_i lam y' y :=
      inPlaneFailureMatrix_step_down_pos hk hN hlam hy_rev hy'_rev
    rcases Nat.eq_zero_or_pos d with rfl | hd_pos
    · have hy'_eq : (y' : ℕ) = q_i := by dsimp [y']; omega
      have hQ0 : inPlaneReplenishMatrix q_i r_i κ 0 y' = κ 1 := by
        rw [inPlaneReplenishMatrix_apply]
        have hdiv0 : ((0 : Fin (q_i + r_i + 1)) : ℕ) / q_i = 0 := Nat.zero_div _
        have hmod0 : ((0 : Fin (q_i + r_i + 1)) : ℕ) % q_i = 0 := Nat.zero_mod _
        have hdivy' : (y' : ℕ) / q_i = 1 := by rw [hy'_eq, Nat.div_self hq]
        have hmody' : (y' : ℕ) % q_i = 0 := by rw [hy'_eq, Nat.mod_self]
        rw [ite_eq_left ⟨by rw [hmod0, hmody'], by omega⟩, ite_eq_left hdiv0, hdivy']
      have hM0y : 0 < M 0 y := by
        dsimp only [M]
        rw [inPlaneSelfQ_apply, Matrix.mul_apply]
        refine Finset.sum_pos' (fun a _ ↦ mul_nonneg
          (inPlaneReplenishMatrix_nonneg q_i r_i hκ_nonneg hκ_anti 0 a)
          (inPlaneFailureMatrix_nonneg (q_i + r_i) N_sat k_i hlam.le a y))
          ⟨y', Finset.mem_univ y', ?_⟩
        rw [hQ0]
        exact mul_pos hκ1 hPf_step
      exact ⟨1, le_rfl, by simpa only [pow_one] using hM0y⟩
    · have hy'_lt : (y' : ℕ) < q_i := by dsimp [y']; omega
      have hQy' : inPlaneReplenishMatrix q_i r_i κ y' y' = 1 := by
        rw [inPlaneReplenishMatrix_apply, ite_eq_left ⟨rfl, le_rfl⟩,
          ite_eq_left (Nat.div_eq_of_lt hy'_lt), Nat.div_eq_of_lt hy'_lt, hκ0]
      have hMy'y : 0 < M y' y := by
        dsimp only [M]
        rw [inPlaneSelfQ_apply, Matrix.mul_apply]
        refine Finset.sum_pos' (fun a _ ↦ mul_nonneg
          (inPlaneReplenishMatrix_nonneg q_i r_i hκ_nonneg hκ_anti y' a)
          (inPlaneFailureMatrix_nonneg (q_i + r_i) N_sat k_i hlam.le a y))
          ⟨y', Finset.mem_univ y', by rw [hQy', one_mul]; exact hPf_step⟩
      obtain ⟨t, ht_le, ht_pos⟩ := ih y' (by dsimp [y']; omega) hy'_lt (by dsimp [y']; omega)
      refine ⟨t + 1, by omega, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun a _ ↦ mul_nonneg (hM_pow_nn t 0 a) (hM_nn a y))
        ⟨y', Finset.mem_univ y', mul_pos ht_pos hMy'y⟩

private lemma inPlaneSelfQ_reach_zero (q_i r_i N_sat k_i : ℕ) (hq : 1 ≤ q_i)
    (hN : 1 ≤ N_sat) (hk : 1 ≤ k_i) {lam : ℝ} (hlam : 0 < lam) {κ : ℕ → ℝ}
    (hκ0 : κ 0 = 1) (hκ_nonneg : ∀ k, 0 ≤ κ k) (hκ_anti : Antitone κ) (hκ1 : 0 < κ 1) :
    ∀ (y : Fin (q_i + r_i + 1)),
      ∃ t : ℕ, t ≤ (y : ℕ) + q_i ∧ 0 < (inPlaneSelfQ q_i r_i N_sat k_i lam κ ^ t) 0 y := by
  let M := inPlaneSelfQ q_i r_i N_sat k_i lam κ
  have hM_nn : ∀ a b, 0 ≤ M a b := fun a b ↦
    Matrix.nonneg_of_mem_colStochastic
      (inPlaneSelfQ_mem_colStochastic q_i r_i N_sat k_i hlam.le hq hκ0 hκ_nonneg hκ_anti)
  have hM_pow_nn : ∀ t a b, 0 ≤ (M ^ t) a b := fun t a b ↦
    Matrix.nonneg_of_mem_colStochastic
      (pow_mem (inPlaneSelfQ_mem_colStochastic q_i r_i N_sat k_i hlam.le hq hκ0 hκ_nonneg hκ_anti)
        t)
  suffices h : ∀ (n : ℕ) (y : Fin (q_i + r_i + 1)), (y : ℕ) ≤ n →
      ∃ t : ℕ, t ≤ (y : ℕ) + q_i ∧ 0 < (M ^ t) 0 y from fun y ↦ h (y : ℕ) y le_rfl
  intro n
  induction n with
  | zero =>
    intro y hy
    have hy0 : y = 0 := Fin.ext (Nat.eq_zero_of_le_zero hy)
    subst hy0
    exact ⟨0, Nat.zero_le _, by simp⟩
  | succ m ih =>
    intro y hy
    by_cases hy0 : (y : ℕ) = 0
    · have heq : y = 0 := Fin.ext hy0
      subst heq
      exact ⟨0, Nat.zero_le _, by simp⟩
    · by_cases hlt : (y : ℕ) < q_i
      · obtain ⟨t, ht_le, ht_pos⟩ := inPlaneSelfQ_reach_zero_of_lt q_i r_i N_sat k_i hq hN hk
          hlam hκ0 hκ_nonneg hκ_anti hκ1 (q_i - (y : ℕ)) y (Nat.pos_of_ne_zero hy0) hlt rfl
        exact ⟨t, by omega, ht_pos⟩
      · obtain ⟨i, hi_lt, hQi_pos⟩ := inPlaneReplenishMatrix_lt_pos_of_ge hq r_i hκ0 hκ_nonneg
          hκ_anti hκ1 (not_lt.mp hlt)
        have hMiy : 0 < M i y := by
          dsimp only [M]
          rw [inPlaneSelfQ_apply, Matrix.mul_apply]
          refine Finset.sum_pos' (fun a _ ↦ mul_nonneg
            (inPlaneReplenishMatrix_nonneg q_i r_i hκ_nonneg hκ_anti i a)
            (inPlaneFailureMatrix_nonneg (q_i + r_i) N_sat k_i hlam.le a y))
            ⟨y, Finset.mem_univ y,
              mul_pos hQi_pos (inPlaneFailureMatrix_diag_pos (q_i + r_i) N_sat k_i hlam.le y)⟩
        obtain ⟨t, ht_le, ht_pos⟩ := ih i (by omega)
        refine ⟨t + 1, by omega, ?_⟩
        rw [pow_succ, Matrix.mul_apply]
        exact Finset.sum_pos' (fun a _ ↦ mul_nonneg (hM_pow_nn t 0 a) (hM_nn a y))
          ⟨i, Finset.mem_univ i, mul_pos ht_pos hMiy⟩

private lemma inPlaneSelfQ_pow_zero_pos (q_i r_i N_sat k_i : ℕ) (hq : 1 ≤ q_i)
    (hN : 1 ≤ N_sat) (hk : 1 ≤ k_i) {lam : ℝ} (hlam : 0 < lam) {κ : ℕ → ℝ}
    (hκ0 : κ 0 = 1) (hκ_nonneg : ∀ k, 0 ≤ κ k) (hκ_anti : Antitone κ) (hκ1 : 0 < κ 1)
    (y : Fin (q_i + r_i + 1)) :
    0 < (inPlaneSelfQ q_i r_i N_sat k_i lam κ ^ (q_i + r_i + q_i)) 0 y := by
  let M := inPlaneSelfQ q_i r_i N_sat k_i lam κ
  have hM_col := inPlaneSelfQ_mem_colStochastic q_i r_i N_sat k_i hlam.le hq hκ0 hκ_nonneg hκ_anti
  have hM_nn : ∀ a b, 0 ≤ M a b := fun a b ↦ Matrix.nonneg_of_mem_colStochastic hM_col
  have hM_pow_nn : ∀ t a b, 0 ≤ (M ^ t) a b := fun t a b ↦
    Matrix.nonneg_of_mem_colStochastic (pow_mem hM_col t)
  have hloop : ∀ s : ℕ, 0 < (M ^ s) 0 0 := by
    intro s
    induction s with
    | zero => simp
    | succ s ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun a _ ↦ mul_nonneg (hM_pow_nn s 0 a) (hM_nn a 0))
        ⟨0, Finset.mem_univ 0,
          mul_pos ih (inPlaneSelfQ_diag_zero_pos q_i r_i N_sat k_i hlam hκ0 hκ_nonneg hκ_anti)⟩
  obtain ⟨t, ht_le, ht_pos⟩ := inPlaneSelfQ_reach_zero q_i r_i N_sat k_i hq hN hk hlam hκ0
    hκ_nonneg hκ_anti hκ1 y
  have hy_le : (y : ℕ) ≤ q_i + r_i := Nat.lt_succ_iff.mp y.isLt
  have ht_K : t ≤ q_i + r_i + q_i := by omega
  rw [show q_i + r_i + q_i = (q_i + r_i + q_i - t) + t by omega, pow_add, Matrix.mul_apply]
  exact Finset.sum_pos' (fun a _ ↦ mul_nonneg (hM_pow_nn _ 0 a) (hM_pow_nn t a y))
    ⟨0, Finset.mem_univ 0, mul_pos (hloop _) ht_pos⟩

/-- The transpose of `inPlaneSelfQ` is unichain for `1 ≤ q_i, 1 ≤ N_sat, 1 ≤ k_i, 0 < lam` and
valid `κ`. -/
theorem isUnichain_transpose_inPlaneSelfQ (q_i r_i N_sat k_i : ℕ)
    (hq : 1 ≤ q_i) (hN : 1 ≤ N_sat) (hk : 1 ≤ k_i) {lam : ℝ} (hlam : 0 < lam)
    {κ : ℕ → ℝ} (hκ0 : κ 0 = 1) (hκ_nonneg : ∀ k, 0 ≤ κ k) (hκ_anti : Antitone κ) :
    (inPlaneSelfQ q_i r_i N_sat k_i lam κ)ᵀ.IsUnichain := by
  have hQ_col := inPlaneSelfQ_mem_colStochastic q_i r_i N_sat k_i hlam.le hq hκ0 hκ_nonneg hκ_anti
  rcases eq_or_lt_of_le (hκ_nonneg 1) with hκ1 | hκ1
  · have hP1 : inPlaneReplenishMatrix q_i r_i κ = 1 :=
      inPlaneReplenishMatrix_eq_one_of_one_eq_zero hq r_i hκ0 hκ_nonneg hκ_anti hκ1.symm
    let K : ℕ := max (q_i + r_i) 1
    refine isUnichain_transpose_of_colStochastic_exists_pow_pos hQ_col (Fin.last (q_i + r_i)) K
      fun y ↦ ?_
    have hpow_eq : inPlaneSelfQ q_i r_i N_sat k_i lam κ ^ K =
        failureMatrix (q_i + r_i) N_sat lam ^ (K * k_i) := by
      rw [inPlaneSelfQ_def, hP1, one_mul, inPlaneFailureMatrix_def, ← pow_mul, mul_comm k_i K]
    rw [hpow_eq]
    have hK_pos : 1 ≤ K := le_max_right _ _
    have hreach : q_i + r_i ≤ (K * k_i) * N_sat := by
      calc q_i + r_i ≤ K := le_max_left _ _
        _ ≤ K * k_i := Nat.le_mul_of_pos_right K hk
        _ ≤ (K * k_i) * N_sat := Nat.le_mul_of_pos_right _ hN
    exact failureMatrix_pow_bottom_pos (q_i + r_i) (Nat.mul_pos hK_pos hk) hreach hlam hN y
  · refine isUnichain_transpose_of_colStochastic_exists_pow_pos hQ_col 0 (q_i + r_i + q_i)
      fun y ↦ inPlaneSelfQ_pow_zero_pos q_i r_i N_sat k_i hq hN hk hlam hκ0 hκ_nonneg hκ_anti
        hκ1.gt y

private lemma mul_pow_comm_shift {n : Type*} [Fintype n] [DecidableEq n]
    (A B : Matrix n n ℝ) (k : ℕ) :
    (B * A) ^ (k + 1) = B * (A * B) ^ k * A := by
  induction k with
  | zero => simp
  | succ m ih =>
    calc (B * A) ^ (m + 2) = (B * A) ^ (m + 1) * (B * A) := pow_succ _ (m + 1)
      _ = (B * (A * B) ^ m * A) * (B * A) := by rw [ih]
      _ = B * ((A * B) ^ m * (A * B)) * A := by simp only [Matrix.mul_assoc]
      _ = B * (A * B) ^ (m + 1) * A := by rw [← pow_succ]

/-- The transpose of `inPlaneSelfR` is unichain for `1 ≤ q_i, 1 ≤ N_sat, 1 ≤ k_i, 0 < lam` and
valid `κ`. -/
theorem isUnichain_transpose_inPlaneSelfR (q_i r_i N_sat k_i : ℕ)
    (hq : 1 ≤ q_i) (hN : 1 ≤ N_sat) (hk : 1 ≤ k_i) {lam : ℝ} (hlam : 0 < lam)
    {κ : ℕ → ℝ} (hκ0 : κ 0 = 1) (hκ_nonneg : ∀ k, 0 ≤ κ k) (hκ_anti : Antitone κ) :
    (inPlaneSelfR q_i r_i N_sat k_i lam κ)ᵀ.IsUnichain := by
  have hQ_col := inPlaneReplenishMatrix_mem_colStochastic hq r_i hκ0 hκ_nonneg hκ_anti
  have hR_col := inPlaneSelfR_mem_colStochastic q_i r_i N_sat k_i hlam.le hq hκ0 hκ_nonneg hκ_anti
  rcases eq_or_lt_of_le (hκ_nonneg 1) with hκ1 | hκ1
  · have hP1 : inPlaneReplenishMatrix q_i r_i κ = 1 :=
      inPlaneReplenishMatrix_eq_one_of_one_eq_zero hq r_i hκ0 hκ_nonneg hκ_anti hκ1.symm
    let K : ℕ := max (q_i + r_i) 1
    refine isUnichain_transpose_of_colStochastic_exists_pow_pos hR_col (Fin.last (q_i + r_i)) K
      fun y ↦ ?_
    have hpow_eq : inPlaneSelfR q_i r_i N_sat k_i lam κ ^ K =
        failureMatrix (q_i + r_i) N_sat lam ^ (K * k_i) := by
      rw [inPlaneSelfR_def, hP1, mul_one, inPlaneFailureMatrix_def, ← pow_mul, mul_comm k_i K]
    rw [hpow_eq]
    have hK_pos : 1 ≤ K := le_max_right _ _
    have hreach : q_i + r_i ≤ (K * k_i) * N_sat := by
      calc q_i + r_i ≤ K := le_max_left _ _
        _ ≤ K * k_i := Nat.le_mul_of_pos_right K hk
        _ ≤ (K * k_i) * N_sat := Nat.le_mul_of_pos_right _ hN
    exact failureMatrix_pow_bottom_pos (q_i + r_i) (Nat.mul_pos hK_pos hk) hreach hlam hN y
  · refine isUnichain_transpose_of_colStochastic_exists_pow_pos hR_col 0 (q_i + r_i + q_i + 1)
      fun y ↦ ?_
    obtain ⟨m₀, hm₀⟩ : ∃ m₀, 0 < inPlaneReplenishMatrix q_i r_i κ m₀ y := by
      by_contra hnot; push Not at hnot
      linarith [Matrix.sum_col_of_mem_colStochastic hQ_col y,
        Finset.sum_nonpos (fun m (_ : m ∈ Finset.univ) ↦ hnot m)]
    let K := q_i + r_i + q_i
    have hshift : inPlaneSelfR q_i r_i N_sat k_i lam κ ^ (K + 1) =
        inPlaneFailureMatrix (q_i + r_i) N_sat k_i lam *
          inPlaneSelfQ q_i r_i N_sat k_i lam κ ^ K *
          inPlaneReplenishMatrix q_i r_i κ := by
      rw [inPlaneSelfR_def, inPlaneSelfQ_def, mul_pow_comm_shift]
    have hMQ_nn : ∀ a b,
        0 ≤ (inPlaneSelfQ q_i r_i N_sat k_i lam κ ^ K) a b := fun a b ↦
      Matrix.nonneg_of_mem_colStochastic
        (pow_mem (inPlaneSelfQ_mem_colStochastic q_i r_i N_sat k_i hlam.le hq hκ0 hκ_nonneg hκ_anti)
          K)
    rw [hshift, Matrix.mul_assoc, Matrix.mul_apply]
    refine Finset.sum_pos' (fun a _ ↦ mul_nonneg
      (inPlaneFailureMatrix_nonneg (q_i + r_i) N_sat k_i hlam.le 0 a)
      (by
        rw [Matrix.mul_apply]
        exact Finset.sum_nonneg fun b _ ↦ mul_nonneg (hMQ_nn a b)
          (inPlaneReplenishMatrix_nonneg q_i r_i hκ_nonneg hκ_anti b y)))
      ⟨0, Finset.mem_univ 0, mul_pos
        (inPlaneFailureMatrix_diag_pos (q_i + r_i) N_sat k_i hlam.le 0) ?_⟩
    rw [Matrix.mul_apply]
    refine Finset.sum_pos' (fun b _ ↦ mul_nonneg (hMQ_nn 0 b)
      (inPlaneReplenishMatrix_nonneg q_i r_i hκ_nonneg hκ_anti b y))
      ⟨m₀, Finset.mem_univ m₀, mul_pos
        (inPlaneSelfQ_pow_zero_pos q_i r_i N_sat k_i hq hN hk hlam hκ0 hκ_nonneg hκ_anti
          hκ1.gt m₀)
        hm₀⟩

/-- Unique stationary post-replenishment distribution $\pi^{q_i}$ of the in-plane orbit. -/
noncomputable def inPlanePiQ (q_i r_i N_sat k_i : ℕ) (lam : ℝ) (κ : ℕ → ℝ) (hq : 1 ≤ q_i)
    (hN : 1 ≤ N_sat) (hk : 1 ≤ k_i) (hlam : 0 < lam) (hκ0 : κ 0 = 1)
    (hκ_nonneg : ∀ k, 0 ≤ κ k) (hκ_anti : Antitone κ) : Fin (q_i + r_i + 1) → ℝ :=
  colStochasticStationary
    (inPlaneSelfQ_mem_colStochastic q_i r_i N_sat k_i hlam.le hq hκ0 hκ_nonneg hκ_anti)
    (isUnichain_transpose_inPlaneSelfQ q_i r_i N_sat k_i hq hN hk hlam hκ0 hκ_nonneg hκ_anti)

/-- Unique stationary reorder-moment distribution $\pi^{r_i}$ of the in-plane orbit. -/
noncomputable def inPlanePiR (q_i r_i N_sat k_i : ℕ) (lam : ℝ) (κ : ℕ → ℝ) (hq : 1 ≤ q_i)
    (hN : 1 ≤ N_sat) (hk : 1 ≤ k_i) (hlam : 0 < lam) (hκ0 : κ 0 = 1)
    (hκ_nonneg : ∀ k, 0 ≤ κ k) (hκ_anti : Antitone κ) : Fin (q_i + r_i + 1) → ℝ :=
  colStochasticStationary
    (inPlaneSelfR_mem_colStochastic q_i r_i N_sat k_i hlam.le hq hκ0 hκ_nonneg hκ_anti)
    (isUnichain_transpose_inPlaneSelfR q_i r_i N_sat k_i hq hN hk hlam hκ0 hκ_nonneg hκ_anti)

/-- Average in-plane stock distribution $\pi^{\mathrm{ir}_i} = \frac{1}{k_i} \sum_{t=0}^{k_i-1}
P_f^t \pi^{q_i}$. -/
noncomputable def inPlanePiIR (q_i r_i N_sat k_i : ℕ) (lam : ℝ) (κ : ℕ → ℝ) (hq : 1 ≤ q_i)
    (hN : 1 ≤ N_sat) (hk : 1 ≤ k_i) (hlam : 0 < lam) (hκ0 : κ 0 = 1)
    (hκ_nonneg : ∀ k, 0 ≤ κ k) (hκ_anti : Antitone κ) : Fin (q_i + r_i + 1) → ℝ :=
  (1 / (k_i : ℝ)) • ∑ t ∈ Finset.range k_i,
    failureMatrix (q_i + r_i) N_sat lam ^ t *ᵥ
      inPlanePiQ q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti

section InPlaneDistLemmas
variable {q_i r_i N_sat k_i : ℕ} {lam : ℝ} {κ : ℕ → ℝ} {hq : 1 ≤ q_i} {hN : 1 ≤ N_sat}
  {hk : 1 ≤ k_i} {hlam : 0 < lam} {hκ0 : κ 0 = 1} {hκ_nonneg : ∀ k, 0 ≤ κ k}
  {hκ_anti : Antitone κ}

/-- Definitional formula for `inPlanePiQ`. -/
theorem inPlanePiQ_def :
    inPlanePiQ q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti =
      colStochasticStationary
        (inPlaneSelfQ_mem_colStochastic q_i r_i N_sat k_i hlam.le hq hκ0 hκ_nonneg hκ_anti)
        (isUnichain_transpose_inPlaneSelfQ q_i r_i N_sat k_i hq hN hk hlam hκ0 hκ_nonneg
          hκ_anti) := (rfl)

/-- Definitional formula for `inPlanePiR`. -/
theorem inPlanePiR_def :
    inPlanePiR q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti =
      colStochasticStationary
        (inPlaneSelfR_mem_colStochastic q_i r_i N_sat k_i hlam.le hq hκ0 hκ_nonneg hκ_anti)
        (isUnichain_transpose_inPlaneSelfR q_i r_i N_sat k_i hq hN hk hlam hκ0 hκ_nonneg
          hκ_anti) := (rfl)

/-- Definitional formula for `inPlanePiIR`. -/
theorem inPlanePiIR_def :
    inPlanePiIR q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti =
      (1 / (k_i : ℝ)) • ∑ t ∈ Finset.range k_i,
        failureMatrix (q_i + r_i) N_sat lam ^ t *ᵥ
          inPlanePiQ q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti := (rfl)

/-- Coordinate evaluation of `inPlanePiIR`. -/
@[simp, grind =] theorem inPlanePiIR_apply (i : Fin (q_i + r_i + 1)) :
    inPlanePiIR q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti i =
      (1 / (k_i : ℝ)) * ∑ t ∈ Finset.range k_i,
        (failureMatrix (q_i + r_i) N_sat lam ^ t *ᵥ
          inPlanePiQ q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti) i := by
  rw [inPlanePiIR_def, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]

/-- `inPlanePiQ` is a probability distribution. -/
theorem isProbDist_inPlanePiQ :
    ProbabilityTheory.IsProbDist
      (inPlanePiQ q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti) :=
  isProbDist_colStochasticStationary _ _

/-- `inPlanePiQ` belongs to `standardSimplex (q_i + r_i)`. -/
theorem mem_standardSimplex_inPlanePiQ :
    inPlanePiQ q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti ∈
      standardSimplex (q_i + r_i) :=
  (mem_standardSimplex_iff (q_i + r_i)).mpr isProbDist_inPlanePiQ

/-- `inPlanePiR` is a probability distribution. -/
theorem isProbDist_inPlanePiR :
    ProbabilityTheory.IsProbDist
      (inPlanePiR q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti) :=
  isProbDist_colStochasticStationary _ _

/-- `inPlanePiR` belongs to `standardSimplex (q_i + r_i)`. -/
theorem mem_standardSimplex_inPlanePiR :
    inPlanePiR q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti ∈
      standardSimplex (q_i + r_i) :=
  (mem_standardSimplex_iff (q_i + r_i)).mpr isProbDist_inPlanePiR

/-- Self-transition stationarity `(P_{q_i} P_{f_i}) *ᵥ π^{q_i} = π^{q_i}`. -/
theorem inPlanePiQ_self_mulVec :
    inPlaneSelfQ q_i r_i N_sat k_i lam κ *ᵥ
        inPlanePiQ q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti =
      inPlanePiQ q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti :=
  mulVec_colStochasticStationary _ _

/-- Self-transition stationarity `(P_{f_i} P_{q_i}) *ᵥ π^{r_i} = π^{r_i}`. -/
theorem inPlanePiR_self_mulVec :
    inPlaneSelfR q_i r_i N_sat k_i lam κ *ᵥ
        inPlanePiR q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti =
      inPlanePiR q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti :=
  mulVec_colStochasticStationary _ _

/-- Coupling identity $\pi^{r_i} = P_{f_i} \pi^{q_i}$ (Eq. (33)). -/
theorem inPlanePiR_eq_mulVec :
    inPlanePiR q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti =
      inPlaneFailureMatrix (q_i + r_i) N_sat k_i lam *ᵥ
        inPlanePiQ q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti := by
  let pi_q := inPlanePiQ q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti
  let P_f := inPlaneFailureMatrix (q_i + r_i) N_sat k_i lam
  have hPf := inPlaneFailureMatrix_mem_colStochastic (q_i + r_i) N_sat k_i hlam.le
  have hpiq := ProbabilityTheory.isProbDist_iff.mp
    (isProbDist_inPlanePiQ : ProbabilityTheory.IsProbDist pi_q)
  have hv_prob : ProbabilityTheory.IsProbDist (P_f *ᵥ pi_q) :=
    ProbabilityTheory.isProbDist_iff.mpr ⟨Matrix.nonneg_mulVec_of_mem_colStochastic hPf hpiq.1,
      (Matrix.sum_mulVec_of_mem_colStochastic hPf).trans hpiq.2⟩
  have hv_mul : inPlaneSelfR q_i r_i N_sat k_i lam κ *ᵥ (P_f *ᵥ pi_q) = P_f *ᵥ pi_q :=
    calc _ = P_f *ᵥ (inPlaneSelfQ q_i r_i N_sat k_i lam κ *ᵥ pi_q) := by
          simp only [inPlaneSelfR_def, inPlaneSelfQ_def, P_f, Matrix.mulVec_mulVec,
            Matrix.mul_assoc]
      _ = P_f *ᵥ pi_q := by rw [inPlanePiQ_self_mulVec]
  rw [inPlanePiR_def]; exact (eq_colStochasticStationary_of_mulVec _ _ hv_prob hv_mul).symm

/-- Coupling identity $\pi^{q_i} = P_{q_i} \pi^{r_i}$. -/
theorem inPlanePiQ_eq_mulVec :
    inPlanePiQ q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti =
      inPlaneReplenishMatrix q_i r_i κ *ᵥ
        inPlanePiR q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti := by
  rw [inPlanePiR_eq_mulVec, Matrix.mulVec_mulVec, ← inPlaneSelfQ_def, inPlanePiQ_self_mulVec]

/-- Uniform lower bound on `inPlanePiR ... (Fin.last (q_i + r_i))` independent of `κ`. -/
theorem inPlanePiR_bottom_ge_min :
    Finset.univ.inf' Finset.univ_nonempty
        (fun m : Fin (q_i + r_i + 1) ↦
          inPlaneFailureMatrix (q_i + r_i) N_sat k_i lam (Fin.last (q_i + r_i)) m) ≤
      inPlanePiR q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti
        (Fin.last (q_i + r_i)) := by
  let c := Finset.univ.inf' Finset.univ_nonempty fun m : Fin (q_i + r_i + 1) ↦
    inPlaneFailureMatrix (q_i + r_i) N_sat k_i lam (Fin.last (q_i + r_i)) m
  let pi_q := inPlanePiQ q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti
  have hpiq := ProbabilityTheory.isProbDist_iff.mp
    (isProbDist_inPlanePiQ : ProbabilityTheory.IsProbDist pi_q)
  rw [inPlanePiR_eq_mulVec, Matrix.mulVec, dotProduct]
  calc c = ∑ m : Fin (q_i + r_i + 1), c * pi_q m := by rw [← Finset.mul_sum, hpiq.2, mul_one]
    _ ≤ _ := Finset.sum_le_sum fun m _ ↦
        mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ m)) (hpiq.1 m)

/-- Strict positivity of `inPlanePiR ... (Fin.last (q_i + r_i))` when `q_i + r_i ≤ k_i * N_sat`. -/
theorem inPlanePiR_bottom_pos (hreach : q_i + r_i ≤ k_i * N_sat) :
    0 < inPlanePiR q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti
      (Fin.last (q_i + r_i)) :=
  ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun m _ ↦
    inPlaneFailureMatrix_bottom_pos (q_i + r_i) hk hreach hN hlam m).trans_le
      inPlanePiR_bottom_ge_min

/-- Unconditionally, `inPlanePiR` assigns strictly positive probability to at least one
reordering state (`stockLevel (q_i + r_i) j ≤ r_i`). -/
theorem inPlanePiR_exists_le_pos :
    ∃ j : Fin (q_i + r_i + 1),
      stockLevel (q_i + r_i) j ≤ r_i ∧
        0 < inPlanePiR q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti j := by
  let pi_r := inPlanePiR q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti
  have hpir := ProbabilityTheory.isProbDist_iff.mp
    (isProbDist_inPlanePiR : ProbabilityTheory.IsProbDist pi_r)
  by_contra hno
  push Not at hno
  have hzero_le : ∀ j : Fin (q_i + r_i + 1), stockLevel (q_i + r_i) j ≤ r_i → pi_r j = 0 :=
    fun j hj ↦ le_antisymm (hno j hj) (hpir.1 j)
  have hzero_ge : ∀ j : Fin (q_i + r_i + 1), q_i ≤ (j : ℕ) → pi_r j = 0 := by
    intro j hj
    apply hzero_le j
    have hsub := stockLevel_eq_sub (q_i + r_i) j
    omega
  have hPq_mul : inPlaneReplenishMatrix q_i r_i κ *ᵥ pi_r = pi_r := by
    ext i
    rw [Matrix.mulVec, dotProduct]
    by_cases hi : (i : ℕ) < q_i
    · rw [Finset.sum_eq_single i]
      · rw [inPlaneReplenishMatrix_apply, ite_eq_left ⟨rfl, le_rfl⟩,
          ite_eq_left (Nat.div_eq_of_lt hi), Nat.div_eq_of_lt hi, hκ0, one_mul]
      · intro j _ hji
        by_cases hj : (j : ℕ) < q_i
        · rw [inPlaneReplenishMatrix_apply]
          have hfalse : ¬ ((i : ℕ) % q_i = (j : ℕ) % q_i ∧ (i : ℕ) / q_i ≤ (j : ℕ) / q_i) := by
            intro ⟨hmod, _⟩
            rw [Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at hmod
            exact hji (Fin.ext hmod.symm)
          rw [ite_eq_right hfalse, zero_mul]
        · rw [hzero_ge j (not_lt.mp hj), mul_zero]
      · intro hi_mem; exact (hi_mem (Finset.mem_univ i)).elim
    · rw [hzero_ge i (not_lt.mp hi)]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases hj : (j : ℕ) < q_i
      · rw [inPlaneReplenishMatrix_apply]
        have hdiv_j : (j : ℕ) / q_i = 0 := Nat.div_eq_of_lt hj
        have hdiv_i : 1 ≤ (i : ℕ) / q_i := Nat.div_pos (not_lt.mp hi) hq
        have hfalse : ¬ ((i : ℕ) % q_i = (j : ℕ) % q_i ∧ (i : ℕ) / q_i ≤ (j : ℕ) / q_i) := by
          omega
        rw [ite_eq_right hfalse, zero_mul]
      · rw [hzero_ge j (not_lt.mp hj), mul_zero]
  have hPf_mul :
      inPlaneFailureMatrix (q_i + r_i) N_sat k_i lam *ᵥ pi_r = pi_r := by
    calc inPlaneFailureMatrix (q_i + r_i) N_sat k_i lam *ᵥ pi_r
        = inPlaneFailureMatrix (q_i + r_i) N_sat k_i lam *ᵥ
            (inPlaneReplenishMatrix q_i r_i κ *ᵥ pi_r) := by rw [hPq_mul]
      _ = inPlaneSelfR q_i r_i N_sat k_i lam κ *ᵥ pi_r := by
            rw [inPlaneSelfR_def, Matrix.mulVec_mulVec]
      _ = pi_r := inPlanePiR_self_mulVec
  let S : Finset (Fin (q_i + r_i + 1)) := Finset.univ.filter fun j ↦ 0 < pi_r j
  have hS_ne : S.Nonempty := by
    by_contra hS_empty
    rw [Finset.not_nonempty_iff_eq_empty] at hS_empty
    have hle0 : ∀ j : Fin (q_i + r_i + 1), pi_r j ≤ 0 := fun j ↦ by
      by_contra hpos
      have hmem : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j, not_le.mp hpos⟩
      rw [hS_empty] at hmem
      exact Finset.notMem_empty j hmem
    linarith [Finset.sum_nonpos (fun j (_ : j ∈ Finset.univ) ↦ hle0 j), hpir.2]
  let j_max : Fin (q_i + r_i + 1) := S.max' hS_ne
  have hj_max_pos : 0 < pi_r j_max := (Finset.mem_filter.mp (S.max'_mem hS_ne)).2
  have hj_max_lt : (j_max : ℕ) < q_i := by
    by_contra hge
    linarith [hzero_ge j_max (not_lt.mp hge)]
  let i_next : Fin (q_i + r_i + 1) := ⟨(j_max : ℕ) + 1, by omega⟩
  have hi_next_gt : j_max < i_next := Fin.mk_lt_mk.mpr (Nat.lt_succ_self _)
  have hi_next_zero : pi_r i_next = 0 := by
    refine le_antisymm (not_lt.mp fun hpos ↦ ?_) (hpir.1 i_next)
    have hle := Finset.le_max' S i_next (Finset.mem_filter.mpr ⟨Finset.mem_univ i_next, hpos⟩)
    exact (not_le.mpr hi_next_gt) hle
  have hj_max_rev : 1 ≤ (Fin.rev j_max : ℕ) := by
    rw [Fin.val_rev]
    omega
  have hi_next_rev : (Fin.rev i_next : ℕ) = (Fin.rev j_max : ℕ) - 1 := by
    simp [i_next, Fin.val_rev]
    omega
  have hstep_pos :
      0 < (inPlaneFailureMatrix (q_i + r_i) N_sat k_i lam *ᵥ pi_r) i_next := by
    rw [Matrix.mulVec, dotProduct]
    refine Finset.sum_pos' (fun b _ ↦ mul_nonneg
      (inPlaneFailureMatrix_nonneg (q_i + r_i) N_sat k_i hlam.le i_next b) (hpir.1 b))
      ⟨j_max, Finset.mem_univ j_max, mul_pos
        (inPlaneFailureMatrix_step_down_pos hk hN hlam hj_max_rev hi_next_rev) hj_max_pos⟩
  have heq_zero : (inPlaneFailureMatrix (q_i + r_i) N_sat k_i lam *ᵥ pi_r) i_next = 0 := by
    rw [hPf_mul, hi_next_zero]
  linarith

/-- `inPlanePiIR` is a probability distribution on `Fin (q_i + r_i + 1)`. -/
theorem isProbDist_inPlanePiIR :
    ProbabilityTheory.IsProbDist
      (inPlanePiIR q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti) := by
  let pi_q := inPlanePiQ q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti
  have hpiq := ProbabilityTheory.isProbDist_iff.mp
    (isProbDist_inPlanePiQ : ProbabilityTheory.IsProbDist pi_q)
  refine ProbabilityTheory.isProbDist_iff.mpr ⟨fun i ↦ ?_, ?_⟩
  · rw [inPlanePiIR_apply]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦
      Matrix.nonneg_mulVec_of_mem_colStochastic
        (failureMatrix_pow_mem_colStochastic (q_i + r_i) N_sat hlam.le t) hpiq.1 i)
  · simp_rw [inPlanePiIR_apply]; rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∑ t ∈ Finset.range k_i, ∑ i : Fin (q_i + r_i + 1),
        (failureMatrix (q_i + r_i) N_sat lam ^ t *ᵥ pi_q) i = (k_i : ℝ) := by
      have hterm : ∀ t ∈ Finset.range k_i,
          ∑ i : Fin (q_i + r_i + 1), (failureMatrix (q_i + r_i) N_sat lam ^ t *ᵥ pi_q) i =
            ∑ i : Fin (q_i + r_i + 1), pi_q i := fun t _ ↦
        Matrix.sum_mulVec_of_mem_colStochastic
          (failureMatrix_pow_mem_colStochastic (q_i + r_i) N_sat hlam.le t)
      rw [Finset.sum_congr rfl hterm, hpiq.2, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, mul_one]
    rw [hinner, one_div, inv_mul_cancel₀ (Nat.cast_pos.mpr hk).ne']

/-- `inPlanePiIR` belongs to `standardSimplex (q_i + r_i)`. -/
theorem mem_standardSimplex_inPlanePiIR :
    inPlanePiIR q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti ∈
      standardSimplex (q_i + r_i) :=
  (mem_standardSimplex_iff (q_i + r_i)).mpr isProbDist_inPlanePiIR

end InPlaneDistLemmas

private lemma parkingAvail_valid {N_bar_p : ℕ} {pi_p : Fin (N_bar_p + 1) → ℝ}
    (hpi : pi_p ∈ standardSimplex N_bar_p) :
    parkingAvail N_bar_p pi_p 0 = 1 ∧ (∀ k, 0 ≤ parkingAvail N_bar_p pi_p k) ∧
      Antitone (parkingAvail N_bar_p pi_p) :=
  let hprob := (mem_standardSimplex_iff N_bar_p).mp hpi
  let hnn := (ProbabilityTheory.isProbDist_iff.mp hprob).1
  ⟨parkingAvail_zero hprob, parkingAvail_nonneg hnn, parkingAvail_antitone hnn⟩

/-- Continuity of `pi_p ↦ inPlanePiQ` on `standardSimplex N_bar_p` driven by `parkingAvail`. -/
theorem continuousOn_inPlanePiQ_of_parkingAvail (N_bar_p q_i r_i N_sat k_i : ℕ) {lam : ℝ}
    (hq : 1 ≤ q_i) (hN : 1 ≤ N_sat) (hk : 1 ≤ k_i) (hlam : 0 < lam) :
    ContinuousOn (fun pi_p : Fin (N_bar_p + 1) → ℝ ↦
      @dite (Fin (q_i + r_i + 1) → ℝ) (pi_p ∈ standardSimplex N_bar_p)
        (Classical.propDecidable _)
        (fun hpi ↦ inPlanePiQ q_i r_i N_sat k_i lam (parkingAvail N_bar_p pi_p) hq hN hk hlam
          (parkingAvail_zero ((mem_standardSimplex_iff N_bar_p).mp hpi))
          (parkingAvail_nonneg (ProbabilityTheory.isProbDist_iff.mp
            ((mem_standardSimplex_iff N_bar_p).mp hpi)).1)
          (parkingAvail_antitone (ProbabilityTheory.isProbDist_iff.mp
            ((mem_standardSimplex_iff N_bar_p).mp hpi)).1)) (fun _ ↦ 0))
      (standardSimplex N_bar_p) :=
  (continuousOn_colStochasticStationary
    (F := fun pi_p ↦ inPlaneSelfQ q_i r_i N_sat k_i lam (parkingAvail N_bar_p pi_p))
    (by simp only [inPlaneSelfQ_def]; exact ((continuous_inPlaneReplenishMatrix_parkingAvail
      N_bar_p q_i r_i).mul continuous_const).continuousOn)
    (fun p hp ↦ have hv := parkingAvail_valid hp
      inPlaneSelfQ_mem_colStochastic q_i r_i N_sat k_i hlam.le hq hv.1 hv.2.1 hv.2.2)
    (fun p hp ↦ have hv := parkingAvail_valid hp
      isUnichain_transpose_inPlaneSelfQ q_i r_i N_sat k_i hq hN hk hlam hv.1 hv.2.1 hv.2.2)).congr
    fun pi_p hpi ↦ by simp only [dite_eq_left hpi, inPlanePiQ_def]

/-- Continuity of `pi_p ↦ inPlanePiR` on `standardSimplex N_bar_p` driven by `parkingAvail`. -/
theorem continuousOn_inPlanePiR_of_parkingAvail (N_bar_p q_i r_i N_sat k_i : ℕ) {lam : ℝ}
    (hq : 1 ≤ q_i) (hN : 1 ≤ N_sat) (hk : 1 ≤ k_i) (hlam : 0 < lam) :
    ContinuousOn (fun pi_p : Fin (N_bar_p + 1) → ℝ ↦
      @dite (Fin (q_i + r_i + 1) → ℝ) (pi_p ∈ standardSimplex N_bar_p)
        (Classical.propDecidable _)
        (fun hpi ↦ inPlanePiR q_i r_i N_sat k_i lam (parkingAvail N_bar_p pi_p) hq hN hk hlam
          (parkingAvail_zero ((mem_standardSimplex_iff N_bar_p).mp hpi))
          (parkingAvail_nonneg (ProbabilityTheory.isProbDist_iff.mp
            ((mem_standardSimplex_iff N_bar_p).mp hpi)).1)
          (parkingAvail_antitone (ProbabilityTheory.isProbDist_iff.mp
            ((mem_standardSimplex_iff N_bar_p).mp hpi)).1)) (fun _ ↦ 0))
      (standardSimplex N_bar_p) :=
  (continuousOn_colStochasticStationary
    (F := fun pi_p ↦ inPlaneSelfR q_i r_i N_sat k_i lam (parkingAvail N_bar_p pi_p))
    (by simp only [inPlaneSelfR_def]; exact (continuous_const.mul
      (continuous_inPlaneReplenishMatrix_parkingAvail N_bar_p q_i r_i)).continuousOn)
    (fun p hp ↦ have hv := parkingAvail_valid hp
      inPlaneSelfR_mem_colStochastic q_i r_i N_sat k_i hlam.le hq hv.1 hv.2.1 hv.2.2)
    (fun p hp ↦ have hv := parkingAvail_valid hp
      isUnichain_transpose_inPlaneSelfR q_i r_i N_sat k_i hq hN hk hlam hv.1 hv.2.1 hv.2.2)).congr
    fun pi_p hpi ↦ by simp only [dite_eq_left hpi, inPlanePiR_def]

/-- Continuity of `pi_p ↦ inPlanePiIR` on `standardSimplex N_bar_p` driven by `parkingAvail`. -/
theorem continuousOn_inPlanePiIR_of_parkingAvail (N_bar_p q_i r_i N_sat k_i : ℕ) {lam : ℝ}
    (hq : 1 ≤ q_i) (hN : 1 ≤ N_sat) (hk : 1 ≤ k_i) (hlam : 0 < lam) :
    ContinuousOn (fun pi_p : Fin (N_bar_p + 1) → ℝ ↦
      @dite (Fin (q_i + r_i + 1) → ℝ) (pi_p ∈ standardSimplex N_bar_p)
        (Classical.propDecidable _)
        (fun hpi ↦ inPlanePiIR q_i r_i N_sat k_i lam (parkingAvail N_bar_p pi_p) hq hN hk hlam
          (parkingAvail_zero ((mem_standardSimplex_iff N_bar_p).mp hpi))
          (parkingAvail_nonneg (ProbabilityTheory.isProbDist_iff.mp
            ((mem_standardSimplex_iff N_bar_p).mp hpi)).1)
          (parkingAvail_antitone (ProbabilityTheory.isProbDist_iff.mp
            ((mem_standardSimplex_iff N_bar_p).mp hpi)).1)) (fun _ ↦ 0))
      (standardSimplex N_bar_p) := by
  let g : (Fin (N_bar_p + 1) → ℝ) → (Fin (q_i + r_i + 1) → ℝ) := fun pi_p ↦
    @dite (Fin (q_i + r_i + 1) → ℝ) (pi_p ∈ standardSimplex N_bar_p)
      (Classical.propDecidable _)
      (fun hpi ↦ inPlanePiQ q_i r_i N_sat k_i lam (parkingAvail N_bar_p pi_p) hq hN hk hlam
        (parkingAvail_valid hpi).1 (parkingAvail_valid hpi).2.1 (parkingAvail_valid hpi).2.2)
      (fun _ ↦ 0)
  let H : (Fin (N_bar_p + 1) → ℝ) → (Fin (q_i + r_i + 1) → ℝ) := fun pi_p ↦
    ∑ t ∈ Finset.range k_i, failureMatrix (q_i + r_i) N_sat lam ^ t *ᵥ g pi_p
  have hg_dom : Continuous (fun p : standardSimplex N_bar_p ↦ g p.1) :=
    continuousOn_iff_continuous_domRestrict.mp
      (continuousOn_inPlanePiQ_of_parkingAvail N_bar_p q_i r_i N_sat k_i hq hN hk hlam)
  have hsum_dom : Continuous (fun p : standardSimplex N_bar_p ↦ H p.1) :=
    continuous_multiset_sum (Finset.range k_i).val fun t _ ↦ continuous_const.matrix_mulVec hg_dom
  refine (ContinuousOn.const_smul
    ((continuousOn_iff_continuous_domRestrict (f := H) (s := standardSimplex N_bar_p)).mpr
      hsum_dom) (1 / (k_i : ℝ))).congr fun pi_p hpi ↦ ?_
  simp only [H, g, Pi.smul_apply, dite_eq_left hpi, inPlanePiIR_def]

/-! ### 6. In-plane demand probability distribution $\eta_d$ -/

/-- Maximum possible in-plane batch demand `d_max = r_i / q_i + 1`. -/
def inPlaneDemandMax (q_i r_i : ℕ) : ℕ := r_i / q_i + 1

/-- Definitional formula for `inPlaneDemandMax`. -/
theorem inPlaneDemandMax_def : inPlaneDemandMax = fun (q_i r_i : ℕ) ↦ r_i / q_i + 1 := (rfl)

/-- Evaluation formula for `inPlaneDemandMax`. -/
@[simp, grind =] theorem inPlaneDemandMax_apply (q_i r_i : ℕ) :
    inPlaneDemandMax q_i r_i = r_i / q_i + 1 := (rfl)

/-- In-plane spare demand probability $\eta_d = P^{r_i}(D_i = d)$
(Eq. (39)). -/
def inPlaneDemandDist (q_i r_i : ℕ) (pi_r : Fin (q_i + r_i + 1) → ℝ) (d : ℕ) : ℝ :=
  ∑ j : Fin (q_i + r_i + 1),
    if inPlaneDemand q_i r_i (stockLevel (q_i + r_i) j) = d then pi_r j else 0

/-- Definitional formula for `inPlaneDemandDist`. -/
theorem inPlaneDemandDist_def :
    inPlaneDemandDist = fun (q_i r_i : ℕ) (pi_r : Fin (q_i + r_i + 1) → ℝ) (d : ℕ) ↦
      ∑ j : Fin (q_i + r_i + 1),
        if inPlaneDemand q_i r_i (stockLevel (q_i + r_i) j) = d then pi_r j else 0 := (rfl)

/-- Evaluation formula for `inPlaneDemandDist`. -/
@[simp, grind =] theorem inPlaneDemandDist_apply (q_i r_i : ℕ) (pi_r : Fin (q_i + r_i + 1) → ℝ)
    (d : ℕ) :
    inPlaneDemandDist q_i r_i pi_r d =
      ∑ j : Fin (q_i + r_i + 1),
        if inPlaneDemand q_i r_i (stockLevel (q_i + r_i) j) = d then pi_r j else 0 := (rfl)

private lemma stockIdx_sub_eq {N k : ℕ} (hk : k < N + 1) :
    stockIdx N ⟨N - k, by omega⟩ = ⟨k, hk⟩ := by
  ext; rw [stockIdx_apply, Fin.val_rev]; dsimp only; omega

/-- Equivalence with Eq. (39): block sum over
`Ico (d * q_i) ((d + 1) * q_i)`. -/
theorem inPlaneDemandDist_eq_sum_range {q_i : ℕ} (hq : 1 ≤ q_i) (r_i : ℕ)
    (pi_r : Fin (q_i + r_i + 1) → ℝ) (d : ℕ) :
    inPlaneDemandDist q_i r_i pi_r d =
      ∑ k ∈ Finset.Ico (d * q_i) ((d + 1) * q_i),
        if hk : k < q_i + r_i + 1 then
          pi_r (stockIdx (q_i + r_i) ⟨q_i + r_i - k, by omega⟩)
        else 0 := by
  let s₁ := Finset.range (q_i + r_i + 1); let s₂ := Finset.Ico (d * q_i) ((d + 1) * q_i)
  let f : ℕ → ℝ := fun k ↦ if hk : k < q_i + r_i + 1 then
    pi_r (stockIdx (q_i + r_i) ⟨q_i + r_i - k, by omega⟩) else 0
  have hL : inPlaneDemandDist q_i r_i pi_r d = ∑ k ∈ s₁, if k ∈ s₂ then f k else 0 := by
    rw [inPlaneDemandDist_apply, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hsub : q_i + r_i - stockLevel (q_i + r_i) j = (j : ℕ) := by rw [stockLevel_eq_sub]; omega
    have hiff := inPlaneDemand_eq_iff hq
      (Nat.lt_succ_iff.mp (stockLevel_lt_succ (q_i + r_i) j)) d
    rw [hsub] at hiff
    simp only [s₂, f, Finset.mem_Ico, j.isLt, ↓reduceDIte, stockIdx_sub_eq j.isLt, hiff]
  have hR : (∑ k ∈ s₂, f k) = ∑ k ∈ s₂, if k ∈ s₁ then f k else 0 :=
    Finset.sum_congr rfl fun k _ ↦ by
      by_cases hk : k < q_i + r_i + 1
      · simp only [Finset.mem_range.mpr hk, ↓reduceIte, s₁]
      · simp only [show k ∉ s₁ from fun h ↦ hk (Finset.mem_range.mp h),
          ↓reduceIte, f, hk, ↓reduceDIte]
  rw [hL, hR, Finset.sum_ite_mem, Finset.sum_ite_mem, Finset.inter_comm]

/-- Clipped-interval form of `inPlaneDemandDist` over
`Ico (d * q_i) (min ((d + 1) * q_i) (q_i + r_i + 1))`. -/
theorem inPlaneDemandDist_eq_sum_Ico {q_i : ℕ} (hq : 1 ≤ q_i) (r_i : ℕ)
    (pi_r : Fin (q_i + r_i + 1) → ℝ) (d : ℕ) :
    inPlaneDemandDist q_i r_i pi_r d =
      ∑ k ∈ (Finset.Ico (d * q_i) (min ((d + 1) * q_i) (q_i + r_i + 1))).attach,
        pi_r ⟨k.1, (Finset.mem_Ico.mp k.2).2.trans_le (min_le_right _ _)⟩ := by
  rw [inPlaneDemandDist_eq_sum_range hq r_i pi_r d]
  have hsum :
      (∑ k ∈ Finset.Ico (d * q_i) (min ((d + 1) * q_i) (q_i + r_i + 1)),
          if hk : k < q_i + r_i + 1 then
            pi_r (stockIdx (q_i + r_i) ⟨q_i + r_i - k, by omega⟩) else 0) =
        ∑ k ∈ Finset.Ico (d * q_i) ((d + 1) * q_i),
          if hk : k < q_i + r_i + 1 then
            pi_r (stockIdx (q_i + r_i) ⟨q_i + r_i - k, by omega⟩) else 0 := by
    refine Finset.sum_subset (Finset.Ico_subset_Ico_right (min_le_left _ _)) fun k hk hnot ↦ ?_
    simp only [Finset.mem_Ico, lt_min_iff, not_and, not_lt] at hk hnot
    simp only [not_lt.mpr (hnot hk.1 hk.2), ↓reduceDIte]
  rw [← hsum, ← Finset.sum_attach]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hk_lt : k.1 < q_i + r_i + 1 := (Finset.mem_Ico.mp k.2).2.trans_le (min_le_right _ _)
  simp only [hk_lt, ↓reduceDIte, stockIdx_sub_eq hk_lt]

/-- Nonnegativity of `inPlaneDemandDist` when `pi_r` is entrywise nonnegative. -/
theorem inPlaneDemandDist_nonneg (q_i r_i : ℕ) {pi_r : Fin (q_i + r_i + 1) → ℝ}
    (hpi : ∀ j, 0 ≤ pi_r j) (d : ℕ) : 0 ≤ inPlaneDemandDist q_i r_i pi_r d := by
  rw [inPlaneDemandDist_apply]
  exact Finset.sum_nonneg fun j _ ↦ by split_ifs <;> [exact hpi j; exact le_rfl]

/-- `inPlaneDemandDist` vanishes above `inPlaneDemandMax q_i r_i`. -/
theorem inPlaneDemandDist_of_gt (q_i r_i : ℕ) (pi_r : Fin (q_i + r_i + 1) → ℝ)
    {d : ℕ} (hd : inPlaneDemandMax q_i r_i < d) : inPlaneDemandDist q_i r_i pi_r d = 0 := by
  rw [inPlaneDemandDist_apply]; refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hle := inPlaneDemand_le_max q_i r_i (stockLevel (q_i + r_i) j)
  rw [ite_eq_right_iff.mpr fun h ↦ ((hle.trans_lt hd).ne h).elim]

/-- Total demand probability `∑ d ≤ inPlaneDemandMax q_i r_i, η_d = 1`. -/
theorem inPlaneDemandDist_sum_one (q_i r_i : ℕ) {pi_r : Fin (q_i + r_i + 1) → ℝ}
    (hpi : ProbabilityTheory.IsProbDist pi_r) :
    ∑ d ∈ Finset.range (inPlaneDemandMax q_i r_i + 1), inPlaneDemandDist q_i r_i pi_r d = 1 := by
  simp_rw [inPlaneDemandDist_apply]; rw [Finset.sum_comm]
  have hinner : ∀ j : Fin (q_i + r_i + 1),
      (∑ d ∈ Finset.range (inPlaneDemandMax q_i r_i + 1),
        if inPlaneDemand q_i r_i (stockLevel (q_i + r_i) j) = d then pi_r j else 0) =
        pi_r j := fun j ↦ by
    have hmem : inPlaneDemand q_i r_i (stockLevel (q_i + r_i) j) ∈
        Finset.range (inPlaneDemandMax q_i r_i + 1) :=
      Finset.mem_range.mpr (Nat.lt_succ_of_le (inPlaneDemand_le_max q_i r_i _))
    rw [Finset.sum_ite_eq _ (inPlaneDemand q_i r_i (stockLevel (q_i + r_i) j)) (fun _ ↦ pi_r j),
      ite_eq_left_iff.mpr fun h ↦ (h hmem).elim]
  simp_rw [hinner]; exact (ProbabilityTheory.isProbDist_iff.mp hpi).2

/-- Infinite-sum normalization `HasSum (inPlaneDemandDist q_i r_i pi_r) 1`. -/
theorem hasSum_inPlaneDemandDist (q_i r_i : ℕ) {pi_r : Fin (q_i + r_i + 1) → ℝ}
    (hpi : ProbabilityTheory.IsProbDist pi_r) : HasSum (inPlaneDemandDist q_i r_i pi_r) 1 := by
  rw [← inPlaneDemandDist_sum_one q_i r_i hpi]
  exact hasSum_sum_of_ne_finset_zero fun d hd ↦
    inPlaneDemandDist_of_gt q_i r_i pi_r (by simpa using hd)

/-- Strict positivity `0 < η_{d_max}` when `0 < pi_r (Fin.last _)` and `0 ≤ pi_r`. -/
theorem inPlaneDemandDist_max_pos (q_i r_i : ℕ) {pi_r : Fin (q_i + r_i + 1) → ℝ}
    (hpi_nonneg : ∀ j, 0 ≤ pi_r j) (hlast : 0 < pi_r (Fin.last (q_i + r_i))) :
    0 < inPlaneDemandDist q_i r_i pi_r (inPlaneDemandMax q_i r_i) := by
  have hle := Finset.single_le_sum (f := fun j : Fin (q_i + r_i + 1) ↦
      if inPlaneDemand q_i r_i (stockLevel (q_i + r_i) j) = inPlaneDemandMax q_i r_i
      then pi_r j else 0)
    (fun j _ ↦ by split_ifs <;> [exact hpi_nonneg j; exact le_rfl])
    (Finset.mem_univ (Fin.last (q_i + r_i)))
  simp only [stockLevel_last, inPlaneDemand_zero, inPlaneDemandMax_apply, ↓reduceIte] at hle
  rw [inPlaneDemandDist_apply, inPlaneDemandMax_apply]; linarith

/-- Zero-demand probability `η_0 < 1` when `IsProbDist pi_r` and `0 < pi_r (Fin.last _)`. -/
theorem inPlaneDemandDist_zero_lt_one (q_i r_i : ℕ) {pi_r : Fin (q_i + r_i + 1) → ℝ}
    (hpi : ProbabilityTheory.IsProbDist pi_r) (hlast : 0 < pi_r (Fin.last (q_i + r_i))) :
    inPlaneDemandDist q_i r_i pi_r 0 < 1 := by
  have hnn := (ProbabilityTheory.isProbDist_iff.mp hpi).1
  have hpair := Finset.add_le_sum (fun d _ ↦ inPlaneDemandDist_nonneg q_i r_i hnn d)
    (Finset.mem_range.mpr (Nat.succ_pos _))
    (Finset.mem_range.mpr (Nat.lt_succ_self (inPlaneDemandMax q_i r_i)))
    (by rw [inPlaneDemandMax_apply]; exact (Nat.succ_ne_zero _).symm)
  linarith [inPlaneDemandDist_sum_one q_i r_i hpi, inPlaneDemandDist_max_pos q_i r_i hnn hlast]

/-- Strict positivity of `inPlaneDemandDist q_i r_i pi_r d` at some `d ≥ 1` whenever `0 ≤ pi_r`
and `0 < pi_r j` at some index `j` with `stockLevel (q_i + r_i) j ≤ r_i`. -/
theorem inPlaneDemandDist_exists_pos_of_le (q_i r_i : ℕ) {pi_r : Fin (q_i + r_i + 1) → ℝ}
    (hpi_nonneg : ∀ j, 0 ≤ pi_r j) {j : Fin (q_i + r_i + 1)}
    (hj_le : stockLevel (q_i + r_i) j ≤ r_i) (hj_pos : 0 < pi_r j) :
    ∃ d, 1 ≤ d ∧ 0 < inPlaneDemandDist q_i r_i pi_r d := by
  let d := inPlaneDemand q_i r_i (stockLevel (q_i + r_i) j)
  refine ⟨d, ?_, ?_⟩
  · dsimp [d]; rw [inPlaneDemand_of_le q_i hj_le]; exact Nat.succ_pos _
  · have hle := Finset.single_le_sum (f := fun k : Fin (q_i + r_i + 1) ↦
        if inPlaneDemand q_i r_i (stockLevel (q_i + r_i) k) = d then pi_r k else 0)
      (fun k _ ↦ by split_ifs <;> [exact hpi_nonneg k; exact le_rfl])
      (Finset.mem_univ j)
    simp only [d, ↓reduceIte] at hle
    rw [inPlaneDemandDist_apply]
    linarith

/-- Continuity of `pi_r ↦ inPlaneDemandDist q_i r_i pi_r d`. -/
theorem continuous_inPlaneDemandDist (q_i r_i d : ℕ) :
    Continuous (fun pi_r : Fin (q_i + r_i + 1) → ℝ ↦ inPlaneDemandDist q_i r_i pi_r d) := by
  simp only [inPlaneDemandDist_def]
  exact continuous_multiset_sum _ fun j _ ↦ by
    by_cases hj : inPlaneDemand q_i r_i (stockLevel (q_i + r_i) j) = d
    · simpa only [hj, ↓reduceIte] using continuous_apply j
    · simpa only [hj, ↓reduceIte] using continuous_const

end Papers.arxiv_2408_09250
