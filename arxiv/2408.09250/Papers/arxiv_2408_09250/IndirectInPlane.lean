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

/-- In-plane failure transition matrix $P_{f_i} = P_f^{k_i}$ (`\label{eq:indirect_qi2ri}`). -/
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

/-- Bottom-row (`stockLevel = 0`) positivity when `1 ≤ k_i`, `1 ≤ N_sat`, and `0 < lam`. -/
theorem inPlaneFailureMatrix_bottom_pos (N_bar : ℕ) {N_sat k_i : ℕ} {lam : ℝ}
    (hk : 1 ≤ k_i) (hN : 1 ≤ N_sat) (hlam : 0 < lam) (j : Fin (N_bar + 1)) :
    0 < inPlaneFailureMatrix N_bar N_sat k_i lam (Fin.last N_bar) j :=
  failureMatrix_pow_bottom_pos N_bar hk hlam hN j

/-- Continuity of `inPlaneFailureMatrix` in `lam`. -/
theorem continuous_inPlaneFailureMatrix (N_bar N_sat k_i : ℕ) :
    Continuous (fun lam : ℝ ↦ inPlaneFailureMatrix N_bar N_sat k_i lam) :=
  (continuous_failureMatrix N_bar N_sat).pow k_i

/-! ### 2. Parking availability probability $\kappa_j$ -/

/-- Parking availability $\kappa_j = \sum_{k=j}^{\bar{N}_{\mathrm{sat}_p}} \pi^{\mathrm{ir}_p}_k$
(`\label{eq:parking_avail}`). -/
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

/-- In-plane spare demand $D_i(x)$ (in batches of size `q_i`) (`\label{eq:park_demand_func}`). -/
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

/-- Exact equality with `Int.ceil` for `1 ≤ q_i`, `x ≤ r_i` (`\label{eq:park_demand_func}`). -/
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

/-- In-plane replenishment transition matrix $P_{q_i}$ (`\label{eq:park_avail_mat}`). -/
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

/-- In-plane self-transition matrix $P_{q_i} P_{f_i}$ (`\label{eq:inplane_sol_eq}`). -/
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

/-- In-plane self-transition matrix $P_{f_i} P_{q_i}$ (`\label{eq:inplane_sol_eq}`). -/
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

/-- The transpose of `inPlaneSelfQ` is unichain for `1 ≤ q_i, 1 ≤ N_sat, 1 ≤ k_i, 0 < lam` and
valid `κ`. -/
theorem isUnichain_transpose_inPlaneSelfQ (q_i r_i N_sat k_i : ℕ)
    (hq : 1 ≤ q_i) (hN : 1 ≤ N_sat) (hk : 1 ≤ k_i) {lam : ℝ} (hlam : 0 < lam)
    {κ : ℕ → ℝ} (hκ0 : κ 0 = 1) (hκ_nonneg : ∀ k, 0 ≤ κ k) (hκ_anti : Antitone κ) :
    (inPlaneSelfQ q_i r_i N_sat k_i lam κ)ᵀ.IsUnichain := by
  have hQ_col := inPlaneReplenishMatrix_mem_colStochastic hq r_i hκ0 hκ_nonneg hκ_anti
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, 0 < inPlaneReplenishMatrix q_i r_i κ i₀ (Fin.last (q_i + r_i)) := by
    by_contra hnot; push Not at hnot
    linarith [Matrix.sum_col_of_mem_colStochastic hQ_col (Fin.last (q_i + r_i)),
      Finset.sum_nonpos (fun i (_ : i ∈ Finset.univ) ↦ hnot i)]
  refine isUnichain_transpose_of_colStochastic_exists_pow_pos
    (inPlaneSelfQ_mem_colStochastic q_i r_i N_sat k_i hlam.le hq hκ0 hκ_nonneg hκ_anti)
    i₀ 1 fun y ↦ ?_
  rw [pow_one, inPlaneSelfQ_apply, Matrix.mul_apply]
  exact Finset.sum_pos' (fun m _ ↦ mul_nonneg
    (inPlaneReplenishMatrix_nonneg q_i r_i hκ_nonneg hκ_anti i₀ m)
    (inPlaneFailureMatrix_nonneg (q_i + r_i) N_sat k_i hlam.le m y))
    ⟨Fin.last (q_i + r_i), Finset.mem_univ _,
      mul_pos hi₀ (inPlaneFailureMatrix_bottom_pos (q_i + r_i) hk hN hlam y)⟩

/-- The transpose of `inPlaneSelfR` is unichain for `1 ≤ q_i, 1 ≤ N_sat, 1 ≤ k_i, 0 < lam` and
valid `κ`. -/
theorem isUnichain_transpose_inPlaneSelfR (q_i r_i N_sat k_i : ℕ)
    (hq : 1 ≤ q_i) (hN : 1 ≤ N_sat) (hk : 1 ≤ k_i) {lam : ℝ} (hlam : 0 < lam)
    {κ : ℕ → ℝ} (hκ0 : κ 0 = 1) (hκ_nonneg : ∀ k, 0 ≤ κ k) (hκ_anti : Antitone κ) :
    (inPlaneSelfR q_i r_i N_sat k_i lam κ)ᵀ.IsUnichain := by
  have hQ_col := inPlaneReplenishMatrix_mem_colStochastic hq r_i hκ0 hκ_nonneg hκ_anti
  refine isUnichain_transpose_of_colStochastic_exists_pow_pos
    (inPlaneSelfR_mem_colStochastic q_i r_i N_sat k_i hlam.le hq hκ0 hκ_nonneg hκ_anti)
    (Fin.last (q_i + r_i)) 1 fun y ↦ ?_
  obtain ⟨m₀, hm₀⟩ : ∃ m₀, 0 < inPlaneReplenishMatrix q_i r_i κ m₀ y := by
    by_contra hnot; push Not at hnot
    linarith [Matrix.sum_col_of_mem_colStochastic hQ_col y,
      Finset.sum_nonpos (fun m (_ : m ∈ Finset.univ) ↦ hnot m)]
  rw [pow_one, inPlaneSelfR_apply, Matrix.mul_apply]
  exact Finset.sum_pos' (fun m _ ↦ mul_nonneg
    (inPlaneFailureMatrix_nonneg (q_i + r_i) N_sat k_i hlam.le (Fin.last (q_i + r_i)) m)
    (inPlaneReplenishMatrix_nonneg q_i r_i hκ_nonneg hκ_anti m y))
    ⟨m₀, Finset.mem_univ _,
      mul_pos (inPlaneFailureMatrix_bottom_pos (q_i + r_i) hk hN hlam m₀) hm₀⟩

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

/-- Coupling identity $\pi^{r_i} = P_{f_i} \pi^{q_i}$ (`\label{eq:indirect_qi2ri}`). -/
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

/-- Strict positivity of `inPlanePiR ... (Fin.last (q_i + r_i))`. -/
theorem inPlanePiR_bottom_pos :
    0 < inPlanePiR q_i r_i N_sat k_i lam κ hq hN hk hlam hκ0 hκ_nonneg hκ_anti
      (Fin.last (q_i + r_i)) :=
  ((Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun m _ ↦
    inPlaneFailureMatrix_bottom_pos (q_i + r_i) hk hN hlam m).trans_le inPlanePiR_bottom_ge_min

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
(`\label{eq:inplane_demand_prob}`). -/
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

/-- Equivalence with Equation (44) (`\label{eq:inplane_demand_prob}`): block sum over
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

/-- Continuity of `pi_r ↦ inPlaneDemandDist q_i r_i pi_r d`. -/
theorem continuous_inPlaneDemandDist (q_i r_i d : ℕ) :
    Continuous (fun pi_r : Fin (q_i + r_i + 1) → ℝ ↦ inPlaneDemandDist q_i r_i pi_r d) := by
  simp only [inPlaneDemandDist_def]
  exact continuous_multiset_sum _ fun j _ ↦ by
    by_cases hj : inPlaneDemand q_i r_i (stockLevel (q_i + r_i) j) = d
    · simpa only [hj, ↓reduceIte] using continuous_apply j
    · simpa only [hj, ↓reduceIte] using continuous_const

end Papers.arxiv_2408_09250
