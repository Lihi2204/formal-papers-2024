module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongjiang Lei, Xiaqiu Wu, Ki-Hong Park,
   Gaofeng Pan, "3D Trajectory Design for Energy-constrained Aerial CRNs Under Probabilistic LoS
   Channel", arXiv:2406.01313 (v1), https://arxiv.org/abs/2406.01313v1. Original paper copyright
   (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2406_01313.SystemModel
public import Mathlib.Analysis.Convex.Function

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# User Scheduling and Transmit Power Subproblems (`P_{1.1}` and `P_{2.1}`)

This module formalizes Subproblems 1 (`P_{1.1}`, Section IV-A) and 2 (`P_{2.1}`, Section IV-B)
of *3D Trajectory Design for Energy-constrained Aerial CRNs Under Probabilistic LoS Channel*
(`arXiv:2406.01313v1`) under standard Lean axioms, together with Table II simulation witnesses.

## Main declarations

- `IsFeasibleP11`, `feasibleSetP11`, `convex_feasibleSetP11`, `IsFeasibleP0.to_P11`:
  linear-program relaxation `P_{1.1}` for user scheduling `α` with fixed trajectory and power.
- `bestBinarySchedule`, `bestBinarySchedule_binary`, `bestBinarySchedule_sum_le`,
  `bestBinarySchedule_feasibleP11`, `bestBinarySchedule_optimal_P11`,
  `bestBinarySchedule_feasibleP0`, `IsFeasibleP0.with_alpha_feasible`:
  explicit per-slot binary scheduling solution achieving global optimality in `P_{1.1}` and
  preserving `IsFeasibleP0` and non-decreasing objective value in `(27)`.
- `IsFeasibleP21`, `feasibleSetP21`, `concaveOn_losRate`, `concaveOn_avgRateLB_pB`,
  `convex_feasibleSetP21`, `IsFeasibleP0.to_P21`, `IsFeasibleP21.to_IsFeasibleP0`:
  convex transmit-power optimization subproblem `P_{2.1}` and its feasibility preservation.
- `table1_P11_witness`, `table1_P21_witness`: Table II domain witnesses exercising `P_{1.1}` and
  `P_{2.1}` on `table1HoverState`.

## Source correspondence

- `arXiv:2406.01313v1`, `double.tex`: Subproblem 1 (`(11a)`–`(11c)`),
  Subproblem 2 (`(12a)`–`(12b)`), convergence inequalities `(27)`–`(28)`, and Table II.

## Formalization Notes

- None in Subproblems 1–2 themselves (repaired `IsFeasibleP0` is used for trajectory kinematics).
-/

public section

namespace Papers.arxiv_2406_01313

/-! ### 1. Record Update Helpers for Scheduling and Transmit Power -/

/-- `slotRateLB` does not depend on the scheduling matrix `alpha`. -/
@[simp]
theorem slotRateLB_with_alpha {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (alpha : Fin R → Fin sys.N → ℝ) (r : Fin R) (n : Fin sys.N) :
    slotRateLB sys {s with alpha := alpha} r n = slotRateLB sys s r n := by
  simp only [slotRateLB_def]

/-- `avgRateLB` with updated scheduling matrix `alpha`. -/
theorem avgRateLB_with_alpha {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (alpha : Fin R → Fin sys.N → ℝ) :
    avgRateLB sys {s with alpha := alpha} =
      (∑ n : Fin sys.N, ∑ r : Fin R, alpha r n * slotRateLB sys s r n) / sys.N := by
  simp only [avgRateLB_def, sumSlotRateLB_def, slotRateLB_with_alpha]

/-- `interferenceAtPU` does not depend on the scheduling matrix `alpha`. -/
@[simp]
theorem interferenceAtPU_with_alpha {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (alpha : Fin R → Fin sys.N → ℝ) (n : Fin sys.N) :
    interferenceAtPU sys {s with alpha := alpha} n = interferenceAtPU sys s n := by
  simp only [interferenceAtPU_def]

/-- `slotRateLB` with updated transmit power `pB`. -/
@[simp]
theorem slotRateLB_with_pB {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (pB : Fin sys.N → ℝ) (r : Fin R) (n : Fin sys.N) :
    slotRateLB sys {s with pB := pB} r n =
      losProb sys.a sys.b (s.thetaBU r n) *
        losRate sys (pB n) (dist3D (s.zB n) (s.qB n) (sys.wU r)) := by
  simp only [slotRateLB_def]

/-- `avgRateLB` with updated transmit power `pB`. -/
theorem avgRateLB_with_pB {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (pB : Fin sys.N → ℝ) :
    avgRateLB sys {s with pB := pB} =
      (∑ n : Fin sys.N, ∑ r : Fin R, s.alpha r n *
        (losProb sys.a sys.b (s.thetaBU r n) *
          losRate sys (pB n) (dist3D (s.zB n) (s.qB n) (sys.wU r)))) / sys.N := by
  simp only [avgRateLB_def, sumSlotRateLB_def, slotRateLB_with_pB]

/-- `interferenceAtPU` factored linearly in the slot transmit power `pB n`. -/
theorem interferenceAtPU_with_pB {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (pB : Fin sys.N → ℝ) (n : Fin sys.N) :
    interferenceAtPU sys {s with pB := pB} n =
      pB n * (losProb sys.a sys.b (s.thetaBD n) *
          (sys.gamma / dist3D (s.zB n) (s.qB n) sys.wD ^ sys.alphaL) +
        nlosProb sys.a sys.b (s.thetaBD n) *
          (sys.gamma * sys.mu / dist3D (s.zB n) (s.qB n) sys.wD ^ sys.alphaN)) := by
  simp only [interferenceAtPU_def]
  ring

/-- Linearity of `interferenceAtPU` under affine combinations of transmit power vectors. -/
theorem interferenceAtPU_with_pB_smul_add {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (p₁ p₂ : Fin sys.N → ℝ) (a b : ℝ) (n : Fin sys.N) :
    interferenceAtPU sys {s with pB := a • p₁ + b • p₂} n =
      a * interferenceAtPU sys {s with pB := p₁} n +
        b * interferenceAtPU sys {s with pB := p₂} n := by
  simp only [interferenceAtPU_with_pB, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

/-- Replacing `alpha` preserves horizontal trajectory avoidance of ground nodes. -/
theorem TrajAvoidsUsers.with_alpha {R : ℕ} {sys : SystemParams R} {s : CRNState sys.N R}
    (htraj : TrajAvoidsUsers sys s.qB) (alpha : Fin R → Fin sys.N → ℝ) :
    TrajAvoidsUsers sys {s with alpha := alpha}.qB :=
  htraj

/-- Replacing `pB` preserves horizontal trajectory avoidance of ground nodes. -/
theorem TrajAvoidsUsers.with_pB {R : ℕ} {sys : SystemParams R} {s : CRNState sys.N R}
    (htraj : TrajAvoidsUsers sys s.qB) (pB : Fin sys.N → ℝ) :
    TrajAvoidsUsers sys {s with pB := pB}.qB :=
  htraj

/-! ### 2. Subproblem 1 (`P_{1.1}`): User Scheduling Optimization -/

/-- Feasibility predicate for user scheduling subproblem `P_{1.1}` (`double.tex:520-524`),
relaxing `(7b)` to `0 ≤ α_r[n] ≤ 1` with given `(P, H, Q, Θ)`. -/
def IsFeasibleP11 {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (alpha : Fin R → Fin sys.N → ℝ) (eta : ℝ) : Prop :=
  eta ≤ (∑ n : Fin sys.N, ∑ r : Fin R, alpha r n * slotRateLB sys s r n) / sys.N ∧
    (∀ r n, 0 ≤ alpha r n ∧ alpha r n ≤ 1) ∧
    (∀ n, ∑ r : Fin R, alpha r n ≤ 1)

/-- Definitional equivalence for `IsFeasibleP11`. -/
theorem IsFeasibleP11_def {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (alpha : Fin R → Fin sys.N → ℝ) (eta : ℝ) :
    IsFeasibleP11 sys s alpha eta ↔
      eta ≤ (∑ n : Fin sys.N, ∑ r : Fin R, alpha r n * slotRateLB sys s r n) / sys.N ∧
        (∀ r n, 0 ≤ alpha r n ∧ alpha r n ≤ 1) ∧
        (∀ n, ∑ r : Fin R, alpha r n ≤ 1) := by rfl

/-- Rate lower bound `η ≤ avgRateLB` extracted from `IsFeasibleP11`. -/
theorem IsFeasibleP11.eta_le_avgRateLB {R : ℕ} {sys : SystemParams R} {s : CRNState sys.N R}
    {alpha : Fin R → Fin sys.N → ℝ} {eta : ℝ} (h : IsFeasibleP11 sys s alpha eta) :
    eta ≤ avgRateLB sys {s with alpha := alpha} := by
  rw [avgRateLB_with_alpha]
  exact h.1

/-- Nonnegativity of scheduling variables extracted from `IsFeasibleP11`. -/
theorem IsFeasibleP11.alpha_nonneg {R : ℕ} {sys : SystemParams R} {s : CRNState sys.N R}
    {alpha : Fin R → Fin sys.N → ℝ} {eta : ℝ} (h : IsFeasibleP11 sys s alpha eta)
    (r : Fin R) (n : Fin sys.N) : 0 ≤ alpha r n :=
  (h.2.1 r n).1

/-- Upper bound `α_r[n] ≤ 1` extracted from `IsFeasibleP11`. -/
theorem IsFeasibleP11.alpha_le_one {R : ℕ} {sys : SystemParams R} {s : CRNState sys.N R}
    {alpha : Fin R → Fin sys.N → ℝ} {eta : ℝ} (h : IsFeasibleP11 sys s alpha eta)
    (r : Fin R) (n : Fin sys.N) : alpha r n ≤ 1 :=
  (h.2.1 r n).2

/-- Per-slot scheduling sum bound extracted from `IsFeasibleP11`. -/
theorem IsFeasibleP11.alpha_sum_le {R : ℕ} {sys : SystemParams R} {s : CRNState sys.N R}
    {alpha : Fin R → Fin sys.N → ℝ} {eta : ℝ} (h : IsFeasibleP11 sys s alpha eta)
    (n : Fin sys.N) : ∑ r : Fin R, alpha r n ≤ 1 :=
  h.2.2 n

/-- Feasible set `{(α, η) | IsFeasibleP11 sys s α η}` of Subproblem `P_{1.1}`. -/
def feasibleSetP11 {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R) :
    Set ((Fin R → Fin sys.N → ℝ) × ℝ) :=
  {p | IsFeasibleP11 sys s p.1 p.2}

/-- Definitional characterization of `feasibleSetP11`. -/
theorem feasibleSetP11_def {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R) :
    feasibleSetP11 sys s = {p | IsFeasibleP11 sys s p.1 p.2} := by rfl

/-- Membership characterization for `feasibleSetP11`. -/
@[simp]
theorem mem_feasibleSetP11 {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (p : (Fin R → Fin sys.N → ℝ) × ℝ) :
    p ∈ feasibleSetP11 sys s ↔ IsFeasibleP11 sys s p.1 p.2 := by rfl

/-- Convexity of the feasible region of the linear program `P_{1.1}` in `(α, η)`. -/
theorem convex_feasibleSetP11 {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R) :
    Convex ℝ (feasibleSetP11 sys s) := by
  rintro ⟨alpha₁, eta₁⟩ h₁ ⟨alpha₂, eta₂⟩ h₂ a b ha hb hab
  rw [mem_feasibleSetP11, IsFeasibleP11_def] at h₁ h₂ ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h₁ h₂ ⊢
  refine ⟨?_, fun r n ↦ ?_, fun n ↦ ?_⟩
  · have hlin :
        (∑ n : Fin sys.N, ∑ r : Fin R,
            (a * alpha₁ r n + b * alpha₂ r n) * slotRateLB sys s r n) / sys.N =
          a * ((∑ n : Fin sys.N, ∑ r : Fin R, alpha₁ r n * slotRateLB sys s r n) / sys.N) +
            b * ((∑ n : Fin sys.N, ∑ r : Fin R, alpha₂ r n * slotRateLB sys s r n) / sys.N) := by
      simp only [add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum, add_div,
        mul_div_assoc]
    rw [hlin]
    exact add_le_add (mul_le_mul_of_nonneg_left h₁.1 ha) (mul_le_mul_of_nonneg_left h₂.1 hb)
  · exact ⟨add_nonneg (mul_nonneg ha (h₁.2.1 r n).1) (mul_nonneg hb (h₂.2.1 r n).1),
      by nlinarith [(h₁.2.1 r n).2, (h₂.2.1 r n).2]⟩
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    nlinarith [h₁.2.2 n, h₂.2.2 n]

/-- Any `P₀`-feasible state yields a `P_{1.1}`-feasible pair `(s.alpha, avgRateLB sys s)`. -/
theorem IsFeasibleP0.to_P11 {R : ℕ} {sys : SystemParams R} {s : CRNState sys.N R}
    (h : IsFeasibleP0 sys s) :
    IsFeasibleP11 sys s s.alpha (avgRateLB sys s) := by
  refine ⟨?_, fun r n ↦ ⟨h.alpha_nonneg r n, h.alpha_le_one r n⟩, h.alpha_sum_le⟩
  rw [avgRateLB_def]
  simp only [sumSlotRateLB_def, le_refl]

private noncomputable def bestUserInSlot {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (hR : 0 < R) (n : Fin sys.N) : Fin R :=
  Classical.choose
    (Finset.exists_max_image (Finset.univ : Finset (Fin R))
      (fun r ↦ slotRateLB sys s r n) ⟨⟨0, hR⟩, Finset.mem_univ _⟩)

private theorem bestUserInSlot_le {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (hR : 0 < R) (n : Fin sys.N) (r : Fin R) :
    slotRateLB sys s r n ≤ slotRateLB sys s (bestUserInSlot sys s hR n) n :=
  (Classical.choose_spec
    (Finset.exists_max_image (Finset.univ : Finset (Fin R))
      (fun r ↦ slotRateLB sys s r n) ⟨⟨0, hR⟩, Finset.mem_univ _⟩)).2
    r (Finset.mem_univ r)

/-- Explicit per-slot binary scheduling rule for `P_{1.1}`: when `0 < R` and the best slot rate
`slotRateLB sys s r₀ n` is nonnegative, schedule user `r₀`; otherwise schedule no user (`0`). -/
noncomputable def bestBinarySchedule {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R) :
    Fin R → Fin sys.N → ℝ :=
  fun r n ↦
    if hR : 0 < R then
      let r0 := bestUserInSlot sys s hR n
      if 0 ≤ slotRateLB sys s r0 n ∧ r = r0 then 1 else 0
    else 0

/-- `bestBinarySchedule` takes binary values in `{0, 1}`. -/
theorem bestBinarySchedule_binary {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (r : Fin R) (n : Fin sys.N) :
    bestBinarySchedule sys s r n = 0 ∨ bestBinarySchedule sys s r n = 1 := by
  dsimp [bestBinarySchedule]
  by_cases hR : 0 < R
  · rw [dite_eq_left hR]
    by_cases h :
        0 ≤ slotRateLB sys s (bestUserInSlot sys s hR n) n ∧ r = bestUserInSlot sys s hR n
    · exact Or.inr (ite_eq_left h)
    · exact Or.inl (ite_eq_right h)
  · exact Or.inl (dite_eq_right hR)

/-- `bestBinarySchedule` is nonnegative. -/
theorem bestBinarySchedule_nonneg {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (r : Fin R) (n : Fin sys.N) : 0 ≤ bestBinarySchedule sys s r n := by
  rcases bestBinarySchedule_binary sys s r n with h | h <;> simp [h]

/-- `bestBinarySchedule` is bounded above by `1`. -/
theorem bestBinarySchedule_le_one {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (r : Fin R) (n : Fin sys.N) : bestBinarySchedule sys s r n ≤ 1 := by
  rcases bestBinarySchedule_binary sys s r n with h | h <;> simp [h]

/-- `bestBinarySchedule` schedules at most one user in each time slot. -/
theorem bestBinarySchedule_sum_le {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (n : Fin sys.N) : ∑ r : Fin R, bestBinarySchedule sys s r n ≤ 1 := by
  by_cases hR : 0 < R
  · set r0 := bestUserInSlot sys s hR n
    by_cases hpos : 0 ≤ slotRateLB sys s r0 n
    · have hsum : ∑ r : Fin R, bestBinarySchedule sys s r n =
          ∑ r : Fin R, if r = r0 then (1 : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        simp [bestBinarySchedule, hR, r0, hpos]
      rw [hsum]
      simp
    · have hzero : ∀ r : Fin R, bestBinarySchedule sys s r n = 0 := by
        intro r
        simp [bestBinarySchedule, hR, r0, hpos]
      simp [hzero]
  · have hzero : ∀ r : Fin R, bestBinarySchedule sys s r n = 0 := by
      intro r
      simp [bestBinarySchedule, hR]
    simp [hzero]

private theorem bestBinarySchedule_slot_nonneg {R : ℕ} (sys : SystemParams R)
    (s : CRNState sys.N R) (n : Fin sys.N) :
    0 ≤ ∑ r : Fin R, bestBinarySchedule sys s r n * slotRateLB sys s r n := by
  by_cases hR : 0 < R
  · set r0 := bestUserInSlot sys s hR n
    by_cases hpos : 0 ≤ slotRateLB sys s r0 n
    · have hsum : ∑ r : Fin R, bestBinarySchedule sys s r n * slotRateLB sys s r n =
          ∑ r : Fin R, if r = r0 then slotRateLB sys s r n else 0 := by
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        by_cases hr : r = r0 <;> simp [bestBinarySchedule, hR, r0, hpos, hr]
      rw [hsum]
      simpa using hpos
    · have hzero : ∀ r : Fin R, bestBinarySchedule sys s r n * slotRateLB sys s r n = 0 := by
        intro r
        simp [bestBinarySchedule, hR, r0, hpos]
      simp [hzero]
  · have hzero : ∀ r : Fin R, bestBinarySchedule sys s r n * slotRateLB sys s r n = 0 := by
      intro r
      simp [bestBinarySchedule, hR]
    simp [hzero]

private theorem bestBinarySchedule_slot_ge {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (n : Fin sys.N) (r : Fin R) :
    slotRateLB sys s r n ≤ ∑ i : Fin R, bestBinarySchedule sys s i n * slotRateLB sys s i n := by
  have hR : 0 < R := r.pos
  set r0 := bestUserInSlot sys s hR n
  have hle : slotRateLB sys s r n ≤ slotRateLB sys s r0 n := bestUserInSlot_le sys s hR n r
  by_cases hpos : 0 ≤ slotRateLB sys s r0 n
  · have hsum : ∑ i : Fin R, bestBinarySchedule sys s i n * slotRateLB sys s i n =
        ∑ i : Fin R, if i = r0 then slotRateLB sys s i n else 0 := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i = r0 <;> simp [bestBinarySchedule, hR, r0, hpos, hi]
    rw [hsum]
    simpa using hle
  · have hlt : slotRateLB sys s r0 n < 0 := lt_of_not_ge hpos
    have hzero : ∀ i : Fin R, bestBinarySchedule sys s i n * slotRateLB sys s i n = 0 := by
      intro i
      simp [bestBinarySchedule, hR, r0, hpos]
    simp [hzero]
    linarith

/-- `bestBinarySchedule` is feasible for `P_{1.1}` with rate `avgRateLB`. -/
theorem bestBinarySchedule_feasibleP11 {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R) :
    IsFeasibleP11 sys s (bestBinarySchedule sys s)
      (avgRateLB sys {s with alpha := bestBinarySchedule sys s}) := by
  refine ⟨?_, fun r n ↦ ⟨bestBinarySchedule_nonneg sys s r n,
    bestBinarySchedule_le_one sys s r n⟩, bestBinarySchedule_sum_le sys s⟩
  rw [avgRateLB_with_alpha]

/-- `bestBinarySchedule` achieves the global maximum of `P_{1.1}` over all relaxed schedules. -/
theorem bestBinarySchedule_optimal_P11 {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    {alpha : Fin R → Fin sys.N → ℝ} {eta : ℝ} (h : IsFeasibleP11 sys s alpha eta) :
    eta ≤ avgRateLB sys {s with alpha := bestBinarySchedule sys s} := by
  rw [avgRateLB_with_alpha]
  refine le_trans h.1 (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
  refine Finset.sum_le_sum fun n _ ↦ ?_
  set M := ∑ i : Fin R, bestBinarySchedule sys s i n * slotRateLB sys s i n
  have hM_nonneg : 0 ≤ M := bestBinarySchedule_slot_nonneg sys s n
  calc ∑ r : Fin R, alpha r n * slotRateLB sys s r n
      ≤ ∑ r : Fin R, alpha r n * M :=
        Finset.sum_le_sum fun r _ ↦
          mul_le_mul_of_nonneg_left (bestBinarySchedule_slot_ge sys s n r) (h.alpha_nonneg r n)
    _ = (∑ r : Fin R, alpha r n) * M := by rw [← Finset.sum_mul]
    _ ≤ 1 * M := mul_le_mul_of_nonneg_right (h.alpha_sum_le n) hM_nonneg
    _ = M := one_mul M

/-- Step-`(27)` feasibility preservation: replacing `s.alpha` by any binary
schedule `alpha'` satisfying `(7a)` and `(7b)` preserves `IsFeasibleP0`. -/
theorem IsFeasibleP0.with_alpha_feasible {R : ℕ} {sys : SystemParams R}
    {s : CRNState sys.N R} (h : IsFeasibleP0 sys s)
    {alpha' : Fin R → Fin sys.N → ℝ}
    (hsum : ∀ n, ∑ r : Fin R, alpha' r n ≤ 1)
    (hbin : ∀ r n, alpha' r n = 0 ∨ alpha' r n = 1) :
    IsFeasibleP0 sys {s with alpha := alpha'} :=
  { pB_nonneg := h.pB_nonneg
    pB_le_max := h.pB_le_max
    pB_avg_le := h.pB_avg_le
    horPower_avg_le := h.horPower_avg_le
    verPower_avg_le := h.verPower_avg_le
    qB_periodic := h.qB_periodic
    qB_step := h.qB_step
    vXY_norm_le := h.vXY_norm_le
    vXY_accel_le := h.vXY_accel_le
    zB_periodic := h.zB_periodic
    zB_step := h.zB_step
    vZ_abs_le := h.vZ_abs_le
    zB_ge_hMin := h.zB_ge_hMin
    zB_le_hMax := h.zB_le_hMax
    thetaBU_eq := h.thetaBU_eq
    thetaBD_eq := h.thetaBD_eq
    alpha_sum_le := hsum
    alpha_binary := hbin
    interference_le := fun n ↦ by simpa using h.interference_le n }

/-- Replacing `s.alpha` by any binary `P_{1.1}`-feasible schedule `alpha'` preserves
`IsFeasibleP0` and guarantees `η ≤ avgRateLB`. -/
theorem IsFeasibleP0.of_P11_binary {R : ℕ} {sys : SystemParams R} {s : CRNState sys.N R}
    (h0 : IsFeasibleP0 sys s) {alpha' : Fin R → Fin sys.N → ℝ} {eta : ℝ}
    (h11 : IsFeasibleP11 sys s alpha' eta)
    (hbin : ∀ r n, alpha' r n = 0 ∨ alpha' r n = 1) :
    IsFeasibleP0 sys {s with alpha := alpha'} ∧ eta ≤ avgRateLB sys {s with alpha := alpha'} :=
  ⟨h0.with_alpha_feasible h11.alpha_sum_le hbin, h11.eta_le_avgRateLB⟩

/-- Replacing `s.alpha` by `bestBinarySchedule sys s` preserves `IsFeasibleP0`. -/
theorem bestBinarySchedule_feasibleP0 {R : ℕ} {sys : SystemParams R} {s : CRNState sys.N R}
    (h : IsFeasibleP0 sys s) :
    IsFeasibleP0 sys {s with alpha := bestBinarySchedule sys s} :=
  h.with_alpha_feasible (bestBinarySchedule_sum_le sys s) (bestBinarySchedule_binary sys s)

/-- Step-`(27)` objective monotonicity for `bestBinarySchedule`. -/
theorem bestBinarySchedule_rate_ge {R : ℕ} {sys : SystemParams R} {s : CRNState sys.N R}
    (h : IsFeasibleP0 sys s) :
    avgRateLB sys s ≤ avgRateLB sys {s with alpha := bestBinarySchedule sys s} :=
  bestBinarySchedule_optimal_P11 sys s h.to_P11

/-! ### 3. Subproblem 2 (`P_{2.1}`): Transmit Power Optimization -/

/-- Feasibility predicate for transmit power subproblem `P_{2.1}` (`double.tex:534-537`),
optimizing `(P, η)` for fixed `(A, Q, H, Θ)`. -/
def IsFeasibleP21 {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (pB : Fin sys.N → ℝ) (eta : ℝ) : Prop :=
  eta ≤ (∑ n : Fin sys.N, ∑ r : Fin R, s.alpha r n *
      (losProb sys.a sys.b (s.thetaBU r n) *
        losRate sys (pB n) (dist3D (s.zB n) (s.qB n) (sys.wU r)))) / sys.N ∧
    (∀ n, interferenceAtPU sys {s with pB := pB} n ≤ sys.gammaThresh) ∧
    (∀ n, 0 ≤ pB n ∧ pB n ≤ sys.pBMax) ∧
    (∑ n : Fin sys.N, pB n) / sys.N ≤ sys.pBAve

/-- Definitional equivalence for `IsFeasibleP21`. -/
theorem IsFeasibleP21_def {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (pB : Fin sys.N → ℝ) (eta : ℝ) :
    IsFeasibleP21 sys s pB eta ↔
      eta ≤ (∑ n : Fin sys.N, ∑ r : Fin R, s.alpha r n *
          (losProb sys.a sys.b (s.thetaBU r n) *
            losRate sys (pB n) (dist3D (s.zB n) (s.qB n) (sys.wU r)))) / sys.N ∧
        (∀ n, interferenceAtPU sys {s with pB := pB} n ≤ sys.gammaThresh) ∧
        (∀ n, 0 ≤ pB n ∧ pB n ≤ sys.pBMax) ∧
        (∑ n : Fin sys.N, pB n) / sys.N ≤ sys.pBAve := by
  rfl

/-- Rate lower bound `η ≤ avgRateLB` extracted from `IsFeasibleP21`. -/
theorem IsFeasibleP21.rate_le_avgRateLB {R : ℕ} {sys : SystemParams R} {s : CRNState sys.N R}
    {pB : Fin sys.N → ℝ} {eta : ℝ} (h : IsFeasibleP21 sys s pB eta) :
    eta ≤ avgRateLB sys {s with pB := pB} := by
  rw [avgRateLB_with_pB]
  exact h.1

/-- Primary user interference constraint extracted from `IsFeasibleP21`. -/
theorem IsFeasibleP21.interference_le {R : ℕ} {sys : SystemParams R} {s : CRNState sys.N R}
    {pB : Fin sys.N → ℝ} {eta : ℝ} (h : IsFeasibleP21 sys s pB eta)
    (n : Fin sys.N) : interferenceAtPU sys {s with pB := pB} n ≤ sys.gammaThresh :=
  h.2.1 n

/-- Nonnegativity of slot transmit power extracted from `IsFeasibleP21`. -/
theorem IsFeasibleP21.pB_nonneg {R : ℕ} {sys : SystemParams R} {s : CRNState sys.N R}
    {pB : Fin sys.N → ℝ} {eta : ℝ} (h : IsFeasibleP21 sys s pB eta)
    (n : Fin sys.N) : 0 ≤ pB n :=
  (h.2.2.1 n).1

/-- Peak transmit power bound extracted from `IsFeasibleP21`. -/
theorem IsFeasibleP21.pB_le_max {R : ℕ} {sys : SystemParams R} {s : CRNState sys.N R}
    {pB : Fin sys.N → ℝ} {eta : ℝ} (h : IsFeasibleP21 sys s pB eta)
    (n : Fin sys.N) : pB n ≤ sys.pBMax :=
  (h.2.2.1 n).2

/-- Average transmit power bound extracted from `IsFeasibleP21`. -/
theorem IsFeasibleP21.pB_avg_le {R : ℕ} {sys : SystemParams R} {s : CRNState sys.N R}
    {pB : Fin sys.N → ℝ} {eta : ℝ} (h : IsFeasibleP21 sys s pB eta) :
    (∑ n : Fin sys.N, pB n) / sys.N ≤ sys.pBAve :=
  h.2.2.2

/-- Feasible set `{(P, η) | IsFeasibleP21 sys s P η}` of Subproblem `P_{2.1}`. -/
def feasibleSetP21 {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R) :
    Set ((Fin sys.N → ℝ) × ℝ) :=
  {p | IsFeasibleP21 sys s p.1 p.2}

/-- Definitional characterization of `feasibleSetP21`. -/
theorem feasibleSetP21_def {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R) :
    feasibleSetP21 sys s = {p | IsFeasibleP21 sys s p.1 p.2} := by rfl

/-- Membership characterization for `feasibleSetP21`. -/
@[simp]
theorem mem_feasibleSetP21 {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (p : (Fin sys.N → ℝ) × ℝ) :
    p ∈ feasibleSetP21 sys s ↔ IsFeasibleP21 sys s p.1 p.2 := by rfl

/-- Concavity of `p ↦ losRate sys p d` on `[0, ∞)` whenever `0 ≤ sys.gamma` and `0 ≤ d`. -/
theorem concaveOn_losRate {R : ℕ} (sys : SystemParams R) (d : ℝ)
    (hg : 0 ≤ sys.gamma) (hd : 0 ≤ d) :
    ConcaveOn ℝ (Set.Ici 0) (fun p ↦ losRate sys p d) := by
  have hc : 0 ≤ sys.gamma / d ^ sys.alphaL :=
    div_nonneg hg (Real.rpow_nonneg hd _)
  have hlog2 : 0 ≤ (Real.log 2)⁻¹ :=
    inv_nonneg.mpr (Real.log_pos (by norm_num)).le
  refine ⟨convex_Ici 0, fun x hx y hy a b ha hb hab ↦ ?_⟩
  have hx' : 0 ≤ x := hx
  have hy' : 0 ≤ y := hy
  have hxp : 0 < 1 + x * (sys.gamma / d ^ sys.alphaL) := by
    have : 0 ≤ x * (sys.gamma / d ^ sys.alphaL) := mul_nonneg hx' hc
    linarith
  have hyp : 0 < 1 + y * (sys.gamma / d ^ sys.alphaL) := by
    have : 0 ≤ y * (sys.gamma / d ^ sys.alphaL) := mul_nonneg hy' hc
    linarith
  have hlog := strictConcaveOn_log_Ioi.concaveOn.2 hxp hyp ha hb hab
  have hcomb : a • (1 + x * (sys.gamma / d ^ sys.alphaL)) +
      b • (1 + y * (sys.gamma / d ^ sys.alphaL)) =
      1 + (a • x + b • y) * (sys.gamma / d ^ sys.alphaL) := by
    simp only [smul_eq_mul]
    calc a * (1 + x * (sys.gamma / d ^ sys.alphaL)) +
          b * (1 + y * (sys.gamma / d ^ sys.alphaL))
        = (a + b) + (a * x + b * y) * (sys.gamma / d ^ sys.alphaL) := by ring
      _ = 1 + (a * x + b * y) * (sys.gamma / d ^ sys.alphaL) := by rw [hab]
  rw [hcomb] at hlog
  have hmul := mul_le_mul_of_nonneg_left hlog hlog2
  simp only [smul_eq_mul] at hmul ⊢
  calc a * losRate sys x d + b * losRate sys y d
      = (Real.log 2)⁻¹ * (a * Real.log (1 + x * (sys.gamma / d ^ sys.alphaL)) +
          b * Real.log (1 + y * (sys.gamma / d ^ sys.alphaL))) := by
        simp only [losRate_def, ← Real.log_div_log, mul_div_assoc]
        ring
    _ ≤ (Real.log 2)⁻¹ * Real.log (1 + (a * x + b * y) * (sys.gamma / d ^ sys.alphaL)) := hmul
    _ = losRate sys (a * x + b * y) d := by
        simp only [losRate_def, ← Real.log_div_log, mul_div_assoc]
        ring

/-- Concavity of `pB ↦ avgRateLB sys {s with pB := pB}` on nonnegative power vectors. -/
theorem concaveOn_avgRateLB_pB {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (hphys : sys.Physical) (halpha : ∀ r n, 0 ≤ s.alpha r n) :
    ConcaveOn ℝ {pB : Fin sys.N → ℝ | ∀ n, 0 ≤ pB n}
      (fun pB ↦ avgRateLB sys {s with pB := pB}) := by
  refine ⟨?_, ?_⟩
  · intro p₁ hp₁ p₂ hp₂ a b ha hb _ n
    exact add_nonneg (mul_nonneg ha (hp₁ n)) (mul_nonneg hb (hp₂ n))
  · intro p₁ hp₁ p₂ hp₂ a b ha hb hab
    simp only [avgRateLB_with_pB, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [mul_div_assoc', mul_div_assoc', ← add_div]
    refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
    have hc : 0 ≤ s.alpha r n * losProb sys.a sys.b (s.thetaBU r n) :=
      mul_nonneg (halpha r n) (losProb_pos hphys.a_pos.le).le
    have hconc := (concaveOn_losRate sys (dist3D (s.zB n) (s.qB n) (sys.wU r))
      hphys.gamma_nonneg (dist3D_nonneg _ _ _)).2 (hp₁ n) (hp₂ n) ha hb hab
    simp only [smul_eq_mul] at hconc
    calc a * (s.alpha r n * (losProb sys.a sys.b (s.thetaBU r n) *
            losRate sys (p₁ n) (dist3D (s.zB n) (s.qB n) (sys.wU r)))) +
          b * (s.alpha r n * (losProb sys.a sys.b (s.thetaBU r n) *
            losRate sys (p₂ n) (dist3D (s.zB n) (s.qB n) (sys.wU r))))
        = (s.alpha r n * losProb sys.a sys.b (s.thetaBU r n)) *
            (a * losRate sys (p₁ n) (dist3D (s.zB n) (s.qB n) (sys.wU r)) +
              b * losRate sys (p₂ n) (dist3D (s.zB n) (s.qB n) (sys.wU r))) := by ring
      _ ≤ (s.alpha r n * losProb sys.a sys.b (s.thetaBU r n)) *
            losRate sys (a * p₁ n + b * p₂ n) (dist3D (s.zB n) (s.qB n) (sys.wU r)) :=
          mul_le_mul_of_nonneg_left hconc hc
      _ = s.alpha r n * (losProb sys.a sys.b (s.thetaBU r n) *
            losRate sys (a * p₁ n + b * p₂ n) (dist3D (s.zB n) (s.qB n) (sys.wU r))) := by ring

private theorem convex_combo_le {x y c a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hx : x ≤ c) (hy : y ≤ c) : a * x + b * y ≤ c := by
  calc a * x + b * y ≤ a * c + b * c :=
        add_le_add (mul_le_mul_of_nonneg_left hx ha) (mul_le_mul_of_nonneg_left hy hb)
    _ = (a + b) * c := by ring
    _ = c := by rw [hab, one_mul]

/-- Convexity of the feasible region of Subproblem `P_{2.1}` (`double.tex:538-540`). -/
theorem convex_feasibleSetP21 {R : ℕ} (sys : SystemParams R) (s : CRNState sys.N R)
    (hphys : sys.Physical) (halpha : ∀ r n, 0 ≤ s.alpha r n) :
    Convex ℝ (feasibleSetP21 sys s) := by
  rintro ⟨p₁, eta₁⟩ h₁ ⟨p₂, eta₂⟩ h₂ a b ha hb hab
  rw [mem_feasibleSetP21, IsFeasibleP21_def] at h₁ h₂ ⊢
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd] at h₁ h₂ ⊢
  refine ⟨?_, fun n ↦ ?_, fun n ↦ ?_, ?_⟩
  · have hconc := (concaveOn_avgRateLB_pB sys s hphys halpha).2
      (fun n ↦ (h₁.2.2.1 n).1) (fun n ↦ (h₂.2.2.1 n).1) ha hb hab
    dsimp only at hconc
    rw [avgRateLB_with_pB, avgRateLB_with_pB, avgRateLB_with_pB] at hconc
    have hcomb : a • eta₁ + b • eta₂ ≤
        a • ((∑ n : Fin sys.N, ∑ r : Fin R, s.alpha r n *
          (losProb sys.a sys.b (s.thetaBU r n) *
            losRate sys (p₁ n) (dist3D (s.zB n) (s.qB n) (sys.wU r)))) / sys.N) +
          b • ((∑ n : Fin sys.N, ∑ r : Fin R, s.alpha r n *
            (losProb sys.a sys.b (s.thetaBU r n) *
              losRate sys (p₂ n) (dist3D (s.zB n) (s.qB n) (sys.wU r)))) / sys.N) := by
      simp only [smul_eq_mul]
      exact add_le_add (mul_le_mul_of_nonneg_left h₁.1 ha) (mul_le_mul_of_nonneg_left h₂.1 hb)
    exact le_trans hcomb hconc
  · change interferenceAtPU sys {s with pB := a • p₁ + b • p₂} n ≤ sys.gammaThresh
    rw [interferenceAtPU_with_pB_smul_add]
    exact convex_combo_le ha hb hab (h₁.2.1 n) (h₂.2.1 n)
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    exact ⟨add_nonneg (mul_nonneg ha (h₁.2.2.1 n).1) (mul_nonneg hb (h₂.2.2.1 n).1),
      convex_combo_le ha hb hab (h₁.2.2.1 n).2 (h₂.2.2.1 n).2⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum,
      add_div, mul_div_assoc]
    exact convex_combo_le ha hb hab h₁.2.2.2 h₂.2.2.2

/-- Any `P₀`-feasible state yields a `P_{2.1}`-feasible pair `(s.pB, avgRateLB sys s)`. -/
theorem IsFeasibleP0.to_P21 {R : ℕ} {sys : SystemParams R} {s : CRNState sys.N R}
    (h : IsFeasibleP0 sys s) :
    IsFeasibleP21 sys s s.pB (avgRateLB sys s) := by
  refine ⟨?_, fun n ↦ ?_, fun n ↦ ⟨h.pB_nonneg n, h.pB_le_max n⟩, h.pB_avg_le⟩
  · rw [avgRateLB_def]
    simp only [sumSlotRateLB_def, slotRateLB_def, le_refl]
  · simpa only [interferenceAtPU_def] using h.interference_le n

/-- Step-`(28)` feasibility preservation: replacing `s.pB` by any
`P_{2.1}`-feasible power vector `pB` preserves `IsFeasibleP0`. -/
theorem IsFeasibleP21.to_IsFeasibleP0 {R : ℕ} {sys : SystemParams R} {s : CRNState sys.N R}
    {pB : Fin sys.N → ℝ} {eta : ℝ} (h21 : IsFeasibleP21 sys s pB eta) (h0 : IsFeasibleP0 sys s) :
    IsFeasibleP0 sys {s with pB := pB} :=
  { pB_nonneg := fun n ↦ (h21.2.2.1 n).1
    pB_le_max := fun n ↦ (h21.2.2.1 n).2
    pB_avg_le := h21.2.2.2
    horPower_avg_le := h0.horPower_avg_le
    verPower_avg_le := h0.verPower_avg_le
    qB_periodic := h0.qB_periodic
    qB_step := h0.qB_step
    vXY_norm_le := h0.vXY_norm_le
    vXY_accel_le := h0.vXY_accel_le
    zB_periodic := h0.zB_periodic
    zB_step := h0.zB_step
    vZ_abs_le := h0.vZ_abs_le
    zB_ge_hMin := h0.zB_ge_hMin
    zB_le_hMax := h0.zB_le_hMax
    thetaBU_eq := h0.thetaBU_eq
    thetaBD_eq := h0.thetaBD_eq
    alpha_sum_le := h0.alpha_sum_le
    alpha_binary := h0.alpha_binary
    interference_le := h21.2.1 }

/-- Combined `P₀` feasibility and `η ≤ avgRateLB` bound for a `P_{2.1}`-feasible power vector. -/
theorem IsFeasibleP21.to_IsFeasibleP0_with_rate {R : ℕ} {sys : SystemParams R}
    {s : CRNState sys.N R} {pB : Fin sys.N → ℝ} {eta : ℝ}
    (h21 : IsFeasibleP21 sys s pB eta) (h0 : IsFeasibleP0 sys s) :
    IsFeasibleP0 sys {s with pB := pB} ∧ eta ≤ avgRateLB sys {s with pB := pB} :=
  ⟨h21.to_IsFeasibleP0 h0, h21.rate_le_avgRateLB⟩

/-! ### 4. Concrete Table-II Witnesses for `P_{1.1}` and `P_{2.1}` -/

/-- Table II witness for Subproblem `P_{1.1}`: `bestBinarySchedule` is feasible for `P_{1.1}` and
`P₀`, preserves trajectory avoidance, and achieves strictly positive rate at least
`avgRateLB table1Params table1HoverState`. -/
theorem table1_P11_witness :
    let alphaBest := bestBinarySchedule table1Params table1HoverState
    IsFeasibleP11 table1Params table1HoverState table1HoverState.alpha
        (avgRateLB table1Params table1HoverState) ∧
      IsFeasibleP11 table1Params table1HoverState alphaBest
        (avgRateLB table1Params {table1HoverState with alpha := alphaBest}) ∧
      IsFeasibleP0 table1Params {table1HoverState with alpha := alphaBest} ∧
      TrajAvoidsUsers table1Params {table1HoverState with alpha := alphaBest}.qB ∧
      avgRateLB table1Params table1HoverState ≤
        avgRateLB table1Params {table1HoverState with alpha := alphaBest} ∧
      0 < avgRateLB table1Params {table1HoverState with alpha := alphaBest} := by
  have h11_orig := table1HoverState_feasible.to_P11
  have h11_best := bestBinarySchedule_feasibleP11 table1Params table1HoverState
  have hp0_best := bestBinarySchedule_feasibleP0 table1HoverState_feasible
  have htraj := table1HoverState_avoids_users.with_alpha
    (bestBinarySchedule table1Params table1HoverState)
  have hge := bestBinarySchedule_rate_ge table1HoverState_feasible
  have hpos := lt_of_lt_of_le table1HoverState_avgRateLB_pos hge
  exact ⟨h11_orig, h11_best, hp0_best, htraj, hge, hpos⟩

/-- Table II witness for Subproblem `P_{2.1}`: both `table1HoverState.pB` and `0` are feasible
for `P_{2.1}`, and by `convex_feasibleSetP21` their midpoint `(1 / 2) • table1HoverState.pB` is
feasible for `P_{2.1}` and `P₀`, avoids all users, and achieves strictly positive rate. -/
theorem table1_P21_witness :
    let pMid : Fin table1Params.N → ℝ := (1 / 2 : ℝ) • table1HoverState.pB
    let etaMid : ℝ := (1 / 2 : ℝ) * avgRateLB table1Params table1HoverState
    IsFeasibleP21 table1Params table1HoverState table1HoverState.pB
        (avgRateLB table1Params table1HoverState) ∧
      IsFeasibleP21 table1Params table1HoverState 0 0 ∧
      IsFeasibleP21 table1Params table1HoverState pMid etaMid ∧
      IsFeasibleP0 table1Params {table1HoverState with pB := pMid} ∧
      TrajAvoidsUsers table1Params {table1HoverState with pB := pMid}.qB ∧
      0 < avgRateLB table1Params {table1HoverState with pB := pMid} := by
  have h21_orig := table1HoverState_feasible.to_P21
  have h21_zero : IsFeasibleP21 table1Params table1HoverState 0 0 := by
    refine ⟨?_, fun n ↦ ?_, fun n ↦ ⟨le_rfl, table1Params_physical.pBMax_nonneg⟩, ?_⟩
    · simp [losRate_zero]
    · have hinterf : interferenceAtPU table1Params {table1HoverState with pB := 0} n = 0 :=
        interferenceAtPU_zero table1Params {table1HoverState with pB := 0} rfl
      rw [hinterf]
      exact table1Params_physical.gammaThresh_nonneg
    · simp [table1Params_physical.pBAve_nonneg]
  have hconv := convex_feasibleSetP21 table1Params table1HoverState table1Params_physical
    table1HoverState_feasible.alpha_nonneg
  have hmem_orig : (table1HoverState.pB, avgRateLB table1Params table1HoverState) ∈
      feasibleSetP21 table1Params table1HoverState := h21_orig
  have hmem_zero : ((0 : Fin table1Params.N → ℝ), (0 : ℝ)) ∈
      feasibleSetP21 table1Params table1HoverState := h21_zero
  have hmem_mid := hconv hmem_orig hmem_zero (a := (1 / 2 : ℝ)) (b := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) (by norm_num)
  have h21_mid : IsFeasibleP21 table1Params table1HoverState ((1 / 2 : ℝ) • table1HoverState.pB)
      ((1 / 2 : ℝ) * avgRateLB table1Params table1HoverState) := by
    simpa [mem_feasibleSetP21] using hmem_mid
  have hp0_mid := h21_mid.to_IsFeasibleP0 table1HoverState_feasible
  have htraj := table1HoverState_avoids_users.with_pB ((1 / 2 : ℝ) • table1HoverState.pB)
  have hrate_pos : 0 < avgRateLB table1Params
      {table1HoverState with pB := (1 / 2 : ℝ) • table1HoverState.pB} :=
    lt_of_lt_of_le (mul_pos (by norm_num) table1HoverState_avgRateLB_pos)
      h21_mid.rate_le_avgRateLB
  exact ⟨h21_orig, h21_zero, h21_mid, hp0_mid, htraj, hrate_pos⟩

attribute [nolint defsWithUnderscore] IsFeasibleP11 feasibleSetP11 bestBinarySchedule IsFeasibleP21
  feasibleSetP21

end Papers.arxiv_2406_01313
