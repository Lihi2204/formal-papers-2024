module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kleitos Papadopoulos, "A Novel exact
   algorithm for economic lot-sizing with piecewise linear production costs", arXiv:2403.16314,
   https://arxiv.org/abs/2403.16314. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2403_16314.Defs
public import Papers.arxiv_2403_16314.DynamicProgram

import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Monoid.Unbundled.WithTop
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Ou's Dominance Lemma (Lemma 2), Eq. (18), and Appendix B Decomposition

This module formalizes Section 5's dominance theory and Appendix B's boundary-case decomposition
from Kleitos Papadopoulos, *"A Novel exact algorithm for economic lot-sizing with piecewise
linear production costs"* (`arXiv:2403.16314`):

1. Suffix/prefix inventory functions `hatI` (`Î_t`), `tildeI` (`Ĩ_t`), `F_func` (`F_t`, Eq. (16)),
   `G_func` (`G_{t, ℓ}`, Eq. (17)), piece buckets `VSet` (`V_{u, t}^ℓ(n)`), and `varphiVec` /
   `varphiPos`.
2. **Lemma 2 (`ou_dominance`, `main.tex:419-421`)** and the exact Eq. (18) reduction
   (`varphiPos_eq_min_VSet`).
3. **Appendix B + Interior exact decomposition (`Psi_eq_min_cases`)**: proves `Ψ_u = min M_u
   (interiorMin u)` for every `u < T` under nonnegative demands, with the repaired index
   `Π_{v - u}` in Appendix B's third equation.
4. Compiling Formalization Note counterexamples for the literal `Π_{v - u - 1}` index in Appendix
   B (`main.tex:628`) and the omitted `ℓ = m + 1` piece in Eq. (18) (`main.tex:527`).

## Main definitions

* `Papers.arxiv_2403_16314.hatI`, `tildeI`, `F_func`, `G_func`, `VSet`, `varphiVec`,
  `varphiPos`: Section 5 functions (Eqs. (13)–(18)).
* `Papers.arxiv_2403_16314.caseB1`, `caseB2`, `caseB3`, `Mu`, `interiorMin`: Appendix B and
  interior DP cases used in Algorithm 1.

## Main results

* `Papers.arxiv_2403_16314.ou_dominance`: Lemma 2 (`main.tex:419-421`).
* `Papers.arxiv_2403_16314.varphiPos_eq_min_VSet`: Eq. (18) identity (`main.tex:526-532`).
* `Papers.arxiv_2403_16314.Psi_last`: base case `Ψ_{T-1} = P_{T-1}(d_{T-1})`.
* `Papers.arxiv_2403_16314.Psi_eq_min_cases`: exact decomposition for Algorithm 1.
* `Papers.arxiv_2403_16314.appendixB_eq3_counterexample`,
  `Papers.arxiv_2403_16314.eq18_omitted_top_piece_counterexample`: Formalization Note witnesses.
-/

public section

namespace Papers.arxiv_2403_16314

/-! ### Section 5 Functions and Ou's Dominance Lemma (Lemma 2, `main.tex:419-421`) -/

/-- Suffix inventory level `Î_t(N) = D(t + 1, t + 1 + ν(N)) - ω(N)` at the end of period `t`
(`main.tex:366`). -/
def hatI {T m : ℕ} (inst : ELSPCInstance T m) (t : ℕ) (N : ArrVec m) : ℝ :=
  cumDemand inst.demand (t + 1) (t + 1 + nu N) - omega inst.breakpoints N

/-- Formula lemma for `hatI`. -/
theorem hatI_eq {T m : ℕ} (inst : ELSPCInstance T m) (t : ℕ) (N : ArrVec m) :
    hatI inst t N = cumDemand inst.demand (t + 1) (t + 1 + nu N) - omega inst.breakpoints N := by
  rfl

/-- Prefix inventory level `Ĩ_t(n) = ω(n) - D(t - ν(n), t)` at the start of period `t`
(`main.tex:370`). -/
def tildeI {T m : ℕ} (inst : ELSPCInstance T m) (t : ℕ) (n : ArrVec m) : ℝ :=
  omega inst.breakpoints n - cumDemand inst.demand (t - nu n) t

/-- Formula lemma for `tildeI`. -/
theorem tildeI_eq {T m : ℕ} (inst : ELSPCInstance T m) (t : ℕ) (n : ArrVec m) :
    tildeI inst t n = omega inst.breakpoints n - cumDemand inst.demand (t - nu n) t := by
  rfl

/-- Border offset identity linking `tildeI` to the `VSet` borders (`main.tex:488-491`):
when `u = t - ν(n)` and `t < T`, `ω(n) - D(u, t + 1) = Ĩ_t(n) - d_t`. -/
theorem borderOffset_eq_tildeI_sub {T m : ℕ} (inst : ELSPCInstance T m) {t : ℕ} (ht : t < T)
    (n : ArrVec m) :
    omega inst.breakpoints n - cumDemand inst.demand (t - nu n) (t + 1) =
      tildeI inst t n - inst.demand ⟨t, ht⟩ := by
  rw [tildeI_eq, cumDemand_succ_right inst.demand (Nat.sub_le t (nu n)) ht]
  ring

/-- Combined suffix cost `F_t(N) = H_t(Î_t(N)) + f̂_{t+1, t+1+ν(N)}(N) + Ψ_{t+1+ν(N)}`
(Eq. (16), `main.tex:374`). -/
noncomputable def F_func {T m : ℕ} (inst : ELSPCInstance T m) (t : ℕ) (N : ArrVec m) :
    WithTop ℝ :=
  if ht : t < T then
    (inst.invCost ⟨t, ht⟩ (hatI inst t N) : WithTop ℝ) +
    fHat inst (t + 1) (t + 1 + nu N) N +
    Psi inst (t + 1 + nu N)
  else ⊤

/-- Evaluation of `F_func` for `t < T`. -/
theorem F_func_of_lt {T m : ℕ} (inst : ELSPCInstance T m) {t : ℕ} (ht : t < T) (N : ArrVec m) :
    F_func inst t N =
      (inst.invCost ⟨t, ht⟩ (hatI inst t N) : WithTop ℝ) +
      fHat inst (t + 1) (t + 1 + nu N) N +
      Psi inst (t + 1 + nu N) := by
  simp [F_func, ht]

/-- Piece-indexed objective `G_{t, ℓ}(N) = p_{t, ℓ} · Î_t(N) + F_t(N)`
(Eq. (17), `main.tex:379`). -/
noncomputable def G_func {T m : ℕ} (inst : ELSPLInstance T m) (t : ℕ) (ℓ : Fin (m + 1))
    (N : ArrVec m) : WithTop ℝ :=
  if ht : t < T then
    ((inst.unitCost ⟨t, ht⟩ ℓ * hatI inst.toELSPCInstance t N : ℝ) : WithTop ℝ) +
    F_func inst.toELSPCInstance t N
  else ⊤

/-- Evaluation of `G_func` for `t < T`. -/
theorem G_func_of_lt {T m : ℕ} (inst : ELSPLInstance T m) {t : ℕ} (ht : t < T)
    (ℓ : Fin (m + 1)) (N : ArrVec m) :
    G_func inst t ℓ N =
      ((inst.unitCost ⟨t, ht⟩ ℓ * hatI inst.toELSPCInstance t N : ℝ) : WithTop ℝ) +
      F_func inst.toELSPCInstance t N := by
  simp [G_func, ht]

/-- Piece bucket `V_{u, t}^ℓ(n)` of suffix vectors `N ∈ Π̂'_t` whose implied fractional production
`X_t = D(u, t + 1) - ω(n) + Î_t(N)` falls in piece `ℓ` (`main.tex:397-402`). -/
noncomputable def VSet {T m : ℕ} (inst : ELSPLInstance T m) (u t : ℕ) (ℓ : Fin (m + 1))
    (n : ArrVec m) : Finset (ArrVec m) := by
  classical
  exact (hatPiPrime T m t).filter fun N ↦
    inst.breakpoints.InPiece ℓ
      (cumDemand inst.demand u (t + 1) - omega inst.breakpoints n +
        hatI inst.toELSPCInstance t N)

/-- Membership characterization for `VSet`. -/
theorem mem_VSet {T m : ℕ} {inst : ELSPLInstance T m} {u t : ℕ} {ℓ : Fin (m + 1)}
    {n N : ArrVec m} :
    N ∈ VSet inst u t ℓ n ↔
      N ∈ hatPiPrime T m t ∧
        inst.breakpoints.InPiece ℓ
          (cumDemand inst.demand u (t + 1) - omega inst.breakpoints n +
            hatI inst.toELSPCInstance t N) := by
  classical
  simp [VSet]

/-- Equivalent border form of `VSet` (`main.tex:401-402`):
`N ∈ VSet u t ℓ n` iff `N ∈ Π̂'_t` and `B_ℓ + (ω(n) - D(u, t + 1)) < Î_t(N) ≤ B.upper ℓ + ...`. -/
theorem mem_VSet_border_iff {T m : ℕ} {inst : ELSPLInstance T m} {u t : ℕ} {ℓ : Fin (m + 1)}
    {n N : ArrVec m} :
    N ∈ VSet inst u t ℓ n ↔
      N ∈ hatPiPrime T m t ∧
        inst.breakpoints.val ℓ + (omega inst.breakpoints n - cumDemand inst.demand u (t + 1)) <
          hatI inst.toELSPCInstance t N ∧
        (hatI inst.toELSPCInstance t N : WithTop ℝ) ≤
          inst.breakpoints.upper ℓ +
            ((omega inst.breakpoints n - cumDemand inst.demand u (t + 1) : ℝ) : WithTop ℝ) := by
  rw [mem_VSet]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · intro h
    refine ⟨by linarith [h.val_lt], ?_⟩
    have h2 := h.le_upper
    cases hu : inst.breakpoints.upper ℓ with
    | top => simp
    | coe b =>
      rw [hu, WithTop.coe_le_coe] at h2
      rw [← WithTop.coe_add, WithTop.coe_le_coe]
      linarith
  · rintro ⟨h1, h2⟩
    refine ⟨by linarith, ?_⟩
    cases hu : inst.breakpoints.upper ℓ with
    | top => exact le_top
    | coe b =>
      rw [hu, ← WithTop.coe_add, WithTop.coe_le_coe] at h2
      rw [WithTop.coe_le_coe]
      linarith

/-- Exact algebraic decomposition of `φ_{u, t, t+1+ν(N)}(n; N) + Ψ_{t+1+ν(N)}` on `VSet u t ℓ n`.
-/
theorem phi_add_Psi_eq_add_G {T m : ℕ} (inst : ELSPLInstance T m) {u t : ℕ} (hut : u ≤ t)
    (ht : t < T) {ℓ : Fin (m + 1)} {n N : ArrVec m} (hN : N ∈ VSet inst u t ℓ n) :
    phi inst.toELSPCInstance u t (t + 1 + nu N) n N +
        Psi inst.toELSPCInstance (t + 1 + nu N) =
      fBar inst.toELSPCInstance u t n +
      ((inst.setupCost ⟨t, ht⟩ ℓ +
        inst.unitCost ⟨t, ht⟩ ℓ *
          (cumDemand inst.demand u (t + 1) - omega inst.breakpoints n) : ℝ) : WithTop ℝ) +
      G_func inst t ℓ N := by
  have hmem := (mem_VSet.mp hN).2
  have hXt_eq : cumDemand inst.demand u (t + 1 + nu N) - omega inst.breakpoints n -
      omega inst.breakpoints N =
      cumDemand inst.demand u (t + 1) - omega inst.breakpoints n +
        hatI inst.toELSPCInstance t N := by
    rw [hatI_eq,
      ← cumDemand_add inst.demand (show u ≤ t + 1 by omega) (Nat.le_add_right (t + 1) (nu N))]
    simp only [ELSPLInstance.toELSPCInstance_demand, ELSPLInstance.toELSPCInstance_breakpoints]
    ring
  rw [phi_of_lt _ ht, G_func_of_lt inst ht, F_func_of_lt _ ht]
  simp only [ELSPLInstance.toELSPCInstance_demand, ELSPLInstance.toELSPCInstance_breakpoints]
  rw [hXt_eq, inst.prodCostExt_eq_of_inPiece ⟨t, ht⟩ hmem]
  have hlin :
      ((inst.setupCost ⟨t, ht⟩ ℓ +
        inst.unitCost ⟨t, ht⟩ ℓ *
          (cumDemand inst.demand u (t + 1) - omega inst.breakpoints n +
            hatI inst.toELSPCInstance t N) : ℝ) : WithTop ℝ) =
      ((inst.setupCost ⟨t, ht⟩ ℓ +
        inst.unitCost ⟨t, ht⟩ ℓ *
          (cumDemand inst.demand u (t + 1) - omega inst.breakpoints n) : ℝ) : WithTop ℝ) +
      ((inst.unitCost ⟨t, ht⟩ ℓ * hatI inst.toELSPCInstance t N : ℝ) : WithTop ℝ) := by
    rw [← WithTop.coe_add]
    congr 1
    ring
  rw [hlin]
  have hhat_eq : cumDemand inst.demand (t + 1) (t + 1 + nu N) - omega inst.breakpoints N =
      hatI inst.toELSPCInstance t N := by
    simp [hatI_eq]
  rw [hhat_eq]
  ac_rfl

/-- **Lemma 2 ([ou], `main.tex:419-421`)**:
For any `N, N' ∈ V_{u, t}^ℓ(n)`, vector `N` dominates `N'` whenever `G_{t, ℓ}(N) ≤ G_{t, ℓ}(N')`.
-/
theorem ou_dominance {T m : ℕ} (inst : ELSPLInstance T m) {u t : ℕ} (hut : u ≤ t) (ht : t < T)
    {ℓ : Fin (m + 1)} {n N N' : ArrVec m}
    (hN : N ∈ VSet inst u t ℓ n) (hN' : N' ∈ VSet inst u t ℓ n)
    (hG : G_func inst t ℓ N ≤ G_func inst t ℓ N') :
    phi inst.toELSPCInstance u t (t + 1 + nu N) n N +
        Psi inst.toELSPCInstance (t + 1 + nu N) ≤
      phi inst.toELSPCInstance u t (t + 1 + nu N') n N' +
        Psi inst.toELSPCInstance (t + 1 + nu N') := by
  rw [phi_add_Psi_eq_add_G inst hut ht hN, phi_add_Psi_eq_add_G inst hut ht hN']
  exact add_le_add_right hG _

/-- Function `φ_{u, t}(n)` (Eq. (13), `main.tex:336`). -/
noncomputable def varphiVec {T m : ℕ} (inst : ELSPCInstance T m) (u t : ℕ) (n : ArrVec m) :
    WithTop ℝ :=
  (Finset.Ioc t T).inf fun v ↦
    (PiK m (v - (t + 1))).inf fun N ↦ phi inst u t v n N + Psi inst v

/-- Strict-positive-production variant of `φ_{u, t}(n)` over `N ∈ Π̂'_t` with `X_t > 0`, which
equals the Eq. (18) minimum over `ℓ ∈ Fin (m + 1)` and `N ∈ VSet u t ℓ n`. -/
noncomputable def varphiPos {T m : ℕ} (inst : ELSPLInstance T m) (u t : ℕ) (n : ArrVec m) :
    WithTop ℝ := by
  classical
  exact ((hatPiPrime T m t).filter fun N ↦
    0 < cumDemand inst.demand u (t + 1) - omega inst.breakpoints n +
      hatI inst.toELSPCInstance t N).inf fun N ↦
    phi inst.toELSPCInstance u t (t + 1 + nu N) n N + Psi inst.toELSPCInstance (t + 1 + nu N)

/-- **Equation (18) identity (`main.tex:526-532`)**:
For `u ≤ t < T`, `varphiPos u t n` equals the minimum over all `m + 1` pieces `ℓ` of the
`n`-dependent offset plus the minimum of `G_{t, ℓ}(N)` over `N ∈ VSet u t ℓ n`. -/
theorem varphiPos_eq_min_VSet {T m : ℕ} (inst : ELSPLInstance T m) {u t : ℕ} (hut : u ≤ t)
    (ht : t < T) (n : ArrVec m) :
    varphiPos inst u t n =
      (Finset.univ : Finset (Fin (m + 1))).inf fun ℓ ↦
        fBar inst.toELSPCInstance u t n +
        ((inst.setupCost ⟨t, ht⟩ ℓ +
          inst.unitCost ⟨t, ht⟩ ℓ *
            (cumDemand inst.demand u (t + 1) - omega inst.breakpoints n) : ℝ) : WithTop ℝ) +
        (VSet inst u t ℓ n).inf (G_func inst t ℓ) := by
  classical
  have hpart :
      ((hatPiPrime T m t).filter fun N ↦
        0 < cumDemand inst.demand u (t + 1) - omega inst.breakpoints n +
          hatI inst.toELSPCInstance t N) =
      (Finset.univ : Finset (Fin (m + 1))).biUnion fun ℓ ↦ VSet inst u t ℓ n := by
    ext N
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, mem_VSet]
    constructor
    · rintro ⟨hNhat, hpos⟩
      exact ⟨inst.breakpoints.pieceOf _, hNhat, inst.breakpoints.inPiece_pieceOf hpos⟩
    · rintro ⟨ℓ, hNhat, hin⟩
      exact ⟨hNhat, hin.pos⟩
  unfold varphiPos
  rw [hpart, Finset.inf_biUnion]
  refine Finset.inf_congr rfl fun ℓ _ ↦ ?_
  rw [withTop_add_inf]
  refine Finset.inf_congr rfl fun N hN ↦ ?_
  exact phi_add_Psi_eq_add_G inst hut ht hN

/-- `varphiPos u t n` is always `≥ varphiVec u t n`. -/
theorem varphiVec_le_varphiPos {T m : ℕ} (inst : ELSPLInstance T m) {u t : ℕ} (ht : t < T)
    (n : ArrVec m) :
    varphiVec inst.toELSPCInstance u t n ≤ varphiPos inst u t n := by
  classical
  unfold varphiPos
  refine Finset.le_inf fun N hN ↦ ?_
  have hNhat : N ∈ hatPiPrime T m t := (Finset.mem_filter.mp hN).1
  have hnu : nu N ≤ T - 1 - t := mem_hatPiPrime.mp hNhat
  have hv_mem : t + 1 + nu N ∈ Finset.Ioc t T := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
  have hN_Pi : N ∈ PiK m (t + 1 + nu N - (t + 1)) := by
    rw [mem_PiK]; omega
  exact (Finset.inf_le hv_mem).trans (Finset.inf_le hN_Pi)

/-! ### Appendix B Cases and Exact Decomposition of `Ψ_u` -/

/-- Appendix B, Eq. 1 (`main.tex:617`): no fractional period on `[u, T)`. -/
noncomputable def caseB1 {T m : ℕ} (inst : ELSPCInstance T m) (u : ℕ) : WithTop ℝ := by
  classical
  exact ((PiK m (T - u)).filter fun n ↦ omega inst.breakpoints n = cumDemand inst.demand u T).inf
    (fBar inst u T)

/-- Appendix B, Eq. 2 (`main.tex:623`): fractional period at the right endpoint `t = v - 1`. -/
noncomputable def caseB2 {T m : ℕ} (inst : ELSPCInstance T m) (u : ℕ) : WithTop ℝ := by
  classical
  exact (Finset.Ico u T).inf fun t ↦
    if ht : t < T then
      ((PiK m (t - u)).filter fun n ↦
        omega inst.breakpoints n < cumDemand inst.demand u (t + 1)).inf fun n ↦
          fBar inst u t n +
          inst.prodCostExt ⟨t, ht⟩ (cumDemand inst.demand u (t + 1) - omega inst.breakpoints n) +
          Psi inst (t + 1)
    else ⊤

/-- Appendix B, Eq. 3 (`main.tex:628`, **repaired** with `N ∈ Π_{v - (u + 1)}`):
fractional period at the left endpoint `t = u < v - 1`. -/
noncomputable def caseB3 {T m : ℕ} (inst : ELSPCInstance T m) (u : ℕ) : WithTop ℝ := by
  classical
  exact if hu : u < T then
    (Finset.Ioc (u + 1) T).inf fun v ↦
      ((PiK m (v - (u + 1))).filter fun N ↦
        omega inst.breakpoints N < cumDemand inst.demand u v).inf fun N ↦
          inst.prodCostExt ⟨u, hu⟩ (cumDemand inst.demand u v - omega inst.breakpoints N) +
          F_func inst u N
  else ⊤

/-- Combined boundary minimum `M_u` of the three Appendix B equations (Step 3.1 of Algorithm 1). -/
noncomputable def Mu {T m : ℕ} (inst : ELSPCInstance T m) (u : ℕ) : WithTop ℝ :=
  min (caseB1 inst u) (min (caseB2 inst u) (caseB3 inst u))

/-- Interior minimum over `u < t < T - 1` (computed by Step 3.2 of Algorithm 1). -/
noncomputable def interiorMin {T m : ℕ} (inst : ELSPLInstance T m) (u : ℕ) : WithTop ℝ := by
  classical
  exact (Finset.Ioo u (T - 1)).inf fun t ↦
    ((PiK m (t - u)).filter fun n ↦
      omega inst.breakpoints n < cumDemand inst.demand u T).inf fun n ↦
        varphiPos inst u t n

/-- Formula lemma for `caseB1`. -/
theorem caseB1_eq {T m : ℕ} (inst : ELSPCInstance T m) (u : ℕ) :
    caseB1 inst u =
      ((PiK m (T - u)).filter fun n ↦
        omega inst.breakpoints n = cumDemand inst.demand u T).inf (fBar inst u T) := by
  classical rfl

/-- Formula lemma for `caseB2`. -/
theorem caseB2_eq {T m : ℕ} (inst : ELSPCInstance T m) (u : ℕ) :
    caseB2 inst u =
      (Finset.Ico u T).inf fun t ↦
        if ht : t < T then
          ((PiK m (t - u)).filter fun n ↦
            omega inst.breakpoints n < cumDemand inst.demand u (t + 1)).inf fun n ↦
              fBar inst u t n +
              inst.prodCostExt ⟨t, ht⟩
                (cumDemand inst.demand u (t + 1) - omega inst.breakpoints n) +
              Psi inst (t + 1)
        else ⊤ := by
  classical rfl

/-- Formula lemma for `caseB3`. -/
theorem caseB3_eq {T m : ℕ} (inst : ELSPCInstance T m) (u : ℕ) :
    caseB3 inst u =
      if hu : u < T then
        (Finset.Ioc (u + 1) T).inf fun v ↦
          ((PiK m (v - (u + 1))).filter fun N ↦
            omega inst.breakpoints N < cumDemand inst.demand u v).inf fun N ↦
              inst.prodCostExt ⟨u, hu⟩ (cumDemand inst.demand u v - omega inst.breakpoints N) +
              F_func inst u N
      else ⊤ := by
  classical rfl

/-- Formula lemma for `Mu`. -/
theorem Mu_eq {T m : ℕ} (inst : ELSPCInstance T m) (u : ℕ) :
    Mu inst u = min (caseB1 inst u) (min (caseB2 inst u) (caseB3 inst u)) := by
  rfl

/-- Formula lemma for `interiorMin`. -/
theorem interiorMin_eq {T m : ℕ} (inst : ELSPLInstance T m) (u : ℕ) :
    interiorMin inst u =
      (Finset.Ioo u (T - 1)).inf fun t ↦
        ((PiK m (t - u)).filter fun n ↦
          omega inst.breakpoints n < cumDemand inst.demand u T).inf fun n ↦
            varphiPos inst u t n := by
  classical rfl

/-- Base case for Step 3 of Algorithm 1 (`main.tex:554, 563`):
`Ψ_{T - 1} = P_{T - 1}(d_{T - 1})` (in 1-indexed paper notation, `Ψ_T = P_T(d_T)`). -/
theorem Psi_last {T m : ℕ} (inst : ELSPCInstance T m) (hT : 1 ≤ T) :
    Psi inst (T - 1) = inst.prodCostExt ⟨T - 1, by omega⟩ (inst.demand ⟨T - 1, by omega⟩) := by
  rw [Psi_step inst (by omega : T - 1 < T)]
  have hIoc : Finset.Ioc (T - 1) T = {T} := by
    ext v; simp [Finset.mem_Ioc]; omega
  rw [hIoc, Finset.inf_singleton, Psi_top, WithTop.coe_zero, add_zero, psi_eq_inf]
  have hIco : Finset.Ico (T - 1) T = {T - 1} := by
    ext t; simp [Finset.mem_Ico]; omega
  rw [hIco, Finset.inf_singleton]
  have hsub1 : T - 1 - (T - 1) = 0 := by omega
  have hsub2 : T - (T - 1 + 1) = 0 := by omega
  rw [hsub1, hsub2, PiK_zero, Finset.inf_singleton, Finset.inf_singleton,
    phi_of_lt _ (by omega : T - 1 < T)]
  have hdem1 : cumDemand inst.demand (T - 1) T = inst.demand ⟨T - 1, by omega⟩ := by
    have h1 := cumDemand_succ_right inst.demand (show T - 1 ≤ T - 1 from le_rfl) (by omega)
    rw [show T - 1 + 1 = T by omega, cumDemand_self, zero_add] at h1
    exact h1
  have hdem2 : cumDemand inst.demand (T - 1 + 1) T = 0 :=
    cumDemand_eq_zero_of_le inst.demand (by omega)
  have hself : fHat inst (T - 1 + 1) T 0 = (0 : ℝ) := by
    have hT' : T - 1 + 1 = T := by omega
    rw [hT', fHat_self]; simp
  simp [hdem1, hdem2, hself, inst.invCost_zero]

/-- Soundness helper: `Ψ_u ≤ caseB1 inst u`. -/
private lemma Psi_le_caseB1 {T m : ℕ} (inst : ELSPCInstance T m) {u : ℕ} (hu : u < T) :
    Psi inst u ≤ caseB1 inst u := by
  classical
  unfold caseB1
  refine Finset.le_inf fun n hn ↦ ?_
  have hnPi : n ∈ PiK m (T - u) := (Finset.mem_filter.mp hn).1
  have hbal : omega inst.breakpoints n = cumDemand inst.demand u T := (Finset.mem_filter.mp hn).2
  obtain ⟨X, ⟨harr⟩, hnn, hbar_eq⟩ := exists_schedule_eq_fBar inst (le_of_lt hu) le_rfl hnPi
  rw [hbar_eq, Psi_step inst hu]
  refine (Finset.inf_le (b := T) (Finset.mem_Ioc.mpr ⟨hu, le_rfl⟩)).trans ?_
  rw [Psi_top, WithTop.coe_zero, add_zero]
  refine psi_le_subCost_of_atMostOne inst hu le_rfl (fun k _ _ hkT ↦ hnn ⟨k, hkT⟩)
    (by rw [harr.sum_eq_omega le_rfl, hbal]) ?_
  intro j₁ _ h1u h1T _ _ hf1 _
  exfalso
  exact hf1.ne_breakpoint (harr.assign j₁.val) (harr.eq_val j₁.val h1u h1T j₁.isLt)

/-- Soundness helper: `Ψ_u ≤ caseB2 inst u`. -/
private lemma Psi_le_caseB2 {T m : ℕ} (inst : ELSPCInstance T m) {u : ℕ} (hu : u < T) :
    Psi inst u ≤ caseB2 inst u := by
  classical
  unfold caseB2
  refine Finset.le_inf fun t ht ↦ ?_
  have ht_bounds := Finset.mem_Ico.mp ht
  simp only [ht_bounds.2, ↓reduceDIte]
  refine Finset.le_inf fun n hn ↦ ?_
  have hnPi : n ∈ PiK m (t - u) := (Finset.mem_filter.mp hn).1
  rw [Psi_step inst hu]
  refine (Finset.inf_le (b := t + 1) (Finset.mem_Ioc.mpr ⟨by omega, by omega⟩)).trans ?_
  refine add_le_add_left ?_ _
  have h0Pi : (0 : ArrVec m) ∈ PiK m (t + 1 - (t + 1)) := by simp
  have hle : psi inst u (t + 1) ≤ phi inst u t (t + 1) n 0 :=
    psi_le_phi inst (Finset.mem_Ico.mpr ⟨ht_bounds.1, Nat.lt_succ_self t⟩) hnPi h0Pi
  refine hle.trans ?_
  rw [phi_of_lt _ ht_bounds.2]
  simp [cumDemand_self, omega_zero, inst.invCost_zero]

/-- Soundness helper: `Ψ_u ≤ caseB3 inst u`. -/
private lemma Psi_le_caseB3 {T m : ℕ} (inst : ELSPCInstance T m) {u : ℕ} (hu : u < T) :
    Psi inst u ≤ caseB3 inst u := by
  classical
  unfold caseB3
  simp only [hu, ↓reduceDIte]
  refine Finset.le_inf fun v hv ↦ ?_
  have hv_bounds := Finset.mem_Ioc.mp hv
  refine Finset.le_inf fun N hN ↦ ?_
  have hNPi : N ∈ PiK m (v - (u + 1)) := (Finset.mem_filter.mp hN).1
  have hnu : nu N = v - (u + 1) := mem_PiK.mp hNPi
  have hv_eq : u + 1 + nu N = v := by omega
  rw [Psi_step inst hu]
  refine (Finset.inf_le (b := v) (Finset.mem_Ioc.mpr ⟨by omega, hv_bounds.2⟩)).trans ?_
  have h0Pi : (0 : ArrVec m) ∈ PiK m (u - u) := by simp
  have hle : psi inst u v ≤ phi inst u u v 0 N :=
    psi_le_phi inst (Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩) h0Pi hNPi
  refine (add_le_add_left hle _).trans ?_
  rw [phi_of_lt _ hu, F_func_of_lt _ hu, hv_eq]
  simp only [fBar_self, ↓reduceIte, zero_add, omega_zero, sub_zero, hatI_eq, hv_eq]
  exact le_of_eq (by ac_rfl)

/-- Soundness helper: `Ψ_u ≤ interiorMin inst u`. -/
private lemma Psi_le_interiorMin {T m : ℕ} (inst : ELSPLInstance T m) {u : ℕ} (hu : u < T) :
    Psi inst.toELSPCInstance u ≤ interiorMin inst u := by
  classical
  unfold interiorMin
  refine Finset.le_inf fun t ht ↦ ?_
  have ht_bounds := Finset.mem_Ioo.mp ht
  have htT : t < T := by omega
  refine Finset.le_inf fun n hn ↦ ?_
  have hnPi : n ∈ PiK m (t - u) := (Finset.mem_filter.mp hn).1
  refine le_trans ?_ (varphiVec_le_varphiPos inst htT n)
  unfold varphiVec
  refine Finset.le_inf fun v hv ↦ ?_
  have hv_bounds := Finset.mem_Ioc.mp hv
  refine Finset.le_inf fun N hN ↦ ?_
  rw [Psi_step inst.toELSPCInstance hu]
  refine (Finset.inf_le (b := v) (Finset.mem_Ioc.mpr ⟨by omega, hv_bounds.2⟩)).trans ?_
  refine add_le_add_left ?_ _
  exact psi_le_phi inst.toELSPCInstance (Finset.mem_Ico.mpr ⟨by omega, hv_bounds.1⟩) hnPi hN

/-- Helper: `ν(n + k • basisVec 0) = ν(n) + k`. -/
private lemma nu_add_smul_zero {m : ℕ} (n : ArrVec m) (k : ℕ) :
    nu (n + k • basisVec 0) = nu n + k := by
  rw [nu_add]
  congr 1
  rw [nu_eq_sum, Finset.sum_eq_single (0 : Fin (m + 1))]
  · simp [basisVec_self]
  · intro τ _ hτ; simp [basisVec_of_ne hτ]
  · intro h; exact absurd (Finset.mem_univ 0) h

/-- Helper: `ω(n + k • basisVec 0) = ω(n)`. -/
private lemma omega_add_smul_zero {m : ℕ} (B : Breakpoints m) (n : ArrVec m) (k : ℕ) :
    omega B (n + k • basisVec 0) = omega B n := by
  rw [omega_add]
  suffices h0 : omega B (k • basisVec 0) = 0 by rw [h0, add_zero]
  rw [omega_eq_sum]
  refine Finset.sum_eq_zero fun τ _ ↦ ?_
  by_cases hτ : τ = 0
  · subst hτ; simp [B.val_zero]
  · simp [basisVec_of_ne hτ]

/-- Prepending `v - u` zero-demand, zero-production periods preserves `fBar`. -/
private lemma fBar_prepend_zero_demand {T m : ℕ} (inst : ELSPCInstance T m)
    (hd : ∀ j, 0 ≤ inst.demand j) {u v i : ℕ} (huv : u ≤ v) (hvi : v ≤ i) (hiT : i ≤ T)
    (hDuv : cumDemand inst.demand u v = 0) (n : ArrVec m) :
    fBar inst u i (n + (v - u) • basisVec 0) ≤ fBar inst v i n := by
  by_cases hn : n ∈ PiK m (i - v)
  · obtain ⟨X₂, ⟨harr₂⟩, _, hbar₂⟩ := exists_schedule_eq_fBar inst hvi hiT hn
    let X : Fin T → ℝ := fun j ↦ if j.val < v then 0 else X₂ j
    have harr : IsArrOn inst.breakpoints u i X (n + (v - u) • basisVec 0) :=
      { assign := fun k ↦ if k < v then 0 else harr₂.assign k
        eq_val := fun k hku hki hkT ↦ by
          by_cases hkv : k < v
          · simp [X, hkv, inst.breakpoints.val_zero]
          · simp [X, hkv, harr₂.eq_val k (by omega) hki hkT]
        hist := fun τ ↦ by
          have hico : Finset.Ico u i = Finset.Ico u v ∪ Finset.Ico v i :=
            (Finset.Ico_union_Ico_eq_Ico huv hvi).symm
          have hdisj : Disjoint (Finset.Ico u v) (Finset.Ico v i) := by
            rw [Finset.disjoint_left]
            intro k hk1 hk2
            have := (Finset.mem_Ico.mp hk1).2
            have := (Finset.mem_Ico.mp hk2).1
            omega
          rw [hico, Finset.filter_union,
            Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj)]
          have hright : ((Finset.Ico v i).filter
              fun k ↦ (if k < v then (0 : Fin (m + 1)) else harr₂.assign k) = τ) =
              (Finset.Ico v i).filter fun k ↦ harr₂.assign k = τ := by
            refine Finset.filter_congr fun k hk ↦ ?_
            have hkv : ¬ k < v := by have := (Finset.mem_Ico.mp hk).1; omega
            simp [hkv]
          rw [hright, harr₂.hist τ]
          by_cases hτ : τ = 0
          · subst hτ
            have hleft : ((Finset.Ico u v).filter
                fun k ↦ (if k < v then (0 : Fin (m + 1)) else harr₂.assign k) = 0) =
                Finset.Ico u v := by
              rw [Finset.filter_eq_self]
              intro k hk
              simp [(Finset.mem_Ico.mp hk).2]
            rw [hleft, Nat.card_Ico]
            simp only [Pi.add_apply, Pi.smul_apply, basisVec_self, smul_eq_mul, mul_one]
            omega
          · have hleft : ((Finset.Ico u v).filter
                fun k ↦ (if k < v then (0 : Fin (m + 1)) else harr₂.assign k) = τ) = ∅ := by
              rw [Finset.filter_eq_empty_iff]
              intro k hk
              simp [(Finset.mem_Ico.mp hk).2, Ne.symm hτ]
            rw [hleft, Finset.card_empty]
            simp [basisVec_of_ne hτ] }
    have hcost_uv : subCost inst u v X 0 = 0 := by
      rw [subCost_eq_sum]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hk' := Finset.mem_Ico.mp hk
      split_ifs with hkT
      · have hXk : X ⟨k, hkT⟩ = 0 := by simp [X, hk'.2]
        have hsum : (∑ j ∈ Finset.Ico u (k + 1), if hj : j < T then X ⟨j, hj⟩ else 0) = 0 := by
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj' := Finset.mem_Ico.mp hj
          split_ifs with hjT
          · simp [X, show j < v by omega]
          · rfl
        have hDuk : cumDemand inst.demand u (k + 1) = 0 := by
          have hle := cumDemand_mono_right hd (show u ≤ k + 1 by omega) (show k + 1 ≤ v by omega)
          have hnn := cumDemand_nonneg hd u (k + 1)
          linarith
        rw [hXk, hsum, hDuk]
        simp [inst.prodCostReal_zero, inst.invCost_zero]
      · rfl
    have hsum_uv : (∑ j ∈ Finset.Ico u v, if hj : j < T then X ⟨j, hj⟩ else 0) = 0 := by
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hj' := Finset.mem_Ico.mp hj
      split_ifs with hjT
      · simp [X, hj'.2]
      · rfl
    have hcost_eq : subCost inst u i X 0 = subCost inst v i X₂ 0 := by
      rw [subCost_split inst huv hvi X 0, hcost_uv, zero_add, zero_add, hsum_uv, hDuv, sub_self]
      exact subCost_congr inst fun k hkv _ hkT ↦ by simp [X, show ¬ k < v by omega]
    rw [hbar₂, ← hcost_eq]
    exact fBar_le_subCost inst (by omega) hiT harr
  · have hnu : nu n ≠ i - v := fun h ↦ hn (mem_PiK.mpr h)
    rw [fBar_eq_top_of_nu_ne inst hvi hnu]
    exact le_top

/-- Helper for `Psi_eq_min_cases`: any strictly positive fractional-period candidate `(v, t, n, N)`
is bounded below by `min (Mu u) (interiorMin u)`. -/
private lemma min_cases_le_of_xt_pos {T m : ℕ} (inst : ELSPLInstance T m)
    (hd : ∀ j, 0 ≤ inst.demand j) {u v t : ℕ} (hu : u < T) (huv : u < v) (hvT : v ≤ T)
    (hut : u ≤ t) (htv_lt : t < v) {n N : ArrVec m}
    (hn : n ∈ PiK m (t - u)) (hN : N ∈ PiK m (v - (t + 1)))
    (hpos : 0 < cumDemand inst.demand u v - omega inst.breakpoints n - omega inst.breakpoints N) :
    min (Mu inst.toELSPCInstance u) (interiorMin inst u) ≤
      phi inst.toELSPCInstance u t v n N + Psi inst.toELSPCInstance v := by
  classical
  have htT : t < T := by omega
  by_cases htv : t + 1 = v
  · refine (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans ?_))
    unfold caseB2
    refine (Finset.inf_le (b := t) (Finset.mem_Ico.mpr ⟨hut, htT⟩)).trans ?_
    simp only [htT, ↓reduceDIte]
    have hN0 : N = 0 := nu_eq_zero_iff.mp (by have := mem_PiK.mp hN; omega)
    subst hN0
    have hlt_n : omega inst.breakpoints n < cumDemand inst.demand u (t + 1) := by
      rw [htv]; simp only [omega_zero, sub_zero] at hpos; linarith
    refine (Finset.inf_le (b := n) (Finset.mem_filter.mpr ⟨hn, hlt_n⟩)).trans ?_
    rw [phi_of_lt _ htT, htv]
    simp [cumDemand_self, omega_zero, inst.invCost_zero]
  · by_cases htu : t = u
    · subst htu
      refine (min_le_left _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ?_))
      unfold caseB3
      simp only [hu, ↓reduceDIte]
      refine (Finset.inf_le (b := v) (Finset.mem_Ioc.mpr ⟨by omega, hvT⟩)).trans ?_
      have hn0 : n = 0 := nu_eq_zero_iff.mp (by have := mem_PiK.mp hn; omega)
      subst hn0
      have hlt_N : omega inst.breakpoints N < cumDemand inst.demand t v := by
        simp only [omega_zero, sub_zero] at hpos; linarith
      refine (Finset.inf_le (b := N) (Finset.mem_filter.mpr ⟨hN, hlt_N⟩)).trans ?_
      have hv_eq : t + 1 + nu N = v := by have := mem_PiK.mp hN; omega
      rw [phi_of_lt _ hu, F_func_of_lt _ hu, hv_eq]
      simp only [fBar_self, ↓reduceIte, zero_add, omega_zero, sub_zero, hatI_eq, hv_eq,
        ELSPLInstance.toELSPCInstance_demand, ELSPLInstance.toELSPCInstance_breakpoints]
      exact le_of_eq (by ac_rfl)
    · refine (min_le_right _ _).trans ?_
      unfold interiorMin
      refine (Finset.inf_le (b := t) (Finset.mem_Ioo.mpr ⟨by omega, by omega⟩)).trans ?_
      have hlt_n : omega inst.breakpoints n < cumDemand inst.demand u T := by
        have hDle : cumDemand inst.demand u v ≤ cumDemand inst.demand u T :=
          cumDemand_mono_right hd (le_of_lt huv) hvT
        have hNnn : 0 ≤ omega inst.breakpoints N := omega_nonneg inst.breakpoints N
        linarith
      refine (Finset.inf_le (b := n) (Finset.mem_filter.mpr ⟨hn, hlt_n⟩)).trans ?_
      have hN_hat : N ∈ hatPiPrime T m t := by
        rw [mem_hatPiPrime]; have := mem_PiK.mp hN; omega
      have hv_eq : t + 1 + nu N = v := by have := mem_PiK.mp hN; omega
      have hpos' : 0 < cumDemand inst.demand u (t + 1) - omega inst.breakpoints n +
          hatI inst.toELSPCInstance t N := by
        rw [hatI_eq, hv_eq]
        simp only [ELSPLInstance.toELSPCInstance_demand,
          ELSPLInstance.toELSPCInstance_breakpoints]
        rw [← cumDemand_add inst.demand (show u ≤ t + 1 by omega) (by omega : t + 1 ≤ v)] at hpos
        linarith
      unfold varphiPos
      refine (Finset.inf_le (b := N) (Finset.mem_filter.mpr ⟨hN_hat, hpos'⟩)).trans ?_
      rw [hv_eq]

/-- **Appendix B + Interior Exact Decomposition (`main.tex:557, 614-629`)**:
For any `ELSPLInstance T m` with nonnegative demands (`∀ j, 0 ≤ d j`) and `u < T`,
`Ψ_u = min (M_u) (interiorMin u)`. -/
theorem Psi_eq_min_cases {T m : ℕ} (inst : ELSPLInstance T m) (hd : ∀ j, 0 ≤ inst.demand j)
    {u : ℕ} (hu : u < T) :
    Psi inst.toELSPCInstance u = min (Mu inst.toELSPCInstance u) (interiorMin inst u) := by
  classical
  suffices hstrong : ∀ k : ℕ, 1 ≤ k → k ≤ T →
      Psi inst.toELSPCInstance (T - k) =
        min (Mu inst.toELSPCInstance (T - k)) (interiorMin inst (T - k)) by
    have hk : T - (T - u) = u := by omega
    simpa [hk] using hstrong (T - u) (by omega) (by omega)
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk1 hkT
    let u := T - k
    have huT : u < T := by omega
    apply le_antisymm
    · refine le_min (le_min (Psi_le_caseB1 inst.toELSPCInstance huT)
        (le_min (Psi_le_caseB2 inst.toELSPCInstance huT)
          (Psi_le_caseB3 inst.toELSPCInstance huT))) (Psi_le_interiorMin inst huT)
    · rw [Psi_step inst.toELSPCInstance huT]
      refine Finset.le_inf fun v hv ↦ ?_
      have hv_bounds := Finset.mem_Ioc.mp hv
      rw [psi_eq_inf, withTop_inf_add]
      refine Finset.le_inf fun t ht ↦ ?_
      have ht_bounds := Finset.mem_Ico.mp ht
      have htT : t < T := by omega
      rw [withTop_inf_add]
      refine Finset.le_inf fun n hn ↦ ?_
      rw [withTop_inf_add]
      refine Finset.le_inf fun N hN ↦ ?_
      let xt := cumDemand inst.demand u v - omega inst.breakpoints n - omega inst.breakpoints N
      rcases lt_trichotomy xt 0 with hneg | hzero | hpos
      · rw [phi_of_lt _ htT]
        simp only [ELSPLInstance.toELSPCInstance_demand, ELSPLInstance.toELSPCInstance_breakpoints]
        change min _ _ ≤ _ + inst.toELSPCInstance.prodCostExt ⟨t, htT⟩ xt + _ + _ + _
        rw [inst.toELSPCInstance.prodCostExt_of_neg _ hneg]
        simp
      · have hbal_uv : omega inst.breakpoints n + omega inst.breakpoints N =
            cumDemand inst.demand u v := by linarith [hzero]
        by_cases hDuv : cumDemand inst.demand u v = 0
        · have hwn0 : omega inst.breakpoints n = 0 := by
            linarith [omega_nonneg inst.breakpoints n, omega_nonneg inst.breakpoints N]
          have hwN0 : omega inst.breakpoints N = 0 := by
            linarith [omega_nonneg inst.breakpoints n, omega_nonneg inst.breakpoints N]
          have hphi_zero : phi inst.toELSPCInstance u t v n N = (0 : ℝ) := by
            obtain ⟨X₁, ⟨harr₁⟩, _, hbar₁⟩ :=
              exists_schedule_eq_fBar inst.toELSPCInstance ht_bounds.1 (by omega) hn
            obtain ⟨X₂, ⟨harr₂⟩, _, hhat₂⟩ :=
              exists_schedule_eq_fHat inst.toELSPCInstance (by omega) hv_bounds.2 hN
            have hX1_zero : ∀ j, u ≤ j → j < t → ∀ hj : j < T, X₁ ⟨j, hj⟩ = 0 := by
              intro j hju hjt hjT
              have hle : X₁ ⟨j, hjT⟩ ≤
                  ∑ k ∈ Finset.Ico u t, if hk : k < T then X₁ ⟨k, hk⟩ else 0 := by
                have hmem : j ∈ Finset.Ico u t := Finset.mem_Ico.mpr ⟨hju, hjt⟩
                have hnn : ∀ k ∈ Finset.Ico u t,
                    0 ≤ if hk : k < T then X₁ ⟨k, hk⟩ else 0 := fun k hk ↦ by
                  split_ifs with hkT
                  · rw [harr₁.eq_val k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2 hkT]
                    exact inst.breakpoints.val_nonneg _
                  · exact le_rfl
                have hsingle := Finset.single_le_sum hnn hmem
                simpa [hjT] using hsingle
              rw [harr₁.sum_eq_omega (by omega), ELSPLInstance.toELSPCInstance_breakpoints,
                hwn0] at hle
              have hnnj : 0 ≤ X₁ ⟨j, hjT⟩ := by
                rw [harr₁.eq_val j hju hjt hjT]; exact inst.breakpoints.val_nonneg _
              linarith
            have hX2_zero : ∀ j, t + 1 ≤ j → j < v → ∀ hj : j < T, X₂ ⟨j, hj⟩ = 0 := by
              intro j hjt hjv hjT
              have hle : X₂ ⟨j, hjT⟩ ≤
                  ∑ k ∈ Finset.Ico (t + 1) v, if hk : k < T then X₂ ⟨k, hk⟩ else 0 := by
                have hmem : j ∈ Finset.Ico (t + 1) v := Finset.mem_Ico.mpr ⟨hjt, hjv⟩
                have hnn : ∀ k ∈ Finset.Ico (t + 1) v,
                    0 ≤ if hk : k < T then X₂ ⟨k, hk⟩ else 0 := fun k hk ↦ by
                  split_ifs with hkT
                  · rw [harr₂.eq_val k (Finset.mem_Ico.mp hk).1 (Finset.mem_Ico.mp hk).2 hkT]
                    exact inst.breakpoints.val_nonneg _
                  · exact le_rfl
                have hsingle := Finset.single_le_sum hnn hmem
                simpa [hjT] using hsingle
              rw [harr₂.sum_eq_omega hv_bounds.2, ELSPLInstance.toELSPCInstance_breakpoints,
                hwN0] at hle
              have hnnj : 0 ≤ X₂ ⟨j, hjT⟩ := by
                rw [harr₂.eq_val j hjt hjv hjT]; exact inst.breakpoints.val_nonneg _
              linarith
            have hc1 : subCost inst.toELSPCInstance u t X₁ 0 = 0 := by
              rw [subCost_eq_sum]
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              have hj' := Finset.mem_Ico.mp hj
              split_ifs with hjT
              · have hsum : (∑ k ∈ Finset.Ico u (j + 1),
                    if hk : k < T then X₁ ⟨k, hk⟩ else 0) = 0 :=
                  Finset.sum_eq_zero fun k hk ↦ by
                    have hk' := Finset.mem_Ico.mp hk
                    split_ifs with hkT
                    · exact hX1_zero k hk'.1 (by omega) hkT
                    · rfl
                have hD : cumDemand inst.demand u (j + 1) = 0 := by
                  linarith [cumDemand_mono_right hd (show u ≤ j + 1 by omega)
                    (show j + 1 ≤ v by omega), cumDemand_nonneg hd u (j + 1)]
                rw [hX1_zero j hj'.1 hj'.2 hjT, hsum, ELSPLInstance.toELSPCInstance_demand, hD]
                simp [inst.invCost_zero]
              · rfl
            have hDtv : cumDemand inst.demand (t + 1) v = 0 := by
              linarith [cumDemand_anti_left hd (show u ≤ t + 1 by omega) (by omega : t + 1 ≤ v),
                cumDemand_nonneg hd (t + 1) v]
            have hc2 : subCost inst.toELSPCInstance (t + 1) v X₂
                (cumDemand inst.demand (t + 1) v - omega inst.breakpoints N) = 0 := by
              rw [hDtv, hwN0, sub_self, subCost_eq_sum]
              refine Finset.sum_eq_zero fun j hj ↦ ?_
              have hj' := Finset.mem_Ico.mp hj
              split_ifs with hjT
              · have hsum : (∑ k ∈ Finset.Ico (t + 1) (j + 1),
                    if hk : k < T then X₂ ⟨k, hk⟩ else 0) = 0 :=
                  Finset.sum_eq_zero fun k hk ↦ by
                    have hk' := Finset.mem_Ico.mp hk
                    split_ifs with hkT
                    · exact hX2_zero k hk'.1 (by omega) hkT
                    · rfl
                have hD : cumDemand inst.demand (t + 1) (j + 1) = 0 := by
                  linarith [cumDemand_mono_right hd (show t + 1 ≤ j + 1 by omega)
                    (show j + 1 ≤ v by omega), cumDemand_nonneg hd (t + 1) (j + 1)]
                rw [hX2_zero j hj'.1 hj'.2 hjT, hsum, ELSPLInstance.toELSPCInstance_demand, hD]
                simp [inst.invCost_zero]
              · rfl
            rw [phi_of_lt _ htT, hbar₁, hc1, hhat₂]
            simp only [ELSPLInstance.toELSPCInstance_demand,
              ELSPLInstance.toELSPCInstance_breakpoints]
            rw [hc2, hDuv, hwn0, hwN0, sub_self, sub_zero, hDtv,
              inst.toELSPCInstance.prodCostExt_zero]
            simp [inst.invCost_zero]
          rw [hphi_zero, WithTop.coe_zero, zero_add]
          by_cases hvT : v = T
          · rw [hvT, Psi_top]
            refine (min_le_left _ _).trans ((min_le_left _ _).trans ?_)
            unfold caseB1
            let n0 : ArrVec m := 0 + (T - u) • basisVec 0
            have hn0_Pi : n0 ∈ PiK m (T - u) := by
              rw [mem_PiK, nu_add_smul_zero, nu_zero, zero_add]
            have hn0_om : omega inst.breakpoints n0 = cumDemand inst.demand u T := by
              have hDuT : cumDemand inst.demand u T = 0 := hvT ▸ hDuv
              rw [hDuT, omega_add_smul_zero, omega_zero]
            refine (Finset.inf_le (b := n0) (Finset.mem_filter.mpr ⟨hn0_Pi, hn0_om⟩)).trans ?_
            have hprep := fBar_prepend_zero_demand inst.toELSPCInstance hd (le_of_lt hv_bounds.1)
              (by omega : v ≤ T) le_rfl hDuv 0
            simpa [n0, hvT] using hprep
          · have hv_lt : T - v < k := by omega
            have hv_eq : T - (T - v) = v := by omega
            have hih := ih (T - v) hv_lt (by omega) (by omega)
            rw [hv_eq] at hih
            rw [hih]
            refine le_min (le_min ?_ (le_min ?_ ?_)) ?_
            · -- caseB1 u ≤ caseB1 v
              refine (min_le_left _ _).trans ((min_le_left _ _).trans ?_)
              unfold caseB1
              refine Finset.le_inf fun nv hnv ↦ ?_
              have hnvPi : nv ∈ PiK m (T - v) := (Finset.mem_filter.mp hnv).1
              have hnvOm : omega inst.breakpoints nv = cumDemand inst.demand v T :=
                (Finset.mem_filter.mp hnv).2
              let nu' : ArrVec m := nv + (v - u) • basisVec 0
              have hnu'_Pi : nu' ∈ PiK m (T - u) := by
                rw [mem_PiK, nu_add_smul_zero]; have := mem_PiK.mp hnvPi; omega
              have hnu'_Om : omega inst.breakpoints nu' = cumDemand inst.demand u T := by
                rw [← cumDemand_add inst.demand (le_of_lt hv_bounds.1) hv_bounds.2, hDuv, zero_add,
                  ← hnvOm, omega_add_smul_zero]
              exact (Finset.inf_le (b := nu') (Finset.mem_filter.mpr ⟨hnu'_Pi, hnu'_Om⟩)).trans
                (fBar_prepend_zero_demand inst.toELSPCInstance hd (le_of_lt hv_bounds.1)
                  hv_bounds.2 le_rfl hDuv nv)
            · -- caseB2 u ≤ caseB2 v
              refine (min_le_left _ _).trans
                ((min_le_right _ _).trans ((min_le_left _ _).trans ?_))
              unfold caseB2
              refine Finset.le_inf fun t' ht' ↦ ?_
              have ht'_bounds := Finset.mem_Ico.mp ht'
              simp only [ht'_bounds.2, ↓reduceDIte]
              refine Finset.le_inf fun nv hnv ↦ ?_
              have hnvPi : nv ∈ PiK m (t' - v) := (Finset.mem_filter.mp hnv).1
              have hnvLt : omega inst.breakpoints nv < cumDemand inst.demand v (t' + 1) :=
                (Finset.mem_filter.mp hnv).2
              let nu' : ArrVec m := nv + (v - u) • basisVec 0
              have hnu'_Pi : nu' ∈ PiK m (t' - u) := by
                rw [mem_PiK, nu_add_smul_zero]; have := mem_PiK.mp hnvPi; omega
              have hDu : cumDemand inst.demand (T - k) (t' + 1) =
                  cumDemand inst.demand v (t' + 1) := by
                rw [← cumDemand_add inst.demand (le_of_lt hv_bounds.1) (by omega : v ≤ t' + 1),
                  hDuv, zero_add]
              have hOm : omega inst.breakpoints nu' = omega inst.breakpoints nv :=
                omega_add_smul_zero inst.breakpoints nv (v - u)
              refine (Finset.inf_le (b := t')
                (Finset.mem_Ico.mpr ⟨by omega, ht'_bounds.2⟩)).trans ?_
              simp only [ht'_bounds.2, ↓reduceDIte]
              refine (Finset.inf_le (b := nu') (Finset.mem_filter.mpr ⟨hnu'_Pi, by
                simp only [ELSPLInstance.toELSPCInstance_demand,
                  ELSPLInstance.toELSPCInstance_breakpoints]
                rw [hOm, hDu]; exact hnvLt⟩)).trans ?_
              simp only [ELSPLInstance.toELSPCInstance_demand,
                ELSPLInstance.toELSPCInstance_breakpoints, hDu, hOm]
              exact add_le_add_left (add_le_add_left
                (fBar_prepend_zero_demand inst.toELSPCInstance hd (le_of_lt hv_bounds.1)
                  ht'_bounds.1 (le_of_lt ht'_bounds.2) hDuv nv) _) _
            · -- interiorMin u ≤ caseB3 v
              refine (min_le_right _ _).trans ?_
              unfold caseB3
              have hvT_lt : v < T := by omega
              simp only [hvT_lt, ↓reduceDIte]
              refine Finset.le_inf fun w hw ↦ ?_
              have hw_bounds := Finset.mem_Ioc.mp hw
              refine Finset.le_inf fun Nw hNw ↦ ?_
              have hNwPi : Nw ∈ PiK m (w - (v + 1)) := (Finset.mem_filter.mp hNw).1
              have hNwLt : omega inst.breakpoints Nw < cumDemand inst.demand v w :=
                (Finset.mem_filter.mp hNw).2
              unfold interiorMin
              refine (Finset.inf_le (b := v)
                (Finset.mem_Ioo.mpr ⟨hv_bounds.1, by omega⟩)).trans ?_
              let nu' : ArrVec m := 0 + (v - u) • basisVec 0
              have hnu'_Pi : nu' ∈ PiK m (v - u) := by
                rw [mem_PiK, nu_add_smul_zero, nu_zero, zero_add]
              have hnu'_Om : omega inst.breakpoints nu' = 0 := by
                rw [omega_add_smul_zero, omega_zero]
              have hDuT : 0 < cumDemand inst.demand u T := by
                have h1 : cumDemand inst.demand v w ≤ cumDemand inst.demand v T :=
                  cumDemand_mono_right hd (by omega) hw_bounds.2
                have h2 : cumDemand inst.demand u T = cumDemand inst.demand v T := by
                  rw [← cumDemand_add inst.demand (le_of_lt hv_bounds.1) hv_bounds.2,
                    hDuv, zero_add]
                linarith [omega_nonneg inst.breakpoints Nw]
              refine (Finset.inf_le (b := nu')
                (Finset.mem_filter.mpr ⟨hnu'_Pi, by rw [hnu'_Om]; exact hDuT⟩)).trans ?_
              have hNw_hat : Nw ∈ hatPiPrime T m v := by
                rw [mem_hatPiPrime]; have := mem_PiK.mp hNwPi; omega
              have hw_eq : v + 1 + nu Nw = w := by have := mem_PiK.mp hNwPi; omega
              have hDuw : cumDemand inst.demand (T - k) w = cumDemand inst.demand v w := by
                rw [← cumDemand_add inst.demand (le_of_lt hv_bounds.1) (by omega : v ≤ w),
                  hDuv, zero_add]
              have hDuv1 : cumDemand inst.demand u (v + 1) = cumDemand inst.demand v (v + 1) := by
                rw [← cumDemand_add inst.demand (le_of_lt hv_bounds.1) (by omega : v ≤ v + 1),
                  hDuv, zero_add]
              have hpos_v : 0 < cumDemand inst.demand u (v + 1) - omega inst.breakpoints nu' +
                  hatI inst.toELSPCInstance v Nw := by
                rw [hatI_eq]
                simp only [ELSPLInstance.toELSPCInstance_demand,
                  ELSPLInstance.toELSPCInstance_breakpoints]
                rw [hnu'_Om, sub_zero, hw_eq, hDuv1]
                have hsplit := cumDemand_add inst.demand (show v ≤ v + 1 by omega)
                  (by omega : v + 1 ≤ w)
                linarith
              unfold varphiPos
              refine (Finset.inf_le (b := Nw)
                (Finset.mem_filter.mpr ⟨hNw_hat, hpos_v⟩)).trans ?_
              rw [hw_eq, phi_of_lt _ hvT_lt, F_func_of_lt _ hvT_lt, hw_eq]
              simp only [ELSPLInstance.toELSPCInstance_demand,
                ELSPLInstance.toELSPCInstance_breakpoints, hnu'_Om, sub_zero, hDuw, hatI_eq, hw_eq]
              have hbar0 : fBar inst.toELSPCInstance (T - k) v nu' ≤ (0 : ℝ) := by
                have hprep := fBar_prepend_zero_demand inst.toELSPCInstance hd
                  (le_of_lt hv_bounds.1) le_rfl hv_bounds.2 hDuv 0
                simpa [nu'] using hprep
              calc fBar inst.toELSPCInstance (T - k) v nu' +
                    inst.toELSPCInstance.prodCostExt ⟨v, hvT_lt⟩
                      (cumDemand inst.demand v w - omega inst.breakpoints Nw) +
                    (inst.toELSPCInstance.invCost ⟨v, hvT_lt⟩
                      (cumDemand inst.demand (v + 1) w - omega inst.breakpoints Nw) : WithTop ℝ) +
                    fHat inst.toELSPCInstance (v + 1) w Nw + Psi inst.toELSPCInstance w
                  ≤ (0 : ℝ) +
                    inst.toELSPCInstance.prodCostExt ⟨v, hvT_lt⟩
                      (cumDemand inst.demand v w - omega inst.breakpoints Nw) +
                    (inst.toELSPCInstance.invCost ⟨v, hvT_lt⟩
                      (cumDemand inst.demand (v + 1) w - omega inst.breakpoints Nw) : WithTop ℝ) +
                    fHat inst.toELSPCInstance (v + 1) w Nw + Psi inst.toELSPCInstance w := by
                      exact add_le_add_left (add_le_add_left
                        (add_le_add_left (add_le_add_left hbar0 _) _) _) _
                _ = inst.toELSPCInstance.prodCostExt ⟨v, hvT_lt⟩
                      (cumDemand inst.demand v w - omega inst.breakpoints Nw) +
                    ((inst.toELSPCInstance.invCost ⟨v, hvT_lt⟩
                      (cumDemand inst.demand (v + 1) w - omega inst.breakpoints Nw) : WithTop ℝ) +
                    fHat inst.toELSPCInstance (v + 1) w Nw + Psi inst.toELSPCInstance w) := by
                      rw [WithTop.coe_zero, zero_add]; ac_rfl
            · -- interiorMin u ≤ interiorMin v
              refine (min_le_right _ _).trans ?_
              unfold interiorMin
              refine Finset.le_inf fun t' ht' ↦ ?_
              have ht'_bounds := Finset.mem_Ioo.mp ht'
              refine Finset.le_inf fun nv hnv ↦ ?_
              have hnvPi : nv ∈ PiK m (t' - v) := (Finset.mem_filter.mp hnv).1
              have hnvLt : omega inst.breakpoints nv < cumDemand inst.demand v T :=
                (Finset.mem_filter.mp hnv).2
              let nu' : ArrVec m := nv + (v - u) • basisVec 0
              have hnu'_Pi : nu' ∈ PiK m (t' - u) := by
                rw [mem_PiK, nu_add_smul_zero]; have := mem_PiK.mp hnvPi; omega
              have hOm : omega inst.breakpoints nu' = omega inst.breakpoints nv :=
                omega_add_smul_zero inst.breakpoints nv (v - u)
              have hDuT : cumDemand inst.demand u T = cumDemand inst.demand v T := by
                rw [← cumDemand_add inst.demand (le_of_lt hv_bounds.1) hv_bounds.2, hDuv, zero_add]
              refine (Finset.inf_le (b := t')
                (Finset.mem_Ioo.mpr ⟨by omega, ht'_bounds.2⟩)).trans ?_
              refine (Finset.inf_le (b := nu')
                (Finset.mem_filter.mpr ⟨hnu'_Pi, by rw [hOm, hDuT]; exact hnvLt⟩)).trans ?_
              unfold varphiPos
              refine Finset.le_inf fun Nw hNw ↦ ?_
              have hNw_hat : Nw ∈ hatPiPrime T m t' := (Finset.mem_filter.mp hNw).1
              have hNw_pos : 0 < cumDemand inst.demand v (t' + 1) - omega inst.breakpoints nv +
                  hatI inst.toELSPCInstance t' Nw := (Finset.mem_filter.mp hNw).2
              have hDut1 : cumDemand inst.demand u (t' + 1) = cumDemand inst.demand v (t' + 1) := by
                rw [← cumDemand_add inst.demand (le_of_lt hv_bounds.1) (by omega : v ≤ t' + 1),
                  hDuv, zero_add]
              refine (Finset.inf_le (b := Nw) (Finset.mem_filter.mpr
                ⟨hNw_hat, by rw [hDut1, hOm]; exact hNw_pos⟩)).trans ?_
              have ht'T : t' < T := by omega
              have hDuw : cumDemand inst.demand (T - k) (t' + 1 + nu Nw) =
                  cumDemand inst.demand v (t' + 1 + nu Nw) := by
                rw [← cumDemand_add inst.demand (le_of_lt hv_bounds.1) (by omega), hDuv, zero_add]
              rw [phi_of_lt _ ht'T, phi_of_lt _ ht'T]
              simp only [ELSPLInstance.toELSPCInstance_demand,
                ELSPLInstance.toELSPCInstance_breakpoints, hDuw, hOm]
              exact add_le_add_left (add_le_add_left (add_le_add_left (add_le_add_left
                (fBar_prepend_zero_demand inst.toELSPCInstance hd (le_of_lt hv_bounds.1)
                  (le_of_lt ht'_bounds.1) (le_of_lt ht'T) hDuv nv) _) _) _) _
        · have hDpos : 0 < cumDemand inst.demand u v :=
            lt_of_le_of_ne (cumDemand_nonneg hd u v) (Ne.symm hDuv)
          obtain ⟨X₁, ⟨harr₁⟩, _, hbar₁⟩ :=
            exists_schedule_eq_fBar inst.toELSPCInstance ht_bounds.1 (by omega) hn
          obtain ⟨X₂, ⟨harr₂⟩, _, hhat₂⟩ :=
            exists_schedule_eq_fHat inst.toELSPCInstance (by omega) hv_bounds.2 hN
          let X : Fin T → ℝ := fun j ↦
            if j.val < t then X₁ j else if j.val = t then 0 else X₂ j
          have hbp_all : ∀ j : ℕ, u ≤ j → j < v → ∀ hj : j < T,
              IsBreakpointPeriod inst.breakpoints X ⟨j, hj⟩ := by
            intro j hju hjv hjT
            by_cases h1 : j < t
            · exact isBreakpointPeriod_iff.mpr ⟨harr₁.assign j, by
                simp [X, h1, harr₁.eq_val j hju h1 hjT]⟩
            · by_cases h2 : j = t
              · exact isBreakpointPeriod_iff.mpr ⟨0, by
                  simp [X, h2, inst.breakpoints.val_zero]⟩
              · exact isBreakpointPeriod_iff.mpr ⟨harr₂.assign j, by
                  simp [X, h1, h2, harr₂.eq_val j (by omega) hjv hjT]⟩
          have hsum_X : (∑ j ∈ Finset.Ico u v, if hj : j < T then X ⟨j, hj⟩ else 0) =
              cumDemand inst.demand u v := by
            have hs1 : (∑ j ∈ Finset.Ico u t, if hj : j < T then X ⟨j, hj⟩ else 0) =
                omega inst.breakpoints n := by
              rw [← ELSPLInstance.toELSPCInstance_breakpoints, ← harr₁.sum_eq_omega (by omega)]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              split_ifs with hjT
              · simp [X, (Finset.mem_Ico.mp hj).2]
              · rfl
            have hs2 : (∑ j ∈ Finset.Ico (t + 1) v, if hj : j < T then X ⟨j, hj⟩ else 0) =
                omega inst.breakpoints N := by
              rw [← ELSPLInstance.toELSPCInstance_breakpoints, ← harr₂.sum_eq_omega hv_bounds.2]
              refine Finset.sum_congr rfl fun j hj ↦ ?_
              split_ifs with hjT
              · have h1 := (Finset.mem_Ico.mp hj).1
                simp [X, show ¬ j < t by omega, show j ≠ t by omega]
              · rfl
            rw [← Finset.sum_Ico_consecutive _ ht_bounds.1 (le_of_lt ht_bounds.2),
              Finset.sum_eq_sum_Ico_succ_bot ht_bounds.2, hs1, hs2]
            simp only [htT, ↓reduceDIte, X, lt_irrefl, ↓reduceIte, zero_add]
            exact hbal_uv
          have hex_pos : ∃ t' ∈ Finset.Ico u v, ∃ ht'T : t' < T, 0 < X ⟨t', ht'T⟩ := by
            by_contra hall
            push Not at hall
            have hle0 : (∑ j ∈ Finset.Ico u v, if hj : j < T then X ⟨j, hj⟩ else 0) ≤ 0 := by
              refine Finset.sum_nonpos fun j hj ↦ ?_
              split_ifs with hjT
              · exact hall j hj hjT
              · exact le_rfl
            linarith
          rcases hex_pos with ⟨t', ht'mem, ht'T, hXt'_pos⟩
          have ht'_bounds := Finset.mem_Ico.mp ht'mem
          obtain ⟨n', hn'Pi, ⟨harr_n'⟩⟩ := exists_isArrOn_of_breakpoints inst.breakpoints (u := u)
            (v := t') (by omega) (fun j hju hjt hjT ↦ hbp_all j hju (by omega) hjT)
          obtain ⟨N', hN'Pi, ⟨harr_N'⟩⟩ := exists_isArrOn_of_breakpoints inst.breakpoints
            (u := t' + 1) (v := v) hv_bounds.2 (fun j hjt hjv hjT ↦ hbp_all j (by omega) hjv hjT)
          have hsum_split : (∑ j ∈ Finset.Ico u v, if hj : j < T then X ⟨j, hj⟩ else 0) =
              omega inst.breakpoints n' + X ⟨t', ht'T⟩ + omega inst.breakpoints N' := by
            rw [← Finset.sum_Ico_consecutive _ ht'_bounds.1 (le_of_lt ht'_bounds.2),
              Finset.sum_eq_sum_Ico_succ_bot ht'_bounds.2,
              harr_n'.sum_eq_omega (by omega), harr_N'.sum_eq_omega hv_bounds.2]
            simp only [ht'T, ↓reduceDIte]
            ring
          have hXt'_eq : X ⟨t', ht'T⟩ = cumDemand inst.demand u v -
              omega inst.breakpoints n' - omega inst.breakpoints N' := by
            linarith
          have hpos' : 0 < cumDemand inst.demand u v - omega inst.breakpoints n' -
              omega inst.breakpoints N' := hXt'_eq ▸ hXt'_pos
          refine (min_cases_le_of_xt_pos inst hd huT hv_bounds.1 hv_bounds.2
            ht'_bounds.1 ht'_bounds.2 hn'Pi hN'Pi hpos').trans ?_
          refine add_le_add_left ?_ _
          have hphi_le_sub : phi inst.toELSPCInstance u t' v n' N' ≤
              (subCost inst.toELSPCInstance u v X 0 : WithTop ℝ) := by
            rw [subCost_split inst.toELSPCInstance ht'_bounds.1 (le_of_lt ht'_bounds.2) X 0,
              subCost_succ_left inst.toELSPCInstance ht'_bounds.2 ht'T X]
            simp only [ELSPLInstance.toELSPCInstance_demand]
            have hIt' : 0 + (∑ j ∈ Finset.Ico u t', if hj : j < T then X ⟨j, hj⟩ else 0) -
                cumDemand inst.demand u t' + X ⟨t', ht'T⟩ - inst.demand ⟨t', ht'T⟩ =
                cumDemand inst.demand (t' + 1) v - omega inst.breakpoints N' := by
              rw [zero_add, harr_n'.sum_eq_omega (by omega), hXt'_eq,
                ← cumDemand_add inst.demand ht'_bounds.1 (le_of_lt ht'_bounds.2),
                cumDemand_succ_left inst.demand ht'_bounds.2 ht'T]
              ring
            rw [hIt', phi_of_lt _ ht'T]
            simp only [ELSPLInstance.toELSPCInstance_demand,
              ELSPLInstance.toELSPCInstance_breakpoints]
            rw [← hXt'_eq, inst.toELSPCInstance.prodCostExt_of_nonneg _ hXt'_pos.le,
              WithTop.coe_add, WithTop.coe_add, WithTop.coe_add]
            have hbar' := fBar_le_subCost inst.toELSPCInstance ht'_bounds.1 (by omega) harr_n'
            have hhat' := fHat_le_subCost inst.toELSPCInstance (by omega) hv_bounds.2 harr_N'
            have hrearr :
                (subCost inst.toELSPCInstance u t' X 0 : WithTop ℝ) +
                ((inst.toELSPCInstance.prodCostReal ⟨t', ht'T⟩ (X ⟨t', ht'T⟩) : WithTop ℝ) +
                  (inst.toELSPCInstance.invCost ⟨t', ht'T⟩ (cumDemand inst.demand (t' + 1) v -
                    omega inst.breakpoints N') : WithTop ℝ) +
                  (subCost inst.toELSPCInstance (t' + 1) v X (cumDemand inst.demand (t' + 1) v -
                    omega inst.breakpoints N') : WithTop ℝ)) =
                ((subCost inst.toELSPCInstance u t' X 0 : WithTop ℝ) +
                  (inst.toELSPCInstance.prodCostReal ⟨t', ht'T⟩ (X ⟨t', ht'T⟩) : WithTop ℝ) +
                  (inst.toELSPCInstance.invCost ⟨t', ht'T⟩ (cumDemand inst.demand (t' + 1) v -
                    omega inst.breakpoints N') : WithTop ℝ)) +
                (subCost inst.toELSPCInstance (t' + 1) v X (cumDemand inst.demand (t' + 1) v -
                  omega inst.breakpoints N') : WithTop ℝ) := by ac_rfl
            rw [hrearr]
            exact add_le_add (add_le_add_left (add_le_add_left hbar' _) _) hhat'
          have hsub_eq_phi : (subCost inst.toELSPCInstance u v X 0 : WithTop ℝ) =
              phi inst.toELSPCInstance u t v n N := by
            rw [subCost_split inst.toELSPCInstance ht_bounds.1 (le_of_lt ht_bounds.2) X 0,
              subCost_succ_left inst.toELSPCInstance ht_bounds.2 htT X]
            simp only [ELSPLInstance.toELSPCInstance_demand]
            have hs1 : (∑ j ∈ Finset.Ico u t, if hj : j < T then X ⟨j, hj⟩ else 0) =
                omega inst.breakpoints n := by
              rw [← ELSPLInstance.toELSPCInstance_breakpoints, ← harr₁.sum_eq_omega (by omega)]
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              split_ifs with hkT
              · simp [X, (Finset.mem_Ico.mp hk).2]
              · rfl
            have hXt0 : X ⟨t, htT⟩ = 0 := by simp [X]
            have hDsplit : cumDemand inst.demand u v =
                cumDemand inst.demand u t + inst.demand ⟨t, htT⟩ +
                cumDemand inst.demand (t + 1) v := by
              rw [← cumDemand_add inst.demand ht_bounds.1 (le_of_lt ht_bounds.2),
                cumDemand_succ_left inst.demand ht_bounds.2 htT]
              ring
            have hIt : 0 + (∑ j ∈ Finset.Ico u t, if hj : j < T then X ⟨j, hj⟩ else 0) -
                cumDemand inst.demand u t + X ⟨t, htT⟩ - inst.demand ⟨t, htT⟩ =
                cumDemand inst.demand (t + 1) v - omega inst.breakpoints N := by
              rw [zero_add, hs1, hXt0]
              linarith [hbal_uv, hDsplit]
            have hc1 : subCost inst.toELSPCInstance u t X 0 =
                subCost inst.toELSPCInstance u t X₁ 0 :=
              subCost_congr inst.toELSPCInstance fun k _ hkt hkT ↦ by simp [X, hkt]
            have hc2 : subCost inst.toELSPCInstance (t + 1) v X
                (cumDemand inst.demand (t + 1) v - omega inst.breakpoints N) =
                subCost inst.toELSPCInstance (t + 1) v X₂
                  (cumDemand inst.demand (t + 1) v - omega inst.breakpoints N) :=
              subCost_congr inst.toELSPCInstance fun k hkt _ hkT ↦ by
                simp [X, show ¬ k < t by omega, show k ≠ t by omega]
            rw [hIt, hXt0, hc1, hc2, phi_of_lt _ htT, hbar₁, hhat₂]
            simp only [ELSPLInstance.toELSPCInstance_demand,
              ELSPLInstance.toELSPCInstance_breakpoints]
            have hxzero : cumDemand inst.demand u v - omega inst.breakpoints n -
                omega inst.breakpoints N = 0 := hzero
            rw [hxzero, inst.toELSPCInstance.prodCostReal_zero,
              inst.toELSPCInstance.prodCostExt_zero, WithTop.coe_add, WithTop.coe_add,
              WithTop.coe_add]
            ac_rfl
          exact hphi_le_sub.trans (le_of_eq hsub_eq_phi)
      · exact min_cases_le_of_xt_pos inst hd huT hv_bounds.1 hv_bounds.2
          ht_bounds.1 ht_bounds.2 hn hN hpos

/-! ### Formalization Note Counterexamples for Appendix B and Eq. (18) -/

/-- Literal (unrepaired) Appendix B third equation (`main.tex:628`) using `Π_{v - u - 2}`
(1-indexed `Π_{v - u - 1}`) instead of `Π_{v - (u + 1)}` (1-indexed `Π_{v - u}`). -/
noncomputable def caseB3Literal {T m : ℕ} (inst : ELSPCInstance T m) (u : ℕ) : WithTop ℝ := by
  classical
  exact if hu : u < T then
    (Finset.Ioc (u + 1) T).inf fun v ↦
      ((PiK m (v - u - 2)).filter fun N ↦
        omega inst.breakpoints N < cumDemand inst.demand u v).inf fun N ↦
          inst.prodCostExt ⟨u, hu⟩ (cumDemand inst.demand u v - omega inst.breakpoints N) +
          F_func inst u N
  else ⊤

/-- **Counterexample to literal Appendix B Eq. 3 (`main.tex:628`)**:
On a `T = 2, m = 0` ELS-PL instance with `d = (1, 1)`, zero inventory costs, period-0 unit cost
`1` (setup `0`), and period-1 unit cost `10` (setup `0`), the unique optimal schedule is
`X = (2, 0)` with optimal cost `Ψ_0 = 2`. The repaired `caseB3` gives `2`, whereas the literal
`Π_{v - u - 1}` formula (`caseB3Literal`) evaluates `P_0(2) + Ψ_1 = 2 + 10 = 12 ≠ 2`. -/
theorem appendixB_eq3_counterexample :
    let inst : ELSPLInstance 2 0 :=
      { breakpoints := ⟨![0], rfl, fun i j hij ↦ by fin_cases i; fin_cases j; simp at hij⟩
        demand := ![1, 1]
        invCost := fun _ _ ↦ 0
        invCost_zero := fun _ ↦ rfl
        invCost_concave_nonpos := fun _ ↦ concaveOn_const 0 (convex_Iic 0)
        invCost_concave_nonneg := fun _ ↦ concaveOn_const 0 (convex_Ici 0)
        setupCost := fun _ _ ↦ 0
        unitCost := fun j _ ↦ if j = 0 then 1 else 10 }
    (∀ j, 0 < inst.demand j) ∧
    inst.toELSPCInstance.IsLowerSemicontAtBreakpoints ∧
    Psi inst.toELSPCInstance 0 = (2 : ℝ) ∧
    caseB3 inst.toELSPCInstance 0 = (2 : ℝ) ∧
    caseB3Literal inst.toELSPCInstance 0 = (12 : ℝ) := by
  intro inst
  have hdem : ∀ j, 0 < inst.demand j := fun j ↦ by fin_cases j <;> simp [inst]
  have hlsc : inst.toELSPCInstance.IsLowerSemicontAtBreakpoints :=
    ⟨fun j ↦ by simp [inst], fun _ ℓ ↦ ℓ.elim0⟩
  have hprod0 : ∀ x : ℝ, 0 ≤ x → inst.toELSPCInstance.prodCostExt 0 x = (x : WithTop ℝ) := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hpos
    · simp
    · have hin : inst.breakpoints.InPiece 0 x :=
        ⟨by simpa [inst] using hpos,
          by rw [inst.breakpoints.upper_eq_top (by decide)]; exact le_top⟩
      rw [inst.prodCostExt_eq_of_inPiece 0 hin]
      simp [inst]
  have hprod1 : ∀ x : ℝ, 0 ≤ x →
      inst.toELSPCInstance.prodCostExt 1 x = ((10 * x : ℝ) : WithTop ℝ) := by
    intro x hx
    rcases eq_or_lt_of_le hx with rfl | hpos
    · simp
    · have hin : inst.breakpoints.InPiece 0 x :=
        ⟨by simpa [inst] using hpos,
          by rw [inst.breakpoints.upper_eq_top (by decide)]; exact le_top⟩
      rw [inst.prodCostExt_eq_of_inPiece 1 hin]
      simp [inst]
  have hPsi1 : Psi inst.toELSPCInstance 1 = (10 : ℝ) := by
    have hlast := Psi_last inst.toELSPCInstance (by omega)
    have hp := hprod1 1 (by norm_num)
    have hdem1 : inst.toELSPCInstance.demand 1 = 1 := by simp [inst]
    have h1 : (⟨2 - 1, by omega⟩ : Fin 2) = 1 := rfl
    rw [h1, hdem1, hp] at hlast
    simpa using hlast
  have hD02 : cumDemand inst.demand 0 2 = 2 := by
    rw [cumDemand_zero_top, Fin.sum_univ_two]; simp [inst]; norm_num
  have hXstar : IsOptimalSchedule inst.toELSPCInstance ![2, 0] := by
    refine ⟨?_, ?_⟩
    · rw [feasibleSchedule_iff]
      refine ⟨fun j ↦ by fin_cases j <;> norm_num, ?_⟩
      rw [Fin.sum_univ_two, Fin.sum_univ_two]
      simp [inst]; norm_num
    · intro Y hY
      have hsum : Y 0 + Y 1 = 2 := by
        have h2 := (feasibleSchedule_iff.mp hY).2
        rw [Fin.sum_univ_two, Fin.sum_univ_two] at h2
        simp only [ELSPLInstance.toELSPCInstance_demand, inst, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val_fin_one] at h2
        linarith
      have hcY : totalCost inst.toELSPCInstance Y = Y 0 + 10 * Y 1 := by
        rw [totalCost_eq_sum, Fin.sum_univ_two]
        have hp0 : inst.toELSPCInstance.prodCostReal 0 (Y 0) = Y 0 := by
          have := hprod0 (Y 0) (hY.nonneg 0)
          rw [inst.toELSPCInstance.prodCostExt_of_nonneg 0 (hY.nonneg 0)] at this
          exact WithTop.coe_injective this
        have hp1 : inst.toELSPCInstance.prodCostReal 1 (Y 1) = 10 * Y 1 := by
          have := hprod1 (Y 1) (hY.nonneg 1)
          rw [inst.toELSPCInstance.prodCostExt_of_nonneg 1 (hY.nonneg 1)] at this
          exact WithTop.coe_injective this
        simp [inst, hp0, hp1]
      have hcS : totalCost inst.toELSPCInstance ![2, 0] = 2 := by
        rw [totalCost_eq_sum, Fin.sum_univ_two]
        have hp0 : inst.toELSPCInstance.prodCostReal 0 2 = 2 := by
          have := hprod0 2 (by norm_num)
          rw [inst.toELSPCInstance.prodCostExt_of_nonneg 0 (by norm_num)] at this
          exact WithTop.coe_injective this
        simp [inst, hp0]
      rw [hcY, hcS]
      linarith [hY.nonneg 1]
  have hPsi0 : Psi inst.toELSPCInstance 0 = (2 : ℝ) := by
    have hopt := Psi_zero_eq_optimal inst.toELSPCInstance (by
      rw [Fin.sum_univ_two]; simp [inst]) hlsc ![2, 0] hXstar
    have hcS : totalCost inst.toELSPCInstance ![2, 0] = 2 := by
      rw [totalCost_eq_sum, Fin.sum_univ_two]
      have hp0 : inst.toELSPCInstance.prodCostReal 0 2 = 2 := by
        have := hprod0 2 (by norm_num)
        rw [inst.toELSPCInstance.prodCostExt_of_nonneg 0 (by norm_num)] at this
        exact WithTop.coe_injective this
      simp [inst, hp0]
    rw [hopt, hcS]
  have hIoc : Finset.Ioc 1 2 = {2} := by ext v; simp
  have hB3 : caseB3 inst.toELSPCInstance 0 = (2 : ℝ) := by
    unfold caseB3
    simp only [show 0 < 2 by omega, ↓reduceDIte, hIoc, Finset.inf_singleton]
    have hPi1 : PiK 0 1 = {basisVec 0} := by
      ext N; simp only [mem_PiK, Finset.mem_singleton, nu_eq_sum]
      constructor
      · intro h; ext i; fin_cases i; simpa [basisVec_self] using h
      · intro h; subst h; simp [basisVec_self]
    have hsub : 2 - (0 + 1) = 1 := rfl
    rw [hsub, hPi1]
    simp only [ELSPLInstance.toELSPCInstance_demand, ELSPLInstance.toELSPCInstance_breakpoints]
    have hlt : omega inst.breakpoints (basisVec 0) < cumDemand inst.demand 0 2 := by
      rw [omega_basisVec, inst.breakpoints.val_zero, hD02]; norm_num
    have hflt : ({basisVec 0} : Finset (ArrVec 0)).filter
        (fun N ↦ omega inst.breakpoints N < cumDemand inst.demand 0 2) = {basisVec 0} := by
      simp only [Finset.filter_singleton, hlt, ↓reduceIte]
    rw [hflt, Finset.inf_singleton, omega_basisVec, inst.breakpoints.val_zero, hD02, sub_zero]
    have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    rw [h0, hprod0 2 (by norm_num), F_func_of_lt _ (by omega : 0 < 2)]
    have hnu : nu (basisVec (0 : Fin 1)) = 1 := nu_basisVec 0
    rw [hnu]
    have hhat1 : fHat inst.toELSPCInstance 1 2 (basisVec 0) = (0 : ℝ) := by
      rw [fHat_step inst.toELSPCInstance (by omega) le_rfl (basisVec 0)]
      have hflt' : (Finset.univ.filter fun τ : Fin 1 ↦ 1 ≤ basisVec 0 τ) = {0} := by
        ext τ; fin_cases τ; simp [basisVec_self]
      rw [hflt', Finset.inf_singleton]
      have hsub0 : basisVec (0 : Fin 1) - basisVec 0 = 0 := by
        ext i; fin_cases i; simp [basisVec_self]
      rw [hsub0, fHat_self]
      have h1 : (⟨1, by omega⟩ : Fin 2) = 1 := rfl
      rw [h1]
      simp only [ELSPLInstance.toELSPCInstance_breakpoints, inst.breakpoints.val_zero,
        hprod1 0 le_rfl, mul_zero]
      simp [inst]
    rw [hhat1, Psi_top]
    simp [inst]
  have hB3lit : caseB3Literal inst.toELSPCInstance 0 = (12 : ℝ) := by
    unfold caseB3Literal
    simp only [show 0 < 2 by omega, ↓reduceDIte, hIoc, Finset.inf_singleton]
    have hsub : 2 - 0 - 2 = 0 := rfl
    rw [hsub, PiK_zero]
    simp only [ELSPLInstance.toELSPCInstance_demand, ELSPLInstance.toELSPCInstance_breakpoints]
    have hlt : omega inst.breakpoints (0 : ArrVec 0) < cumDemand inst.demand 0 2 := by
      rw [omega_zero, hD02]; norm_num
    have hflt : ({0} : Finset (ArrVec 0)).filter
        (fun N ↦ omega inst.breakpoints N < cumDemand inst.demand 0 2) = {0} := by
      simp only [Finset.filter_singleton, hlt, ↓reduceIte]
    rw [hflt, Finset.inf_singleton, omega_zero, sub_zero, hD02]
    have h0 : (⟨0, by omega⟩ : Fin 2) = 0 := rfl
    rw [h0, hprod0 2 (by norm_num), F_func_of_lt _ (by omega : 0 < 2), nu_zero, add_zero,
      fHat_self, hPsi1]
    have hinv0 : inst.toELSPCInstance.invCost ⟨0, by omega⟩
        (hatI inst.toELSPCInstance 0 0) = 0 := by simp [inst]
    rw [hinv0]
    simp only [↓reduceIte, WithTop.coe_zero, add_zero, zero_add]
    rw [← WithTop.coe_add]
    norm_num
  exact ⟨hdem, hlsc, hPsi0, hB3, hB3lit⟩

/-- **Counterexample to omitting `ℓ = m + 1` in Eq. (18) (`main.tex:527`)**:
For `T = 3, m = 1`, `B = (0, 1)`, `d = (0, 3, 0)`, `H = 0`, `s = 0`, `p = 1`, every `N ∈ Π̂'_1`
has `ω(N) ≤ 1` and `X_1 = 3 - ω(N) ≥ 2 > B_1 = 1`, so `V_{0, 1}^0(e_0) = ∅` (infimum `⊤`),
whereas `varphiPos 0 1 e_0 ≤ 3` via the top piece `ℓ = 1` (`m + 1` in 1-indexed notation). -/
theorem eq18_omitted_top_piece_counterexample :
    let inst : ELSPLInstance 3 1 :=
      { breakpoints :=
          ⟨![0, 1], rfl, fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp_all⟩
        demand := ![0, 3, 0]
        invCost := fun _ _ ↦ 0
        invCost_zero := fun _ ↦ rfl
        invCost_concave_nonpos := fun _ ↦ concaveOn_const 0 (convex_Iic 0)
        invCost_concave_nonneg := fun _ ↦ concaveOn_const 0 (convex_Ici 0)
        setupCost := fun _ _ ↦ 0
        unitCost := fun _ _ ↦ 1 }
    inst.toELSPCInstance.IsLowerSemicontAtBreakpoints ∧
    (VSet inst 0 1 0 (basisVec 0)).inf (G_func inst 1 0) = ⊤ ∧
    varphiPos inst 0 1 (basisVec 0) ≤ (3 : ℝ) := by
  intro inst
  have hlsc : inst.toELSPCInstance.IsLowerSemicontAtBreakpoints :=
    ⟨fun j ↦ by simp [inst], fun j ℓ ↦ by fin_cases ℓ; simp [inst]⟩
  have hD02 : cumDemand inst.demand 0 2 = 3 := by
    rw [cumDemand_succ_right inst.demand (by omega) (by omega),
      cumDemand_succ_right inst.demand le_rfl (by omega), cumDemand_self]
    simp [inst]
  have hD23 : cumDemand inst.demand 2 3 = 0 := by
    rw [cumDemand_succ_right inst.demand le_rfl (by omega), cumDemand_self]
    simp [inst]
  have hV0_empty : VSet inst 0 1 0 (basisVec 0) = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro N hN
    have hmem := mem_VSet.mp hN
    have hnu : nu N ≤ 1 := by
      have := mem_hatPiPrime.mp hmem.1; omega
    have hhat : hatI inst.toELSPCInstance 1 N = -omega inst.breakpoints N := by
      rw [hatI_eq]
      have hD : cumDemand inst.demand 2 (2 + nu N) = 0 := by
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hnu with h0 | h1
        · rw [h0, add_zero, cumDemand_self]
        · rw [h1]; exact hD23
      simp [ELSPLInstance.toELSPCInstance_demand, ELSPLInstance.toELSPCInstance_breakpoints, hD]
    have hom_le : omega inst.breakpoints N ≤ 1 := by
      rw [omega_eq_sum, Fin.sum_univ_two]
      have h1 : N 1 ≤ 1 := (coord_le_nu N 1).trans hnu
      have h1r : (N 1 : ℝ) ≤ 1 := by exact_mod_cast h1
      simp only [inst, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_zero, zero_add, mul_one]
      exact h1r
    have hup := hmem.2.le_upper
    rw [inst.breakpoints.upper_eq_coe (by decide), WithTop.coe_le_coe] at hup
    rw [hD02, omega_basisVec, inst.breakpoints.val_zero, hhat, sub_zero] at hup
    have hval1 : inst.breakpoints.val ⟨(0 : Fin 2).val + 1, by omega⟩ = 1 := by
      change (![0, 1] : Fin 2 → ℝ) 1 = 1
      simp
    rw [hval1] at hup
    linarith
  have hphi_le : varphiPos inst 0 1 (basisVec 0) ≤ (3 : ℝ) := by
    unfold varphiPos
    have h0hat : (0 : ArrVec 1) ∈ hatPiPrime 3 1 1 := by rw [mem_hatPiPrime, nu_zero]; omega
    have hhat0 : hatI inst.toELSPCInstance 1 0 = 0 := by
      rw [hatI_eq, nu_zero, add_zero, cumDemand_self, omega_zero, sub_self]
    have hpos0 : 0 < cumDemand inst.demand 0 2 - omega inst.breakpoints (basisVec 0) +
        hatI inst.toELSPCInstance 1 0 := by
      rw [hD02, omega_basisVec, hhat0]; simp [inst]
    refine (Finset.inf_le (b := (0 : ArrVec 1)) (Finset.mem_filter.mpr ⟨h0hat, hpos0⟩)).trans ?_
    rw [nu_zero, add_zero, phi_of_lt _ (by omega : 1 < 3)]
    have hbar0 : fBar inst.toELSPCInstance 0 1 (basisVec 0) = (0 : ℝ) := by
      rw [fBar_succ inst.toELSPCInstance le_rfl (by omega) (basisVec 0)]
      have hflt : (Finset.univ.filter fun τ : Fin 2 ↦ 1 ≤ basisVec (0 : Fin 2) τ) = {0} := by
        ext τ; fin_cases τ <;> simp [basisVec_self, basisVec_of_ne]
      rw [hflt, Finset.inf_singleton]
      have hsub : basisVec (0 : Fin 2) - basisVec 0 = 0 := by
        ext i; fin_cases i <;> simp [basisVec_self, basisVec_of_ne]
      rw [hsub, fBar_self]
      simp [inst]
    have hPsi2 : Psi inst.toELSPCInstance 2 = (0 : ℝ) := by
      have hlast := Psi_last inst.toELSPCInstance (by omega)
      simpa [inst] using hlast
    have hprod1 : inst.toELSPCInstance.prodCostExt 1 3 = (3 : ℝ) := by
      have hin : inst.breakpoints.InPiece 1 3 :=
        ⟨by simp [inst], by rw [inst.breakpoints.upper_eq_top (by decide)]; exact le_top⟩
      rw [inst.prodCostExt_eq_of_inPiece 1 hin]
      simp [inst]
    rw [hbar0, hPsi2, fHat_self]
    simp only [ELSPLInstance.toELSPCInstance_demand, ELSPLInstance.toELSPCInstance_breakpoints,
      hD02, omega_basisVec, omega_zero, inst.breakpoints.val_zero, sub_zero, ↓reduceIte]
    have h1 : (⟨1, by omega⟩ : Fin 3) = 1 := rfl
    have hinv1 : inst.toELSPCInstance.invCost 1
        (cumDemand inst.demand (1 + 1) (1 + 1)) = 0 := by simp [inst]
    rw [h1, hprod1, hinv1]
    simp only [WithTop.coe_zero, zero_add, add_zero, le_refl]
  exact ⟨hlsc, by simp [hV0_empty], hphi_le⟩

end Papers.arxiv_2403_16314
