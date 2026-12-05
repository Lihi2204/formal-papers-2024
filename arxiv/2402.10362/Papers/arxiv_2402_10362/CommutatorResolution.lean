module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kasra Hejazi, Modjtaba Shokrian Zini, Juan
   Miguel Arrazola, "Better bounds for low-energy product formulas", arXiv:2402.10362,
   https://arxiv.org/abs/2402.10362. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2402_10362.RetainedError

/-!
# Commutator Resolution and All-Orders Low-Energy Error Bounds

This module formalizes Section II Eqs. (8)–(9) and Supplemental Material Section V
(Eqs. (39)–(43)) of arXiv:2402.10362:

1. **Single-step commutator resolution** (SM Eq. (39)):
   resolving `\|\Pi_{\le \Delta_0} [A, B] \Pi_{\le \Delta_0}\|` via
   `\Pi_{\le \Delta_1} + \Pi_{>\Delta_1}`
   for `\Delta_0 \le \Delta_1` into a projected product term
   `2 \|A\|_{\le \Delta_1} \|B\|_{\le \Delta_1}` plus a leakage product
   `2 \|\Pi_{>\Delta_1} A \Pi_{\le \Delta_0}\| \|\Pi_{>\Delta_1} B \Pi_{\le \Delta_0}\|`.
2. **Recursive chain resolution** (SM Eq. (41)):
   resolving any order-`n` nested commutator across an arbitrary monotone ladder of energy
   cutoffs `\Delta_0 \le \Delta_1 \le \dots \le \Delta_n`, allowing arbitrary real constant
   shifts `H_m \mapsto H_m + c_m I` (for non-positive-semidefinite Hamiltonians, SM Eq. (43)).
3. **Uniform-step all-orders low-energy error bounds** (Main Eqs. (8)–(9), SM Eqs. (42)–(43)):
   summing across all orders `p \le n < n_0` with uniform cutoff spacing `\delta \ge 0` and
   final cutoff `\Delta_f = \Delta' + n_0 \delta`, collapsing both the retained main sum and the
   entire intermediate leakage double sum into explicit `n_0`-independent constants:
   - Shifted/non-PSD bound (`lowEnergyError_shifted_allOrders_bound`, SM Eq. (43)) in terms of
     `\tilde{\Delta}_f = \max_m \|H_m + c_m I\|_{\le \Delta_f}`.
   - Positive-semidefinite bound (`lowEnergyError_posSemidef_allOrders_bound`, Main Eq. (9) &
     SM Eq. (42)) in terms of `\Delta_f`, with explicit polylogarithmic cutoff choice
     `\Delta_f - \Delta = 2 R^{\mathcal{W}}(s) + \mathcal{O}(\log^2(L/\vartheta))`.

## Main results

- `restrictedNorm_opComm_le_step`: SM Eq. (39) single-step resolution.
- `restrictedNorm_nestedCommFin_le_chain`: SM Eq. (41) recursive chain resolution.
- `lowEnergyError_shifted_allOrders_bound`: all-orders non-PSD bound (SM Eq. (43)).
- `lowEnergyError_posSemidef_allOrders_bound`: all-orders PSD bound (Main Eq. (9), SM Eq. (42)).
- `lowEnergyError_posSemidef_polylog_bound`: Main Eqs. (8)–(9) with explicit polylogarithmic shift.
-/

public section

noncomputable section

namespace Papers.arxiv_2402_10362

open scoped Nat

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℂ E]
variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ### Single-Step and Recursive Chain Commutator Resolution -/

section ChainResolution

/-- Shifted Hamiltonian group `H_m + c_m I` (used for non-positive-semidefinite Hamiltonians,
Supplemental Material Eq. (43)). -/
def shiftedGroupOp (H : LocalHamiltonian E V) (c : Fin H.M → ℝ) (m : Fin H.M) : E →L[ℂ] E :=
  H.groupOp m + (c m : ℂ) • 1

/-- Explicit formula for `shiftedGroupOp`. -/
theorem shiftedGroupOp_eq (H : LocalHamiltonian E V) (c : Fin H.M → ℝ) (m : Fin H.M) :
    shiftedGroupOp H c m = H.groupOp m + (c m : ℂ) • 1 := by rfl

/-- Each shifted Hamiltonian group `H_m + c_m I` is self-adjoint. -/
theorem isSelfAdjoint_shiftedGroupOp (H : LocalHamiltonian E V) (c : Fin H.M → ℝ) (m : Fin H.M) :
    IsSelfAdjoint (shiftedGroupOp H c m) := by
  rw [shiftedGroupOp_eq, IsSelfAdjoint, star_add, (H.isSelfAdjoint_groupOp m).star_eq,
    star_smul, star_one, Complex.star_def, Complex.conj_ofReal]

/-- Shifting every Hamiltonian group by a real scalar does not change any nested commutator
of order `n ≥ 1`. -/
theorem nestedCommFin_shiftedGroupOp (H : LocalHamiltonian E V) (c : Fin H.M → ℝ)
    {n : ℕ} (hn : 1 ≤ n) (seq : Fin n → Fin H.M) (m : Fin H.M) :
    nestedCommFin (shiftedGroupOp H c) seq m = nestedCommFin H.groupOp seq m := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero =>
      rw [nestedCommFin_succ, nestedCommFin_succ, nestedCommFin_zero, nestedCommFin_zero,
        shiftedGroupOp_eq, shiftedGroupOp_eq, opComm_add_smul_one_left, opComm_add_smul_one_right]
    | succ n =>
      rw [nestedCommFin_succ (shiftedGroupOp H c), nestedCommFin_succ H.groupOp,
        shiftedGroupOp_eq, opComm_add_smul_one_left, ih (Nat.succ_pos n) (fun i ↦ seq i.succ)]

/-- Leakage bound for a shifted group `H_m + c_m I` when `\Lambda \le \Lambda'`: the scalar shift
annihilates `\Pi_{>\Lambda'} \Pi_{\le \Lambda} = 0`. -/
theorem leakage_shiftedGroupOp_le (H : LocalHamiltonian E V) (c : Fin H.M → ℝ) (m : Fin H.M)
    {Λ Λ' : ℝ} (hΛ : Λ ≤ Λ') :
    ‖highEnergyProj H.totalOp Λ' * shiftedGroupOp H c m * lowEnergyProj H.totalOp Λ‖ ≤
      H.ell 0 * Real.exp (-H.lambda * (Λ' - Λ)) := by
  have hdrop :
      highEnergyProj H.totalOp Λ' * shiftedGroupOp H c m * lowEnergyProj H.totalOp Λ =
      highEnergyProj H.totalOp Λ' * H.groupOp m * lowEnergyProj H.totalOp Λ := by
    rw [shiftedGroupOp_eq, mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one,
      highEnergyProj_mul_lowEnergyProj_of_le H.isSelfAdjoint_totalOp hΛ, smul_zero, add_zero]
  rw [hdrop]
  exact leakage_groupOp_le H m hΛ

/-- Leakage bound for any nested commutator of shifted groups (covering both `n = 0` and `n ≥ 1`)
whenever `\Lambda \le \Lambda'`. -/
theorem leakage_nestedCommFin_shiftedGroupOp_le (H : LocalHamiltonian E V) (c : Fin H.M → ℝ)
    (n : ℕ) (seq : Fin n → Fin H.M) (m : Fin H.M) {Λ Λ' : ℝ} (hΛ : Λ ≤ Λ') :
    ‖highEnergyProj H.totalOp Λ' * nestedCommFin (shiftedGroupOp H c) seq m *
        lowEnergyProj H.totalOp Λ‖ ≤
      H.ell n * Real.exp (-H.lambda * (Λ' - Λ)) := by
  cases n with
  | zero =>
    rw [nestedCommFin_zero]
    exact leakage_shiftedGroupOp_le H c m hΛ
  | succ n =>
    rw [nestedCommFin_shiftedGroupOp H c (Nat.succ_pos n) seq m]
    exact leakage_nestedCommFin_le H (Nat.succ_pos n) seq m Λ Λ'

/-- Symmetry of off-diagonal projector norm when `star X = (-1)^k • X`:
`\|\Pi_{\le \Delta_0} X \Pi_{> \Delta_1}\| = \|\Pi_{> \Delta_1} X \Pi_{\le \Delta_0}\|`. -/
private theorem norm_lowProj_mul_highProj_eq (H : LocalHamiltonian E V) (X : E →L[ℂ] E)
    {k : ℕ} (hstar : star X = (-1 : ℤ) ^ k • X) (Δ₀ Δ₁ : ℝ) :
    ‖lowEnergyProj H.totalOp Δ₀ * X * highEnergyProj H.totalOp Δ₁‖ =
      ‖highEnergyProj H.totalOp Δ₁ * X * lowEnergyProj H.totalOp Δ₀‖ := by
  rw [← norm_star (lowEnergyProj H.totalOp Δ₀ * X * highEnergyProj H.totalOp Δ₁),
    star_mul, star_mul, (isSelfAdjoint_lowEnergyProj H.totalOp Δ₀).star_eq,
    (isSelfAdjoint_highEnergyProj H.totalOp Δ₁).star_eq, hstar, smul_mul_assoc, mul_smul_comm,
    ← mul_assoc, ← Int.cast_smul_eq_zsmul ℂ, norm_smul]
  have h1 : ‖(((-1 : ℤ) ^ k : ℤ) : ℂ)‖ = 1 := by
    push_cast
    simp
  rw [h1, one_mul]

/-- Single-step commutator resolution (Supplemental Material Eq. (39)):
for `\Delta_0 \le \Delta_1`, self-adjoint `A`, and `B` with `star B = (-1)^k • B`,
`\|[A, B]\|_{\le \Delta_0}` is bounded by `2 \|A\|_{\le \Delta_1} \|B\|_{\le \Delta_1}` plus
`2 \|\Pi_{>\Delta_1} A \Pi_{\le \Delta_0}\| \|\Pi_{>\Delta_1} B \Pi_{\le \Delta_0}\|`. -/
theorem restrictedNorm_opComm_le_step (H : LocalHamiltonian E V) (A B : E →L[ℂ] E)
    (hA : IsSelfAdjoint A) {k : ℕ} (hB : star B = (-1 : ℤ) ^ k • B)
    {Δ₀ Δ₁ : ℝ} (hΔ : Δ₀ ≤ Δ₁) :
    restrictedNorm H.totalOp Δ₀ (opComm A B) ≤
      2 * restrictedNorm H.totalOp Δ₁ A * restrictedNorm H.totalOp Δ₁ B +
      2 * ‖highEnergyProj H.totalOp Δ₁ * A * lowEnergyProj H.totalOp Δ₀‖ *
        ‖highEnergyProj H.totalOp Δ₁ * B * lowEnergyProj H.totalOp Δ₀‖ := by
  rw [restrictedNorm_eq, opComm_eq, mul_sub, sub_mul]
  have hres := lowEnergyProj_add_highEnergyProj H.isSelfAdjoint_totalOp Δ₁
  have hlo_idem : lowEnergyProj H.totalOp Δ₁ * lowEnergyProj H.totalOp Δ₁ =
      lowEnergyProj H.totalOp Δ₁ := lowEnergyProj_mul_lowEnergyProj_of_le le_rfl
  have hhi_idem : highEnergyProj H.totalOp Δ₁ * highEnergyProj H.totalOp Δ₁ =
      highEnergyProj H.totalOp Δ₁ := by
    have h1 : highEnergyProj H.totalOp Δ₁ = (1 : E →L[ℂ] E) - lowEnergyProj H.totalOp Δ₁ := by
      rw [← hres]
      abel
    rw [h1]
    calc (1 - lowEnergyProj H.totalOp Δ₁) * (1 - lowEnergyProj H.totalOp Δ₁)
        = 1 - lowEnergyProj H.totalOp Δ₁ - lowEnergyProj H.totalOp Δ₁ +
            lowEnergyProj H.totalOp Δ₁ * lowEnergyProj H.totalOp Δ₁ := by noncomm_ring
      _ = 1 - lowEnergyProj H.totalOp Δ₁ := by rw [hlo_idem]; abel
  have hAstar : star A = (-1 : ℤ) ^ 0 • A := by simpa using hA.star_eq
  have hlow_right : ∀ X : E →L[ℂ] E,
      ‖lowEnergyProj H.totalOp Δ₀ * X * lowEnergyProj H.totalOp Δ₁‖ ≤
        restrictedNorm H.totalOp Δ₁ X := by
    intro X
    rw [restrictedNorm_eq]
    have heq : lowEnergyProj H.totalOp Δ₀ * X * lowEnergyProj H.totalOp Δ₁ =
        lowEnergyProj H.totalOp Δ₀ *
          (lowEnergyProj H.totalOp Δ₁ * X * lowEnergyProj H.totalOp Δ₁) := by
      rw [← mul_assoc, ← mul_assoc, lowEnergyProj_mul_lowEnergyProj_of_ge hΔ]
    rw [heq]
    calc _ ≤ ‖lowEnergyProj H.totalOp Δ₀‖ *
            ‖lowEnergyProj H.totalOp Δ₁ * X * lowEnergyProj H.totalOp Δ₁‖ := norm_mul_le _ _
      _ ≤ 1 * ‖lowEnergyProj H.totalOp Δ₁ * X * lowEnergyProj H.totalOp Δ₁‖ :=
          mul_le_mul_of_nonneg_right (norm_lowEnergyProj_le_one _ _) (norm_nonneg _)
      _ = _ := one_mul _
  have hlow_left : ∀ X : E →L[ℂ] E,
      ‖lowEnergyProj H.totalOp Δ₁ * X * lowEnergyProj H.totalOp Δ₀‖ ≤
        restrictedNorm H.totalOp Δ₁ X := by
    intro X
    rw [restrictedNorm_eq]
    have heq : lowEnergyProj H.totalOp Δ₁ * X * lowEnergyProj H.totalOp Δ₀ =
        (lowEnergyProj H.totalOp Δ₁ * X * lowEnergyProj H.totalOp Δ₁) *
          lowEnergyProj H.totalOp Δ₀ := by
      rw [mul_assoc, mul_assoc, lowEnergyProj_mul_lowEnergyProj_of_le hΔ, ← mul_assoc]
    rw [heq]
    calc _ ≤ ‖lowEnergyProj H.totalOp Δ₁ * X * lowEnergyProj H.totalOp Δ₁‖ *
            ‖lowEnergyProj H.totalOp Δ₀‖ := norm_mul_le _ _
      _ ≤ ‖lowEnergyProj H.totalOp Δ₁ * X * lowEnergyProj H.totalOp Δ₁‖ * 1 :=
          mul_le_mul_of_nonneg_left (norm_lowEnergyProj_le_one _ _) (norm_nonneg _)
      _ = _ := mul_one _
  have hprod : ∀ X Y : E →L[ℂ] E,
      ‖lowEnergyProj H.totalOp Δ₀ * (X * Y) * lowEnergyProj H.totalOp Δ₀‖ ≤
        restrictedNorm H.totalOp Δ₁ X * restrictedNorm H.totalOp Δ₁ Y +
        ‖lowEnergyProj H.totalOp Δ₀ * X * highEnergyProj H.totalOp Δ₁‖ *
          ‖highEnergyProj H.totalOp Δ₁ * Y * lowEnergyProj H.totalOp Δ₀‖ := by
    intro X Y
    have hsplit : lowEnergyProj H.totalOp Δ₀ * (X * Y) * lowEnergyProj H.totalOp Δ₀ =
        (lowEnergyProj H.totalOp Δ₀ * X * lowEnergyProj H.totalOp Δ₁) *
          (lowEnergyProj H.totalOp Δ₁ * Y * lowEnergyProj H.totalOp Δ₀) +
        (lowEnergyProj H.totalOp Δ₀ * X * highEnergyProj H.totalOp Δ₁) *
          (highEnergyProj H.totalOp Δ₁ * Y * lowEnergyProj H.totalOp Δ₀) := by
      calc lowEnergyProj H.totalOp Δ₀ * (X * Y) * lowEnergyProj H.totalOp Δ₀
          = lowEnergyProj H.totalOp Δ₀ * X * 1 * Y * lowEnergyProj H.totalOp Δ₀ := by
            simp only [mul_one, mul_assoc]
        _ = lowEnergyProj H.totalOp Δ₀ * X *
              (lowEnergyProj H.totalOp Δ₁ + highEnergyProj H.totalOp Δ₁) *
              Y * lowEnergyProj H.totalOp Δ₀ := by rw [hres]
        _ = lowEnergyProj H.totalOp Δ₀ * X *
              (lowEnergyProj H.totalOp Δ₁ * lowEnergyProj H.totalOp Δ₁) *
              Y * lowEnergyProj H.totalOp Δ₀ +
            lowEnergyProj H.totalOp Δ₀ * X *
              (highEnergyProj H.totalOp Δ₁ * highEnergyProj H.totalOp Δ₁) *
              Y * lowEnergyProj H.totalOp Δ₀ := by
              rw [hlo_idem, hhi_idem]
              noncomm_ring
        _ = _ := by simp only [mul_assoc]
    rw [hsplit]
    refine (norm_add_le _ _).trans (add_le_add ?_ (norm_mul_le _ _))
    exact (norm_mul_le _ _).trans (mul_le_mul (hlow_right X) (hlow_left Y)
      (norm_nonneg _) (by rw [restrictedNorm_eq]; exact norm_nonneg _))
  have hAB := hprod A B
  have hBA := hprod B A
  rw [norm_lowProj_mul_highProj_eq H A hAstar Δ₀ Δ₁] at hAB
  rw [norm_lowProj_mul_highProj_eq H B hB Δ₀ Δ₁] at hBA
  have hsub := norm_sub_le (lowEnergyProj H.totalOp Δ₀ * (A * B) * lowEnergyProj H.totalOp Δ₀)
    (lowEnergyProj H.totalOp Δ₀ * (B * A) * lowEnergyProj H.totalOp Δ₀)
  linarith

/-- Recursive chain resolution of a nested commutator across an arbitrary monotone ladder of
energy cutoffs `cut : ℕ → ℝ` (Supplemental Material Eq. (41)), supporting arbitrary real group
shifts `c : Fin H.M → ℝ` (Supplemental Material Eq. (43)). -/
theorem restrictedNorm_nestedCommFin_le_chain (H : LocalHamiltonian E V) (c : Fin H.M → ℝ) :
    ∀ {n : ℕ} (seq : Fin n → Fin H.M) (m : Fin H.M) {cut : ℕ → ℝ} (_hcut : Monotone cut),
      restrictedNorm H.totalOp (cut 0) (nestedCommFin (shiftedGroupOp H c) seq m) ≤
        (2 : ℝ) ^ n *
          (∏ j : Fin n, restrictedNorm H.totalOp (cut (j.val + 1)) (shiftedGroupOp H c (seq j))) *
          restrictedNorm H.totalOp (cut n) (shiftedGroupOp H c m) +
        ∑ j : Fin n,
          (2 : ℝ) ^ (j.val + 1) *
            (∏ i : Fin j.val,
              restrictedNorm H.totalOp (cut (i.val + 1))
                (shiftedGroupOp H c (seq ⟨i.val, lt_trans i.isLt j.isLt⟩))) *
            (H.ell 0 * H.ell (n - 1 - j.val) *
              Real.exp (-2 * H.lambda * (cut (j.val + 1) - cut j.val))) := by
  intro n
  induction n with
  | zero =>
    intro seq m cut _
    simp [nestedCommFin_zero]
  | succ n ih =>
    intro seq m cut hcut
    rw [nestedCommFin_succ]
    have hstar : star (nestedCommFin (shiftedGroupOp H c) (fun i ↦ seq i.succ) m) =
        (-1 : ℤ) ^ n • nestedCommFin (shiftedGroupOp H c) (fun i ↦ seq i.succ) m :=
      star_nestedCommFin (shiftedGroupOp H c) (isSelfAdjoint_shiftedGroupOp H c) _ m
    have hstep := restrictedNorm_opComm_le_step H (shiftedGroupOp H c (seq 0))
      (nestedCommFin (shiftedGroupOp H c) (fun i ↦ seq i.succ) m)
      (isSelfAdjoint_shiftedGroupOp H c (seq 0)) hstar (hcut (Nat.zero_le 1))
    have hcut' : Monotone (fun k ↦ cut (k + 1)) := fun a b hab ↦ hcut (Nat.add_le_add_right hab 1)
    have hih := ih (fun i ↦ seq i.succ) m hcut'
    have hleak0 := leakage_shiftedGroupOp_le H c (seq 0) (hcut (Nat.zero_le 1))
    have hleakn := leakage_nestedCommFin_shiftedGroupOp_le H c n (fun i ↦ seq i.succ) m
      (hcut (Nat.zero_le 1))
    have hleak_prod :
        2 * ‖highEnergyProj H.totalOp (cut 1) * shiftedGroupOp H c (seq 0) *
            lowEnergyProj H.totalOp (cut 0)‖ *
          ‖highEnergyProj H.totalOp (cut 1) *
            nestedCommFin (shiftedGroupOp H c) (fun i ↦ seq i.succ) m *
            lowEnergyProj H.totalOp (cut 0)‖ ≤
        2 * (H.ell 0 * H.ell n * Real.exp (-2 * H.lambda * (cut 1 - cut 0))) := by
      calc _ ≤ 2 * (H.ell 0 * Real.exp (-H.lambda * (cut 1 - cut 0))) *
              (H.ell n * Real.exp (-H.lambda * (cut 1 - cut 0))) := by
            have h1 := H.ell_nonneg 0
            gcongr
        _ = 2 * (H.ell 0 * H.ell n *
              (Real.exp (-H.lambda * (cut 1 - cut 0)) *
                Real.exp (-H.lambda * (cut 1 - cut 0)))) := by ring
        _ = 2 * (H.ell 0 * H.ell n * Real.exp (-2 * H.lambda * (cut 1 - cut 0))) := by
            rw [← Real.exp_add]
            congr 3
            ring
    have hprod_fin :
        (∏ j : Fin (n + 1),
          restrictedNorm H.totalOp (cut (j.val + 1)) (shiftedGroupOp H c (seq j))) =
        restrictedNorm H.totalOp (cut 1) (shiftedGroupOp H c (seq 0)) *
          ∏ j : Fin n, restrictedNorm H.totalOp (cut (j.val + 1 + 1))
            (shiftedGroupOp H c (seq j.succ)) := by
      rw [Fin.prod_univ_succ]
      rfl
    have hsum_fin :
        (∑ j : Fin (n + 1),
          (2 : ℝ) ^ (j.val + 1) *
            (∏ i : Fin j.val,
              restrictedNorm H.totalOp (cut (i.val + 1))
                (shiftedGroupOp H c (seq ⟨i.val, lt_trans i.isLt j.isLt⟩))) *
            (H.ell 0 * H.ell (n + 1 - 1 - j.val) *
              Real.exp (-2 * H.lambda * (cut (j.val + 1) - cut j.val)))) =
        2 * (H.ell 0 * H.ell n * Real.exp (-2 * H.lambda * (cut 1 - cut 0))) +
        2 * restrictedNorm H.totalOp (cut 1) (shiftedGroupOp H c (seq 0)) *
          ∑ j : Fin n,
            (2 : ℝ) ^ (j.val + 1) *
              (∏ i : Fin j.val,
                restrictedNorm H.totalOp (cut (i.val + 1 + 1))
                  (shiftedGroupOp H c (seq (Fin.succ ⟨i.val, lt_trans i.isLt j.isLt⟩)))) *
              (H.ell 0 * H.ell (n - 1 - j.val) *
                Real.exp (-2 * H.lambda * (cut (j.val + 1 + 1) - cut (j.val + 1)))) := by
      rw [Fin.sum_univ_succ, Finset.mul_sum]
      congr 1
      · rw [Finset.prod_eq_one (fun i _ ↦ absurd i.isLt (by simp))]
        simp
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        have hprod_j :
            (∏ i : Fin (j.val + 1),
              restrictedNorm H.totalOp (cut (i.val + 1))
                (shiftedGroupOp H c (seq ⟨i.val, lt_trans i.isLt j.succ.isLt⟩))) =
            restrictedNorm H.totalOp (cut 1) (shiftedGroupOp H c (seq 0)) *
              ∏ i : Fin j.val,
                restrictedNorm H.totalOp (cut (i.val + 1 + 1))
                  (shiftedGroupOp H c (seq (Fin.succ ⟨i.val, lt_trans i.isLt j.isLt⟩))) := by
          rw [Fin.prod_univ_succ]
          rfl
        simp only [Fin.val_succ, Nat.add_sub_cancel]
        rw [hprod_j, pow_succ']
        have hsub : n - (j.val + 1) = n - 1 - j.val := by omega
        rw [hsub]
        ring
    have hS0 : 0 ≤ restrictedNorm H.totalOp (cut 1) (shiftedGroupOp H c (seq 0)) := by
      rw [restrictedNorm_eq]
      exact norm_nonneg _
    have hmain :
        2 * restrictedNorm H.totalOp (cut 1) (shiftedGroupOp H c (seq 0)) *
          restrictedNorm H.totalOp (cut 1)
            (nestedCommFin (shiftedGroupOp H c) (fun i ↦ seq i.succ) m) ≤
        (2 : ℝ) ^ (n + 1) *
          (∏ j : Fin (n + 1),
            restrictedNorm H.totalOp (cut (j.val + 1)) (shiftedGroupOp H c (seq j))) *
          restrictedNorm H.totalOp (cut (n + 1)) (shiftedGroupOp H c m) +
        2 * restrictedNorm H.totalOp (cut 1) (shiftedGroupOp H c (seq 0)) *
          ∑ j : Fin n,
            (2 : ℝ) ^ (j.val + 1) *
              (∏ i : Fin j.val,
                restrictedNorm H.totalOp (cut (i.val + 1 + 1))
                  (shiftedGroupOp H c (seq (Fin.succ ⟨i.val, lt_trans i.isLt j.isLt⟩)))) *
              (H.ell 0 * H.ell (n - 1 - j.val) *
                Real.exp (-2 * H.lambda * (cut (j.val + 1 + 1) - cut (j.val + 1)))) := by
      have h1 := mul_le_mul_of_nonneg_left hih (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) hS0)
      refine h1.trans_eq ?_
      rw [mul_add, hprod_fin, pow_succ']
      ring
    rw [hsum_fin]
    linarith

/-- Uniform-step specialization of `restrictedNorm_nestedCommFin_le_chain`:
for `1 ≤ n ≤ n₀`, cutoff step `\delta \ge 0`, final cutoff `\Delta_f = \Delta' + n_0 \delta`,
and uniform shifted group bound `D \ge \max_m \|H_m + c_m I\|_{\le \Delta_f}`,
`\|C_n\|_{\le \Delta'}` is bounded by `2^n D^{n+1}` plus the uniform-step leakage sum. -/
theorem restrictedNorm_nestedCommFin_le_uniform (H : LocalHamiltonian E V) (c : Fin H.M → ℝ)
    {n n₀ : ℕ} (hn : 1 ≤ n) (hnn₀ : n ≤ n₀) (seq : Fin n → Fin H.M) (m : Fin H.M)
    {Δ' δ D : ℝ} (hδ : 0 ≤ δ) (hD0 : 0 ≤ D)
    (hD : ∀ m' : Fin H.M,
      restrictedNorm H.totalOp (Δ' + (n₀ : ℝ) * δ) (shiftedGroupOp H c m') ≤ D) :
    restrictedNorm H.totalOp Δ' (nestedCommFin H.groupOp seq m) ≤
      (2 : ℝ) ^ n * D ^ (n + 1) +
        ∑ j : Fin n, (2 : ℝ) ^ (j.val + 1) * D ^ j.val *
          (H.ell 0 * H.ell (n - 1 - j.val) * Real.exp (-2 * H.lambda * δ)) := by
  let cut : ℕ → ℝ := fun k ↦ Δ' + (k : ℝ) * δ
  have hcut : Monotone cut := fun a b hab ↦ by
    dsimp only [cut]
    have hcast : (a : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hab
    nlinarith
  have hchain := restrictedNorm_nestedCommFin_le_chain H c seq m hcut
  have hcut0 : cut 0 = Δ' := by simp [cut]
  rw [hcut0, nestedCommFin_shiftedGroupOp H c hn seq m] at hchain
  have hle_D : ∀ {k : ℕ}, k ≤ n₀ → ∀ m' : Fin H.M,
      restrictedNorm H.totalOp (cut k) (shiftedGroupOp H c m') ≤ D := fun hk m' ↦
    (restrictedNorm_mono H.totalOp (hcut hk) _).trans (hD m')
  have hprod_le : ∀ {r : ℕ} (hr : r ≤ n₀) (f : Fin r → Fin H.M),
      (∏ i : Fin r, restrictedNorm H.totalOp (cut (i.val + 1)) (shiftedGroupOp H c (f i))) ≤
        D ^ r := by
    intro r
    induction r with
    | zero =>
      intro _ _
      simp
    | succ r ihr =>
      intro hr f
      rw [Fin.prod_univ_castSucc, pow_succ]
      refine mul_le_mul (ihr (by omega) (fun i ↦ f i.castSucc))
        (hle_D (by omega) (f (Fin.last r)))
        (by rw [restrictedNorm_eq]; exact norm_nonneg _)
        (pow_nonneg hD0 r)
  refine hchain.trans (add_le_add ?_ ?_)
  · have h1 := hprod_le hnn₀ seq
    have h2 := hle_D hnn₀ m
    have hprod_nn : 0 ≤ ∏ j : Fin n,
        restrictedNorm H.totalOp (cut (j.val + 1)) (shiftedGroupOp H c (seq j)) :=
      Finset.prod_nonneg fun j _ ↦ by rw [restrictedNorm_eq]; exact norm_nonneg _
    have h2_nn : 0 ≤ restrictedNorm H.totalOp (cut n) (shiftedGroupOp H c m) := by
      rw [restrictedNorm_eq]
      exact norm_nonneg _
    calc (2 : ℝ) ^ n *
            (∏ j : Fin n, restrictedNorm H.totalOp (cut (j.val + 1)) (shiftedGroupOp H c (seq j))) *
            restrictedNorm H.totalOp (cut n) (shiftedGroupOp H c m)
        ≤ (2 : ℝ) ^ n * D ^ n * D := by gcongr
      _ = (2 : ℝ) ^ n * D ^ (n + 1) := by rw [pow_succ]; ring
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    have hstep_diff : cut (j.val + 1) - cut j.val = δ := by
      simp only [cut, Nat.cast_add, Nat.cast_one]
      ring
    rw [hstep_diff]
    have h1 := hprod_le (by omega : j.val ≤ n₀)
      (fun i : Fin j.val ↦ seq ⟨i.val, lt_trans i.isLt j.isLt⟩)
    have he0 := H.ell_nonneg 0
    have hen := H.ell_nonneg (n - 1 - j.val)
    gcongr

end ChainResolution

/-! ### All-Orders Low-Energy Error Bounds (Main Eqs. (8)–(9), SM Eqs. (42)–(43)) -/

section AllOrdersBounds

/-- Factorial inequality `(n - 1 - j)! * j! ≤ (n + 1)!` for `j < n`. -/
private theorem factorial_mul_factorial_le_succ {n j : ℕ} (hj : j < n) :
    ((n - 1 - j).factorial : ℝ) * (j.factorial : ℝ) ≤ ((n + 1).factorial : ℝ) := by
  have h1 : (n - 1 - j).factorial ≤ (n + 1 - j).factorial := Nat.factorial_le (by omega)
  have h2 : (n + 1 - j).factorial * j.factorial ≤ (n + 1).factorial := by
    have hch := Nat.choose_mul_factorial_mul_factorial (show j ≤ n + 1 by omega)
    have hpos : 1 ≤ Nat.choose (n + 1) j := Nat.choose_pos (by omega)
    calc (n + 1 - j).factorial * j.factorial
        = 1 * (j.factorial * (n + 1 - j).factorial) := by ring
      _ ≤ Nat.choose (n + 1) j * (j.factorial * (n + 1 - j).factorial) :=
          Nat.mul_le_mul_right _ hpos
      _ = (n + 1).factorial := by linarith
  exact_mod_cast (Nat.mul_le_mul_right j.factorial h1).trans h2

/-- Factorial inequality `(p + 1)! * k! ≤ (p + 1 + k)!`. -/
private theorem factorial_mul_factorial_le_add (p k : ℕ) :
    ((p + 1).factorial : ℝ) * (k.factorial : ℝ) ≤ ((p + 1 + k).factorial : ℝ) := by
  have hch := Nat.choose_mul_factorial_mul_factorial (show p + 1 ≤ p + 1 + k by omega)
  have hpos : 1 ≤ Nat.choose (p + 1 + k) (p + 1) := Nat.choose_pos (by omega)
  have hsub : p + 1 + k - (p + 1) = k := by omega
  rw [hsub] at hch
  have hnat : (p + 1).factorial * k.factorial ≤ (p + 1 + k).factorial := by
    calc (p + 1).factorial * k.factorial
        = 1 * ((p + 1).factorial * k.factorial) := by ring
      _ ≤ Nat.choose (p + 1 + k) (p + 1) * ((p + 1).factorial * k.factorial) :=
          Nat.mul_le_mul_right _ hpos
      _ = (p + 1 + k).factorial := by linarith
  exact_mod_cast hnat

/-- Finite partial sum of the exponential series is bounded by `Real.exp x` for `x ≥ 0`. -/
private theorem sum_range_pow_div_factorial_le_exp {x : ℝ} (hx : 0 ≤ x) (N : ℕ) :
    ∑ k ∈ Finset.range N, x ^ k / (k.factorial : ℝ) ≤ Real.exp x := by
  have hhas : HasSum (fun k : ℕ ↦ x ^ k / (k.factorial : ℝ)) (Real.exp x) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa [div_eq_inv_mul] using NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) x
  exact (hhas.summable.sum_le_tsum (Finset.range N) (fun k _ ↦ by positivity)).trans_eq
    hhas.tsum_eq

/-- Leading retained-error prefactor `C_p(W) = \max(2, 2^p A^{p+1} e^{2A} / (p+1)!)`. -/
def retainedMainCoeff {M : ℕ} (W : ProductFormula M) (p : ℕ) : ℝ :=
  max 2 ((2 : ℝ) ^ p * W.weightNorm ^ (p + 1) * Real.exp (2 * W.weightNorm) /
    ((p + 1).factorial : ℝ))

/-- Positivity of `retainedMainCoeff`: always at least `2`. -/
theorem two_le_retainedMainCoeff {M : ℕ} (W : ProductFormula M) (p : ℕ) :
    2 ≤ retainedMainCoeff W p :=
  le_max_left _ _

/-- Intermediate commutator-resolution leakage prefactor (independent of `n₀`, `\Delta'`,
`\Delta_f`, and `D`):
`2 L^2 (e J)^2 (A s)^2 e^{2 A} / (1 - s \cdot \mathrm{leakageConvRate})`. -/
def intermediateLeakageCoeff (H : LocalHamiltonian E V) (W : ProductFormula H.M) (s : ℝ) : ℝ :=
  2 * (H.L : ℝ) ^ 2 * (Real.exp 1 * H.J) ^ 2 * (W.weightNorm * s) ^ 2 *
    Real.exp (2 * W.weightNorm) / (1 - s * leakageConvRate H W)

/-- Defining formula for `intermediateLeakageCoeff`. -/
theorem intermediateLeakageCoeff_eq (H : LocalHamiltonian E V) (W : ProductFormula H.M) (s : ℝ) :
    intermediateLeakageCoeff H W s =
      2 * (H.L : ℝ) ^ 2 * (Real.exp 1 * H.J) ^ 2 * (W.weightNorm * s) ^ 2 *
        Real.exp (2 * W.weightNorm) / (1 - s * leakageConvRate H W) := by rfl

/-- Nonnegativity of `intermediateLeakageCoeff` inside the convergence radius. -/
theorem intermediateLeakageCoeff_nonneg (H : LocalHamiltonian E V) (W : ProductFormula H.M)
    {s : ℝ} (hconv : s * leakageConvRate H W < 1) :
    0 ≤ intermediateLeakageCoeff H W s := by
  unfold intermediateLeakageCoeff
  have hden : 0 < 1 - s * leakageConvRate H W := by linarith
  positivity

/-- All-orders low-energy error bound for an arbitrary (possibly non-positive-semidefinite) local
Hamiltonian with real group shifts `c : Fin H.M → ℝ` (Supplemental Material Eq. (43)):
for any truncation order `n₀ ≥ p`, uniform step `\delta \ge 0`, cutoffs
`\Delta \le \Delta'` and `\Delta_f = \Delta' + n_0 \delta`, and
`D \ge \max_m \|H_m + c_m I\|_{\le \Delta_f}`,
`\varepsilon_\Delta(s)` is bounded by `C_p (s D)^{p+1}` plus the explicit order-`n₀` tail,
intermediate commutator leakage `e^{-2\lambda\delta}`, and product-formula leakage
`e^{-\lambda(\Delta' - \Delta - 2 R^{\mathcal{W}}(s))}`. -/
theorem lowEnergyError_shifted_allOrders_bound (H : LocalHamiltonian E V)
    (W : ProductFormula H.M) {p : ℕ} (hp : W.IsOrder H p) (c : Fin H.M → ℝ)
    {n₀ : ℕ} (hn₀ : p ≤ n₀) {s : ℝ} (hs0 : 0 ≤ s) (hconv : s * leakageConvRate H W < 1)
    {Δ Δ' δ D : ℝ} (hΔ : Δ ≤ Δ') (hδ : 0 ≤ δ) (hD0 : 0 ≤ D)
    (hD : ∀ m' : Fin H.M,
      restrictedNorm H.totalOp (Δ' + (n₀ : ℝ) * δ) (shiftedGroupOp H c m') ≤ D) :
    W.lowEnergyError H Δ s ≤
      retainedMainCoeff W p * (s * D) ^ (p + 1) +
      intermediateLeakageCoeff H W s * Real.exp (-2 * H.lambda * δ) +
      errorIntegralBound H W n₀ s +
      (1 + errorIntegralBound H W p s) *
        Real.exp (-H.lambda * (Δ' - Δ - 2 * W.leakageRadius H p s)) := by
  have hs1 := step_lt_one_of_convRate_lt_one H W hs0 hconv
  have htail_nn := errorIntegralBound_nonneg H W n₀ hs0 hs1
  have hpref_nn := errorIntegralBound_nonneg H W p hs0 hs1
  have hinter_nn := intermediateLeakageCoeff_nonneg H W hconv
  by_cases hsD : 1 ≤ s * D
  · -- When `s * D ≥ 1`, unitarity already gives `ε_Δ(s) ≤ 2 ≤ 2 (s D)^{p+1}`.
    have htriv : W.lowEnergyError H Δ s ≤ 2 := by
      rw [W.lowEnergyError_eq]
      calc ‖(W.eval H s - H.timeEvolution s) * lowEnergyProj H.totalOp Δ‖
          ≤ ‖W.eval H s - H.timeEvolution s‖ * ‖lowEnergyProj H.totalOp Δ‖ := norm_mul_le _ _
        _ ≤ (‖W.eval H s‖ + ‖H.timeEvolution s‖) * 1 :=
            mul_le_mul (norm_sub_le _ _) (norm_lowEnergyProj_le_one _ _) (norm_nonneg _)
              (by positivity)
        _ ≤ (1 + 1) * 1 := by
            gcongr
            · exact norm_le_one_of_mem_unitary (W.eval_mem_unitary H s)
            · exact norm_le_one_of_mem_unitary (H.timeEvolution_mem_unitary s)
        _ = 2 := by norm_num
    have hpow : 1 ≤ (s * D) ^ (p + 1) := one_le_pow₀ hsD
    have hC2 := two_le_retainedMainCoeff W p
    have h1 : 2 ≤ retainedMainCoeff W p * (s * D) ^ (p + 1) := by nlinarith
    have h2 : 0 ≤ intermediateLeakageCoeff H W s * Real.exp (-2 * H.lambda * δ) :=
      mul_nonneg hinter_nn (Real.exp_pos _).le
    have h3 : 0 ≤ (1 + errorIntegralBound H W p s) *
        Real.exp (-H.lambda * (Δ' - Δ - 2 * W.leakageRadius H p s)) :=
      mul_nonneg (by linarith) (Real.exp_pos _).le
    linarith
  · -- Main regime `0 ≤ s * D < 1`.
    have hsD_le : s * D ≤ 1 := le_of_not_ge hsD
    have hsD_nn : 0 ≤ s * D := mul_nonneg hs0 hD0
    have hbase := lowEnergyError_le_projected_sum_add_tail H W hp hn₀ hs0 hconv hΔ
    refine hbase.trans ?_
    have hproj_sum :
        (∑ n ∈ Finset.Ico p n₀, (s ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
          ∑ m : Fin H.M, ∑ seq : Fin n → Fin H.M,
            |W.fCoeff n seq m| * restrictedNorm H.totalOp Δ' (nestedCommFin H.groupOp seq m)) ≤
        retainedMainCoeff W p * (s * D) ^ (p + 1) +
        intermediateLeakageCoeff H W s * Real.exp (-2 * H.lambda * δ) := by
      have hstep_n : ∀ n ∈ Finset.Ico p n₀,
          (s ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
            (∑ m : Fin H.M, ∑ seq : Fin n → Fin H.M,
              |W.fCoeff n seq m| * restrictedNorm H.totalOp Δ' (nestedCommFin H.groupOp seq m)) ≤
          ((W.weightNorm * s) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
            ((2 : ℝ) ^ n * D ^ (n + 1) +
              ∑ j : Fin n, (2 : ℝ) ^ (j.val + 1) * D ^ j.val *
                (H.ell 0 * H.ell (n - 1 - j.val) * Real.exp (-2 * H.lambda * δ))) := by
        intro n hn
        have hpn : p ≤ n := (Finset.mem_Ico.mp hn).1
        have hnn₀_lt : n < n₀ := (Finset.mem_Ico.mp hn).2
        have hn1 : 1 ≤ n := le_trans hp.one_le hpn
        set B_n : ℝ := (2 : ℝ) ^ n * D ^ (n + 1) +
          ∑ j : Fin n, (2 : ℝ) ^ (j.val + 1) * D ^ j.val *
            (H.ell 0 * H.ell (n - 1 - j.val) * Real.exp (-2 * H.lambda * δ))
        have hBn_nn : 0 ≤ B_n := by
          refine add_nonneg (by positivity) (Finset.sum_nonneg fun j _ ↦ ?_)
          have h1 := H.ell_nonneg 0
          have h2 := H.ell_nonneg (n - 1 - j.val)
          positivity
        have hinner :
            (∑ m : Fin H.M, ∑ seq : Fin n → Fin H.M,
              |W.fCoeff n seq m| * restrictedNorm H.totalOp Δ' (nestedCommFin H.groupOp seq m)) ≤
            W.fWeightSum n * B_n := by
          rw [W.fWeightSum_eq, Finset.sum_mul]
          refine Finset.sum_le_sum fun m _ ↦ ?_
          rw [Finset.sum_mul]
          refine Finset.sum_le_sum fun seq _ ↦ mul_le_mul_of_nonneg_left
            (restrictedNorm_nestedCommFin_le_uniform H c hn1 hnn₀_lt.le seq m hδ hD0 hD)
            (abs_nonneg _)
        calc (s ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
                (∑ m : Fin H.M, ∑ seq : Fin n → Fin H.M,
                  |W.fCoeff n seq m| *
                    restrictedNorm H.totalOp Δ' (nestedCommFin H.groupOp seq m))
            ≤ (s ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) * (W.fWeightSum n * B_n) :=
              mul_le_mul_of_nonneg_left hinner (by positivity)
          _ ≤ (s ^ (n + 1) / ((n + 1 : ℕ) : ℝ)) *
                ((W.weightNorm ^ (n + 1) / (n.factorial : ℝ)) * B_n) := by
              have := fWeightSum_le W n
              gcongr
          _ = ((W.weightNorm * s) ^ (n + 1) / ((n + 1).factorial : ℝ)) * B_n := by
              rw [Nat.factorial_succ, Nat.cast_mul, mul_pow]
              ring
      refine (Finset.sum_le_sum hstep_n).trans ?_
      simp_rw [mul_add, Finset.sum_add_distrib]
      refine add_le_add ?_ ?_
      · -- Main retained sum over `p ≤ n < n₀`.
        have hsum_main :
            (∑ n ∈ Finset.Ico p n₀,
              ((W.weightNorm * s) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
                ((2 : ℝ) ^ n * D ^ (n + 1))) ≤
            ((2 : ℝ) ^ p * W.weightNorm ^ (p + 1) * Real.exp (2 * W.weightNorm) /
              ((p + 1).factorial : ℝ)) * (s * D) ^ (p + 1) := by
          rw [Finset.sum_Ico_eq_sum_range]
          have hterm : ∀ k ∈ Finset.range (n₀ - p),
              ((W.weightNorm * s) ^ (p + k + 1) / ((p + k + 1).factorial : ℝ)) *
                ((2 : ℝ) ^ (p + k) * D ^ (p + k + 1)) ≤
              ((2 : ℝ) ^ p * W.weightNorm ^ (p + 1) / ((p + 1).factorial : ℝ)) *
                (s * D) ^ (p + 1) * ((2 * W.weightNorm) ^ k / (k.factorial : ℝ)) := by
            intro k _
            have hpow_sd : (s * D) ^ (p + k + 1) ≤ (s * D) ^ (p + 1) := by
              have h1 : p + k + 1 = (p + 1) + k := by omega
              rw [h1, pow_add]
              exact mul_le_of_le_one_right (pow_nonneg hsD_nn _) (pow_le_one₀ hsD_nn hsD_le)
            have hfac_le : ((p + 1).factorial : ℝ) * (k.factorial : ℝ) ≤
                ((p + k + 1).factorial : ℝ) := by
              have h1 : p + k + 1 = p + 1 + k := by omega
              rw [h1]
              exact factorial_mul_factorial_le_add p k
            have hfac_pos : (0 : ℝ) < ((p + 1).factorial : ℝ) * (k.factorial : ℝ) := by positivity
            have hA := W.weightNorm_nonneg
            have hrew :
                ((W.weightNorm * s) ^ (p + k + 1) / ((p + k + 1).factorial : ℝ)) *
                  ((2 : ℝ) ^ (p + k) * D ^ (p + k + 1)) =
                ((2 : ℝ) ^ p * W.weightNorm ^ (p + 1) * (2 * W.weightNorm) ^ k *
                  (s * D) ^ (p + k + 1)) / ((p + k + 1).factorial : ℝ) := by
              have h1 : p + k + 1 = (p + 1) + k := by omega
              rw [mul_pow, mul_pow, pow_add, h1, pow_add, pow_add, pow_add]
              ring
            rw [hrew]
            calc ((2 : ℝ) ^ p * W.weightNorm ^ (p + 1) * (2 * W.weightNorm) ^ k *
                    (s * D) ^ (p + k + 1)) / ((p + k + 1).factorial : ℝ)
                ≤ ((2 : ℝ) ^ p * W.weightNorm ^ (p + 1) * (2 * W.weightNorm) ^ k *
                    (s * D) ^ (p + 1)) / (((p + 1).factorial : ℝ) * (k.factorial : ℝ)) := by
                  refine (div_le_div_of_nonneg_right
                    (mul_le_mul_of_nonneg_left hpow_sd (by positivity))
                    (by positivity)).trans ?_
                  exact div_le_div_of_nonneg_left (by positivity) hfac_pos hfac_le
              _ = ((2 : ℝ) ^ p * W.weightNorm ^ (p + 1) / ((p + 1).factorial : ℝ)) *
                    (s * D) ^ (p + 1) * ((2 * W.weightNorm) ^ k / (k.factorial : ℝ)) := by ring
          calc _ ≤ ∑ k ∈ Finset.range (n₀ - p),
                  ((2 : ℝ) ^ p * W.weightNorm ^ (p + 1) / ((p + 1).factorial : ℝ)) *
                    (s * D) ^ (p + 1) * ((2 * W.weightNorm) ^ k / (k.factorial : ℝ)) :=
                Finset.sum_le_sum hterm
            _ = ((2 : ℝ) ^ p * W.weightNorm ^ (p + 1) / ((p + 1).factorial : ℝ)) *
                  (s * D) ^ (p + 1) *
                  ∑ k ∈ Finset.range (n₀ - p), (2 * W.weightNorm) ^ k / (k.factorial : ℝ) :=
                (Finset.mul_sum ..).symm
            _ ≤ ((2 : ℝ) ^ p * W.weightNorm ^ (p + 1) / ((p + 1).factorial : ℝ)) *
                  (s * D) ^ (p + 1) * Real.exp (2 * W.weightNorm) := by
                have hA := W.weightNorm_nonneg
                exact mul_le_mul_of_nonneg_left
                  (sum_range_pow_div_factorial_le_exp (by linarith) (n₀ - p)) (by positivity)
            _ = ((2 : ℝ) ^ p * W.weightNorm ^ (p + 1) * Real.exp (2 * W.weightNorm) /
                  ((p + 1).factorial : ℝ)) * (s * D) ^ (p + 1) := by ring
        refine hsum_main.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg hsD_nn _))
      · -- Intermediate commutator leakage double sum over `p ≤ n < n₀` and `0 ≤ j < n`.
        set r : ℝ := s * leakageConvRate H W
        set P : ℝ := 2 * (H.L : ℝ) ^ 2 * (Real.exp 1 * H.J) ^ 2 * (W.weightNorm * s) ^ 2 *
          Real.exp (-2 * H.lambda * δ)
        have hP0 : 0 ≤ P := by positivity
        have hr0 : 0 ≤ r := mul_nonneg hs0 (leakageConvRate_nonneg H W)
        have hA := W.weightNorm_nonneg
        have hJ := H.J_pos.le
        have hu_le : W.weightNorm * s * (H.J * (H.k : ℝ) * (H.d : ℝ) * Real.exp 1) ≤ r := by
          simp only [r, leakageConvRate_eq]
          have hM : (0 : ℝ) ≤ (H.M : ℝ) := Nat.cast_nonneg _
          have hle_MA : W.weightNorm ≤ (H.M : ℝ) + W.weightNorm := by linarith
          calc W.weightNorm * s * (H.J * (H.k : ℝ) * (H.d : ℝ) * Real.exp 1)
              = s * (H.J * (H.k : ℝ) * (H.d : ℝ) * Real.exp 1) * W.weightNorm := by ring
            _ ≤ s * (H.J * (H.k : ℝ) * (H.d : ℝ) * Real.exp 1) * ((H.M : ℝ) + W.weightNorm) :=
                mul_le_mul_of_nonneg_left hle_MA (by positivity)
            _ = s * (H.J * (H.k : ℝ) * (H.d : ℝ) * Real.exp 1 * ((H.M : ℝ) + W.weightNorm)) := by
                ring
        -- Bound each `(n, j)` term by `P * ((2 A)^j / j!) * r^(n - 1 - j)`.
        have hterm_nj : ∀ n ∈ Finset.Ico p n₀, ∀ j : Fin n,
            ((W.weightNorm * s) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
              ((2 : ℝ) ^ (j.val + 1) * D ^ j.val *
                (H.ell 0 * H.ell (n - 1 - j.val) * Real.exp (-2 * H.lambda * δ))) ≤
            P * (((2 * W.weightNorm) ^ j.val / (j.val.factorial : ℝ)) * r ^ (n - 1 - j.val)) := by
          intro n _ j
          have hpow_As : (W.weightNorm * s) ^ (n + 1) =
              (W.weightNorm * s) ^ 2 * (W.weightNorm * s) ^ j.val *
                (W.weightNorm * s) ^ (n - 1 - j.val) := by
            rw [← pow_add, ← pow_add]
            congr 1
            omega
          have hfac := factorial_mul_factorial_le_succ j.isLt
          have hfac_div : (((n - 1 - j.val).factorial : ℝ) / ((n + 1).factorial : ℝ)) ≤
              1 / (j.val.factorial : ℝ) := by
            rw [div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos _))
              (Nat.cast_pos.mpr (Nat.factorial_pos _)), one_mul]
            exact hfac
          have hsd_j : (W.weightNorm * s) ^ j.val * D ^ j.val ≤ W.weightNorm ^ j.val := by
            have h1 : (W.weightNorm * s) ^ j.val * D ^ j.val =
                W.weightNorm ^ j.val * (s * D) ^ j.val := by
              rw [mul_pow, mul_pow]
              ring
            rw [h1]
            exact mul_le_of_le_one_right (pow_nonneg hA _) (pow_le_one₀ hsD_nn hsD_le)
          have hu_pow :
              (W.weightNorm * s) ^ (n - 1 - j.val) *
                (H.J * (H.k : ℝ) * (H.d : ℝ) * Real.exp 1) ^ (n - 1 - j.val) ≤
              r ^ (n - 1 - j.val) := by
            rw [← mul_pow]
            exact pow_le_pow_left₀ (by positivity) hu_le _
          have hell0 : H.ell 0 = (H.L : ℝ) * (Real.exp 1 * H.J) := by
            rw [H.ell_eq]
            simp
          rw [hell0, H.ell_eq, hpow_As, pow_succ' (2 : ℝ) j.val]
          have hrew :
              ((W.weightNorm * s) ^ 2 * (W.weightNorm * s) ^ j.val *
                  (W.weightNorm * s) ^ (n - 1 - j.val) / ((n + 1).factorial : ℝ)) *
                (2 * (2 : ℝ) ^ j.val * D ^ j.val *
                  ((H.L : ℝ) * (Real.exp 1 * H.J) *
                    ((H.L : ℝ) * ((n - 1 - j.val).factorial : ℝ) *
                      (H.J * (H.k : ℝ) * (H.d : ℝ) * Real.exp 1) ^ (n - 1 - j.val) *
                      (Real.exp 1 * H.J)) * Real.exp (-2 * H.lambda * δ))) =
              P * ((((n - 1 - j.val).factorial : ℝ) / ((n + 1).factorial : ℝ)) *
                ((2 : ℝ) ^ j.val * ((W.weightNorm * s) ^ j.val * D ^ j.val)) *
                ((W.weightNorm * s) ^ (n - 1 - j.val) *
                  (H.J * (H.k : ℝ) * (H.d : ℝ) * Real.exp 1) ^ (n - 1 - j.val))) := by
            simp only [P]
            ring
          rw [hrew]
          calc P * ((((n - 1 - j.val).factorial : ℝ) / ((n + 1).factorial : ℝ)) *
                  ((2 : ℝ) ^ j.val * ((W.weightNorm * s) ^ j.val * D ^ j.val)) *
                  ((W.weightNorm * s) ^ (n - 1 - j.val) *
                    (H.J * (H.k : ℝ) * (H.d : ℝ) * Real.exp 1) ^ (n - 1 - j.val)))
              ≤ P * ((1 / (j.val.factorial : ℝ)) * ((2 : ℝ) ^ j.val * W.weightNorm ^ j.val) *
                  r ^ (n - 1 - j.val)) := by
                gcongr
            _ = P * (((2 * W.weightNorm) ^ j.val / (j.val.factorial : ℝ)) *
                  r ^ (n - 1 - j.val)) := by
                rw [mul_pow]
                ring
        have hstep1 :
            (∑ n ∈ Finset.Ico p n₀,
              ((W.weightNorm * s) ^ (n + 1) / ((n + 1).factorial : ℝ)) *
                ∑ j : Fin n, (2 : ℝ) ^ (j.val + 1) * D ^ j.val *
                  (H.ell 0 * H.ell (n - 1 - j.val) * Real.exp (-2 * H.lambda * δ))) ≤
            P * ∑ n ∈ Finset.Ico p n₀, ∑ j ∈ Finset.range n,
              ((2 * W.weightNorm) ^ j / (j.factorial : ℝ)) * r ^ (n - 1 - j) := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun n hn ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum]
          refine (Finset.sum_le_sum fun j _ ↦ hterm_nj n hn j).trans_eq ?_
          exact Fin.sum_univ_eq_sum_range
            (fun j ↦ P * (((2 * W.weightNorm) ^ j / (j.factorial : ℝ)) * r ^ (n - 1 - j))) n
        -- Reindex `(n, j) ↦ (j, n - 1 - j)` into `(range n₀) × (range n₀)`.
        have hdouble :
            (∑ n ∈ Finset.Ico p n₀, ∑ j ∈ Finset.range n,
              ((2 * W.weightNorm) ^ j / (j.factorial : ℝ)) * r ^ (n - 1 - j)) ≤
            (∑ j ∈ Finset.range n₀, (2 * W.weightNorm) ^ j / (j.factorial : ℝ)) *
              (∑ m ∈ Finset.range n₀, r ^ m) := by
          rw [Finset.sum_mul_sum, ← Finset.sum_product']
          have hsigma :
              (∑ n ∈ Finset.Ico p n₀, ∑ j ∈ Finset.range n,
                ((2 * W.weightNorm) ^ j / (j.factorial : ℝ)) * r ^ (n - 1 - j)) =
              ∑ x ∈ (Finset.Ico p n₀).sigma (fun n ↦ Finset.range n),
                ((2 * W.weightNorm) ^ x.2 / (x.2.factorial : ℝ)) * r ^ (x.1 - 1 - x.2) :=
            (Finset.sum_sigma (Finset.Ico p n₀) (fun n ↦ Finset.range n)
              (fun x : Σ _ : ℕ, ℕ ↦
                ((2 * W.weightNorm) ^ x.2 / (x.2.factorial : ℝ)) * r ^ (x.1 - 1 - x.2))).symm
          rw [hsigma]
          have hinj : Set.InjOn (fun x : Σ _ : ℕ, ℕ ↦ (x.2, x.1 - 1 - x.2))
              ↑((Finset.Ico p n₀).sigma fun n ↦ Finset.range n) := by
            intro x hx y hy hxy
            simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range]
              at hx hy
            have h2 : x.2 = y.2 := congrArg Prod.fst hxy
            have h1 : x.1 - 1 - x.2 = y.1 - 1 - y.2 := congrArg Prod.snd hxy
            have hx1 : x.1 = y.1 := by omega
            rcases x with ⟨x1, x2⟩
            rcases y with ⟨y1, y2⟩
            dsimp at hx1 h2
            subst hx1; subst h2; rfl
          have himg : ((Finset.Ico p n₀).sigma fun n ↦ Finset.range n).image
              (fun x : Σ _ : ℕ, ℕ ↦ (x.2, x.1 - 1 - x.2)) ⊆
              Finset.range n₀ ×ˢ Finset.range n₀ := by
            intro q hq
            rw [Finset.mem_image] at hq
            obtain ⟨x, hx, rfl⟩ := hq
            simp only [Finset.mem_sigma, Finset.mem_Ico, Finset.mem_range] at hx
            simp only [Finset.mem_product, Finset.mem_range]
            omega
          have hsum_img :
              (∑ x ∈ (Finset.Ico p n₀).sigma fun n ↦ Finset.range n,
                ((2 * W.weightNorm) ^ x.2 / (x.2.factorial : ℝ)) * r ^ (x.1 - 1 - x.2)) =
              ∑ q ∈ ((Finset.Ico p n₀).sigma fun n ↦ Finset.range n).image
                  (fun x : Σ _ : ℕ, ℕ ↦ (x.2, x.1 - 1 - x.2)),
                ((2 * W.weightNorm) ^ q.1 / (q.1.factorial : ℝ)) * r ^ q.2 :=
            (Finset.sum_image
              (f := fun q : ℕ × ℕ ↦ ((2 * W.weightNorm) ^ q.1 / (q.1.factorial : ℝ)) * r ^ q.2)
              fun x hx y hy hxy ↦ hinj hx hy hxy).symm
          rw [hsum_img]
          refine Finset.sum_le_sum_of_subset_of_nonneg himg fun q _ _ ↦ by positivity
        have hgeom_sum : ∑ m ∈ Finset.range n₀, r ^ m ≤ 1 / (1 - r) := by
          have hsum_g := summable_geometric_of_lt_one hr0 hconv
          have htsum := tsum_geometric_of_lt_one hr0 hconv
          calc ∑ m ∈ Finset.range n₀, r ^ m
              ≤ ∑' m : ℕ, r ^ m := hsum_g.sum_le_tsum (Finset.range n₀) fun m _ ↦ pow_nonneg hr0 m
            _ = (1 - r)⁻¹ := htsum
            _ = 1 / (1 - r) := (one_div _).symm
        calc _ ≤ P * ((∑ j ∈ Finset.range n₀, (2 * W.weightNorm) ^ j / (j.factorial : ℝ)) *
                (∑ m ∈ Finset.range n₀, r ^ m)) :=
              hstep1.trans (mul_le_mul_of_nonneg_left hdouble hP0)
          _ ≤ P * (Real.exp (2 * W.weightNorm) * (1 / (1 - r))) := by
              refine mul_le_mul_of_nonneg_left ?_ hP0
              exact mul_le_mul (sum_range_pow_div_factorial_le_exp (by linarith) n₀) hgeom_sum
                (Finset.sum_nonneg fun m _ ↦ pow_nonneg hr0 m) (Real.exp_pos _).le
          _ = intermediateLeakageCoeff H W s * Real.exp (-2 * H.lambda * δ) := by
              simp only [P, intermediateLeakageCoeff, r]
              ring
    linarith

/-- All-orders low-energy error bound for a positive-semidefinite local Hamiltonian
(`H_m \ge 0` for all `m`, Section II Eq. (9) & Supplemental Material Eq. (42)):
for `0 \le \Delta \le \Delta'`, `\delta \ge 0`, `n_0 \ge p`, and `\Delta_f = \Delta' + n_0 \delta`,
`\varepsilon_\Delta(s)` is bounded by `C_p (s \Delta_f)^{p+1}` plus explicit tail and exponential
leakage terms. -/
theorem lowEnergyError_posSemidef_allOrders_bound (H : LocalHamiltonian E V)
    (W : ProductFormula H.M) (hpos : H.IsPosSemidefGroups) {p : ℕ} (hp : W.IsOrder H p)
    {n₀ : ℕ} (hn₀ : p ≤ n₀) {s : ℝ} (hs0 : 0 ≤ s) (hconv : s * leakageConvRate H W < 1)
    {Δ Δ' δ : ℝ} (hΔ0 : 0 ≤ Δ) (hΔ : Δ ≤ Δ') (hδ : 0 ≤ δ) :
    W.lowEnergyError H Δ s ≤
      retainedMainCoeff W p * (s * (Δ' + (n₀ : ℝ) * δ)) ^ (p + 1) +
      intermediateLeakageCoeff H W s * Real.exp (-2 * H.lambda * δ) +
      errorIntegralBound H W n₀ s +
      (1 + errorIntegralBound H W p s) *
        Real.exp (-H.lambda * (Δ' - Δ - 2 * W.leakageRadius H p s)) := by
  have hΔf0 : 0 ≤ Δ' + (n₀ : ℝ) * δ := by
    have : (0 : ℝ) ≤ (n₀ : ℝ) * δ := mul_nonneg (Nat.cast_nonneg _) hδ
    linarith
  refine lowEnergyError_shifted_allOrders_bound H W hp (fun _ ↦ 0) hn₀ hs0 hconv hΔ hδ hΔf0 ?_
  intro m'
  rw [shiftedGroupOp_eq]
  simpa using H.restrictedNorm_groupOp_le_of_isPositive hpos m' hΔf0

/-- Explicit polylogarithmic-cutoff low-energy error bound for positive-semidefinite grouped
Hamiltonians (Section II Eqs. (8)–(9), Supplemental Material Eq. (42)):
for any target tolerance `\vartheta > 0` and any step size `s \ge 0` with
`s \cdot \mathrm{leakageConvRate} \le 1 / 2`, there exists an explicit final cutoff
`\Delta_f = \Delta + 2 R^{\mathcal{W}}(s) + \mathcal{O}(\log^2(L/\vartheta))` such that
`\varepsilon_\Delta(s) \le C_p (s \Delta_f)^{p+1} + 3 \vartheta`. -/
theorem lowEnergyError_posSemidef_polylog_bound (H : LocalHamiltonian E V)
    (W : ProductFormula H.M) (hpos : H.IsPosSemidefGroups) {p : ℕ} (hp : W.IsOrder H p)
    {s : ℝ} (hs0 : 0 ≤ s) (hs_half : s * leakageConvRate H W ≤ 1 / 2)
    {Δ ϑ : ℝ} (hΔ0 : 0 ≤ Δ) (hϑ : 0 < ϑ) :
    let K_leak : ℝ := max 1 (1 + errorIntegralBound H W p s)
    let K_inter : ℝ := max 1 (intermediateLeakageCoeff H W s)
    let K_tail : ℝ := max 1 (2 * (H.L : ℝ) * W.weightNorm * H.J * s)
    let Δ' : ℝ := Δ + 2 * W.leakageRadius H p s + max 0 (Real.log (K_leak / ϑ) / H.lambda)
    let δ : ℝ := max 0 (Real.log (K_inter / ϑ) / (2 * H.lambda))
    let n₀ : ℕ := max p (Nat.ceil (max 0 (Real.log (K_tail / ϑ) / Real.log 2)))
    W.lowEnergyError H Δ s ≤
      retainedMainCoeff W p * (s * (Δ' + (n₀ : ℝ) * δ)) ^ (p + 1) + 3 * ϑ := by
  intro K_leak K_inter K_tail Δ' δ n₀
  have hconv : s * leakageConvRate H W < 1 := by linarith
  have hs1 := step_lt_one_of_convRate_lt_one H W hs0 hconv
  have hs_step_half : s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J ≤ 1 / 2 := by
    have h1 : 1 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hle : s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J ≤ s * leakageConvRate H W := by
      rw [leakageConvRate_eq]
      have hM : (0 : ℝ) ≤ (H.M : ℝ) := Nat.cast_nonneg _
      have hA : 0 ≤ W.weightNorm := W.weightNorm_nonneg
      have hJ : 0 ≤ H.J := H.J_pos.le
      have hk : (0 : ℝ) ≤ (H.k : ℝ) := Nat.cast_nonneg _
      have hd : (0 : ℝ) ≤ (H.d : ℝ) := Nat.cast_nonneg _
      have hMA : W.weightNorm ≤ (H.M : ℝ) + W.weightNorm := by linarith
      have heA : W.weightNorm ≤ Real.exp 1 * ((H.M : ℝ) + W.weightNorm) :=
        hMA.trans (le_mul_of_one_le_left (by linarith) h1)
      calc s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J
          = (s * H.J * (H.k : ℝ) * (H.d : ℝ)) * W.weightNorm := by ring
        _ ≤ (s * H.J * (H.k : ℝ) * (H.d : ℝ)) * (Real.exp 1 * ((H.M : ℝ) + W.weightNorm)) :=
            mul_le_mul_of_nonneg_left heA (by positivity)
        _ = s * (H.J * (H.k : ℝ) * (H.d : ℝ) * Real.exp 1 * ((H.M : ℝ) + W.weightNorm)) := by ring
    linarith
  have hR0 := W.leakageRadius_nonneg H p hs0
  have hlam := H.lambda_pos
  have hKle_pos : 0 < K_leak := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKi_pos : 0 < K_inter := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hKt_pos : 0 < K_tail := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hΔle : Δ ≤ Δ' := by
    have hmax0 : 0 ≤ max 0 (Real.log (K_leak / ϑ) / H.lambda) := le_max_left _ _
    dsimp only [Δ']
    linarith
  have hn₀_ge : p ≤ n₀ := le_max_left _ _
  have hδ0 : 0 ≤ δ := le_max_left _ _
  have hbase := lowEnergyError_posSemidef_allOrders_bound H W hpos hp hn₀_ge
    hs0 hconv hΔ0 hΔle hδ0
  -- Term 1: Product-formula leakage ≤ ϑ.
  have hT1 : (1 + errorIntegralBound H W p s) *
      Real.exp (-H.lambda * (Δ' - Δ - 2 * W.leakageRadius H p s)) ≤ ϑ := by
    have harg : -H.lambda * (Δ' - Δ - 2 * W.leakageRadius H p s) ≤ -Real.log (K_leak / ϑ) := by
      have hge : Real.log (K_leak / ϑ) / H.lambda ≤
          max 0 (Real.log (K_leak / ϑ) / H.lambda) := le_max_right _ _
      have h1 : H.lambda * (Real.log (K_leak / ϑ) / H.lambda) = Real.log (K_leak / ϑ) :=
        mul_div_cancel₀ _ hlam.ne'
      have h2 := mul_le_mul_of_nonneg_left hge hlam.le
      dsimp only [Δ']
      linarith
    have hexp : Real.exp (-H.lambda * (Δ' - Δ - 2 * W.leakageRadius H p s)) ≤ ϑ / K_leak := by
      calc Real.exp (-H.lambda * (Δ' - Δ - 2 * W.leakageRadius H p s))
          ≤ Real.exp (-Real.log (K_leak / ϑ)) := Real.exp_le_exp.mpr harg
        _ = ϑ / K_leak := by rw [Real.exp_neg, Real.exp_log (div_pos hKle_pos hϑ), inv_div]
    have h1 : 1 + errorIntegralBound H W p s ≤ K_leak := le_max_right _ _
    calc (1 + errorIntegralBound H W p s) *
            Real.exp (-H.lambda * (Δ' - Δ - 2 * W.leakageRadius H p s))
        ≤ K_leak * (ϑ / K_leak) :=
          mul_le_mul h1 hexp (Real.exp_pos _).le hKle_pos.le
      _ = ϑ := mul_div_cancel₀ ϑ hKle_pos.ne'
  -- Term 2: Intermediate commutator leakage ≤ ϑ.
  have hT2 : intermediateLeakageCoeff H W s * Real.exp (-2 * H.lambda * δ) ≤ ϑ := by
    have hexp : Real.exp (-2 * H.lambda * δ) ≤ ϑ / K_inter := by
      have hδ_ge : Real.log (K_inter / ϑ) / (2 * H.lambda) ≤ δ := le_max_right _ _
      have harg : -2 * H.lambda * δ ≤ -Real.log (K_inter / ϑ) := by
        have h1 : 2 * H.lambda * (Real.log (K_inter / ϑ) / (2 * H.lambda)) =
            Real.log (K_inter / ϑ) := by field_simp [hlam.ne']
        have h2 := mul_le_mul_of_nonneg_left hδ_ge (show 0 ≤ 2 * H.lambda by linarith)
        linarith
      calc Real.exp (-2 * H.lambda * δ)
          ≤ Real.exp (-Real.log (K_inter / ϑ)) := Real.exp_le_exp.mpr harg
        _ = ϑ / K_inter := by rw [Real.exp_neg, Real.exp_log (div_pos hKi_pos hϑ), inv_div]
    have h1 : intermediateLeakageCoeff H W s ≤ K_inter := le_max_right _ _
    calc intermediateLeakageCoeff H W s * Real.exp (-2 * H.lambda * δ)
        ≤ K_inter * (ϑ / K_inter) :=
          mul_le_mul h1 hexp (Real.exp_pos _).le hKi_pos.le
      _ = ϑ := mul_div_cancel₀ ϑ hKi_pos.ne'
  -- Term 3: Order-n₀ tail ≤ ϑ.
  have hT3 : errorIntegralBound H W n₀ s ≤ ϑ := by
    rw [errorIntegralBound_eq]
    set r_s : ℝ := s * W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J
    have hr_nn : 0 ≤ r_s := by
      have hA := W.weightNorm_nonneg
      have hJ := H.J_pos.le
      positivity
    have hden_ge : (1 / 2 : ℝ) ≤ ((n₀ + 1 : ℕ) : ℝ) * (1 - r_s) := by
      have h1 : (1 : ℝ) ≤ ((n₀ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos n₀
      have h2 : (1 / 2 : ℝ) ≤ 1 - r_s := by linarith
      nlinarith
    have hnum_eq :
        (H.L : ℝ) * W.weightNorm * H.J *
          (W.weightNorm * (H.k : ℝ) * (H.d : ℝ) * H.J) ^ n₀ * s ^ (n₀ + 1) =
        ((H.L : ℝ) * W.weightNorm * H.J * s) * r_s ^ n₀ := by
      simp only [r_s]
      rw [pow_succ', mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow]
      ring
    rw [hnum_eq]
    have hr_pow : r_s ^ n₀ ≤ (1 / 2 : ℝ) ^ n₀ := pow_le_pow_left₀ hr_nn hs_step_half n₀
    have hhalf_le : (1 / 2 : ℝ) ^ n₀ ≤ ϑ / K_tail := by
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hn0_ge : Real.log (K_tail / ϑ) / Real.log 2 ≤ (n₀ : ℝ) := by
        have h1 : Real.log (K_tail / ϑ) / Real.log 2 ≤
            max 0 (Real.log (K_tail / ϑ) / Real.log 2) := le_max_right _ _
        have h2 : max 0 (Real.log (K_tail / ϑ) / Real.log 2) ≤
            (Nat.ceil (max 0 (Real.log (K_tail / ϑ) / Real.log 2)) : ℝ) := Nat.le_ceil _
        have h3 : (Nat.ceil (max 0 (Real.log (K_tail / ϑ) / Real.log 2)) : ℝ) ≤ (n₀ : ℝ) :=
          Nat.cast_le.mpr (le_max_right _ _)
        linarith
      have hmul : Real.log (K_tail / ϑ) ≤ (n₀ : ℝ) * Real.log 2 := by
        have := mul_le_mul_of_nonneg_right hn0_ge hlog2.le
        rwa [div_mul_cancel₀ _ hlog2.ne'] at this
      have hexp : K_tail / ϑ ≤ (2 : ℝ) ^ n₀ := by
        calc K_tail / ϑ = Real.exp (Real.log (K_tail / ϑ)) :=
              (Real.exp_log (div_pos hKt_pos hϑ)).symm
          _ ≤ Real.exp ((n₀ : ℝ) * Real.log 2) := Real.exp_le_exp.mpr hmul
          _ = (2 : ℝ) ^ n₀ := by rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
      have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ n₀ := by positivity
      rw [one_div, inv_pow, inv_le_comm₀ h2pow_pos (div_pos hϑ hKt_pos), inv_div]
      exact hexp
    calc ((H.L : ℝ) * W.weightNorm * H.J * s) * r_s ^ n₀ /
            (((n₀ + 1 : ℕ) : ℝ) * (1 - r_s))
        ≤ ((H.L : ℝ) * W.weightNorm * H.J * s) * (1 / 2 : ℝ) ^ n₀ / (1 / 2 : ℝ) := by
          have hA := W.weightNorm_nonneg
          have hJ := H.J_pos.le
          refine (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_left hr_pow (by positivity)) (by linarith)).trans ?_
          exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hden_ge
      _ = (2 * (H.L : ℝ) * W.weightNorm * H.J * s) * (1 / 2 : ℝ) ^ n₀ := by ring
      _ ≤ K_tail * (ϑ / K_tail) :=
          mul_le_mul (le_max_right _ _) hhalf_le (by positivity) hKt_pos.le
      _ = ϑ := mul_div_cancel₀ ϑ hKt_pos.ne'
  linarith

end AllOrdersBounds

end Papers.arxiv_2402_10362
