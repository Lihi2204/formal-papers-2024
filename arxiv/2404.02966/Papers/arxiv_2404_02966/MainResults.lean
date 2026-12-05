module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kunal Sharma, Minh C. Tran, "Hamiltonian
   Simulation in the Interaction Picture Using the Magnus Expansion", arXiv:2404.02966,
   https://arxiv.org/abs/2404.02966. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2404_02966.MagnusStructure
public import Papers.arxiv_2404_02966.MagnusError
public import Papers.arxiv_2404_02966.MagnusConvergence
public import Papers.arxiv_2404_02966.Trotter
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Main Results: Tight Magnus Truncation Error and Interaction-Picture Simulation (Section 3)

This module proves the main results of Section 3 of `arXiv:2404.02966`:

* **Theorem 1** (`thm_magnus_truncation_error`, `thm:magnus-truncation-error`, main.tex:L247):
  for any geometrically local Hamiltonian `A` (interaction range `χ ≥ 1`) and `k`-local
  Hamiltonian `B` (`k ≥ 1`) with effective interaction degree `d`, the `q`-th order truncated
  Magnus error satisfies `‖U_{BI}(t) - exp(Ω̄_q(t))‖ ≤ C(χ, k, q, T) * n * (α d t)^{q + 1}`
  uniformly for `t ∈ [0, T]` and `α d t ≤ 1`, reducing the system-size dependence from
  `O(n^{q + 1})` to `O(n)`.
* **Light-cone and local-Magnus approximations** (`norm_magnusTerm_one_sub_lightCone`,
  main.tex:L287; `approx_truncatedMagnus_geometrically_local`, main.tex:L295, L301):
  approximating `Ω̄_q(t)` by a skew-Hermitian sum `Ω̄_loc = ∑ i ∈ Lattice n, Ω_{loc, i}` of `n`
  terms each supported on at most `q + R` qubits, with `Ω̄_loc ∈ H(c_q, 2^{q+1} χ, q, α t)` and
  error `O(n α t e^{-R / (8 χ)})`.
* **Multi-step interaction-picture simulation & product-formula bounds**
  (`norm_timeEvol_sub_interaction_step_pow`, main.tex:L223, L311–319;
  `norm_timeEvol_sub_interaction_double_step_pow`, main.tex:L345–360; concrete `p = 1, 2` Trotter
  instantiations `norm_exp_skew_sum_sub_trotterFirst` and `norm_exp_skew_sum_sub_trotterSecond`).
* **Pauli decomposition count & polynomial complexity scaling** (`pauli_expansion_local_magnus`,
  main.tex:L331; `pauli_count_poly_of_log_R`, main.tex:L332–333, verbatim `γ = 8 χ log 4`).
* **Joint non-vacuity witness** on the non-commuting 2-qubit XY model `A = Z_0 + (1/2) Z_1`,
  `B = X_0 X_1` (`xyTwoQubit_noncomm`, `xyTwoQubit_thm1_witness`,
  `xyTwoQubit_localMagnus_witness`).

## Main definitions

* `Papers.arxiv_2404_02966.magnusTruncationConst`: explicit `(χ, k, q, T)`-only constant for
  Theorem 1 (`thm_magnus_truncation_error`).
* `lightConeMagnusOne`: explicit `q = 1` light-cone truncated Magnus operator (main.tex:L282).
* `localMagnusConcC`, `localMagnusErrC`: explicit concentration and error constants for the
  `q`-th order local truncated Magnus operator `Ω̄_loc(t)` (main.tex:L295, L301).

## Main results

* `thm_magnus_truncation_error`, `thm_magnus_truncation_error_exp_magnusSum`: Theorem 1
  (main.tex:L247).
* `norm_magnusTerm_one_sub_lightCone`: `q = 1` light-cone error bound (main.tex:L287).
* `approx_truncatedMagnus_geometrically_local`: general-`q` local truncated Magnus approximation
  (main.tex:L295, L301).
* `norm_timeEvol_sub_interaction_step_pow`, `norm_timeEvol_sub_interaction_double_step_pow`:
  multi-step interaction-picture simulation error bounds (main.tex:L311–319, L345–360).
* `pauli_expansion_local_magnus`, `pauli_count_poly_of_log_R`: Pauli term count `≤ n * 4^{q + R}`
  and polynomial bound with `γ = 8 χ log 4` (main.tex:L331–333).
-/

public section

noncomputable section

open Complex Matrix Filter Topology intervalIntegral
open scoped Matrix.Norms.L2Operator

namespace Papers.arxiv_2404_02966

section LocalEmbeddingAndEvolutionHelpers

/-- Every geometrically local Hamiltonian with interaction range `χ` on `n` qubits is
`(2 χ + 1)`-local with effective interaction degree at most `2 χ + 1`. -/
theorem isKLocal_of_isGeometricallyLocal {n χ : ℕ} {B : QubitOp n}
    (hB : IsGeometricallyLocal n χ B) :
    IsKLocal n (2 * χ + 1) (2 * (χ : ℝ) + 1) B := by
  classical
  rcases isGeometricallyLocal_iff.mp hB with ⟨S, hB_term, rfl, hprop⟩
  have hS_sub_ball : ∀ i ∈ Lattice n, S i ⊆ ball n i χ := fun i hi x hx =>
    mem_ball.mpr ⟨Finset.mem_range.mp ((hprop i hi).2.2.1 hx),
      Nat.dist_comm x i ▸ (hprop i hi).2.2.2.2.1 x hx i (hprop i hi).2.2.2.1⟩
  have hS_card : ∀ i ∈ Lattice n, (S i).card ≤ 2 * χ + 1 := fun i hi =>
    (Finset.card_le_card (hS_sub_ball i hi)).trans (card_ball_le n i χ)
  let B_X : Finset ℕ → QubitOp n := fun X =>
    ∑ i ∈ (Lattice n).filter (fun i => S i = X), hB_term i
  refine isKLocal_iff.mpr ⟨B_X, ?_, ?_, fun X hX => ⟨?_, ?_, ?_⟩, fun j hj => ?_⟩
  · symm
    exact Finset.sum_fiberwise_of_maps_to
      (fun i hi => Finset.mem_powerset.mpr (hprop i hi).2.2.1) hB_term
  · dsimp only [B_X]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_filter] at hi
    exact absurd (hi.2 ▸ (hprop i hi.1).2.2.2.1) (Finset.notMem_empty i)
  · dsimp only [B_X]
    rw [Matrix.IsHermitian, conjTranspose_sum]
    exact Finset.sum_congr rfl fun i hi => (hprop i (Finset.mem_filter.mp hi).1).1
  · dsimp only [B_X]
    refine supportedOn_sum (Finset.mem_powerset.mp hX) fun i hi => ?_
    rw [Finset.mem_filter] at hi
    rw [← hi.2]
    exact (hprop i hi.1).2.2.2.2.2
  · intro hlt
    dsimp only [B_X]
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_filter] at hi
    have hle := hS_card i hi.1
    rw [hi.2] at hle
    omega
  · calc ∑ X ∈ (Lattice n).powerset with j ∈ X, ‖B_X X‖
        ≤ ∑ X ∈ (Lattice n).powerset with j ∈ X,
            ∑ i ∈ (Lattice n).filter (fun i => S i = X), ‖hB_term i‖ :=
          Finset.sum_le_sum fun X _ => norm_sum_le _ _
      _ = ∑ i ∈ (Lattice n).filter (fun i => j ∈ S i), ‖hB_term i‖ := by
          have hfib := Finset.sum_fiberwise_of_maps_to
            (s := (Lattice n).filter (fun i => j ∈ S i))
            (t := (Lattice n).powerset.filter (fun X => j ∈ X))
            (g := S)
            (fun i hi => by
              rw [Finset.mem_filter] at hi ⊢
              exact ⟨Finset.mem_powerset.mpr (hprop i hi.1).2.2.1, hi.2⟩)
            (fun i => ‖hB_term i‖)
          rw [← hfib]
          refine Finset.sum_congr rfl fun X hX => ?_
          have hjX : j ∈ X := (Finset.mem_filter.mp hX).2
          congr 1
          ext i
          simp only [Finset.mem_filter]
          exact ⟨fun ⟨hi, hSi⟩ => ⟨⟨hi, hSi ▸ hjX⟩, hSi⟩, fun ⟨⟨hi, _⟩, hSi⟩ => ⟨hi, hSi⟩⟩
      _ ≤ ∑ _i ∈ (Lattice n).filter (fun i => j ∈ S i), (1 : ℝ) :=
          Finset.sum_le_sum fun i hi => (hprop i (Finset.mem_filter.mp hi).1).2.1
      _ = (((Lattice n).filter (fun i => j ∈ S i)).card : ℝ) := by simp
      _ ≤ ((ball n j χ).card : ℝ) := by
          exact_mod_cast Finset.card_le_card (fun i hi => by
            rw [Finset.mem_filter] at hi
            refine mem_ball.mpr ⟨Finset.mem_range.mp hi.1, ?_⟩
            exact (hprop i hi.1).2.2.2.2.1 j hi.2 i (hprop i hi.1).2.2.2.1)
      _ ≤ 2 * (χ : ℝ) + 1 := by exact_mod_cast card_ball_le n j χ

/-- Power identity `(e^{-i H s})^r = e^{-i H (r s)}`. -/
lemma timeEvol_pow {n : ℕ} (H : QubitOp n) (s : ℝ) (r : ℕ) :
    timeEvol H s ^ r = timeEvol H ((r : ℝ) * s) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ, ih, ← timeEvol_add, Nat.cast_succ, add_mul, one_mul]

/-- Dividing total evolution time `t` into `r ≥ 1` equal steps:
`timeEvol H t = (timeEvol H (t / r))^r`. -/
lemma timeEvol_eq_pow_div {n : ℕ} (H : QubitOp n) (t : ℝ) {r : ℕ} (hr : 1 ≤ r) :
    timeEvol H t = timeEvol H (t / (r : ℝ)) ^ r := by
  have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (show r ≠ 0 by omega)
  rw [timeEvol_pow, mul_div_cancel₀ t hr_ne]

end LocalEmbeddingAndEvolutionHelpers

section TheoremOneMagnusTruncation

/-- Explicit `(χ, k, q, T)`-dependent constant (independent of `n, A, B, α, d, t`) in
Theorem 1 (`thm:magnus-truncation-error`, main.tex:L247). -/
def magnusTruncationConst (χ k q : ℕ) (T : ℝ) : ℝ :=
  let Cq := magnusConcC χ k T q
  let Kq := magnusConcK χ q
  let Cbar := Cq * (q : ℝ)
  ((∑ j ∈ Finset.Icc 1 q,
      ((1 : ℝ) / ((q - j + 2).factorial : ℝ)) *
        (adPowC Cbar Kq (q * k) (j * k) (q - j + 1)) ^ ((q - j + 1) * (q * k) + j * k) *
        (2 ^ (q - j + 1) * Kq + 1) ^ ((q - j + 1) * (q * k) + j * k)) +
   (∑ j ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (q - j + 1),
      ((1 : ℝ) / ((r + 1).factorial : ℝ)) *
        ∑ m ∈ Finset.Icc (q - j + 1) (r * q),
          (nestedCommC Cq Kq k j (r * q) r) ^ ((m + j) * k) *
            (2 ^ r * Kq + 1) ^ ((m + j) * k) * (max (r * q) 1 : ℝ) ^ r)) / ((q + 1 : ℕ) : ℝ)

/-- Positivity of `magnusTruncationConst χ k q T` for `1 ≤ χ`, `1 ≤ k`, `1 ≤ q`, `0 ≤ T`. -/
lemma magnusTruncationConst_pos {χ k q : ℕ} {T : ℝ}
    (hχ : 1 ≤ χ) (hk : 1 ≤ k) (hq : 1 ≤ q) (hT : 0 ≤ T) :
    0 < magnusTruncationConst χ k q T := by
  unfold magnusTruncationConst
  dsimp only
  set Cq := magnusConcC χ k T q
  set Kq := magnusConcK χ q
  set Cbar := Cq * (q : ℝ)
  have hCq_ge1 : 1 ≤ Cq := magnusConcC_ge_one hχ hk hT q
  have hKq_pos : 0 < Kq := magnusConcK_pos hχ q
  have hCbar_ge1 : 1 ≤ Cbar := by
    have hq1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
    dsimp only [Cbar]; nlinarith
  have hsum1_pos : 0 < ∑ j ∈ Finset.Icc 1 q,
      ((1 : ℝ) / ((q - j + 2).factorial : ℝ)) *
        (adPowC Cbar Kq (q * k) (j * k) (q - j + 1)) ^ ((q - j + 1) * (q * k) + j * k) *
        (2 ^ (q - j + 1) * Kq + 1) ^ ((q - j + 1) * (q * k) + j * k) := by
    refine Finset.sum_pos (fun j hj => ?_) ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hq⟩⟩
    rw [Finset.mem_Icc] at hj
    have had_pos : 0 < adPowC Cbar Kq (q * k) (j * k) (q - j + 1) := by
      have hge := adPowC_ge_base Cbar Kq (q * k) (j * k) (by linarith) hKq_pos
        (by nlinarith) (by nlinarith) (q - j + 1)
      linarith
    positivity
  have hsum2_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (q - j + 1),
      ((1 : ℝ) / ((r + 1).factorial : ℝ)) *
        ∑ m ∈ Finset.Icc (q - j + 1) (r * q),
          (nestedCommC Cq Kq k j (r * q) r) ^ ((m + j) * k) *
            (2 ^ r * Kq + 1) ^ ((m + j) * k) * (max (r * q) 1 : ℝ) ^ r := by
    refine Finset.sum_nonneg fun j hj => Finset.sum_nonneg fun r _ =>
      mul_nonneg (by positivity) (Finset.sum_nonneg fun m _ => ?_)
    rw [Finset.mem_Icc] at hj
    have hnc_nn : 0 ≤ nestedCommC Cq Kq k j (r * q) r :=
      (by linarith : (0 : ℝ) ≤ Cq).trans
        (nestedCommC_ge_base Cq Kq k j (r * q) (by linarith) hKq_pos hk hj.1 r)
    positivity
  exact div_pos (by linarith) (by positivity)

/-- **Theorem 1** (`thm:magnus-truncation-error`, main.tex:L247):
Let `A` be a geometrically local Hamiltonian of interaction range `χ ≥ 1` and `B` be a `k`-local
Hamiltonian (`k ≥ 1`) with effective interaction degree `d` on `n` qubits. For every truncation
order `q ≥ 1`, time horizon `T`, `t ∈ [0, T]`, and `α ≥ 0` with `α * d * t ≤ 1`,
`‖U_{BI}(t) - exp(Ω̄_q(t))‖ ≤ magnusTruncationConst χ k q T * n * (α * d * t) ^ (q + 1)`. -/
theorem thm_magnus_truncation_error {n χ k q : ℕ} {α d T t : ℝ} {A B : QubitOp n}
    (hχ : 1 ≤ χ) (hk : 1 ≤ k) (hq : 1 ≤ q) (hα : 0 ≤ α)
    (ht : t ∈ Set.Icc (0 : ℝ) T) (hsmall : α * d * t ≤ 1)
    (hA : IsGeometricallyLocal n χ A) (hB : IsKLocal n k d B) :
    ‖interactionUnitary A B α t -
        NormedSpace.exp (truncatedMagnus (interactionHam A B α) q t)‖ ≤
      magnusTruncationConst χ k q T * (n : ℝ) * (α * d * t) ^ (q + 1) := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  let Gen : ℝ → QubitOp n := interactionHam A B α
  have hGen_cont : Continuous Gen := continuous_interactionHam A B α
  have hGen_skew : ∀ s, star (Gen s) = -Gen s :=
    interactionHam_skew hA.isHermitian hB.isHermitian α
  rw [interactionUnitary_eq_dysonSeriesLeft]
  by_cases hn0 : n = 0
  · subst hn0
    have hzero : ∀ s : ℝ, Gen s = 0 := fun s => by
      have hle := norm_interactionHam_le hA.isHermitian hB α s
      exact norm_le_zero_iff.mp (by simpa [Gen] using hle)
    have hfun0 : Gen = fun _ => 0 := funext hzero
    have hU1 : TauCeti.dysonSeriesLeft Gen t = 1 := by
      rw [hfun0, TauCeti.dysonSeriesLeft_const, smul_zero, NormedSpace.exp_zero]
    have hΩ0 : ∀ j : ℕ, magnusTerm Gen j t = 0 := fun j => by
      rw [hfun0]
      induction j using Nat.strongRecOn with
      | ind j ih =>
        match j with
        | 0 => exact magnusTerm_zero_idx _ _
        | 1 => simp [magnusTerm_one]
        | j + 2 =>
          rw [magnusTerm_succ_succ]
          have h0 : ∀ s, ∑ k ∈ Finset.Icc 1 (j + 1),
              ((bernoulli k : ℝ) / (k.factorial : ℝ)) •
                nestedCommSum (fun i => if _h : i < j + 2 then magnusTerm (fun _ => 0) i s else 0)
                  (0 : QubitOp 0) k (j + 1) = 0 := fun _ =>
            Finset.sum_eq_zero fun k _ => by rw [nestedCommSum_zero_right, smul_zero]
          rw [intervalIntegral.integral_congr fun s _ => h0 s, intervalIntegral.integral_zero]
    rw [hU1, truncatedMagnus_eq, Finset.sum_eq_zero fun j _ => hΩ0 j, NormedSpace.exp_zero,
      sub_self, norm_zero]
    simp
  have hd : 0 ≤ d := hB.degree_nonneg (Nat.pos_of_ne_zero hn0)
  set Cq := magnusConcC χ k T q
  set Kq := magnusConcK χ q
  set Cbar := Cq * (q : ℝ)
  have hCq_ge1 : 1 ≤ Cq := magnusConcC_ge_one hχ hk hT q
  have hKq_pos : 0 < Kq := magnusConcK_pos hχ q
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hCbar_ge : Cq ≤ Cbar := by dsimp only [Cbar]; nlinarith
  have hCbar_nn : 0 ≤ Cbar := by linarith
  let A_const : ℝ :=
    (∑ j ∈ Finset.Icc 1 q,
        ((1 : ℝ) / ((q - j + 2).factorial : ℝ)) *
          (adPowC Cbar Kq (q * k) (j * k) (q - j + 1)) ^ ((q - j + 1) * (q * k) + j * k) *
          (2 ^ (q - j + 1) * Kq + 1) ^ ((q - j + 1) * (q * k) + j * k)) +
    (∑ j ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (q - j + 1),
        ((1 : ℝ) / ((r + 1).factorial : ℝ)) *
          ∑ m ∈ Finset.Icc (q - j + 1) (r * q),
            (nestedCommC Cq Kq k j (r * q) r) ^ ((m + j) * k) *
              (2 ^ r * Kq + 1) ^ ((m + j) * k) * (max (r * q) 1 : ℝ) ^ r)
  have hpoint : ∀ s ∈ Set.Icc (0 : ℝ) t,
      ((∑ j ∈ Finset.Icc 1 q,
          ((1 : ℝ) / ((q - j + 2).factorial : ℝ)) *
            ‖adPow (truncatedMagnus Gen q s) (q - j + 1) (magnusDeriv Gen j s)‖) +
       (∑ j ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (q - j + 1),
          ((1 : ℝ) / ((r + 1).factorial : ℝ)) *
            ∑ m ∈ Finset.Icc (q - j + 1) (r * q),
              ‖nestedCommSum (fun i => if i ≤ q then magnusTerm Gen i s else 0)
                (magnusDeriv Gen j s) r m‖)) ≤
      A_const * (n : ℝ) * ((α * d) ^ (q + 1) * s ^ q) := by
    intro s hs
    have hs0 : 0 ≤ s := hs.1
    have hsT : s ∈ Set.Icc (0 : ℝ) T := ⟨hs.1, hs.2.trans ht.2⟩
    have hs_small : α * d * s ≤ 1 := by
      calc α * d * s ≤ α * d * t := mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hα hd)
        _ ≤ 1 := hsmall
    have hΩb_conc : IsConcentratedHam n Cbar Kq (q * k) (α * d * s) (truncatedMagnus Gen q s) :=
      isConcentratedHam_truncatedMagnus hχ hk hq hα hd hT hsT hs_small hA hB
    have hpart1 : (∑ j ∈ Finset.Icc 1 q,
          ((1 : ℝ) / ((q - j + 2).factorial : ℝ)) *
            ‖adPow (truncatedMagnus Gen q s) (q - j + 1) (magnusDeriv Gen j s)‖) ≤
        (∑ j ∈ Finset.Icc 1 q,
          ((1 : ℝ) / ((q - j + 2).factorial : ℝ)) *
            (adPowC Cbar Kq (q * k) (j * k) (q - j + 1)) ^ ((q - j + 1) * (q * k) + j * k) *
            (2 ^ (q - j + 1) * Kq + 1) ^ ((q - j + 1) * (q * k) + j * k)) *
          ((n : ℝ) * ((α * d) ^ (q + 1) * s ^ q)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      have hderiv_j := isConcentratedHam_magnusDeriv hχ hk hj.1 hα hd hT hsT hA hB
      have hderiv_mono : IsConcentratedHam n Cbar Kq (j * k) ((α * d) ^ j * s ^ (j - 1))
          (magnusDeriv Gen j s) :=
        hderiv_j.mono (by linarith [magnusConcC_ge_one hχ hk hT j])
          ((magnusConcC_mono hχ hk hT hj.2).trans hCbar_ge)
          (magnusConcK_pos hχ j) (magnusConcK_mono hχ hj.2) le_rfl
      have had_conc := isConcentratedHam_adPow hCbar_nn hKq_pos (by nlinarith) (by nlinarith)
        (mul_nonneg (mul_nonneg hα hd) hs.1) (by positivity) hΩb_conc hderiv_mono (q - j + 1)
      have had_nn : 0 ≤ adPowC Cbar Kq (q * k) (j * k) (q - j + 1) :=
        hCbar_nn.trans (adPowC_ge_base Cbar Kq (q * k) (j * k) hCbar_nn hKq_pos
          (by nlinarith) (by nlinarith) _)
      have hloc_ad : 1 ≤ (q - j + 1) * (q * k) + j * k := by
        have hjk : 1 ≤ j * k := by nlinarith
        omega
      have hnorm := norm_le_of_isConcentratedHam had_nn (by positivity) hloc_ad had_conc
      have hdeg_eq : (α * d * s) ^ (q - j + 1) * ((α * d) ^ j * s ^ (j - 1)) =
          (α * d) ^ (q + 1) * s ^ q := by
        rw [mul_pow]
        have h1 : (α * d) ^ (q - j + 1) * (α * d) ^ j = (α * d) ^ (q + 1) := by
          rw [← pow_add, show q - j + 1 + j = q + 1 by omega]
        have h2 : s ^ (q - j + 1) * s ^ (j - 1) = s ^ q := by
          rw [← pow_add, show q - j + 1 + (j - 1) = q by omega]
        calc (α * d) ^ (q - j + 1) * s ^ (q - j + 1) * ((α * d) ^ j * s ^ (j - 1))
            = ((α * d) ^ (q - j + 1) * (α * d) ^ j) * (s ^ (q - j + 1) * s ^ (j - 1)) := by ring
          _ = (α * d) ^ (q + 1) * s ^ q := by rw [h1, h2]
      rw [hdeg_eq] at hnorm
      calc ((1 : ℝ) / ((q - j + 2).factorial : ℝ)) *
              ‖adPow (truncatedMagnus Gen q s) (q - j + 1) (magnusDeriv Gen j s)‖
          ≤ ((1 : ℝ) / ((q - j + 2).factorial : ℝ)) *
              ((adPowC Cbar Kq (q * k) (j * k) (q - j + 1)) ^ ((q - j + 1) * (q * k) + j * k) *
                (2 ^ (q - j + 1) * Kq + 1) ^ ((q - j + 1) * (q * k) + j * k) *
                (n : ℝ) * ((α * d) ^ (q + 1) * s ^ q)) :=
            mul_le_mul_of_nonneg_left hnorm (by positivity)
        _ = ((1 : ℝ) / ((q - j + 2).factorial : ℝ)) *
              (adPowC Cbar Kq (q * k) (j * k) (q - j + 1)) ^ ((q - j + 1) * (q * k) + j * k) *
              (2 ^ (q - j + 1) * Kq + 1) ^ ((q - j + 1) * (q * k) + j * k) *
              ((n : ℝ) * ((α * d) ^ (q + 1) * s ^ q)) := by ring
    have hpart2 : (∑ j ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (q - j + 1),
          ((1 : ℝ) / ((r + 1).factorial : ℝ)) *
            ∑ m ∈ Finset.Icc (q - j + 1) (r * q),
              ‖nestedCommSum (fun i => if i ≤ q then magnusTerm Gen i s else 0)
                (magnusDeriv Gen j s) r m‖) ≤
        (∑ j ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (q - j + 1),
          ((1 : ℝ) / ((r + 1).factorial : ℝ)) *
            ∑ m ∈ Finset.Icc (q - j + 1) (r * q),
              (nestedCommC Cq Kq k j (r * q) r) ^ ((m + j) * k) *
                (2 ^ r * Kq + 1) ^ ((m + j) * k) * (max (r * q) 1 : ℝ) ^ r) *
          ((n : ℝ) * ((α * d) ^ (q + 1) * s ^ q)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [mul_assoc, Finset.sum_mul]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun m hm => ?_) (by positivity)
      rw [Finset.mem_Icc] at hm
      have hX : ∀ i ∈ Finset.Icc 1 (r * q),
          IsConcentratedHam n Cq Kq (i * k) ((α * d * s) ^ i)
            (if i ≤ q then magnusTerm Gen i s else 0) := by
        intro i hi
        rw [Finset.mem_Icc] at hi
        by_cases hiq : i ≤ q
        · simp only [hiq, ↓reduceIte]
          have hΩi := isConcentratedHam_magnusTerm hχ hk hi.1 hα hd hT hsT hA hB
          exact hΩi.mono (by linarith [magnusConcC_ge_one hχ hk hT i])
            (magnusConcC_mono hχ hk hT hiq) (magnusConcK_pos hχ i)
            (magnusConcK_mono hχ hiq) le_rfl
        · simp only [hiq, ↓reduceIte]
          exact isConcentratedHam_zero (by positivity)
      have hY : IsConcentratedHam n Cq Kq (j * k) ((α * d) ^ j * s ^ (j - 1))
          (magnusDeriv Gen j s) :=
        (isConcentratedHam_magnusDeriv hχ hk hj.1 hα hd hT hsT hA hB).mono
          (by linarith [magnusConcC_ge_one hχ hk hT j])
          (magnusConcC_mono hχ hk hT hj.2) (magnusConcK_pos hχ j)
          (magnusConcK_mono hχ hj.2) le_rfl
      have hnc := isConcentratedHam_nestedCommSum (by linarith) hKq_pos hk hj.1
        (mul_nonneg (mul_nonneg hα hd) hs.1) (by positivity) hX hY r m hm.2
      have hnc_nn : 0 ≤ nestedCommC Cq Kq k j (r * q) r :=
        (by linarith : (0 : ℝ) ≤ Cq).trans
          (nestedCommC_ge_base Cq Kq k j (r * q) (by linarith) hKq_pos hk hj.1 r)
      have hnorm := norm_le_of_isConcentratedHam hnc_nn (by positivity) (by nlinarith) hnc
      have hdeg_le : (α * d * s) ^ m * ((α * d) ^ j * s ^ (j - 1)) ≤
          (α * d) ^ (q + 1) * s ^ q := by
        have hpow_le : (α * d * s) ^ m ≤ (α * d * s) ^ (q - j + 1) :=
          pow_le_pow_of_le_one (mul_nonneg (mul_nonneg hα hd) hs.1) hs_small hm.1
        have hdeg_eq : (α * d * s) ^ (q - j + 1) * ((α * d) ^ j * s ^ (j - 1)) =
            (α * d) ^ (q + 1) * s ^ q := by
          rw [mul_pow]
          have h1 : (α * d) ^ (q - j + 1) * (α * d) ^ j = (α * d) ^ (q + 1) := by
            rw [← pow_add, show q - j + 1 + j = q + 1 by omega]
          have h2 : s ^ (q - j + 1) * s ^ (j - 1) = s ^ q := by
            rw [← pow_add, show q - j + 1 + (j - 1) = q by omega]
          calc (α * d) ^ (q - j + 1) * s ^ (q - j + 1) * ((α * d) ^ j * s ^ (j - 1))
              = ((α * d) ^ (q - j + 1) * (α * d) ^ j) *
                  (s ^ (q - j + 1) * s ^ (j - 1)) := by ring
            _ = (α * d) ^ (q + 1) * s ^ q := by rw [h1, h2]
        calc (α * d * s) ^ m * ((α * d) ^ j * s ^ (j - 1))
            ≤ (α * d * s) ^ (q - j + 1) * ((α * d) ^ j * s ^ (j - 1)) :=
              mul_le_mul_of_nonneg_right hpow_le (by positivity)
          _ = (α * d) ^ (q + 1) * s ^ q := hdeg_eq
      calc ‖nestedCommSum (fun i => if i ≤ q then magnusTerm Gen i s else 0)
              (magnusDeriv Gen j s) r m‖
          ≤ (nestedCommC Cq Kq k j (r * q) r) ^ ((m + j) * k) *
              (2 ^ r * Kq + 1) ^ ((m + j) * k) * (n : ℝ) *
              ((max (r * q) 1 : ℝ) ^ r * (α * d * s) ^ m * ((α * d) ^ j * s ^ (j - 1))) := by
            simpa [Nat.cast_mul] using hnorm
        _ = (nestedCommC Cq Kq k j (r * q) r) ^ ((m + j) * k) *
              (2 ^ r * Kq + 1) ^ ((m + j) * k) * (max (r * q) 1 : ℝ) ^ r * (n : ℝ) *
              ((α * d * s) ^ m * ((α * d) ^ j * s ^ (j - 1))) := by ring
        _ ≤ (nestedCommC Cq Kq k j (r * q) r) ^ ((m + j) * k) *
              (2 ^ r * Kq + 1) ^ ((m + j) * k) * (max (r * q) 1 : ℝ) ^ r * (n : ℝ) *
              ((α * d) ^ (q + 1) * s ^ q) :=
            mul_le_mul_of_nonneg_left hdeg_le (by positivity)
        _ = (nestedCommC Cq Kq k j (r * q) r) ^ ((m + j) * k) *
              (2 ^ r * Kq + 1) ^ ((m + j) * k) * (max (r * q) 1 : ℝ) ^ r *
              ((n : ℝ) * ((α * d) ^ (q + 1) * s ^ q)) := by ring
    dsimp only [A_const]
    linarith [add_mul (∑ j ∈ Finset.Icc 1 q,
        ((1 : ℝ) / ((q - j + 2).factorial : ℝ)) *
          (adPowC Cbar Kq (q * k) (j * k) (q - j + 1)) ^ ((q - j + 1) * (q * k) + j * k) *
          (2 ^ (q - j + 1) * Kq + 1) ^ ((q - j + 1) * (q * k) + j * k))
      (∑ j ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (q - j + 1),
        ((1 : ℝ) / ((r + 1).factorial : ℝ)) *
          ∑ m ∈ Finset.Icc (q - j + 1) (r * q),
            (nestedCommC Cq Kq k j (r * q) r) ^ ((m + j) * k) *
              (2 ^ r * Kq + 1) ^ ((m + j) * k) * (max (r * q) 1 : ℝ) ^ r)
      ((n : ℝ) * ((α * d) ^ (q + 1) * s ^ q))]
  have hΩb_cont : Continuous (truncatedMagnus Gen q) := by
    have hfun : truncatedMagnus Gen q = fun s => ∑ j ∈ Finset.Icc 1 q, magnusTerm Gen j s :=
      funext (truncatedMagnus_eq Gen q)
    rw [hfun]
    exact continuous_finset_sum_fun (Finset.Icc 1 q) fun j _ => continuous_magnusTerm hGen_cont j
  have hLHS_cont : Continuous (fun s =>
      (∑ j ∈ Finset.Icc 1 q,
          ((1 : ℝ) / ((q - j + 2).factorial : ℝ)) *
            ‖adPow (truncatedMagnus Gen q s) (q - j + 1) (magnusDeriv Gen j s)‖) +
       (∑ j ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (q - j + 1),
          ((1 : ℝ) / ((r + 1).factorial : ℝ)) *
            ∑ m ∈ Finset.Icc (q - j + 1) (r * q),
              ‖nestedCommSum (fun i => if i ≤ q then magnusTerm Gen i s else 0)
                (magnusDeriv Gen j s) r m‖)) := by
    refine (continuous_finset_sum_fun _ fun j _ =>
      continuous_const.mul
        (continuous_adPow hΩb_cont (continuous_magnusDeriv hGen_cont j) _).norm).add
      (continuous_finset_sum_fun _ fun j _ => continuous_finset_sum_fun _ fun r _ =>
        continuous_const.mul (continuous_finset_sum_fun _ fun m _ => ?_))
    refine (continuous_nestedCommSum (fun i => ?_) (continuous_magnusDeriv hGen_cont j) r m).norm
    by_cases hi : i ≤ q
    · simp only [hi, ↓reduceIte]; exact continuous_magnusTerm hGen_cont i
    · simp only [hi, ↓reduceIte]; exact continuous_const
  have hRHS_cont : Continuous (fun s : ℝ => A_const * (n : ℝ) * ((α * d) ^ (q + 1) * s ^ q)) :=
    continuous_const.mul (continuous_const.mul (continuous_pow q))
  have hbase := norm_dysonSeriesLeft_sub_exp_truncatedMagnus_le hGen_cont hGen_skew hq ht.1
  calc ‖TauCeti.dysonSeriesLeft Gen t - NormedSpace.exp (truncatedMagnus Gen q t)‖
      ≤ ∫ s in (0 : ℝ)..t,
          ((∑ j ∈ Finset.Icc 1 q,
              ((1 : ℝ) / ((q - j + 2).factorial : ℝ)) *
                ‖adPow (truncatedMagnus Gen q s) (q - j + 1) (magnusDeriv Gen j s)‖) +
           (∑ j ∈ Finset.Icc 1 q, ∑ r ∈ Finset.range (q - j + 1),
              ((1 : ℝ) / ((r + 1).factorial : ℝ)) *
                ∑ m ∈ Finset.Icc (q - j + 1) (r * q),
                  ‖nestedCommSum (fun i => if i ≤ q then magnusTerm Gen i s else 0)
                    (magnusDeriv Gen j s) r m‖)) := hbase
    _ ≤ ∫ s in (0 : ℝ)..t, A_const * (n : ℝ) * ((α * d) ^ (q + 1) * s ^ q) :=
        intervalIntegral.integral_mono_on ht.1 (hLHS_cont.intervalIntegrable 0 t)
          (hRHS_cont.intervalIntegrable 0 t) hpoint
    _ = magnusTruncationConst χ k q T * (n : ℝ) * (α * d * t) ^ (q + 1) := by
        simp_rw [← mul_assoc]
        rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (Nat.succ_ne_zero q),
          sub_zero, ← Nat.cast_succ, mul_pow]
        have hEq : magnusTruncationConst χ k q T = A_const / ((q + 1 : ℕ) : ℝ) := rfl
        rw [hEq]
        ring

/-- Theorem 1 in explicit `exp (Ω(t))` form (`thm:magnus-truncation-error`, main.tex:L247)
inside the convergence domain `2 * n * α * d * t < 1` of the infinite Magnus series (Appendix A
Lemma 2). -/
theorem thm_magnus_truncation_error_exp_magnusSum {n χ k q : ℕ} {α d T t : ℝ} {A B : QubitOp n}
    (hχ : 1 ≤ χ) (hk : 1 ≤ k) (hq : 1 ≤ q) (hα : 0 ≤ α)
    (ht : t ∈ Set.Icc (0 : ℝ) T) (hsmall : α * d * t ≤ 1)
    (hconv : 2 * (n : ℝ) * α * d * t < 1)
    (hA : IsGeometricallyLocal n χ A) (hB : IsKLocal n k d B) :
    ‖NormedSpace.exp (magnusSum (interactionHam A B α) t) -
        NormedSpace.exp (truncatedMagnus (interactionHam A B α) q t)‖ ≤
      magnusTruncationConst χ k q T * (n : ℝ) * (α * d * t) ^ (q + 1) := by
  have hmain := thm_magnus_truncation_error hχ hk hq hα ht hsmall hA hB
  rw [interactionUnitary_eq_dysonSeriesLeft] at hmain
  have hU_eq : TauCeti.dysonSeriesLeft (interactionHam A B α) t =
      NormedSpace.exp (magnusSum (interactionHam A B α) t) := by
    by_cases hn0 : n = 0
    · subst hn0
      have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖interactionHam A B α s‖ ≤ 0 := fun s _ => by
        simpa using norm_interactionHam_le hA.isHermitian hB α s
      exact dysonSeriesLeft_eq_exp_magnusSum (continuous_interactionHam A B α) le_rfl ht.1
        (by norm_num) hbound
    · have hd : 0 ≤ d := hB.degree_nonneg (Nat.pos_of_ne_zero hn0)
      have hbound : ∀ s ∈ Set.Icc (0 : ℝ) t, ‖interactionHam A B α s‖ ≤ α * (n : ℝ) * d :=
        fun s _ => by
          have h := norm_interactionHam_le hA.isHermitian hB α s
          rwa [abs_of_nonneg hα] at h
      exact dysonSeriesLeft_eq_exp_magnusSum (continuous_interactionHam A B α) (by positivity)
        ht.1 (by linarith) hbound
  rwa [← hU_eq]

/-- Section 3, main.tex:L256 (`q = 1` illustration): the second-order Magnus operator `Ω_2(t)`
scales linearly in `n` as `‖Ω_2(t)‖ = O(n (α d t)^2)`, improving over the naive `O(n^2 (α d t)^2)`
bound. -/
theorem norm_magnusTerm_two_le_linear_n {n χ k : ℕ} {α d T t : ℝ} {A B : QubitOp n}
    (hχ : 1 ≤ χ) (hk : 1 ≤ k) (hα : 0 ≤ α) (hd : 0 ≤ d)
    (ht : t ∈ Set.Icc (0 : ℝ) T) (hA : IsGeometricallyLocal n χ A) (hB : IsKLocal n k d B) :
    ‖magnusTerm (interactionHam A B α) 2 t‖ ≤
      (magnusConcC χ k T 2) ^ (2 * k) * (magnusConcK χ 2 + 1) ^ (2 * k) *
        (n : ℝ) * (α * d * t) ^ 2 := by
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hconc := isConcentratedHam_magnusTerm hχ hk (by omega : 1 ≤ 2) hα hd hT ht hA hB
  exact norm_le_of_isConcentratedHam
    (by linarith [magnusConcC_ge_one hχ hk hT 2]) (magnusConcK_pos hχ 2) (by nlinarith) hconc

end TheoremOneMagnusTruncation

section LightConeAndLocalMagnus

/-- Explicit `q = 1` light-cone truncated Magnus operator (Section 3, main.tex:L282):
`Ω̄_loc(t) = -i α ∑_{i ∈ Λ} ∫₀ᵗ e^{i A_{S_B(i), R} s} B_i e^{-i A_{S_B(i), R} s} ds`. -/
def lightConeMagnusOne (n : ℕ) (S_A : ℕ → Finset ℕ) (A_term : ℕ → QubitOp n)
    (S_B : ℕ → Finset ℕ) (B_term : ℕ → QubitOp n) (α : ℝ) (R : ℕ) (t : ℝ) : QubitOp n :=
  (-Complex.I * (α : ℂ)) •
    ∑ i ∈ Lattice n,
      ∫ s in (0 : ℝ)..t, heisenbergEvol (lightConeHam n S_A A_term (S_B i) R) s (B_term i)

/-- Section 3, main.tex:L287: for `q = 1` and geometrically local decompositions `(S_A, A_term)` of
range `χ ≥ 1` and `(S_B, B_term)` of range `χ_B`, the light-cone Magnus operator
`lightConeMagnusOne` approximates `Ω_1(t)` with error decaying exponentially in `R / χ`:
`‖Ω_1(t) - Ω̄_loc(t)‖ ≤ 2 e χ (2 χ_B + 1)^2 α n t^2 (e^{v t} - 1) e^{-R / χ}`
(which is `O(n t e^{-R / χ})` for `t = O(1)`). -/
theorem norm_magnusTerm_one_sub_lightCone {n χ χ_B R : ℕ} {α t : ℝ}
    {S_A S_B : ℕ → Finset ℕ} {A_term B_term : ℕ → QubitOp n}
    (hχ : 1 ≤ χ) (hα : 0 ≤ α) (ht : 0 ≤ t)
    (hA_prop : ∀ i ∈ Lattice n,
      (A_term i).IsHermitian ∧ ‖A_term i‖ ≤ 1 ∧ S_A i ⊆ Lattice n ∧ i ∈ S_A i ∧
        (∀ x ∈ S_A i, ∀ y ∈ S_A i, Nat.dist x y ≤ χ) ∧ SupportedOn n (S_A i) (A_term i))
    (hB_prop : ∀ i ∈ Lattice n,
      (B_term i).IsHermitian ∧ ‖B_term i‖ ≤ 1 ∧ S_B i ⊆ Lattice n ∧ i ∈ S_B i ∧
        (∀ x ∈ S_B i, ∀ y ∈ S_B i, Nat.dist x y ≤ χ_B) ∧ SupportedOn n (S_B i) (B_term i)) :
    let A := ∑ i ∈ Lattice n, A_term i
    let B := ∑ i ∈ Lattice n, B_term i
    ‖magnusTerm (interactionHam A B α) 1 t -
        lightConeMagnusOne n S_A A_term S_B B_term α R t‖ ≤
      2 * Real.exp 1 * (χ : ℝ) * (2 * (χ_B : ℝ) + 1) ^ 2 * α * (n : ℝ) *
        t ^ 2 * (Real.exp (liebRobinsonVel χ * t) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ)) := by
  dsimp only
  set A := ∑ i ∈ Lattice n, A_term i
  set B := ∑ i ∈ Lattice n, B_term i
  have hΩ1_eq : magnusTerm (interactionHam A B α) 1 t =
      (-Complex.I * (α : ℂ)) •
        ∑ i ∈ Lattice n, ∫ s in (0 : ℝ)..t, heisenbergEvol A s (B_term i) := by
    rw [magnusTerm_one]
    have hfun : (fun s => interactionHam A B α s) =
        fun s => (-Complex.I * (α : ℂ)) • ∑ i ∈ Lattice n, heisenbergEvol A s (B_term i) :=
      funext fun s => by rw [interactionHam_eq, heisenbergEvol_sum]
    rw [hfun, intervalIntegral.integral_smul]
    congr 1
    exact intervalIntegral_finset_sum_fun (Lattice n) fun i _ =>
      (continuous_heisenbergEvol A (B_term i)).intervalIntegrable 0 t
  rw [hΩ1_eq, lightConeMagnusOne, ← smul_sub, ← Finset.sum_sub_distrib, norm_smul, norm_mul,
    norm_neg, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hα]
  have hterm : ∀ i ∈ Lattice n,
      ‖(∫ s in (0 : ℝ)..t, heisenbergEvol A s (B_term i)) -
        ∫ s in (0 : ℝ)..t, heisenbergEvol (lightConeHam n S_A A_term (S_B i) R) s (B_term i)‖ ≤
      2 * Real.exp 1 * (χ : ℝ) * (2 * (χ_B : ℝ) + 1) ^ 2 *
        t ^ 2 * (Real.exp (liebRobinsonVel χ * t) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ)) := by
    intro i hi
    have hsub_int :
        (∫ s in (0 : ℝ)..t, heisenbergEvol A s (B_term i)) -
          (∫ s in (0 : ℝ)..t, heisenbergEvol (lightConeHam n S_A A_term (S_B i) R) s (B_term i)) =
        ∫ s in (0 : ℝ)..t,
          (heisenbergEvol A s (B_term i) -
            heisenbergEvol (lightConeHam n S_A A_term (S_B i) R) s (B_term i)) :=
      (intervalIntegral.integral_sub
        ((continuous_heisenbergEvol A (B_term i)).intervalIntegrable 0 t)
        ((continuous_heisenbergEvol _ (B_term i)).intervalIntegrable 0 t)).symm
    rw [hsub_int]
    have hcont_diff : Continuous (fun s =>
        heisenbergEvol A s (B_term i) -
          heisenbergEvol (lightConeHam n S_A A_term (S_B i) R) s (B_term i)) :=
      (continuous_heisenbergEvol A (B_term i)).sub (continuous_heisenbergEvol _ (B_term i))
    have hcard_SB : ((S_B i).card : ℝ) ≤ 2 * (χ_B : ℝ) + 1 := by
      have hsub : S_B i ⊆ ball n i χ_B := fun x hx =>
        mem_ball.mpr ⟨Finset.mem_range.mp ((hB_prop i hi).2.2.1 hx),
          Nat.dist_comm x i ▸ (hB_prop i hi).2.2.2.2.1 x hx i (hB_prop i hi).2.2.2.1⟩
      exact_mod_cast (Finset.card_le_card hsub).trans (card_ball_le n i χ_B)
    have hpt : ∀ s ∈ Set.Icc (0 : ℝ) t,
        ‖heisenbergEvol A s (B_term i) -
          heisenbergEvol (lightConeHam n S_A A_term (S_B i) R) s (B_term i)‖ ≤
        4 * Real.exp 1 * (χ : ℝ) * (2 * (χ_B : ℝ) + 1) ^ 2 *
          (Real.exp (liebRobinsonVel χ * t) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ)) * s := by
      intro s hs
      have hs0 : 0 ≤ s := hs.1
      have hlr := norm_heisenbergEvol_sub_lightConeHam hχ hA_prop (hB_prop i hi).2.2.2.2.2 R hs.1
      have hBnorm : ‖B_term i‖ ≤ 1 := (hB_prop i hi).2.1
      have hexp_le : Real.exp (liebRobinsonVel χ * s) - 1 ≤
          Real.exp (liebRobinsonVel χ * t) - 1 := by
        have h1 : liebRobinsonVel χ * s ≤ liebRobinsonVel χ * t :=
          mul_le_mul_of_nonneg_left hs.2 (liebRobinsonVel_pos χ).le
        linarith [Real.exp_le_exp.mpr h1]
      have hexp_nn : 0 ≤ Real.exp (liebRobinsonVel χ * s) - 1 :=
        sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (liebRobinsonVel_pos χ).le hs.1))
      have hsq : ((S_B i).card : ℝ) ^ 2 ≤ (2 * (χ_B : ℝ) + 1) ^ 2 :=
        pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_SB 2
      calc ‖heisenbergEvol A s (B_term i) -
              heisenbergEvol (lightConeHam n S_A A_term (S_B i) R) s (B_term i)‖
          ≤ 4 * Real.exp 1 * (χ : ℝ) * ((S_B i).card : ℝ) ^ 2 * ‖B_term i‖ * s *
              (Real.exp (liebRobinsonVel χ * s) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ)) := hlr
        _ ≤ 4 * Real.exp 1 * (χ : ℝ) * (2 * (χ_B : ℝ) + 1) ^ 2 * 1 * s *
              (Real.exp (liebRobinsonVel χ * t) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ)) := by
            have h1 : 4 * Real.exp 1 * (χ : ℝ) * ((S_B i).card : ℝ) ^ 2 * ‖B_term i‖ ≤
                4 * Real.exp 1 * (χ : ℝ) * (2 * (χ_B : ℝ) + 1) ^ 2 * 1 := by
              have h1a : 4 * Real.exp 1 * (χ : ℝ) * ((S_B i).card : ℝ) ^ 2 ≤
                  4 * Real.exp 1 * (χ : ℝ) * (2 * (χ_B : ℝ) + 1) ^ 2 :=
                mul_le_mul_of_nonneg_left hsq (by positivity)
              exact mul_le_mul h1a hBnorm (norm_nonneg _) (by positivity)
            have h2 := mul_le_mul_of_nonneg_right h1 hs.1
            have h3 := mul_le_mul h2 hexp_le hexp_nn (by positivity)
            exact mul_le_mul_of_nonneg_right h3 (Real.exp_pos _).le
        _ = 4 * Real.exp 1 * (χ : ℝ) * (2 * (χ_B : ℝ) + 1) ^ 2 *
              (Real.exp (liebRobinsonVel χ * t) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ)) * s := by
            ring
    calc ‖∫ s in (0 : ℝ)..t,
            (heisenbergEvol A s (B_term i) -
              heisenbergEvol (lightConeHam n S_A A_term (S_B i) R) s (B_term i))‖
        ≤ ∫ s in (0 : ℝ)..t,
            ‖heisenbergEvol A s (B_term i) -
              heisenbergEvol (lightConeHam n S_A A_term (S_B i) R) s (B_term i)‖ :=
          intervalIntegral.norm_integral_le_integral_norm ht
      _ ≤ ∫ s in (0 : ℝ)..t,
            4 * Real.exp 1 * (χ : ℝ) * (2 * (χ_B : ℝ) + 1) ^ 2 *
              (Real.exp (liebRobinsonVel χ * t) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ)) * s :=
          intervalIntegral.integral_mono_on ht (hcont_diff.norm.intervalIntegrable 0 t)
            ((continuous_const.mul continuous_id).intervalIntegrable 0 t) hpt
      _ = 2 * Real.exp 1 * (χ : ℝ) * (2 * (χ_B : ℝ) + 1) ^ 2 *
            t ^ 2 * (Real.exp (liebRobinsonVel χ * t) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ)) := by
          rw [intervalIntegral.integral_const_mul, integral_id]
          ring
  calc α * ‖∑ i ∈ Lattice n,
          ((∫ s in (0 : ℝ)..t, heisenbergEvol A s (B_term i)) -
            ∫ s in (0 : ℝ)..t,
              heisenbergEvol (lightConeHam n S_A A_term (S_B i) R) s (B_term i))‖
      ≤ α * ∑ i ∈ Lattice n,
          ‖(∫ s in (0 : ℝ)..t, heisenbergEvol A s (B_term i)) -
            ∫ s in (0 : ℝ)..t,
              heisenbergEvol (lightConeHam n S_A A_term (S_B i) R) s (B_term i)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) hα
    _ ≤ α * ∑ _i ∈ Lattice n,
          (2 * Real.exp 1 * (χ : ℝ) * (2 * (χ_B : ℝ) + 1) ^ 2 *
            t ^ 2 * (Real.exp (liebRobinsonVel χ * t) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hα
    _ = 2 * Real.exp 1 * (χ : ℝ) * (2 * (χ_B : ℝ) + 1) ^ 2 * α * (n : ℝ) *
          t ^ 2 * (Real.exp (liebRobinsonVel χ * t) - 1) * Real.exp (-(R : ℝ) / (χ : ℝ)) := by
        rw [Finset.sum_const, card_lattice, nsmul_eq_mul]
        ring

/-- Per-order concentration amplitude `c_j` from `approx_magnusTerm_geometrically_local`. -/
def magnusLocalTermC (χ χ_B : ℕ) (T : ℝ) (j : ℕ) : ℝ :=
  let cgeo : ℝ := geoHeisenbergAmp χ χ_B T
  let Dj : ℝ := (2 : ℝ) ^ (j - 1) * (j : ℝ) * (16 * (2 * (χ : ℝ)) * (j : ℝ) + 1) ^ (j - 1) *
    (1 + 4 * (2 * (χ : ℝ))) ^ j
  cgeo * Dj ^ ((1 : ℝ) / (j : ℝ)) * ((j.factorial : ℕ) : ℝ)

/-- Per-order light-cone error prefactor `C_j` from `approx_magnusTerm_geometrically_local`. -/
def magnusLocalTermErrC (χ χ_B : ℕ) (T : ℝ) (j : ℕ) : ℝ :=
  let cgeo : ℝ := geoHeisenbergAmp χ χ_B T
  (2 : ℝ) ^ (j - 1) * cgeo ^ j * (16 * (2 * (χ : ℝ)) * (j : ℝ) + 1) ^ (j - 1) *
    (1 + 4 * (2 * (χ : ℝ))) ^ j

/-- Combined concentration amplitude for the `q`-th order local truncated Magnus operator
`Ω̄_loc(t)` (Section 3, main.tex:L301). -/
def localMagnusConcC (χ χ_B : ℕ) (T : ℝ) (q : ℕ) : ℝ :=
  (∑ j ∈ Finset.Icc 1 q, magnusLocalTermC χ χ_B T j) * (q : ℝ)

/-- Combined exponential-error prefactor for the `q`-th order local truncated Magnus operator
`Ω̄_loc(t)` (Section 3, main.tex:L295). -/
def localMagnusErrC (χ χ_B : ℕ) (T : ℝ) (q : ℕ) : ℝ :=
  ∑ j ∈ Finset.Icc 1 q, magnusLocalTermErrC χ χ_B T j

private lemma magnusLocalTermC_ge_one {χ χ_B j : ℕ} {T : ℝ}
    (hχ : 1 ≤ χ) (hj : 1 ≤ j) (hT : 0 ≤ T) : 1 ≤ magnusLocalTermC χ χ_B T j := by
  unfold magnusLocalTermC
  dsimp only
  have hχ_pos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
  have hj_ge1 : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
  have hcgeo_ge1 : (1 : ℝ) ≤ geoHeisenbergAmp χ χ_B T := by
    linarith [geoHeisenbergAmp_ge_four (χ_B := χ_B) hχ hT]
  have hDj_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j - 1) * (j : ℝ) *
      (16 * (2 * (χ : ℝ)) * (j : ℝ) + 1) ^ (j - 1) * (1 + 4 * (2 * (χ : ℝ))) ^ j := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ (j - 1) := one_le_pow₀ (by norm_num)
    have hnn : (0 : ℝ) ≤ 16 * (2 * (χ : ℝ)) * (j : ℝ) := by positivity
    have h2 : (1 : ℝ) ≤ (16 * (2 * (χ : ℝ)) * (j : ℝ) + 1) ^ (j - 1) :=
      one_le_pow₀ (by linarith)
    have h3 : (1 : ℝ) ≤ (1 + 4 * (2 * (χ : ℝ))) ^ j :=
      one_le_pow₀ (by linarith)
    have h12 : (1 : ℝ) ≤ (2 : ℝ) ^ (j - 1) * (j : ℝ) := by nlinarith
    have h123 : (1 : ℝ) ≤ (2 : ℝ) ^ (j - 1) * (j : ℝ) *
        (16 * (2 * (χ : ℝ)) * (j : ℝ) + 1) ^ (j - 1) := by nlinarith
    nlinarith
  have hrpow_ge1 : (1 : ℝ) ≤ ((2 : ℝ) ^ (j - 1) * (j : ℝ) *
      (16 * (2 * (χ : ℝ)) * (j : ℝ) + 1) ^ (j - 1) *
      (1 + 4 * (2 * (χ : ℝ))) ^ j) ^ ((1 : ℝ) / (j : ℝ)) :=
    Real.one_le_rpow hDj_ge1 (by positivity)
  have hfac_ge1 : (1 : ℝ) ≤ ((j.factorial : ℕ) : ℝ) := by exact_mod_cast Nat.factorial_pos j
  have hprod : (1 : ℝ) ≤ geoHeisenbergAmp χ χ_B T *
      ((2 : ℝ) ^ (j - 1) * (j : ℝ) * (16 * (2 * (χ : ℝ)) * (j : ℝ) + 1) ^ (j - 1) *
        (1 + 4 * (2 * (χ : ℝ))) ^ j) ^ ((1 : ℝ) / (j : ℝ)) := by nlinarith
  nlinarith

/-- Section 3, main.tex:L295, L301: for geometrically local `A` (range `χ ≥ 1`) and `B` (range
`χ_B`), `q ≥ 1`, `t ∈ [0, T]`, `α ≥ 0` with `α * t ≤ 1`, and any `R : ℕ`, there exist skew-Hermitian
site-indexed operators `Ω_loc_site : ℕ → QubitOp n` such that:
1. `(Ω_loc_site i)ᴴ = -Ω_loc_site i` for all `i ∈ Lattice n`,
2. `SupportedOn n (intervalSupp n q R i) (Ω_loc_site i)` (`(intervalSupp n q R i).card ≤ q + R`),
3. `∑ i ∈ Lattice n, Ω_loc_site i ∈ H(localMagnusConcC χ χ_B T q, 2^{q + 1} χ, q, α t)` (effective
   interaction degree `O(α t)`, main.tex:L301), and
4. `‖Ω̄_q(t) - ∑ i ∈ Lattice n, Ω_loc_site i‖ ≤ localMagnusErrC χ χ_B T q * n * (α t) * e^{-R / 8χ}`
   (main.tex:L295). -/
theorem approx_truncatedMagnus_geometrically_local {n χ χ_B q R : ℕ} {α T t : ℝ} {A B : QubitOp n}
    (hχ : 1 ≤ χ) (hq : 1 ≤ q) (hα : 0 ≤ α) (ht : t ∈ Set.Icc (0 : ℝ) T) (hsmall : α * t ≤ 1)
    (hA : IsGeometricallyLocal n χ A) (hB : IsGeometricallyLocal n χ_B B) :
    ∃ Ω_loc_site : ℕ → QubitOp n,
      (∀ i ∈ Lattice n, (Ω_loc_site i)ᴴ = -Ω_loc_site i) ∧
      (∀ i ∈ Lattice n, SupportedOn n (intervalSupp n q R i) (Ω_loc_site i)) ∧
      IsConcentratedHam n (localMagnusConcC χ χ_B T q) (2 ^ (q + 1) * (χ : ℝ)) q (α * t)
        (∑ i ∈ Lattice n, Ω_loc_site i) ∧
      ‖truncatedMagnus (interactionHam A B α) q t - ∑ i ∈ Lattice n, Ω_loc_site i‖ ≤
        localMagnusErrC χ χ_B T q * (n : ℝ) * (α * t) * Real.exp (-(R : ℝ) / (8 * (χ : ℝ))) := by
  classical
  have hT : 0 ≤ T := ht.1.trans ht.2
  have hχ_pos : (0 : ℝ) < (χ : ℝ) := by exact_mod_cast hχ
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hq_ge1 : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq
  have hstep : ∀ j : {j : ℕ // j ∈ Finset.Icc 1 q},
      ∃ Ωj : ℕ → QubitOp n,
        (∀ i ∈ Lattice n, (Ωj i)ᴴ = -Ωj i) ∧
        (∀ i ∈ Lattice n, SupportedOn n (intervalSupp n j.1 R i) (Ωj i)) ∧
        IsConcentratedHam n (magnusLocalTermC χ χ_B T j.1) (2 ^ (j.1 + 1) * (χ : ℝ)) j.1
          ((α * t) ^ j.1) (∑ i ∈ Lattice n, Ωj i) ∧
        ‖magnusTerm (interactionHam A B α) j.1 t - ∑ i ∈ Lattice n, Ωj i‖ ≤
          magnusLocalTermErrC χ χ_B T j.1 * (n : ℝ) * t ^ j.1 * α ^ j.1 *
            Real.exp (-(R : ℝ) / (8 * (χ : ℝ))) := fun ⟨j, hj⟩ =>
    approx_magnusTerm_geometrically_local hχ (Finset.mem_Icc.mp hj).1 hα hT ht hA hB
  choose Ωj hΩj_skew hΩj_supp hΩj_conc hΩj_err using hstep
  let Ω_loc_site : ℕ → QubitOp n := fun i =>
    ∑ j ∈ (Finset.Icc 1 q).attach, Ωj j i
  refine ⟨Ω_loc_site, fun i hi => ?_, fun i hi => ?_, ?_, ?_⟩
  · dsimp only [Ω_loc_site]
    rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => hΩj_skew j i hi
  · dsimp only [Ω_loc_site]
    refine supportedOn_sum (intervalSupp_subset_lattice n q R i) fun j _ => ?_
    exact (hΩj_supp j i hi).mono
      (intervalSupp_mono_q (Finset.mem_Icc.mp j.2).2) (intervalSupp_subset_lattice n q R i)
  · set Csum : ℝ := ∑ j ∈ Finset.Icc 1 q, magnusLocalTermC χ χ_B T j
    have hCsum_ge : ∀ j ∈ Finset.Icc 1 q, magnusLocalTermC χ χ_B T j ≤ Csum := fun j hj =>
      Finset.single_le_sum (fun m hm => by
        linarith [magnusLocalTermC_ge_one (χ_B := χ_B) hχ (Finset.mem_Icc.mp hm).1 hT]) hj
    have hCsum_ge1 : 1 ≤ Csum :=
      (magnusLocalTermC_ge_one (χ_B := χ_B) hχ le_rfl hT).trans
        (hCsum_ge 1 (Finset.mem_Icc.mpr ⟨le_rfl, hq⟩))
    have hsum_eq : ∑ i ∈ Lattice n, Ω_loc_site i =
        ∑ j ∈ (Finset.Icc 1 q).attach, ∑ i ∈ Lattice n, Ωj j i := Finset.sum_comm
    rw [hsum_eq]
    have hterm_conc : ∀ j ∈ (Finset.Icc 1 q).attach,
        IsConcentratedHam n Csum (2 ^ (q + 1) * (χ : ℝ)) q (α * t) (∑ i ∈ Lattice n, Ωj j i) := by
      intro j _
      have hj := Finset.mem_Icc.mp j.2
      have hpow : (α * t) ^ j.1 ≤ α * t := by
        calc (α * t) ^ j.1 ≤ (α * t) ^ 1 := pow_le_pow_of_le_one (mul_nonneg hα ht.1) hsmall hj.1
          _ = α * t := pow_one _
      have hkap : (2 : ℝ) ^ (j.1 + 1) * (χ : ℝ) ≤ (2 : ℝ) ^ (q + 1) * (χ : ℝ) :=
        mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.add_le_add_right hj.2 1)) hχ_pos.le
      have hmono := (hΩj_conc j).mono
        (by linarith [magnusLocalTermC_ge_one (χ_B := χ_B) hχ hj.1 hT])
        (hCsum_ge j.1 j.2) (by positivity) hkap hpow
      exact hmono.pad hj.1 hj.2 hCsum_ge1
    have hsum := isConcentratedHam_finset_sum (Finset.Icc 1 q).attach (fun _ => α * t)
      (fun j => ∑ i ∈ Lattice n, Ωj j i) (fun _ _ => mul_nonneg hα ht.1) hterm_conc
    have hdeg_eq : ∑ _j ∈ (Finset.Icc 1 q).attach, α * t = (q : ℝ) * (α * t) := by
      rw [Finset.sum_const, Finset.card_attach, Nat.card_Icc, show q + 1 - 1 = q by omega,
        nsmul_eq_mul]
    rw [hdeg_eq] at hsum
    let g : ℝ := (q : ℝ) ^ ((1 : ℝ) / (q : ℝ))
    have hg_pos : 0 < g := Real.rpow_pos_of_pos hq_pos _
    have hg_pow : g ^ q = (q : ℝ) := by
      dsimp only [g]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hq_pos.le, one_div_mul_cancel hq_pos.ne',
        Real.rpow_one]
    have hg_le : g ≤ (q : ℝ) := by
      dsimp only [g]
      calc (q : ℝ) ^ ((1 : ℝ) / (q : ℝ))
          ≤ (q : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le hq_ge1 (div_le_one_of_le₀ hq_ge1 (by linarith))
        _ = (q : ℝ) := Real.rpow_one _
    have hres := hsum.rescale hg_pos
    rw [hg_pow, mul_div_cancel_left₀ _ hq_pos.ne'] at hres
    have hcle : g * Csum ≤ localMagnusConcC χ χ_B T q := by
      unfold localMagnusConcC
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hg_le (by linarith)
    exact hres.mono (by positivity) hcle (by positivity) le_rfl le_rfl
  · have hsum_eq : ∑ i ∈ Lattice n, Ω_loc_site i =
        ∑ j ∈ (Finset.Icc 1 q).attach, ∑ i ∈ Lattice n, Ωj j i := Finset.sum_comm
    rw [hsum_eq, truncatedMagnus_eq, ← Finset.sum_attach (Finset.Icc 1 q)
      (fun j => magnusTerm (interactionHam A B α) j t), ← Finset.sum_sub_distrib]
    calc ‖∑ j ∈ (Finset.Icc 1 q).attach,
            (magnusTerm (interactionHam A B α) j.1 t - ∑ i ∈ Lattice n, Ωj j i)‖
        ≤ ∑ j ∈ (Finset.Icc 1 q).attach,
            ‖magnusTerm (interactionHam A B α) j.1 t - ∑ i ∈ Lattice n, Ωj j i‖ := norm_sum_le _ _
      _ ≤ ∑ j ∈ (Finset.Icc 1 q).attach,
            magnusLocalTermErrC χ χ_B T j.1 * (n : ℝ) * (α * t) *
              Real.exp (-(R : ℝ) / (8 * (χ : ℝ))) := by
          refine Finset.sum_le_sum fun j _ => ?_
          have hj := Finset.mem_Icc.mp j.2
          have hpow : t ^ j.1 * α ^ j.1 ≤ α * t := by
            rw [mul_comm, ← mul_pow]
            calc (α * t) ^ j.1 ≤ (α * t) ^ 1 :=
                  pow_le_pow_of_le_one (mul_nonneg hα ht.1) hsmall hj.1
              _ = α * t := pow_one _
          have hC_nn : 0 ≤ magnusLocalTermErrC χ χ_B T j.1 := by
            have hgeo : 0 ≤ geoHeisenbergAmp χ χ_B T := by
              linarith [geoHeisenbergAmp_ge_four (χ_B := χ_B) hχ hT]
            unfold magnusLocalTermErrC; positivity
          calc ‖magnusTerm (interactionHam A B α) j.1 t - ∑ i ∈ Lattice n, Ωj j i‖
              ≤ magnusLocalTermErrC χ χ_B T j.1 * (n : ℝ) * t ^ j.1 * α ^ j.1 *
                  Real.exp (-(R : ℝ) / (8 * (χ : ℝ))) := hΩj_err j
            _ = magnusLocalTermErrC χ χ_B T j.1 * (n : ℝ) * (t ^ j.1 * α ^ j.1) *
                  Real.exp (-(R : ℝ) / (8 * (χ : ℝ))) := by ring
            _ ≤ magnusLocalTermErrC χ χ_B T j.1 * (n : ℝ) * (α * t) *
                  Real.exp (-(R : ℝ) / (8 * (χ : ℝ))) := by
                have h1 := mul_le_mul_of_nonneg_left hpow (mul_nonneg hC_nn (Nat.cast_nonneg n))
                exact mul_le_mul_of_nonneg_right h1 (Real.exp_pos _).le
      _ = localMagnusErrC χ χ_B T q * (n : ℝ) * (α * t) * Real.exp (-(R : ℝ) / (8 * (χ : ℝ))) := by
          unfold localMagnusErrC
          rw [Finset.sum_attach (Finset.Icc 1 q)
            (fun j => magnusLocalTermErrC χ χ_B T j * (n : ℝ) * (α * t) *
              Real.exp (-(R : ℝ) / (8 * (χ : ℝ)))), ← Finset.sum_mul, ← Finset.sum_mul,
            ← Finset.sum_mul]

end LightConeAndLocalMagnus

section MultiStepSimulationAndTrotter

/-- Concrete `p = 1` product-formula error bound for the exponential of a skew-Hermitian site sum
`∑ i ∈ Lattice n, Ω_site i`, obtained by setting `H_i = i • Ω_site i` in `trotterFirst` at
`t = 1` (Section 3, main.tex:L304 for `p = 1`). -/
theorem norm_exp_skew_sum_sub_trotterFirst {n : ℕ} {Ω_site : ℕ → QubitOp n}
    (hskew : ∀ i ∈ Lattice n, (Ω_site i)ᴴ = -Ω_site i) :
    let H : Fin n → QubitOp n := fun i => Complex.I • Ω_site i.1
    ‖NormedSpace.exp (∑ i ∈ Lattice n, Ω_site i) - trotterFirst H 1‖ ≤
      (1 / 2 : ℝ) * ∑ k : Fin n,
        ‖⁅∑ j ∈ Finset.univ.filter (fun j : Fin n => k < j), H j, H k⁆‖ := by
  dsimp only
  set H : Fin n → QubitOp n := fun i => Complex.I • Ω_site i.1
  have hH : ∀ i : Fin n, (H i).IsHermitian := fun i => by
    dsimp only [H]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul,
      hskew i.1 (Finset.mem_range.mpr i.2)]
    simp [smul_neg]
  have hEq : timeEvol (∑ i : Fin n, H i) 1 = NormedSpace.exp (∑ i ∈ Lattice n, Ω_site i) := by
    rw [timeEvol_eq_exp, Complex.ofReal_one, mul_one, Finset.smul_sum]
    congr 1
    have hterm : ∀ i : Fin n, (-Complex.I) • H i = Ω_site i.1 := fun i => by
      dsimp only [H]
      rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    simp_rw [hterm]
    exact Fin.sum_univ_eq_sum_range Ω_site n
  rw [← hEq]
  simpa using norm_timeEvol_sub_trotterFirst hH zero_le_one

/-- Concrete `p = 2` product-formula error bound for the exponential of a skew-Hermitian site sum
`∑ i ∈ Lattice n, Ω_site i`, obtained by setting `H_i = i • Ω_site i` in `trotterSecond` at
`t = 1` (Section 3, main.tex:L304 for `p = 2`). -/
theorem norm_exp_skew_sum_sub_trotterSecond {n : ℕ} {Ω_site : ℕ → QubitOp n}
    (hskew : ∀ i ∈ Lattice n, (Ω_site i)ᴴ = -Ω_site i) :
    let H : Fin n → QubitOp n := fun i => Complex.I • Ω_site i.1
    ‖NormedSpace.exp (∑ i ∈ Lattice n, Ω_site i) - trotterSecond H 1‖ ≤
      (1 / 12 : ℝ) * ∑ i : Fin n,
        ‖⁅∑ k ∈ Finset.univ.filter (fun k : Fin n => i < k), H k,
          ⁅∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), H j, H i⁆⁆‖ +
      (1 / 24 : ℝ) * ∑ i : Fin n,
        ‖⁅H i, ⁅H i, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j), H j⁆⁆‖ := by
  dsimp only
  set H : Fin n → QubitOp n := fun i => Complex.I • Ω_site i.1
  have hH : ∀ i : Fin n, (H i).IsHermitian := fun i => by
    dsimp only [H]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul,
      hskew i.1 (Finset.mem_range.mpr i.2)]
    simp [smul_neg]
  have hEq : timeEvol (∑ i : Fin n, H i) 1 = NormedSpace.exp (∑ i ∈ Lattice n, Ω_site i) := by
    rw [timeEvol_eq_exp, Complex.ofReal_one, mul_one, Finset.smul_sum]
    congr 1
    have hterm : ∀ i : Fin n, (-Complex.I) • H i = Ω_site i.1 := fun i => by
      dsimp only [H]
      rw [smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    simp_rw [hterm]
    exact Fin.sum_univ_eq_sum_range Ω_site n
  rw [← hEq]
  simpa using norm_timeEvol_sub_trotterSecond hH zero_le_one

/-- Section 3, main.tex:L223 and L311–319: multi-step interaction-picture simulation error bound
for `e^{-i(A + α B)t} ≈ [e^{-i A t / r} V_{step}]^r` with `r ≥ 1` time steps, where `V_step` is
any unitary approximating `exp (Ω̄_loc(t / r))` within `ε_PF`. Combines Theorem 1 (Magnus
truncation), `approx_truncatedMagnus_geometrically_local` (Lieb–Robinson light-cone truncation),
and the product-formula error `ε_PF`. -/
theorem norm_timeEvol_sub_interaction_step_pow {n χ χ_B q R r : ℕ} {α T t ε_PF : ℝ}
    {A B : QubitOp n}
    (hχ : 1 ≤ χ) (hq : 1 ≤ q) (hr : 1 ≤ r) (hα : 0 ≤ α)
    (htr : t / (r : ℝ) ∈ Set.Icc (0 : ℝ) T)
    (hsmall : α * (2 * (χ_B : ℝ) + 1) * (t / (r : ℝ)) ≤ 1)
    (hA : IsGeometricallyLocal n χ A) (hB : IsGeometricallyLocal n χ_B B) :
    ∃ Ω_loc_site : ℕ → QubitOp n,
      (∀ i ∈ Lattice n, (Ω_loc_site i)ᴴ = -Ω_loc_site i) ∧
      (∀ i ∈ Lattice n, SupportedOn n (intervalSupp n q R i) (Ω_loc_site i)) ∧
      IsConcentratedHam n (localMagnusConcC χ χ_B T q) (2 ^ (q + 1) * (χ : ℝ)) q
        (α * (t / (r : ℝ))) (∑ i ∈ Lattice n, Ω_loc_site i) ∧
      ∀ V_step : QubitOp n, V_step ∈ unitary (QubitOp n) →
        ‖NormedSpace.exp (∑ i ∈ Lattice n, Ω_loc_site i) - V_step‖ ≤ ε_PF →
        ‖timeEvol (A + (α : ℂ) • B) t - (timeEvol A (t / (r : ℝ)) * V_step) ^ r‖ ≤
          magnusTruncationConst χ (2 * χ_B + 1) q T * (n : ℝ) *
              (α * (2 * (χ_B : ℝ) + 1) * t) ^ (q + 1) / (r : ℝ) ^ q +
            localMagnusErrC χ χ_B T q * (n : ℝ) * (α * t) * Real.exp (-(R : ℝ) / (8 * (χ : ℝ))) +
            (r : ℝ) * ε_PF := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hsmall_at : α * (t / (r : ℝ)) ≤ 1 := by
    have hge1 : (1 : ℝ) ≤ 2 * (χ_B : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) χ_B]
    have hnn : 0 ≤ α * (t / (r : ℝ)) := mul_nonneg hα htr.1
    nlinarith
  rcases approx_truncatedMagnus_geometrically_local (R := R) hχ hq hα htr hsmall_at hA hB with
    ⟨Ω_loc_site, hskew, hsupp, hconc, herr_loc⟩
  refine ⟨Ω_loc_site, hskew, hsupp, hconc, fun V_step hV_unit hV_err => ?_⟩
  have hB_k : IsKLocal n (2 * χ_B + 1) (2 * (χ_B : ℝ) + 1) B :=
    isKLocal_of_isGeometricallyLocal hB
  have hH_herm : (A + (α : ℂ) • B).IsHermitian := by
    refine hA.isHermitian.add ?_
    rw [Matrix.IsHermitian, conjTranspose_smul, hB.isHermitian.eq]; simp
  have hU_step_unit : timeEvol (A + (α : ℂ) • B) (t / (r : ℝ)) ∈ unitary (QubitOp n) :=
    timeEvol_mem_unitary hH_herm (t / (r : ℝ))
  have hV_full_unit : timeEvol A (t / (r : ℝ)) * V_step ∈ unitary (QubitOp n) :=
    mul_mem (timeEvol_mem_unitary hA.isHermitian (t / (r : ℝ))) hV_unit
  have htrunc_skew : star (truncatedMagnus (interactionHam A B α) q (t / (r : ℝ))) =
      -truncatedMagnus (interactionHam A B α) q (t / (r : ℝ)) := by
    rw [truncatedMagnus_eq, star_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ =>
      (magnusTerm_skew (continuous_interactionHam A B α)
        (interactionHam_skew hA.isHermitian hB.isHermitian α) j _).2
  have hloc_skew : star (∑ i ∈ Lattice n, Ω_loc_site i) = -(∑ i ∈ Lattice n, Ω_loc_site i) := by
    change (∑ i ∈ Lattice n, Ω_loc_site i)ᴴ = _
    rw [Matrix.conjTranspose_sum, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl hskew
  have hstep1 : ‖interactionUnitary A B α (t / (r : ℝ)) -
      NormedSpace.exp (truncatedMagnus (interactionHam A B α) q (t / (r : ℝ)))‖ ≤
      magnusTruncationConst χ (2 * χ_B + 1) q T * (n : ℝ) *
        (α * (2 * (χ_B : ℝ) + 1) * (t / (r : ℝ))) ^ (q + 1) :=
    thm_magnus_truncation_error hχ (by omega) hq hα htr hsmall hA hB_k
  have hstep2 : ‖NormedSpace.exp (truncatedMagnus (interactionHam A B α) q (t / (r : ℝ))) -
      NormedSpace.exp (∑ i ∈ Lattice n, Ω_loc_site i)‖ ≤
      localMagnusErrC χ χ_B T q * (n : ℝ) * (α * (t / (r : ℝ))) *
        Real.exp (-(R : ℝ) / (8 * (χ : ℝ))) :=
    (norm_exp_sub_exp_le_of_skew htrunc_skew hloc_skew).trans herr_loc
  have hsingle : ‖timeEvol (A + (α : ℂ) • B) (t / (r : ℝ)) -
      timeEvol A (t / (r : ℝ)) * V_step‖ ≤
      magnusTruncationConst χ (2 * χ_B + 1) q T * (n : ℝ) *
          (α * (2 * (χ_B : ℝ) + 1) * (t / (r : ℝ))) ^ (q + 1) +
        localMagnusErrC χ χ_B T q * (n : ℝ) * (α * (t / (r : ℝ))) *
          Real.exp (-(R : ℝ) / (8 * (χ : ℝ))) + ε_PF := by
    rw [timeEvol_add_eq_mul_interactionUnitary, ← mul_sub,
      norm_mul_left_of_mem_unitary (timeEvol_mem_unitary hA.isHermitian (t / (r : ℝ)))]
    have htri1 := norm_sub_le_norm_sub_add_norm_sub (interactionUnitary A B α (t / (r : ℝ)))
      (NormedSpace.exp (truncatedMagnus (interactionHam A B α) q (t / (r : ℝ)))) V_step
    have htri2 := norm_sub_le_norm_sub_add_norm_sub
      (NormedSpace.exp (truncatedMagnus (interactionHam A B α) q (t / (r : ℝ))))
      (NormedSpace.exp (∑ i ∈ Lattice n, Ω_loc_site i)) V_step
    linarith
  have hpow := norm_pow_sub_pow_le_of_mem_unitary hU_step_unit hV_full_unit r
  rw [← timeEvol_eq_pow_div (A + (α : ℂ) • B) t hr] at hpow
  have halg1 : (r : ℝ) * (magnusTruncationConst χ (2 * χ_B + 1) q T * (n : ℝ) *
      (α * (2 * (χ_B : ℝ) + 1) * (t / (r : ℝ))) ^ (q + 1)) =
      magnusTruncationConst χ (2 * χ_B + 1) q T * (n : ℝ) *
        (α * (2 * (χ_B : ℝ) + 1) * t) ^ (q + 1) / (r : ℝ) ^ q := by
    rw [← mul_div_assoc, div_pow, pow_succ (r : ℝ) q]
    field_simp [hr_pos.ne']
  have halg2 : (r : ℝ) * (localMagnusErrC χ χ_B T q * (n : ℝ) * (α * (t / (r : ℝ))) *
      Real.exp (-(R : ℝ) / (8 * (χ : ℝ)))) =
      localMagnusErrC χ χ_B T q * (n : ℝ) * (α * t) * Real.exp (-(R : ℝ) / (8 * (χ : ℝ))) := by
    field_simp [hr_pos.ne']
  calc ‖timeEvol (A + (α : ℂ) • B) t - (timeEvol A (t / (r : ℝ)) * V_step) ^ r‖
      ≤ (r : ℝ) * ‖timeEvol (A + (α : ℂ) • B) (t / (r : ℝ)) -
          timeEvol A (t / (r : ℝ)) * V_step‖ := hpow
    _ ≤ (r : ℝ) * (magnusTruncationConst χ (2 * χ_B + 1) q T * (n : ℝ) *
            (α * (2 * (χ_B : ℝ) + 1) * (t / (r : ℝ))) ^ (q + 1) +
          localMagnusErrC χ χ_B T q * (n : ℝ) * (α * (t / (r : ℝ))) *
            Real.exp (-(R : ℝ) / (8 * (χ : ℝ))) + ε_PF) :=
        mul_le_mul_of_nonneg_left hsingle hr_pos.le
    _ = magnusTruncationConst χ (2 * χ_B + 1) q T * (n : ℝ) *
            (α * (2 * (χ_B : ℝ) + 1) * t) ^ (q + 1) / (r : ℝ) ^ q +
          localMagnusErrC χ χ_B T q * (n : ℝ) * (α * t) * Real.exp (-(R : ℝ) / (8 * (χ : ℝ))) +
          (r : ℝ) * ε_PF := by
        rw [mul_add, mul_add, halg1, halg2]

/-- Section 3, main.tex:L345–360: when `A` is not fast-forwardable and `e^{-i A t / r}` is itself
approximated by `r'` substeps `(W_step)^r'` with single-substep unitary error `ε_A`, the total
error adds `(r * r') * ε_A` to the interaction-picture simulation error. -/
theorem norm_timeEvol_sub_interaction_double_step_pow {n r r' : ℕ} {α t ε_A ε_int : ℝ}
    {A B V_step W_step : QubitOp n}
    (hr' : 1 ≤ r') (hA : A.IsHermitian)
    (hV_unit : V_step ∈ unitary (QubitOp n)) (hW_unit : W_step ∈ unitary (QubitOp n))
    (hW_err : ‖timeEvol A (t / ((r : ℝ) * (r' : ℝ))) - W_step‖ ≤ ε_A)
    (hint : ‖timeEvol (A + (α : ℂ) • B) t - (timeEvol A (t / (r : ℝ)) * V_step) ^ r‖ ≤ ε_int) :
    ‖timeEvol (A + (α : ℂ) • B) t - (W_step ^ r' * V_step) ^ r‖ ≤
      ε_int + (r : ℝ) * (r' : ℝ) * ε_A := by
  have hA_step : timeEvol A (t / (r : ℝ)) = timeEvol A (t / ((r : ℝ) * (r' : ℝ))) ^ r' := by
    rw [timeEvol_eq_pow_div A (t / (r : ℝ)) hr', div_div]
  have hA_err : ‖timeEvol A (t / (r : ℝ)) - W_step ^ r'‖ ≤ (r' : ℝ) * ε_A := by
    rw [hA_step]
    calc ‖timeEvol A (t / ((r : ℝ) * (r' : ℝ))) ^ r' - W_step ^ r'‖
        ≤ (r' : ℝ) * ‖timeEvol A (t / ((r : ℝ) * (r' : ℝ))) - W_step‖ :=
          norm_pow_sub_pow_le_of_mem_unitary (timeEvol_mem_unitary hA _) hW_unit r'
      _ ≤ (r' : ℝ) * ε_A := mul_le_mul_of_nonneg_left hW_err (Nat.cast_nonneg r')
  have hpow_diff : ‖(timeEvol A (t / (r : ℝ)) * V_step) ^ r - (W_step ^ r' * V_step) ^ r‖ ≤
      (r : ℝ) * (r' : ℝ) * ε_A := by
    have hU1 : timeEvol A (t / (r : ℝ)) * V_step ∈ unitary (QubitOp n) :=
      mul_mem (timeEvol_mem_unitary hA _) hV_unit
    have hU2 : W_step ^ r' * V_step ∈ unitary (QubitOp n) :=
      mul_mem (Submonoid.pow_mem _ hW_unit r') hV_unit
    calc ‖(timeEvol A (t / (r : ℝ)) * V_step) ^ r - (W_step ^ r' * V_step) ^ r‖
        ≤ (r : ℝ) * ‖timeEvol A (t / (r : ℝ)) * V_step - W_step ^ r' * V_step‖ :=
          norm_pow_sub_pow_le_of_mem_unitary hU1 hU2 r
      _ = (r : ℝ) * ‖timeEvol A (t / (r : ℝ)) - W_step ^ r'‖ := by
          rw [← sub_mul, norm_mul_right_of_mem_unitary hV_unit]
      _ ≤ (r : ℝ) * ((r' : ℝ) * ε_A) := mul_le_mul_of_nonneg_left hA_err (Nat.cast_nonneg r)
      _ = (r : ℝ) * (r' : ℝ) * ε_A := by ring
  have htri := norm_sub_le_norm_sub_add_norm_sub (timeEvol (A + (α : ℂ) • B) t)
    ((timeEvol A (t / (r : ℝ)) * V_step) ^ r) ((W_step ^ r' * V_step) ^ r)
  linarith

end MultiStepSimulationAndTrotter

section PauliCountAndComplexityScaling

/-- Section 3, main.tex:L331: any site-grouped operator `∑ i ∈ Lattice n, Ω_site i` where each
`Ω_site i` is supported on a subset `S i` of at most `q + R` qubits admits a Pauli expansion with
at most `n * 4 ^ (q + R)` Pauli strings. -/
theorem pauli_expansion_local_magnus {n q R : ℕ} {S : ℕ → Finset ℕ} {Ω_site : ℕ → QubitOp n}
    (hsupp : ∀ i ∈ Lattice n, SupportedOn n (S i) (Ω_site i))
    (hcard : ∀ i ∈ Lattice n, (S i).card ≤ q + R) :
    ∃ (I : Finset (Σ i : ℕ, S i → Fin 4)) (coeff : (Σ i : ℕ, S i → Fin 4) → ℂ)
      (P_op : (Σ i : ℕ, S i → Fin 4) → QubitOp n),
      I.card ≤ n * 4 ^ (q + R) ∧
      (∀ x ∈ I, P_op x ∈ unitary (QubitOp n) ∧ ‖P_op x‖ = 1) ∧
      ∑ i ∈ Lattice n, Ω_site i = ∑ x ∈ I, coeff x • P_op x := by
  classical
  have hexp : ∀ i : {i // i ∈ Lattice n},
      ∃ (hS : S i.1 ⊆ Lattice n) (c : (S i.1 → Fin 4) → ℂ),
        Ω_site i.1 = ∑ P : S i.1 → Fin 4, c P • pauliOp hS P := fun i => by
    rcases pauli_expansion_global (hsupp i.1 i.2) with ⟨hS, c, hEq, _, _⟩
    exact ⟨hS, c, hEq⟩
  choose hS coeff_i hEq_i using hexp
  let I : Finset (Σ i : ℕ, S i → Fin 4) := (Lattice n).sigma fun i => Finset.univ
  let coeff : (Σ i : ℕ, S i → Fin 4) → ℂ := fun x =>
    if hi : x.1 ∈ Lattice n then coeff_i ⟨x.1, hi⟩ x.2 else 0
  let P_op : (Σ i : ℕ, S i → Fin 4) → QubitOp n := fun x =>
    if hi : x.1 ∈ Lattice n then pauliOp (hS ⟨x.1, hi⟩) x.2 else 1
  refine ⟨I, coeff, P_op, ?_, fun x hx => ?_, ?_⟩
  · dsimp only [I]
    rw [Finset.card_sigma]
    calc ∑ i ∈ Lattice n, (Finset.univ : Finset (S i → Fin 4)).card
        = ∑ i ∈ Lattice n, 4 ^ (S i).card := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_coe]
      _ ≤ ∑ _i ∈ Lattice n, 4 ^ (q + R) :=
          Finset.sum_le_sum fun i hi => Nat.pow_le_pow_right (by norm_num) (hcard i hi)
      _ = n * 4 ^ (q + R) := by rw [Finset.sum_const, card_lattice, smul_eq_mul]
  · have hi : x.1 ∈ Lattice n := (Finset.mem_sigma.mp hx).1
    dsimp only [P_op]
    simp only [hi, ↓reduceDIte]
    exact ⟨pauliOp_mem_unitary _ _, norm_pauliOp _ _⟩
  · dsimp only [I]
    rw [Finset.sum_sigma, ← Finset.sum_attach (Lattice n) Ω_site,
      ← Finset.sum_attach (Lattice n) (fun i => ∑ P : S i → Fin 4, coeff ⟨i, P⟩ • P_op ⟨i, P⟩)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hEq_i i]
    refine Finset.sum_congr rfl fun P _ => ?_
    dsimp only [coeff, P_op]
    simp only [i.2, ↓reduceDIte]

/-- Section 3, main.tex:L332–333: polynomial Pauli-count bound for logarithmic light-cone radius.
If `R ≤ 8 χ log (n t) + θ` with `n ≥ 1` and `t > 0`, then
`n * 4 ^ (q + R) ≤ 4 ^ q * 4 ^ θ * n * (n t) ^ (8 χ log 4)`,
establishing the paper's verbatim exponent `γ = 8 χ log 4`. -/
theorem pauli_count_poly_of_log_R {n χ q R : ℕ} {t θ : ℝ}
    (hn : 1 ≤ n) (ht : 0 < t)
    (hR : (R : ℝ) ≤ 8 * (χ : ℝ) * Real.log ((n : ℝ) * t) + θ) :
    (n : ℝ) * (4 : ℝ) ^ (q + R) ≤
      (4 : ℝ) ^ q * (4 : ℝ) ^ θ * (n : ℝ) * ((n : ℝ) * t) ^ (8 * (χ : ℝ) * Real.log 4) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hnt_pos : 0 < (n : ℝ) * t := mul_pos hn_pos ht
  have h4_pos : (0 : ℝ) < (4 : ℝ) := by norm_num
  have h4R_le : (4 : ℝ) ^ R ≤ (4 : ℝ) ^ θ * ((n : ℝ) * t) ^ (8 * (χ : ℝ) * Real.log 4) := by
    rw [← Real.rpow_natCast (4 : ℝ) R]
    calc (4 : ℝ) ^ (R : ℝ)
        ≤ (4 : ℝ) ^ (8 * (χ : ℝ) * Real.log ((n : ℝ) * t) + θ) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hR
      _ = (4 : ℝ) ^ (8 * (χ : ℝ) * Real.log ((n : ℝ) * t)) * (4 : ℝ) ^ θ :=
          Real.rpow_add h4_pos _ _
      _ = (4 : ℝ) ^ θ * ((n : ℝ) * t) ^ (8 * (χ : ℝ) * Real.log 4) := by
          rw [mul_comm]
          congr 1
          rw [Real.rpow_def_of_pos h4_pos, Real.rpow_def_of_pos hnt_pos]
          congr 1
          ring
  rw [pow_add]
  calc (n : ℝ) * ((4 : ℝ) ^ q * (4 : ℝ) ^ R)
      = ((4 : ℝ) ^ q * (n : ℝ)) * (4 : ℝ) ^ R := by ring
    _ ≤ ((4 : ℝ) ^ q * (n : ℝ)) * ((4 : ℝ) ^ θ * ((n : ℝ) * t) ^ (8 * (χ : ℝ) * Real.log 4)) :=
        mul_le_mul_of_nonneg_left h4R_le (by positivity)
    _ = (4 : ℝ) ^ q * (4 : ℝ) ^ θ * (n : ℝ) * ((n : ℝ) * t) ^ (8 * (χ : ℝ) * Real.log 4) := by
        ring

/-- Section 3, main.tex:L321: choosing `R ≥ 8 χ log (C n t / ε)` keeps the light-cone truncation
error `C n t e^{-R / (8 χ)} ≤ ε`. -/
theorem lightCone_error_le_of_radius {χ R : ℕ} {C n_real t ε : ℝ}
    (hχ : 1 ≤ χ) (hC : 0 < C) (hn : 0 < n_real) (ht : 0 < t) (hε : 0 < ε)
    (hR : 8 * (χ : ℝ) * Real.log (C * n_real * t / ε) ≤ (R : ℝ)) :
    C * n_real * t * Real.exp (-(R : ℝ) / (8 * (χ : ℝ))) ≤ ε := by
  have h8χ : (0 : ℝ) < 8 * (χ : ℝ) := by positivity
  have hdiv : Real.log (C * n_real * t / ε) ≤ (R : ℝ) / (8 * (χ : ℝ)) :=
    (le_div_iff₀ h8χ).mpr (by linarith)
  have hexp : Real.exp (-(R : ℝ) / (8 * (χ : ℝ))) ≤ ε / (C * n_real * t) := by
    have h1 : Real.exp (-(R : ℝ) / (8 * (χ : ℝ))) ≤
        Real.exp (-Real.log (C * n_real * t / ε)) := by
      apply Real.exp_le_exp.mpr
      rw [neg_div]
      linarith
    have h2 : Real.exp (-Real.log (C * n_real * t / ε)) = ε / (C * n_real * t) := by
      rw [Real.exp_neg, Real.exp_log (by positivity), inv_div]
    rwa [h2] at h1
  calc C * n_real * t * Real.exp (-(R : ℝ) / (8 * (χ : ℝ)))
      ≤ C * n_real * t * (ε / (C * n_real * t)) :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = ε := mul_div_cancel₀ ε (by positivity)

/-- Section 3, main.tex:L323–326: choosing `r ≥ (C n (α t)^{q + 1} / ε)^{1 / q}` keeps the `r`-step
Magnus/product-formula error `C n (α t)^{q + 1} / r^q ≤ ε`. -/
theorem step_error_le_of_step_count {q r : ℕ} {C n_real α t ε : ℝ}
    (hq : 1 ≤ q) (hC : 0 ≤ C) (hn : 0 ≤ n_real) (hα : 0 ≤ α) (ht : 0 ≤ t) (hε : 0 < ε)
    (hr_pos : 0 < (r : ℝ))
    (hr_ge : (C * n_real * (α * t) ^ (q + 1) / ε) ^ ((1 : ℝ) / (q : ℝ)) ≤ (r : ℝ)) :
    C * n_real * (α * t) ^ (q + 1) / (r : ℝ) ^ q ≤ ε := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hbase_nn : 0 ≤ C * n_real * (α * t) ^ (q + 1) / ε := by positivity
  have hpow : C * n_real * (α * t) ^ (q + 1) / ε ≤ (r : ℝ) ^ q := by
    have h1 := Real.rpow_le_rpow (Real.rpow_nonneg hbase_nn _) hr_ge hq_pos.le
    rw [← Real.rpow_mul hbase_nn, one_div_mul_cancel hq_pos.ne', Real.rpow_one,
      Real.rpow_natCast] at h1
    exact h1
  rw [div_le_iff₀ (pow_pos hr_pos q)]
  have hmul := (div_le_iff₀ hε).mp hpow
  linarith

end PauliCountAndComplexityScaling

section NonVacuityWitness

/-- Two-qubit disordered `Z`-field Hamiltonian `A = Z_0 + (1/2) Z_1` (an `n = 2` instance of the
Section 3 disordered XY benchmark, line 396). -/
def xyTwoQubitA : QubitOp 2 :=
  singleSitePauli (n := 2) (i := 0) (mem_lattice.mpr (by omega)) 3 +
  ((1 / 2 : ℝ) • singleSitePauli (n := 2) (i := 1) (mem_lattice.mpr (by omega)) 3)

/-- Two-qubit `XX` interaction Hamiltonian `B = X_0 X_1`. -/
def xyTwoQubitB : QubitOp 2 :=
  singleSitePauli (n := 2) (i := 0) (mem_lattice.mpr (by omega)) 1 *
  singleSitePauli (n := 2) (i := 1) (mem_lattice.mpr (by omega)) 1

lemma isGeometricallyLocal_xyTwoQubitA : IsGeometricallyLocal 2 1 xyTwoQubitA := by
  refine isGeometricallyLocal_iff.mpr
    ⟨fun i => {i},
     fun i => if hi : i ∈ Lattice 2 then
       (if i = 0 then (1 : ℝ) else 1 / 2) • singleSitePauli hi 3 else 0,
     ?_, fun i hi => ?_⟩
  · change xyTwoQubitA = ∑ i ∈ Finset.range 2,
      if hi : i ∈ Lattice 2 then
        (if i = 0 then (1 : ℝ) else 1 / 2) • singleSitePauli hi 3 else 0
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    have h0 : (0 : ℕ) ∈ Lattice 2 := mem_lattice.mpr (by omega)
    have h1 : (1 : ℕ) ∈ Lattice 2 := mem_lattice.mpr (by omega)
    simp [xyTwoQubitA, h0, h1]
  · simp only [hi, ↓reduceDIte]
    have hherm : ((if i = 0 then (1 : ℝ) else 1 / 2) • singleSitePauli hi 3).IsHermitian := by
      change star _ = _
      rw [star_smul, star_trivial]
      exact congrArg ((if i = 0 then (1 : ℝ) else 1 / 2) • ·) (singleSitePauli_isHermitian hi 3)
    have hnorm : ‖(if i = 0 then (1 : ℝ) else 1 / 2) • singleSitePauli hi 3‖ ≤ 1 := by
      rw [norm_smul, norm_singleSitePauli hi 3, mul_one, Real.norm_eq_abs]
      split_ifs <;> norm_num
    refine ⟨hherm, hnorm, Finset.singleton_subset_iff.mpr hi, Finset.mem_singleton_self i, ?_,
      (supportedOn_singleSitePauli hi 3).smul_real _⟩
    intro x hx y hy
    rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy, Nat.dist_self]
    omega

lemma isGeometricallyLocal_xyTwoQubitB : IsGeometricallyLocal 2 1 xyTwoQubitB := by
  refine isGeometricallyLocal_iff.mpr
    ⟨fun i => if i = 0 then {0, 1} else {i},
     fun i => if i = 0 then xyTwoQubitB else 0,
     ?_, fun i hi => ?_⟩
  · change xyTwoQubitB = ∑ i ∈ Finset.range 2, if i = 0 then xyTwoQubitB else 0
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp
  · by_cases hi0 : i = 0
    · subst hi0
      have h0 : (0 : ℕ) ∈ Lattice 2 := mem_lattice.mpr (by omega)
      have h1 : (1 : ℕ) ∈ Lattice 2 := mem_lattice.mpr (by omega)
      have hcomm := commute_singleSitePauli h0 h1 (by decide : (0 : ℕ) ≠ 1) 1 1
      have hherm : xyTwoQubitB.IsHermitian := by
        rw [Matrix.IsHermitian, xyTwoQubitB, Matrix.conjTranspose_mul,
          (singleSitePauli_isHermitian h0 1).eq, (singleSitePauli_isHermitian h1 1).eq]
        exact hcomm.symm.eq
      have hnorm : ‖xyTwoQubitB‖ ≤ 1 := by
        rw [xyTwoQubitB, norm_mul_left_of_mem_unitary (singleSitePauli_mem_unitary h0 1),
          norm_singleSitePauli h1 1]
      have hsupp : SupportedOn 2 ({0, 1} : Finset ℕ) xyTwoQubitB := by
        have hsub0 : ({0} : Finset ℕ) ⊆ ({0, 1} : Finset ℕ) := by decide
        have hsub1 : ({1} : Finset ℕ) ⊆ ({0, 1} : Finset ℕ) := by decide
        have hsubL : ({0, 1} : Finset ℕ) ⊆ Lattice 2 := by decide
        exact ((supportedOn_singleSitePauli h0 1).mono hsub0 hsubL).mul
          ((supportedOn_singleSitePauli h1 1).mono hsub1 hsubL)
      simp only [↓reduceIte]
      refine ⟨hherm, hnorm, by decide, by decide, ?_, hsupp⟩
      intro x hx y hy
      have hx' : x = 0 ∨ x = 1 := by simpa using hx
      have hy' : y = 0 ∨ y = 1 := by simpa using hy
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl <;> decide
    · simp only [hi0, ↓reduceIte]
      refine ⟨Matrix.isHermitian_zero, by simp, Finset.singleton_subset_iff.mpr hi,
        Finset.mem_singleton_self i, ?_, supportedOn_zero (Finset.singleton_subset_iff.mpr hi)⟩
      intro x hx y hy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy, Nat.dist_self]
      omega

lemma isKLocal_xyTwoQubitB : IsKLocal 2 2 1 xyTwoQubitB := by
  classical
  have h0 : (0 : ℕ) ∈ Lattice 2 := mem_lattice.mpr (by omega)
  have h1 : (1 : ℕ) ∈ Lattice 2 := mem_lattice.mpr (by omega)
  have hsubL : ({0, 1} : Finset ℕ) ⊆ Lattice 2 := by decide
  have hmemP : ({0, 1} : Finset ℕ) ∈ (Lattice 2).powerset := Finset.mem_powerset.mpr hsubL
  have hcomm := commute_singleSitePauli h0 h1 (by decide : (0 : ℕ) ≠ 1) 1 1
  have hherm : xyTwoQubitB.IsHermitian := by
    rw [Matrix.IsHermitian, xyTwoQubitB, Matrix.conjTranspose_mul,
      (singleSitePauli_isHermitian h0 1).eq, (singleSitePauli_isHermitian h1 1).eq]
    exact hcomm.symm.eq
  have hnorm : ‖xyTwoQubitB‖ ≤ 1 := by
    rw [xyTwoQubitB, norm_mul_left_of_mem_unitary (singleSitePauli_mem_unitary h0 1),
      norm_singleSitePauli h1 1]
  have hsupp : SupportedOn 2 ({0, 1} : Finset ℕ) xyTwoQubitB := by
    have hsub0 : ({0} : Finset ℕ) ⊆ ({0, 1} : Finset ℕ) := by decide
    have hsub1 : ({1} : Finset ℕ) ⊆ ({0, 1} : Finset ℕ) := by decide
    exact ((supportedOn_singleSitePauli h0 1).mono hsub0 hsubL).mul
      ((supportedOn_singleSitePauli h1 1).mono hsub1 hsubL)
  refine isKLocal_iff.mpr ⟨fun X => if X = ({0, 1} : Finset ℕ) then xyTwoQubitB else 0,
    ?_, by simp only [show (∅ : Finset ℕ) ≠ {0, 1} by decide, ↓reduceIte],
    fun X hX => ?_, fun i _ => ?_⟩
  · simp [hmemP]
  · by_cases hX01 : X = ({0, 1} : Finset ℕ)
    · subst hX01
      simp only [↓reduceIte]
      exact ⟨hherm, hsupp, fun hlt => by simp at hlt⟩
    · simp only [hX01, ↓reduceIte]
      exact ⟨Matrix.isHermitian_zero, supportedOn_zero (Finset.mem_powerset.mp hX),
        fun _ => trivial⟩
  · calc ∑ X ∈ (Lattice 2).powerset with i ∈ X,
            ‖if X = ({0, 1} : Finset ℕ) then xyTwoQubitB else 0‖
        ≤ ∑ X ∈ (Lattice 2).powerset,
            ‖if X = ({0, 1} : Finset ℕ) then xyTwoQubitB else 0‖ :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun _ _ _ => norm_nonneg _
      _ = ‖xyTwoQubitB‖ := by
          rw [Finset.sum_eq_single ({0, 1} : Finset ℕ)]
          · simp
          · intro X _ hX; simp [hX]
          · intro h; exact absurd hmemP h
      _ ≤ 1 := hnorm

/-- Non-commutativity of the 2-qubit witness (`‖[Z_0 + (1/2) Z_1, X_0 X_1]‖ ≥ 1`), confirming
genuine non-abelian dynamics on a 2-local interacting lattice model. -/
theorem xyTwoQubit_noncomm : ⁅xyTwoQubitA, xyTwoQubitB⁆ ≠ 0 := by
  have h0 : (0 : ℕ) ∈ Lattice 2 := mem_lattice.mpr (by omega)
  have h1 : (1 : ℕ) ∈ Lattice 2 := mem_lattice.mpr (by omega)
  set Z0 := singleSitePauli h0 3
  set Z1 := singleSitePauli h1 3
  set X0 := singleSitePauli h0 1
  set X1 := singleSitePauli h1 1
  set Y0 := singleSitePauli h0 2
  set Y1 := singleSitePauli h1 2
  have hcZ0X1 : Z0 * X1 = X1 * Z0 :=
    (commute_singleSitePauli h0 h1 (by decide : (0 : ℕ) ≠ 1) 3 1).eq
  have hcZ1X0 : Z1 * X0 = X0 * Z1 :=
    (commute_singleSitePauli h1 h0 (by decide : (1 : ℕ) ≠ 0) 3 1).eq
  have hlie_eq : ⁅xyTwoQubitA, xyTwoQubitB⁆ =
      (2 * Complex.I) • (Y0 * X1) + (1 / 2 : ℝ) • ((2 * Complex.I) • (X0 * Y1)) := by
    have h1eq : ⁅Z0, X0 * X1⁆ = ⁅Z0, X0⁆ * X1 := by
      simp only [Ring.lie_def, sub_mul, mul_assoc, ← hcZ0X1]
    have h2eq : ⁅Z1, X0 * X1⁆ = X0 * ⁅Z1, X1⁆ := by
      simp only [Ring.lie_def, mul_sub, ← mul_assoc, hcZ1X0]
    calc ⁅Z0 + (1 / 2 : ℝ) • Z1, X0 * X1⁆
        = ⁅Z0, X0 * X1⁆ + (1 / 2 : ℝ) • ⁅Z1, X0 * X1⁆ := by
          simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_sub]
          abel
      _ = ⁅Z0, X0⁆ * X1 + (1 / 2 : ℝ) • (X0 * ⁅Z1, X1⁆) := by rw [h1eq, h2eq]
      _ = ((2 * Complex.I) • Y0) * X1 + (1 / 2 : ℝ) • (X0 * ((2 * Complex.I) • Y1)) := by
          rw [lie_singleSitePauli_z_x h0, lie_singleSitePauli_z_x h1]
      _ = (2 * Complex.I) • (Y0 * X1) + (1 / 2 : ℝ) • ((2 * Complex.I) • (X0 * Y1)) := by
          rw [smul_mul_assoc, mul_smul_comm]
  have hnorm1 : ‖(2 * Complex.I) • (Y0 * X1)‖ = 2 := by
    rw [norm_smul, norm_mul, show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_I, mul_one,
      norm_mul_left_of_mem_unitary (singleSitePauli_mem_unitary h0 2),
      norm_singleSitePauli h1 1, mul_one]
  have hnorm2 : ‖(1 / 2 : ℝ) • ((2 * Complex.I) • (X0 * Y1))‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), norm_smul, norm_mul,
      show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_I, mul_one,
      norm_mul_left_of_mem_unitary (singleSitePauli_mem_unitary h0 1),
      norm_singleSitePauli h1 2, mul_one]
    norm_num
  intro hzero
  rw [hlie_eq] at hzero
  have heq : (2 * Complex.I) • (Y0 * X1) = -((1 / 2 : ℝ) • ((2 * Complex.I) • (X0 * Y1))) :=
    eq_neg_of_add_eq_zero_left hzero
  have hbad : ‖(2 * Complex.I) • (Y0 * X1)‖ = ‖(1 / 2 : ℝ) • ((2 * Complex.I) • (X0 * Y1))‖ := by
    rw [heq, norm_neg]
  linarith

/-- Joint non-vacuity witness for Theorem 1 (`thm_magnus_truncation_error`) on the non-commuting
2-qubit XY model (`n = 2`, `χ = 1`, `k = 2`, `d = 1`, `q = 2`, `α = 1/4`, `t = 1`, `T = 1`). -/
theorem xyTwoQubit_thm1_witness :
    ⁅xyTwoQubitA, xyTwoQubitB⁆ ≠ 0 ∧
    ‖interactionUnitary xyTwoQubitA xyTwoQubitB (1 / 4) 1 -
        NormedSpace.exp (truncatedMagnus (interactionHam xyTwoQubitA xyTwoQubitB (1 / 4)) 2 1)‖ ≤
      magnusTruncationConst 1 2 2 1 * (2 : ℝ) * ((1 / 4 : ℝ) * 1 * 1) ^ 3 :=
  ⟨xyTwoQubit_noncomm,
   thm_magnus_truncation_error (n := 2) (χ := 1) (k := 2) (q := 2) (T := 1)
     le_rfl (by omega) (by omega) (by norm_num) ⟨by norm_num, le_rfl⟩ (by norm_num)
     isGeometricallyLocal_xyTwoQubitA isKLocal_xyTwoQubitB⟩

/-- Joint non-vacuity witness for `approx_truncatedMagnus_geometrically_local` on the non-commuting
2-qubit XY model (`n = 2`, `χ = 1`, `χ_B = 1`, `q = 2`, `R = 2`, `α = 1/4`, `t = 1`, `T = 1`). -/
theorem xyTwoQubit_localMagnus_witness :
    ∃ Ω_loc_site : ℕ → QubitOp 2,
      (∀ i ∈ Lattice 2, (Ω_loc_site i)ᴴ = -Ω_loc_site i) ∧
      (∀ i ∈ Lattice 2, SupportedOn 2 (intervalSupp 2 2 2 i) (Ω_loc_site i)) ∧
      IsConcentratedHam 2 (localMagnusConcC 1 1 1 2) (2 ^ (2 + 1) * (1 : ℝ)) 2 ((1 / 4 : ℝ) * 1)
        (∑ i ∈ Lattice 2, Ω_loc_site i) ∧
      ‖truncatedMagnus (interactionHam xyTwoQubitA xyTwoQubitB (1 / 4)) 2 1 -
          ∑ i ∈ Lattice 2, Ω_loc_site i‖ ≤
        localMagnusErrC 1 1 1 2 * (2 : ℝ) * ((1 / 4 : ℝ) * 1) *
          Real.exp (-(2 : ℝ) / (8 * (1 : ℝ))) := by
  simpa using approx_truncatedMagnus_geometrically_local (n := 2) (χ := 1) (χ_B := 1) (q := 2)
    (R := 2) (α := 1 / 4) (T := 1) (t := 1) le_rfl (by omega) (by norm_num) ⟨by norm_num, le_rfl⟩
    (by norm_num) isGeometricallyLocal_xyTwoQubitA isGeometricallyLocal_xyTwoQubitB

end NonVacuityWitness

end Papers.arxiv_2404_02966
