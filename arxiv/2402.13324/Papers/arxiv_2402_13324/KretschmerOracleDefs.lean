module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Bouaziz--Ermann, Garazi Muguruza,
   "Quantum Pseudorandomness Cannot Be Shrunk In a Black-Box Way", arXiv:2402.13324,
   https://arxiv.org/abs/2402.13324. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2402_13324.GaussianConcentration

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Kretschmer Oracle Definitions

Core state-space, measure, reflection, and 3-branch oracle definitions for Kretschmer's quantum
oracle separation (Theorem `thm:kre21`, `main.tex:345-353`):

* `bitsToNat` and `natToBits`: little-endian bit-list / natural-number conversion for rectangular
  tomography indexing.
* `StateIdx`, `StateSpace`, `kretschmerMeasure`, and finite index sets (`activeIdxFinset`,
  `highIdxFinset`, `lowIdxFinset`, `levelIdxFinset`).
* `swapReflection`: the involutive unitary reflection swapping `|0^{λ+1}⟩` and `|1, ψ⟩`, with exact
  unitarity and operator-norm Lipschitz bound `‖W_ψ v - W_φ v‖ ≤ 3 ‖ψ - φ‖ ‖v‖`.
* `kretschmerOracle`: 3-branch controlled quantum oracle dispatching on control bit `z 0` and mode
  bit `z 1` between identity (`z 0 = false`), a classical oracle `C` (`z 0 = true, z 1 = false`),
  and keyed swap reflections `W_{Ψ ⟨λ, k⟩}` (`z 0 = true, z 1 = true`).
-/

public section

namespace Papers.arxiv_2402_13324

open Cslib.Quantum Turing.MultiTapeTM MeasureTheory ProbabilityTheory Finset
open scoped BigOperators

/-! ### Bit-list / natural-number little-endian conversion -/

/-- Little-endian natural number value of a bit list. -/
def bitsToNat : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * bitsToNat bs

theorem bitsToNat_nil : bitsToNat [] = 0 := by rfl

theorem bitsToNat_cons (b : Bool) (bs : List Bool) :
    bitsToNat (b :: bs) = (if b then 1 else 0) + 2 * bitsToNat bs := by rfl

theorem bitsToNat_lt_two_pow : ∀ l : List Bool, bitsToNat l < 2 ^ l.length
  | [] => by simp [bitsToNat]
  | b :: bs => by
    have ih := bitsToNat_lt_two_pow bs
    simp only [bitsToNat, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

/-- Little-endian `len`-bit expansion of `v : ℕ`, written as a `foldl` over `List.range len` for
direct polynomial-time computability. -/
def natToBits (len v : ℕ) : List Bool :=
  ((List.range len).foldl
    (fun (st : ℕ × List Bool) _ => (st.1 / 2, st.2 ++ [decide (st.1 % 2 = 1)]))
    (v, [])).2

theorem natToBits_eq (len v : ℕ) :
    natToBits len v =
      ((List.range len).foldl
        (fun (st : ℕ × List Bool) _ => (st.1 / 2, st.2 ++ [decide (st.1 % 2 = 1)]))
        (v, [])).2 := by
  rfl

private theorem foldl_natToBits_aux (l : List ℕ) (v : ℕ) (acc : List Bool) :
    (l.foldl (fun (st : ℕ × List Bool) _ => (st.1 / 2, st.2 ++ [decide (st.1 % 2 = 1)]))
      (v, acc)).2 =
      acc ++ (l.foldl (fun (st : ℕ × List Bool) _ =>
        (st.1 / 2, st.2 ++ [decide (st.1 % 2 = 1)])) (v, [])).2 := by
  induction l generalizing v acc with
  | nil => simp
  | cons _ rest ih =>
    simp only [List.foldl_cons, List.nil_append]
    rw [ih (v / 2) (acc ++ [decide (v % 2 = 1)]), ih (v / 2) [decide (v % 2 = 1)],
      List.append_assoc]

theorem natToBits_zero (v : ℕ) : natToBits 0 v = [] := by rfl

theorem natToBits_succ (len v : ℕ) :
    natToBits (len + 1) v = decide (v % 2 = 1) :: natToBits len (v / 2) := by
  unfold natToBits
  have hr : List.range (len + 1) = 0 :: (List.range len).map Nat.succ :=
    List.range_succ_eq_map
  rw [hr, List.foldl_cons, List.nil_append, foldl_natToBits_aux, List.singleton_append]
  congr 1
  have hmap : ∀ (l : List ℕ) (st : ℕ × List Bool),
      (l.map Nat.succ).foldl
        (fun (s : ℕ × List Bool) _ => (s.1 / 2, s.2 ++ [decide (s.1 % 2 = 1)])) st =
      l.foldl
        (fun (s : ℕ × List Bool) _ => (s.1 / 2, s.2 ++ [decide (s.1 % 2 = 1)])) st := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons _ rest ih => intro st; simp [List.foldl_cons, ih]
  rw [hmap]

theorem length_natToBits (len v : ℕ) : (natToBits len v).length = len := by
  induction len generalizing v with
  | zero => rfl
  | succ len ih => simp [natToBits_succ, ih]

theorem natToBits_bitsToNat : ∀ l : List Bool, natToBits l.length (bitsToNat l) = l
  | [] => rfl
  | b :: bs => by
    rw [List.length_cons, natToBits_succ, bitsToNat_cons]
    cases b <;> simp [Nat.add_mul_div_left, natToBits_bitsToNat bs]

theorem bitsToNat_natToBits {len v : ℕ} (hv : v < 2 ^ len) :
    bitsToNat (natToBits len v) = v := by
  induction len generalizing v with
  | zero =>
    simp only [pow_zero] at hv
    simp [natToBits_zero, bitsToNat_nil]
    omega
  | succ len ih =>
    rw [natToBits_succ, bitsToNat_cons]
    have hv2 : v / 2 < 2 ^ len := by
      rw [pow_succ'] at hv
      omega
    rw [ih hv2]
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;> simp [h] <;> omega

/-! ### Countable Haar product space for Kretschmer's oracle -/

/-- Index of a keyed Haar-random state `(λ, k)` with `k ∈ {0,1}^λ`. -/
abbrev StateIdx := Σ lam : ℕ, Fin lam → Bool

/-- Full family of keyed pure states across all security parameters `λ ∈ ℕ`. -/
abbrev StateSpace := (p : StateIdx) → Qubits p.1

/-- Infinite product Haar measure `∏_{(λ, k)} ℋ_λ` on `StateSpace`. -/
noncomputable def kretschmerMeasure : Measure StateSpace :=
  Measure.infinitePi fun p : StateIdx => haarStateMeasure p.1

theorem kretschmerMeasure_eq :
    kretschmerMeasure = Measure.infinitePi fun p : StateIdx => haarStateMeasure p.1 := by
  rfl

instance instIsProbabilityMeasureKretschmer : IsProbabilityMeasure kretschmerMeasure := by
  unfold kretschmerMeasure
  infer_instance

/-- Almost every draw `Ψ ~ kretschmerMeasure` consists exclusively of unit-norm states. -/
theorem ae_norm_eq_one_kretschmerMeasure :
    ∀ᵐ Ψ ∂kretschmerMeasure, ∀ p : StateIdx, ‖Ψ p‖ = 1 := by
  rw [ae_all_iff]
  intro p
  have hmp : MeasurePreserving (fun Ψ : StateSpace => Ψ p)
      kretschmerMeasure (haarStateMeasure p.1) :=
    ⟨measurable_pi_apply p,
      Measure.infinitePi_map_eval (μ := fun q : StateIdx => haarStateMeasure q.1) p⟩
  exact hmp.quasiMeasurePreserving.ae (ae_norm_eq_one_haarStateMeasure p.1)

/-- All state indices `(λ, k)` accessible on quantum registers of width at most `W`. -/
def activeIdxFinset (W : ℕ) : Finset StateIdx :=
  (Finset.range (W + 1)).sigma fun m => if 2 * m + 3 ≤ W then Finset.univ else ∅

theorem mem_activeIdxFinset {W : ℕ} {p : StateIdx} :
    p ∈ activeIdxFinset W ↔ 2 * p.1 + 3 ≤ W := by
  simp only [activeIdxFinset, Finset.mem_sigma, Finset.mem_range]
  constructor
  · rintro ⟨_, h⟩
    split_ifs at h with hle
    · exact hle
    · exact (Finset.notMem_empty _ h).elim
  · intro hle
    refine ⟨by omega, ?_⟩
    simp [hle]

/-- High-level state indices (`M ≤ λ` and `2 λ + 3 ≤ W`). -/
def highIdxFinset (M W : ℕ) : Finset StateIdx :=
  (activeIdxFinset W).filter fun p => M ≤ p.1

theorem mem_highIdxFinset {M W : ℕ} {p : StateIdx} :
    p ∈ highIdxFinset M W ↔ M ≤ p.1 ∧ 2 * p.1 + 3 ≤ W := by
  simp only [highIdxFinset, Finset.mem_filter, mem_activeIdxFinset, and_comm]

/-- Low-level state indices (`λ < M` and `2 λ + 3 ≤ W`). -/
def lowIdxFinset (M W : ℕ) : Finset StateIdx :=
  (activeIdxFinset W).filter fun p => p.1 < M

theorem mem_lowIdxFinset {M W : ℕ} {p : StateIdx} :
    p ∈ lowIdxFinset M W ↔ p.1 < M ∧ 2 * p.1 + 3 ≤ W := by
  simp only [lowIdxFinset, Finset.mem_filter, mem_activeIdxFinset, and_comm]

/-- All `2^lam` state indices at a fixed level `lam`. -/
def levelIdxFinset (lam : ℕ) : Finset StateIdx :=
  Finset.univ.map ⟨fun k : Fin lam → Bool => ⟨lam, k⟩, fun _ _ h => eq_of_heq (Sigma.mk.inj h).2⟩

theorem mem_levelIdxFinset {lam : ℕ} {p : StateIdx} :
    p ∈ levelIdxFinset lam ↔ p.1 = lam := by
  simp only [levelIdxFinset, Finset.mem_map, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨k, rfl⟩; rfl
  · rcases p with ⟨m, k⟩
    rintro rfl
    exact ⟨k, rfl⟩

/-! ### Involutive swap reflection `W_ψ` on `Qubits (lam + 1)` -/

/-- The all-zero computational basis state `|0^n⟩`. -/
noncomputable def zeroKet (n : ℕ) : Qubits n :=
  ket fun _ => false

theorem norm_zeroKet (n : ℕ) : ‖zeroKet n‖ = 1 :=
  norm_ket _

/-- Embed an `lam`-qubit state `ψ` into the `|1⟩`-flag subspace of `Qubits (lam + 1)`:
`|1⟩ ⊗ |ψ⟩`. -/
noncomputable def oneState {lam : ℕ} (ψ : Qubits lam) : Qubits (lam + 1) :=
  WithLp.toLp 2 fun z => if z 0 then ψ.ofLp (fun i => z i.succ) else 0

theorem oneState_ofLp {lam : ℕ} (ψ : Qubits lam) (z : Fin (lam + 1) → Bool) :
    (oneState ψ).ofLp z = if z 0 then ψ.ofLp (fun i => z i.succ) else 0 := by
  rfl

theorem oneState_add {lam : ℕ} (ψ φ : Qubits lam) :
    oneState (ψ + φ) = oneState ψ + oneState φ := by
  ext z
  simp only [oneState_ofLp, WithLp.ofLp_add, Pi.add_apply]
  split_ifs <;> simp

theorem oneState_sub {lam : ℕ} (ψ φ : Qubits lam) :
    oneState (ψ - φ) = oneState ψ - oneState φ := by
  ext z
  simp only [oneState_ofLp, WithLp.ofLp_sub, Pi.sub_apply]
  split_ifs <;> simp

theorem oneState_smul {lam : ℕ} (c : ℂ) (ψ : Qubits lam) :
    oneState (c • ψ) = c • oneState ψ := by
  ext z
  simp only [oneState_ofLp, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

private def headTailEquiv (lam : ℕ) : Bool × (Fin lam → Bool) ≃ (Fin (lam + 1) → Bool) where
  toFun p := Fin.cons (α := fun _ => Bool) p.1 p.2
  invFun z := (z 0, fun i => z i.succ)
  left_inv p := by ext <;> simp
  right_inv z := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp

theorem norm_oneState {lam : ℕ} (ψ : Qubits lam) : ‖oneState ψ‖ = ‖ψ‖ := by
  have hsq : ‖oneState ψ‖ ^ 2 = ‖ψ‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
      ← (headTailEquiv lam).sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
    have hfalse : ∑ w : Fin lam → Bool, ‖(oneState ψ).ofLp (headTailEquiv lam (false, w))‖ ^ 2 =
        0 := by
      refine Finset.sum_eq_zero fun w _ => ?_
      simp [oneState_ofLp, headTailEquiv]
    have htrue : ∑ w : Fin lam → Bool, ‖(oneState ψ).ofLp (headTailEquiv lam (true, w))‖ ^ 2 =
        ∑ w : Fin lam → Bool, ‖ψ.ofLp w‖ ^ 2 := by
      refine Finset.sum_congr rfl fun w _ => ?_
      simp [oneState_ofLp, headTailEquiv]
    rw [hfalse, htrue, add_zero]
  nlinarith [norm_nonneg (oneState ψ), norm_nonneg ψ]

theorem inner_zeroKet_oneState {lam : ℕ} (ψ : Qubits lam) :
    inner ℂ (zeroKet (lam + 1)) (oneState ψ) = 0 := by
  rw [PiLp.inner_apply]
  refine Finset.sum_eq_zero fun z _ => ?_
  by_cases hz : z 0 = true
  · have hne : z ≠ fun _ => false := fun h => by
      have := congrFun h 0
      simp [hz] at this
    simp [zeroKet, ket_apply, hne]
  · simp [oneState_ofLp, hz]

/-- Reflection axis `u_ψ = |0^{λ+1}⟩ - |1, ψ'⟩` where `ψ' = normalizeQubits lam ψ` has norm `1`. -/
noncomputable def swapAxis {lam : ℕ} (ψ : Qubits lam) : Qubits (lam + 1) :=
  zeroKet (lam + 1) - oneState (normalizeQubits lam ψ)

theorem swapAxis_eq {lam : ℕ} (ψ : Qubits lam) :
    swapAxis ψ = zeroKet (lam + 1) - oneState (normalizeQubits lam ψ) := by
  rfl

theorem norm_sq_swapAxis {lam : ℕ} (ψ : Qubits lam) : ‖swapAxis ψ‖ ^ 2 = 2 := by
  unfold swapAxis
  rw [norm_sub_sq (𝕜 := ℂ), norm_zeroKet, norm_oneState, norm_normalizeQubits,
    inner_zeroKet_oneState]
  simp
  norm_num

theorem norm_swapAxis {lam : ℕ} (ψ : Qubits lam) : ‖swapAxis ψ‖ = Real.sqrt 2 := by
  have h := norm_sq_swapAxis ψ
  have hnn : 0 ≤ ‖swapAxis ψ‖ := norm_nonneg _
  rw [← Real.sqrt_sq hnn, h]

theorem inner_swapAxis_self {lam : ℕ} (ψ : Qubits lam) :
    inner ℂ (swapAxis ψ) (swapAxis ψ) = 2 := by
  rw [inner_self_eq_norm_sq_to_K]
  change (‖swapAxis ψ‖ : ℂ) ^ 2 = 2
  rw [← Complex.ofReal_pow, norm_sq_swapAxis]
  norm_num

/-- Involutive unitary reflection `W_ψ(v) = v - ⟪u_ψ, v⟫ u_ψ` swapping `|0^{λ+1}⟩` and `|1, ψ'⟩`. -/
noncomputable def swapReflection {lam : ℕ} (ψ : Qubits lam) :
    Qubits (lam + 1) ≃ₗᵢ[ℂ] Qubits (lam + 1) where
  toFun v := v - inner ℂ (swapAxis ψ) v • swapAxis ψ
  invFun v := v - inner ℂ (swapAxis ψ) v • swapAxis ψ
  map_add' v w := by
    rw [inner_add_right, add_smul]
    abel
  map_smul' c v := by
    rw [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
  left_inv v := by
    dsimp only
    rw [inner_sub_right, inner_smul_right, inner_swapAxis_self]
    module
  right_inv v := by
    dsimp only
    rw [inner_sub_right, inner_smul_right, inner_swapAxis_self]
    module
  norm_map' v := by
    change ‖v - inner ℂ (swapAxis ψ) v • swapAxis ψ‖ = ‖v‖
    have hsq : ‖v - inner ℂ (swapAxis ψ) v • swapAxis ψ‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [norm_sub_sq (𝕜 := ℂ), norm_smul, mul_pow, norm_sq_swapAxis, inner_smul_right]
      have hre : RCLike.re (inner ℂ (swapAxis ψ) v * inner ℂ v (swapAxis ψ)) =
          ‖inner ℂ (swapAxis ψ) v‖ ^ 2 := by
        rw [← inner_conj_symm v (swapAxis ψ)]
        change (inner ℂ (swapAxis ψ) v * starRingEnd ℂ (inner ℂ (swapAxis ψ) v)).re =
          ‖inner ℂ (swapAxis ψ) v‖ ^ 2
        rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
      rw [hre]
      ring
    nlinarith [norm_nonneg (v - inner ℂ (swapAxis ψ) v • swapAxis ψ), norm_nonneg v]

theorem swapReflection_apply {lam : ℕ} (ψ : Qubits lam) (v : Qubits (lam + 1)) :
    swapReflection ψ v = v - inner ℂ (swapAxis ψ) v • swapAxis ψ := by
  rfl

theorem swapReflection_invol {lam : ℕ} (ψ : Qubits lam) (v : Qubits (lam + 1)) :
    swapReflection ψ (swapReflection ψ v) = v := by
  rw [swapReflection_apply, swapReflection_apply, inner_sub_right, inner_smul_right,
    inner_swapAxis_self]
  module

theorem swapReflection_zeroKet {lam : ℕ} (ψ : Qubits lam) :
    swapReflection ψ (zeroKet (lam + 1)) = oneState (normalizeQubits lam ψ) := by
  rw [swapReflection_apply, swapAxis, inner_sub_left, inner_self_eq_norm_sq_to_K, norm_zeroKet,
    ← inner_conj_symm (oneState (normalizeQubits lam ψ)) (zeroKet (lam + 1)),
    inner_zeroKet_oneState]
  simp

theorem swapReflection_zeroKet_of_norm {lam : ℕ} {ψ : Qubits lam} (hψ : ‖ψ‖ = 1) :
    swapReflection ψ (zeroKet (lam + 1)) = oneState ψ := by
  rw [swapReflection_zeroKet, normalizeQubits_of_norm_ne_zero (by rw [hψ]; norm_num), hψ]
  simp

theorem swapReflection_oneState_of_norm {lam : ℕ} {ψ : Qubits lam} (hψ : ‖ψ‖ = 1) :
    swapReflection ψ (oneState ψ) = zeroKet (lam + 1) := by
  rw [← swapReflection_zeroKet_of_norm hψ, swapReflection_invol]

/-- Operator-norm Lipschitz bound for `swapReflection` on unit states:
`‖W_ψ v - W_φ v‖ ≤ 3 ‖ψ - φ‖ ‖v‖`. -/
theorem norm_swapReflection_sub_le {lam : ℕ} {ψ φ : Qubits lam} (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (v : Qubits (lam + 1)) :
    ‖swapReflection ψ v - swapReflection φ v‖ ≤ 3 * ‖ψ - φ‖ * ‖v‖ := by
  have hax_diff : swapAxis φ - swapAxis ψ = oneState (ψ - φ) := by
    unfold swapAxis
    rw [normalizeQubits_of_norm_ne_zero (by rw [hφ]; norm_num),
      normalizeQubits_of_norm_ne_zero (by rw [hψ]; norm_num), hψ, hφ]
    simp only [inv_one, Complex.ofReal_one, one_smul]
    rw [oneState_sub]
    abel
  have hnorm_diff : ‖swapAxis φ - swapAxis ψ‖ = ‖ψ - φ‖ := by
    rw [hax_diff, norm_oneState]
  have hdecomp : swapReflection ψ v - swapReflection φ v =
      inner ℂ (swapAxis φ - swapAxis ψ) v • swapAxis φ +
        inner ℂ (swapAxis ψ) v • (swapAxis φ - swapAxis ψ) := by
    rw [swapReflection_apply, swapReflection_apply, inner_sub_left, sub_smul, smul_sub]
    abel
  rw [hdecomp]
  have h1 : ‖inner ℂ (swapAxis φ - swapAxis ψ) v • swapAxis φ‖ ≤
      Real.sqrt 2 * ‖ψ - φ‖ * ‖v‖ := by
    rw [norm_smul, norm_swapAxis]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (swapAxis φ - swapAxis ψ) v
    rw [hnorm_diff] at hcs
    have hsq2 : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    nlinarith
  have h2 : ‖inner ℂ (swapAxis ψ) v • (swapAxis φ - swapAxis ψ)‖ ≤
      Real.sqrt 2 * ‖ψ - φ‖ * ‖v‖ := by
    rw [norm_smul, hnorm_diff]
    have hcs := norm_inner_le_norm (𝕜 := ℂ) (swapAxis ψ) v
    rw [norm_swapAxis] at hcs
    have hnd : 0 ≤ ‖ψ - φ‖ := norm_nonneg _
    nlinarith
  have h2sq2 : 2 * Real.sqrt 2 ≤ 3 := by
    have hsq2_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
    have hsq : (2 * Real.sqrt 2) ^ 2 ≤ (3 : ℝ) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      norm_num
    nlinarith
  calc ‖inner ℂ (swapAxis φ - swapAxis ψ) v • swapAxis φ +
          inner ℂ (swapAxis ψ) v • (swapAxis φ - swapAxis ψ)‖
      ≤ ‖inner ℂ (swapAxis φ - swapAxis ψ) v • swapAxis φ‖ +
          ‖inner ℂ (swapAxis ψ) v • (swapAxis φ - swapAxis ψ)‖ := norm_add_le _ _
    _ ≤ Real.sqrt 2 * ‖ψ - φ‖ * ‖v‖ + Real.sqrt 2 * ‖ψ - φ‖ * ‖v‖ := add_le_add h1 h2
    _ = (2 * Real.sqrt 2) * (‖ψ - φ‖ * ‖v‖) := by ring
    _ ≤ 3 * (‖ψ - φ‖ * ‖v‖) :=
        mul_le_mul_of_nonneg_right h2sq2 (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = 3 * ‖ψ - φ‖ * ‖v‖ := by ring

theorem norm_swapReflection_sub_le_two {lam : ℕ} (ψ φ : Qubits lam) (v : Qubits (lam + 1)) :
    ‖swapReflection ψ v - swapReflection φ v‖ ≤ 2 * ‖v‖ := by
  calc ‖swapReflection ψ v - swapReflection φ v‖
      ≤ ‖swapReflection ψ v‖ + ‖swapReflection φ v‖ := norm_sub_le _ _
    _ = ‖v‖ + ‖v‖ := by rw [LinearIsometryEquiv.norm_map, LinearIsometryEquiv.norm_map]
    _ = 2 * ‖v‖ := by ring

/-! ### Converting unitary equivalences on `Qubits m` to `Gate m` -/

/-- Package any linear isometric equivalence `Qubits m ≃ₗᵢ[ℂ] Qubits m` as a unitary `Gate m`. -/
noncomputable def linearIsometryEquivToGate {m : ℕ} (U : Qubits m ≃ₗᵢ[ℂ] Qubits m) : Gate m :=
  ⟨U.toMatrix (EuclideanSpace.basisFun (Fin m → Bool) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin m → Bool) ℂ).toBasis,
    U.toMatrix_mem_unitaryGroup _ _⟩

theorem linearIsometryEquivToGate_apply {m : ℕ} (U : Qubits m ≃ₗᵢ[ℂ] Qubits m)
    (y x : Fin m → Bool) :
    (linearIsometryEquivToGate U : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) y x =
      (U (ket x)).ofLp y := by
  unfold linearIsometryEquivToGate
  change LinearMap.toMatrix (EuclideanSpace.basisFun (Fin m → Bool) ℂ).toBasis
      (EuclideanSpace.basisFun (Fin m → Bool) ℂ).toBasis U.toLinearMap y x = _
  rw [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
    EuclideanSpace.basisFun_apply]
  have hket : EuclideanSpace.single x (1 : ℂ) = ket x := by
    ext z
    simp [EuclideanSpace.single, ket_apply, eq_comm]
  rw [hket]
  rfl

theorem unitaryEquiv_linearIsometryEquivToGate {m : ℕ} (U : Qubits m ≃ₗᵢ[ℂ] Qubits m)
    (v : Qubits m) : unitaryEquiv (linearIsometryEquivToGate U) v = U v := by
  have hv : v = ∑ x : Fin m → Bool, v.ofLp x • ket x := by
    ext y
    simp [ket_apply]
  ext y
  rw [unitaryEquiv_apply, Matrix.mulVec, dotProduct]
  conv_rhs => rw [hv]
  rw [map_sum]
  simp only [WithLp.ofLp_sum, Finset.sum_apply, map_smul, WithLp.ofLp_smul, Pi.smul_apply,
    smul_eq_mul, linearIsometryEquivToGate_apply]
  refine Finset.sum_congr rfl fun x _ => mul_comm _ _

/-! ### 3-branch controlled Kretschmer oracle -/

/-- Query string carried on wires `2, …, m - 2` when `m ≥ 3`. -/
def classicalQueryBits {m : ℕ} (hm : 3 ≤ m) (z : Fin m → Bool) : List Bool :=
  List.ofFn fun i : Fin (m - 3) => z ⟨i.val + 2, by omega⟩

theorem classicalQueryBits_eq {m : ℕ} (hm : 3 ≤ m) (z : Fin m → Bool) :
    classicalQueryBits hm z = List.ofFn fun i : Fin (m - 3) => z ⟨i.val + 2, by omega⟩ := by
  rfl

/-- Classical XOR involution flipping wire `m - 1` by `C (classicalQueryBits hm z)`. -/
def classicalFlip (C : List Bool → Bool) {m : ℕ} (hm : 3 ≤ m) (z : Fin m → Bool) :
    Fin m → Bool :=
  Function.update z ⟨m - 1, by omega⟩ (z ⟨m - 1, by omega⟩ ^^ C (classicalQueryBits hm z))

theorem classicalFlip_eq (C : List Bool → Bool) {m : ℕ} (hm : 3 ≤ m) (z : Fin m → Bool) :
    classicalFlip C hm z =
      Function.update z ⟨m - 1, by omega⟩ (z ⟨m - 1, by omega⟩ ^^ C (classicalQueryBits hm z)) := by
  rfl

theorem classicalFlip_zero (C : List Bool → Bool) {m : ℕ} (hm : 3 ≤ m) (z : Fin m → Bool) :
    classicalFlip C hm z ⟨0, by omega⟩ = z ⟨0, by omega⟩ := by
  unfold classicalFlip
  exact Function.update_of_ne (by intro h; simp [Fin.ext_iff] at h; omega) _ _

theorem classicalFlip_one (C : List Bool → Bool) {m : ℕ} (hm : 3 ≤ m) (z : Fin m → Bool) :
    classicalFlip C hm z ⟨1, by omega⟩ = z ⟨1, by omega⟩ := by
  unfold classicalFlip
  exact Function.update_of_ne (by intro h; simp [Fin.ext_iff] at h; omega) _ _

theorem classicalQueryBits_classicalFlip (C : List Bool → Bool) {m : ℕ} (hm : 3 ≤ m)
    (z : Fin m → Bool) :
    classicalQueryBits hm (classicalFlip C hm z) = classicalQueryBits hm z := by
  unfold classicalQueryBits
  congr 1
  funext i
  unfold classicalFlip
  exact Function.update_of_ne (by intro h; simp [Fin.ext_iff] at h; omega) _ _

theorem classicalFlip_invol (C : List Bool → Bool) {m : ℕ} (hm : 3 ≤ m) (z : Fin m → Bool) :
    classicalFlip C hm (classicalFlip C hm z) = z := by
  funext idx
  by_cases hlast : idx = ⟨m - 1, by omega⟩
  · subst hlast
    rw [classicalFlip, Function.update_self, classicalQueryBits_classicalFlip, classicalFlip,
      Function.update_self]
    cases z ⟨m - 1, by omega⟩ <;> cases C (classicalQueryBits hm z) <;> rfl
  · simp [classicalFlip, hlast]

/-- Key register `k : Fin lam → Bool` extracted from wires `2, …, lam + 1` when
`2 * lam + 3 = m`. -/
def stateKeyBits {m lam : ℕ} (hm : 2 * lam + 3 = m) (z : Fin m → Bool) : Fin lam → Bool :=
  fun i => z ⟨i.val + 2, by omega⟩

theorem stateKeyBits_apply {m lam : ℕ} (hm : 2 * lam + 3 = m) (z : Fin m → Bool) (i : Fin lam) :
    stateKeyBits hm z i = z ⟨i.val + 2, by omega⟩ := by
  rfl

/-- Target register `w : Fin (lam + 1) → Bool` extracted from wires `lam + 2, …, 2 * lam + 2`. -/
def stateTargetBits {m lam : ℕ} (hm : 2 * lam + 3 = m) (z : Fin m → Bool) : Fin (lam + 1) → Bool :=
  fun j => z ⟨j.val + lam + 2, by omega⟩

theorem stateTargetBits_apply {m lam : ℕ} (hm : 2 * lam + 3 = m) (z : Fin m → Bool)
    (j : Fin (lam + 1)) :
    stateTargetBits hm z j = z ⟨j.val + lam + 2, by omega⟩ := by
  rfl

/-- Assemble a bitstring on `m = 2 * lam + 3` wires with `(z 0, z 1) = (true, true)`, key `k`, and
target `w`. -/
def mkStateBitstring {m lam : ℕ} (hm : 2 * lam + 3 = m) (k : Fin lam → Bool)
    (w : Fin (lam + 1) → Bool) : Fin m → Bool := fun idx =>
  if _h0 : idx.val = 0 then true
  else if _h1 : idx.val = 1 then true
  else if hk : idx.val < lam + 2 then k ⟨idx.val - 2, by omega⟩
  else w ⟨idx.val - (lam + 2), by omega⟩

theorem mkStateBitstring_apply {m lam : ℕ} (hm : 2 * lam + 3 = m) (k : Fin lam → Bool)
    (w : Fin (lam + 1) → Bool) (idx : Fin m) :
    mkStateBitstring hm k w idx =
      if _h0 : idx.val = 0 then true
      else if _h1 : idx.val = 1 then true
      else if hk : idx.val < lam + 2 then k ⟨idx.val - 2, by omega⟩
      else w ⟨idx.val - (lam + 2), by omega⟩ := by
  rfl

theorem mkStateBitstring_zero {m lam : ℕ} (hm : 2 * lam + 3 = m) (k : Fin lam → Bool)
    (w : Fin (lam + 1) → Bool) :
    mkStateBitstring hm k w ⟨0, by omega⟩ = true := by
  simp [mkStateBitstring]

theorem mkStateBitstring_one {m lam : ℕ} (hm : 2 * lam + 3 = m) (k : Fin lam → Bool)
    (w : Fin (lam + 1) → Bool) :
    mkStateBitstring hm k w ⟨1, by omega⟩ = true := by
  simp [mkStateBitstring]

theorem stateKeyBits_mkStateBitstring {m lam : ℕ} (hm : 2 * lam + 3 = m) (k : Fin lam → Bool)
    (w : Fin (lam + 1) → Bool) :
    stateKeyBits hm (mkStateBitstring hm k w) = k := by
  funext i
  have h1 : i.val + 2 ≠ 1 := by omega
  have hk : i.val + 2 < lam + 2 := by omega
  simp [stateKeyBits, mkStateBitstring, h1, hk]

theorem stateTargetBits_mkStateBitstring {m lam : ℕ} (hm : 2 * lam + 3 = m) (k : Fin lam → Bool)
    (w : Fin (lam + 1) → Bool) :
    stateTargetBits hm (mkStateBitstring hm k w) = w := by
  funext j
  have h0 : j.val + lam + 2 ≠ 0 := by omega
  have h1 : j.val + lam + 2 ≠ 1 := by omega
  have hnk : ¬ (j.val + lam + 2 < lam + 2) := by omega
  simp only [stateTargetBits, mkStateBitstring, h0, h1, hnk, ↓reduceDIte]
  congr 1; ext; dsimp; omega

theorem mkStateBitstring_key_target {m lam : ℕ} (hm : 2 * lam + 3 = m) {z : Fin m → Bool}
    (hz0 : z ⟨0, by omega⟩ = true) (hz1 : z ⟨1, by omega⟩ = true) :
    mkStateBitstring hm (stateKeyBits hm z) (stateTargetBits hm z) = z := by
  funext idx
  unfold mkStateBitstring stateKeyBits stateTargetBits
  split_ifs with h0 h1 hk
  · symm; convert hz0 using 2; ext; exact h0
  · symm; convert hz1 using 2; ext; exact h1
  · congr 1; ext; dsimp; omega
  · congr 1; ext; dsimp; omega

/-- Extract the `(lam + 1)`-qubit target slice of `v : Qubits m` on the block `(1, 1, k, ·)`. -/
noncomputable def stateSlice {m lam : ℕ} (hm : 2 * lam + 3 = m) (k : Fin lam → Bool) :
    Qubits m →ₗ[ℂ] Qubits (lam + 1) where
  toFun v := WithLp.toLp 2 fun w => v.ofLp (mkStateBitstring hm k w)
  map_add' _ _ := by ext w; simp
  map_smul' _ _ := by ext w; simp

theorem stateSlice_ofLp {m lam : ℕ} (hm : 2 * lam + 3 = m) (k : Fin lam → Bool)
    (v : Qubits m) (w : Fin (lam + 1) → Bool) :
    (stateSlice hm k v).ofLp w = v.ofLp (mkStateBitstring hm k w) := by
  rfl

private def stateBlockEquiv {m lam : ℕ} (hm : 2 * lam + 3 = m) :
    (Fin lam → Bool) × (Fin (lam + 1) → Bool) ≃
      {z : Fin m → Bool // z ⟨0, by omega⟩ = true ∧ z ⟨1, by omega⟩ = true} where
  toFun p := ⟨mkStateBitstring hm p.1 p.2,
    mkStateBitstring_zero hm p.1 p.2, mkStateBitstring_one hm p.1 p.2⟩
  invFun z := (stateKeyBits hm z.1, stateTargetBits hm z.1)
  left_inv p := by
    ext i
    · exact congrFun (stateKeyBits_mkStateBitstring hm p.1 p.2) i
    · exact congrFun (stateTargetBits_mkStateBitstring hm p.1 p.2) i
  right_inv z := Subtype.ext (mkStateBitstring_key_target hm z.2.1 z.2.2)

theorem sum_stateBlock_norm_sq {m lam : ℕ} (hm : 2 * lam + 3 = m) (v : Qubits m) :
    (∑ z : Fin m → Bool,
        if z ⟨0, by omega⟩ = true ∧ z ⟨1, by omega⟩ = true then ‖v.ofLp z‖ ^ 2 else 0) =
      ∑ k : Fin lam → Bool, ‖stateSlice hm k v‖ ^ 2 := by
  rw [← Finset.sum_filter, ← Finset.sum_coe_sort]
  let e : (Fin lam → Bool) × (Fin (lam + 1) → Bool) ≃
      ↑(Finset.univ.filter fun z : Fin m → Bool =>
        z ⟨0, by omega⟩ = true ∧ z ⟨1, by omega⟩ = true) :=
    (stateBlockEquiv hm).trans
      { toFun := fun z => ⟨z.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, z.2⟩⟩
        invFun := fun z => ⟨z.1, (Finset.mem_filter.mp z.2).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  rw [← e.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [EuclideanSpace.norm_sq_eq]
  rfl

/-- Coordinatewise action of the 3-branch Kretschmer oracle on `Qubits m`. -/
noncomputable def kretschmerOracleFun (C : List Bool → Bool) (Ψ : StateSpace) (m : ℕ)
    (v : Qubits m) : Qubits m :=
  if hm : 3 ≤ m then
    WithLp.toLp 2 fun z =>
      if z ⟨0, by omega⟩ = false then v.ofLp z
      else if z ⟨1, by omega⟩ = false then v.ofLp (classicalFlip C hm z)
      else if hodd : m % 2 = 1 then
        let lam := (m - 3) / 2
        have hlam : 2 * lam + 3 = m := by omega
        (swapReflection (Ψ ⟨lam, stateKeyBits hlam z⟩)
          (stateSlice hlam (stateKeyBits hlam z) v)).ofLp (stateTargetBits hlam z)
      else v.ofLp z
  else v

theorem kretschmerOracleFun_of_lt_three (C : List Bool → Bool) (Ψ : StateSpace)
    {m : ℕ} (hm : ¬ 3 ≤ m) (v : Qubits m) :
    kretschmerOracleFun C Ψ m v = v := by
  simp [kretschmerOracleFun, hm]

theorem kretschmerOracleFun_ofLp_of_ge_three (C : List Bool → Bool) (Ψ : StateSpace)
    {m : ℕ} (hm : 3 ≤ m) (v : Qubits m) (z : Fin m → Bool) :
    (kretschmerOracleFun C Ψ m v).ofLp z =
      if z ⟨0, by omega⟩ = false then v.ofLp z
      else if z ⟨1, by omega⟩ = false then v.ofLp (classicalFlip C hm z)
      else if hodd : m % 2 = 1 then
        let lam := (m - 3) / 2
        have hlam : 2 * lam + 3 = m := by omega
        (swapReflection (Ψ ⟨lam, stateKeyBits hlam z⟩)
          (stateSlice hlam (stateKeyBits hlam z) v)).ofLp (stateTargetBits hlam z)
      else v.ofLp z := by
  simp [kretschmerOracleFun, hm]

theorem stateSlice_kretschmerOracleFun (C : List Bool → Bool) (Ψ : StateSpace)
    {m lam : ℕ} (hm : 2 * lam + 3 = m) (k : Fin lam → Bool) (v : Qubits m) :
    stateSlice hm k (kretschmerOracleFun C Ψ m v) =
      swapReflection (Ψ ⟨lam, k⟩) (stateSlice hm k v) := by
  have h3 : 3 ≤ m := by omega
  have hodd : m % 2 = 1 := by omega
  have hlam_eq : (m - 3) / 2 = lam := by omega
  ext w
  rw [stateSlice_ofLp, kretschmerOracleFun]
  simp only [h3, ↓reduceDIte, mkStateBitstring_zero hm k w, mkStateBitstring_one hm k w,
    Bool.true_eq_false, ↓reduceIte, hodd]
  subst hlam_eq
  rw [stateKeyBits_mkStateBitstring hm k w, stateTargetBits_mkStateBitstring hm k w]

private theorem kretschmerOracleFun_invol (C : List Bool → Bool) (Ψ : StateSpace) (m : ℕ)
    (v : Qubits m) :
    kretschmerOracleFun C Ψ m (kretschmerOracleFun C Ψ m v) = v := by
  by_cases hm : 3 ≤ m
  · ext z
    by_cases hz0 : z ⟨0, by omega⟩ = false
    · simp [kretschmerOracleFun, hm, hz0]
    · by_cases hz1 : z ⟨1, by omega⟩ = false
      · have hf0 : classicalFlip C hm z ⟨0, by omega⟩ ≠ false := by
          rw [classicalFlip_zero]; exact hz0
        have hf1 : classicalFlip C hm z ⟨1, by omega⟩ = false := by
          rw [classicalFlip_one]; exact hz1
        simp [kretschmerOracleFun, hm, hz0, hz1, hf0, hf1, classicalFlip_invol]
      · by_cases hodd : m % 2 = 1
        · set lam := (m - 3) / 2
          have hlam : 2 * lam + 3 = m := by omega
          have hz_eq : mkStateBitstring hlam (stateKeyBits hlam z) (stateTargetBits hlam z) = z :=
            mkStateBitstring_key_target hlam (Bool.eq_true_of_not_eq_false hz0)
              (Bool.eq_true_of_not_eq_false hz1)
          rw [← hz_eq]
          change (stateSlice hlam (stateKeyBits hlam z)
            (kretschmerOracleFun C Ψ m (kretschmerOracleFun C Ψ m v))).ofLp
              (stateTargetBits hlam z) = _
          rw [stateSlice_kretschmerOracleFun C Ψ hlam, stateSlice_kretschmerOracleFun C Ψ hlam,
            swapReflection_invol, stateSlice_ofLp]
        · simp [kretschmerOracleFun, hm, hz0, hz1, hodd]
  · simp [kretschmerOracleFun, hm]

private theorem norm_kretschmerOracleFun (C : List Bool → Bool) (Ψ : StateSpace) (m : ℕ)
    (v : Qubits m) : ‖kretschmerOracleFun C Ψ m v‖ = ‖v‖ := by
  by_cases hm : 3 ≤ m
  · have hsq : ‖kretschmerOracleFun C Ψ m v‖ ^ 2 = ‖v‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
      have hsplit : ∀ f : (Fin m → Bool) → ℝ,
          ∑ z : Fin m → Bool, f z =
            (∑ z, if z ⟨0, by omega⟩ = false then f z else 0) +
            (∑ z, if z ⟨0, by omega⟩ = true ∧ z ⟨1, by omega⟩ = false then f z else 0) +
            (∑ z, if z ⟨0, by omega⟩ = true ∧ z ⟨1, by omega⟩ = true then f z else 0) := by
        intro f
        rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun z _ => ?_
        cases z ⟨0, by omega⟩ <;> cases z ⟨1, by omega⟩ <;> simp
      rw [hsplit (fun z => ‖(kretschmerOracleFun C Ψ m v).ofLp z‖ ^ 2),
        hsplit (fun z => ‖v.ofLp z‖ ^ 2)]
      have hpart1 : (∑ z, if z ⟨0, by omega⟩ = false then
            ‖(kretschmerOracleFun C Ψ m v).ofLp z‖ ^ 2 else 0) =
          ∑ z, if z ⟨0, by omega⟩ = false then ‖v.ofLp z‖ ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun z _ => ?_
        by_cases hz0 : z ⟨0, by omega⟩ = false
        · simp [kretschmerOracleFun, hm, hz0]
        · simp [hz0]
      have hpart2 : (∑ z, if z ⟨0, by omega⟩ = true ∧ z ⟨1, by omega⟩ = false then
            ‖(kretschmerOracleFun C Ψ m v).ofLp z‖ ^ 2 else 0) =
          ∑ z, if z ⟨0, by omega⟩ = true ∧ z ⟨1, by omega⟩ = false then ‖v.ofLp z‖ ^ 2 else 0 := by
        let σ : (Fin m → Bool) ≃ (Fin m → Bool) :=
          ⟨classicalFlip C hm, classicalFlip C hm,
            classicalFlip_invol C hm, classicalFlip_invol C hm⟩
        rw [← σ.sum_comp]
        refine Finset.sum_congr rfl fun z _ => ?_
        have h0 : σ z ⟨0, by omega⟩ = z ⟨0, by omega⟩ := classicalFlip_zero C hm z
        have h1 : σ z ⟨1, by omega⟩ = z ⟨1, by omega⟩ := classicalFlip_one C hm z
        by_cases hcond : z ⟨0, by omega⟩ = true ∧ z ⟨1, by omega⟩ = false
        · simp only [h0, h1, hcond, and_self, ↓reduceIte, kretschmerOracleFun, hm, ↓reduceDIte,
            Bool.true_eq_false]
          have hin : classicalFlip C hm (σ z) = z := classicalFlip_invol C hm z
          rw [hin]
        · simp [h0, h1, hcond]
      have hpart3 : (∑ z, if z ⟨0, by omega⟩ = true ∧ z ⟨1, by omega⟩ = true then
            ‖(kretschmerOracleFun C Ψ m v).ofLp z‖ ^ 2 else 0) =
          ∑ z, if z ⟨0, by omega⟩ = true ∧ z ⟨1, by omega⟩ = true then ‖v.ofLp z‖ ^ 2 else 0 := by
        by_cases hodd : m % 2 = 1
        · set lam := (m - 3) / 2
          have hlam : 2 * lam + 3 = m := by omega
          rw [sum_stateBlock_norm_sq hlam, sum_stateBlock_norm_sq hlam]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [stateSlice_kretschmerOracleFun C Ψ hlam k v, LinearIsometryEquiv.norm_map]
        · refine Finset.sum_congr rfl fun z _ => ?_
          by_cases hcond : z ⟨0, by omega⟩ = true ∧ z ⟨1, by omega⟩ = true
          · simp [kretschmerOracleFun, hm, hcond.1, hcond.2, hodd]
          · simp [hcond]
      rw [hpart1, hpart2, hpart3]
    nlinarith [norm_nonneg (kretschmerOracleFun C Ψ m v), norm_nonneg v]
  · simp [kretschmerOracleFun, hm]

/-- The 3-branch Kretschmer oracle on `m` qubits as a linear isometric equivalence. -/
noncomputable def kretschmerOracleEquiv (C : List Bool → Bool) (Ψ : StateSpace) (m : ℕ) :
    Qubits m ≃ₗᵢ[ℂ] Qubits m where
  toFun := kretschmerOracleFun C Ψ m
  invFun := kretschmerOracleFun C Ψ m
  map_add' u v := by
    by_cases hm : 3 ≤ m
    · ext z
      simp only [kretschmerOracleFun, hm, ↓reduceDIte, WithLp.ofLp_add, Pi.add_apply]
      split_ifs <;> simp [map_add]
    · simp [kretschmerOracleFun, hm]
  map_smul' c v := by
    by_cases hm : 3 ≤ m
    · ext z
      simp only [kretschmerOracleFun, hm, ↓reduceDIte, WithLp.ofLp_smul, Pi.smul_apply,
        RingHom.id_apply, smul_eq_mul]
      split_ifs <;> simp [map_smul]
    · simp [kretschmerOracleFun, hm]
  left_inv := kretschmerOracleFun_invol C Ψ m
  right_inv := kretschmerOracleFun_invol C Ψ m
  norm_map' := norm_kretschmerOracleFun C Ψ m

/-- **Kretschmer's 3-branch quantum oracle** `𝒪(C, Ψ)` parameterized by a classical oracle
`C : List Bool → Bool` and a state family `Ψ : StateSpace`. -/
noncomputable def kretschmerOracle (C : List Bool → Bool) (Ψ : StateSpace) : QuantumOracle :=
  fun m => linearIsometryEquivToGate (kretschmerOracleEquiv C Ψ m)

theorem unitaryEquiv_kretschmerOracle (C : List Bool → Bool) (Ψ : StateSpace) (m : ℕ)
    (v : Qubits m) :
    unitaryEquiv (kretschmerOracle C Ψ m) v = kretschmerOracleFun C Ψ m v :=
  unitaryEquiv_linearIsometryEquivToGate (kretschmerOracleEquiv C Ψ m) v

theorem kretschmerOracle_matrix_apply (C : List Bool → Bool) (Ψ : StateSpace) (m : ℕ)
    (y x : Fin m → Bool) :
    (kretschmerOracle C Ψ m : Matrix (Fin m → Bool) (Fin m → Bool) ℂ) y x =
      (unitaryEquiv (kretschmerOracle C Ψ m) (ket x)).ofLp y := by
  rw [unitaryEquiv_kretschmerOracle, kretschmerOracle, linearIsometryEquivToGate_apply]
  rfl

theorem kretschmerOracle_congr_classical {C₁ C₂ : List Bool → Bool} (Ψ : StateSpace)
    {W m : ℕ} (hm : m ≤ W) (hC : ∀ q : List Bool, q.length < W → C₁ q = C₂ q) :
    kretschmerOracle C₁ Ψ m = kretschmerOracle C₂ Ψ m := by
  apply Subtype.ext
  ext y x
  simp only [kretschmerOracle, linearIsometryEquivToGate_apply, kretschmerOracleEquiv,
    LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h3 : 3 ≤ m
  · simp only [kretschmerOracleFun, h3, ↓reduceDIte]
    split_ifs
    · rfl
    · have hlen : (classicalQueryBits h3 y).length < W := by
        simp only [classicalQueryBits, List.length_ofFn]; omega
      have hfl : classicalFlip C₁ h3 y = classicalFlip C₂ h3 y := by
        unfold classicalFlip
        rw [hC _ hlen]
      rw [hfl]
    · rfl
    · rfl
  · simp [kretschmerOracleFun, h3]

theorem kretschmerOracle_congr_state (C : List Bool → Bool) {Ψ Φ : StateSpace}
    {W m : ℕ} (hm : m ≤ W) (hΨ : ∀ p ∈ activeIdxFinset W, Ψ p = Φ p) :
    kretschmerOracle C Ψ m = kretschmerOracle C Φ m := by
  apply Subtype.ext
  ext y x
  simp only [kretschmerOracle, linearIsometryEquivToGate_apply, kretschmerOracleEquiv,
    LinearIsometryEquiv.coe_mk, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h3 : 3 ≤ m
  · simp only [kretschmerOracleFun, h3, ↓reduceDIte]
    split_ifs with h0 h1 hodd
    · rfl
    · rfl
    · set lam := (m - 3) / 2
      have hlam : 2 * lam + 3 = m := by omega
      have hmem : (⟨lam, stateKeyBits hlam y⟩ : StateIdx) ∈ activeIdxFinset W := by
        rw [mem_activeIdxFinset]
        dsimp only
        omega
      rw [hΨ _ hmem]
    · rfl
  · simp [kretschmerOracleFun, h3]

/-! ### Action of `kretschmerOracle` on computational basis states -/

theorem kretschmerOracle_ket_ctrl_false (C : List Bool → Bool) (Ψ : StateSpace)
    {m : ℕ} (hm : 3 ≤ m) {z : Fin m → Bool} (hz0 : z ⟨0, by omega⟩ = false) :
    unitaryEquiv (kretschmerOracle C Ψ m) (ket z) = ket z := by
  rw [unitaryEquiv_kretschmerOracle]
  ext y
  simp only [kretschmerOracleFun, hm, ↓reduceDIte]
  by_cases hy0 : y ⟨0, by omega⟩ = false
  · simp [hy0]
  · have hyz : y ≠ z := fun h => hy0 (by rw [h]; exact hz0)
    by_cases hy1 : y ⟨1, by omega⟩ = false
    · have hfl : classicalFlip C hm y ≠ z := fun h => by
        have h0 := congrFun h ⟨0, by omega⟩
        rw [classicalFlip_zero, hz0] at h0
        exact hy0 h0
      simp [hy0, hy1, ket_apply, hyz, hfl]
    · by_cases hodd : m % 2 = 1
      · simp only [hy0, hy1, ↓reduceIte, hodd, ↓reduceDIte, ket_apply, hyz]
        set lam := (m - 3) / 2
        have hlam : 2 * lam + 3 = m := by omega
        have hslice0 : stateSlice hlam (stateKeyBits hlam y) (ket z) = 0 := by
          ext w
          rw [stateSlice_ofLp, ket_apply]
          have hne : mkStateBitstring hlam (stateKeyBits hlam y) w ≠ z := fun h => by
            have h0 := congrFun h ⟨0, by omega⟩
            rw [mkStateBitstring_zero, hz0] at h0
            exact Bool.noConfusion h0
          simp [hne]
        rw [hslice0, map_zero]
        rfl
      · simp [hy0, hy1, hodd, ket_apply, hyz]

theorem kretschmerOracle_ket_classical (C : List Bool → Bool) (Ψ : StateSpace)
    {m : ℕ} (hm : 3 ≤ m) {z : Fin m → Bool} (hz0 : z ⟨0, by omega⟩ = true)
    (hz1 : z ⟨1, by omega⟩ = false) :
    unitaryEquiv (kretschmerOracle C Ψ m) (ket z) = ket (classicalFlip C hm z) := by
  rw [unitaryEquiv_kretschmerOracle]
  ext y
  simp only [kretschmerOracleFun, hm, ↓reduceDIte]
  by_cases hy0 : y ⟨0, by omega⟩ = false
  · have hne : y ≠ classicalFlip C hm z := fun h => by
      have h0 := congrFun h ⟨0, by omega⟩
      rw [classicalFlip_zero, hz0, hy0] at h0
      exact Bool.noConfusion h0
    have hyz : y ≠ z := fun h => by
      have h0 := congrFun h ⟨0, by omega⟩
      rw [hz0, hy0] at h0
      exact Bool.noConfusion h0
    simp [hy0, ket_apply, hne, hyz]
  · by_cases hy1 : y ⟨1, by omega⟩ = false
    · simp only [hy0, hy1, ↓reduceIte, ket_apply]
      have hiff : classicalFlip C hm y = z ↔ y = classicalFlip C hm z := by
        constructor
        · intro h; rw [← h, classicalFlip_invol]
        · intro h; rw [h, classicalFlip_invol]
      simp [hiff]
    · have hne : y ≠ classicalFlip C hm z := fun h => by
        have h1 := congrFun h ⟨1, by omega⟩
        rw [classicalFlip_one, hz1] at h1
        exact hy1 h1
      have hyz : y ≠ z := fun h => by
        have h1 := congrFun h ⟨1, by omega⟩
        rw [hz1] at h1
        exact hy1 h1
      by_cases hodd : m % 2 = 1
      · simp only [hy0, hy1, ↓reduceIte, hodd, ↓reduceDIte, ket_apply, hne]
        set lam := (m - 3) / 2
        have hlam : 2 * lam + 3 = m := by omega
        have hslice0 : stateSlice hlam (stateKeyBits hlam y) (ket z) = 0 := by
          ext w
          rw [stateSlice_ofLp, ket_apply]
          have hne' : mkStateBitstring hlam (stateKeyBits hlam y) w ≠ z := fun h => by
            have h1 := congrFun h ⟨1, by omega⟩
            rw [mkStateBitstring_one, hz1] at h1
            exact Bool.noConfusion h1
          simp [hne']
        rw [hslice0, map_zero]
        rfl
      · simp [hy0, hy1, hodd, ket_apply, hne, hyz]

theorem kretschmerOracle_ket_state_zero (C : List Bool → Bool) (Ψ : StateSpace)
    {m lam : ℕ} (hm : 2 * lam + 3 = m) (k : Fin lam → Bool) (hnorm : ‖Ψ ⟨lam, k⟩‖ = 1) :
    unitaryEquiv (kretschmerOracle C Ψ m)
        (ket (mkStateBitstring hm k fun _ => false)) =
      WithLp.toLp 2 fun y =>
        if y ⟨0, by omega⟩ = true ∧ y ⟨1, by omega⟩ = true ∧ stateKeyBits hm y = k ∧
            stateTargetBits hm y 0 = true then
          (Ψ ⟨lam, k⟩).ofLp fun i => stateTargetBits hm y i.succ
        else 0 := by
  have h3 : 3 ≤ m := by omega
  rw [unitaryEquiv_kretschmerOracle]
  ext y
  by_cases hy0 : y ⟨0, by omega⟩ = false
  · have hne : y ≠ mkStateBitstring hm k fun _ => false := fun h => by
      have := congrFun h ⟨0, by omega⟩
      rw [mkStateBitstring_zero, hy0] at this
      exact Bool.noConfusion this
    simp [kretschmerOracleFun, h3, hy0, ket_apply, hne]
  · have hy0t : y ⟨0, by omega⟩ = true := Bool.eq_true_of_not_eq_false hy0
    by_cases hy1 : y ⟨1, by omega⟩ = false
    · have hne : classicalFlip C h3 y ≠ mkStateBitstring hm k fun _ => false := fun h => by
        have := congrFun h ⟨1, by omega⟩
        rw [classicalFlip_one, mkStateBitstring_one, hy1] at this
        exact Bool.noConfusion this
      simp [kretschmerOracleFun, h3, hy0, hy1, ket_apply, hne]
    · have hy1t : y ⟨1, by omega⟩ = true := Bool.eq_true_of_not_eq_false hy1
      have hy_eq : mkStateBitstring hm (stateKeyBits hm y) (stateTargetBits hm y) = y :=
        mkStateBitstring_key_target hm hy0t hy1t
      have hlhs : (kretschmerOracleFun C Ψ m
            (ket (mkStateBitstring hm k fun _ => false))).ofLp y =
          (swapReflection (Ψ ⟨lam, stateKeyBits hm y⟩)
            (stateSlice hm (stateKeyBits hm y)
              (ket (mkStateBitstring hm k fun _ => false)))).ofLp (stateTargetBits hm y) := by
        rw [← stateSlice_kretschmerOracleFun C Ψ hm (stateKeyBits hm y), stateSlice_ofLp, hy_eq]
      rw [hlhs]
      by_cases hk : stateKeyBits hm y = k
      · rw [hk]
        have hslice : stateSlice hm k (ket (mkStateBitstring hm k fun _ => false)) =
            zeroKet (lam + 1) := by
          ext w
          rw [stateSlice_ofLp, ket_apply, zeroKet, ket_apply]
          have hiff : mkStateBitstring hm k w = mkStateBitstring hm k (fun _ => false) ↔
              w = fun _ => false := by
            constructor
            · intro h
              have := congrArg (stateTargetBits hm) h
              simpa [stateTargetBits_mkStateBitstring] using this
            · intro h; rw [h]
          simp [hiff]
        rw [hslice, swapReflection_zeroKet_of_norm hnorm, oneState_ofLp]
        cases h0 : stateTargetBits hm y 0 <;> simp [hy0t, hy1t, hk, h0]
      · have hslice0 : stateSlice hm (stateKeyBits hm y)
            (ket (mkStateBitstring hm k fun _ => false)) = 0 := by
          ext w
          rw [stateSlice_ofLp, ket_apply]
          have hne : mkStateBitstring hm (stateKeyBits hm y) w ≠
              mkStateBitstring hm k (fun _ => false) := fun h => by
            have := congrArg (stateKeyBits hm) h
            simp only [stateKeyBits_mkStateBitstring] at this
            exact hk this
          simp [hne]
        rw [hslice0, map_zero]
        simp [hy0t, hy1t, hk]

end Papers.arxiv_2402_13324
