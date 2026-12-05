module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hong-Ye Hu, Andi Gu, Swarnadeep Majumder,
   Hang Ren, Yipei Zhang, Derek S. Wang, Yi-Zhuang You, Zlatko Minev, Susanne F. Yelin, Alireza
   Seif, "Demonstration of Robust and Efficient Quantum Property Learning with Shallow Shadows",
   arXiv:2402.17911 (v2), https://arxiv.org/abs/2402.17911, DOI:
   https://doi.org/10.1038/s41467-025-57349-w. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2402_17911.BrickworkMPS
public import Mathlib.LinearAlgebra.Matrix.Notation

import Mathlib.Combinatorics.Enumerative.Catalan.Basic

/-!
# Brickwork Light-Cone Growth Bounds, Counterexample, and 6-Qubit Witness

Proves unconditionally that every positive-probability trajectory of a 1D alternating even/odd
brickwork CNOT circuit (`brickworkGateSeq N d`) starting from any contiguous Pauli string $P$ of
weight $k$ obeys the light-cone growth bound $l_i \le k + 2i$ for every step $0 \le i \le 2d$
(`brickwork_lightCone_bound`), together with the unconditional post-layer damping bound
`noisyPauliWeightPost_brickwork_ge_mul_noiseless` and unconditional (`0`-`hvB`) base-3 logarithmic
inverse-weight and squared-norm bounds `logb3_inv_noisyPauliWeightPost_brickwork_le` and
`logb3_sq_noisyPauliWeightPost_brickwork_le` under standard Lean axioms for `arXiv:2402.17911v2`.

Also proves an explicit 3-qubit counterexample
(`cnotBrickwork_butterflyVelocity_gt_half_counterexample`) with $v_B = 587/1152 > 1/2$, showing why
arbitrary deterministic CNOT brickwork cannot satisfy the Theorem 1 Haar-brickwork velocity
assumption $v_B \le 1/2$ unconditionally, and a 6-qubit, depth-$d=1$ ($L=2$ layers) non-vacuity
witness (`sixQubitBrickwork_theorem1_witness`) where $v_B = 227/1296 \le 1/2$ and both pre-layer
(`depNoise`) and post-layer (`depNoisePost`) Theorem 1 bounds hold.

## Main declarations
- `brickworkPermSeq`, `brickworkPermSeq_apply`, `isPauliPermGate_brickworkGateSeq`.
- `evenBrickworkPauliPerm_support_interval`, `oddBrickworkPauliPerm_support_interval`,
  `brickwork_lightCone_bound`.
- `noisyPauliWeightPost_brickwork_ge_mul_noiseless`,
  `logb3_inv_noisyPauliWeightPost_brickwork_le`, `logb3_sq_noisyPauliWeightPost_brickwork_le`.
- `sixQubitBrickwork_theorem1_witness`, `cnotBrickwork_butterflyVelocity_gt_half_counterexample`.

## Source correspondence
- Section 1 / Section 4 (`main.tex:175, 179, 310`, Fig. 1): `brickworkPermSeq`,
  `isPauliPermGate_brickworkGateSeq`, `brickwork_lightCone_bound`.
- Section 3.1 (`\label{thm:optimal}`, `main.tex:225–241`) and
  Appendix D.1 (`\label{eq:omegat}`, `main.tex:807–822`):
  `noisyPauliWeightPost_brickwork_ge_mul_noiseless`,
  `logb3_inv_noisyPauliWeightPost_brickwork_le`, `logb3_sq_noisyPauliWeightPost_brickwork_le`,
  `sixQubitBrickwork_theorem1_witness`, `cnotBrickwork_butterflyVelocity_gt_half_counterexample`.

## Formalization notes
- Theorem 1 (`\label{thm:optimal}`, `main.tex:225–241`) relies on 2-qubit Haar-random brickwork
  (`Ippoliti_2023`) for bulk relaxation with $v_B \le 1/2$; on arbitrary 1D deterministic CNOT
  brickwork, `cnotBrickwork_butterflyVelocity_gt_half_counterexample` ($N = 3, d = 1, a = 1, b = 1$)
  has $v_B = 587/1152 > 1/2$. Accordingly, general-$N$ arbitrary-depth CNOT brickwork is formalized
  via the unconditional light-cone bounds `logb3_inv_noisyPauliWeightPost_brickwork_le` and
  `logb3_sq_noisyPauliWeightPost_brickwork_le`, while `sixQubitBrickwork_theorem1_witness`
  unconditionally establishes $v_B = 227/1296 \le 1/2$ and both `depNoise` and `depNoisePost`
  Theorem 1 bounds on $P = Z_0 Z_1 I_2 I_3 I_4 I_5$.
-/

public section

namespace Papers.arxiv_2402_17911

open scoped BigOperators

/-- Alternating even/odd brickwork CNOT Pauli-permutation sequence of length `2 * d`. -/
def brickworkPermSeq (N : ℕ) : ∀ (d : ℕ), Fin (2 * d) → Equiv.Perm (PauliString N)
  | 0 => Fin.elim0
  | _ + 1 => fun l ↦ if l.val % 2 = 0
      then evenBrickworkPauliPerm N else oddBrickworkPauliPerm N

theorem brickworkPermSeq_apply (N : ℕ) :
    ∀ (d : ℕ) (l : Fin (2 * d)),
      brickworkPermSeq N d l =
        if l.val % 2 = 0 then evenBrickworkPauliPerm N else oddBrickworkPauliPerm N
  | 0, l => Fin.elim0 l
  | _ + 1, _ => by rfl

/-- Each layer of `brickworkGateSeq N d` is a Pauli-permutation gate with permutation
`brickworkPermSeq N d`. -/
theorem isPauliPermGate_brickworkGateSeq (N d : ℕ) (l : Fin (2 * d)) :
    IsPauliPermGate (brickworkGateSeq N d l : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ)
      (brickworkPermSeq N d l) := by
  rw [brickworkGateSeq_apply, brickworkPermSeq_apply]
  split_ifs
  · exact isPauliPermGate_evenBrickworkCNOT N
  · exact isPauliPermGate_oddBrickworkCNOT N

private lemma cnotPauliPerm_II :
    cnotPauliPerm ![PauliOp.I, PauliOp.I] = ![PauliOp.I, PauliOp.I] := by
  have h1 := (cnotMat_kronecker_conj_pauliStringOp ![PauliOp.I, PauliOp.I]).1
  obtain ⟨ε, _, hconj⟩ := h1
  have hI : pauliStringOp ![PauliOp.I, PauliOp.I] = 1 := by
    convert pauliStringOp_id 2 using 2; ext i; fin_cases i <;> rfl
  rw [hI, Matrix.mul_one, cnotMat_properties.1] at hconj
  by_contra hne
  have htr := congrArg (fun M ↦ (pauliStringOp (cnotPauliPerm ![.I, .I]) * M).trace) hconj
  rw [Matrix.mul_one, Matrix.mul_smul, Matrix.trace_smul, trace_pauliStringOp_mul,
    trace_pauliStringOp] at htr
  have hne' : cnotPauliPerm ![PauliOp.I, PauliOp.I] ≠ fun _ ↦ .I := by
    intro heq; apply hne; ext i; fin_cases i <;> simp [heq]
  simp only [↓reduceIte, hne', smul_eq_mul] at htr
  have hε0 : (ε : ℂ) = 0 := by
    have h4 : ((2 : ℂ) ^ 2) ≠ 0 := by norm_num
    exact (mul_eq_zero.mp htr.symm).resolve_right h4
  rcases (cnotMat_kronecker_conj_pauliStringOp ![PauliOp.I, PauliOp.I]).1 with ⟨ε', hε', hconj'⟩
  -- ε is ±1 from h1; re-extract cleanly
  have htr1 := congrArg Matrix.trace hconj
  rw [Matrix.trace_one, Matrix.trace_smul, trace_pauliStringOp] at htr1
  simp [hne'] at htr1

/-- One-step light-cone expansion for `evenBrickworkPauliPerm N`: if the support of `P` lies in
`[a, b]`, then the support of `evenBrickworkPauliPerm N P` lies in `[a - 1, b + 1]`. -/
theorem evenBrickworkPauliPerm_support_interval :
    ∀ (N : ℕ) {a b : ℤ} {P : PauliString N},
      (∀ j : Fin N, P j ≠ .I → a ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) ≤ b) →
      ∀ j : Fin N, evenBrickworkPauliPerm N P j ≠ .I →
        a - 1 ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) ≤ b + 1
  | 0, _, _, _, _, j, _ => Fin.elim0 j
  | 1, _, _, P, hP, j, hj => by
      simp only [evenBrickworkPauliPerm_one] at hj
      have := hP j hj; omega
  | N + 2, a, b, P, hP, j, hj => by
      rw [evenBrickworkPauliPerm_succ_succ] at hj
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero] at hj
        have hor : P 0 ≠ .I ∨ P 1 ≠ .I := by
          by_contra h
          push Not at h
          have hP01 : ![P 0, P 1] = ![PauliOp.I, PauliOp.I] := by
            ext k; fin_cases k <;> simp [h.1, h.2]
          rw [hP01, cnotPauliPerm_II] at hj
          exact hj rfl
        rcases hor with h0 | h1
        · have := hP 0 h0; simp only [Fin.val_zero, Nat.cast_zero] at this ⊢; omega
        · have := hP 1 h1; simp only [Fin.val_one, Nat.cast_one, Fin.val_zero, Nat.cast_zero]
            at this ⊢; omega
      | succ j' =>
        cases j' using Fin.cases with
        | zero =>
          simp only [Fin.cons_succ, Fin.cons_zero] at hj
          have hor : P 0 ≠ .I ∨ P 1 ≠ .I := by
            by_contra h
            push Not at h
            have hP01 : ![P 0, P 1] = ![PauliOp.I, PauliOp.I] := by
              ext k; fin_cases k <;> simp [h.1, h.2]
            rw [hP01, cnotPauliPerm_II] at hj
            exact hj rfl
          rcases hor with h0 | h1
          · have := hP 0 h0; simp only [Fin.val_zero, Nat.cast_zero, Fin.val_succ] at this ⊢; omega
          · have := hP 1 h1; simp only [Fin.val_one, Nat.cast_one, Fin.val_succ,
              Fin.val_zero] at this ⊢; omega
        | succ j'' =>
          simp only [Fin.cons_succ] at hj
          have hP' : ∀ k : Fin N, P k.succ.succ ≠ .I →
              a - 2 ≤ (k.1 : ℤ) ∧ (k.1 : ℤ) ≤ b - 2 := by
            intro k hk
            have := hP k.succ.succ hk
            simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at this; omega
          have hih := evenBrickworkPauliPerm_support_interval N hP' j'' hj
          simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; omega

/-- One-step light-cone expansion for `oddBrickworkPauliPerm N`: if the support of `P` lies in
`[a, b]`, then the support of `oddBrickworkPauliPerm N P` lies in `[a - 1, b + 1]`. -/
theorem oddBrickworkPauliPerm_support_interval :
    ∀ (N : ℕ) {a b : ℤ} {P : PauliString N},
      (∀ j : Fin N, P j ≠ .I → a ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) ≤ b) →
      ∀ j : Fin N, oddBrickworkPauliPerm N P j ≠ .I →
        a - 1 ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) ≤ b + 1
  | 0, _, _, _, _, j, _ => Fin.elim0 j
  | N + 1, a, b, P, hP, j, hj => by
      rw [oddBrickworkPauliPerm_succ] at hj
      cases j using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero] at hj
        have := hP 0 hj; simp only [Fin.val_zero, Nat.cast_zero] at this ⊢; omega
      | succ j' =>
        simp only [Fin.cons_succ] at hj
        have hP' : ∀ k : Fin N, Fin.tail P k ≠ .I →
            a - 1 ≤ (k.1 : ℤ) ∧ (k.1 : ℤ) ≤ b - 1 := by
          intro k hk
          have := hP k.succ hk
          simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one] at this; omega
        have hih := evenBrickworkPauliPerm_support_interval N hP' j' hj
        simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; omega

private lemma brickwork_support_interval {N d : ℕ} {a b : ℤ} {P : PauliString N}
    (hP : ∀ j : Fin N, P j ≠ .I → a ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) ≤ b)
    (ω : Fin (2 * d) → PauliString N)
    (hω : 0 < shallowWalkTrajProb P (brickworkPermSeq N d) ω) :
    ∀ (m : ℕ) (hm : m < 2 * d + 1) (j : Fin N),
      shallowWalkPauliSeq P (brickworkPermSeq N d) ω ⟨m, hm⟩ j ≠ .I →
        a - (m : ℤ) ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) ≤ b + (m : ℤ)
  | 0, _, j, hj => by
      have h0 : (⟨0, Nat.zero_lt_succ (2 * d)⟩ : Fin (2 * d + 1)) = 0 := rfl
      rw [h0, shallowWalkPauliSeq_zero] at hj
      have := hP j hj; omega
  | m + 1, hm, j, hj => by
      have hm_lt : m < 2 * d := by omega
      let i : Fin (2 * d) := ⟨m, hm_lt⟩
      have hsucc : (⟨m + 1, hm⟩ : Fin (2 * d + 1)) = i.succ := rfl
      rw [hsucc, shallowWalkPauliSeq_succ] at hj
      have htw_ne : twirlTransitionProb (ω i)
          (shallowWalkPauliSeq P (brickworkPermSeq N d) ω i.castSucc) ≠ 0 := by
        intro h0
        have hp0 : shallowWalkTrajProb P (brickworkPermSeq N d) ω = 0 := by
          rw [shallowWalkTrajProb_def]
          exact Finset.prod_eq_zero (Finset.mem_univ i) h0
        linarith
      have hsupp_eq := pauliSupport_eq_of_twirlTransitionProb_ne_zero htw_ne
      have hωi : ∀ k : Fin N, ω i k ≠ .I →
          a - (m : ℤ) ≤ (k.1 : ℤ) ∧ (k.1 : ℤ) ≤ b + (m : ℤ) := by
        intro k hk
        have hk' : shallowWalkPauliSeq P (brickworkPermSeq N d) ω i.castSucc k ≠ .I := by
          rw [← mem_pauliSupport, ← hsupp_eq, mem_pauliSupport]; exact hk
        exact brickwork_support_interval hP ω hω m (by omega) k hk'
      rw [brickworkPermSeq_apply] at hj
      have hstep : a - (m : ℤ) - 1 ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) ≤ b + (m : ℤ) + 1 := by
        split_ifs at hj
        · exact evenBrickworkPauliPerm_support_interval N hωi j hj
        · exact oddBrickworkPauliPerm_support_interval N hωi j hj
      push_cast; omega

private lemma card_filter_interval_eq (N a b : ℕ) (hab : a ≤ b) (hb : b < N) :
    (Finset.univ.filter (fun j : Fin N ↦ a ≤ j.1 ∧ j.1 ≤ b)).card = b - a + 1 := by
  have hbij : (Finset.univ.filter (fun j : Fin N ↦ a ≤ j.1 ∧ j.1 ≤ b)).card =
      (Finset.Icc a b).card := by
    refine Finset.card_bij (fun j _ ↦ j.1) (fun j hj ↦ ?_) (fun j₁ _ j₂ _ h ↦ Fin.ext h)
      (fun k hk ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact Finset.mem_Icc.mpr hj
    · rw [Finset.mem_Icc] at hk
      exact ⟨⟨k, by omega⟩, by simp [hk.1, hk.2], rfl⟩
  rw [hbij, Nat.card_Icc]; omega

private lemma card_filter_int_interval_le (N a b m : ℕ) (hab : a ≤ b) :
    (Finset.univ.filter (fun j : Fin N ↦
      (a : ℤ) - (m : ℤ) ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) ≤ (b : ℤ) + (m : ℤ))).card ≤
      (b - a + 1) + 2 * m := by
  have hcard :
      (Finset.univ.filter (fun j : Fin N ↦
        (a : ℤ) - (m : ℤ) ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) ≤ (b : ℤ) + (m : ℤ))).card ≤
      (Finset.range ((b - a + 1) + 2 * m)).card := by
    refine Finset.card_le_card_of_injOn (fun j : Fin N ↦ j.1 + m - a) (fun j hj ↦ ?_)
      (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      simp only [Finset.mem_coe, Finset.mem_range]; omega
    · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hj₁ hj₂
      dsimp only at heq
      exact Fin.ext (by omega)
  simpa [Finset.card_range] using hcard

/-- **Unconditional Brickwork Light-Cone Growth Theorem**: for any qubit count `N`, depth `d`,
contiguous Pauli string `P` supported on `[a, b]` (`a ≤ b < N`), and every positive-probability
trajectory `ω` of `brickworkPermSeq N d`, the Pauli weight at every step `0 ≤ i ≤ 2d` satisfies
`|P_i| ≤ |P| + 2 i`. -/
theorem brickwork_lightCone_bound {N d a b : ℕ} (hab : a ≤ b) (hb : b < N)
    {P : PauliString N}
    (hsupp : pauliSupport P = Finset.univ.filter fun j : Fin N ↦ a ≤ j.1 ∧ j.1 ≤ b)
    (ω : Fin (2 * d) → PauliString N)
    (hω : 0 < shallowWalkTrajProb P (brickworkPermSeq N d) ω) (i : Fin (2 * d + 1)) :
    (pauliWeightCount (shallowWalkPauliSeq P (brickworkPermSeq N d) ω i) : ℝ) ≤
      (pauliWeightCount P : ℝ) + 2 * (i : ℝ) := by
  have hP : ∀ j : Fin N, P j ≠ .I → (a : ℤ) ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) ≤ (b : ℤ) := by
    intro j hj
    have hmem : j ∈ pauliSupport P := mem_pauliSupport.mpr hj
    rw [hsupp, Finset.mem_filter] at hmem
    omega
  have hsub : pauliSupport (shallowWalkPauliSeq P (brickworkPermSeq N d) ω i) ⊆
      Finset.univ.filter (fun j : Fin N ↦
        (a : ℤ) - (i.1 : ℤ) ≤ (j.1 : ℤ) ∧ (j.1 : ℤ) ≤ (b : ℤ) + (i.1 : ℤ)) := by
    intro j hj
    rw [mem_pauliSupport] at hj
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact brickwork_support_interval hP ω hω i.1 i.isLt j hj
  have hwt_le : pauliWeightCount (shallowWalkPauliSeq P (brickworkPermSeq N d) ω i) ≤
      pauliWeightCount P + 2 * i.1 := by
    rw [pauliWeightCount_def, pauliWeightCount_def, hsupp, card_filter_interval_eq N a b hab hb]
    exact (Finset.card_le_card hsub).trans (card_filter_int_interval_le N a b i.1 hab)
  exact_mod_cast hwt_le

/-- Post-layer depolarizing light-cone damping bound for any brickwork CNOT circuit on a contiguous
Pauli string `P` (Appendix D.1, `main.tex:811`, sharp `kt + t(t+1)` exponent). -/
theorem noisyPauliWeightPost_brickwork_ge_mul_noiseless {N d a b : ℕ} (hab : a ≤ b) (hb : b < N)
    {lam : ℝ} (hlam : 0 ≤ lam) {P : PauliString N}
    (hsupp : pauliSupport P = Finset.univ.filter fun j : Fin N ↦ a ≤ j.1 ∧ j.1 ≤ b) :
    let depNoisePost : Fin (2 * d + 1) → List (ℝ × PauliString N) :=
      fun l ↦ if (l : ℕ) = 0 then [] else depolarizingNoiseTerms N lam
    Real.exp (-lam * ((pauliWeightCount P : ℝ) * ((2 * d : ℕ) : ℝ) +
        ((2 * d : ℕ) : ℝ) * (((2 * d : ℕ) : ℝ) + 1))) *
      ((shallowTwirledNoisyEnsemble N (2 * d) (brickworkGateSeq N d)
        (fun _ ↦ [])).pauliWeight P).re ≤
      ((shallowTwirledNoisyEnsemble N (2 * d) (brickworkGateSeq N d)
        depNoisePost).pauliWeight P).re := by
  intro depNoisePost
  rw [shallowTwirled_noiselessPauliWeight_eq_walk (brickworkGateSeq N d) (brickworkPermSeq N d)
      (isPauliPermGate_brickworkGateSeq N d) P,
    shallowTwirled_noisyPauliWeightPost_eq_walk (brickworkGateSeq N d) (brickworkPermSeq N d)
      (isPauliPermGate_brickworkGateSeq N d) lam P,
    Complex.ofReal_re, Complex.ofReal_re]
  refine noisyPauliWeightPost_ge_mul_noiseless
    (shallowCircuitWalkEnsemble N (2 * d) P (brickworkPermSeq N d)) hlam fun ω _ hω i ↦ ?_
  rw [shallowCircuitWalkEnsemble_prob] at hω
  have h1 := brickwork_lightCone_bound hab hb hsupp ω hω i.succ
  simpa [shallowCircuitWalkEnsemble_stepWeight, Nat.cast_add, Nat.cast_one] using h1

private lemma noiselessPauliWeight_brickwork_ge_rpow {N d a b : ℕ} (hab : a ≤ b) (hb : b < N)
    {P : PauliString N}
    (hsupp : pauliSupport P = Finset.univ.filter fun j : Fin N ↦ a ≤ j.1 ∧ j.1 ≤ b) :
    (1 / 3 : ℝ) ^ ((pauliWeightCount P : ℝ) + 4 * (d : ℝ)) ≤
      ((shallowTwirledNoisyEnsemble N (2 * d) (brickworkGateSeq N d)
        (fun _ ↦ [])).pauliWeight P).re := by
  rw [shallowTwirled_noiselessPauliWeight_eq_walk (brickworkGateSeq N d) (brickworkPermSeq N d)
    (isPauliPermGate_brickworkGateSeq N d) P, Complex.ofReal_re,
    PauliWalkEnsemble.noiselessPauliWeight_def]
  simp only [shallowCircuitWalkEnsemble_trajs, shallowCircuitWalkEnsemble_prob,
    shallowCircuitWalkEnsemble_stepWeight]
  have hsum_prob : ∑ ω : Fin (2 * d) → PauliString N,
      shallowWalkTrajProb P (brickworkPermSeq N d) ω = 1 :=
    sum_shallowWalkTrajProb P (brickworkPermSeq N d)
  calc (1 / 3 : ℝ) ^ ((pauliWeightCount P : ℝ) + 4 * (d : ℝ))
      = ∑ ω : Fin (2 * d) → PauliString N,
          shallowWalkTrajProb P (brickworkPermSeq N d) ω *
            (1 / 3 : ℝ) ^ ((pauliWeightCount P : ℝ) + 4 * (d : ℝ)) := by
          rw [← Finset.sum_mul, hsum_prob, one_mul]
    _ ≤ ∑ ω : Fin (2 * d) → PauliString N,
          shallowWalkTrajProb P (brickworkPermSeq N d) ω *
            (1 / 3 : ℝ) ^ (pauliWeightCount
              (shallowWalkPauliSeq P (brickworkPermSeq N d) ω (Fin.last (2 * d))) : ℝ) := by
          refine Finset.sum_le_sum fun ω _ ↦ ?_
          rcases eq_or_lt_of_le (shallowWalkTrajProb_nonneg P (brickworkPermSeq N d) ω) with
            h0 | hpos
          · simp [← h0]
          · refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hpos)
            have hbound := brickwork_lightCone_bound hab hb hsupp ω hpos (Fin.last (2 * d))
            have hle : (pauliWeightCount
                (shallowWalkPauliSeq P (brickworkPermSeq N d) ω (Fin.last (2 * d))) : ℝ) ≤
                (pauliWeightCount P : ℝ) + 4 * (d : ℝ) := by
              have hval : ((Fin.last (2 * d) : Fin (2 * d + 1)) : ℝ) = 2 * (d : ℝ) := by
                simp only [Fin.val_last, Nat.cast_mul, Nat.cast_ofNat]
              rw [hval] at hbound; linarith
            rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 3),
              Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
            exact Real.exp_le_exp.mpr (mul_le_mul_of_nonpos_left hle
              (Real.log_nonpos (by norm_num) (by norm_num)))

/-- **Unconditional Brickwork Light-Cone Sample-Complexity Bound (Inverse Weight)**: for any qubit
count `N`, depth `d`, noise strength `lam ≥ 0`, and contiguous Pauli string `P`, the post-layer
depolarizing brickwork Pauli weight satisfies
`log₃(ω_{λ,post}(P)⁻¹) ≤ (|P| + 4d) + λ (|P|(2d) + 2d(2d+1)) / log 3` with zero `v_B`
hypothesis. -/
theorem logb3_inv_noisyPauliWeightPost_brickwork_le {N d a b : ℕ} (hab : a ≤ b) (hb : b < N)
    {lam : ℝ} (hlam : 0 ≤ lam) {P : PauliString N}
    (hsupp : pauliSupport P = Finset.univ.filter fun j : Fin N ↦ a ≤ j.1 ∧ j.1 ≤ b) :
    let depNoisePost : Fin (2 * d + 1) → List (ℝ × PauliString N) :=
      fun l ↦ if (l : ℕ) = 0 then [] else depolarizingNoiseTerms N lam
    Real.logb 3 ((shallowTwirledNoisyEnsemble N (2 * d) (brickworkGateSeq N d)
        depNoisePost).pauliWeight P).re⁻¹ ≤
      ((pauliWeightCount P : ℝ) + 4 * (d : ℝ)) +
        lam * ((pauliWeightCount P : ℝ) * (2 * (d : ℝ)) +
          2 * (d : ℝ) * (2 * (d : ℝ) + 1)) / Real.log 3 := by
  intro depNoisePost
  have h0 := noiselessPauliWeight_brickwork_ge_rpow (d := d) hab hb hsupp
  have h1 := noisyPauliWeightPost_brickwork_ge_mul_noiseless (d := d) hab hb hlam hsupp
  have h0_exp : Real.exp (-Real.log 3 * ((pauliWeightCount P : ℝ) + 4 * (d : ℝ))) ≤
      ((shallowTwirledNoisyEnsemble N (2 * d) (brickworkGateSeq N d)
        (fun _ ↦ [])).pauliWeight P).re := by
    rwa [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 3), one_div, Real.log_inv] at h0
  set B : ℝ := (pauliWeightCount P : ℝ) * (2 * (d : ℝ)) + 2 * (d : ℝ) * (2 * (d : ℝ) + 1)
  have h1' : Real.exp (-lam * B) *
      ((shallowTwirledNoisyEnsemble N (2 * d) (brickworkGateSeq N d)
        (fun _ ↦ [])).pauliWeight P).re ≤
      ((shallowTwirledNoisyEnsemble N (2 * d) (brickworkGateSeq N d)
        depNoisePost).pauliWeight P).re := by
    simpa only [B, Nat.cast_mul, Nat.cast_ofNat] using h1
  have hlb : Real.exp (-lam * B - Real.log 3 * ((pauliWeightCount P : ℝ) + 4 * (d : ℝ))) ≤
      ((shallowTwirledNoisyEnsemble N (2 * d) (brickworkGateSeq N d)
        depNoisePost).pauliWeight P).re := by
    calc Real.exp (-lam * B - Real.log 3 * ((pauliWeightCount P : ℝ) + 4 * (d : ℝ)))
        = Real.exp (-lam * B) *
            Real.exp (-Real.log 3 * ((pauliWeightCount P : ℝ) + 4 * (d : ℝ))) := by
          rw [sub_eq_add_neg, Real.exp_add, ← neg_mul]
      _ ≤ Real.exp (-lam * B) *
            ((shallowTwirledNoisyEnsemble N (2 * d) (brickworkGateSeq N d)
              (fun _ ↦ [])).pauliWeight P).re :=
          mul_le_mul_of_nonneg_left h0_exp (Real.exp_nonneg _)
      _ ≤ _ := h1'
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos _) hlb)).mpr hlb
  rw [Real.logb, div_le_iff₀ hlog3_pos, Real.log_inv]
  have hmul_eq : (((pauliWeightCount P : ℝ) + 4 * (d : ℝ)) + lam * B / Real.log 3) * Real.log 3 =
      Real.log 3 * ((pauliWeightCount P : ℝ) + 4 * (d : ℝ)) + lam * B := by
    field_simp [ne_of_gt hlog3_pos]
  linarith

/-- **Unconditional Brickwork Light-Cone Sample-Complexity Bound (Squared Shadow-Norm Ratio)**:
for any qubit count `N`, depth `d`, noise strength `lam ≥ 0`, and contiguous Pauli string `P`,
the post-layer depolarizing brickwork variance ratio satisfies
`log₃(ω₀(P) / ω_{λ,post}(P)²) ≤ (|P| + 4d) + 2λ (|P|(2d) + 2d(2d+1)) / log 3` with zero `v_B`
hypothesis. -/
theorem logb3_sq_noisyPauliWeightPost_brickwork_le {N d a b : ℕ} (hab : a ≤ b) (hb : b < N)
    {lam : ℝ} (hlam : 0 ≤ lam) {P : PauliString N}
    (hsupp : pauliSupport P = Finset.univ.filter fun j : Fin N ↦ a ≤ j.1 ∧ j.1 ≤ b) :
    let depNoisePost : Fin (2 * d + 1) → List (ℝ × PauliString N) :=
      fun l ↦ if (l : ℕ) = 0 then [] else depolarizingNoiseTerms N lam
    Real.logb 3 (((shallowTwirledNoisyEnsemble N (2 * d) (brickworkGateSeq N d)
        (fun _ ↦ [])).pauliWeight P).re /
        (((shallowTwirledNoisyEnsemble N (2 * d) (brickworkGateSeq N d)
          depNoisePost).pauliWeight P).re) ^ 2) ≤
      ((pauliWeightCount P : ℝ) + 4 * (d : ℝ)) +
        2 * lam * ((pauliWeightCount P : ℝ) * (2 * (d : ℝ)) +
          2 * (d : ℝ) * (2 * (d : ℝ) + 1)) / Real.log 3 := by
  intro depNoisePost
  have h0 := noiselessPauliWeight_brickwork_ge_rpow (d := d) hab hb hsupp
  have h0_exp : Real.exp (-Real.log 3 * ((pauliWeightCount P : ℝ) + 4 * (d : ℝ))) ≤
      ((shallowTwirledNoisyEnsemble N (2 * d) (brickworkGateSeq N d)
        (fun _ ↦ [])).pauliWeight P).re := by
    rwa [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 1 / 3), one_div, Real.log_inv] at h0
  have hE0_pos : 0 < ((shallowTwirledNoisyEnsemble N (2 * d) (brickworkGateSeq N d)
      (fun _ ↦ [])).pauliWeight P).re := lt_of_lt_of_le (Real.exp_pos _) h0_exp
  have h1 := noisyPauliWeightPost_brickwork_ge_mul_noiseless (d := d) hab hb hlam hsupp
  set B : ℝ := (pauliWeightCount P : ℝ) * (2 * (d : ℝ)) + 2 * (d : ℝ) * (2 * (d : ℝ) + 1)
  have h1' : Real.exp (-lam * B) *
      ((shallowTwirledNoisyEnsemble N (2 * d) (brickworkGateSeq N d)
        (fun _ ↦ [])).pauliWeight P).re ≤
      ((shallowTwirledNoisyEnsemble N (2 * d) (brickworkGateSeq N d)
        depNoisePost).pauliWeight P).re := by
    simpa only [B, Nat.cast_mul, Nat.cast_ofNat] using h1
  have hElam_pos : 0 < ((shallowTwirledNoisyEnsemble N (2 * d) (brickworkGateSeq N d)
      depNoisePost).pauliWeight P).re :=
    lt_of_lt_of_le (mul_pos (Real.exp_pos _) hE0_pos) h1'
  set ω₀ := ((shallowTwirledNoisyEnsemble N (2 * d) (brickworkGateSeq N d)
    (fun _ ↦ [])).pauliWeight P).re
  set ωp := ((shallowTwirledNoisyEnsemble N (2 * d) (brickworkGateSeq N d)
    depNoisePost).pauliWeight P).re
  have hratio : ω₀ / ωp ^ 2 ≤
      Real.exp (2 * lam * B) /
        Real.exp (-Real.log 3 * ((pauliWeightCount P : ℝ) + 4 * (d : ℝ))) := by
    have hsq := pow_le_pow_left₀ (by positivity) h1' 2
    have hexp_inv : (Real.exp (-lam * B) ^ 2)⁻¹ = Real.exp (2 * lam * B) := by
      rw [sq, ← Real.exp_add, ← Real.exp_neg]; congr 1; ring
    calc ω₀ / ωp ^ 2
        ≤ ω₀ / (Real.exp (-lam * B) * ω₀) ^ 2 :=
          div_le_div_of_nonneg_left (le_of_lt hE0_pos) (by positivity) hsq
      _ = Real.exp (2 * lam * B) / ω₀ := by
          rw [← hexp_inv]; field_simp [ne_of_gt hE0_pos, ne_of_gt (Real.exp_pos (-lam * B))]
      _ ≤ Real.exp (2 * lam * B) /
            Real.exp (-Real.log 3 * ((pauliWeightCount P : ℝ) + 4 * (d : ℝ))) :=
          div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) h0_exp
  have hlog := Real.log_le_log (div_pos hE0_pos (sq_pos_of_pos hElam_pos)) hratio
  rw [Real.log_div (ne_of_gt (Real.exp_pos _)) (ne_of_gt (Real.exp_pos _)),
    Real.log_exp, Real.log_exp] at hlog
  have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
  rw [Real.logb, div_le_iff₀ hlog3_pos]
  have hmul_eq : (((pauliWeightCount P : ℝ) + 4 * (d : ℝ)) + 2 * lam * B / Real.log 3) *
      Real.log 3 =
      Real.log 3 * ((pauliWeightCount P : ℝ) + 4 * (d : ℝ)) + 2 * lam * B := by
    field_simp [ne_of_gt hlog3_pos]
  linarith

/-! ### Non-Vacuity Witness on a 6-Qubit Depth-1 Brickwork Circuit (`N = 6 > k + 2 = 4`) -/

private def sixQubitInitPauli : PauliString 6 := ![.Z, .Z, .I, .I, .I, .I]

private def cnotTarget2 (a b : PauliOp) : PauliString 2 :=
  match a, b with
  | .I, .I => ![.I, .I] | .I, .X => ![.I, .X] | .I, .Y => ![.Z, .Y] | .I, .Z => ![.Z, .Z]
  | .X, .I => ![.X, .X] | .X, .X => ![.X, .I] | .X, .Y => ![.Y, .Z] | .X, .Z => ![.Y, .Y]
  | .Y, .I => ![.Y, .X] | .Y, .X => ![.Y, .I] | .Y, .Y => ![.X, .Z] | .Y, .Z => ![.X, .Y]
  | .Z, .I => ![.Z, .I] | .Z, .X => ![.Z, .X] | .Z, .Y => ![.I, .Y] | .Z, .Z => ![.I, .Z]

private lemma cnotPauliPerm_eval (a b : PauliOp) :
    cnotPauliPerm ![a, b] = cnotTarget2 a b := by
  obtain ⟨ε, _, hconj⟩ := (cnotMat_kronecker_conj_pauliStringOp ![a, b]).1
  by_contra hne
  have htr : (cnotMat * pauliStringOp ![a, b] * cnotMat *
      pauliStringOp (cnotTarget2 a b)).trace = 0 := by
    rw [hconj, Matrix.smul_mul, Matrix.trace_smul, trace_pauliStringOp_mul]
    simp [hne]
  have hnz : (cnotMat * pauliStringOp ![a, b] * cnotMat *
      pauliStringOp (cnotTarget2 a b)).trace ≠ 0 := by
    have hsum4 (f : (Fin 2 → Fin 2) → ℂ) :
        ∑ y : Fin 2 → Fin 2, f y = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
      have hu : (Finset.univ : Finset (Fin 2 → Fin 2)) =
          {![0, 0], ![0, 1], ![1, 0], ![1, 1]} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        generalize hx0 : x 0 = u; generalize hx1 : x 1 = v
        fin_cases u <;> fin_cases v
        · left; ext i; fin_cases i <;> simp [hx0, hx1]
        · right; left; ext i; fin_cases i <;> simp [hx0, hx1]
        · right; right; left; ext i; fin_cases i <;> simp [hx0, hx1]
        · right; right; right; ext i; fin_cases i <;> simp [hx0, hx1]
      rw [hu]; simp [add_assoc]
    have hfin2 (u v : Fin 2) : u + (u + v) = v := by fin_cases u <;> fin_cases v <;> decide
    have hmul_entry (x : Fin 2 → Fin 2) :
        (cnotMat * pauliStringOp ![a, b] * cnotMat * pauliStringOp (cnotTarget2 a b)) x x =
          ∑ y : Fin 2 → Fin 2,
            (pauliMat a (x 0) (y 0) * pauliMat b (x 0 + x 1) (y 0 + y 1)) *
              (pauliMat (cnotTarget2 a b 0) (y 0) (x 0) *
                pauliMat (cnotTarget2 a b 1) (y 1) (x 1)) := by
      have hcnot (r s : Fin 2 → Fin 2) :
          (cnotMat * pauliStringOp ![a, b] * cnotMat) r s =
            pauliMat a (r 0) (s 0) * pauliMat b (r 0 + r 1) (s 0 + s 1) := by
        simp only [Matrix.mul_apply, cnotMat_apply, pauliStringOp_apply, Fin.prod_univ_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, ite_mul, one_mul, zero_mul,
          Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, mul_ite, mul_one, mul_zero]
        have huniq : ∀ y : Fin 2 → Fin 2, (![y 0, y 0 + y 1] = s) ↔ y = ![s 0, s 0 + s 1] := by
          intro y; constructor
          · intro hy; ext i; fin_cases i
            · exact congrArg Fin.val (congrFun hy 0)
            · have h0 : y 0 = s 0 := congrFun hy 0
              have h1 : y 0 + y 1 = s 1 := congrFun hy 1
              simpa [← h0, ← h1] using (congrArg Fin.val (hfin2 (y 0) (y 1))).symm
          · rintro rfl; ext i; fin_cases i
            · rfl
            · simpa using congrArg Fin.val (hfin2 (s 0) (s 1))
        simp_rw [huniq]
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Matrix.cons_val_zero,
          Matrix.cons_val_one]
      rw [Matrix.mul_apply]
      refine Finset.sum_congr rfl fun y _ ↦ ?_
      rw [hcnot, pauliStringOp_apply, Fin.prod_univ_two]
    rw [Matrix.trace, hsum4]
    simp only [Matrix.diag_apply, hmul_entry, hsum4]
    cases a <;> cases b <;>
      simp [cnotTarget2, pauliMat_I, pauliMat_X_apply, pauliMat_Y_apply_zero_zero,
        pauliMat_Y_apply_zero_one, pauliMat_Y_apply_one_zero, pauliMat_Y_apply_one_one,
        pauliMat_Z_apply_zero_zero, pauliMat_Z_apply_zero_one, pauliMat_Z_apply_one_zero,
        pauliMat_Z_apply_one_one] <;>
      norm_num [Complex.I_sq]
  exact hnz htr

private lemma pauliWeightCount_six (P : PauliString 6) :
    (pauliWeightCount P : ℝ) =
      (if P 0 = .I then 0 else 1) + (if P 1 = .I then 0 else 1) +
      (if P 2 = .I then 0 else 1) + (if P 3 = .I then 0 else 1) +
      (if P 4 = .I then 0 else 1) + (if P 5 = .I then 0 else 1) := by
  rw [pauliWeightCount_def, pauliSupport_def, Finset.card_filter, Nat.cast_sum, Fin.sum_univ_six]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_not]

private lemma sum_pauliString6_twirl_zero (p₀ p₁ : PauliOp) (f : PauliString 6 → ℝ) :
    ∑ Q : PauliString 6, twirlTransitionProb Q ![p₀, p₁, .I, .I, .I, .I] * f Q =
      ∑ q₀ : PauliOp, ∑ q₁ : PauliOp,
        singleQubitTwirlTransfer q₀ p₀ * singleQubitTwirlTransfer q₁ p₁ *
          f ![q₀, q₁, .I, .I, .I, .I] := by
  let S : Finset (PauliString 6) :=
    Finset.univ.filter fun Q ↦ Q 2 = .I ∧ Q 3 = .I ∧ Q 4 = .I ∧ Q 5 = .I
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [← Fintype.sum_prod_type (f := fun p : PauliOp × PauliOp ↦
        singleQubitTwirlTransfer p.1 p₀ * singleQubitTwirlTransfer p.2 p₁ *
          f ![p.1, p.2, .I, .I, .I, .I])]
    refine Finset.sum_bij (fun Q _ ↦ (Q 0, Q 1)) (fun _ _ ↦ Finset.mem_univ _)
      (fun Q₁ h₁ Q₂ h₂ heq ↦ ?_) (fun p _ ↦ ?_) (fun Q hQ ↦ ?_)
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      obtain ⟨h0, h1⟩ := Prod.mk.inj heq
      ext j; fin_cases j <;> simp [h0, h1, h₁, h₂]
    · refine ⟨![p.1, p.2, .I, .I, .I, .I], ?_, rfl⟩
      simp [S]
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
      have hQeq : Q = ![Q 0, Q 1, .I, .I, .I, .I] := by
        ext j; fin_cases j <;> simp [hQ]
      rw [twirlTransitionProb_def, Fin.prod_univ_six]
      simp [hQ.1, hQ.2.1, hQ.2.2.1, hQ.2.2.2, singleQubitTwirlTransfer_apply, ← hQeq]
  · intro Q _ hQ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
    have h0 : twirlTransitionProb Q ![p₀, p₁, .I, .I, .I, .I] = 0 := by
      rw [twirlTransitionProb_def, Fin.prod_univ_six]
      by_cases h2 : Q 2 = .I
      · by_cases h3 : Q 3 = .I
        · by_cases h4 : Q 4 = .I
          · have h5 : Q 5 ≠ .I := fun h5 ↦ hQ ⟨h2, h3, h4, h5⟩
            simp [singleQubitTwirlTransfer_apply, h5]
          · simp [singleQubitTwirlTransfer_apply, h4]
        · simp [singleQubitTwirlTransfer_apply, h3]
      · simp [singleQubitTwirlTransfer_apply, h2]
    rw [h0, zero_mul]

private lemma sixQubitBrickwork_expectedFinalWeight :
    (shallowCircuitWalkEnsemble 6 2 sixQubitInitPauli
      (brickworkPermSeq 6 1)).expectedFinalWeight = 56 / 27 := by
  rw [PauliWalkEnsemble.expectedFinalWeight_def]
  simp only [shallowCircuitWalkEnsemble_trajs, shallowCircuitWalkEnsemble_prob,
    shallowCircuitWalkEnsemble_stepWeight]
  let e2 : (Fin 2 → PauliString 6) ≃ PauliString 6 × PauliString 6 :=
    ⟨fun ω ↦ (ω 0, ω 1), fun p ↦ ![p.1, p.2],
      fun ω ↦ by ext i; fin_cases i <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
  rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
  have hprob (Q₀ Q₁ : PauliString 6) :
      shallowWalkTrajProb sixQubitInitPauli (brickworkPermSeq 6 1) ![Q₀, Q₁] =
        twirlTransitionProb Q₀ sixQubitInitPauli *
          twirlTransitionProb Q₁ (evenBrickworkPauliPerm 6 Q₀) := by
    rw [shallowWalkTrajProb_def, Fin.prod_univ_two]
    have h1 : shallowWalkPauliSeq sixQubitInitPauli (brickworkPermSeq 6 1) ![Q₀, Q₁]
        (1 : Fin 2).castSucc = evenBrickworkPauliPerm 6 Q₀ := by
      change shallowWalkPauliSeq sixQubitInitPauli (brickworkPermSeq 6 1) ![Q₀, Q₁]
        (0 : Fin 2).succ = _
      rw [shallowWalkPauliSeq_succ, brickworkPermSeq_apply]; rfl
    rw [h1]; simp [shallowWalkPauliSeq_zero]
  have hfinal (Q₀ Q₁ : PauliString 6) :
      shallowWalkPauliSeq sixQubitInitPauli (brickworkPermSeq 6 1) ![Q₀, Q₁] (Fin.last 2) =
        oddBrickworkPauliPerm 6 Q₁ := by
    change shallowWalkPauliSeq sixQubitInitPauli (brickworkPermSeq 6 1) ![Q₀, Q₁]
      (1 : Fin 2).succ = _
    rw [shallowWalkPauliSeq_succ, brickworkPermSeq_apply]; rfl
  simp_rw [e2, Equiv.coe_fn_symm_mk, hprob, hfinal, mul_assoc, ← Finset.mul_sum]
  change ∑ Q₀ : PauliString 6, twirlTransitionProb Q₀ ![.Z, .Z, .I, .I, .I, .I] *
    ∑ Q₁ : PauliString 6, twirlTransitionProb Q₁ (evenBrickworkPauliPerm 6 Q₀) *
      (pauliWeightCount (oddBrickworkPauliPerm 6 Q₁) : ℝ) = 56 / 27
  rw [sum_pauliString6_twirl_zero .Z .Z]
  have heven (q₀ q₁ : PauliOp) :
      evenBrickworkPauliPerm 6 ![q₀, q₁, .I, .I, .I, .I] =
        ![cnotPauliPerm ![q₀, q₁] 0, cnotPauliPerm ![q₀, q₁] 1, .I, .I, .I, .I] := by
    rw [evenBrickworkPauliPerm_succ_succ]
    have htail : evenBrickworkPauliPerm 4 ![.I, .I, .I, .I] = ![.I, .I, .I, .I] := by
      rw [evenBrickworkPauliPerm_succ_succ]
      have htail2 : evenBrickworkPauliPerm 2 ![.I, .I] = ![.I, .I] := by
        rw [evenBrickworkPauliPerm_succ_succ, evenBrickworkPauliPerm_zero]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cnotPauliPerm_II]
        ext i; fin_cases i <;> rfl
      have harg : (fun j : Fin 2 ↦ (![PauliOp.I, .I, .I, .I] : PauliString 4) j.succ.succ) =
          ![.I, .I] := by ext i; fin_cases i <;> rfl
      rw [harg, htail2]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cnotPauliPerm_II]
      ext i; fin_cases i <;> rfl
    have harg6 : (fun j : Fin 4 ↦ (![q₀, q₁, .I, .I, .I, .I] : PauliString 6) j.succ.succ) =
        ![.I, .I, .I, .I] := by ext i; fin_cases i <;> rfl
    rw [harg6, htail]
    ext i; fin_cases i <;> rfl
  have hodd (r₀ r₁ : PauliOp) :
      oddBrickworkPauliPerm 6 ![r₀, r₁, .I, .I, .I, .I] =
        ![r₀, cnotPauliPerm ![r₁, .I] 0, cnotPauliPerm ![r₁, .I] 1, .I, .I, .I] := by
    rw [oddBrickworkPauliPerm_succ]
    have htail5 : Fin.tail (![r₀, r₁, .I, .I, .I, .I] : PauliString 6) =
        ![r₁, .I, .I, .I, .I] := by ext i; fin_cases i <;> rfl
    rw [htail5, evenBrickworkPauliPerm_succ_succ]
    have htail3 : evenBrickworkPauliPerm 3 ![.I, .I, .I] = ![.I, .I, .I] := by
      rw [evenBrickworkPauliPerm_succ_succ]
      have harg1 : (fun j : Fin 1 ↦ (![PauliOp.I, .I, .I] : PauliString 3) j.succ.succ) =
          ![.I] := by ext i; fin_cases i; rfl
      rw [harg1, evenBrickworkPauliPerm_one]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, cnotPauliPerm_II]
      ext i; fin_cases i <;> rfl
    have harg3 : (fun j : Fin 3 ↦ (![r₁, .I, .I, .I, .I] : PauliString 5) j.succ.succ) =
        ![.I, .I, .I] := by ext i; fin_cases i <;> rfl
    rw [harg3, htail3]
    ext i; fin_cases i <;> rfl
  simp_rw [heven, sum_pauliString6_twirl_zero, hodd, pauliWeightCount_six]
  have hu : (Finset.univ : Finset PauliOp) = {.I, .X, .Y, .Z} := by ext p; cases p <;> simp
  simp only [hu, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    reduceCtorEq, or_self, not_false_eq_true, cnotPauliPerm_eval, cnotTarget2,
    singleQubitTwirlTransfer_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.cons_val_four, Matrix.cons_val]
  norm_num

/-- **6-Qubit Depth-1 Brickwork Non-Vacuity Witness (`N = 6 > k + 2 = 4`)**:
Jointly verifies all hypotheses and conclusions of both pre-layer (`depNoise`,
`shadowNormLog3_inv_shallowTwirled_le`, `shadowNormLog3_sq_shallowTwirled_le`) and repaired
post-layer (`depNoisePost`, `shadowNormLog3Post_inv_shallowTwirled_le`,
`shadowNormLog3Post_sq_shallowTwirled_le`) Theorem 1 bounds on the genuine 6-qubit, depth-$d = 1$
($L = 2$ layers) alternating brickwork CNOT circuit
`shallowTwirledNoisyEnsemble 6 2 (brickworkGateSeq 6 1)` for the weight-2 contiguous Pauli string
$P = Z_0 Z_1 I_2 I_3 I_4 I_5$, where $v_B = 227/1296 \le 1/2$ holds unconditionally. -/
theorem sixQubitBrickwork_theorem1_witness :
    let P : PauliString 6 := ![.Z, .Z, .I, .I, .I, .I]
    let W := shallowCircuitWalkEnsemble 6 2 P (brickworkPermSeq 6 1)
    pauliSupport P = Finset.univ.filter (fun j : Fin 6 ↦ 0 ≤ j.1 ∧ j.1 ≤ 1) ∧
    pauliWeightCount P = 2 ∧
    W.expectedFinalWeight = 56 / 27 ∧
    W.butterflyVelocity 2 = 227 / 1296 ∧
    0 < W.butterflyVelocity 2 ∧
    W.butterflyVelocity 2 ≤ 1 / 2 ∧
    ∀ {lam : ℝ}, 0 ≤ lam →
      let depNoise : Fin 3 → List (ℝ × PauliString 6) :=
        fun l ↦ if (l : ℕ) < 2 then depolarizingNoiseTerms 6 lam else []
      let depNoisePost : Fin 3 → List (ℝ × PauliString 6) :=
        fun l ↦ if (l : ℕ) = 0 then [] else depolarizingNoiseTerms 6 lam
      Real.logb 3 ((shallowTwirledNoisyEnsemble 6 2 (brickworkGateSeq 6 1)
          depNoise).pauliWeight P).re⁻¹ ≤ shadowNormLog3Bound 2 lam 2 ∧
      Real.logb 3 (((shallowTwirledNoisyEnsemble 6 2 (brickworkGateSeq 6 1)
          (fun _ ↦ [])).pauliWeight P).re /
          (((shallowTwirledNoisyEnsemble 6 2 (brickworkGateSeq 6 1)
            depNoise).pauliWeight P).re) ^ 2) ≤ shadowNormLog3Bound 2 (2 * lam) 2 ∧
      Real.logb 3 ((shallowTwirledNoisyEnsemble 6 2 (brickworkGateSeq 6 1)
          depNoisePost).pauliWeight P).re⁻¹ ≤ shadowNormLog3PostBound 2 lam 2 ∧
      Real.logb 3 (((shallowTwirledNoisyEnsemble 6 2 (brickworkGateSeq 6 1)
          (fun _ ↦ [])).pauliWeight P).re /
          (((shallowTwirledNoisyEnsemble 6 2 (brickworkGateSeq 6 1)
            depNoisePost).pauliWeight P).re) ^ 2) ≤ shadowNormLog3PostBound 2 (2 * lam) 2 := by
  dsimp only
  have hPeq : (![.Z, .Z, .I, .I, .I, .I] : PauliString 6) = sixQubitInitPauli := rfl
  rw [hPeq]
  have hsupp : pauliSupport sixQubitInitPauli =
      Finset.univ.filter (fun j : Fin 6 ↦ 0 ≤ j.1 ∧ j.1 ≤ 1) := by
    ext j; fin_cases j <;> simp [sixQubitInitPauli]
  have hwt : pauliWeightCount sixQubitInitPauli = 2 := by
    rw [pauliWeightCount_def, hsupp, card_filter_interval_eq 6 0 1 (by omega) (by omega)]
  have hexp := sixQubitBrickwork_expectedFinalWeight
  have hbp : bulkParticleDensity 2 = 96 / 125 := by
    rw [bulkParticleDensity_def, bulkHoleProb_def, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [catalan_zero, catalan_one]
  have hvB : (shallowCircuitWalkEnsemble 6 2 sixQubitInitPauli
      (brickworkPermSeq 6 1)).butterflyVelocity 2 = 227 / 1296 := by
    rw [PauliWalkEnsemble.butterflyVelocity_def, hexp, hbp]; norm_num
  have hvB_le : (shallowCircuitWalkEnsemble 6 2 sixQubitInitPauli
      (brickworkPermSeq 6 1)).butterflyVelocity
        (pauliWeightCount sixQubitInitPauli : ℝ) ≤ 1 / 2 := by
    rw [hwt]; norm_num [hvB]
  refine ⟨hsupp, hwt, hexp, hvB, by rw [hvB]; norm_num, by rw [hvB]; norm_num, fun hlam ↦ ?_⟩
  have h1 := shadowNormLog3_inv_shallowTwirled_le (brickworkGateSeq 6 1) (brickworkPermSeq 6 1)
    (isPauliPermGate_brickworkGateSeq 6 1) (by omega) hlam sixQubitInitPauli
    (fun ω hω i ↦ brickwork_lightCone_bound (by omega) (by omega) hsupp ω hω i.castSucc) hvB_le
  have h2 := shadowNormLog3_sq_shallowTwirled_le (brickworkGateSeq 6 1) (brickworkPermSeq 6 1)
    (isPauliPermGate_brickworkGateSeq 6 1) (by omega) hlam sixQubitInitPauli
    (fun ω hω i ↦ brickwork_lightCone_bound (by omega) (by omega) hsupp ω hω i.castSucc) hvB_le
  have hcone_post : ∀ ω : Fin 2 → PauliString 6,
      0 < shallowWalkTrajProb sixQubitInitPauli (brickworkPermSeq 6 1) ω →
      ∀ i : Fin 2, (pauliWeightCount
          (shallowWalkPauliSeq sixQubitInitPauli (brickworkPermSeq 6 1) ω i.succ) : ℝ) ≤
        (pauliWeightCount sixQubitInitPauli : ℝ) + 2 * ((i : ℝ) + 1) := by
    intro ω hω i
    have hlc := brickwork_lightCone_bound (d := 1) (by omega) (by omega) hsupp ω hω i.succ
    simpa [Nat.cast_add, Nat.cast_one] using hlc
  have h3 := shadowNormLog3Post_inv_shallowTwirled_le (brickworkGateSeq 6 1) (brickworkPermSeq 6 1)
    (isPauliPermGate_brickworkGateSeq 6 1) (by omega) hlam sixQubitInitPauli hcone_post hvB_le
  have h4 := shadowNormLog3Post_sq_shallowTwirled_le (brickworkGateSeq 6 1) (brickworkPermSeq 6 1)
    (isPauliPermGate_brickworkGateSeq 6 1) (by omega) hlam sixQubitInitPauli hcone_post hvB_le
  rw [hwt] at h1 h2 h3 h4
  exact ⟨by simpa using h1, by simpa using h2, by simpa using h3, by simpa using h4⟩

/-! ### Counterexample: Deterministic CNOT Brickwork Can Exceed `v_B = 1 / 2` -/

private def threeQubitMidPauli : PauliString 3 := ![.I, .Z, .I]

private lemma pauliWeightCount_three (P : PauliString 3) :
    (pauliWeightCount P : ℝ) =
      (if P 0 = .I then 0 else 1) + (if P 1 = .I then 0 else 1) +
      (if P 2 = .I then 0 else 1) := by
  rw [pauliWeightCount_def, pauliSupport_def, Finset.card_filter, Nat.cast_sum, Fin.sum_univ_three]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, ite_not]

private lemma sum_pauliString3_twirl_mid (p₁ : PauliOp) (f : PauliString 3 → ℝ) :
    ∑ Q : PauliString 3, twirlTransitionProb Q ![.I, p₁, .I] * f Q =
      ∑ q₁ : PauliOp, singleQubitTwirlTransfer q₁ p₁ * f ![.I, q₁, .I] := by
  let S : Finset (PauliString 3) := Finset.univ.filter fun Q ↦ Q 0 = .I ∧ Q 2 = .I
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · refine Finset.sum_bij (fun Q _ ↦ Q 1) (fun _ _ ↦ Finset.mem_univ _)
      (fun Q₁ h₁ Q₂ h₂ heq ↦ ?_) (fun q₁ _ ↦ ?_) (fun Q hQ ↦ ?_)
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      ext j; fin_cases j <;> simp [heq, h₁, h₂]
    · exact ⟨![.I, q₁, .I], by simp [S], rfl⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
      have hQeq : Q = ![.I, Q 1, .I] := by ext j; fin_cases j <;> simp [hQ]
      rw [twirlTransitionProb_def, Fin.prod_univ_three]
      simp [hQ.1, hQ.2, singleQubitTwirlTransfer_apply, ← hQeq]
  · intro Q _ hQ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
    have h0 : twirlTransitionProb Q ![.I, p₁, .I] = 0 := by
      rw [twirlTransitionProb_def, Fin.prod_univ_three]
      by_cases h0' : Q 0 = .I
      · have h2' : Q 2 ≠ .I := fun h2' ↦ hQ ⟨h0', h2'⟩
        simp [singleQubitTwirlTransfer_apply, h2']
      · simp [singleQubitTwirlTransfer_apply, h0']
    rw [h0, zero_mul]

private lemma sum_pauliString3_twirl_left2 (p₀ p₁ : PauliOp) (f : PauliString 3 → ℝ) :
    ∑ Q : PauliString 3, twirlTransitionProb Q ![p₀, p₁, .I] * f Q =
      ∑ q₀ : PauliOp, ∑ q₁ : PauliOp,
        singleQubitTwirlTransfer q₀ p₀ * singleQubitTwirlTransfer q₁ p₁ *
          f ![q₀, q₁, .I] := by
  let S : Finset (PauliString 3) := Finset.univ.filter fun Q ↦ Q 2 = .I
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · rw [← Fintype.sum_prod_type (f := fun p : PauliOp × PauliOp ↦
        singleQubitTwirlTransfer p.1 p₀ * singleQubitTwirlTransfer p.2 p₁ *
          f ![p.1, p.2, .I])]
    refine Finset.sum_bij (fun Q _ ↦ (Q 0, Q 1)) (fun _ _ ↦ Finset.mem_univ _)
      (fun Q₁ h₁ Q₂ h₂ heq ↦ ?_) (fun p _ ↦ ?_) (fun Q hQ ↦ ?_)
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h₁ h₂
      obtain ⟨h0, h1⟩ := Prod.mk.inj heq
      ext j; fin_cases j <;> simp [h0, h1, h₁, h₂]
    · exact ⟨![p.1, p.2, .I], by simp [S], rfl⟩
    · simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
      have hQeq : Q = ![Q 0, Q 1, .I] := by ext j; fin_cases j <;> simp [hQ]
      rw [twirlTransitionProb_def, Fin.prod_univ_three]
      simp [hQ, singleQubitTwirlTransfer_apply, ← hQeq]
  · intro Q _ hQ
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at hQ
    have h0 : twirlTransitionProb Q ![p₀, p₁, .I] = 0 := by
      rw [twirlTransitionProb_def, Fin.prod_univ_three]
      simp [singleQubitTwirlTransfer_apply, hQ]
    rw [h0, zero_mul]

/-- **Counterexample showing deterministic CNOT brickwork violates `v_B ≤ 1/2`**:
for $N = 3$, depth $d = 1$ ($L = 2$ layers), and the interior single-site contiguous Pauli
string $P = I_0 Z_1 I_2$ (`a = 1, b = 1, |P| = 1`), CNOT spreading at both boundaries yields
$\mathbb{E}[l_2] = 7/3$ and effective butterfly velocity $v_B = 587 / 1152 > 1 / 2$. Unlike the
2-qubit Haar-random brickwork ensemble assumed in Theorem 1 (`main.tex:225–241`, `Ippoliti_2023`),
arbitrary deterministic CNOT brickwork cannot satisfy `hvB` unconditionally. -/
theorem cnotBrickwork_butterflyVelocity_gt_half_counterexample :
    let P : PauliString 3 := ![.I, .Z, .I]
    let W := shallowCircuitWalkEnsemble 3 2 P (brickworkPermSeq 3 1)
    pauliSupport P = Finset.univ.filter (fun j : Fin 3 ↦ 1 ≤ j.1 ∧ j.1 ≤ 1) ∧
    pauliWeightCount P = 1 ∧
    W.expectedFinalWeight = 7 / 3 ∧
    W.butterflyVelocity 1 = 587 / 1152 ∧
    (1 / 2 : ℝ) < W.butterflyVelocity (pauliWeightCount P : ℝ) := by
  dsimp only
  have hPeq : (![.I, .Z, .I] : PauliString 3) = threeQubitMidPauli := rfl
  rw [hPeq]
  have hsupp : pauliSupport threeQubitMidPauli =
      Finset.univ.filter (fun j : Fin 3 ↦ 1 ≤ j.1 ∧ j.1 ≤ 1) := by
    ext j; fin_cases j <;> simp [threeQubitMidPauli]
  have hwt : pauliWeightCount threeQubitMidPauli = 1 := by
    rw [pauliWeightCount_def, hsupp, card_filter_interval_eq 3 1 1 (by omega) (by omega)]
  have hexp : (shallowCircuitWalkEnsemble 3 2 threeQubitMidPauli
      (brickworkPermSeq 3 1)).expectedFinalWeight = 7 / 3 := by
    rw [PauliWalkEnsemble.expectedFinalWeight_def]
    simp only [shallowCircuitWalkEnsemble_trajs, shallowCircuitWalkEnsemble_prob,
      shallowCircuitWalkEnsemble_stepWeight]
    let e2 : (Fin 2 → PauliString 3) ≃ PauliString 3 × PauliString 3 :=
      ⟨fun ω ↦ (ω 0, ω 1), fun p ↦ ![p.1, p.2],
        fun ω ↦ by ext i; fin_cases i <;> rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [← Equiv.sum_comp e2.symm, Fintype.sum_prod_type]
    have hprob (Q₀ Q₁ : PauliString 3) :
        shallowWalkTrajProb threeQubitMidPauli (brickworkPermSeq 3 1) ![Q₀, Q₁] =
          twirlTransitionProb Q₀ threeQubitMidPauli *
            twirlTransitionProb Q₁ (evenBrickworkPauliPerm 3 Q₀) := by
      rw [shallowWalkTrajProb_def, Fin.prod_univ_two]
      have h1 : shallowWalkPauliSeq threeQubitMidPauli (brickworkPermSeq 3 1) ![Q₀, Q₁]
          (1 : Fin 2).castSucc = evenBrickworkPauliPerm 3 Q₀ := by
        change shallowWalkPauliSeq threeQubitMidPauli (brickworkPermSeq 3 1) ![Q₀, Q₁]
          (0 : Fin 2).succ = _
        rw [shallowWalkPauliSeq_succ, brickworkPermSeq_apply]; rfl
      rw [h1]; simp [shallowWalkPauliSeq_zero]
    have hfinal (Q₀ Q₁ : PauliString 3) :
        shallowWalkPauliSeq threeQubitMidPauli (brickworkPermSeq 3 1) ![Q₀, Q₁] (Fin.last 2) =
          oddBrickworkPauliPerm 3 Q₁ := by
      change shallowWalkPauliSeq threeQubitMidPauli (brickworkPermSeq 3 1) ![Q₀, Q₁]
        (1 : Fin 2).succ = _
      rw [shallowWalkPauliSeq_succ, brickworkPermSeq_apply]; rfl
    simp_rw [e2, Equiv.coe_fn_symm_mk, hprob, hfinal, mul_assoc, ← Finset.mul_sum]
    change ∑ Q₀ : PauliString 3, twirlTransitionProb Q₀ ![.I, .Z, .I] *
      ∑ Q₁ : PauliString 3, twirlTransitionProb Q₁ (evenBrickworkPauliPerm 3 Q₀) *
        (pauliWeightCount (oddBrickworkPauliPerm 3 Q₁) : ℝ) = 7 / 3
    rw [sum_pauliString3_twirl_mid .Z]
    have heven (q₁ : PauliOp) :
        evenBrickworkPauliPerm 3 ![.I, q₁, .I] =
          ![cnotPauliPerm ![.I, q₁] 0, cnotPauliPerm ![.I, q₁] 1, .I] := by
      rw [evenBrickworkPauliPerm_succ_succ]
      have harg : (fun j : Fin 1 ↦ (![PauliOp.I, q₁, .I] : PauliString 3) j.succ.succ) =
          ![.I] := by ext i; fin_cases i; rfl
      rw [harg, evenBrickworkPauliPerm_one]
      ext i; fin_cases i <;> rfl
    have hodd (r₀ r₁ : PauliOp) :
        oddBrickworkPauliPerm 3 ![r₀, r₁, .I] =
          ![r₀, cnotPauliPerm ![r₁, .I] 0, cnotPauliPerm ![r₁, .I] 1] := by
      rw [oddBrickworkPauliPerm_succ]
      have htail2 : Fin.tail (![r₀, r₁, .I] : PauliString 3) = ![r₁, .I] := by
        ext i; fin_cases i <;> rfl
      rw [htail2, evenBrickworkPauliPerm_succ_succ]
      have harg0 : (fun j : Fin 0 ↦ (![r₁, PauliOp.I] : PauliString 2) j.succ.succ) =
          Fin.elim0 := by ext i; exact Fin.elim0 i
      rw [harg0, evenBrickworkPauliPerm_zero]
      ext i; fin_cases i <;> rfl
    simp_rw [heven, sum_pauliString3_twirl_left2, hodd, pauliWeightCount_three]
    have hu : (Finset.univ : Finset PauliOp) = {.I, .X, .Y, .Z} := by ext p; cases p <;> simp
    simp only [hu, Finset.sum_insert, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
      reduceCtorEq, or_self, not_false_eq_true, cnotPauliPerm_eval, cnotTarget2,
      singleQubitTwirlTransfer_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two]
    norm_num
  have hbp : bulkParticleDensity 2 = 96 / 125 := by
    rw [bulkParticleDensity_def, bulkHoleProb_def, Finset.sum_range_succ, Finset.sum_range_one]
    norm_num [catalan_zero, catalan_one]
  have hvB : (shallowCircuitWalkEnsemble 3 2 threeQubitMidPauli
      (brickworkPermSeq 3 1)).butterflyVelocity 1 = 587 / 1152 := by
    rw [PauliWalkEnsemble.butterflyVelocity_def, hexp, hbp]; norm_num
  refine ⟨hsupp, hwt, hexp, hvB, ?_⟩
  rw [hwt]; norm_num [hvB]

end Papers.arxiv_2402_17911
