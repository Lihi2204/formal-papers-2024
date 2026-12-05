module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chengkai Zhu, Yu-Ao Chen, Zhiping Liu, Zhan
   Yu, Zanqiu Shen, Xin Wang, "Amortized Stabilizer Rényi Entropy of Quantum Dynamics",
   arXiv:2409.06659, https://arxiv.org/abs/2409.06659. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2409_06659.PauliReduction

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Stabilizer State Characterization, Bipartite Factorization, and Choi-Clifford Equivalence

Core structural theorems for multi-qubit pure stabilizer states needed in `arXiv:2409.06659`:
Pauli-count characterization, finiteness of stabilizer projectors, bipartite stabilizer
factorization (Fattal et al. 2004), and the Choi-state characterization of Clifford unitaries.

## Main results

* `Papers.arxiv_2409_06659.isStabilizerState_iff_card_pauli`
* `Papers.arxiv_2409_06659.pauliExpect_mem_of_isStabilizerState`
* `Papers.arxiv_2409_06659.finite_stabilizerProjectors`
* `Papers.arxiv_2409_06659.bipartite_stabilizer_factor`
* `Papers.arxiv_2409_06659.isStabilizerState_maxEntangledState`
* `Papers.arxiv_2409_06659.isStabilizerState_choi_iff_clifford`
-/

public section

namespace Papers.arxiv_2409_06659

open Matrix Finset Cslib.Quantum Cslib.BitString
open scoped Kronecker BigOperators ComplexConjugate ComplexOrder

private theorem bool_zero_eq'' : (0 : Bool) = false := rfl
private theorem bool_add_eq'' (a b : Bool) : a + b = (a ^^ b) := rfl
private theorem bool_mul_eq'' (a b : Bool) : a * b = (a && b) := rfl

/-! ### Pauli-count characterization of stabilizer states -/

/-- The number of Pauli strings `P_{a, b}` with `|⟨ψ| P_{a, b} |ψ⟩| = 1`. -/
noncomputable def pauliStabCard {n : ℕ} (ψ : PureState n) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) =>
    |pauliExpect ψ p.1 p.2| = 1).card

theorem pauliStabCard_eq_card {n : ℕ} (ψ : PureState n)
    [DecidablePred fun p : (Fin n → Bool) × (Fin n → Bool) => |pauliExpect ψ p.1 p.2| = 1] :
    pauliStabCard ψ = (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) =>
      |pauliExpect ψ p.1 p.2| = 1).card := by
  classical
  simp only [pauliStabCard]
  congr 1
  ext p
  simp

theorem pauliStabCard_actGate_clifford {n : ℕ} {C : Gate n} (hC : C ∈ CliffordGroup n)
    (ψ : PureState n) :
    pauliStabCard (actGate C ψ) = pauliStabCard ψ := by
  classical
  simp only [pauliStabCard]
  refine Finset.card_bij (fun p _ => cliffordPauliEquiv (inv_mem hC) p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    rwa [← pauliExpect_actGate_clifford hC ψ p.1 p.2]
  · intro p _ q _ hpq
    exact (cliffordPauliEquiv (inv_mem hC)).injective hpq
  · intro q hq
    refine ⟨(cliffordPauliEquiv (inv_mem hC)).symm q, ?_, Equiv.apply_symm_apply _ q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    rw [pauliExpect_actGate_clifford hC ψ, Equiv.apply_symm_apply]
    exact hq

theorem pauliStabCard_smulPhase {n : ℕ} (c : ℂ) (hc : ‖c‖ = 1) (ψ : PureState n) :
    pauliStabCard (smulPhase c hc ψ) = pauliStabCard ψ := by
  classical
  simp only [pauliStabCard, pauliExpect_smulPhase]

theorem pauliStabCard_zeroState (n : ℕ) : pauliStabCard (zeroState n) = 2 ^ n := by
  classical
  have hexp : ∀ a b : Fin n → Bool,
      pauliExpect (zeroState n) a b = if a = 0 then 1 else 0 := by
    intro a b
    rw [pauliExpect_eq_re_trace, zeroState_vec, trace_pureState_mul_eq_inner]
    have hmul : (hermPauli a b *ᵥ (ket (fun _ : Fin n => false)).ofLp) (fun _ => false) =
        if a = 0 then 1 else 0 := by
      rw [mulVec, dotProduct, Finset.sum_eq_single (fun _ => false) (fun z _ hz => by
        rw [ket_apply, ite_eq_right hz, mul_zero]) (by simp)]
      rw [ket_apply, ite_eq_left rfl, mul_one, hermPauli_apply]
      have hiff : ((fun _ : Fin n => false) = (fun _ => false) + a) ↔ a = 0 := by
        constructor
        · intro h; funext i; have := congrFun h i
          simpa [bool_add_eq'', bool_zero_eq''] using this.symm
        · intro ha; rw [ha, add_zero]
      rw [if_congr hiff rfl rfl]
      by_cases ha : a = 0
      · subst ha
        have hdot : b ⬝ᵥ (fun _ : Fin n => false) = false := by
          simp [dotProduct, bool_mul_eq'']
        rw [ite_eq_left rfl, ite_eq_left rfl, bitOverlapCount_zero_left, pow_zero, one_mul, hdot,
          signVal_false, Complex.ofReal_one]
      · rw [ite_eq_right ha, ite_eq_right ha]
    rw [dotProduct, Finset.sum_eq_single (fun _ => false) (fun z _ hz => by
      simp [ket_apply, hz]) (by simp)]
    simp only [Pi.star_apply, ket_apply, ↓reduceIte, star_one, one_mul, hmul]
    split_ifs <;> simp
  simp only [pauliStabCard, hexp]
  have hfilt : (Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) =>
      |(if p.1 = 0 then (1 : ℝ) else 0)| = 1) =
      Finset.univ.image (fun b : Fin n → Bool => ((0 : Fin n → Bool), b)) := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.mk.injEq]
    by_cases ha : a = 0
    · subst ha; simp
    · simp [ha, Ne.symm ha]
  rw [hfilt, Finset.card_image_of_injective _ (fun _ _ h => (Prod.mk.inj h).2), Finset.card_univ]
  simp

theorem pauliStabCard_tensorState {n m : ℕ} (ψ : PureState n) (φ : PureState m) :
    pauliStabCard (tensorState ψ φ) = pauliStabCard ψ * pauliStabCard φ := by
  classical
  simp only [pauliStabCard]
  let e : ((Fin (n + m) → Bool) × (Fin (n + m) → Bool)) ≃
      (((Fin n → Bool) × (Fin n → Bool)) × ((Fin m → Bool) × (Fin m → Bool))) :=
    { toFun := fun p => ((fstBits p.1, fstBits p.2), (sndBits p.1, sndBits p.2))
      invFun := fun q => (Fin.append q.1.1 q.2.1, Fin.append q.1.2 q.2.2)
      left_inv := fun p => Prod.ext (append_fstBits_sndBits _) (append_fstBits_sndBits _)
      right_inv := fun q => Prod.ext (Prod.ext (fstBits_append _ _) (fstBits_append _ _))
        (Prod.ext (sndBits_append _ _) (sndBits_append _ _)) }
  rw [← Finset.card_product]
  refine Finset.card_bij (fun p _ => e p) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hexp : pauliExpect (tensorState ψ φ) p.1 p.2 =
        pauliExpect ψ (fstBits p.1) (fstBits p.2) * pauliExpect φ (sndBits p.1) (sndBits p.2) := by
      conv_lhs => rw [← append_fstBits_sndBits p.1, ← append_fstBits_sndBits p.2]
      exact pauliExpect_tensorState ψ φ _ _ _ _
    rw [hexp, abs_mul] at hp
    have h1 := abs_pauliExpect_le_one ψ (fstBits p.1) (fstBits p.2)
    have h2 := abs_pauliExpect_le_one φ (sndBits p.1) (sndBits p.2)
    have h1nn := abs_nonneg (pauliExpect ψ (fstBits p.1) (fstBits p.2))
    have h2nn := abs_nonneg (pauliExpect φ (sndBits p.1) (sndBits p.2))
    have heq1 : |pauliExpect ψ (fstBits p.1) (fstBits p.2)| = 1 := by nlinarith
    have heq2 : |pauliExpect φ (sndBits p.1) (sndBits p.2)| = 1 := by nlinarith
    simp [e, heq1, heq2]
  · intro p _ q _ hpq; exact e.injective hpq
  · intro q hq
    refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, e, Equiv.coe_fn_symm_mk]
    rw [pauliExpect_tensorState, abs_mul, hq.1, hq.2, mul_one]

/-- **Pauli-count characterization of stabilizer states**: an `n`-qubit pure state `|ψ⟩` is a
stabilizer state iff exactly `2^n` Hermitian Pauli strings satisfy `|⟨ψ| P |ψ⟩| = 1`. -/
theorem isStabilizerState_iff_card_pauli {n : ℕ} (ψ : PureState n) :
    IsStabilizerState ψ ↔ pauliStabCard ψ = 2 ^ n := by
  constructor
  · intro hψ
    rcases (isStabilizerState_iff ψ).mp hψ with ⟨C, hC, c, hc, hvec⟩
    have heq : ψ = smulPhase c hc (actGate C (zeroState n)) := by
      ext y
      simp only [smulPhase_vec, actGate_vec, zeroState_vec]
      exact congrArg (fun v : Qubits n => v.ofLp y) hvec
    rw [heq, pauliStabCard_smulPhase, pauliStabCard_actGate_clifford hC, pauliStabCard_zeroState]
  · induction n with
    | zero =>
      intro _
      rw [isStabilizerState_iff]
      refine ⟨1, one_mem _, ψ.vec.ofLp (fun _ => false), ?_, ?_⟩
      · have hsq := EuclideanSpace.norm_sq_eq ψ.vec
        rw [ψ.norm_eq_one, one_pow, Finset.sum_eq_single_of_mem (fun _ => false) (Finset.mem_univ _)
          fun x _ hx => (hx (funext fun i => i.elim0)).elim] at hsq
        have hnn : 0 ≤ ‖ψ.vec.ofLp (fun _ => false)‖ := norm_nonneg _
        nlinarith
      · ext x
        have hx : x = (fun _ => false) := funext fun i => i.elim0
        subst hx
        simp [ket_apply]
    | succ m ih =>
      intro hcard
      -- Since `2 ^ (m + 1) ≥ 2 > 1`, there is a non-identity Pauli with `|⟨ψ| P |ψ⟩| = 1`.
      classical
      let S := Finset.univ.filter fun p : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool) =>
        |pauliExpect ψ p.1 p.2| = 1
      have hScard : S.card = 2 ^ (m + 1) := hcard
      have hgt1 : 1 < S.card := by
        rw [hScard]; exact Nat.one_lt_pow (Nat.succ_ne_zero m) (by norm_num)
      obtain ⟨p, hpS, hpne⟩ : ∃ p ∈ S, p ≠ (0, 0) := by
        by_contra hall; push Not at hall
        have hsub : S ⊆ {(0, 0)} := fun q hq => Finset.mem_singleton.mpr (hall q hq)
        have := Finset.card_le_card hsub
        simp at this; omega
      have hpabs : |pauliExpect ψ p.1 p.2| = 1 := (Finset.mem_filter.mp hpS).2
      rcases (abs_pauliExpect_eq_one_iff ψ p.1 p.2).mp hpabs with ⟨s, hs⟩
      have hne : p.1 ≠ 0 ∨ p.2 ≠ 0 := by
        by_contra h; push Not at h; exact hpne (Prod.ext h.1 h.2)
      rcases exists_clifford_conj_eq_pauliZ_last s p.1 p.2 hne with ⟨C, hC, hconj⟩
      let ψ₁ : PureState (m + 1) := actGate C ψ
      have hZ : hermPauli 0 (Pi.single (Fin.last m) true) *ᵥ ψ₁.vec.ofLp = ψ₁.vec.ofLp := by
        rw [← hconj]
        simp only [ψ₁, actGate_vec, unitaryEquiv_apply]
        have hU : C.1ᴴ * C.1 = 1 := by
          simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp C.2
        rw [mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, hU,
          Matrix.mul_one, ← mulVec_mulVec, hs]
      rcases eq_tensorState_zero_of_stabilized_pauliZ_last ψ₁ hZ with ⟨φ, hφ⟩
      have hcardφ : pauliStabCard φ = 2 ^ m := by
        have h1 : pauliStabCard ψ₁ = pauliStabCard ψ := pauliStabCard_actGate_clifford hC ψ
        rw [hφ, pauliStabCard_tensorState, pauliStabCard_zeroState, hcard] at h1
        have h2 : 2 ^ (m + 1) = 2 ^ m * 2 := by ring
        omega
      have hφstab : IsStabilizerState φ := ih φ hcardφ
      have hψ₁stab : IsStabilizerState ψ₁ := by
        rw [hφ]; exact isStabilizerState_tensorState hφstab (isStabilizerState_zeroState 1)
      exact (isStabilizerState_actGate_clifford_iff hC ψ).mp hψ₁stab

/-- For a stabilizer state, every Pauli expectation is in `{-1, 0, 1}`. -/
theorem pauliExpect_mem_of_isStabilizerState {n : ℕ} {ψ : PureState n}
    (hψ : IsStabilizerState ψ) (a b : Fin n → Bool) :
    pauliExpect ψ a b = -1 ∨ pauliExpect ψ a b = 0 ∨ pauliExpect ψ a b = 1 := by
  classical
  let S := Finset.univ.filter fun p : (Fin n → Bool) × (Fin n → Bool) =>
    |pauliExpect ψ p.1 p.2| = 1
  have hS : S.card = 2 ^ n := (isStabilizerState_iff_card_pauli ψ).mp hψ
  have hsum : ∑ p : (Fin n → Bool) × (Fin n → Bool), (pauliExpect ψ p.1 p.2) ^ 2 = (2 ^ n : ℝ) := by
    rw [Fintype.sum_prod_type]; exact sum_sq_pauliExpect ψ
  have hsplit := Finset.sum_add_sum_compl S (fun p : (Fin n → Bool) × (Fin n → Bool) =>
    (pauliExpect ψ p.1 p.2) ^ 2)
  have hSon : ∑ p ∈ S, (pauliExpect ψ p.1 p.2) ^ 2 = (2 ^ n : ℝ) := by
    calc ∑ p ∈ S, (pauliExpect ψ p.1 p.2) ^ 2
        = ∑ _p ∈ S, (1 : ℝ) := Finset.sum_congr rfl fun p hp => by
            have h1 := (Finset.mem_filter.mp hp).2
            rw [← sq_abs, h1, one_pow]
      _ = (S.card : ℝ) := by simp
      _ = (2 ^ n : ℝ) := by exact_mod_cast hS
  rw [hsum, hSon] at hsplit
  have hcompl0 : ∑ p ∈ Sᶜ, (pauliExpect ψ p.1 p.2) ^ 2 = 0 := by linarith
  by_cases hmem : (a, b) ∈ S
  · have h1 := (Finset.mem_filter.mp hmem).2
    rcases eq_or_eq_neg_of_abs_eq h1 with hp | hn
    · exact Or.inr (Or.inr hp)
    · exact Or.inl hn
  · have hsq0 : (pauliExpect ψ a b) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun p _ => sq_nonneg _).mp hcompl0 (a, b)
        (Finset.mem_compl.mpr hmem)
    exact Or.inr (Or.inl (sq_eq_zero_iff.mp hsq0))

/-- The set of pure stabilizer state projectors `{|ψ⟩⟨ψ| : |ψ⟩ ∈ Stab_n}` is finite. -/
theorem finite_stabilizerProjectors (n : ℕ) :
    ({ ρ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ |
        ∃ ψ : PureState n, IsStabilizerState ψ ∧ ρ = pureState ψ.vec }).Finite := by
  let F : ((Fin n → Bool) × (Fin n → Bool) → Fin 3) →
      Matrix (Fin n → Bool) (Fin n → Bool) ℂ := fun f =>
    ((2 ^ n : ℂ)⁻¹) • ∑ a : Fin n → Bool, ∑ b : Fin n → Bool,
      ((if f (a, b) = 0 then (-1 : ℂ) else if f (a, b) = 1 then 0 else 1) • hermPauli a b)
  refine (Set.finite_range F).subset ?_
  rintro ρ ⟨ψ, hψ, rfl⟩
  classical
  refine ⟨fun p => if pauliExpect ψ p.1 p.2 = -1 then 0 else if pauliExpect ψ p.1 p.2 =
    0 then 1 else 2, ?_⟩
  simp only [F]
  conv_rhs => rw [matrix_eq_pauli_expansion (pureState ψ.vec)]
  congr 1
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [trace_pureState_mul_hermPauli_eq_ofReal]
  rcases pauliExpect_mem_of_isStabilizerState hψ a b with h | h | h
  · simp [h]
  · simp [h]
  · rw [h]; norm_num

/-! ### Bipartite stabilizer factorization (Fattal et al. 2004 / Lemma `lem:equal_dim`) -/

/-- **Bipartite stabilizer factorization** (Fattal et al. 2004): for any `n, t : ℕ` and any pure
stabilizer state `|φ⟩_{AB} ∈ Stab_{n + (n + t)}`, there exist a local Clifford unitary
`V_B ∈ CliffordGroup (n + t)` and a `2n`-qubit stabilizer state `|ψ⟩_{AB'} ∈ Stab_{n + n}` such
that `(I_{2^n} ⊗ V_B) |φ⟩_{AB} = |ψ⟩_{AB'} ⊗ |0^t⟩` (up to associativity reindexing). -/
theorem bipartite_stabilizer_factor (n : ℕ) : ∀ (t : ℕ) (φ : PureState (n + (n + t))),
    IsStabilizerState φ →
    ∃ V ∈ CliffordGroup (n + t), ∃ ψ : PureState (n + n), IsStabilizerState ψ ∧
      actGate (tensorGate (1 : Gate n) V) φ =
        castState (Nat.add_assoc n n t) (tensorState ψ (zeroState t)) := by
  intro t
  induction t with
  | zero =>
    intro φ hφ
    refine ⟨1, one_mem _, φ, hφ, ?_⟩
    rw [tensorGate_one, actGate_one]
    ext x
    simp only [castState_apply, tensorState_vec, tensorVec_apply, zeroState_vec, ket_apply]
    have hsnd : sndBits (x ∘ Fin.cast (Nat.add_assoc n n 0)) = fun _ => false :=
      funext fun i => i.elim0
    rw [ite_eq_left hsnd, mul_one]
    exact congrArg φ.vec.ofLp (funext fun i => rfl)
  | succ t ih =>
    intro φ hφ
    classical
    let S := Finset.univ.filter fun p : (Fin (n + (n + (t + 1))) → Bool) ×
        (Fin (n + (n + (t + 1))) → Bool) => |pauliExpect φ p.1 p.2| = 1
    have hScard : S.card = 2 ^ (n + (n + (t + 1))) :=
      (isStabilizerState_iff_card_pauli φ).mp hφ
    let projA : (Fin (n + (n + (t + 1))) → Bool) × (Fin (n + (n + (t + 1))) → Bool) →
        (Fin n → Bool) × (Fin n → Bool) := fun p => (fstBits p.1, fstBits p.2)
    have hcard_lt : (Finset.univ : Finset ((Fin n → Bool) × (Fin n → Bool))).card < S.card := by
      rw [hScard, Finset.card_univ, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← pow_add]
      exact Nat.pow_lt_pow_right (by norm_num) (by omega)
    obtain ⟨p, hpS, q, hqS, hpq_ne, hpq_eq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to (f := projA) hcard_lt
        (fun _ _ => Finset.mem_univ _)
    rcases (abs_pauliExpect_eq_one_iff φ p.1 p.2).mp (Finset.mem_filter.mp hpS).2 with ⟨sp, hsp⟩
    rcases (abs_pauliExpect_eq_one_iff φ q.1 q.2).mp (Finset.mem_filter.mp hqS).2 with ⟨sq, hsq⟩
    -- The two stabilizing Paulis must commute (as `φ ≠ 0`), so their product stabilizes `φ`!
    have hcomm : Commute (hermPauli p.1 p.2) (hermPauli q.1 q.2) := by
      rw [hermPauli_commute_iff]
      by_contra hne
      have htrue : p.1 ⬝ᵥ q.2 + p.2 ⬝ᵥ q.1 = true := by
        cases h : p.1 ⬝ᵥ q.2 + p.2 ⬝ᵥ q.1 <;> simp_all
      have h1 : (hermPauli p.1 p.2 * hermPauli q.1 q.2) *ᵥ φ.vec.ofLp =
          ((signVal sp : ℂ) * (signVal sq : ℂ)) • φ.vec.ofLp := by
        have hp' : hermPauli p.1 p.2 *ᵥ φ.vec.ofLp = (signVal sp : ℂ) • φ.vec.ofLp := by
          have := congrArg ((signVal sp : ℂ) • ·) hsp
          simp only [Matrix.smul_mulVec, smul_smul] at this
          have hs2 : (signVal sp : ℂ) * (signVal sp : ℂ) = 1 := by
            exact_mod_cast signVal_mul_self sp
          rwa [hs2, one_smul] at this
        have hq' : hermPauli q.1 q.2 *ᵥ φ.vec.ofLp = (signVal sq : ℂ) • φ.vec.ofLp := by
          have := congrArg ((signVal sq : ℂ) • ·) hsq
          simp only [Matrix.smul_mulVec, smul_smul] at this
          have hs2 : (signVal sq : ℂ) * (signVal sq : ℂ) = 1 := by
            exact_mod_cast signVal_mul_self sq
          rwa [hs2, one_smul] at this
        rw [← mulVec_mulVec, hq', Matrix.mulVec_smul, hp', smul_smul, mul_comm]
      have h2 : (hermPauli q.1 q.2 * hermPauli p.1 p.2) *ᵥ φ.vec.ofLp =
          ((signVal sp : ℂ) * (signVal sq : ℂ)) • φ.vec.ofLp := by
        have hp' : hermPauli p.1 p.2 *ᵥ φ.vec.ofLp = (signVal sp : ℂ) • φ.vec.ofLp := by
          have := congrArg ((signVal sp : ℂ) • ·) hsp
          simp only [Matrix.smul_mulVec, smul_smul] at this
          have hs2 : (signVal sp : ℂ) * (signVal sp : ℂ) = 1 := by
            exact_mod_cast signVal_mul_self sp
          rwa [hs2, one_smul] at this
        have hq' : hermPauli q.1 q.2 *ᵥ φ.vec.ofLp = (signVal sq : ℂ) • φ.vec.ofLp := by
          have := congrArg ((signVal sq : ℂ) • ·) hsq
          simp only [Matrix.smul_mulVec, smul_smul] at this
          have hs2 : (signVal sq : ℂ) * (signVal sq : ℂ) = 1 := by
            exact_mod_cast signVal_mul_self sq
          rwa [hs2, one_smul] at this
        rw [← mulVec_mulVec, hp', Matrix.mulVec_smul, hq', smul_smul, mul_comm]
      rw [hermPauli_comm, htrue, signVal_true, Complex.ofReal_neg, Complex.ofReal_one,
        neg_smul, one_smul, Matrix.neg_mulVec, h2] at h1
      have hφ0 : φ.vec.ofLp = 0 := by
        have hsum : ((2 : ℂ) * ((signVal sp : ℂ) * (signVal sq : ℂ))) • φ.vec.ofLp = 0 := by
          have := congrArg (· + ((signVal sp : ℂ) * (signVal sq : ℂ)) • φ.vec.ofLp) h1
          simp only [neg_add_cancel] at this
          rw [← add_smul] at this
          convert this.symm using 2; ring
        have hnz : (2 : ℂ) * ((signVal sp : ℂ) * (signVal sq : ℂ)) ≠ 0 := by
          refine mul_ne_zero (by norm_num) (mul_ne_zero ?_ ?_)
          · cases sp <;> norm_num
          · cases sq <;> norm_num
        exact (smul_eq_zero.mp hsum).resolve_left hnz
      have hnorm0 : ‖φ.vec‖ = 0 := by
        rw [← WithLp.toLp_ofLp 2 φ.vec, hφ0]; simp
      linarith [φ.norm_eq_one]
    -- Therefore `hermPauli (p.1 + q.1) (p.2 + q.2)` stabilizes `φ` up to a `±1` sign!
    have hprod_stab : ∃ sB : Bool,
        ((signVal sB : ℂ) • hermPauli (p.1 + q.1) (p.2 + q.2)) *ᵥ φ.vec.ofLp = φ.vec.ofLp := by
      rw [← abs_pauliExpect_eq_one_iff]
      have hp' : hermPauli p.1 p.2 *ᵥ φ.vec.ofLp = (signVal sp : ℂ) • φ.vec.ofLp := by
        have := congrArg ((signVal sp : ℂ) • ·) hsp
        simp only [Matrix.smul_mulVec, smul_smul] at this
        have hs2 : (signVal sp : ℂ) * (signVal sp : ℂ) = 1 := by exact_mod_cast signVal_mul_self sp
        rwa [hs2, one_smul] at this
      have hq' : hermPauli q.1 q.2 *ᵥ φ.vec.ofLp = (signVal sq : ℂ) • φ.vec.ofLp := by
        have := congrArg ((signVal sq : ℂ) • ·) hsq
        simp only [Matrix.smul_mulVec, smul_smul] at this
        have hs2 : (signVal sq : ℂ) * (signVal sq : ℂ) = 1 := by exact_mod_cast signVal_mul_self sq
        rwa [hs2, one_smul] at this
      have hmulv : (pauliMulPhase p.1 p.2 q.1 q.2 • hermPauli (p.1 + q.1) (p.2 +
        q.2)) *ᵥ φ.vec.ofLp =
          ((signVal sp : ℂ) * (signVal sq : ℂ)) • φ.vec.ofLp := by
        rw [← hermPauli_mul, ← mulVec_mulVec, hq', Matrix.mulVec_smul, hp', smul_smul, mul_comm]
      rw [← norm_trace_pureState_mul_hermPauli, trace_pureState_mul_eq_inner]
      have hmulv' : hermPauli (p.1 + q.1) (p.2 + q.2) *ᵥ φ.vec.ofLp =
          ((pauliMulPhase p.1 p.2 q.1 q.2)⁻¹ *
            ((signVal sp : ℂ) * (signVal sq : ℂ))) • φ.vec.ofLp := by
        have hnz : pauliMulPhase p.1 p.2 q.1 q.2 ≠ 0 := by
          intro h0; have := norm_pauliMulPhase p.1 p.2 q.1 q.2; simp [h0] at this
        have := congrArg ((pauliMulPhase p.1 p.2 q.1 q.2)⁻¹ • ·) hmulv
        simpa [Matrix.smul_mulVec, smul_smul, inv_mul_cancel₀ hnz] using this
      rw [hmulv', dotProduct_smul, smul_eq_mul, norm_mul, norm_mul, norm_inv,
        norm_pauliMulPhase, inv_one, one_mul, norm_mul, Complex.norm_real, Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_signVal, abs_signVal, mul_one, one_mul]
      have hself : star φ.vec.ofLp ⬝ᵥ φ.vec.ofLp = 1 := by
        have htr := trace_pureState φ.vec
        rw [φ.norm_eq_one, one_pow] at htr
        have := trace_pureState_mul_eq_inner φ.vec 1
        simpa [Matrix.mul_one, htr] using this.symm
      rw [hself, norm_one]
    rcases hprod_stab with ⟨sB, hsB⟩
    -- Notice `p.1 + q.1` and `p.2 + q.2` vanish on register `A` and are non-identity on register
    -- `B`!
    let aB : Fin (n + (t + 1)) → Bool := sndBits (p.1 + q.1)
    let bB : Fin (n + (t + 1)) → Bool := sndBits (p.2 + q.2)
    have hfstA : fstBits (p.1 + q.1) = 0 := by
      funext i
      have h1 : fstBits p.1 i = fstBits q.1 i := congrFun (Prod.mk.inj hpq_eq).1 i
      simp only [fstBits_apply, Pi.add_apply, bool_add_eq'']
      simpa [fstBits_apply, bool_zero_eq''] using congrArg (· ^^ fstBits q.1 i) h1
    have hfstB : fstBits (p.2 + q.2) = 0 := by
      funext i
      have h2 : fstBits p.2 i = fstBits q.2 i := congrFun (Prod.mk.inj hpq_eq).2 i
      simp only [fstBits_apply, Pi.add_apply, bool_add_eq'']
      simpa [fstBits_apply, bool_zero_eq''] using congrArg (· ^^ fstBits q.2 i) h2
    have hBne : aB ≠ 0 ∨ bB ≠ 0 := by
      by_contra h; push Not at h
      apply hpq_ne
      have haB : sndBits (p.1 + q.1) = 0 := h.1
      have hbB : sndBits (p.2 + q.2) = 0 := h.2
      have h1 : p.1 + q.1 = 0 := by
        rw [← append_fstBits_sndBits (p.1 + q.1), hfstA, haB]
        funext k; refine Fin.addCases (fun _ => by simp [bool_zero_eq''])
          (fun _ => by simp [bool_zero_eq'']) k
      have h2 : p.2 + q.2 = 0 := by
        rw [← append_fstBits_sndBits (p.2 + q.2), hfstB, hbB]
        funext k; refine Fin.addCases (fun _ => by simp [bool_zero_eq''])
          (fun _ => by simp [bool_zero_eq'']) k
      exact Prod.ext (by simpa using congrArg (· + q.1) h1) (by simpa using congrArg (· + q.2) h2)
    -- Conjugate `(signVal sB) • hermPauli aB bB` on register `B` to `Z_{last}`!
    have hnt : n + (t + 1) = (n + t) + 1 := (Nat.add_assoc n t 1).symm
    let aB' : Fin ((n + t) + 1) → Bool := aB ∘ Fin.cast hnt.symm
    let bB' : Fin ((n + t) + 1) → Bool := bB ∘ Fin.cast hnt.symm
    have hBne' : aB' ≠ 0 ∨ bB' ≠ 0 := by
      rcases hBne with ha | hb
      · left; intro h0; apply ha; funext i
        have := congrFun h0 (Fin.cast hnt i); simpa [aB'] using this
      · right; intro h0; apply hb; funext i
        have := congrFun h0 (Fin.cast hnt i); simpa [bB'] using this
    rcases exists_clifford_conj_eq_pauliZ_last sB aB' bB' hBne' with ⟨CB', hCB', hconjB'⟩
    let CB : Gate (n + (t + 1)) := castGate hnt.symm CB'
    have hCB : CB ∈ CliffordGroup (n + (t + 1)) := castGate_mem_cliffordGroup hnt.symm hCB'
    -- Apply `I_n ⊗ CB` to `φ`, then peel off the last `|0⟩` qubit!
    let φ₁ : PureState (n + (n + (t + 1))) := actGate (tensorGate (1 : Gate n) CB) φ
    have hφ₁stab : IsStabilizerState φ₁ :=
      isStabilizerState_actGate_clifford (tensorGate_mem_cliffordGroup (one_mem _) hCB) hφ
    let htot : n + (n + (t + 1)) = (n + (n + t)) + 1 := by omega
    let φ₁' : PureState ((n + (n + t)) + 1) := castState htot φ₁
    have hZlast : hermPauli 0 (Pi.single (Fin.last (n + (n + t))) true) *ᵥ φ₁'.vec.ofLp =
        φ₁'.vec.ofLp := by
      -- Prove directly from `hsB` and `hconjB'`!
      have hPeq : (signVal sB : ℂ) • hermPauli (p.1 + q.1) (p.2 + q.2) =
          tensorMat (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
            ((signVal sB : ℂ) • hermPauli aB bB) := by
        rw [← append_fstBits_sndBits (p.1 + q.1), ← append_fstBits_sndBits (p.2 + q.2),
          hfstA, hfstB, hermPauli_append, hermPauli_zero_zero, tensorMat_smul_right]
      have hCB_conj : CB.1 * ((signVal sB : ℂ) • hermPauli aB bB) * CB.1ᴴ =
          hermPauli 0 (Pi.single (Fin.cast hnt.symm (Fin.last (n + t))) true) := by
        have hheq : hermPauli aB bB = castMat hnt.symm (hermPauli aB' bB') := by
          ext y x; simp only [castMat_apply, hermPauli_apply, aB', bB']
          have hcnt : bitOverlapCount aB bB = bitOverlapCount (aB ∘ Fin.cast hnt.symm)
              (bB ∘ Fin.cast hnt.symm) := by
            rw [bitOverlapCount_eq_card, bitOverlapCount_eq_card]
            exact Finset.card_bij (fun i _ => Fin.cast hnt i)
              (fun i hi => by simpa [Finset.mem_filter] using hi)
              (fun i _ j _ hij => Fin.ext (by simpa using congrArg Fin.val hij))
              (fun j hj => ⟨Fin.cast hnt.symm j, by simpa [Finset.mem_filter] using hj, by simp⟩)
          have hiff : (x = y + aB) ↔
              (x ∘ Fin.cast hnt.symm = y ∘ Fin.cast hnt.symm + aB ∘ Fin.cast hnt.symm) := by
            constructor
            · intro h; funext k; simpa using congrFun h (Fin.cast hnt.symm k)
            · intro h; funext k; simpa using congrFun h (Fin.cast hnt k)
          have hdot : bB ⬝ᵥ x = (bB ∘ Fin.cast hnt.symm) ⬝ᵥ (x ∘ Fin.cast hnt.symm) := by
            simp only [dotProduct]
            exact Fintype.sum_equiv (finCongr hnt) _ _ fun i => by simp
          rw [hcnt, if_congr hiff rfl rfl, hdot]
        have hres : CB.1 * ((signVal sB : ℂ) • hermPauli aB bB) * CB.1ᴴ =
            castMat hnt.symm (CB'.1 * ((signVal sB : ℂ) • hermPauli aB' bB') * CB'.1ᴴ) := by
          rw [show CB = castGate hnt.symm CB' from rfl, castGate_coe, hheq]
          have hsmul : (signVal sB : ℂ) • castMat hnt.symm (hermPauli aB' bB') =
              castMat hnt.symm ((signVal sB : ℂ) • hermPauli aB' bB') := by
            ext y x; simp [castMat_apply]
          have hct : (castMat hnt.symm CB'.1)ᴴ = castMat hnt.symm CB'.1ᴴ := by
            ext y x; simp [castMat_apply, conjTranspose_apply]
          let eFin : (Fin (n + (t + 1)) → Bool) ≃ (Fin ((n + t) + 1) → Bool) :=
            Equiv.arrowCongr (finCongr hnt) (Equiv.refl Bool)
          have hcm : ∀ A B : Matrix (Fin ((n + t) + 1) → Bool) (Fin ((n + t) + 1) → Bool) ℂ,
              castMat hnt.symm A * castMat hnt.symm B = castMat hnt.symm (A * B) := fun A B => by
            ext y x
            simp only [Matrix.mul_apply, castMat_apply]
            exact Fintype.sum_equiv eFin
              (fun z => A (y ∘ Fin.cast hnt.symm) (z ∘ Fin.cast hnt.symm) *
                B (z ∘ Fin.cast hnt.symm) (x ∘ Fin.cast hnt.symm))
              (fun z => A (y ∘ Fin.cast hnt.symm) z * B z (x ∘ Fin.cast hnt.symm))
              fun _ => rfl
          rw [hsmul, hct, hcm, hcm]
        rw [hres, hconjB']
        ext y x
        simp only [castMat_apply, hermPauli_apply, bitOverlapCount_zero_left, add_zero]
        have hiff : (x ∘ Fin.cast hnt.symm = y ∘ Fin.cast hnt.symm) ↔ x = y :=
          ⟨fun h => funext fun i => by simpa using congrFun h (Fin.cast hnt i), fun h => by rw [h]⟩
        have hdot : Pi.single (Fin.last (n + t)) true ⬝ᵥ (x ∘ Fin.cast hnt.symm) =
            Pi.single (Fin.cast hnt.symm (Fin.last (n + t))) true ⬝ᵥ x := by
          rw [pi_single_dotProduct, pi_single_dotProduct]; rfl
        rw [if_congr hiff rfl rfl, hdot]
      have htot_stab : hermPauli 0 (Fin.append (0 : Fin n → Bool)
          (Pi.single (Fin.cast hnt.symm (Fin.last (n + t))) true)) *ᵥ φ₁.vec.ofLp =
          φ₁.vec.ofLp := by
        have h0app : (0 : Fin (n + (n + (t + 1))) → Bool) =
            Fin.append (0 : Fin n → Bool) (0 : Fin (n + (t + 1)) → Bool) := by
          funext k; refine Fin.addCases (fun _ => by simp) (fun _ => by simp) k
        rw [h0app, hermPauli_append, hermPauli_zero_zero, ← hCB_conj]
        have hU : CB.1ᴴ * CB.1 = 1 := by
          simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp CB.2
        have hstep : tensorMat (1 : Matrix (Fin n → Bool) (Fin n → Bool) ℂ)
            (CB.1 * ((signVal sB : ℂ) • hermPauli aB bB) * CB.1ᴴ) *
            (tensorGate (1 : Gate n) CB).1 =
            (tensorGate (1 : Gate n) CB).1 * ((signVal sB : ℂ) • hermPauli (p.1 + q.1) (p.2 +
              q.2)) := by
          rw [hPeq, tensorGate_coe, OneMemClass.coe_one, tensorMat_mul, tensorMat_mul,
            Matrix.one_mul, Matrix.mul_assoc (CB.1 * _), hU, Matrix.mul_one]
        simp only [φ₁, actGate_vec, unitaryEquiv_apply]
        rw [mulVec_mulVec, hstep, ← mulVec_mulVec, hsB]
      -- Transport `htot_stab` along `castState htot`!
      ext x
      have hx := congrFun htot_stab (x ∘ Fin.cast htot)
      have hsing_eq : ∀ u : Fin ((n + (n + t)) + 1) → Bool,
          (hermPauli 0 (Pi.single (Fin.last (n + (n + t))) true) *ᵥ φ₁'.vec.ofLp) u =
            (hermPauli 0 (Fin.append (0 : Fin n → Bool)
              (Pi.single (Fin.cast hnt.symm (Fin.last (n + t))) true)) *ᵥ φ₁.vec.ofLp)
              (u ∘ Fin.cast htot) := by
        intro u
        rw [mulVec, dotProduct, mulVec, dotProduct]
        let eTot : (Fin ((n + (n + t)) + 1) → Bool) ≃ (Fin (n + (n + (t + 1))) → Bool) :=
          Equiv.arrowCongr (finCongr htot.symm) (Equiv.refl Bool)
        refine Fintype.sum_equiv eTot _ _ fun w => ?_
        have hw : φ₁'.vec.ofLp w = φ₁.vec.ofLp (eTot w) := castState_apply htot φ₁ w
        rw [hw]; congr 1
        simp only [hermPauli_apply, bitOverlapCount_zero_left, add_zero]
        have hiff : (w = u) ↔ eTot w = u ∘ Fin.cast htot :=
          ⟨fun h => by rw [h]; rfl, fun h => eTot.injective h⟩
        have hdot : Pi.single (Fin.last (n + (n + t))) true ⬝ᵥ w =
            Fin.append (0 : Fin n → Bool)
              (Pi.single (Fin.cast hnt.symm (Fin.last (n + t))) true) ⬝ᵥ eTot w := by
          simp only [dotProduct]
          refine Fintype.sum_equiv (finCongr htot.symm) _ _ fun i => ?_
          simp only [finCongr_apply]
          have hw' : w i = eTot w (Fin.cast htot.symm i) := rfl
          rw [hw']
          congr 1
          generalize hkeq : Fin.cast htot.symm i = k
          have hi : i = Fin.cast htot k := by rw [← hkeq]; exact Fin.ext (by simp)
          rw [hi]
          refine Fin.addCases (fun j => ?_) (fun j => ?_) k
          · simp only [Fin.append_left, Pi.zero_apply, bool_zero_eq'']
            have hne : Fin.cast htot (Fin.castAdd (n + (t + 1)) j) ≠
                Fin.last (n + (n + t)) := by
              intro h; have := congrArg Fin.val h; simp [Fin.last] at this; omega
            rw [Pi.single_eq_of_ne hne]; rfl
          · simp only [Fin.append_right]
            have heq_iff : (Fin.cast htot (Fin.natAdd n j) = Fin.last (n + (n + t))) ↔
                (j = Fin.cast hnt.symm (Fin.last (n + t))) := by
              simp only [Fin.ext_iff, Fin.val_cast, Fin.val_natAdd, Fin.val_last]; omega
            by_cases hj : j = Fin.cast hnt.symm (Fin.last (n + t))
            · rw [heq_iff.mpr hj, hj, Pi.single_eq_same, Pi.single_eq_same]
            · rw [Pi.single_eq_of_ne hj, Pi.single_eq_of_ne (mt heq_iff.mp hj)]
        rw [if_congr hiff rfl rfl, hdot]
      rw [hsing_eq x, hx]
      exact (castState_apply htot φ₁ x).symm
    rcases eq_tensorState_zero_of_stabilized_pauliZ_last φ₁' hZlast with ⟨φ₂, hφ₂⟩
    have hφ₂stab : IsStabilizerState φ₂ := by
      have hcard1 : pauliStabCard φ₁' = 2 ^ ((n + (n + t)) + 1) := by
        have hc : pauliStabCard φ₁ = 2 ^ (n + (n + (t + 1))) :=
          (isStabilizerState_iff_card_pauli φ₁).mp hφ₁stab
        -- `castState htot` preserves `pauliStabCard`
        have hcast_card : pauliStabCard φ₁' = pauliStabCard φ₁ := by
          have : ∀ {a b : ℕ} (h : a = b) (χ : PureState a),
              pauliStabCard (castState h χ) = pauliStabCard χ := by
            intro a b h χ; subst h
            have heq : castState rfl χ = χ := by ext x; exact castState_apply rfl χ x
            rw [heq]
          exact this htot φ₁
        rw [hcast_card, hc, htot]
      rw [hφ₂, pauliStabCard_tensorState, pauliStabCard_zeroState] at hcard1
      have h2 : 2 ^ ((n + (n + t)) + 1) = 2 ^ (n + (n + t)) * 2 := by ring
      rw [isStabilizerState_iff_card_pauli]; omega
    rcases ih φ₂ hφ₂stab with ⟨V', hV', ψ, hψ, hV'eq⟩
    let V : Gate (n + (t + 1)) := castGate hnt.symm (tensorGate V' (1 : Gate 1)) * CB
    have hV : V ∈ CliffordGroup (n + (t + 1)) :=
      mul_mem (castGate_mem_cliffordGroup hnt.symm (tensorGate_mem_cliffordGroup hV' (one_mem _)))
        hCB
    refine ⟨V, hV, ψ, hψ, ?_⟩
    -- Verify `(I_n ⊗ V) φ = castState _ (tensorState ψ (zeroState (t + 1)))` entrywise!
    have hfactor : tensorGate (1 : Gate n) V =
        tensorGate (1 : Gate n) (castGate hnt.symm (tensorGate V' (1 : Gate 1))) *
          tensorGate (1 : Gate n) CB := by
      rw [tensorGate_mul, mul_one]
    rw [hfactor, actGate_mul]
    change actGate (tensorGate (1 : Gate n) (castGate hnt.symm (tensorGate V' (1 : Gate 1)))) φ₁ = _
    -- Compare via `castState htot`!
    ext x
    have hstep_cast :
        (actGate (tensorGate (1 : Gate n)
          (castGate hnt.symm (tensorGate V' (1 : Gate 1)))) φ₁).vec.ofLp x =
        (actGate (tensorGate (tensorGate (1 : Gate n) V') (1 : Gate 1)) φ₁').vec.ofLp
          (x ∘ Fin.cast htot.symm) := by
      simp only [actGate_vec, unitaryEquiv_apply, mulVec, dotProduct]
      let eTot : (Fin (n + (n + (t + 1))) → Bool) ≃ (Fin ((n + (n + t)) + 1) → Bool) :=
        Equiv.arrowCongr (finCongr htot.symm) (Equiv.refl Bool)
      refine Fintype.sum_equiv eTot _ _ fun w => ?_
      have hw : φ₁.vec.ofLp w = φ₁'.vec.ofLp (eTot w) := by
        rw [show φ₁' = castState htot φ₁ from rfl, castState_apply]; rfl
      rw [hw]; congr 1
      simp only [tensorGate_coe, castGate_coe, castMat_apply, tensorMat_apply, OneMemClass.coe_one,
        Matrix.one_apply]
      have hf1 : fstBits (fstBits (x ∘ Fin.cast htot.symm)) = fstBits x := funext fun i => rfl
      have hf2 : fstBits (fstBits (eTot w)) = fstBits w := funext fun i => rfl
      have hm1 : sndBits (fstBits (x ∘ Fin.cast htot.symm)) =
          fstBits (sndBits x ∘ Fin.cast hnt.symm) := by
        funext i; simp only [sndBits_apply, fstBits_apply, Function.comp_apply]; congr 1
      have hm2 : sndBits (fstBits (eTot w)) = fstBits (sndBits w ∘ Fin.cast hnt.symm) := by
        funext i; simp only [sndBits_apply, fstBits_apply, Function.comp_apply, eTot,
          Equiv.arrowCongr_apply, Equiv.refl_apply, finCongr_symm, finCongr_apply]; congr 1
      have hl1 : sndBits (x ∘ Fin.cast htot.symm) = sndBits (sndBits x ∘ Fin.cast hnt.symm) := by
        funext i; simp only [sndBits_apply, Function.comp_apply]
        congr 1; exact Fin.ext (by simp)
      have hl2 : sndBits (eTot w) = sndBits (sndBits w ∘ Fin.cast hnt.symm) := by
        funext i; simp only [sndBits_apply, Function.comp_apply, eTot,
          Equiv.arrowCongr_apply, Equiv.refl_apply, finCongr_symm, finCongr_apply]
        congr 1; exact Fin.ext (by simp)
      rw [hf1, hf2, hm1, hm2, hl1, hl2]; ring
    rw [hstep_cast, hφ₂, actGate_tensor, actGate_one, hV'eq]
    simp only [tensorState_vec, tensorVec_apply, castState_apply, zeroState_vec, ket_apply]
    have hψ_arg : fstBits (fstBits (x ∘ Fin.cast htot.symm) ∘ Fin.cast (Nat.add_assoc n n t)) =
        fstBits (x ∘ Fin.cast (Nat.add_assoc n n (t + 1))) := by
      funext i; simp only [fstBits_apply, Function.comp_apply]; congr 1
    have hzero_iff :
        (sndBits (fstBits (x ∘ Fin.cast htot.symm) ∘ Fin.cast (Nat.add_assoc n n t)) =
            (fun _ => false) ∧
          sndBits (x ∘ Fin.cast htot.symm) = (fun _ => false)) ↔
        sndBits (x ∘ Fin.cast (Nat.add_assoc n n (t + 1))) = (fun _ => false) := by
      constructor
      · rintro ⟨h1, h2⟩; funext i
        by_cases hi : i.1 < t
        · have h1i := congrFun h1 ⟨i.1, hi⟩
          simp only [sndBits_apply, fstBits_apply, Function.comp_apply] at h1i ⊢
          convert h1i using 2; exact Fin.ext (by simp)
        · have hit : i.1 = t := by omega
          have h2i := congrFun h2 0
          simp only [sndBits_apply, Function.comp_apply] at h2i ⊢
          convert h2i using 2; exact Fin.ext (by simp; omega)
      · intro h; refine ⟨funext fun i => ?_, funext fun i => ?_⟩
        · have hi := congrFun h ⟨i.1, by omega⟩
          simp only [sndBits_apply, fstBits_apply, Function.comp_apply] at hi ⊢
          convert hi using 2; exact Fin.ext (by simp)
        · have hi := congrFun h ⟨t, by omega⟩
          simp only [sndBits_apply, Function.comp_apply] at hi ⊢
          convert hi using 2; exact Fin.ext (by rw [Fin.eq_zero i]; simp; omega)
    rw [hψ_arg]
    by_cases h1 : sndBits (fstBits (x ∘ Fin.cast htot.symm) ∘
        Fin.cast (Nat.add_assoc n n t)) = (fun _ => false) <;>
      by_cases h2 : sndBits (x ∘ Fin.cast htot.symm) = (fun _ => false)
    · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left (hzero_iff.mp ⟨h1, h2⟩)]; ring
    · rw [ite_eq_left h1, ite_eq_right h2, ite_eq_right (fun h => h2 (hzero_iff.mpr h).2)]; ring
    · rw [ite_eq_right h1, ite_eq_left h2, ite_eq_right (fun h => h1 (hzero_iff.mpr h).1)]; ring
    · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right (fun h => h1 (hzero_iff.mpr h).1)]; ring

/-! ### Maximally entangled state and Choi-state Clifford characterization -/

/-- The maximally entangled state `|Φ⁺⟩` on `n + n` qubits is a pure stabilizer state. -/
theorem isStabilizerState_maxEntangledState (n : ℕ) :
    IsStabilizerState (maxEntangledState n) := by
  rw [isStabilizerState_iff_card_pauli]
  classical
  have hchoi : maxEntangledState n = choiState (1 : Gate n) := by
    rw [choiState_eq_actGate, tensorGate_one, actGate_one]
  rw [hchoi]
  simp only [pauliStabCard]
  let e : ((Fin (n + n) → Bool) × (Fin (n + n) → Bool)) ≃
      (((Fin n → Bool) × (Fin n → Bool)) × ((Fin n → Bool) × (Fin n → Bool))) :=
    { toFun := fun p => ((fstBits p.1, fstBits p.2), (sndBits p.1, sndBits p.2))
      invFun := fun q => (Fin.append q.1.1 q.2.1, Fin.append q.1.2 q.2.2)
      left_inv := fun p => Prod.ext (append_fstBits_sndBits _) (append_fstBits_sndBits _)
      right_inv := fun q => Prod.ext (Prod.ext (fstBits_append _ _) (fstBits_append _ _))
        (Prod.ext (sndBits_append _ _) (sndBits_append _ _)) }
  have hexp : ∀ a b c d : Fin n → Bool,
      |pauliExpect (choiState (1 : Gate n)) (Fin.append a c) (Fin.append b d)| =
        if a = c ∧ b = d then 1 else 0 := by
    intro a b c d
    rw [← norm_trace_pureState_mul_hermPauli, pauliExpect_maxEntangled_tensor_mul]
    simp only [OneMemClass.coe_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      hermPauli_trace_mul]
    by_cases h : a = c ∧ b = d
    · rw [ite_eq_left h, ite_eq_left h, norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_signVal, one_mul, norm_pow, Complex.norm_ofNat, div_self (pow_ne_zero n (by norm_num))]
    · rw [ite_eq_right h, ite_eq_right h, mul_zero, zero_div, norm_zero]
  have hcard : (Finset.univ.filter fun p : (Fin (n + n) → Bool) × (Fin (n + n) → Bool) =>
      |pauliExpect (choiState (1 : Gate n)) p.1 p.2| = 1).card =
      Fintype.card ((Fin n → Bool) × (Fin n → Bool)) := by
    refine Finset.card_bij (fun p _ => (fstBits p.1, fstBits p.2)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p hp q hq hpq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      have hp' : fstBits p.1 = sndBits p.1 ∧ fstBits p.2 = sndBits p.2 := by
        have h := hexp (fstBits p.1) (fstBits p.2) (sndBits p.1) (sndBits p.2)
        rw [append_fstBits_sndBits, append_fstBits_sndBits, hp] at h
        by_contra hne; rw [ite_eq_right hne] at h; norm_num at h
      have hq' : fstBits q.1 = sndBits q.1 ∧ fstBits q.2 = sndBits q.2 := by
        have h := hexp (fstBits q.1) (fstBits q.2) (sndBits q.1) (sndBits q.2)
        rw [append_fstBits_sndBits, append_fstBits_sndBits, hq] at h
        by_contra hne; rw [ite_eq_right hne] at h; norm_num at h
      have h1 : fstBits p.1 = fstBits q.1 := (Prod.mk.inj hpq).1
      have h2 : fstBits p.2 = fstBits q.2 := (Prod.mk.inj hpq).2
      apply e.injective
      exact Prod.ext (Prod.ext h1 h2) (Prod.ext (hp'.1.symm.trans (h1.trans hq'.1))
        (hp'.2.symm.trans (h2.trans hq'.2)))
    · intro r _
      refine ⟨(Fin.append r.1 r.1, Fin.append r.2 r.2), ?_, Prod.ext (fstBits_append _ _)
        (fstBits_append _ _)⟩
      simp only [Finset.mem_filter, Finset.mem_univ, hexp, and_self, ite_true]
  rw [hcard, Fintype.card_prod, Fintype.card_pi, Fintype.card_bool]
  simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← pow_add]

/-- **Choi-state characterization of Clifford unitaries**: the Choi state
`|Φ_U⟩ = (U ⊗ I_{2^n})|Φ⁺⟩` is a pure stabilizer state iff `U ∈ CliffordGroup n`. -/
theorem isStabilizerState_choi_iff_clifford {n : ℕ} (U : Gate n) :
    IsStabilizerState (choiState U) ↔ U ∈ CliffordGroup n := by
  constructor
  · intro hstab
    rw [isStabilizerState_iff_card_pauli] at hstab
    classical
    let S := Finset.univ.filter fun p : (Fin (n + n) → Bool) × (Fin (n + n) → Bool) =>
      |pauliExpect (choiState U) p.1 p.2| = 1
    have hScard : S.card = 2 ^ (n + n) := hstab
    -- Helper: if `‖Tr(M P_{c, d})‖ = 2^n` for Hermitian unitary `M`, then `M = ± P_{c, d}`!
    have huniq_conj : ∀ (a b c d : Fin n → Bool),
        (Fin.append a c, Fin.append b d) ∈ S →
        ∃ s : Bool, U.1ᴴ * hermPauli a b * U.1 = (signVal s : ℂ) • hermPauli c d := by
      intro a b c d hmem
      let M : Matrix (Fin n → Bool) (Fin n → Bool) ℂ := U.1ᴴ * hermPauli a b * U.1
      have hM_herm : M.IsHermitian := by
        change (U.1ᴴ * hermPauli a b * U.1)ᴴ = U.1ᴴ * hermPauli a b * U.1
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          (hermPauli_isHermitian a b).eq, Matrix.mul_assoc]
      have hM_sq : Mᴴ * M = 1 := by
        rw [hM_herm.eq]
        have hU : U.1 * U.1ᴴ = 1 := by
          simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
        have hU' : U.1ᴴ * U.1 = 1 := by
          simpa [star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
        calc (U.1ᴴ * hermPauli a b * U.1) * (U.1ᴴ * hermPauli a b * U.1)
            = U.1ᴴ * hermPauli a b * (U.1 * U.1ᴴ) * hermPauli a b * U.1 := by
                simp only [Matrix.mul_assoc]
          _ = U.1ᴴ * (hermPauli a b * hermPauli a b) * U.1 := by
                rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
          _ = 1 := by rw [hermPauli_mul_self, Matrix.mul_one, hU']
      have hparseval : ∑ c' : Fin n → Bool, ∑ d' : Fin n → Bool,
          ‖(M * hermPauli c' d').trace‖ ^ 2 = ((2 ^ n : ℝ) ^ 2) := by
        rw [sum_norm_sq_trace_mul_hermPauli, hM_sq, Matrix.trace_one]
        simp only [Fintype.card_pi, Fintype.card_bool, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
        norm_cast; ring
      have hnorm_cd : ‖(M * hermPauli c d).trace‖ = (2 ^ n : ℝ) := by
        have habs : |pauliExpect (choiState U) (Fin.append a c) (Fin.append b d)| = 1 :=
          (Finset.mem_filter.mp hmem).2
        rw [← norm_trace_pureState_mul_hermPauli, pauliExpect_maxEntangled_tensor_mul,
          norm_div, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_signVal, one_mul,
          norm_pow, Complex.norm_ofNat, div_eq_one_iff_eq (pow_ne_zero n (by norm_num))] at habs
        exact habs
      have hother_zero : ∀ c' d' : Fin n → Bool, (c', d') ≠ (c, d) →
          (M * hermPauli c' d').trace = 0 := by
        intro c' d' hne
        have hsum_all : ∑ q : (Fin n → Bool) × (Fin n → Bool),
            ‖(M * hermPauli q.1 q.2).trace‖ ^ 2 = (2 ^ n : ℝ) ^ 2 := by
          rw [Fintype.sum_prod_type]; exact hparseval
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (c, d)), hnorm_cd] at hsum_all
        have herase0 : ∑ q ∈ Finset.univ.erase (c, d), ‖(M * hermPauli q.1 q.2).trace‖ ^ 2 = 0 := by
          linarith
        have hsq0 : ‖(M * hermPauli c' d').trace‖ ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp herase0 (c', d')
            (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
      have hexp := matrix_eq_pauli_expansion M
      have hsum_eq : ∑ c' : Fin n → Bool, ∑ d' : Fin n → Bool,
          (M * hermPauli c' d').trace • hermPauli c' d' =
          (M * hermPauli c d).trace • hermPauli c d := by
        rw [Finset.sum_eq_single c (fun c' _ hc' => Finset.sum_eq_zero fun d' _ => by
          rw [hother_zero c' d' (fun h => hc' (congrArg Prod.fst h)), zero_smul]) (by simp)]
        rw [Finset.sum_eq_single d (fun d' _ hd' => by
          rw [hother_zero c d' (fun h => hd' (congrArg Prod.snd h)), zero_smul]) (by simp)]
      rw [hsum_eq, smul_smul] at hexp
      -- The trace `(M * hermPauli c d).trace` is real (both factors are Hermitian), so scalar is
      -- `±1`!
      have hreal : star (M * hermPauli c d).trace = (M * hermPauli c d).trace := by
        rw [← Matrix.trace_conjTranspose, conjTranspose_mul, hM_herm.eq,
          (hermPauli_isHermitian c d).eq, Matrix.trace_mul_comm]
      have him0 : (M * hermPauli c d).trace.im = 0 := by
        have := congrArg Complex.im hreal
        simp only [Complex.star_def, Complex.conj_im] at this; linarith
      have htr_eq : (M * hermPauli c d).trace = ((M * hermPauli c d).trace.re : ℂ) :=
        Complex.ext rfl (by simp [him0])
      have habs_re : |(M * hermPauli c d).trace.re| = (2 ^ n : ℝ) := by
        rw [htr_eq, Complex.norm_real, Real.norm_eq_abs] at hnorm_cd
        exact hnorm_cd
      rcases eq_or_eq_neg_of_abs_eq habs_re with hpos | hneg
      · refine ⟨false, ?_⟩
        change M = _
        rw [hexp, htr_eq, hpos, signVal_false, Complex.ofReal_one]
        have hnz : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
        push_cast; rw [inv_mul_cancel₀ hnz]
      · refine ⟨true, ?_⟩
        change M = _
        rw [hexp, htr_eq, hneg, signVal_true]
        have hnz : (2 ^ n : ℂ) ≠ 0 := pow_ne_zero n (by norm_num)
        push_cast; rw [mul_neg, inv_mul_cancel₀ hnz]
    -- Show `p ↦ (fstBits p.1, fstBits p.2)` is injective on `S`, hence surjective onto all `(a,
    -- b)`!
    let proj : (Fin (n + n) → Bool) × (Fin (n + n) → Bool) →
        (Fin n → Bool) × (Fin n → Bool) := fun p => (fstBits p.1, fstBits p.2)
    have hinj : Set.InjOn proj (S : Set _) := by
      intro p hp q hq hpq
      have hpq' : (fstBits p.1, fstBits p.2) = (fstBits q.1, fstBits q.2) := hpq
      have h1 : fstBits p.1 = fstBits q.1 := (Prod.mk.inj hpq').1
      have h2 : fstBits p.2 = fstBits q.2 := (Prod.mk.inj hpq').2
      have hp' : (Fin.append (fstBits p.1) (sndBits p.1),
          Fin.append (fstBits p.2) (sndBits p.2)) ∈ S := by
        simpa [append_fstBits_sndBits] using hp
      have hq' : (Fin.append (fstBits q.1) (sndBits q.1),
          Fin.append (fstBits q.2) (sndBits q.2)) ∈ S := by
        simpa [append_fstBits_sndBits] using hq
      rcases huniq_conj _ _ _ _ hp' with ⟨sp, hsp⟩
      rcases huniq_conj _ _ _ _ hq' with ⟨sq, hsq⟩
      rw [← h1, ← h2] at hsq
      have hcd : sndBits p.1 = sndBits q.1 ∧ sndBits p.2 = sndBits q.2 := by
        have htr : (hermPauli (sndBits p.1) (sndBits p.2) *
            hermPauli (sndBits q.1) (sndBits q.2)).trace =
            (signVal sp : ℂ) * (signVal sq : ℂ) * (2 ^ n : ℂ) := by
          have heq : (signVal sp : ℂ) • hermPauli (sndBits p.1) (sndBits p.2) =
              (signVal sq : ℂ) • hermPauli (sndBits q.1) (sndBits q.2) := hsp.symm.trans hsq
          have hmul := congrArg
            (fun M => (signVal sp : ℂ) • (M * hermPauli (sndBits q.1) (sndBits q.2))) heq
          simp only [Matrix.smul_mul, smul_smul, hermPauli_mul_self] at hmul
          have hs2 : (signVal sp : ℂ) * (signVal sp : ℂ) = 1 := by
            exact_mod_cast signVal_mul_self sp
          rw [hs2, one_smul] at hmul
          rw [hmul, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul]; simp
        rw [hermPauli_trace_mul] at htr
        by_contra hne
        rw [ite_eq_right hne] at htr
        have hnz : (signVal sp : ℂ) * (signVal sq : ℂ) * (2 ^ n : ℂ) ≠ 0 := by
          refine mul_ne_zero (mul_ne_zero ?_ ?_) (pow_ne_zero n (by norm_num))
          · cases sp <;> norm_num
          · cases sq <;> norm_num
        exact hnz htr.symm
      exact Prod.ext
        (by rw [← append_fstBits_sndBits p.1, ← append_fstBits_sndBits q.1, h1, hcd.1])
        (by rw [← append_fstBits_sndBits p.2, ← append_fstBits_sndBits q.2, h2, hcd.2])
    have himg : S.image proj = Finset.univ := by
      refine Finset.eq_univ_of_card _ ?_
      rw [Finset.card_image_of_injOn hinj, hScard, Fintype.card_prod, Fintype.card_pi,
        Fintype.card_bool]
      simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_add]
    have hUinv : U⁻¹ ∈ CliffordGroup n := by
      rw [mem_cliffordGroup_iff_conj]
      intro a b
      have hmem : (a, b) ∈ S.image proj := by rw [himg]; exact Finset.mem_univ _
      rcases Finset.mem_image.mp hmem with ⟨p, hpS, hpab⟩
      have hpab' : (fstBits p.1, fstBits p.2) = (a, b) := hpab
      have ha : fstBits p.1 = a := (Prod.mk.inj hpab').1
      have hb : fstBits p.2 = b := (Prod.mk.inj hpab').2
      have hp' : (Fin.append a (sndBits p.1), Fin.append b (sndBits p.2)) ∈ S := by
        rw [← ha, ← hb, append_fstBits_sndBits, append_fstBits_sndBits]; exact hpS
      rcases huniq_conj a b (sndBits p.1) (sndBits p.2) hp' with ⟨s, hs⟩
      refine ⟨s, sndBits p.1, sndBits p.2, ?_⟩
      change U.1ᴴ * hermPauli a b * U.1ᴴᴴ = _
      rwa [conjTranspose_conjTranspose]
    exact inv_inv U ▸ inv_mem hUinv
  · intro hU
    rw [choiState_eq_actGate]
    exact isStabilizerState_actGate_clifford
      (tensorGate_mem_cliffordGroup hU (one_mem _))
      (isStabilizerState_maxEntangledState n)

end Papers.arxiv_2409_06659
