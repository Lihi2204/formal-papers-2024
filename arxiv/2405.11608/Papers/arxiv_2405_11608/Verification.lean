module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro Mata Ali, Adriano Mauricio Lusso,
   Edgar Mencia, "Full private delegated quantum computing tailored from user to industry",
   arXiv:2405.11608v2, https://arxiv.org/abs/2405.11608v2. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Circuit.Quantum.Basic
public import CslibFrontier.Computability.Circuit.Quantum.Parallel
public import Cslib.Probability.PMF
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Topology.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Verification Algorithm (`arXiv:2405.11608v2`, Section 5)

This module formalizes the coupled-circuit verification algorithm and non-detection probability
analysis of Section 5 of Alejandro Mata Ali, Adriano Mauricio Lusso, and Edgar Mencia, *Full
private delegated quantum computing tailored from user to industry* (`arXiv:2405.11608v2`,
`main.tex:337-360`):

* **Uncoupled circuit composition (`main.tex:342-351`)**: `coupledCircuit`, `mixedCoupledCircuit`,
  exact product factorization (`coupledCircuit_matrix_apply`, `coupledCircuit_measure_apply`),
  honest verifier marginal invariance (`coupledCircuit_verif_marginal`,
  `mixedCoupledCircuit_honest_measure`, `mixedCoupledCircuit_honest_verif_marginal`), and
  dishonest-server detection (`verification_soundness_of_marginal_mismatch`).
* **Multi-circuit classically simulatable ensemble (`main.tex:355`)**: `verifierBlockEmb`,
  `ensembleVerifier`, and exact product factorization over `K` independent `P`-qubit verifier
  circuits (`ensembleVerifier_matrix_apply`, `ensembleVerifier_measure_apply`).
* **Non-detection probability bounds (`main.tex:353, 357`)**: `singleAttackBypassProb`,
  `multiAttackBypassProb`, uniform-wire probability interpretations (`singleAttack_bypass_pmf`,
  `multiAttack_bypass_pmf`), monotonicity and exponential decay (`multiAttackBypassProb_tendsto`),
  and the three `10^3`-shot numerical examples (`verification_num_equal`,
  `verification_num_tenth`, `verification_num_hundredth`).
-/

public section

namespace Papers.arxiv_2405_11608

open Matrix Finset Filter Topology Cslib.Quantum Cslib.Probability

/-! ### Coupled Original + Verifier Circuits and Wire Mixing (`main.tex:342-351`) -/

/-- Wire embedding of the `N`-qubit original circuit into the first `N` wires of `Fin (N + N')`. -/
def origEmb (N N' : ℕ) : Fin N ↪ Fin (N + N') :=
  blockEmb 0 (by omega)

/-- Wire embedding of the `N'`-qubit verifier circuit into the last `N'` wires of `Fin (N + N')`. -/
def verifEmb (N N' : ℕ) : Fin N' ↪ Fin (N + N') :=
  blockEmb N (by omega)

/-- Value of `origEmb N N' i` is `i.val`. -/
@[simp] theorem origEmb_val (N N' : ℕ) (i : Fin N) : (origEmb N N' i : ℕ) = i := by
  simp [origEmb]

/-- Value of `verifEmb N N' j` is `j.val + N`. -/
@[simp] theorem verifEmb_val (N N' : ℕ) (j : Fin N') : (verifEmb N N' j : ℕ) = j + N := by
  simp [verifEmb]

/-- Original wires and verifier wires are disjoint. -/
theorem origEmb_ne_verifEmb (N N' : ℕ) (i : Fin N) (j : Fin N') :
    origEmb N N' i ≠ verifEmb N N' j := by
  intro h
  have hv := congrArg Fin.val h
  simp only [origEmb_val, verifEmb_val] at hv
  omega

/-- The unentangled parallel composition of an `N`-qubit original circuit `C_orig` and an
`N'`-qubit verifier circuit `C_verif` on `N + N'` qubits (`main.tex:342, 346-348`). -/
def coupledCircuit {N N' : ℕ} (C_orig : Circuit N) (C_verif : Circuit N') : Circuit (N + N') :=
  Circuit.mapWires (origEmb N N') C_orig ++ Circuit.mapWires (verifEmb N N') C_verif

/-- The wire-mixed coupled circuit obtained by applying wire permutation `π` to all gates of
`coupledCircuit C_orig C_verif` (`main.tex:342, 348`). -/
def mixedCoupledCircuit {N N' : ℕ} (C_orig : Circuit N) (C_verif : Circuit N')
    (π : Equiv.Perm (Fin (N + N'))) : Circuit (N + N') :=
  Circuit.mapWires π.toEmbedding (coupledCircuit C_orig C_verif)

/-- Bijection splitting a basis string on `Fin (N + N')` into its original (`Fin N`) and
verifier (`Fin N'`) projections. -/
def splitBitStringEquiv (N N' : ℕ) :
    (Fin (N + N') → Bool) ≃ (Fin N → Bool) × (Fin N' → Bool) where
  toFun x := (x ∘ origEmb N N', x ∘ verifEmb N N')
  invFun p j := if h : (j : ℕ) < N then p.1 ⟨j, h⟩ else p.2 ⟨j - N, by omega⟩
  left_inv x := by
    ext j
    by_cases h : (j : ℕ) < N
    · simp only [h, ↓reduceDIte, Function.comp_apply]
      congr 1
    · simp only [h, ↓reduceDIte, Function.comp_apply]
      congr 1; exact Fin.ext (by simp; omega)
  right_inv p := by
    rcases p with ⟨x₁, x₂⟩
    ext i
    · have hi : (origEmb N N' i : ℕ) < N := by simp [i.isLt]
      simp only [Function.comp_apply, hi, ↓reduceDIte]
      congr 1
    · have hj : ¬(verifEmb N N' i : ℕ) < N := by simp
      simp only [Function.comp_apply, hj, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp)

/-- **Exact tensor-product factorization of the coupled circuit unitary (`main.tex:347`)**:
every matrix entry of `coupledCircuit C_orig C_verif` is the product of the corresponding entries
of `C_orig` and `C_verif`. -/
theorem coupledCircuit_matrix_apply {N N' : ℕ} (C_orig : Circuit N) (C_verif : Circuit N')
    (y x : Fin (N + N') → Bool) :
    (Circuit.matrix (coupledCircuit C_orig C_verif) : Matrix _ _ ℂ) y x =
      (Circuit.matrix C_orig : Matrix _ _ ℂ) (y ∘ origEmb N N') (x ∘ origEmb N N') *
        (Circuit.matrix C_verif : Matrix _ _ ℂ) (y ∘ verifEmb N N') (x ∘ verifEmb N N') := by
  rw [coupledCircuit, Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
  let z₀ : Fin (N + N') → Bool :=
    (splitBitStringEquiv N N').symm (y ∘ origEmb N N', x ∘ verifEmb N N')
  have hz₀_orig : z₀ ∘ origEmb N N' = y ∘ origEmb N N' := by
    have h := congrArg Prod.fst ((splitBitStringEquiv N N').apply_symm_apply
      (y ∘ origEmb N N', x ∘ verifEmb N N'))
    exact h
  have hz₀_verif : z₀ ∘ verifEmb N N' = x ∘ verifEmb N N' := by
    have h := congrArg Prod.snd ((splitBitStringEquiv N N').apply_symm_apply
      (y ∘ origEmb N N', x ∘ verifEmb N N'))
    exact h
  have hagree_verif : AgreeOff (verifEmb N N') y z₀ := by
    intro j hj
    have hjlt : (j : ℕ) < N := by
      by_contra hge
      exact hj ⟨j.val - N, by omega⟩ (Fin.ext (by simp; omega))
    have h1 : j = origEmb N N' ⟨j.val, hjlt⟩ := Fin.ext (by simp)
    rw [h1]
    exact (congrFun hz₀_orig ⟨j.val, hjlt⟩).symm
  have hagree_orig : AgreeOff (origEmb N N') z₀ x := by
    intro j hj
    have hjge : N ≤ (j : ℕ) := by
      by_contra hlt
      exact hj ⟨j.val, by omega⟩ (Fin.ext (by simp))
    have h1 : j = verifEmb N N' ⟨j.val - N, by omega⟩ := Fin.ext (by simp; omega)
    rw [h1]
    exact congrFun hz₀_verif ⟨j.val - N, by omega⟩
  rw [Finset.sum_eq_single z₀]
  · rw [Circuit.matrix_mapWires, Circuit.matrix_mapWires,
      ite_eq_left_of_eq_true _ _ (eq_true hagree_verif),
      ite_eq_left_of_eq_true _ _ (eq_true hagree_orig), hz₀_verif, hz₀_orig, mul_comm]
  · intro z _ hz
    rw [Circuit.matrix_mapWires, Circuit.matrix_mapWires]
    split_ifs with h1 h2
    · exfalso; apply hz
      apply (splitBitStringEquiv N N').injective
      ext i
      · have hnot : ∀ k, verifEmb N N' k ≠ origEmb N N' i := fun k hk =>
          origEmb_ne_verifEmb N N' i k hk.symm
        calc
          z (origEmb N N' i) = y (origEmb N N' i) := (h1 (origEmb N N' i) hnot).symm
          _ = z₀ (origEmb N N' i) := (congrFun hz₀_orig i).symm
      · have hnot : ∀ k, origEmb N N' k ≠ verifEmb N N' i := fun k hk =>
          origEmb_ne_verifEmb N N' k i hk
        calc
          z (verifEmb N N' i) = x (verifEmb N N' i) := h2 (verifEmb N N' i) hnot
          _ = z₀ (verifEmb N N' i) := (congrFun hz₀_verif i).symm
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _
  · simp

/-- **Exact product measurement distribution of the coupled circuit (`main.tex:347, 349`)**:
the computational-basis measurement distribution of `coupledCircuit C_orig C_verif` is the exact
product of the original and verifier measurement distributions. -/
theorem coupledCircuit_measure_apply {N N' : ℕ} (C_orig : Circuit N) (C_verif : Circuit N')
    (x y : Fin (N + N') → Bool) :
    Circuit.measure (coupledCircuit C_orig C_verif) x y =
      Circuit.measure C_orig (x ∘ origEmb N N') (y ∘ origEmb N N') *
        Circuit.measure C_verif (x ∘ verifEmb N N') (y ∘ verifEmb N N') := by
  rw [Circuit.measure_apply, Circuit.measure_apply, Circuit.measure_apply, Circuit.run, Circuit.run,
    Circuit.run, Circuit.eval_ket_apply, Circuit.eval_ket_apply, Circuit.eval_ket_apply,
    coupledCircuit_matrix_apply, norm_mul, mul_pow,
    ENNReal.ofReal_mul (sq_nonneg _)]

/-- **Honest verifier marginal invariance (`main.tex:347, 349-350`)**:
marginalizing `coupledCircuit C_orig C_verif` over all original-circuit outcomes `y_orig` recovers
the exact simulated verifier distribution `Circuit.measure C_verif (x ∘ verifEmb N N') y_v`,
completely independent of `C_orig`. -/
theorem coupledCircuit_verif_marginal {N N' : ℕ} (C_orig : Circuit N) (C_verif : Circuit N')
    (x : Fin (N + N') → Bool) (y_v : Fin N' → Bool) :
    ∑ y : Fin (N + N') → Bool,
        (if y ∘ verifEmb N N' = y_v then Circuit.measure (coupledCircuit C_orig C_verif) x y
         else 0) =
      Circuit.measure C_verif (x ∘ verifEmb N N') y_v := by
  rw [Fintype.sum_equiv (splitBitStringEquiv N N') _
    (fun p => if p.2 = y_v then
        Circuit.measure C_orig (x ∘ origEmb N N') p.1 *
          Circuit.measure C_verif (x ∘ verifEmb N N') p.2
      else 0)
    (fun y => by
      simp only [splitBitStringEquiv, Equiv.coe_fn_mk, coupledCircuit_measure_apply]
      rfl)]
  rw [Fintype.sum_prod_type]
  have hinner : ∀ y_o : Fin N → Bool,
      ∑ y_v' : Fin N' → Bool,
        (if y_v' = y_v then
          Circuit.measure C_orig (x ∘ origEmb N N') y_o *
            Circuit.measure C_verif (x ∘ verifEmb N N') y_v'
         else 0) =
        Circuit.measure C_orig (x ∘ origEmb N N') y_o *
          Circuit.measure C_verif (x ∘ verifEmb N N') y_v := fun y_o => by
    rw [Finset.sum_eq_single y_v (fun _ _ h => ite_eq_right_of_eq_false _ _ (eq_false h))
      (by simp), ite_eq_left_of_eq_true _ _ (eq_true rfl)]
  simp_rw [hinner, ← Finset.sum_mul]
  have hsum1 : ∑ y_o : Fin N → Bool,
      Circuit.measure C_orig (x ∘ origEmb N N') y_o = 1 := by
    have h := PMF.tsum_coe (Circuit.measure C_orig (x ∘ origEmb N N'))
    rwa [tsum_fintype] at h
  rw [hsum1, one_mul]

/-- **Wire-mixed coupled circuit honesty (`main.tex:342, 348-350`)**:
executing `mixedCoupledCircuit C_orig C_verif π` on input `x ∘ π⁻¹` and unpermuting output `y`
as `y ∘ π` reproduces the exact unmixed measurement probability on every bitstring. -/
theorem mixedCoupledCircuit_honest_measure {N N' : ℕ} (C_orig : Circuit N) (C_verif : Circuit N')
    (π : Equiv.Perm (Fin (N + N'))) (x y : Fin (N + N') → Bool) :
    Circuit.measure (mixedCoupledCircuit C_orig C_verif π) (x ∘ π.symm) (y ∘ π.symm) =
      Circuit.measure (coupledCircuit C_orig C_verif) x y := by
  rw [Circuit.measure_apply, Circuit.measure_apply, Circuit.run, Circuit.run,
    Circuit.eval_ket_apply, Circuit.eval_ket_apply, mixedCoupledCircuit, Circuit.matrix_mapWires]
  have hagree : AgreeOff π.toEmbedding (y ∘ π.symm) (x ∘ π.symm) := fun j hj =>
    absurd (π.apply_symm_apply j) (hj (π.symm j))
  rw [ite_eq_left_of_eq_true _ _ (eq_true hagree)]
  have hy : (y ∘ π.symm) ∘ π.toEmbedding = y := by ext i; simp
  have hx : (x ∘ π.symm) ∘ π.toEmbedding = x := by ext i; simp
  rw [hy, hx]

/-- **Wire-mixed honest verifier marginal (`main.tex:348-350`)**:
unpermuting the output wires of an honest mixed coupled execution and taking the verifier marginal
always matches the classical simulation `Circuit.measure C_verif (x ∘ verifEmb N N') y_v`. -/
theorem mixedCoupledCircuit_honest_verif_marginal {N N' : ℕ} (C_orig : Circuit N)
    (C_verif : Circuit N') (π : Equiv.Perm (Fin (N + N')))
    (x : Fin (N + N') → Bool) (y_v : Fin N' → Bool) :
    ∑ y : Fin (N + N') → Bool,
        (if (y ∘ π) ∘ verifEmb N N' = y_v then
          Circuit.measure (mixedCoupledCircuit C_orig C_verif π) (x ∘ π.symm) y
         else 0) =
      Circuit.measure C_verif (x ∘ verifEmb N N') y_v := by
  let eqv : (Fin (N + N') → Bool) ≃ (Fin (N + N') → Bool) :=
    Equiv.arrowCongr π.symm (Equiv.refl Bool)
  rw [Fintype.sum_equiv eqv _
    (fun z => if z ∘ verifEmb N N' = y_v then
        Circuit.measure (coupledCircuit C_orig C_verif) x z else 0)]
  · exact coupledCircuit_verif_marginal C_orig C_verif x y_v
  · intro y
    have hy : eqv y = y ∘ π := by ext i; rfl
    have hy' : y = (eqv y) ∘ π.symm := by ext i; simp [hy]
    have hcomp : ((y ∘ π) ∘ π.symm) ∘ π = y ∘ π := by ext i; simp
    rw [hy]
    conv_lhs => rw [hy']
    rw [hy, mixedCoupledCircuit_honest_measure, hcomp]

/-- **Verification soundness (`main.tex:350`)**:
if a server's executed circuit `C_server` produces a verifier marginal differing from the classical
simulation `Circuit.measure C_verif (x ∘ verifEmb N N') y_v` on any verifier outcome `y_v`, then
the server did not implement the honest mixed coupled circuit unitary. -/
theorem verification_soundness_of_marginal_mismatch {N N' : ℕ} (C_orig : Circuit N)
    (C_verif : Circuit N') (π : Equiv.Perm (Fin (N + N'))) (C_server : Circuit (N + N'))
    (x : Fin (N + N') → Bool) (y_v : Fin N' → Bool)
    (hdiff :
      ∑ y : Fin (N + N') → Bool,
          (if (y ∘ π) ∘ verifEmb N N' = y_v then
            Circuit.measure C_server (x ∘ π.symm) y else 0) ≠
        Circuit.measure C_verif (x ∘ verifEmb N N') y_v) :
    Circuit.matrix C_server ≠ Circuit.matrix (mixedCoupledCircuit C_orig C_verif π) := by
  intro heq
  apply hdiff
  have hmeas : ∀ y, Circuit.measure C_server (x ∘ π.symm) y =
      Circuit.measure (mixedCoupledCircuit C_orig C_verif π) (x ∘ π.symm) y := by
    intro y
    rw [Circuit.measure_apply, Circuit.measure_apply, Circuit.run, Circuit.run,
      Circuit.eval_ket_apply, Circuit.eval_ket_apply, heq]
  simp_rw [hmeas]
  exact mixedCoupledCircuit_honest_verif_marginal C_orig C_verif π x y_v

/-! ### Multi-Circuit Classically Simulatable Verifier Ensemble (`main.tex:355`) -/

/-- Block embedding of the `r`-th `P`-qubit verifier circuit into a `K * P`-qubit ensemble
(`main.tex:355`). -/
def verifierBlockEmb (K P : ℕ) (r : Fin K) : Fin P ↪ Fin (K * P) :=
  blockEmb (r.val * P) (by
    have hr : r.val + 1 ≤ K := r.isLt
    calc
      r.val * P + P = (r.val + 1) * P := by ring
      _ ≤ K * P := Nat.mul_le_mul_right P hr)

/-- Distinct blocks of `verifierBlockEmb K P` have disjoint wires. -/
theorem verifierBlockEmb_disjoint {K P : ℕ} {r₁ r₂ : Fin K} (hr : r₁ ≠ r₂) (i₁ i₂ : Fin P) :
    verifierBlockEmb K P r₁ i₁ ≠ verifierBlockEmb K P r₂ i₂ := by
  intro h
  have hv := congrArg Fin.val h
  simp only [verifierBlockEmb, blockEmb_apply_val] at hv
  have hne : r₁.val ≠ r₂.val := fun h1 => hr (Fin.ext h1)
  have hi₁ := i₁.isLt
  have hi₂ := i₂.isLt
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (r₁.val + 1) * P ≤ r₂.val * P := Nat.mul_le_mul_right P hlt
    nlinarith
  · have : (r₂.val + 1) * P ≤ r₁.val * P := Nat.mul_le_mul_right P hgt
    nlinarith

/-- Ensemble of `K` independent `P`-qubit verifier circuits `V 0, …, V (K - 1)` on `N' = K * P`
qubits (`main.tex:355`). -/
def ensembleVerifier (K P : ℕ) (V : Fin K → Circuit P) : Circuit (K * P) :=
  (List.finRange K).flatMap fun r => Circuit.mapWires (verifierBlockEmb K P r) (V r)

private theorem matrix_flatMap_verifierBlocks {K P : ℕ} (V : Fin K → Circuit P)
    (L : List (Fin K)) (hL : L.Nodup) (y x : Fin (K * P) → Bool) :
    (Circuit.matrix (L.flatMap fun r => Circuit.mapWires (verifierBlockEmb K P r) (V r)) :
        Matrix _ _ ℂ) y x =
      if ∀ j, (∀ r ∈ L, ∀ i, verifierBlockEmb K P r i ≠ j) → y j = x j then
        (L.map fun r =>
          (Circuit.matrix (V r) : Matrix _ _ ℂ)
            (y ∘ verifierBlockEmb K P r) (x ∘ verifierBlockEmb K P r)).prod
      else 0 := by
  induction L generalizing y x with
  | nil =>
    simp [OneMemClass.coe_one, Matrix.one_apply, funext_iff]
  | cons r rest ih =>
    rw [List.nodup_cons] at hL
    obtain ⟨hrnot, hrest⟩ := hL
    rw [List.flatMap_cons, Circuit.matrix_append, Submonoid.coe_mul, Matrix.mul_apply]
    simp only [ih hrest, Circuit.matrix_mapWires, ite_mul, zero_mul, mul_ite, mul_zero, ← ite_and]
    let z₀ : Fin (K * P) → Bool := fun j =>
      if ∃ i, verifierBlockEmb K P r i = j then y j else x j
    have hdisj : ∀ r' ∈ rest, ∀ i i',
        verifierBlockEmb K P r' i ≠ verifierBlockEmb K P r i' := fun r' hr' i i' =>
      verifierBlockEmb_disjoint (fun h => hrnot (by rwa [← h])) i i'
    rw [Finset.sum_eq_single z₀]
    · have hz₀r : z₀ ∘ verifierBlockEmb K P r = y ∘ verifierBlockEmb K P r :=
        funext fun i => ite_eq_left_of_eq_true _ _ (eq_true ⟨i, rfl⟩)
      have hz₀x : AgreeOff (verifierBlockEmb K P r) z₀ x := fun j hj =>
        ite_eq_right_of_eq_false _ _ (eq_false (by simpa using hj))
      have hcond : (∀ j, (∀ r' ∈ rest, ∀ i, verifierBlockEmb K P r' i ≠ j) → y j = z₀ j) ↔
          ∀ j, (∀ r' ∈ r :: rest, ∀ i, verifierBlockEmb K P r' i ≠ j) → y j = x j := by
        constructor
        · intro h j hj
          have h1 := h j (fun r' hr' => hj r' (List.mem_cons_of_mem r hr'))
          have hnot : ¬∃ i, verifierBlockEmb K P r i = j := by
            rintro ⟨i, hi⟩; exact hj r List.mem_cons_self i hi
          exact h1.trans (ite_eq_right_of_eq_false _ _ (eq_false hnot))
        · intro h j hj
          by_cases hj' : ∃ i, verifierBlockEmb K P r i = j
          · exact (ite_eq_left_of_eq_true _ _ (eq_true hj')).symm
          · have hforall : ∀ r' ∈ r :: rest, ∀ i, verifierBlockEmb K P r' i ≠ j := by
              intro r' hr' i hi
              rcases List.mem_cons.mp hr' with rfl | hmem
              · exact hj' ⟨i, hi⟩
              · exact hj r' hmem i hi
            exact (h j hforall).trans (ite_eq_right_of_eq_false _ _ (eq_false hj')).symm
      simp only [hz₀x, true_and, hcond, hz₀r, List.map_cons, List.prod_cons]
      split_ifs
      · have hz₀rest : ∀ r' ∈ rest,
            z₀ ∘ verifierBlockEmb K P r' = x ∘ verifierBlockEmb K P r' := fun r' hr' =>
          funext fun i => ite_eq_right_of_eq_false _ _
            (eq_false fun ⟨i', hi'⟩ => hdisj r' hr' i i' hi'.symm)
        rw [List.map_congr_left fun r' hr' => by rw [hz₀rest r' hr'], mul_comm]
      · rfl
    · intro z _ hz
      refine ite_eq_right fun ⟨h₁, h₂⟩ => hz (funext fun j => ?_)
      by_cases hj : ∃ i, verifierBlockEmb K P r i = j
      · obtain ⟨i, rfl⟩ := hj
        exact (h₂ (verifierBlockEmb K P r i)
          (fun r' hr' i' => hdisj r' hr' i' i)).symm.trans
          (ite_eq_left_of_eq_true _ _ (eq_true ⟨i, rfl⟩)).symm
      · exact (h₁ j (forall_not_of_not_exists hj)).trans
          (ite_eq_right_of_eq_false _ _ (eq_false hj)).symm
    · simp

/-- **Exact factorization of the `K`-block verifier ensemble unitary (`main.tex:355`)**:
every matrix entry of `ensembleVerifier K P V` is the product of the entries of its `K` independent
`P`-qubit verifier circuits. -/
theorem ensembleVerifier_matrix_apply {K P : ℕ} (V : Fin K → Circuit P)
    (y x : Fin (K * P) → Bool) :
    (Circuit.matrix (ensembleVerifier K P V) : Matrix _ _ ℂ) y x =
      ∏ r : Fin K,
        (Circuit.matrix (V r) : Matrix _ _ ℂ)
          (y ∘ verifierBlockEmb K P r) (x ∘ verifierBlockEmb K P r) := by
  rw [ensembleVerifier, matrix_flatMap_verifierBlocks V (List.finRange K) (List.nodup_finRange K)]
  have hcov : ∀ j : Fin (K * P),
      (∀ r ∈ List.finRange K, ∀ i : Fin P, verifierBlockEmb K P r i ≠ j) → y j = x j := by
    intro j hj
    have hP : 0 < P := by
      by_contra h0
      have hP0 : P = 0 := by omega
      have hlt : (j : ℕ) < K * P := j.isLt
      have hmul0 : K * P = 0 := by rw [hP0, mul_zero]
      omega
    have hlt' : (j : ℕ) < P * K := by
      have hlt : (j : ℕ) < K * P := j.isLt
      linarith [mul_comm K P]
    have hr : j.val / P < K := Nat.div_lt_of_lt_mul hlt'
    have hi : j.val % P < P := Nat.mod_lt j.val hP
    exfalso
    refine hj ⟨j.val / P, hr⟩ (List.mem_finRange _) ⟨j.val % P, hi⟩ ?_
    apply Fin.ext
    simp only [verifierBlockEmb, blockEmb_apply_val]
    have hdm := Nat.div_add_mod j.val P
    rw [mul_comm] at hdm
    omega
  rw [ite_eq_left_of_eq_true _ _ (eq_true hcov)]
  rw [← Fin.prod_univ_def]

/-- **Exact classical-simulatability factorization of ensemble measurements (`main.tex:355`)**:
the measurement probability of `ensembleVerifier K P V` factors as the product of the `K`
independent `P`-qubit verifier distributions, so each block can be classically simulated separately.
-/
theorem ensembleVerifier_measure_apply {K P : ℕ} (V : Fin K → Circuit P)
    (x y : Fin (K * P) → Bool) :
    Circuit.measure (ensembleVerifier K P V) x y =
      ∏ r : Fin K,
        Circuit.measure (V r) (x ∘ verifierBlockEmb K P r) (y ∘ verifierBlockEmb K P r) := by
  rw [Circuit.measure_apply, Circuit.run, Circuit.eval_ket_apply, ensembleVerifier_matrix_apply,
    norm_prod, ← Finset.prod_pow, ENNReal.ofReal_prod_of_nonneg (fun _ _ => sq_nonneg _)]
  congr 1 with r
  rw [Circuit.measure_apply, Circuit.run, Circuit.eval_ket_apply]

/-! ### Non-Detection Probability Bounds and Numerical Examples (`main.tex:353, 357`) -/

/-- Single-attempt probability `N / (N + N')` that a uniformly chosen qubit wire belongs to the
`N`-qubit original circuit rather than the `N'`-qubit verifier (`main.tex:353`). -/
noncomputable def singleAttackBypassProb (N N' : ℕ) : ℝ :=
  (N : ℝ) / ((N : ℝ) + (N' : ℝ))

/-- Defining equation for `singleAttackBypassProb`. -/
theorem singleAttackBypassProb_def (N N' : ℕ) :
    singleAttackBypassProb N N' = (N : ℝ) / ((N : ℝ) + (N' : ℝ)) := by rfl

/-- `n`-attempt non-detection probability `(N / (N + N')) ^ n` when the server independently omits
gates on `n` uniformly chosen wires (`main.tex:353, 357`). -/
noncomputable def multiAttackBypassProb (N N' n : ℕ) : ℝ :=
  (singleAttackBypassProb N N') ^ n

/-- Defining equation for `multiAttackBypassProb`. -/
theorem multiAttackBypassProb_def (N N' n : ℕ) :
    multiAttackBypassProb N N' n = (singleAttackBypassProb N N') ^ n := by rfl

/-- Ratio formula `N / (N + N') = 1 / (1 + N' / N)` for `N > 0` (`main.tex:353`). -/
theorem singleAttackBypassProb_eq_ratio {N : ℕ} (hN : 0 < N) (N' : ℕ) :
    singleAttackBypassProb N N' = 1 / (1 + (N' : ℝ) / (N : ℝ)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [singleAttackBypassProb]
  field_simp

/-- Ratio formula `(N / (N + N'))^n = 1 / (1 + N' / N)^n` for `N > 0` (`main.tex:353, 357`). -/
theorem multiAttackBypassProb_eq_ratio {N : ℕ} (hN : 0 < N) (N' n : ℕ) :
    multiAttackBypassProb N N' n = 1 / (1 + (N' : ℝ) / (N : ℝ)) ^ n := by
  rw [multiAttackBypassProb, singleAttackBypassProb_eq_ratio hN N', _root_.one_div_pow]

/-- Exact uniform-PMF interpretation of single-attempt bypass (`main.tex:353`):
the probability under `PMF.uniformOfFintype (Fin (N + N'))` of picking an original wire (`w < N`)
is `ENNReal.ofReal (singleAttackBypassProb N N')`. -/
theorem singleAttack_bypass_pmf (N N' : ℕ) [NeZero (N + N')] :
    ∑ w : Fin (N + N'),
        (if (w : ℕ) < N then PMF.uniformOfFintype (Fin (N + N')) w else 0) =
      ENNReal.ofReal (singleAttackBypassProb N N') := by
  have hpos : 0 < N + N' := NeZero.pos (N + N')
  have hcard : (Finset.univ.filter fun w : Fin (N + N') => (w : ℕ) < N).card = N := by
    have hbij : (Finset.univ.filter fun w : Fin (N + N') => (w : ℕ) < N).card =
        (Finset.univ : Finset (Fin N)).card := by
      refine Finset.card_bij (fun w hw => (⟨w.val, (Finset.mem_filter.mp hw).2⟩ : Fin N))
        (fun _ _ => Finset.mem_univ _)
        (fun a₁ _ a₂ _ h => Fin.ext (congrArg (Fin.val (n := N)) h))
        (fun b _ => ⟨⟨b.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, b.isLt⟩, rfl⟩)
    simpa using hbij
  rw [← Finset.sum_filter, Finset.sum_congr rfl (fun _ _ => PMF.uniformOfFintype_apply _),
    Finset.sum_const, hcard, nsmul_eq_mul, Fintype.card_fin, singleAttackBypassProb]
  have hdenom : (0 : ℝ) < (N : ℝ) + (N' : ℝ) := by exact_mod_cast hpos
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (Nat.cast_nonneg N), ENNReal.ofReal_natCast,
    ENNReal.ofReal_inv_of_pos hdenom, ← Nat.cast_add, ENNReal.ofReal_natCast]

/-- Exact uniform-PMF interpretation of `n` independent attack attempts (`main.tex:353`):
the probability that all `n` uniformly chosen wires belong to the original circuit is
`ENNReal.ofReal (multiAttackBypassProb N N' n)`. -/
theorem multiAttack_bypass_pmf (N N' n : ℕ) [NeZero (N + N')] :
    ∑ ws : Fin n → Fin (N + N'),
        (if ∀ t, (ws t : ℕ) < N then PMF.uniformOfFintype (Fin n → Fin (N + N')) ws else 0) =
      ENNReal.ofReal (multiAttackBypassProb N N' n) := by
  have hpos : 0 < N + N' := NeZero.pos (N + N')
  have hcard : (Finset.univ.filter fun ws : Fin n → Fin (N + N') =>
      ∀ t, (ws t : ℕ) < N).card = N ^ n := by
    have hbij : (Finset.univ.filter fun ws : Fin n → Fin (N + N') =>
        ∀ t, (ws t : ℕ) < N).card = (Finset.univ : Finset (Fin n → Fin N)).card := by
      refine Finset.card_bij
        (fun ws hws t => (⟨(ws t).val, (Finset.mem_filter.mp hws).2 t⟩ : Fin N))
        (fun _ _ => Finset.mem_univ _)
        (fun a₁ _ a₂ _ h => funext fun t => Fin.ext (congrArg (Fin.val (n := N)) (congrFun h t)))
        (fun f _ => ⟨fun t => ⟨(f t).val, by omega⟩,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun t => (f t).isLt⟩, rfl⟩)
    simpa [Fintype.card_fun, Fintype.card_fin] using hbij
  rw [← Finset.sum_filter, Finset.sum_congr rfl (fun _ _ => PMF.uniformOfFintype_apply _),
    Finset.sum_const, hcard, nsmul_eq_mul, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    multiAttackBypassProb, singleAttackBypassProb, div_pow]
  have hdenom : (0 : ℝ) < ((N : ℝ) + (N' : ℝ)) ^ n := by
    have h1 : (0 : ℝ) < (N : ℝ) + (N' : ℝ) := by exact_mod_cast hpos
    positivity
  rw [div_eq_mul_inv, ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg N) n),
    ENNReal.ofReal_inv_of_pos hdenom, ← Nat.cast_pow, ENNReal.ofReal_natCast,
    ← Nat.cast_add, ← Nat.cast_pow, ENNReal.ofReal_natCast, Nat.cast_pow]

/-- Increasing the number of verifier qubits `N'` strictly decreases (or preserves) the bypass
probability (`main.tex:353`). -/
theorem multiAttackBypassProb_antitone_verif {N N₁' N₂' : ℕ} (h : N₁' ≤ N₂') (n : ℕ) :
    multiAttackBypassProb N N₂' n ≤ multiAttackBypassProb N N₁' n := by
  by_cases hN : N = 0
  · subst hN
    simp [multiAttackBypassProb, singleAttackBypassProb]
  · have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hN)
    have h1 : (0 : ℝ) < (N : ℝ) + (N₁' : ℝ) := by positivity
    have hle : (N : ℝ) + (N₁' : ℝ) ≤ (N : ℝ) + (N₂' : ℝ) := by
      have : (N₁' : ℝ) ≤ (N₂' : ℝ) := Nat.cast_le.mpr h
      linarith
    have hdiv : singleAttackBypassProb N N₂' ≤ singleAttackBypassProb N N₁' :=
      div_le_div_of_nonneg_left (le_of_lt hNpos) h1 hle
    exact pow_le_pow_left₀ (by rw [singleAttackBypassProb]; positivity) hdiv n

/-- Exponential decay of non-detection probability as `n → ∞` for any `N' > 0` (`main.tex:353`). -/
theorem multiAttackBypassProb_tendsto (N : ℕ) {N' : ℕ} (hN' : 0 < N') :
    Tendsto (multiAttackBypassProb N N') atTop (𝓝 0) := by
  unfold multiAttackBypassProb
  refine tendsto_pow_atTop_nhds_zero_of_lt_one ?_ ?_
  · rw [singleAttackBypassProb]; positivity
  · rw [singleAttackBypassProb, div_lt_one]
    · have : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr hN'
      linarith
    · have : (0 : ℝ) < (N' : ℝ) := Nat.cast_pos.mpr hN'
      have : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      linarith

/-- **Numerical example 1 (`main.tex:357`, `N' = N`, `n = 1000`)**:
when `N' = N > 0`, the `10^3`-shot non-detection probability is identically `1 / 2 ^ 1000`. -/
theorem verification_num_equal {N : ℕ} (hN : 0 < N) :
    multiAttackBypassProb N N 1000 = 1 / (2 : ℝ) ^ 1000 := by
  rw [multiAttackBypassProb_eq_ratio hN N 1000]
  have hne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hN)
  rw [div_self hne]
  norm_num

/-- **Numerical example 2 (`main.tex:357`, `N' = N / 10`, `n = 1000`)**:
for `N = 10k` and `N' = k > 0`, `(1.1)⁻¹⁰⁰⁰` lies strictly in `(4.0 × 10⁻⁴², 4.1 × 10⁻⁴²)`
(matching the paper's `4 × 10⁻⁴²`). -/
theorem verification_num_tenth {k : ℕ} (hk : 0 < k) :
    (4 : ℝ) * (10 : ℝ) ^ (-42 : ℤ) < multiAttackBypassProb (10 * k) k 1000 ∧
      multiAttackBypassProb (10 * k) k 1000 < (41 / 10 : ℝ) * (10 : ℝ) ^ (-42 : ℤ) := by
  have hN : 0 < 10 * k := by omega
  rw [multiAttackBypassProb_eq_ratio hN k 1000]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hbase : 1 + (k : ℝ) / ((10 * k : ℕ) : ℝ) = (11 / 10 : ℝ) := by
    push_cast; field_simp; ring
  rw [hbase]
  have h10_lo : (2593742 / 1000000 : ℝ) < (11 / 10 : ℝ) ^ 10 := by norm_num
  have h10_hi : (11 / 10 : ℝ) ^ 10 < (2593743 / 1000000 : ℝ) := by norm_num
  have h100_lo : (13780 : ℝ) < (11 / 10 : ℝ) ^ 100 := by
    have hstep : (2593742 / 1000000 : ℝ) ^ 10 < ((11 / 10 : ℝ) ^ 10) ^ 10 :=
      pow_lt_pow_left₀ h10_lo (by norm_num) (by norm_num)
    have hnum : (13780 : ℝ) < (2593742 / 1000000 : ℝ) ^ 10 := by norm_num
    rw [← pow_mul] at hstep
    linarith
  have h100_hi : (11 / 10 : ℝ) ^ 100 < (13781 : ℝ) := by
    have hstep : ((11 / 10 : ℝ) ^ 10) ^ 10 < (2593743 / 1000000 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ h10_hi (by positivity) (by norm_num)
    have hnum : (2593743 / 1000000 : ℝ) ^ 10 < (13781 : ℝ) := by norm_num
    rw [← pow_mul] at hstep
    linarith
  have hstep_lo : (13780 : ℝ) ^ 10 < (11 / 10 : ℝ) ^ 1000 := by
    have h1 : (13780 : ℝ) ^ 10 < ((11 / 10 : ℝ) ^ 100) ^ 10 :=
      pow_lt_pow_left₀ h100_lo (by norm_num) (by norm_num)
    rwa [← pow_mul] at h1
  have hstep_hi : (11 / 10 : ℝ) ^ 1000 < (13781 : ℝ) ^ 10 := by
    have h1 : ((11 / 10 : ℝ) ^ 100) ^ 10 < (13781 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ h100_hi (by positivity) (by norm_num)
    rwa [← pow_mul] at h1
  have h1000_lo : (10 : ℝ) ^ 42 < (41 / 10 : ℝ) * (11 / 10 : ℝ) ^ 1000 := by
    calc
      (10 : ℝ) ^ 42 < (41 / 10 : ℝ) * (13780 : ℝ) ^ 10 := by norm_num
      _ < (41 / 10 : ℝ) * (11 / 10 : ℝ) ^ 1000 := mul_lt_mul_of_pos_left hstep_lo (by norm_num)
  have h1000_hi : (4 : ℝ) * (11 / 10 : ℝ) ^ 1000 < (10 : ℝ) ^ 42 := by
    calc
      (4 : ℝ) * (11 / 10 : ℝ) ^ 1000 < (4 : ℝ) * (13781 : ℝ) ^ 10 :=
        mul_lt_mul_of_pos_left hstep_hi (by norm_num)
      _ < (10 : ℝ) ^ 42 := by norm_num
  have hpow_pos : (0 : ℝ) < (11 / 10 : ℝ) ^ 1000 := pow_pos (by norm_num) 1000
  have h10_neg : (10 : ℝ) ^ (-42 : ℤ) = 1 / (10 : ℝ) ^ 42 := by
    rw [_root_.zpow_neg, ← one_div]; rfl
  rw [h10_neg]
  constructor
  · rw [mul_one_div, div_lt_div_iff₀ (by positivity) hpow_pos, one_mul]
    exact h1000_hi
  · rw [mul_one_div, div_lt_div_iff₀ hpow_pos (by positivity), one_mul]
    exact h1000_lo

/-- **Numerical example 3 (`main.tex:357`, `N' = N / 100`, `n = 1000`)**:
for `N = 100k` and `N' = k > 0`, `(1.01)⁻¹⁰⁰⁰` lies strictly in `(4.7 × 10⁻⁵, 4.8 × 10⁻⁵)`
(matching the paper's `4.8 × 10⁻⁵`, as `(1.01)⁻¹⁰⁰⁰ ≈ 4.771 × 10⁻⁵`). -/
theorem verification_num_hundredth {k : ℕ} (hk : 0 < k) :
    (47 / 10 : ℝ) * (10 : ℝ) ^ (-5 : ℤ) < multiAttackBypassProb (100 * k) k 1000 ∧
      multiAttackBypassProb (100 * k) k 1000 < (48 / 10 : ℝ) * (10 : ℝ) ^ (-5 : ℤ) := by
  have hN : 0 < 100 * k := by omega
  rw [multiAttackBypassProb_eq_ratio hN k 1000]
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  have hbase : 1 + (k : ℝ) / ((100 * k : ℕ) : ℝ) = (101 / 100 : ℝ) := by
    push_cast; field_simp; ring
  rw [hbase]
  have h10_lo : (110462 / 100000 : ℝ) < (101 / 100 : ℝ) ^ 10 := by norm_num
  have h10_hi : (101 / 100 : ℝ) ^ 10 < (110463 / 100000 : ℝ) := by norm_num
  have h100_lo : (27047 / 10000 : ℝ) < (101 / 100 : ℝ) ^ 100 := by
    have hstep : (110462 / 100000 : ℝ) ^ 10 < ((101 / 100 : ℝ) ^ 10) ^ 10 :=
      pow_lt_pow_left₀ h10_lo (by norm_num) (by norm_num)
    have hnum : (27047 / 10000 : ℝ) < (110462 / 100000 : ℝ) ^ 10 := by norm_num
    rw [← pow_mul] at hstep
    linarith
  have h100_hi : (101 / 100 : ℝ) ^ 100 < (27051 / 10000 : ℝ) := by
    have hstep : ((101 / 100 : ℝ) ^ 10) ^ 10 < (110463 / 100000 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ h10_hi (by positivity) (by norm_num)
    have hnum : (110463 / 100000 : ℝ) ^ 10 < (27051 / 10000 : ℝ) := by norm_num
    rw [← pow_mul] at hstep
    linarith
  have hstep_lo : (27047 / 10000 : ℝ) ^ 10 < (101 / 100 : ℝ) ^ 1000 := by
    have h1 : (27047 / 10000 : ℝ) ^ 10 < ((101 / 100 : ℝ) ^ 100) ^ 10 :=
      pow_lt_pow_left₀ h100_lo (by norm_num) (by norm_num)
    rwa [← pow_mul] at h1
  have hstep_hi : (101 / 100 : ℝ) ^ 1000 < (27051 / 10000 : ℝ) ^ 10 := by
    have h1 : ((101 / 100 : ℝ) ^ 100) ^ 10 < (27051 / 10000 : ℝ) ^ 10 :=
      pow_lt_pow_left₀ h100_hi (by positivity) (by norm_num)
    rwa [← pow_mul] at h1
  have h1000_lo : (10 : ℝ) ^ 5 < (48 / 10 : ℝ) * (101 / 100 : ℝ) ^ 1000 := by
    calc
      (10 : ℝ) ^ 5 < (48 / 10 : ℝ) * (27047 / 10000 : ℝ) ^ 10 := by norm_num
      _ < (48 / 10 : ℝ) * (101 / 100 : ℝ) ^ 1000 := mul_lt_mul_of_pos_left hstep_lo (by norm_num)
  have h1000_hi : (47 / 10 : ℝ) * (101 / 100 : ℝ) ^ 1000 < (10 : ℝ) ^ 5 := by
    calc
      (47 / 10 : ℝ) * (101 / 100 : ℝ) ^ 1000 < (47 / 10 : ℝ) * (27051 / 10000 : ℝ) ^ 10 :=
        mul_lt_mul_of_pos_left hstep_hi (by norm_num)
      _ < (10 : ℝ) ^ 5 := by norm_num
  have hpow_pos : (0 : ℝ) < (101 / 100 : ℝ) ^ 1000 := pow_pos (by norm_num) 1000
  have h10_neg : (10 : ℝ) ^ (-5 : ℤ) = 1 / (10 : ℝ) ^ 5 := by
    rw [_root_.zpow_neg, ← one_div]; rfl
  rw [h10_neg]
  constructor
  · rw [mul_one_div, div_lt_div_iff₀ (by positivity) hpow_pos, one_mul]
    exact h1000_hi
  · rw [mul_one_div, div_lt_div_iff₀ hpow_pos (by positivity), one_mul]
    exact h1000_lo

end Papers.arxiv_2405_11608
