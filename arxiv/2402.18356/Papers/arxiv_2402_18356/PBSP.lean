module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Garazi Muguruza, Florian Speelman,
   "Port-Based State Preparation and Applications", arXiv:2402.18356,
   https://arxiv.org/abs/2402.18356, DOI: https://doi.org/10.22331/q-2024-12-18-1573. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Quantum.DensityMatrix
public import CslibFrontier.Foundations.Quantum.POVM
public import Papers.arxiv_2402_18356.Channel

import CslibFrontier.Foundations.LinearAlgebra.Matrix.PosSemidefTrace
import CslibFrontier.Foundations.Quantum.DensityMatrix.Pure
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Port-Based Teleportation and Port-Based State Preparation

Formalization of Sections 2.3 and 3 of Garazi Muguruza and Florian Speelman,
*Port-Based State Preparation and Applications* (`arXiv:2402.18356`).

## Main definitions

* `Papers.arxiv_2402_18356.PortReg`: index type `Fin N → Fin d` for an `N`-port `d`-dim register.
* `Papers.arxiv_2402_18356.tensorFamily`: `N`-fold tensor product `⨂_{i=1}^N A_i` on `PortReg`.
* `Papers.arxiv_2402_18356.portTraceOut`: partial trace `Tr_{A B_{\bar{x}}}` keeping port `B_x`.
* `Papers.arxiv_2402_18356.eprResourceVec` / `eprResourceState`: `N` maximally entangled qudits.
* `Papers.arxiv_2402_18356.ProbabilisticPBT` (`alg:prob_pbt`) and
  `DeterministicPBT` (`alg:det_pbt`): Port-Based Teleportation protocols.
* `Papers.arxiv_2402_18356.ProbabilisticPBSP` (`alg:prob_pbsp`) and
  `DeterministicPBSP` (`alg:det_pbsp`): Port-Based State Preparation protocols.
* `Papers.arxiv_2402_18356.worstCaseCQMapFidelity` (`main.tex:474`): worst-case fidelity of a
  classical-to-quantum state preparation map.

## Main results

* `Papers.arxiv_2402_18356.prob_pbsp_existence` (`thm:prob_existence_pbsp`, `main.tex:506-535`):
  existence of a `(d, N, p)` probabilistic PBSP protocol with `p = 1 - (1 - 1/d)^N`.
* `Papers.arxiv_2402_18356.det_pbsp_existence` (`thm:fid_existence_pbsp`, `main.tex:539-566`):
  existence of a `(d, N, F)` deterministic PBSP protocol with `F_wc = 1 - (1 - 1/d)^N`.
-/

public section

namespace Papers.arxiv_2402_18356

open Matrix Finset
open Cslib.Quantum
open scoped MatrixOrder ComplexOrder Kronecker

/-! ### Multi-Port Tensor Calculus -/

/-- Basis index type `Fin N → Fin d` for `N` qudit registers of local dimension `d`. -/
abbrev PortReg (d N : ℕ) :=
  Fin N → Fin d

/-- The `N`-fold tensor product `⨂_{i : Fin N} A_i` acting on `ℂ^{Fin N → Fin d}`. -/
def tensorFamily {d N : ℕ} (A : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (PortReg d N) (PortReg d N) ℂ :=
  Matrix.of fun u v ↦ ∏ i : Fin N, A i (u i) (v i)

/-- Entrywise evaluation of `tensorFamily`. -/
@[simp] theorem tensorFamily_apply {d N : ℕ} (A : Fin N → Matrix (Fin d) (Fin d) ℂ)
    (u v : PortReg d N) :
    tensorFamily A u v = ∏ i : Fin N, A i (u i) (v i) := by
  rfl

/-- Multiplication of `N`-fold tensor products acts port-wise. -/
theorem tensorFamily_mul {d N : ℕ} (A B : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    tensorFamily A * tensorFamily B = tensorFamily fun i ↦ A i * B i := by
  ext u v
  simp only [Matrix.mul_apply, tensorFamily_apply]
  have hprod : ∀ w : PortReg d N,
      (∏ i : Fin N, A i (u i) (w i)) * (∏ i : Fin N, B i (w i) (v i)) =
        ∏ i : Fin N, (A i (u i) (w i) * B i (w i) (v i)) := fun w ↦ by
    rw [← Finset.prod_mul_distrib]
  simp_rw [hprod]
  exact (Fintype.prod_sum fun i c ↦ A i (u i) c * B i c (v i)).symm

/-- Conjugate transpose of an `N`-fold tensor product acts port-wise. -/
theorem tensorFamily_conjTranspose {d N : ℕ} (A : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    (tensorFamily A)ᴴ = tensorFamily fun i ↦ (A i)ᴴ := by
  ext u v
  simp only [conjTranspose_apply, tensorFamily_apply, star_prod]

/-- The `N`-fold tensor product of identity matrices is the identity matrix. -/
theorem tensorFamily_one {d N : ℕ} :
    tensorFamily (fun _ : Fin N ↦ (1 : Matrix (Fin d) (Fin d) ℂ)) = 1 := by
  ext u v
  simp only [tensorFamily_apply, Matrix.one_apply]
  by_cases h : u = v
  · subst h; simp
  · simp only [h, ↓reduceIte]
    obtain ⟨i, hi⟩ : ∃ i : Fin N, u i ≠ v i := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- The trace of an `N`-fold tensor product is the product of the individual traces. -/
theorem tensorFamily_trace {d N : ℕ} (A : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    (tensorFamily A).trace = ∏ i : Fin N, (A i).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, tensorFamily_apply]
  exact (Fintype.prod_sum fun i c ↦ A i c c).symm

/-- An `N`-fold tensor product of positive semidefinite matrices is positive semidefinite. -/
theorem posSemidef_tensorFamily {d N : ℕ} {A : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ i, (A i).PosSemidef) :
    (tensorFamily A).PosSemidef := by
  have hex : ∀ i : Fin N, ∃ L : Matrix (Fin d) (Fin d) ℂ, A i = Lᴴ * L := fun i ↦ by
    obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hA i).nonneg
    exact ⟨L, by rwa [Matrix.star_eq_conjTranspose] at hL⟩
  choose L hL using hex
  have hfact : tensorFamily A = (tensorFamily L)ᴴ * tensorFamily L := by
    rw [tensorFamily_conjTranspose, tensorFamily_mul]
    congr 1; funext i; exact hL i
  rw [hfact]
  exact posSemidef_conjTranspose_mul_self (tensorFamily L)

/-- Loewner monotonicity of `N`-fold tensor products of positive semidefinite matrices. -/
theorem posSemidef_sub_tensorFamily {d : ℕ} :
    ∀ {N : ℕ} {A B : Fin N → Matrix (Fin d) (Fin d) ℂ},
      (∀ i, (A i).PosSemidef) → (∀ i, (B i).PosSemidef) →
      (∀ i, (B i - A i).PosSemidef) →
      (tensorFamily B - tensorFamily A).PosSemidef
  | 0, A, B, _, _, _ => by
    have heq : tensorFamily B - tensorFamily A = 0 := by
      ext u v; simp [tensorFamily_apply]
    rw [heq]
    exact Matrix.PosSemidef.zero
  | n + 1, A, B, hA, hB, hAB => by
    let A' : Fin n → Matrix (Fin d) (Fin d) ℂ := fun i ↦ A i.succ
    let B' : Fin n → Matrix (Fin d) (Fin d) ℂ := fun i ↦ B i.succ
    have ih := posSemidef_sub_tensorFamily (fun i ↦ hA i.succ) (fun i ↦ hB i.succ)
      (fun i ↦ hAB i.succ)
    let e : PortReg d (n + 1) ≃ Fin d × PortReg d n := (Fin.consEquiv fun _ ↦ Fin d).symm
    have hsplit (C : Fin (n + 1) → Matrix (Fin d) (Fin d) ℂ) :
        tensorFamily C = (C 0 ⊗ₖ tensorFamily (fun i : Fin n ↦ C i.succ)).submatrix e e := by
      ext u v
      simp only [tensorFamily_apply, submatrix_apply, kroneckerMap_apply, Fin.prod_univ_succ]
      rfl
    have hdiff : tensorFamily B - tensorFamily A =
        (((B 0 - A 0) ⊗ₖ tensorFamily B') +
          (A 0 ⊗ₖ (tensorFamily B' - tensorFamily A'))).submatrix e e := by
      rw [hsplit B, hsplit A]
      ext u v
      simp only [Matrix.sub_apply, Matrix.add_apply, submatrix_apply, kroneckerMap_apply,
        A', B']
      ring
    rw [hdiff]
    exact (((hAB 0).kronecker (posSemidef_tensorFamily fun i ↦ hB i.succ)).add
      ((hA 0).kronecker ih)).submatrix e

/-- Tensor product of unitaries is unitary. -/
theorem tensorFamily_mem_unitaryGroup {d N : ℕ} {U : Fin N → Matrix (Fin d) (Fin d) ℂ}
    (hU : ∀ i, U i ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    tensorFamily U ∈ Matrix.unitaryGroup (PortReg d N) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  rw [Matrix.star_eq_conjTranspose, tensorFamily_conjTranspose, tensorFamily_mul]
  have h1 : (fun i : Fin N ↦ (U i)ᴴ * U i) = fun _ ↦ (1 : Matrix (Fin d) (Fin d) ℂ) := by
    funext i
    exact (Matrix.mem_unitaryGroup_iff').mp (hU i)
  rw [h1, tensorFamily_one]

/-- Expanding the `N`-fold tensor power of a sum `P + Q` over subsets `S ⊆ Fin N`. -/
theorem sum_tensorFamily_subsets {d N : ℕ} (P Q : Matrix (Fin d) (Fin d) ℂ) :
    (∑ S : Finset (Fin N), tensorFamily fun i ↦ if i ∈ S then P else Q) =
      tensorFamily fun _ : Fin N ↦ P + Q := by
  ext u v
  simp only [Matrix.sum_apply, tensorFamily_apply, Matrix.add_apply]
  rw [Finset.prod_add]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  have hite : ∀ i : Fin N, (if i ∈ S then P else Q) (u i) (v i) =
      if i ∈ S then P (u i) (v i) else Q (u i) (v i) := fun i ↦ by split_ifs <;> rfl
  simp_rw [hite]
  rw [← Finset.prod_mul_prod_compl S (fun i ↦ if i ∈ S then P (u i) (v i) else Q (u i) (v i))]
  congr 1
  · exact Finset.prod_congr rfl fun i hi ↦ by simp [hi]
  · refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hni : i ∉ S := (Finset.mem_sdiff.mp hi).2
    simp [hni]

/-- Helper: finite sums pull out of the left factor of a Kronecker product. -/
private theorem sum_kronecker_left {α m n : Type*} (s : Finset α)
    (A : α → Matrix m m ℂ) (B : Matrix n n ℂ) :
    (∑ a ∈ s, A a) ⊗ₖ B = ∑ a ∈ s, A a ⊗ₖ B := by
  classical
  induction s using Finset.induction_on with
  | empty => ext ⟨i, k⟩ ⟨j, l⟩; simp [kroneckerMap_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Matrix.add_kronecker, ih]

/-! ### Port Extraction Channel `Tr_{A B_{\bar{x}}}` -/

/-- Partial trace `Tr_{A B_{\bar{x}}}` extracting Bob's port `B_x` from a bipartite operator on
`AB = (Fin N → Fin d) × (Fin N → Fin d)`. -/
def portTraceOut {d N : ℕ} (x : Fin N)
    (ρ : Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ) :
    Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun b₁ b₂ ↦
    ∑ a : PortReg d N, ∑ w : PortReg d N,
      if w x = b₁ then ρ (a, w) (a, Function.update w x b₂) else 0

/-- Entrywise evaluation of `portTraceOut`. -/
theorem portTraceOut_apply {d N : ℕ} (x : Fin N)
    (ρ : Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ) (b₁ b₂ : Fin d) :
    portTraceOut x ρ b₁ b₂ =
      ∑ a : PortReg d N, ∑ w : PortReg d N,
        if w x = b₁ then ρ (a, w) (a, Function.update w x b₂) else 0 := by
  rfl

/-- `portTraceOut x` is additive. -/
theorem portTraceOut_add {d N : ℕ} (x : Fin N)
    (ρ σ : Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ) :
    portTraceOut x (ρ + σ) = portTraceOut x ρ + portTraceOut x σ := by
  ext b₁ b₂
  simp only [portTraceOut_apply, Matrix.add_apply, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs <;> simp

/-- `portTraceOut x` commutes with finite sums. -/
theorem portTraceOut_sum {d N : ℕ} {α : Type*} (s : Finset α) (x : Fin N)
    (f : α → Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ) :
    portTraceOut x (∑ a ∈ s, f a) = ∑ a ∈ s, portTraceOut x (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => ext b₁ b₂; simp [portTraceOut_apply]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, portTraceOut_add, ih]

/-- `portTraceOut x` preserves scalar multiplication. -/
theorem portTraceOut_smul {d N : ℕ} (x : Fin N) (c : ℂ)
    (ρ : Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ) :
    portTraceOut x (c • ρ) = c • portTraceOut x ρ := by
  ext b₁ b₂
  simp only [portTraceOut_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
  split_ifs <;> simp

/-- `portTraceOut x` preserves trace. -/
theorem trace_portTraceOut {d N : ℕ} (x : Fin N)
    (ρ : Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ) :
    (portTraceOut x ρ).trace = ρ.trace := by
  simp only [Matrix.trace, Matrix.diag_apply, portTraceOut_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  rw [Finset.sum_eq_single (w x)]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- Equivalence isolating port `x` from the remaining `N - 1` ports of `PortReg d N`. -/
def portSplitEquiv {d N : ℕ} (x : Fin N) :
    PortReg d N ≃ ({i : Fin N // i ≠ x} → Fin d) × Fin d where
  toFun w := (fun j ↦ w j.1, w x)
  invFun p := fun i ↦ if h : i = x then p.2 else p.1 ⟨i, h⟩
  left_inv w := by
    funext i
    by_cases h : i = x
    · subst h; simp
    · simp [h]
  right_inv p := by
    rcases p with ⟨r, b⟩
    ext i
    · simp [i.2]
    · simp

/-- `portTraceOut x` coincides with `Cslib.Quantum.partialTraceLeft` after splitting off port `x`.
-/
theorem portTraceOut_eq_partialTraceLeft {d N : ℕ} (x : Fin N)
    (ρ : Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ) :
    let e : (PortReg d N × ({i : Fin N // i ≠ x} → Fin d)) × Fin d ≃
        PortReg d N × PortReg d N :=
      (Equiv.prodAssoc (PortReg d N) ({i : Fin N // i ≠ x} → Fin d) (Fin d)).trans
        ((Equiv.refl (PortReg d N)).prodCongr (portSplitEquiv x).symm)
    portTraceOut x ρ = partialTraceLeft (ρ.submatrix e e) := by
  intro e
  ext b₁ b₂
  rw [portTraceOut_apply, partialTraceLeft_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  let f : ({i : Fin N // i ≠ x} → Fin d) → PortReg d N := fun r ↦ (portSplitEquiv x).symm (r, b₁)
  have hf_eq (r : {i : Fin N // i ≠ x} → Fin d) :
      Function.update (f r) x b₂ = (portSplitEquiv x).symm (r, b₂) := by
    funext i
    by_cases h : i = x
    · subst h; simp [f, portSplitEquiv]
    · simp [f, portSplitEquiv, h]
  rw [← (portSplitEquiv x).symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single b₁]
  · simp only [portSplitEquiv, Equiv.coe_fn_symm_mk, dite_true, ↓reduceIte, submatrix_apply, e,
      Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply, Equiv.refl_apply,
      Prod.map_apply]
    congr 1
    exact Prod.ext rfl (hf_eq r)
  · intro b _ hb
    simp [portSplitEquiv, hb]
  · simp

/-- `portTraceOut x` preserves positive semidefiniteness. -/
theorem posSemidef_portTraceOut {d N : ℕ} (x : Fin N)
    {ρ : Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ}
    (hρ : ρ.PosSemidef) :
    (portTraceOut x ρ).PosSemidef := by
  rw [portTraceOut_eq_partialTraceLeft x ρ]
  exact posSemidef_partialTraceLeft (hρ.submatrix _)

/-- `portTraceOut x` as a CPTP `QuantumChannel`. -/
def portTraceOutChannel (d N : ℕ) (x : Fin N) :
    QuantumChannel (PortReg d N × PortReg d N) (Fin d) :=
  let e : (PortReg d N × ({i : Fin N // i ≠ x} → Fin d)) × Fin d ≃
      PortReg d N × PortReg d N :=
    (Equiv.prodAssoc (PortReg d N) ({i : Fin N // i ≠ x} → Fin d) (Fin d)).trans
      ((Equiv.refl (PortReg d N)).prodCongr (portSplitEquiv x).symm)
  let U : Matrix ((PortReg d N × ({i : Fin N // i ≠ x} → Fin d)) × Fin d)
      (PortReg d N × PortReg d N) ℂ :=
    Matrix.of fun p q ↦ if e p = q then 1 else 0
  have hU : Uᴴ * U = 1 := by
    ext q₁ q₂
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, U, Matrix.of_apply]
    rw [Finset.sum_eq_single (e.symm q₁)]
    · by_cases h : q₁ = q₂ <;> simp [h]
    · intro p _ hp
      have hne : e p ≠ q₁ := fun h ↦ hp (by rw [← h, Equiv.symm_apply_apply])
      simp [hne]
    · simp
  let iso : QuantumChannel (PortReg d N × PortReg d N)
      ((PortReg d N × ({i : Fin N // i ≠ x} → Fin d)) × Fin d) :=
    QuantumChannel.ofKraus {()} (fun _ ↦ U) (by rw [Finset.sum_singleton]; exact hU)
  QuantumChannel.partialTraceLeft.comp iso

/-- `portTraceOutChannel d N x` agrees with `portTraceOut x`. -/
@[simp] theorem portTraceOutChannel_apply (d N : ℕ) (x : Fin N)
    (ρ : Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ) :
    portTraceOutChannel d N x ρ = portTraceOut x ρ := by
  rw [portTraceOut_eq_partialTraceLeft x ρ]
  simp only [portTraceOutChannel, QuantumChannel.comp_apply,
    QuantumChannel.partialTraceLeft_apply, QuantumChannel.ofKraus_apply, Finset.sum_singleton]
  congr 1
  let e : (PortReg d N × ({i : Fin N // i ≠ x} → Fin d)) × Fin d ≃
      PortReg d N × PortReg d N :=
    (Equiv.prodAssoc (PortReg d N) ({i : Fin N // i ≠ x} → Fin d) (Fin d)).trans
      ((Equiv.refl (PortReg d N)).prodCongr (portSplitEquiv x).symm)
  let U : Matrix ((PortReg d N × ({i : Fin N // i ≠ x} → Fin d)) × Fin d)
      (PortReg d N × PortReg d N) ℂ :=
    Matrix.of fun p q ↦ if e p = q then 1 else 0
  change U * ρ * Uᴴ = ρ.submatrix e e
  ext p₁ p₂
  simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, U, Matrix.of_apply]
  rw [Finset.sum_eq_single (e p₂)]
  · rw [Finset.sum_eq_single (e p₁)]
    · simp
    · intro q _ hq; simp [Ne.symm hq]
    · simp
  · intro q _ hq
    simp [Ne.symm hq]
  · simp

/-- Helper: trace pairing for `partialTraceLeft`:
`Tr(X * partialTraceLeft A) = Tr((1 ⊗ₖ X) * A)`. -/
private theorem trace_mul_partialTraceLeft {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (X : Matrix κ κ ℂ) (A : Matrix (ι × κ) (ι × κ) ℂ) :
    (X * partialTraceLeft A).trace = (((1 : Matrix ι ι ℂ) ⊗ₖ X) * A).trace := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, partialTraceLeft_apply,
    Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply, ite_mul, one_mul, zero_mul,
    Finset.mul_sum]
  have hrhs (i : ι) (k₁ : κ) :
      (∑ i' : ι, ∑ k₂ : κ, if i = i' then X k₁ k₂ * A (i', k₂) (i, k₁) else 0) =
      ∑ k₂ : κ, X k₁ k₂ * A (i, k₂) (i, k₁) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro i' _ hi'; exact Finset.sum_eq_zero fun k₂ _ ↦ by simp [Ne.symm hi']
    · simp
  simp_rw [hrhs]
  conv_lhs =>
    arg 2; ext k₁
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- **Trace pairing for `portTraceOut`**: for any single-port observable `X` and bipartite matrix
`ρ`, `Tr(X * Tr_{A B_{\bar{x}}}(ρ)) = Tr((I_A ⊗ (I_{B_{\bar{x}}} ⊗ X_{B_x})) * ρ)`. -/
theorem trace_mul_portTraceOut {d N : ℕ} (x : Fin N) (X : Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ) :
    (X * portTraceOut x ρ).trace =
      (((1 : Matrix (PortReg d N) (PortReg d N) ℂ) ⊗ₖ
        tensorFamily fun i ↦ if i = x then X else 1) * ρ).trace := by
  let e : (PortReg d N × ({i : Fin N // i ≠ x} → Fin d)) × Fin d ≃
      PortReg d N × PortReg d N :=
    (Equiv.prodAssoc (PortReg d N) ({i : Fin N // i ≠ x} → Fin d) (Fin d)).trans
      ((Equiv.refl (PortReg d N)).prodCongr (portSplitEquiv x).symm)
  rw [portTraceOut_eq_partialTraceLeft x ρ, trace_mul_partialTraceLeft]
  have hobs : (((1 : Matrix (PortReg d N) (PortReg d N) ℂ) ⊗ₖ
        tensorFamily fun i ↦ if i = x then X else 1)).submatrix e e =
      (1 : Matrix (PortReg d N × ({i : Fin N // i ≠ x} → Fin d))
        (PortReg d N × ({i : Fin N // i ≠ x} → Fin d)) ℂ) ⊗ₖ X := by
    ext ⟨⟨a₁, r₁⟩, b₁⟩ ⟨⟨a₂, r₂⟩, b₂⟩
    simp only [submatrix_apply, e, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply,
      Equiv.refl_apply, Prod.map_apply, kroneckerMap_apply, Matrix.one_apply,
      tensorFamily_apply]
    by_cases ha : a₁ = a₂
    · subst ha
      simp only [↓reduceIte, one_mul, Prod.mk.injEq, true_and]
      by_cases hr : r₁ = r₂
      · subst hr
        simp only [↓reduceIte, one_mul]
        rw [Finset.prod_eq_single x]
        · simp [portSplitEquiv]
        · intro i _ hix; simp [portSplitEquiv, hix, Matrix.one_apply]
        · simp
      · simp only [hr, ↓reduceIte, zero_mul]
        have ⟨j, hj⟩ : ∃ j : {i : Fin N // i ≠ x}, r₁ j ≠ r₂ j := by
          by_contra hall; push Not at hall; exact hr (funext hall)
        exact Finset.prod_eq_zero (Finset.mem_univ j.1) (by
          simp [portSplitEquiv, j.2, hj])
    · simp [ha]
  change (((1 : Matrix (PortReg d N × ({i : Fin N // i ≠ x} → Fin d))
      (PortReg d N × ({i : Fin N // i ≠ x} → Fin d)) ℂ) ⊗ₖ X) * ρ.submatrix e e).trace = _
  rw [← hobs, Matrix.submatrix_mul_equiv _ _ _ e]
  exact e.sum_comp fun p ↦
    (((1 : Matrix (PortReg d N) (PortReg d N) ℂ) ⊗ₖ
      tensorFamily fun i ↦ if i = x then X else 1) * ρ) p p

/-- Helper: `partialTraceLeft` commutes with product conjugation `(V ⊗ₖ U) σ (V ⊗ₖ U)ᴴ` when
`Vᴴ * V = 1`. -/
private theorem partialTraceLeft_conj_kronecker {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] {V : Matrix ι ι ℂ} (hV : Vᴴ * V = 1) (U : Matrix κ κ ℂ)
    (σ : Matrix (ι × κ) (ι × κ) ℂ) :
    partialTraceLeft ((V ⊗ₖ U) * σ * (V ⊗ₖ U)ᴴ) = U * partialTraceLeft σ * Uᴴ := by
  ext k₁ k₂
  simp only [partialTraceLeft_apply, Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, star_mul']
  have h1 (i : ι) (i₂ : ι) (j₂ : κ) :
      (∑ i₁ : ι, ∑ j₁ : κ, V i i₁ * U k₁ j₁ * σ (i₁, j₁) (i₂, j₂)) *
        (star (V i i₂) * star (U k₂ j₂)) =
      ∑ i₁ : ι, ∑ j₁ : κ,
        (star (V i i₂) * V i i₁) * (U k₁ j₁ * σ (i₁, j₁) (i₂, j₂) * star (U k₂ j₂)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i₁ _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ ↦ by ring
  simp_rw [h1]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext i₂
    rw [Finset.sum_comm]
    arg 2; ext j₂
    rw [Finset.sum_comm]
    arg 2; ext i₁
    rw [Finset.sum_comm]
  have horth (i₁ i₂ : ι) : (∑ i : ι, star (V i i₂) * V i i₁) = if i₂ = i₁ then 1 else 0 := by
    have h := congrFun (congrFun hV i₂) i₁
    simpa only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply] using h
  have hcollapse (i₂ : ι) (j₂ : κ) (i₁ : ι) (j₁ : κ) :
      (∑ i : ι, (star (V i i₂) * V i i₁) * (U k₁ j₁ * σ (i₁, j₁) (i₂, j₂) * star (U k₂ j₂))) =
      (if i₂ = i₁ then 1 else 0) * (U k₁ j₁ * σ (i₁, j₁) (i₂, j₂) * star (U k₂ j₂)) := by
    rw [← Finset.sum_mul, horth]
  simp_rw [hcollapse]
  have hsum_i₁ (i₂ : ι) (j₂ : κ) :
      (∑ i₁ : ι, ∑ j₁ : κ,
        (if i₂ = i₁ then (1 : ℂ) else 0) * (U k₁ j₁ * σ (i₁, j₁) (i₂, j₂) * star (U k₂ j₂))) =
      ∑ j₁ : κ, U k₁ j₁ * σ (i₂, j₁) (i₂, j₂) * star (U k₂ j₂) := by
    rw [Finset.sum_eq_single i₂]
    · simp
    · intro i₁ _ hi₁; exact Finset.sum_eq_zero fun j₁ _ ↦ by simp [Ne.symm hi₁]
    · simp
  simp_rw [hsum_i₁]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₂ _ ↦ ?_
  rw [Finset.sum_comm]

/-- **Unitary covariance of `portTraceOut`**: applying `I_A ⊗ U^{⊗N}` to the resource commutes
with Alice's local operator `M ⊗ I_B` and pulls `U (·) Uᴴ` outside `portTraceOut x`. -/
theorem portTraceOut_conj_unitary_ports {d N : ℕ} (x : Fin N)
    (U : Matrix.unitaryGroup (Fin d) ℂ)
    (M : Matrix (PortReg d N) (PortReg d N) ℂ)
    (ρ : Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ) :
    let UN : Matrix (PortReg d N) (PortReg d N) ℂ :=
      tensorFamily fun _ : Fin N ↦ (U : Matrix (Fin d) (Fin d) ℂ)
    portTraceOut x ((M ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ)) *
        (((1 : Matrix (PortReg d N) (PortReg d N) ℂ) ⊗ₖ UN) * ρ *
          ((1 : Matrix (PortReg d N) (PortReg d N) ℂ) ⊗ₖ UN)ᴴ)) =
      (U : Matrix (Fin d) (Fin d) ℂ) *
        portTraceOut x ((M ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ)) * ρ) *
        (U : Matrix (Fin d) (Fin d) ℂ)ᴴ := by
  intro UN
  have hcomm : (M ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ)) *
      (((1 : Matrix (PortReg d N) (PortReg d N) ℂ) ⊗ₖ UN) * ρ *
        ((1 : Matrix (PortReg d N) (PortReg d N) ℂ) ⊗ₖ UN)ᴴ) =
      ((1 : Matrix (PortReg d N) (PortReg d N) ℂ) ⊗ₖ UN) *
        ((M ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ)) * ρ) *
        ((1 : Matrix (PortReg d N) (PortReg d N) ℂ) ⊗ₖ UN)ᴴ := by
    simp only [← Matrix.mul_assoc]
    congr 2
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hcomm, portTraceOut_eq_partialTraceLeft x, portTraceOut_eq_partialTraceLeft x]
  let e : (PortReg d N × ({i : Fin N // i ≠ x} → Fin d)) × Fin d ≃
      PortReg d N × PortReg d N :=
    (Equiv.prodAssoc (PortReg d N) ({i : Fin N // i ≠ x} → Fin d) (Fin d)).trans
      ((Equiv.refl (PortReg d N)).prodCongr (portSplitEquiv x).symm)
  let Urest : Matrix ({i : Fin N // i ≠ x} → Fin d) ({i : Fin N // i ≠ x} → Fin d) ℂ :=
    Matrix.of fun r₁ r₂ ↦ ∏ j : {i : Fin N // i ≠ x}, (U : Matrix (Fin d) (Fin d) ℂ) (r₁ j) (r₂ j)
  let V : Matrix (PortReg d N × ({i : Fin N // i ≠ x} → Fin d))
      (PortReg d N × ({i : Fin N // i ≠ x} → Fin d)) ℂ :=
    (1 : Matrix (PortReg d N) (PortReg d N) ℂ) ⊗ₖ Urest
  have hUrest_unit : Urestᴴ * Urest = 1 := by
    ext r₁ r₂
    simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.one_apply, Urest, Matrix.of_apply,
      star_prod]
    have hprod : ∀ r : {i : Fin N // i ≠ x} → Fin d,
        (∏ j : {i : Fin N // i ≠ x}, star ((U : Matrix (Fin d) (Fin d) ℂ) (r j) (r₁ j))) *
          (∏ j : {i : Fin N // i ≠ x}, (U : Matrix (Fin d) (Fin d) ℂ) (r j) (r₂ j)) =
        ∏ j : {i : Fin N // i ≠ x},
          (star ((U : Matrix (Fin d) (Fin d) ℂ) (r j) (r₁ j)) *
            (U : Matrix (Fin d) (Fin d) ℂ) (r j) (r₂ j)) :=
      fun _ ↦ (Finset.prod_mul_distrib).symm
    have hcol (j : {i : Fin N // i ≠ x}) :
        (∑ c : Fin d, star ((U : Matrix (Fin d) (Fin d) ℂ) c (r₁ j)) *
          (U : Matrix (Fin d) (Fin d) ℂ) c (r₂ j)) = if r₁ j = r₂ j then 1 else 0 := by
      have h := congrFun (congrFun ((Matrix.mem_unitaryGroup_iff').mp U.2) (r₁ j)) (r₂ j)
      simpa only [Matrix.star_eq_conjTranspose, Matrix.mul_apply, conjTranspose_apply,
        Matrix.one_apply] using h
    have hprod_sum :
        (∑ r : {i : Fin N // i ≠ x} → Fin d,
          ∏ j : {i : Fin N // i ≠ x},
            (star ((U : Matrix (Fin d) (Fin d) ℂ) (r j) (r₁ j)) *
              (U : Matrix (Fin d) (Fin d) ℂ) (r j) (r₂ j))) =
        ∏ j : {i : Fin N // i ≠ x},
          (∑ c : Fin d, star ((U : Matrix (Fin d) (Fin d) ℂ) c (r₁ j)) *
            (U : Matrix (Fin d) (Fin d) ℂ) c (r₂ j)) :=
      (Fintype.prod_sum fun j c ↦
        star ((U : Matrix (Fin d) (Fin d) ℂ) c (r₁ j)) *
          (U : Matrix (Fin d) (Fin d) ℂ) c (r₂ j)).symm
    simp_rw [hprod]
    rw [hprod_sum]
    simp_rw [hcol]
    by_cases h : r₁ = r₂
    · subst h; simp
    · simp only [h, ↓reduceIte]
      obtain ⟨j, hj⟩ : ∃ j, r₁ j ≠ r₂ j := by
        by_contra hall; push Not at hall; exact h (funext hall)
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp only [hj, ↓reduceIte])
  have hV_unit : Vᴴ * V = 1 := by
    simp only [V, conjTranspose_kronecker, conjTranspose_one, ← Matrix.mul_kronecker_mul,
      Matrix.one_mul, hUrest_unit, Matrix.one_kronecker_one]
  have hsubU : ((1 : Matrix (PortReg d N) (PortReg d N) ℂ) ⊗ₖ UN).submatrix e e =
      V ⊗ₖ (U : Matrix (Fin d) (Fin d) ℂ) := by
    ext ⟨⟨a₁, r₁⟩, b₁⟩ ⟨⟨a₂, r₂⟩, b₂⟩
    simp only [submatrix_apply, e, Equiv.trans_apply, Equiv.prodAssoc_apply, Equiv.prodCongr_apply,
      Equiv.refl_apply, Prod.map_apply, kroneckerMap_apply, V, Urest, Matrix.of_apply,
      UN, tensorFamily_apply]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
    simp only [portSplitEquiv, Equiv.coe_fn_symm_mk, dite_true]
    have hrest :
        (∏ i ∈ Finset.univ.erase x,
          (U : Matrix (Fin d) (Fin d) ℂ)
            (if h : i = x then b₁ else r₁ ⟨i, h⟩) (if h : i = x then b₂ else r₂ ⟨i, h⟩)) =
        ∏ j : {i : Fin N // i ≠ x}, (U : Matrix (Fin d) (Fin d) ℂ) (r₁ j) (r₂ j) := by
      refine Finset.prod_bij (fun i hi ↦ ⟨i, (Finset.mem_erase.mp hi).1⟩)
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ congrArg Subtype.val h)
        (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
        (fun i hi ↦ ?_)
      have hix : i ≠ x := (Finset.mem_erase.mp hi).1
      simp [hix]
    rw [hrest]
    ring
  have hrew :
      (((1 : Matrix (PortReg d N) (PortReg d N) ℂ) ⊗ₖ UN) *
        ((M ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ)) * ρ) *
        ((1 : Matrix (PortReg d N) (PortReg d N) ℂ) ⊗ₖ UN)ᴴ).submatrix e e =
      (V ⊗ₖ (U : Matrix (Fin d) (Fin d) ℂ)) *
        (((M ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ)) * ρ).submatrix e e) *
        (V ⊗ₖ (U : Matrix (Fin d) (Fin d) ℂ))ᴴ := by
    rw [← hsubU, Matrix.conjTranspose_submatrix, Matrix.submatrix_mul_equiv _ _ _ e,
      Matrix.submatrix_mul_equiv _ _ _ e]
  change partialTraceLeft
      ((((1 : Matrix (PortReg d N) (PortReg d N) ℂ) ⊗ₖ UN) *
        ((M ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ)) * ρ) *
        ((1 : Matrix (PortReg d N) (PortReg d N) ℂ) ⊗ₖ UN)ᴴ).submatrix e e) =
    (U : Matrix (Fin d) (Fin d) ℂ) *
      partialTraceLeft (((M ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ)) * ρ).submatrix e e) *
      (U : Matrix (Fin d) (Fin d) ℂ)ᴴ
  rw [hrew, partialTraceLeft_conj_kronecker hV_unit]

/-! ### `N` Independent Maximally Entangled Qudits (`eprResourceState`) -/

/-- Normalized state vector `|ϕ⁺_d⟩^{⊗N} ∈ ℂ^{(Fin N → Fin d) × (Fin N → Fin d)}` of `N`
independent `d`-dimensional maximally entangled pairs. -/
noncomputable def eprResourceVec (d N : ℕ) (hd : 0 < d) :
    UnitVec (PortReg d N × PortReg d N) where
  val := WithLp.toLp 2 fun p ↦
    if p.1 = p.2 then (((Real.sqrt (d : ℝ))⁻¹ ^ N : ℝ) : ℂ) else 0
  norm_eq_one := by
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hsq :
        ‖(WithLp.toLp 2 fun p : PortReg d N × PortReg d N ↦
          if p.1 = p.2 then (((Real.sqrt (d : ℝ))⁻¹ ^ N : ℝ) : ℂ) else 0 :
            EuclideanSpace ℂ (PortReg d N × PortReg d N))‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
      have hinner (u : PortReg d N) :
          (∑ v : PortReg d N,
            ‖if u = v then (((Real.sqrt (d : ℝ))⁻¹ ^ N : ℝ) : ℂ) else 0‖ ^ 2) =
          ((d : ℝ)⁻¹) ^ N := by
        rw [Finset.sum_eq_single u]
        · simp only [↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
          rw [← pow_mul, mul_comm N 2, pow_mul, inv_pow, Real.sq_sqrt hd_pos.le]
        · intro v _ hv; simp [Ne.symm hv]
        · simp
      simp_rw [hinner]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, inv_pow, mul_inv_cancel₀ (pow_ne_zero N hd_pos.ne')]
    have hnn : 0 ≤ ‖(WithLp.toLp 2 fun p : PortReg d N × PortReg d N ↦
        if p.1 = p.2 then (((Real.sqrt (d : ℝ))⁻¹ ^ N : ℝ) : ℂ) else 0 :
          EuclideanSpace ℂ (PortReg d N × PortReg d N))‖ := norm_nonneg _
    nlinarith

/-- Density matrix `(|ϕ⁺_d⟩⟨ϕ⁺_d|)^{⊗N}` of `N` independent maximally entangled qudits. -/
noncomputable def eprResourceState (d N : ℕ) (hd : 0 < d) :
    Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ :=
  (eprResourceVec d N hd).pureState

/-- `eprResourceState d N hd` is the pure state of `eprResourceVec d N hd`. -/
theorem eprResourceState_eq_pureState (d N : ℕ) (hd : 0 < d) :
    eprResourceState d N hd = (eprResourceVec d N hd).pureState := by
  rfl

/-- `eprResourceState d N hd` is a valid density matrix. -/
theorem isDensityMatrix_eprResourceState (d N : ℕ) (hd : 0 < d) :
    IsDensityMatrix (eprResourceState d N hd) :=
  (eprResourceVec d N hd).isDensityMatrix_pureState

/-- Entrywise formula for `eprResourceState d N hd`. -/
theorem eprResourceState_apply (d N : ℕ) (hd : 0 < d)
    (u₁ v₁ u₂ v₂ : PortReg d N) :
    eprResourceState d N hd (u₁, v₁) (u₂, v₂) =
      if u₁ = v₁ ∧ u₂ = v₂ then ((d : ℂ)⁻¹) ^ N else 0 := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [eprResourceState, UnitVec.pureState_apply]
  change (if u₁ = v₁ then (((Real.sqrt (d : ℝ))⁻¹ ^ N : ℝ) : ℂ) else 0) *
      star (if u₂ = v₂ then (((Real.sqrt (d : ℝ))⁻¹ ^ N : ℝ) : ℂ) else 0) = _
  by_cases h1 : u₁ = v₁ <;> by_cases h2 : u₂ = v₂
  · simp only [h1, h2, and_self, ↓reduceIte, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← sq, ← pow_mul, mul_comm N 2, pow_mul, inv_pow,
      Real.sq_sqrt hd_pos.le]
    push_cast
    rfl
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-- **Master formula for local measurements on `N` EPR pairs** (`main.tex:515-516` generalized):
`Tr_{A B_{\bar{x}}}((⨂_i A_i ⊗ I_B) (|ϕ⁺_d⟩⟨ϕ⁺_d|)^{⊗N}) = (∏_{i ≠ x} Tr(A_i)/d) • (1/d) • A_xᵀ`. -/
theorem portTraceOut_tensorFamily_eprResourceState {d N : ℕ} (hd : 0 < d) (x : Fin N)
    (A : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    portTraceOut x ((tensorFamily A ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ)) *
        eprResourceState d N hd) =
      ((∏ i ∈ Finset.univ.erase x, (A i).trace / (d : ℂ)) * (d : ℂ)⁻¹) • (A x)ᵀ := by
  ext b₁ b₂
  simp only [portTraceOut_apply, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply,
    Matrix.one_apply, tensorFamily_apply, eprResourceState_apply, Matrix.smul_apply,
    transpose_apply, smul_eq_mul]
  have hinner (a w : PortReg d N) :
      (∑ a' : PortReg d N, ∑ w' : PortReg d N,
        (∏ i : Fin N, A i (a i) (a' i)) * (if w = w' then 1 else 0) *
          if a' = w' ∧ a = Function.update w x b₂ then ((d : ℂ)⁻¹) ^ N else 0) =
      if a = Function.update w x b₂ then
        (∏ i : Fin N, A i (a i) (w i)) * ((d : ℂ)⁻¹) ^ N
      else 0 := by
    rw [Finset.sum_eq_single w]
    · rw [Finset.sum_eq_single w]
      · by_cases h : a = Function.update w x b₂ <;> simp [h]
      · intro w' _ hw'; simp [Ne.symm hw']
      · simp
    · intro a' _ ha'
      exact Finset.sum_eq_zero fun w' _ ↦ by
        by_cases hww' : w = w'
        · subst hww'; simp [ha']
        · simp [hww']
    · simp
  simp_rw [hinner]
  rw [Finset.sum_comm]
  have hsum_a (w : PortReg d N) :
      (∑ a : PortReg d N,
        if w x = b₁ then
          if a = Function.update w x b₂ then
            (∏ i : Fin N, A i (a i) (w i)) * ((d : ℂ)⁻¹) ^ N
          else 0
        else 0) =
      if w x = b₁ then
        (∏ i : Fin N, A i (Function.update w x b₂ i) (w i)) * ((d : ℂ)⁻¹) ^ N
      else 0 := by
    by_cases hwx : w x = b₁
    · simp only [hwx, ↓reduceIte]
      rw [Finset.sum_eq_single (Function.update w x b₂)]
      · simp
      · intro a _ ha; simp [ha]
      · simp
    · simp [hwx]
  simp_rw [hsum_a]
  rw [← (portSplitEquiv x).symm.sum_comp, Fintype.sum_prod_type]
  have hsplit (r : {i : Fin N // i ≠ x} → Fin d) :
      (∑ b : Fin d,
        if (portSplitEquiv x).symm (r, b) x = b₁ then
          (∏ i : Fin N,
            A i (Function.update ((portSplitEquiv x).symm (r, b)) x b₂ i)
              ((portSplitEquiv x).symm (r, b) i)) * ((d : ℂ)⁻¹) ^ N
        else 0) =
      (∏ j : {i : Fin N // i ≠ x}, A j.1 (r j) (r j)) * (A x b₂ b₁ * ((d : ℂ)⁻¹) ^ N) := by
    rw [Finset.sum_eq_single b₁]
    · simp only [portSplitEquiv, Equiv.coe_fn_symm_mk, dite_true, ↓reduceIte]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ x)]
      simp only [Function.update_self, dite_true]
      have hrest :
          (∏ i ∈ Finset.univ.erase x,
            A i (Function.update (fun i ↦ if h : i = x then b₁ else r ⟨i, h⟩) x b₂ i)
              (if h : i = x then b₁ else r ⟨i, h⟩)) =
          ∏ j : {i : Fin N // i ≠ x}, A j.1 (r j) (r j) := by
        refine Finset.prod_bij (fun i hi ↦ ⟨i, (Finset.mem_erase.mp hi).1⟩)
          (fun _ _ ↦ Finset.mem_univ _)
          (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun j _ ↦ ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
          (fun i hi ↦ ?_)
        have hix : i ≠ x := (Finset.mem_erase.mp hi).1
        simp [hix]
      rw [hrest]
      ring
    · intro b _ hb; simp [portSplitEquiv, hb]
    · simp
  have hprod_sum :
      (∑ r : {i : Fin N // i ≠ x} → Fin d,
        ∏ j : {i : Fin N // i ≠ x}, A j.1 (r j) (r j)) =
      ∏ j : {i : Fin N // i ≠ x}, ∑ c : Fin d, A j.1 c c :=
    (Fintype.prod_sum fun (j : {i : Fin N // i ≠ x}) (c : Fin d) ↦ A j.1 c c).symm
  simp_rw [hsplit]
  rw [← Finset.sum_mul, hprod_sum]
  have hprod_tr :
      (∏ j : {i : Fin N // i ≠ x}, ∑ c : Fin d, A j.1 c c) =
        ∏ i ∈ Finset.univ.erase x, (A i).trace := by
    refine Finset.prod_bij (fun j _ ↦ j.1)
      (fun j _ ↦ Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun i hi ↦ ⟨⟨i, (Finset.mem_erase.mp hi).1⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ rfl)
  rw [hprod_tr]
  have hcard : (Finset.univ.erase x).card = N - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
  have hdiv :
      (∏ i ∈ Finset.univ.erase x, (A i).trace / (d : ℂ)) =
        (∏ i ∈ Finset.univ.erase x, (A i).trace) * ((d : ℂ)⁻¹) ^ (N - 1) := by
    simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, hcard]
  have hNpos : 1 ≤ N := Nat.succ_le_of_lt x.pos
  have hpow : ((d : ℂ)⁻¹) ^ N = ((d : ℂ)⁻¹) ^ (N - 1) * (d : ℂ)⁻¹ := by
    rw [← pow_succ, Nat.sub_add_cancel hNpos]
  rw [hdiv, hpow]
  ring

/-- Trace of `(tensorFamily A ⊗ I_B) * eprResourceState d N` equals `∏ i, Tr(A_i) / d`. -/
theorem trace_tensorFamily_kronecker_one_eprResourceState {d N : ℕ} (hd : 0 < d)
    (A : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    ((tensorFamily A ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ)) *
        eprResourceState d N hd).trace =
      ∏ i : Fin N, (A i).trace / (d : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, tensorFamily_apply, eprResourceState_apply]
  have hterm (u v : PortReg d N) :
      (∑ a' : PortReg d N, ∑ w' : PortReg d N,
        (∏ i : Fin N, A i (u i) (a' i)) * (if v = w' then 1 else 0) *
          if a' = w' ∧ u = v then ((d : ℂ)⁻¹) ^ N else 0) =
      if u = v then (∏ i : Fin N, A i (u i) (u i)) * ((d : ℂ)⁻¹) ^ N else 0 := by
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, and_true]
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single u]
        · simp
        · intro w' _ hw'; simp [Ne.symm hw']
        · simp
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun w' _ ↦ by
          by_cases huw' : u = w'
          · subst huw'; simp [ha']
          · simp [huw']
      · simp
    · simp only [huv, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  simp_rw [hterm]
  have hsum_v (u : PortReg d N) :
      (∑ v : PortReg d N,
        if u = v then (∏ i : Fin N, A i (u i) (u i)) * ((d : ℂ)⁻¹) ^ N else 0) =
      (∏ i : Fin N, A i (u i) (u i)) * ((d : ℂ)⁻¹) ^ N := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hv; simp [Ne.symm hv]
    · simp
  have hprod_sum :
      (∑ u : PortReg d N, ∏ i : Fin N, A i (u i) (u i)) =
      ∏ i : Fin N, ∑ c : Fin d, A i c c :=
    (Fintype.prod_sum fun i c ↦ A i c c).symm
  simp_rw [hsum_v]
  rw [← Finset.sum_mul, hprod_sum]
  simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-- Trace of `(I_A ⊗ tensorFamily B) * eprResourceState d N` equals `∏ i, Tr(B_i) / d`. -/
theorem trace_one_kronecker_tensorFamily_eprResourceState {d N : ℕ} (hd : 0 < d)
    (B : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    (((1 : Matrix (PortReg d N) (PortReg d N) ℂ) ⊗ₖ tensorFamily B) *
        eprResourceState d N hd).trace =
      ∏ i : Fin N, (B i).trace / (d : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    kroneckerMap_apply, Matrix.one_apply, tensorFamily_apply, eprResourceState_apply]
  have hterm (u v : PortReg d N) :
      (∑ a' : PortReg d N, ∑ w' : PortReg d N,
        (if u = a' then 1 else 0) * (∏ i : Fin N, B i (v i) (w' i)) *
          if a' = w' ∧ u = v then ((d : ℂ)⁻¹) ^ N else 0) =
      if u = v then (∏ i : Fin N, B i (u i) (u i)) * ((d : ℂ)⁻¹) ^ N else 0 := by
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte, and_true]
      rw [Finset.sum_eq_single u]
      · rw [Finset.sum_eq_single u]
        · simp
        · intro w' _ hw'; simp [Ne.symm hw']
        · simp
      · intro a' _ ha'
        exact Finset.sum_eq_zero fun w' _ ↦ by simp [Ne.symm ha']
      · simp
    · simp only [huv, and_false, ↓reduceIte, mul_zero, Finset.sum_const_zero]
  simp_rw [hterm]
  have hsum_v (u : PortReg d N) :
      (∑ v : PortReg d N,
        if u = v then (∏ i : Fin N, B i (u i) (u i)) * ((d : ℂ)⁻¹) ^ N else 0) =
      (∏ i : Fin N, B i (u i) (u i)) * ((d : ℂ)⁻¹) ^ N := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro v _ hv; simp [Ne.symm hv]
    · simp
  have hprod_sum :
      (∑ u : PortReg d N, ∏ i : Fin N, B i (u i) (u i)) =
      ∏ i : Fin N, ∑ c : Fin d, B i c c :=
    (Fintype.prod_sum fun i c ↦ B i c c).symm
  simp_rw [hsum_v]
  rw [← Finset.sum_mul, hprod_sum]
  simp only [div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin]

/-! ### Port-Based Teleportation Protocols (Protocols 1 & 2, Section 2.3) -/

/-- **Protocol 1 (`alg:prob_pbt`, `main.tex:264-279`)**: a `(d, N)` Probabilistic Port-Based
Teleportation protocol with shared bipartite resource on `AB` and an `(N + 1)`-outcome POVM on
`A_0 A` (`none` = abort `x = 0`, `some x` = port `x ∈ Fin N`). -/
@[ext]
structure ProbabilisticPBT (d N : ℕ) where
  /-- Shared bipartite resource state `ρ_{AB}` on `A_1 … A_N B_1 … B_N`. -/
  resource : Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ
  /-- Validity of the resource density matrix. -/
  isDensity_resource : IsDensityMatrix resource
  /-- Alice's `(N + 1)`-outcome POVM on her input register `A_0` and her resource share `A`. -/
  measure : POVM (Option (Fin N)) (Fin d × PortReg d N)

/-- **Protocol 2 (`alg:det_pbt`, `main.tex:284-299`)**: a `(d, N)` Deterministic Port-Based
Teleportation protocol with shared bipartite resource on `AB` and an `N`-outcome POVM on `A_0 A`. -/
@[ext]
structure DeterministicPBT (d N : ℕ) where
  /-- Shared bipartite resource state `ρ_{AB}` on `A_1 … A_N B_1 … B_N`. -/
  resource : Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ
  /-- Validity of the resource density matrix. -/
  isDensity_resource : IsDensityMatrix resource
  /-- Alice's `N`-outcome POVM on her input register `A_0` and her resource share `A`. -/
  measure : POVM (Fin N) (Fin d × PortReg d N)

/-! ### Port-Based State Preparation Protocols (Protocols 3 & 4, Section 3) -/

/-- **Remark 3.1 (`main.tex:474`)**: worst-case fidelity `F_wc(Φ) = inf_{|ψ⟩} F(Φ(ψ), |ψ⟩⟨ψ|)`
of a classical-to-quantum state preparation map `Φ`. -/
noncomputable def worstCaseCQMapFidelity {d : ℕ}
    (Φ : UnitVec (Fin d) → Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sInf { r : ℝ | ∃ ψ : UnitVec (Fin d), r = fidelity (Φ ψ) ψ.pureState }

/-- Lower bound characterization of `worstCaseCQMapFidelity` when `0 < d`. -/
theorem le_worstCaseCQMapFidelity_iff {d : ℕ} (hd : 0 < d)
    (Φ : UnitVec (Fin d) → Matrix (Fin d) (Fin d) ℂ) (F : ℝ) :
    F ≤ worstCaseCQMapFidelity Φ ↔ ∀ ψ : UnitVec (Fin d), F ≤ fidelity (Φ ψ) ψ.pureState := by
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  have hne : { r : ℝ | ∃ ψ : UnitVec (Fin d), r = fidelity (Φ ψ) ψ.pureState }.Nonempty := by
    obtain ⟨ψ₀⟩ := (inferInstance : Nonempty (UnitVec (Fin d)))
    exact ⟨_, ψ₀, rfl⟩
  have hbdd : BddBelow { r : ℝ | ∃ ψ : UnitVec (Fin d), r = fidelity (Φ ψ) ψ.pureState } :=
    ⟨0, by rintro r ⟨ψ, rfl⟩; exact fidelity_nonneg _ _⟩
  rw [worstCaseCQMapFidelity, le_csInf_iff hbdd hne]
  constructor
  · intro h ψ; exact h _ ⟨ψ, rfl⟩
  · rintro h r ⟨ψ, rfl⟩; exact h ψ

/-- Constant-fidelity value of `worstCaseCQMapFidelity`. -/
theorem worstCaseCQMapFidelity_eq_of_const {d : ℕ} (hd : 0 < d)
    (Φ : UnitVec (Fin d) → Matrix (Fin d) (Fin d) ℂ) {F : ℝ}
    (hconst : ∀ ψ : UnitVec (Fin d), fidelity (Φ ψ) ψ.pureState = F) :
    worstCaseCQMapFidelity Φ = F := by
  have _ : Nonempty (Fin d) := ⟨⟨0, hd⟩⟩
  obtain ⟨ψ₀⟩ := (inferInstance : Nonempty (UnitVec (Fin d)))
  apply le_antisymm
  · have hbdd : BddBelow { r : ℝ | ∃ ψ : UnitVec (Fin d), r = fidelity (Φ ψ) ψ.pureState } :=
      ⟨0, by rintro r ⟨ψ, rfl⟩; exact fidelity_nonneg _ _⟩
    exact csInf_le hbdd ⟨ψ₀, (hconst ψ₀).symm⟩
  · exact (le_worstCaseCQMapFidelity_iff hd Φ F).mpr fun ψ ↦ (hconst ψ).ge

/-- **Protocol 3 (`alg:prob_pbsp`, `main.tex:448-463`)**: a `(d, N)` Probabilistic Port-Based
State Preparation protocol. Alice's `(N + 1)`-outcome POVM may depend on the classical description
`ψ` of the target state; outcome `none` aborts and `some x` instructs Bob to keep port `B_x`. -/
@[ext]
structure ProbabilisticPBSP (d N : ℕ) where
  /-- Shared bipartite resource state `ρ_{AB}` on `A_1 … A_N B_1 … B_N`. -/
  resource : Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ
  /-- Validity of the resource density matrix. -/
  isDensity_resource : IsDensityMatrix resource
  /-- Classical-description-dependent `(N + 1)`-outcome POVM on Alice's ports `A`. -/
  measure : UnitVec (Fin d) → POVM (Option (Fin N)) (PortReg d N)

namespace ProbabilisticPBSP

/-- Unnormalized post-measurement state on Bob's port `B_x` for outcome `some x`. -/
def unnormPortState {d N : ℕ} (P : ProbabilisticPBSP d N) (ψ : UnitVec (Fin d)) (x : Fin N) :
    Matrix (Fin d) (Fin d) ℂ :=
  portTraceOut x (((P.measure ψ).effect (some x) ⊗ₖ 1) * P.resource)

/-- Formula for `ProbabilisticPBSP.unnormPortState`. -/
theorem unnormPortState_eq {d N : ℕ} (P : ProbabilisticPBSP d N) (ψ : UnitVec (Fin d)) (x : Fin N) :
    P.unnormPortState ψ x = portTraceOut x (((P.measure ψ).effect (some x) ⊗ₖ 1) * P.resource) := by
  rfl

/-- Probability of measuring outcome `some x` on input `ψ`. -/
def portProb {d N : ℕ} (P : ProbabilisticPBSP d N) (ψ : UnitVec (Fin d)) (x : Fin N) : ℝ :=
  (P.unnormPortState ψ x).trace.re

/-- Formula for `ProbabilisticPBSP.portProb`. -/
theorem portProb_eq {d N : ℕ} (P : ProbabilisticPBSP d N) (ψ : UnitVec (Fin d)) (x : Fin N) :
    P.portProb ψ x = (P.unnormPortState ψ x).trace.re := by
  rfl

/-- Total success probability `∑_{x : Fin N} p_x(ψ)` on input `ψ`. -/
def successProb {d N : ℕ} (P : ProbabilisticPBSP d N) (ψ : UnitVec (Fin d)) : ℝ :=
  ∑ x : Fin N, P.portProb ψ x

/-- Formula for `ProbabilisticPBSP.successProb`. -/
theorem successProb_eq {d N : ℕ} (P : ProbabilisticPBSP d N) (ψ : UnitVec (Fin d)) :
    P.successProb ψ = ∑ x : Fin N, P.portProb ψ x := by
  rfl

/-- Exact-preparation correctness: upon any port outcome `x`, Bob's unnormalized state in `B_x` is
`p_x(ψ) • |ψ⟩⟨ψ|` (so whenever `p_x(ψ) > 0`, the normalized state is `|ψ⟩⟨ψ|`). -/
@[expose] def IsCorrect {d N : ℕ} (P : ProbabilisticPBSP d N) : Prop :=
  ∀ (ψ : UnitVec (Fin d)) (x : Fin N),
    P.unnormPortState ψ x = (P.portProb ψ x : ℂ) • ψ.pureState

/-- A probabilistic PBSP protocol achieves success probability `p` if it prepares `|ψ⟩` exactly
upon non-abort outcomes and succeeds with probability at least `p` on every input `ψ`. -/
@[expose] def AchievesSuccessProb {d N : ℕ} (P : ProbabilisticPBSP d N) (p : ℝ) : Prop :=
  P.IsCorrect ∧ ∀ ψ : UnitVec (Fin d), p ≤ P.successProb ψ

end ProbabilisticPBSP

/-- **Protocol 4 (`alg:det_pbsp`, `main.tex:486-501`)**: a `(d, N)` Deterministic Port-Based
State Preparation protocol. Alice performs an `N`-outcome POVM depending on `ψ` and always sends a
port index `x ∈ Fin N` to Bob, who traces out `B_{\bar{x}}`. -/
@[ext]
structure DeterministicPBSP (d N : ℕ) where
  /-- Shared bipartite resource state `ρ_{AB}` on `A_1 … A_N B_1 … B_N`. -/
  resource : Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ
  /-- Validity of the resource density matrix. -/
  isDensity_resource : IsDensityMatrix resource
  /-- Classical-description-dependent `N`-outcome POVM on Alice's ports `A`. -/
  measure : UnitVec (Fin d) → POVM (Fin N) (PortReg d N)

namespace DeterministicPBSP

/-- Unnormalized post-measurement state on Bob's port `B_x` upon outcome `x`. -/
def unnormPortState {d N : ℕ} (P : DeterministicPBSP d N) (ψ : UnitVec (Fin d)) (x : Fin N) :
    Matrix (Fin d) (Fin d) ℂ :=
  portTraceOut x (((P.measure ψ).effect x ⊗ₖ 1) * P.resource)

/-- Formula for `DeterministicPBSP.unnormPortState`. -/
theorem unnormPortState_eq {d N : ℕ} (P : DeterministicPBSP d N) (ψ : UnitVec (Fin d)) (x : Fin N) :
    P.unnormPortState ψ x = portTraceOut x (((P.measure ψ).effect x ⊗ₖ 1) * P.resource) := by
  rfl

/-- Average output density matrix `Φ(ψ) = ∑_x Tr_{A B_{\bar{x}}}((M_x(ψ) ⊗ I_B) ρ_{AB})`. -/
def outputState {d N : ℕ} (P : DeterministicPBSP d N) (ψ : UnitVec (Fin d)) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ x : Fin N, P.unnormPortState ψ x

/-- Sum expansion of `DeterministicPBSP.outputState`. -/
theorem outputState_eq_sum {d N : ℕ} (P : DeterministicPBSP d N) (ψ : UnitVec (Fin d)) :
    P.outputState ψ = ∑ x : Fin N, P.unnormPortState ψ x := by
  rfl

/-- Helper: `Tr_{A B_{\bar{x}}}((E ⊗ I) ρ)` is PSD whenever `E` and `ρ` are PSD. -/
theorem posSemidef_portTraceOut_effect_mul {d N : ℕ} (x : Fin N)
    {E : Matrix (PortReg d N) (PortReg d N) ℂ} (hE : E.PosSemidef)
    {ρ : Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ}
    (hρ : ρ.PosSemidef) :
    (portTraceOut x ((E ⊗ₖ 1) * ρ)).PosSemidef := by
  obtain ⟨L, hL⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hE.nonneg
  rw [Matrix.star_eq_conjTranspose] at hL
  have hcyc : portTraceOut x ((E ⊗ₖ 1) * ρ) =
      portTraceOut x (((L ⊗ₖ 1) * ρ * (L ⊗ₖ 1)ᴴ)) := by
    let σ : Matrix (PortReg d N × PortReg d N) (PortReg d N × PortReg d N) ℂ :=
      (L ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ)) * ρ
    ext b₁ b₂
    simp only [portTraceOut_apply, hL, conjTranspose_kronecker, conjTranspose_one]
    have hmul : (((Lᴴ * L) ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ)) * ρ) =
        ((Lᴴ ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ)) * σ) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [hmul]
    change (∑ a : PortReg d N, ∑ w : PortReg d N,
        if w x = b₁ then
          ((Lᴴ ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ)) * σ)
            (a, w) (a, Function.update w x b₂)
        else 0) =
      ∑ a : PortReg d N, ∑ w : PortReg d N,
        if w x = b₁ then
          (σ * (Lᴴ ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ)))
            (a, w) (a, Function.update w x b₂)
        else 0
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
      mul_ite, mul_one, mul_zero]
    rw [Finset.sum_comm]
    conv_rhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hwx : w x = b₁
    · simp only [hwx, ↓reduceIte]
      have hl :
          (∑ a : PortReg d N, ∑ a' : PortReg d N, ∑ w' : PortReg d N,
            (if w = w' then Lᴴ a a' else 0) * σ (a', w') (a, Function.update w x b₂)) =
          ∑ a : PortReg d N, ∑ a' : PortReg d N,
            Lᴴ a a' * σ (a', w) (a, Function.update w x b₂) := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
        rw [Finset.sum_eq_single w]
        · simp
        · intro w' _ hw'; simp [Ne.symm hw']
        · simp
      have hr :
          (∑ a : PortReg d N, ∑ a' : PortReg d N, ∑ w' : PortReg d N,
            if w' = Function.update w x b₂ then σ (a, w) (a', w') * Lᴴ a' a else 0) =
          ∑ a : PortReg d N, ∑ a' : PortReg d N,
            σ (a, w) (a', Function.update w x b₂) * Lᴴ a' a := by
        refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ ?_
        rw [Finset.sum_eq_single (Function.update w x b₂)]
        · simp
        · intro w' _ hw'; simp [hw']
        · simp
      rw [hl, hr, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun a' _ ↦ mul_comm _ _
    · simp [hwx]
  rw [hcyc]
  exact posSemidef_portTraceOut x (hρ.mul_mul_conjTranspose_same (L ⊗ₖ 1))

/-- The average output state `P.outputState ψ` of any deterministic PBSP protocol is a valid
density matrix. -/
theorem isDensityMatrix_outputState {d N : ℕ} (P : DeterministicPBSP d N) (ψ : UnitVec (Fin d)) :
    IsDensityMatrix (P.outputState ψ) := by
  constructor
  · exact Matrix.posSemidef_sum Finset.univ fun x _ ↦
      posSemidef_portTraceOut_effect_mul x ((P.measure ψ).posSemidef x)
        P.isDensity_resource.posSemidef
  · unfold outputState unnormPortState
    rw [trace_sum]
    simp_rw [trace_portTraceOut]
    rw [← trace_sum, ← Finset.sum_mul, ← sum_kronecker_left, (P.measure ψ).sum_effect,
      Matrix.one_kronecker_one, Matrix.one_mul, P.isDensity_resource.trace_eq_one]

/-- Worst-case fidelity `F_wc` of a deterministic PBSP protocol. -/
noncomputable def worstCaseFidelity {d N : ℕ} (P : DeterministicPBSP d N) : ℝ :=
  worstCaseCQMapFidelity P.outputState

/-- Constant-fidelity value of `DeterministicPBSP.worstCaseFidelity`. -/
theorem worstCaseFidelity_eq_of_const {d N : ℕ} (hd : 0 < d) (P : DeterministicPBSP d N) {F : ℝ}
    (hconst : ∀ ψ : UnitVec (Fin d), fidelity (P.outputState ψ) ψ.pureState = F) :
    P.worstCaseFidelity = F :=
  worstCaseCQMapFidelity_eq_of_const hd P.outputState hconst

/-- Lower bound characterization of `DeterministicPBSP.worstCaseFidelity` when `0 < d`. -/
theorem le_worstCaseFidelity_iff {d N : ℕ} (hd : 0 < d) (P : DeterministicPBSP d N) (F : ℝ) :
    F ≤ P.worstCaseFidelity ↔ ∀ ψ : UnitVec (Fin d), F ≤ fidelity (P.outputState ψ) ψ.pureState :=
  le_worstCaseCQMapFidelity_iff hd P.outputState F

/-- Worst-case fidelity is bounded above by the fidelity on any specific input state `ψ`. -/
theorem worstCaseFidelity_le_fidelity {d N : ℕ} (P : DeterministicPBSP d N) (ψ : UnitVec (Fin d)) :
    P.worstCaseFidelity ≤ fidelity (P.outputState ψ) ψ.pureState := by
  have hbdd : BddBelow
      { r : ℝ | ∃ φ : UnitVec (Fin d), r = fidelity (P.outputState φ) φ.pureState } :=
    ⟨0, by rintro r ⟨φ, rfl⟩; exact fidelity_nonneg _ _⟩
  exact csInf_le hbdd ⟨ψ, rfl⟩

/-- A deterministic PBSP protocol achieves worst-case fidelity `F` if `F ≤ F_wc(P)`. -/
@[expose] def AchievesFidelity {d N : ℕ} (P : DeterministicPBSP d N) (F : ℝ) : Prop :=
  F ≤ P.worstCaseFidelity

end DeterministicPBSP

/-! ### Explicit PBSP Measurements and Existence Theorems (Theorems 3.1 & 3.2) -/

/-- The subset projector `Q_S(ψ) = ⨂_{i ∈ S} |ψ*⟩⟨ψ*| ⊗ ⨂_{i ∉ S} (I - |ψ*⟩⟨ψ*|)` from
`eq:meas_dpbsp` (`main.tex:520-523`). -/
noncomputable def pbspSubsetProj {d N : ℕ} (ψ : UnitVec (Fin d)) (S : Finset (Fin N)) :
    Matrix (PortReg d N) (PortReg d N) ℂ :=
  tensorFamily fun i ↦ if i ∈ S then ψ.conj.pureState else 1 - ψ.conj.pureState

/-- `I - |ϕ⟩⟨ϕ|` is positive semidefinite for any unit vector `ϕ`. -/
theorem posSemidef_one_sub_pureState {ι : Type*} [Fintype ι] [DecidableEq ι] (φ : UnitVec ι) :
    (1 - φ.pureState).PosSemidef := by
  have hproj : (1 - φ.pureState)ᴴ * (1 - φ.pureState) = 1 - φ.pureState := by
    have hh : φ.pureStateᴴ = φ.pureState := φ.posSemidef_pureState.isHermitian.eq
    have hsq : φ.pureState * φ.pureState = φ.pureState := φ.pureState_mul_self
    rw [conjTranspose_sub, conjTranspose_one, hh, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hsq]
    abel
  rw [← hproj]
  exact posSemidef_conjTranspose_mul_self (1 - φ.pureState)

/-- Each `pbspSubsetProj ψ S` is positive semidefinite. -/
theorem posSemidef_pbspSubsetProj {d N : ℕ} (ψ : UnitVec (Fin d)) (S : Finset (Fin N)) :
    (pbspSubsetProj ψ S).PosSemidef := by
  apply posSemidef_tensorFamily
  intro i
  split_ifs
  · exact ψ.conj.posSemidef_pureState
  · exact posSemidef_one_sub_pureState ψ.conj

/-- The subset projectors `{Q_S(ψ)}_{S ⊆ Fin N}` sum to `1`. -/
theorem sum_pbspSubsetProj {d N : ℕ} (ψ : UnitVec (Fin d)) :
    ∑ S : Finset (Fin N), pbspSubsetProj ψ S = 1 := by
  rw [show (∑ S : Finset (Fin N), pbspSubsetProj ψ S) =
      tensorFamily fun _ : Fin N ↦ ψ.conj.pureState + (1 - ψ.conj.pureState) from
    sum_tensorFamily_subsets ψ.conj.pureState (1 - ψ.conj.pureState)]
  simp only [add_sub_cancel]
  exact tensorFamily_one

/-- Alice's probabilistic PBSP POVM `{M_0(ψ), M_1(ψ), …, M_N(ψ)}` from `eq:meas_dpbsp`
(`main.tex:520-523`). -/
noncomputable def pbspProbPOVM {d N : ℕ} (ψ : UnitVec (Fin d)) :
    POVM (Option (Fin N)) (PortReg d N) where
  effect
    | none => pbspSubsetProj ψ ∅
    | some x =>
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ x ∈ S),
          ((S.card : ℝ)⁻¹) • pbspSubsetProj ψ S
  posSemidef
    | none => posSemidef_pbspSubsetProj ψ ∅
    | some x =>
        Matrix.posSemidef_sum _ fun S _ ↦
          (posSemidef_pbspSubsetProj ψ S).smul (inv_nonneg.mpr (Nat.cast_nonneg S.card))
  sum_effect := by
    rw [Fintype.sum_option]
    have hnonempty :
        (∑ x : Fin N, ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ x ∈ S),
          ((S.card : ℝ)⁻¹) • pbspSubsetProj ψ S) =
        ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin N)), pbspSubsetProj ψ S := by
      have hite (x : Fin N) :
          (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ x ∈ S),
            ((S.card : ℝ)⁻¹) • pbspSubsetProj ψ S) =
          ∑ S ∈ Finset.univ.erase (∅ : Finset (Fin N)),
            if x ∈ S then ((S.card : ℝ)⁻¹) • pbspSubsetProj ψ S else 0 := by
        rw [Finset.sum_filter]
        symm
        refine Finset.sum_subset (Finset.erase_subset _ _) fun S _ hS ↦ ?_
        have hS0 : S = ∅ := by
          by_contra hne
          exact hS (Finset.mem_erase.mpr ⟨hne, Finset.mem_univ _⟩)
        subst hS0; simp
      simp_rw [hite]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hSne : S ≠ ∅ := (Finset.mem_erase.mp hS).1
      have hcard_pos : (0 : ℝ) < S.card := Nat.cast_pos.mpr (Finset.card_pos.mpr
        (Finset.nonempty_iff_ne_empty.mpr hSne))
      rw [← Finset.sum_filter, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
      have hf : Finset.univ.filter (fun x : Fin N ↦ x ∈ S) = S := by
        ext x; simp
      rw [hf, mul_inv_cancel₀ hcard_pos.ne', one_smul]
    rw [hnonempty, Finset.add_sum_erase _ _ (Finset.mem_univ ∅), sum_pbspSubsetProj]

/-- The canonical `(d, N)` probabilistic PBSP protocol using `N` maximally entangled pairs
(`thm:prob_existence_pbsp`, `main.tex:512-535`). -/
noncomputable def eprProbPBSP (d N : ℕ) (hd : 0 < d) : ProbabilisticPBSP d N where
  resource := eprResourceState d N hd
  isDensity_resource := isDensityMatrix_eprResourceState d N hd
  measure := pbspProbPOVM

/-- Exact port-`x` unnormalized state of `eprProbPBSP` for a single subset `S` with `x ∈ S`. -/
theorem portTraceOut_pbspSubsetProj_epr_mem {d N : ℕ} (hd : 0 < d) (ψ : UnitVec (Fin d))
    {S : Finset (Fin N)} {x : Fin N} (hx : x ∈ S) :
    portTraceOut x ((pbspSubsetProj ψ S ⊗ₖ 1) * eprResourceState d N hd) =
      ((((d : ℝ)⁻¹ ^ S.card * (1 - (d : ℝ)⁻¹) ^ (N - S.card) : ℝ) : ℂ)) • ψ.pureState := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [pbspSubsetProj, portTraceOut_tensorFamily_eprResourceState hd x]
  simp only [hx, ↓reduceIte, UnitVec.conj_pureState, transpose_transpose]
  congr 1
  have htr_p : ψ.conj.pureState.trace = 1 := ψ.conj.isDensityMatrix_pureState.trace_eq_one
  have htr_q : (1 - ψ.conj.pureState).trace = (d : ℂ) - 1 := by
    rw [trace_sub, trace_one, Fintype.card_fin, htr_p]
  have hterm (i : Fin N) :
      (if i ∈ S then ψ.pureStateᵀ else 1 - ψ.pureStateᵀ).trace / (d : ℂ) =
        if i ∈ S then (d : ℂ)⁻¹ else 1 - (d : ℂ)⁻¹ := by
    rw [← UnitVec.conj_pureState ψ]
    split_ifs
    · rw [htr_p, one_div]
    · rw [htr_q, sub_div, div_self hd_ne, one_div]
  simp_rw [hterm]
  rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
  have hf1 : ((Finset.univ.erase x).filter fun i ↦ i ∈ S) = S.erase x := by
    ext i; simp [and_comm]
  have hf2 : ((Finset.univ.erase x).filter fun i ↦ i ∉ S) = Finset.univ \ S := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_sdiff,
      true_and]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun hix ↦ h (hix ▸ hx), h⟩⟩
  rw [hf1, hf2, Finset.card_erase_of_mem hx, Finset.card_sdiff, Finset.inter_univ,
    Finset.card_univ, Fintype.card_fin]
  have hScard : 1 ≤ S.card := Finset.card_pos.mpr ⟨x, hx⟩
  push_cast
  rw [mul_right_comm, ← pow_succ, Nat.sub_add_cancel hScard]

/-- Exact port-`x` unnormalized state of the abort projector `M_0 = Q_∅` on `N` EPR pairs. -/
theorem portTraceOut_pbspSubsetProj_empty_epr {d N : ℕ} (hd : 0 < d) (ψ : UnitVec (Fin d))
    (x : Fin N) :
    portTraceOut x ((pbspSubsetProj ψ ∅ ⊗ₖ 1) * eprResourceState d N hd) =
      ((((d : ℝ)⁻¹ * (1 - (d : ℝ)⁻¹) ^ (N - 1) : ℝ) : ℂ)) • (1 - ψ.pureState) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [pbspSubsetProj, portTraceOut_tensorFamily_eprResourceState hd x]
  simp only [Finset.notMem_empty, ↓reduceIte, transpose_sub, transpose_one]
  have htr_q : (1 - ψ.conj.pureState).trace = (d : ℂ) - 1 := by
    rw [trace_sub, trace_one, Fintype.card_fin, ψ.conj.isDensityMatrix_pureState.trace_eq_one]
  rw [UnitVec.conj_pureState ψ, transpose_transpose]
  congr 1
  rw [← UnitVec.conj_pureState ψ, htr_q, sub_div, div_self hd_ne, one_div, Finset.prod_const,
    Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ, Fintype.card_fin]
  push_cast
  ring

/-- Exact abort probability `Tr((M_0(ψ) ⊗ I_B) Φ_EPR) = (1 - 1/d)^N` (`main.tex:533`). -/
theorem trace_pbspAbort_epr {d N : ℕ} (hd : 0 < d) (ψ : UnitVec (Fin d)) :
    ((pbspSubsetProj ψ ∅ ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ)) *
        eprResourceState d N hd).trace =
      (((1 - (d : ℝ)⁻¹) ^ N : ℝ) : ℂ) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [pbspSubsetProj, trace_tensorFamily_kronecker_one_eprResourceState hd]
  have htr_q : (1 - ψ.conj.pureState).trace = (d : ℂ) - 1 := by
    rw [trace_sub, trace_one, Fintype.card_fin, ψ.conj.isDensityMatrix_pureState.trace_eq_one]
  simp only [Finset.notMem_empty, ↓reduceIte, htr_q, sub_div, div_self hd_ne, one_div,
    Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  rfl

/-- Exact success probability of `eprProbPBSP` on every input `ψ`: `p = 1 - (1 - 1/d)^N`. -/
theorem eprProbPBSP_successProb {d N : ℕ} (hd : 0 < d) (ψ : UnitVec (Fin d)) :
    (eprProbPBSP d N hd).successProb ψ = 1 - (1 - (d : ℝ)⁻¹) ^ N := by
  unfold ProbabilisticPBSP.successProb ProbabilisticPBSP.portProb ProbabilisticPBSP.unnormPortState
  simp only [eprProbPBSP, trace_portTraceOut, ← Complex.re_sum, ← trace_sum, ← Finset.sum_mul,
    ← sum_kronecker_left]
  have htot :
      ((∑ x : Fin N, (@pbspProbPOVM d N ψ).effect (some x)) ⊗ₖ
          (1 : Matrix (PortReg d N) (PortReg d N) ℂ)) * eprResourceState d N hd +
        (pbspSubsetProj ψ ∅ ⊗ₖ (1 : Matrix (PortReg d N) (PortReg d N) ℂ)) *
          eprResourceState d N hd = eprResourceState d N hd := by
    rw [← Matrix.add_mul, ← Matrix.add_kronecker]
    have hsum :
        (∑ x : Fin N, (@pbspProbPOVM d N ψ).effect (some x)) + pbspSubsetProj ψ ∅ = 1 := by
      have h := (@pbspProbPOVM d N ψ).sum_effect
      rw [Fintype.sum_option, add_comm] at h
      exact h
    rw [hsum, Matrix.one_kronecker_one, Matrix.one_mul]
  have htr := congrArg (fun M ↦ M.trace.re) htot
  rw [trace_add, Complex.add_re, (isDensityMatrix_eprResourceState d N hd).trace_eq_one,
    trace_pbspAbort_epr hd ψ, Complex.one_re, Complex.ofReal_re] at htr
  linarith

/-- `eprProbPBSP` prepares `|ψ⟩` with perfect fidelity on every port outcome `x`. -/
theorem eprProbPBSP_isCorrect {d N : ℕ} (hd : 0 < d) :
    (eprProbPBSP d N hd).IsCorrect := by
  intro ψ x
  unfold ProbabilisticPBSP.unnormPortState ProbabilisticPBSP.portProb
  have hexp :
      (eprProbPBSP d N hd).unnormPortState ψ x =
      ((∑ S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ x ∈ S),
        (S.card : ℝ)⁻¹ * ((d : ℝ)⁻¹ ^ S.card * (1 - (d : ℝ)⁻¹) ^ (N - S.card)) : ℝ) : ℂ) •
        ψ.pureState := by
    unfold ProbabilisticPBSP.unnormPortState
    simp only [eprProbPBSP, pbspProbPOVM]
    rw [sum_kronecker_left, Finset.sum_mul, portTraceOut_sum]
    have hterm (S : Finset (Fin N)) (hS : S ∈ Finset.univ.filter (fun S : Finset (Fin N) ↦ x ∈ S)) :
        portTraceOut x ((((S.card : ℝ)⁻¹ • pbspSubsetProj ψ S) ⊗ₖ 1) *
            eprResourceState d N hd) =
          (((S.card : ℝ)⁻¹ * ((d : ℝ)⁻¹ ^ S.card * (1 - (d : ℝ)⁻¹) ^ (N - S.card)) : ℝ) : ℂ) •
            ψ.pureState := by
      have hx : x ∈ S := (Finset.mem_filter.mp hS).2
      rw [show ((S.card : ℝ)⁻¹ • pbspSubsetProj ψ S) = (((S.card : ℝ)⁻¹ : ℂ) • pbspSubsetProj ψ S)
        from by ext u v; simp [Complex.real_smul],
        Matrix.smul_kronecker, Matrix.smul_mul, portTraceOut_smul,
        portTraceOut_pbspSubsetProj_epr_mem hd ψ hx, smul_smul]
      congr 1
      push_cast
      rfl
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul]
    congr 1
    push_cast
    rfl
  change (eprProbPBSP d N hd).unnormPortState ψ x =
    (((eprProbPBSP d N hd).unnormPortState ψ x).trace.re : ℂ) • ψ.pureState
  rw [hexp, trace_smul, ψ.isDensityMatrix_pureState.trace_eq_one, smul_eq_mul, mul_one,
    Complex.ofReal_re]

/-- **Theorem 3.1 (`thm:prob_existence_pbsp`, `main.tex:506-535`)**:
for all `d ≥ 1` and `N : ℕ`, there exists a `(d, N, p)` probabilistic PBSP protocol (using `N`
maximally entangled resource states) achieving exact success probability `p = 1 - (1 - 1/d)^N`. -/
theorem prob_pbsp_existence (d N : ℕ) (hd : 0 < d) :
    ∃ P : ProbabilisticPBSP d N,
      P.resource = eprResourceState d N hd ∧
      P.IsCorrect ∧
      ∀ ψ : UnitVec (Fin d), P.successProb ψ = 1 - (1 - (d : ℝ)⁻¹) ^ N :=
  ⟨eprProbPBSP d N hd, rfl, eprProbPBSP_isCorrect hd, eprProbPBSP_successProb hd⟩

/-- Alice's deterministic PBSP POVM `M'_x(ψ) = M_x(ψ) + (1/N) M_0(ψ)` from
`eq:meas_fidelity_pbsp` (`main.tex:548`). -/
noncomputable def pbspDetPOVM {d N : ℕ} (hN : 0 < N) (ψ : UnitVec (Fin d)) :
    POVM (Fin N) (PortReg d N) where
  effect x := (pbspProbPOVM ψ).effect (some x) + ((N : ℝ)⁻¹) • pbspSubsetProj ψ ∅
  posSemidef x :=
    ((pbspProbPOVM ψ).posSemidef (some x)).add
      ((posSemidef_pbspSubsetProj ψ ∅).smul (inv_nonneg.mpr (Nat.cast_nonneg N)))
  sum_effect := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hN.ne'), one_smul]
    have htot := (@pbspProbPOVM d N ψ).sum_effect
    rw [Fintype.sum_option, add_comm] at htot
    exact htot

/-- The canonical `(d, N)` deterministic PBSP protocol using `N` maximally entangled pairs
(`thm:fid_existence_pbsp`, `main.tex:545-566`). -/
noncomputable def eprDetPBSP (d N : ℕ) (hd : 0 < d) (hN : 0 < N) : DeterministicPBSP d N where
  resource := eprResourceState d N hd
  isDensity_resource := isDensityMatrix_eprResourceState d N hd
  measure := pbspDetPOVM hN

/-- Resource state of `eprDetPBSP` is `eprResourceState d N hd`. -/
@[simp] theorem eprDetPBSP_resource (d N : ℕ) (hd : 0 < d) (hN : 0 < N) :
    (eprDetPBSP d N hd hN).resource = eprResourceState d N hd := by
  rfl

/-- Closed-form output state of `eprDetPBSP` on every input `ψ`:
`Φ(ψ) = (1 - (1 - 1/d)^N) |ψ⟩⟨ψ| + (1/d)(1 - 1/d)^{N-1} (I - |ψ⟩⟨ψ|)`. -/
theorem eprDetPBSP_outputState {d N : ℕ} (hd : 0 < d) (hN : 0 < N) (ψ : UnitVec (Fin d)) :
    (eprDetPBSP d N hd hN).outputState ψ =
      (((1 - (1 - (d : ℝ)⁻¹) ^ N : ℝ) : ℂ)) • ψ.pureState +
        ((((d : ℝ)⁻¹ * (1 - (d : ℝ)⁻¹) ^ (N - 1) : ℝ) : ℂ)) • (1 - ψ.pureState) := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  unfold DeterministicPBSP.outputState DeterministicPBSP.unnormPortState
  simp only [eprDetPBSP, pbspDetPOVM]
  have hsplit (x : Fin N) :
      portTraceOut x
        ((((pbspProbPOVM ψ).effect (some x) + ((N : ℝ)⁻¹) • pbspSubsetProj ψ ∅) ⊗ₖ 1) *
          eprResourceState d N hd) =
      (eprProbPBSP d N hd).unnormPortState ψ x +
        (((N : ℝ)⁻¹ * ((d : ℝ)⁻¹ * (1 - (d : ℝ)⁻¹) ^ (N - 1)) : ℝ) : ℂ) • (1 - ψ.pureState) := by
    rw [Matrix.add_kronecker, Matrix.add_mul, portTraceOut_add]
    congr 1
    rw [show (((N : ℝ)⁻¹) • pbspSubsetProj ψ ∅) = (((N : ℝ)⁻¹ : ℂ) • pbspSubsetProj ψ ∅)
      from by ext u v; simp [Complex.real_smul],
      Matrix.smul_kronecker, Matrix.smul_mul, portTraceOut_smul,
      portTraceOut_pbspSubsetProj_empty_epr hd ψ x, smul_smul]
    congr 1
    push_cast
    rfl
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · have hcorr : ∀ x : Fin N,
        (eprProbPBSP d N hd).unnormPortState ψ x =
          ((eprProbPBSP d N hd).portProb ψ x : ℂ) • ψ.pureState :=
      eprProbPBSP_isCorrect hd ψ
    simp_rw [hcorr, ← Finset.sum_smul]
    congr 1
    have hsp := eprProbPBSP_successProb (N := N) hd ψ
    unfold ProbabilisticPBSP.successProb at hsp
    rw [← Complex.ofReal_sum, hsp]
  · rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
    congr 1
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ hN_ne, one_mul]

/-- Exact fidelity of `eprDetPBSP` on every input `ψ`: `F(Φ(ψ), |ψ⟩⟨ψ|) = 1 - (1 - 1/d)^N`. -/
theorem eprDetPBSP_fidelity {d N : ℕ} (hd : 0 < d) (hN : 0 < N) (ψ : UnitVec (Fin d)) :
    fidelity ((eprDetPBSP d N hd hN).outputState ψ) ψ.pureState =
      1 - (1 - (d : ℝ)⁻¹) ^ N := by
  rw [fidelity_comm, fidelity_pureState_left_eq_trace ψ
    ((eprDetPBSP d N hd hN).isDensityMatrix_outputState ψ).posSemidef,
    eprDetPBSP_outputState hd hN ψ, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    trace_add, trace_smul, trace_smul]
  have hsq : ψ.pureState * ψ.pureState = ψ.pureState := ψ.pureState_mul_self
  have horth : ψ.pureState * (1 - ψ.pureState) = 0 := by
    rw [Matrix.mul_sub, Matrix.mul_one, hsq, sub_self]
  rw [hsq, horth, trace_zero, smul_zero, add_zero, ψ.isDensityMatrix_pureState.trace_eq_one,
    smul_eq_mul, mul_one, Complex.ofReal_re]

/-- **Theorem 3.2 (`thm:fid_existence_pbsp`, `main.tex:539-566`)**:
for all `d ≥ 1` and `N ≥ 1`, there exists a `(d, N, F)` deterministic PBSP protocol (using `N`
maximally entangled resource states) with worst-case fidelity `F_wc = 1 - (1 - 1/d)^N`. -/
theorem det_pbsp_existence (d N : ℕ) (hd : 0 < d) (hN : 0 < N) :
    ∃ P : DeterministicPBSP d N,
      P.resource = eprResourceState d N hd ∧
      P.worstCaseFidelity = 1 - (1 - (d : ℝ)⁻¹) ^ N := by
  refine ⟨eprDetPBSP d N hd hN, rfl, ?_⟩
  exact worstCaseCQMapFidelity_eq_of_const hd _ (eprDetPBSP_fidelity hd hN)

end Papers.arxiv_2402_18356
