module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Reza Dastbasteh, Olatz Sanz Larrarte, Josu
   Etxezarreta Martinez, Antonio deMarti iOlius, Javier Oliva del Moral, Pedro Crespo Bofill,
   "Quantum CSS Duadic and Triadic Codes: New Insights and Properties", arXiv:2407.07753 (v1),
   https://arxiv.org/abs/2407.07753. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.UnitaryDesign.QuditPauli
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import TauCeti.InformationTheory.Coding.Basic
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.Data.Finset.Card
import Mathlib.LinearAlgebra.Trace

/-!
# Binary $n$-Qubit Pauli Group, Quantum Stabilizer Codes, and the CSS Construction

Formalization of Section 2.2 of Dastbasteh et al., *Quantum CSS Duadic and Triadic Codes: New
Insights and Properties* (`arXiv:2407.07753v1`), covering:

1. Binary $n$-qubit Pauli operators $X^u Z^v$ and the $n$-qubit Pauli group $P_n$, built on
   `Matrix.quditPauli` and `Matrix.quditPauliGroup` for $p = 2$, $F = \mathbb{F}_2$, $I =
   \mathrm{Unit}$, and $J = \mathrm{Fin}\ n$, together with Pauli weight and the Pauli
   normalizer $N(G)$.
2. Relative minimum Hamming weight $d(A \setminus B)$ for coset differences, its relation to
   `Set.hammingMinDist`, monotonicity, and permutation-equivalence invariance.
3. Stabilizer code spaces, minimum distance, degeneracy, and Theorem 2.4
   establishing that a commutative subgroup $G \le P_n$ avoiding nontrivial scalar multiples of
   the identity with $|G| = 2^{n - k}$ has $+1$ common eigenspace of complex dimension $2^k$.
4. The Calderbank–Shor–Steane (CSS) construction (Theorem 2.5) from nested binary
   linear codes $C_2 \subsetneq C_1 \subseteq \mathbb{F}_2^n$, its exact parameters
   $[\![n, k_1 - k_2, \min\{d(C_1 \setminus C_2), d(C_2^\perp \setminus C_1^\perp)\}]\!]_2$, and
   its degeneracy criterion.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2407_07753

open Matrix TauCeti

/-! ### 1. Binary `n`-qubit Pauli operators and the Pauli group `P_n` -/

section QubitPauli

private noncomputable abbrev qubitBasis : Module.Basis Unit (ZMod 2) (ZMod 2) :=
  Module.Basis.singleton Unit (ZMod 2)

private lemma qubitBasis_isTraceDual :
    FiniteField.IsTraceDualBasis 2 qubitBasis qubitBasis := by
  rw [FiniteField.isTraceDualBasis_def]
  intro i j; cases i; cases j; simp [qubitBasis]

private lemma quditSymplecticTrace_two_eq_dotProduct {n : ℕ} (u v : Fin n → ZMod 2) :
    Matrix.quditSymplecticTrace 2 u v = u ⬝ᵥ v := by
  simp [Matrix.quditSymplecticTrace_def, dotProduct]

private lemma rootOfUnity_zmod_two (x : ZMod 2) :
    WeylHeisenberg.rootOfUnity x = (-1 : ℂ) ^ x.val := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · have hx1 : x = 1 := by revert x; decide
    subst hx1
    rw [WeylHeisenberg.rootOfUnity_def]
    have hval : ((1 : ZMod 2).val : ℂ) = 1 := by simp [ZMod.val_one]
    rw [hval, ZMod.val_one, pow_one]
    have harg : (2 * (Real.pi : ℂ) * Complex.I * 1 / ((2 : ℕ) : ℂ)) =
        Real.pi * Complex.I := by norm_num; ring
    rw [harg, Complex.exp_pi_mul_I]

/-- Binary `n`-qubit Pauli operator `X^u Z^v` on `(Fin n → Unit → ZMod 2) → ℂ`, realized as
`Matrix.quditPauli` with `p = 2` and `Module.Basis.singleton Unit (ZMod 2)`. -/
@[expose] noncomputable def qubitPauliOp (n : ℕ) (u v : Fin n → ZMod 2) :
    Matrix (Fin n → Unit → ZMod 2) (Fin n → Unit → ZMod 2) ℂ :=
  Matrix.quditPauli (Module.Basis.singleton Unit (ZMod 2))
    (Module.Basis.singleton Unit (ZMod 2)) u v

/-- Definitional expansion of `qubitPauliOp`. -/
theorem qubitPauliOp_def (n : ℕ) (u v : Fin n → ZMod 2) :
    qubitPauliOp n u v =
      Matrix.quditPauli (Module.Basis.singleton Unit (ZMod 2))
        (Module.Basis.singleton Unit (ZMod 2)) u v := rfl

/-- The zero-exponent `n`-qubit Pauli operator `X^0 Z^0` is the identity matrix. -/
@[simp]
theorem qubitPauliOp_zero_zero (n : ℕ) : qubitPauliOp n 0 0 = 1 :=
  Matrix.quditPauli_zero_zero _ _

/-- Every binary `n`-qubit Pauli operator `X^u Z^v` is unitary. -/
theorem qubitPauliOp_mem_unitaryGroup (n : ℕ) (u v : Fin n → ZMod 2) :
    qubitPauliOp n u v ∈ Matrix.unitaryGroup (Fin n → Unit → ZMod 2) ℂ :=
  Matrix.quditPauli_mem_unitaryGroup _ _ u v

/-- Multiplication law for binary `n`-qubit Pauli operators:
`X^u Z^v * X^{u'} Z^{v'} = (-1)^(u' ⬝ᵥ v) • X^{u + u'} Z^{v + v'}`. -/
theorem qubitPauliOp_mul (n : ℕ) (u v u' v' : Fin n → ZMod 2) :
    qubitPauliOp n u v * qubitPauliOp n u' v' =
      ((-1 : ℂ) ^ (u' ⬝ᵥ v).val) • qubitPauliOp n (u + u') (v + v') := by
  rw [qubitPauliOp_def, qubitPauliOp_def, qubitPauliOp_def,
    Matrix.quditPauli_mul qubitBasis_isTraceDual,
    quditSymplecticTrace_two_eq_dotProduct, rootOfUnity_zmod_two]

/-- Two binary `n`-qubit Pauli operators `X^u Z^v` and `X^{u'} Z^{v'}` commute if and only if
their symplectic inner product `u ⬝ᵥ v' + v ⬝ᵥ u'` vanishes in `ZMod 2`. -/
theorem qubitPauliOp_mul_comm (n : ℕ) (u v u' v' : Fin n → ZMod 2) :
    qubitPauliOp n u v * qubitPauliOp n u' v' = qubitPauliOp n u' v' * qubitPauliOp n u v ↔
      u ⬝ᵥ v' + v ⬝ᵥ u' = 0 := by
  have hcomm := Matrix.quditPauli_mul_comm qubitBasis_isTraceDual u v u' v'
  rw [← qubitPauliOp_def, ← qubitPauliOp_def, quditSymplecticTrace_two_eq_dotProduct,
    quditSymplecticTrace_two_eq_dotProduct] at hcomm
  have hprod_ne : qubitPauliOp n u' v' * qubitPauliOp n u v ≠ 0 := by
    intro h0
    have hunit1 : qubitPauliOp n u v * (qubitPauliOp n u v)ᴴ = 1 := by
      rw [qubitPauliOp_def]; exact Matrix.quditPauli_mul_conjTranspose_self _ _ u v
    have hunit2 : qubitPauliOp n u' v' * (qubitPauliOp n u' v')ᴴ = 1 := by
      rw [qubitPauliOp_def]; exact Matrix.quditPauli_mul_conjTranspose_self _ _ u' v'
    have h1 : (qubitPauliOp n u' v' * qubitPauliOp n u v) *
        ((qubitPauliOp n u v)ᴴ * (qubitPauliOp n u' v')ᴴ) = 1 := by
      rw [← mul_assoc, mul_assoc (qubitPauliOp n u' v'), hunit1, mul_one, hunit2]
    rw [h0, zero_mul] at h1
    have h10 : (0 : ℂ) = 1 := by simpa using congr_fun₂ h1 0 0
    exact zero_ne_one h10
  have hsymp : u' ⬝ᵥ v - u ⬝ᵥ v' = u ⬝ᵥ v' + v ⬝ᵥ u' := by
    rw [sub_eq_add_neg, CharTwo.neg_eq, dotProduct_comm u' v, add_comm]
  constructor
  · intro h
    have hcomm' : WeylHeisenberg.rootOfUnity (u' ⬝ᵥ v - u ⬝ᵥ v') •
        (qubitPauliOp n u' v' * qubitPauliOp n u v) =
        (1 : ℂ) • (qubitPauliOp n u' v' * qubitPauliOp n u v) := by
      rw [one_smul, ← hcomm, h]
    exact hsymp ▸ (WeylHeisenberg.rootOfUnity_eq_one_iff _).mp
      (smul_left_injective ℂ hprod_ne hcomm')
  · intro h
    rw [hcomm, hsymp, h, WeylHeisenberg.rootOfUnity_zero, one_smul]

/-- Matrix trace of `qubitPauliOp n u v`: `2 ^ n` when `u = 0` and `v = 0`, and `0` otherwise. -/
theorem trace_qubitPauliOp (n : ℕ) (u v : Fin n → ZMod 2) :
    (qubitPauliOp n u v).trace = if u = 0 ∧ v = 0 then (2 : ℂ) ^ n else 0 := by
  rw [qubitPauliOp_def, Matrix.trace_quditPauli]; simp

/-- The binary `n`-qubit Pauli group `P_n`, generated by `{X^u Z^v}` and the scalar phase `i I`. -/
noncomputable abbrev qubitPauliGroup (n : ℕ) :
    Subgroup (Matrix.unitaryGroup (Fin n → Unit → ZMod 2) ℂ) :=
  Matrix.quditPauliGroup (Module.Basis.singleton Unit (ZMod 2))
    (Module.Basis.singleton Unit (ZMod 2)) (Fin n)

private instance instFiniteQubitPauliGroup (n : ℕ) : Finite (qubitPauliGroup n) := by
  refine Nat.finite_of_card_ne_zero ?_
  rw [Matrix.natCard_quditPauliGroup qubitBasis_isTraceDual]; positivity

/-- Embed a phase-free `n`-qubit Pauli operator `X^u Z^v` into `qubitPauliGroup n`. -/
@[expose] noncomputable def qubitPauliUnitary (n : ℕ) (u v : Fin n → ZMod 2) : qubitPauliGroup n :=
  ⟨⟨qubitPauliOp n u v, qubitPauliOp_mem_unitaryGroup n u v⟩,
    Matrix.quditPauli_unitary_mem_quditPauliGroup _ _ u v⟩

/-- Underlying matrix of `qubitPauliUnitary n u v`. -/
@[simp]
theorem coe_qubitPauliUnitary (n : ℕ) (u v : Fin n → ZMod 2) :
    ((qubitPauliUnitary n u v : qubitPauliGroup n).1 :
      Matrix (Fin n → Unit → ZMod 2) (Fin n → Unit → ZMod 2) ℂ) = qubitPauliOp n u v := rfl

/-- Explicit phase-and-exponent decomposition of elements of `qubitPauliGroup n`. -/
theorem mem_qubitPauliGroup_iff {n : ℕ}
    {U : Matrix.unitaryGroup (Fin n → Unit → ZMod 2) ℂ} :
    U ∈ qubitPauliGroup n ↔
      ∃ (r : ZMod 4) (u v : Fin n → ZMod 2),
        (U : Matrix (Fin n → Unit → ZMod 2) (Fin n → Unit → ZMod 2) ℂ) =
          (Matrix.quditHalfPhase 2 ^ r.val) • qubitPauliOp n u v :=
  Matrix.mem_quditPauliGroup_iff qubitBasis_isTraceDual

/-- Characterization of the scalar center of `qubitPauliGroup n`. -/
theorem mem_center_qubitPauliGroup_iff {n : ℕ} {g : qubitPauliGroup n} :
    g ∈ Subgroup.center (qubitPauliGroup n) ↔
      ∃ r : ZMod 4,
        (g.1 : Matrix (Fin n → Unit → ZMod 2) (Fin n → Unit → ZMod 2) ℂ) =
          (Matrix.quditHalfPhase 2 ^ r.val) • 1 :=
  Matrix.mem_center_quditPauliGroup_iff qubitBasis_isTraceDual

private lemma quditHalfPhase_two_pow_ne_zero (r : ZMod 4) :
    Matrix.quditHalfPhase 2 ^ r.val ≠ 0 := by
  rw [Matrix.quditHalfPhase_def]; exact pow_ne_zero _ (Complex.exp_ne_zero _)

private lemma quditHalfPhase_two_pow_eq_rootOfUnity (r : ZMod 4) :
    Matrix.quditHalfPhase 2 ^ r.val = WeylHeisenberg.rootOfUnity r := by
  rw [Matrix.quditHalfPhase_def, ← Complex.exp_nat_mul, WeylHeisenberg.rootOfUnity_def]
  congr 1; push_cast; ring

private lemma qubitPauli_phase_decomp_unique {n : ℕ} {r₁ r₂ : ZMod 4}
    {u₁ v₁ u₂ v₂ : Fin n → ZMod 2}
    (h : (Matrix.quditHalfPhase 2 ^ r₁.val) • qubitPauliOp n u₁ v₁ =
      (Matrix.quditHalfPhase 2 ^ r₂.val) • qubitPauliOp n u₂ v₂) :
    r₁ = r₂ ∧ u₁ = u₂ ∧ v₁ = v₂ := by
  have htr := congrArg (fun M ↦ ((qubitPauliOp n u₁ v₁)ᴴ * M).trace) h
  simp only [mul_smul_comm, Matrix.trace_smul, qubitPauliOp_def,
    Matrix.quditPauli_conjTranspose_mul_self, Matrix.trace_one, smul_eq_mul] at htr
  rw [Matrix.trace_conjTranspose_quditPauli_mul qubitBasis_isTraceDual] at htr
  simp only [Fintype.card_fun, Fintype.card_unique, pow_one, ZMod.card, Fintype.card_fin,
    Nat.cast_pow, Nat.cast_ofNat] at htr
  have h2n : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero _ two_ne_zero
  have huv : u₁ = u₂ ∧ v₁ = v₂ := by
    by_contra hne; simp only [hne, ↓reduceIte, mul_zero] at htr
    exact mul_ne_zero (quditHalfPhase_two_pow_ne_zero r₁) h2n htr
  rcases huv with ⟨rfl, rfl⟩
  simp only [and_self, ↓reduceIte] at htr
  have hr := mul_right_cancel₀ h2n htr
  rw [quditHalfPhase_two_pow_eq_rootOfUnity, quditHalfPhase_two_pow_eq_rootOfUnity] at hr
  exact ⟨WeylHeisenberg.rootOfUnity_injective hr, rfl, rfl⟩

private lemma qubitPauliUnitary_eq_iff {n : ℕ} {u₁ v₁ u₂ v₂ : Fin n → ZMod 2} :
    qubitPauliUnitary n u₁ v₁ = qubitPauliUnitary n u₂ v₂ ↔ u₁ = u₂ ∧ v₁ = v₂ := by
  refine ⟨fun h ↦ ?_, fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩
  have hmat : qubitPauliOp n u₁ v₁ = qubitPauliOp n u₂ v₂ :=
    congrArg (fun x : qubitPauliGroup n ↦
      (x.1.1 : Matrix (Fin n → Unit → ZMod 2) (Fin n → Unit → ZMod 2) ℂ)) h
  exact Prod.ext_iff.mp (Matrix.quditPauli_injective qubitBasis_isTraceDual
    (a₁ := (u₁, v₁)) (a₂ := (u₂, v₂)) hmat)

private lemma qubitPauliUnitary_eq_one_iff {n : ℕ} {u v : Fin n → ZMod 2} :
    qubitPauliUnitary n u v = 1 ↔ u = 0 ∧ v = 0 := by
  have h1 : (1 : qubitPauliGroup n) = qubitPauliUnitary n 0 0 := by
    apply Subtype.ext; apply Subtype.ext; simp
  rw [h1, qubitPauliUnitary_eq_iff]

private noncomputable def qubitPhaseUnitary (n : ℕ) (r : ZMod 4) : qubitPauliGroup n :=
  ⟨⟨(Matrix.quditHalfPhase 2 ^ r.val) • (1 : Matrix _ _ ℂ), by
    simpa [smul_pow] using Submonoid.pow_mem _
      (Matrix.quditHalfPhase_smul_one_mem_unitaryGroup (n := Fin n → Unit → ZMod 2) 2) r.val⟩,
   by
    have hpow := Subgroup.pow_mem _ (Matrix.quditHalfPhase_one_mem_quditPauliGroup
      (Module.Basis.singleton Unit (ZMod 2)) (Module.Basis.singleton Unit (ZMod 2)) (Fin n)) r.val
    convert hpow using 1; apply Subtype.ext
    change (Matrix.quditHalfPhase 2 ^ r.val) • (1 : Matrix _ _ ℂ) =
      ((Matrix.quditHalfPhase 2 • (1 : Matrix _ _ ℂ)) ^ r.val)
    rw [smul_pow, one_pow]⟩

/-- Pauli weight of an element `g ∈ qubitPauliGroup n`: the number of qubit positions
`j : Fin n` at which the `j`-th tensor factor of `g` is non-scalar (`u j ≠ 0 ∨ v j ≠ 0`). -/
noncomputable def pauliWeight {n : ℕ} (g : qubitPauliGroup n) : ℕ :=
  let huv := mem_qubitPauliGroup_iff.mp g.2
  (Finset.univ.filter fun j : Fin n ↦
    huv.choose_spec.choose j ≠ 0 ∨ huv.choose_spec.choose_spec.choose j ≠ 0).card

/-- Evaluation of `pauliWeight g` from any representation `g = i^r X^u Z^v`. -/
theorem pauliWeight_eq_card_of_eq {n : ℕ} (g : qubitPauliGroup n) (r : ZMod 4)
    (u v : Fin n → ZMod 2)
    (hg : (g.1 : Matrix (Fin n → Unit → ZMod 2) (Fin n → Unit → ZMod 2) ℂ) =
      (Matrix.quditHalfPhase 2 ^ r.val) • qubitPauliOp n u v) :
    pauliWeight g = (Finset.univ.filter fun j : Fin n ↦ u j ≠ 0 ∨ v j ≠ 0).card := by
  dsimp only [pauliWeight]
  set huv := mem_qubitPauliGroup_iff.mp g.2
  obtain ⟨_, hu, hv⟩ :=
    qubitPauli_phase_decomp_unique (huv.choose_spec.choose_spec.choose_spec.symm.trans hg)
  have hu' : ∀ j, huv.choose_spec.choose j = u j := congrFun hu
  have hv' : ∀ j, huv.choose_spec.choose_spec.choose j = v j := congrFun hv
  simp only [hu', hv']

/-- Pauli weight of `qubitPauliUnitary n u v`. -/
@[simp]
theorem pauliWeight_qubitPauliUnitary (n : ℕ) (u v : Fin n → ZMod 2) :
    pauliWeight (qubitPauliUnitary n u v) =
      (Finset.univ.filter fun j : Fin n ↦ u j ≠ 0 ∨ v j ≠ 0).card :=
  pauliWeight_eq_card_of_eq _ 0 u v (by simp)

private lemma pauliWeight_qubitPauliUnitary_zero_right (n : ℕ) (u : Fin n → ZMod 2) :
    pauliWeight (qubitPauliUnitary n u 0) = hammingNorm u := by
  rw [pauliWeight_qubitPauliUnitary, hammingNorm]; congr 1; ext j; simp

private lemma pauliWeight_qubitPauliUnitary_zero_left (n : ℕ) (v : Fin n → ZMod 2) :
    pauliWeight (qubitPauliUnitary n 0 v) = hammingNorm v := by
  rw [pauliWeight_qubitPauliUnitary, hammingNorm]; congr 1

/-- The identity Pauli operator has weight `0`. -/
@[simp]
theorem pauliWeight_one (n : ℕ) : pauliWeight (1 : qubitPauliGroup n) = 0 := by
  rw [(qubitPauliUnitary_eq_one_iff.mpr ⟨rfl, rfl⟩).symm, pauliWeight_qubitPauliUnitary]; simp

/-- A Pauli group element has weight `0` if and only if it is a scalar multiple of the identity. -/
theorem pauliWeight_eq_zero_iff_mem_center {n : ℕ} (g : qubitPauliGroup n) :
    pauliWeight g = 0 ↔ g ∈ Subgroup.center (qubitPauliGroup n) := by
  obtain ⟨r, u, v, hg⟩ := mem_qubitPauliGroup_iff.mp g.2
  rw [pauliWeight_eq_card_of_eq g r u v hg, Finset.card_eq_zero, Finset.filter_eq_empty_iff,
    mem_center_qubitPauliGroup_iff]
  constructor
  · intro hall
    have hu : u = 0 := funext fun j ↦ by have := hall (Finset.mem_univ j); tauto
    have hv : v = 0 := funext fun j ↦ by have := hall (Finset.mem_univ j); tauto
    subst hu hv; exact ⟨r, by simpa using hg⟩
  · rintro ⟨r', hr'⟩ j _
    have hr'' : (g.1 : Matrix (Fin n → Unit → ZMod 2) (Fin n → Unit → ZMod 2) ℂ) =
        (Matrix.quditHalfPhase 2 ^ r'.val) • qubitPauliOp n 0 0 := by
      rw [qubitPauliOp_zero_zero]; exact hr'
    obtain ⟨_, hu, hv⟩ := qubitPauli_phase_decomp_unique (hg.symm.trans hr'')
    simp [hu, hv]

/-- The Hamming weight of `u` is at most the Pauli weight of `X^u Z^v`. -/
theorem hammingNorm_le_pauliWeight_left (n : ℕ) (u v : Fin n → ZMod 2) :
    hammingNorm u ≤ pauliWeight (qubitPauliUnitary n u v) := by
  rw [pauliWeight_qubitPauliUnitary, hammingNorm]
  exact Finset.card_le_card fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact Or.inl hj

/-- The Hamming weight of `v` is at most the Pauli weight of `X^u Z^v`. -/
theorem hammingNorm_le_pauliWeight_right (n : ℕ) (u v : Fin n → ZMod 2) :
    hammingNorm v ≤ pauliWeight (qubitPauliUnitary n u v) := by
  rw [pauliWeight_qubitPauliUnitary, hammingNorm]
  exact Finset.card_le_card fun j hj ↦ by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact Or.inr hj

/-- The Pauli normalizer `N(G)` of a subgroup `G ≤ qubitPauliGroup n`: the centralizer of `G` in
`qubitPauliGroup n`. -/
@[expose] noncomputable def pauliNormalizer {n : ℕ} (G : Subgroup (qubitPauliGroup n)) :
    Subgroup (qubitPauliGroup n) :=
  Subgroup.centralizer (G : Set (qubitPauliGroup n))

/-- Definitional expansion of `pauliNormalizer`. -/
theorem pauliNormalizer_def {n : ℕ} (G : Subgroup (qubitPauliGroup n)) :
    pauliNormalizer G = Subgroup.centralizer (G : Set (qubitPauliGroup n)) := rfl

/-- Membership in `pauliNormalizer G` means commuting with every element of `G`. -/
@[simp]
theorem mem_pauliNormalizer_iff {n : ℕ} {G : Subgroup (qubitPauliGroup n)}
    {x : qubitPauliGroup n} :
    x ∈ pauliNormalizer G ↔ ∀ g ∈ G, g * x = x * g :=
  Subgroup.mem_centralizer_iff

end QubitPauli

/-! ### 2. Relative minimum Hamming weight for coset differences `A \ B` -/

section RelativeMinWeight

/-- Relative minimum Hamming weight `d(A \ B)` of words in `A` outside `B` (defaulting to `0`
when `A ⊆ B`). -/
@[expose] noncomputable def relMinWeight {n : ℕ} (A B : Set (Fin n → ZMod 2)) : ℕ :=
  sInf { w | ∃ c ∈ A, c ∉ B ∧ hammingNorm c = w }

/-- Definitional expansion of `relMinWeight`. -/
theorem relMinWeight_def {n : ℕ} (A B : Set (Fin n → ZMod 2)) :
    relMinWeight A B = sInf { w | ∃ c ∈ A, c ∉ B ∧ hammingNorm c = w } := rfl

/-- When `A ⊆ B`, the coset difference `A \ B` is empty and `relMinWeight A B = 0`. -/
theorem relMinWeight_eq_zero_of_subset {n : ℕ} {A B : Set (Fin n → ZMod 2)} (hAB : A ⊆ B) :
    relMinWeight A B = 0 := by
  rw [relMinWeight_def]
  exact Nat.sInf_eq_zero.mpr (.inr (Set.eq_empty_of_forall_notMem fun _ ⟨_, hcA, hcB, _⟩ ↦
    hcB (hAB hcA)))

/-- Any word `c ∈ A \ B` bounds `relMinWeight A B` from above by `hammingNorm c`. -/
theorem relMinWeight_le {n : ℕ} {A B : Set (Fin n → ZMod 2)} {c : Fin n → ZMod 2}
    (hcA : c ∈ A) (hcB : c ∉ B) : relMinWeight A B ≤ hammingNorm c :=
  Nat.sInf_le ⟨c, hcA, hcB, rfl⟩

/-- When `A \ B` is nonempty (`¬ A ⊆ B`), `relMinWeight A B` is attained by some `c ∈ A \ B`. -/
theorem exists_hammingNorm_eq_relMinWeight {n : ℕ} {A B : Set (Fin n → ZMod 2)}
    (hAB : ¬ A ⊆ B) :
    ∃ c ∈ A, c ∉ B ∧ hammingNorm c = relMinWeight A B := by
  obtain ⟨c, hcA, hcB⟩ := Set.not_subset.mp hAB
  exact Nat.sInf_mem (s := { w | ∃ c ∈ A, c ∉ B ∧ hammingNorm c = w })
    ⟨hammingNorm c, c, hcA, hcB, rfl⟩

/-- For a binary linear code `A`, the relative minimum weight `relMinWeight A ⊥` agrees with
the minimum Hamming distance `Set.hammingMinDist A`. -/
theorem relMinWeight_bot_eq_hammingMinDist {n : ℕ} (A : Submodule (ZMod 2) (Fin n → ZMod 2)) :
    relMinWeight (A : Set (Fin n → ZMod 2))
      ((⊥ : Submodule (ZMod 2) (Fin n → ZMod 2)) : Set (Fin n → ZMod 2)) =
        Set.hammingMinDist (A : Set (Fin n → ZMod 2)) := by
  have hset : (A : Set (Fin n → ZMod 2)) = (A.toAddSubgroup : Set (Fin n → ZMod 2)) := rfl
  rw [relMinWeight_def, hset, Set.hammingMinDist_eq_sInf_hammingNorm]
  congr 1

/-- Antitonicity of `relMinWeight` in the outer set `A` when `A₁ \ B` is nonempty. -/
theorem relMinWeight_anti_left {n : ℕ} {A₁ A₂ B : Set (Fin n → ZMod 2)}
    (hA : A₁ ⊆ A₂) (hAB : ¬ A₁ ⊆ B) : relMinWeight A₂ B ≤ relMinWeight A₁ B := by
  obtain ⟨c, hcA, hcB, hwt⟩ := exists_hammingNorm_eq_relMinWeight hAB
  exact hwt ▸ relMinWeight_le (hA hcA) hcB

/-- Monotonicity of `relMinWeight` in the excluded set `B` when `A \ B₂` is nonempty. -/
theorem relMinWeight_mono_right {n : ℕ} {A B₁ B₂ : Set (Fin n → ZMod 2)}
    (hB : B₁ ⊆ B₂) (hAB : ¬ A ⊆ B₂) : relMinWeight A B₁ ≤ relMinWeight A B₂ := by
  obtain ⟨c, hcA, hcB, hwt⟩ := exists_hammingNorm_eq_relMinWeight hAB
  exact hwt ▸ relMinWeight_le hcA fun hcB₁ ↦ hcB (hB hcB₁)

/-- For nested binary linear codes `B < A`, the minimum distance of `A` bounds `relMinWeight A B`
from below. -/
theorem hammingMinDist_le_relMinWeight {n : ℕ} {A B : Submodule (ZMod 2) (Fin n → ZMod 2)}
    (hBA : B < A) :
    Set.hammingMinDist (A : Set (Fin n → ZMod 2)) ≤
      relMinWeight (A : Set (Fin n → ZMod 2)) (B : Set (Fin n → ZMod 2)) := by
  rw [← relMinWeight_bot_eq_hammingMinDist]
  refine relMinWeight_mono_right (fun x hx ↦ ?_) fun hsub ↦ not_le_of_gt hBA hsub
  rw [SetLike.mem_coe, Submodule.mem_bot] at hx; subst hx; exact B.zero_mem

/-- A coordinate permutation sending `A₁` onto `A₂` and `B₁` onto `B₂` preserves `relMinWeight`
(witnessing `IsPermutationEquivalent A₁ A₂` and `IsPermutationEquivalent B₁ B₂`). -/
theorem relMinWeight_eq_of_perm {n m : ℕ} {A₁ B₁ : Submodule (ZMod 2) (Fin n → ZMod 2)}
    {A₂ B₂ : Submodule (ZMod 2) (Fin m → ZMod 2)} (e : Fin n ≃ Fin m)
    (hA : A₁.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm :
      (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) = A₂)
    (hB : B₁.map (LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm :
      (Fin n → ZMod 2) →ₗ[ZMod 2] (Fin m → ZMod 2)) = B₂) :
    relMinWeight (A₁ : Set (Fin n → ZMod 2)) (B₁ : Set (Fin n → ZMod 2)) =
      relMinWeight (A₂ : Set (Fin m → ZMod 2)) (B₂ : Set (Fin m → ZMod 2)) := by
  let φ := LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) e.symm
  have hwt : ∀ x : Fin n → ZMod 2, hammingNorm (φ x) = hammingNorm x :=
    Equiv.hammingNorm_funLeft e.symm
  rw [relMinWeight_def, relMinWeight_def]; congr 1; ext w
  constructor
  · rintro ⟨c, hcA, hcB, rfl⟩
    refine ⟨φ c, ?_, ?_, hwt c⟩
    · rw [SetLike.mem_coe, ← hA]; exact Submodule.mem_map_of_mem hcA
    · rw [SetLike.mem_coe, ← hB, Submodule.mem_map]
      rintro ⟨x, hxB, hxc⟩; exact hcB (φ.injective hxc ▸ hxB)
  · rintro ⟨y, hyA, hyB, rfl⟩
    rw [SetLike.mem_coe, ← hA, Submodule.mem_map] at hyA; obtain ⟨c, hcA, rfl⟩ := hyA
    refine ⟨c, hcA, fun hcB ↦ hyB ?_, (hwt c).symm⟩
    rw [SetLike.mem_coe, ← hB]; exact Submodule.mem_map_of_mem hcB

end RelativeMinWeight

/-! ### 3. Quantum stabilizer codes and Theorem 2.4 -/

section StabilizerCodes

/-- The `+1` common eigenspace of a stabilizer subgroup `G ≤ qubitPauliGroup n`. -/
def stabilizerCodeSpace {n : ℕ} (G : Subgroup (qubitPauliGroup n)) :
    Submodule ℂ ((Fin n → Unit → ZMod 2) → ℂ) where
  carrier := { ψ | ∀ g ∈ G, (g.1 : Matrix _ _ ℂ).mulVec ψ = ψ }
  zero_mem' _ _ := Matrix.mulVec_zero _
  add_mem' h₁ h₂ g hg := by rw [Matrix.mulVec_add, h₁ g hg, h₂ g hg]
  smul_mem' c _ h g hg := by rw [Matrix.mulVec_smul, h g hg]

/-- Membership in `stabilizerCodeSpace G`. -/
@[simp]
theorem mem_stabilizerCodeSpace_iff {n : ℕ} {G : Subgroup (qubitPauliGroup n)}
    {ψ : (Fin n → Unit → ZMod 2) → ℂ} :
    ψ ∈ stabilizerCodeSpace G ↔ ∀ g ∈ G, (g.1 : Matrix _ _ ℂ).mulVec ψ = ψ := Iff.rfl

/-- Minimum distance of an `[[n, k, d]]_2` stabilizer code with stabilizer `G`: the minimum Pauli
weight in `N(G) \ (center(P_n) ⊔ G)` when `k > 0`, and the minimum nonzero stabilizer weight
in `N(G) \ center(P_n)` when `k = 0`. -/
@[expose] noncomputable def stabilizerMinDist {n : ℕ}
    (G : Subgroup (qubitPauliGroup n)) (k : ℕ) : ℕ :=
  if 0 < k then
    sInf { w | ∃ g ∈ pauliNormalizer G,
      g ∉ Subgroup.center (qubitPauliGroup n) ⊔ G ∧ pauliWeight g = w }
  else
    sInf { w | ∃ g ∈ pauliNormalizer G,
      g ∉ Subgroup.center (qubitPauliGroup n) ∧ pauliWeight g = w }

/-- Definitional expansion of `stabilizerMinDist`. -/
theorem stabilizerMinDist_def {n : ℕ} (G : Subgroup (qubitPauliGroup n)) (k : ℕ) :
    stabilizerMinDist G k =
      if 0 < k then
        sInf { w | ∃ g ∈ pauliNormalizer G,
          g ∉ Subgroup.center (qubitPauliGroup n) ⊔ G ∧ pauliWeight g = w }
      else
        sInf { w | ∃ g ∈ pauliNormalizer G,
          g ∉ Subgroup.center (qubitPauliGroup n) ∧ pauliWeight g = w } := rfl

/-- Predicate stating that `G ≤ qubitPauliGroup n` defines an `[[n, k, d]]_2` binary quantum
stabilizer code. -/
structure IsQuantumStabilizerCode {n : ℕ} (G : Subgroup (qubitPauliGroup n))
    (k d : ℕ) : Prop where
  le_length : k ≤ n
  isCommutative : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ * g₂ = g₂ * g₁
  avoidsNontrivialScalars : ∀ g ∈ G, g ∈ Subgroup.center (qubitPauliGroup n) → g = 1
  card_eq : Nat.card G = 2 ^ (n - k)
  finrank_codeSpace : Module.finrank ℂ (stabilizerCodeSpace G) = 2 ^ k
  minDist_eq : stabilizerMinDist G k = d

/-- A stabilizer code with minimum distance `d` is degenerate when `G` contains a non-identity
element of Pauli weight strictly less than `d` (lines 74 & 269). -/
def IsDegenerateStabilizer {n : ℕ} (G : Subgroup (qubitPauliGroup n)) (d : ℕ) : Prop :=
  ∃ g ∈ G, g ≠ 1 ∧ pauliWeight g < d

/-- Definitional expansion of `IsDegenerateStabilizer`. -/
theorem isDegenerateStabilizer_iff {n : ℕ} (G : Subgroup (qubitPauliGroup n)) (d : ℕ) :
    IsDegenerateStabilizer G d ↔ ∃ g ∈ G, g ≠ 1 ∧ pauliWeight g < d := Iff.rfl

private noncomputable def stabilizerProjector {n : ℕ} (G : Subgroup (qubitPauliGroup n)) :
    Matrix (Fin n → Unit → ZMod 2) (Fin n → Unit → ZMod 2) ℂ :=
  let _ := Fintype.ofFinite G
  ((Nat.card G : ℂ)⁻¹) • ∑ g : G, (g.1.1 : Matrix _ _ ℂ)

private lemma mul_stabilizerProjector {n : ℕ} (G : Subgroup (qubitPauliGroup n)) (h : G) :
    (h.1.1 : Matrix _ _ ℂ) * stabilizerProjector G = stabilizerProjector G := by
  let _ := Fintype.ofFinite G
  dsimp only [stabilizerProjector]; rw [Matrix.mul_smul, Finset.mul_sum]
  congr 1; exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun _ ↦ rfl

private lemma stabilizerProjector_idem {n : ℕ} (G : Subgroup (qubitPauliGroup n)) :
    stabilizerProjector G * stabilizerProjector G = stabilizerProjector G := by
  let _ := Fintype.ofFinite G
  have hcard_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  calc stabilizerProjector G * stabilizerProjector G
      = ((Nat.card G : ℂ)⁻¹) • ∑ h : G, ((h.1.1 : Matrix _ _ ℂ) * stabilizerProjector G) := by
        dsimp only [stabilizerProjector]; rw [Matrix.smul_mul, Finset.sum_mul]
    _ = ((Nat.card G : ℂ)⁻¹ * (Nat.card G : ℂ)) • stabilizerProjector G := by
        simp_rw [mul_stabilizerProjector]
        rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
          ← Nat.cast_smul_eq_nsmul ℂ, smul_smul, mul_comm]
    _ = stabilizerProjector G := by rw [inv_mul_cancel₀ hcard_ne, one_smul]

private lemma range_stabilizerProjector_eq {n : ℕ} (G : Subgroup (qubitPauliGroup n)) :
    LinearMap.range (stabilizerProjector G).mulVecLin = stabilizerCodeSpace G := by
  let _ := Fintype.ofFinite G
  have hcard_ne : (Nat.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  ext ψ; simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, mem_stabilizerCodeSpace_iff]
  constructor
  · rintro ⟨φ, rfl⟩ g hg
    simpa [Matrix.mulVec_mulVec] using
      congrArg (fun M ↦ M.mulVec φ) (mul_stabilizerProjector G ⟨g, hg⟩)
  · intro hψ; refine ⟨ψ, ?_⟩
    dsimp only [stabilizerProjector]; rw [Matrix.smul_mulVec, Matrix.sum_mulVec]
    have hsum : ∑ g : G, (g.1.1 : Matrix _ _ ℂ).mulVec ψ = (Nat.card G : ℂ) • ψ := by
      have : ∀ g : G, (g.1.1 : Matrix _ _ ℂ).mulVec ψ = ψ := fun g ↦ hψ g.1 g.2
      simp_rw [this]; rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
        ← Nat.cast_smul_eq_nsmul ℂ]
    rw [hsum, smul_smul, inv_mul_cancel₀ hcard_ne, one_smul]

private lemma finrank_range_eq_trace_of_idem {α : Type*} [Fintype α]
    (P : Matrix α α ℂ) (hP : P * P = P) :
    (Module.finrank ℂ (LinearMap.range P.mulVecLin) : ℂ) = P.trace := by
  classical
  let T : (α → ℂ) →ₗ[ℂ] (α → ℂ) := P.mulVecLin
  have hT : ∀ x, T (T x) = T x := fun x ↦ by
    change P.mulVec (P.mulVec x) = P.mulVec x; rw [Matrix.mulVec_mulVec, hP]
  have hcompl : IsCompl (LinearMap.range T) (LinearMap.ker T) := by
    rw [isCompl_iff]; refine ⟨?_, ?_⟩
    · rw [disjoint_iff, eq_bot_iff]; rintro x ⟨⟨y, rfl⟩, hx⟩
      change T (T y) = 0 at hx; rwa [hT] at hx
    · rw [codisjoint_iff, eq_top_iff]; intro x _; rw [← add_sub_cancel (T x) x]
      exact Submodule.add_mem_sup ⟨x, rfl⟩ (LinearMap.mem_ker.mpr (by simp [hT]))
  let bU := Module.Free.chooseBasis ℂ (LinearMap.range T)
  let bW := Module.Free.chooseBasis ℂ (LinearMap.ker T)
  let b := (bU.prod bW).map (Submodule.prodEquivOfIsCompl _ _ hcompl)
  have hmatP : LinearMap.toMatrix (Pi.basisFun ℂ α) (Pi.basisFun ℂ α) T = P := by
    ext i j
    simp only [T, LinearMap.toMatrix_apply, Pi.basisFun_apply, Matrix.mulVecLin_apply,
      Matrix.mulVec, dotProduct, Pi.basisFun_repr]
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hxj; simp [Pi.single_eq_of_ne hxj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have htr : P.trace = LinearMap.trace ℂ (α → ℂ) T := by
    rw [LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ α) T, hmatP]
  rw [htr, LinearMap.trace_eq_matrix_trace ℂ b T, Matrix.trace, Fintype.sum_sum_type]
  have hleft : ∀ i, LinearMap.toMatrix b b T (.inl i) (.inl i) = 1 := fun i ↦ by
    rw [LinearMap.toMatrix_apply]
    have hbi : b (.inl i) = (bU i : α → ℂ) := by simp [b]
    have hfix : T (b (.inl i)) = b (.inl i) := by
      rw [hbi]; obtain ⟨y, hy⟩ := (bU i).2; rw [← hy, hT]
    rw [hfix, b.repr_self, Finsupp.single_eq_same]
  have hright : ∀ j, LinearMap.toMatrix b b T (.inr j) (.inr j) = 0 := fun j ↦ by
    rw [LinearMap.toMatrix_apply]
    have hbj : b (.inr j) = (bW j : α → ℂ) := by simp [b]
    have hker : T (b (.inr j)) = 0 := by rw [hbj]; exact LinearMap.mem_ker.mp (bW j).2
    rw [hker, map_zero, Finsupp.zero_apply]
  simp only [Matrix.diag_apply, hleft, hright, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_one, mul_zero, add_zero]
  rw [Module.finrank_eq_card_basis bU]

/-- Theorem 2.4, dimension formula: for a subgroup `G ≤ qubitPauliGroup n`
avoiding nontrivial scalar multiples of the identity with `Nat.card G = 2 ^ (n - k)` (`k ≤ n`),
the `+1` common eigenspace `stabilizerCodeSpace G` has complex dimension `2 ^ k`. -/
theorem finrank_stabilizerCodeSpace_eq {n k : ℕ} (G : Subgroup (qubitPauliGroup n))
    (hk : k ≤ n)
    (hscal : ∀ g ∈ G, g ∈ Subgroup.center (qubitPauliGroup n) → g = 1)
    (hcard : Nat.card G = 2 ^ (n - k)) :
    Module.finrank ℂ (stabilizerCodeSpace G) = 2 ^ k := by
  classical
  let _ := Fintype.ofFinite G
  have h2_ne : (2 : ℂ) ≠ 0 := two_ne_zero
  have htr : (stabilizerProjector G).trace = (2 : ℂ) ^ k := by
    dsimp only [stabilizerProjector]; rw [Matrix.trace_smul, Matrix.trace_sum]
    have hterm : ∀ g : G,
        (g.1.1 : Matrix (Fin n → Unit → ZMod 2) (Fin n → Unit → ZMod 2) ℂ).trace =
          if g = 1 then (2 : ℂ) ^ n else 0 := fun g ↦ by
      by_cases hg1 : g = 1
      · subst hg1; simp
      · simp only [hg1, ↓reduceIte]
        obtain ⟨r, u, v, hgmat⟩ := mem_qubitPauliGroup_iff.mp g.1.2
        rw [hgmat, Matrix.trace_smul, trace_qubitPauliOp]
        have huv : ¬(u = 0 ∧ v = 0) := by
          rintro ⟨rfl, rfl⟩; apply hg1; apply Subtype.ext
          exact hscal g.1 g.2 (mem_center_qubitPauliGroup_iff.mpr ⟨r, by simpa using hgmat⟩)
        simp [huv]
    simp_rw [hterm]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, smul_eq_mul]
    rw [hcard, Nat.cast_pow, Nat.cast_ofNat, mul_comm, ← div_eq_mul_inv,
      div_eq_iff (pow_ne_zero _ h2_ne), ← pow_add, Nat.add_sub_of_le hk]
  have hfin := finrank_range_eq_trace_of_idem (stabilizerProjector G) (stabilizerProjector_idem G)
  rw [range_stabilizerProjector_eq, htr] at hfin
  exact_mod_cast hfin

/-- Theorem 2.4: if `G ≤ qubitPauliGroup n` is commutative, avoids
nontrivial scalar multiples of `1`, and has `Nat.card G = 2 ^ (n - k)` (`k ≤ n`), then `G`
defines an `[[n, k, stabilizerMinDist G k]]_2` binary quantum stabilizer code. -/
theorem isQuantumStabilizerCode_of_card_eq {n k : ℕ} (G : Subgroup (qubitPauliGroup n))
    (hk : k ≤ n)
    (hcomm : ∀ g₁ ∈ G, ∀ g₂ ∈ G, g₁ * g₂ = g₂ * g₁)
    (hscal : ∀ g ∈ G, g ∈ Subgroup.center (qubitPauliGroup n) → g = 1)
    (hcard : Nat.card G = 2 ^ (n - k)) :
    IsQuantumStabilizerCode G k (stabilizerMinDist G k) :=
  { le_length := hk
    isCommutative := hcomm
    avoidsNontrivialScalars := hscal
    card_eq := hcard
    finrank_codeSpace := finrank_stabilizerCodeSpace_eq G hk hscal hcard
    minDist_eq := rfl }

end StabilizerCodes

/-! ### 4. Calderbank–Shor–Steane (CSS) construction and Theorem 2.5 -/

section CSSConstruction

/-- The CSS stabilizer subgroup of `qubitPauliGroup n` associated to nested binary linear codes
`C₂ ≤ C₁`, generated by `{X^u : u ∈ C₂} ∪ {Z^v : v ∈ C₁⊥}` (line 281). -/
@[expose] noncomputable def cssStabilizerGroup {n : ℕ}
    (C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)) : Subgroup (qubitPauliGroup n) :=
  Subgroup.closure
    ({ g : qubitPauliGroup n | ∃ u ∈ C₂, g = qubitPauliUnitary n u 0 } ∪
      { g : qubitPauliGroup n | ∃ v ∈ Submodule.euclideanDual C₁, g = qubitPauliUnitary n 0 v })

/-- Definitional expansion of `cssStabilizerGroup`. -/
theorem cssStabilizerGroup_def {n : ℕ}
    (C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)) :
    cssStabilizerGroup C₁ C₂ =
      Subgroup.closure
        ({ g : qubitPauliGroup n | ∃ u ∈ C₂, g = qubitPauliUnitary n u 0 } ∪
          { g : qubitPauliGroup n | ∃ v ∈ Submodule.euclideanDual C₁,
            g = qubitPauliUnitary n 0 v }) := rfl

private lemma qubitPauliUnitary_mul_of_dotProduct_eq_zero {n : ℕ} {u v u' v' : Fin n → ZMod 2}
    (h : u' ⬝ᵥ v = 0) :
    qubitPauliUnitary n u v * qubitPauliUnitary n u' v' =
      qubitPauliUnitary n (u + u') (v + v') := by
  apply Subtype.ext; apply Subtype.ext
  change qubitPauliOp n u v * qubitPauliOp n u' v' = qubitPauliOp n (u + u') (v + v')
  rw [qubitPauliOp_mul, h, ZMod.val_zero, pow_zero, one_smul]

private lemma qubitPauliUnitary_inv_of_dotProduct_eq_zero {n : ℕ} {u v : Fin n → ZMod 2}
    (h : u ⬝ᵥ v = 0) :
    (qubitPauliUnitary n u v)⁻¹ = qubitPauliUnitary n u v := by
  rw [inv_eq_iff_mul_eq_one, qubitPauliUnitary_mul_of_dotProduct_eq_zero h]
  apply Subtype.ext; apply Subtype.ext
  change qubitPauliOp n (u + u) (v + v) = 1
  rw [show u + u = 0 from funext fun j ↦ CharTwo.add_self_eq_zero (u j),
    show v + v = 0 from funext fun j ↦ CharTwo.add_self_eq_zero (v j), qubitPauliOp_zero_zero]

/-- Explicit element characterization of `cssStabilizerGroup C₁ C₂` when `C₂ ≤ C₁`: its elements
are precisely the phase-free Pauli operators `X^u Z^v` with `u ∈ C₂` and `v ∈ C₁⊥`. -/
theorem mem_cssStabilizerGroup_iff {n : ℕ}
    {C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : C₂ ≤ C₁)
    {g : qubitPauliGroup n} :
    g ∈ cssStabilizerGroup C₁ C₂ ↔
      ∃ u ∈ C₂, ∃ v ∈ Submodule.euclideanDual C₁, g = qubitPauliUnitary n u v := by
  have horth : ∀ {u' v'}, u' ∈ C₂ → v' ∈ Submodule.euclideanDual C₁ → u' ⬝ᵥ v' = 0 :=
    fun {u' v'} hu' hv' ↦ (Submodule.mem_euclideanDual.mp hv') u' (hC hu')
  let H : Subgroup (qubitPauliGroup n) :=
    { carrier := { x | ∃ u ∈ C₂, ∃ v ∈ Submodule.euclideanDual C₁, x = qubitPauliUnitary n u v }
      one_mem' := ⟨0, C₂.zero_mem, 0, (Submodule.euclideanDual C₁).zero_mem,
        (qubitPauliUnitary_eq_one_iff.mpr ⟨rfl, rfl⟩).symm⟩
      mul_mem' := by
        rintro _ _ ⟨u₁, hu₁, v₁, hv₁, rfl⟩ ⟨u₂, hu₂, v₂, hv₂, rfl⟩
        exact ⟨u₁ + u₂, C₂.add_mem hu₁ hu₂, v₁ + v₂, (Submodule.euclideanDual C₁).add_mem hv₁ hv₂,
          qubitPauliUnitary_mul_of_dotProduct_eq_zero (horth hu₂ hv₁)⟩
      inv_mem' := by
        rintro _ ⟨u, hu, v, hv, rfl⟩
        exact ⟨u, hu, v, hv, qubitPauliUnitary_inv_of_dotProduct_eq_zero (horth hu hv)⟩ }
  have hle : cssStabilizerGroup C₁ C₂ ≤ H := by
    rw [cssStabilizerGroup_def, Subgroup.closure_le]
    rintro x (⟨u, hu, rfl⟩ | ⟨v, hv, rfl⟩)
    · exact ⟨u, hu, 0, (Submodule.euclideanDual C₁).zero_mem, rfl⟩
    · exact ⟨0, C₂.zero_mem, v, hv, rfl⟩
  refine ⟨fun hg ↦ hle hg, ?_⟩
  rintro ⟨u, hu, v, hv, rfl⟩
  have hprod : qubitPauliUnitary n u v = qubitPauliUnitary n u 0 * qubitPauliUnitary n 0 v := by
    rw [qubitPauliUnitary_mul_of_dotProduct_eq_zero (by simp), add_zero, zero_add]
  rw [hprod]
  exact mul_mem (Subgroup.subset_closure (Set.mem_union_left _ ⟨u, hu, rfl⟩))
    (Subgroup.subset_closure (Set.mem_union_right _ ⟨v, hv, rfl⟩))

/-- `cssStabilizerGroup C₁ C₂` is commutative whenever `C₂ ≤ C₁`. -/
theorem cssStabilizerGroup_isCommutative {n : ℕ}
    {C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : C₂ ≤ C₁) :
    ∀ g₁ ∈ cssStabilizerGroup C₁ C₂, ∀ g₂ ∈ cssStabilizerGroup C₁ C₂, g₁ * g₂ = g₂ * g₁ := by
  intro g₁ hg₁ g₂ hg₂
  obtain ⟨u₁, hu₁, v₁, hv₁, rfl⟩ := (mem_cssStabilizerGroup_iff hC).mp hg₁
  obtain ⟨u₂, hu₂, v₂, hv₂, rfl⟩ := (mem_cssStabilizerGroup_iff hC).mp hg₂
  have h12 : u₂ ⬝ᵥ v₁ = 0 := (Submodule.mem_euclideanDual.mp hv₁) u₂ (hC hu₂)
  have h21 : u₁ ⬝ᵥ v₂ = 0 := (Submodule.mem_euclideanDual.mp hv₂) u₁ (hC hu₁)
  rw [qubitPauliUnitary_mul_of_dotProduct_eq_zero h12,
    qubitPauliUnitary_mul_of_dotProduct_eq_zero h21, add_comm u₁ u₂, add_comm v₁ v₂]

/-- `cssStabilizerGroup C₁ C₂` contains no nontrivial scalar multiple of the identity. -/
theorem cssStabilizerGroup_avoidsNontrivialScalars {n : ℕ}
    {C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : C₂ ≤ C₁) :
    ∀ g ∈ cssStabilizerGroup C₁ C₂, g ∈ Subgroup.center (qubitPauliGroup n) → g = 1 := by
  intro g hg hcent
  obtain ⟨u, _, v, _, rfl⟩ := (mem_cssStabilizerGroup_iff hC).mp hg
  obtain ⟨r, hr⟩ := mem_center_qubitPauliGroup_iff.mp hcent
  rw [coe_qubitPauliUnitary] at hr
  have hr' : (Matrix.quditHalfPhase 2 ^ (0 : ZMod 4).val) • qubitPauliOp n u v =
      (Matrix.quditHalfPhase 2 ^ r.val) • qubitPauliOp n 0 0 := by simpa using hr
  obtain ⟨_, rfl, rfl⟩ := qubitPauli_phase_decomp_unique hr'
  exact qubitPauliUnitary_eq_one_iff.mpr ⟨rfl, rfl⟩

/-- Exact cardinality `Nat.card (cssStabilizerGroup C₁ C₂) = 2 ^ (n - (k₁ - k₂))`. -/
theorem natCard_cssStabilizerGroup {n : ℕ}
    {C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : C₂ ≤ C₁) :
    Nat.card (cssStabilizerGroup C₁ C₂) =
      2 ^ (n - (Module.finrank (ZMod 2) C₁ - Module.finrank (ZMod 2) C₂)) := by
  let f : C₂ × Submodule.euclideanDual C₁ → cssStabilizerGroup C₁ C₂ :=
    fun p ↦ ⟨qubitPauliUnitary n p.1.1 p.2.1,
      (mem_cssStabilizerGroup_iff hC).mpr ⟨p.1.1, p.1.2, p.2.1, p.2.2, rfl⟩⟩
  have hbij : Function.Bijective f := by
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨u₁, hu₁⟩, ⟨v₁, hv₁⟩⟩ ⟨⟨u₂, hu₂⟩, ⟨v₂, hv₂⟩⟩ heq
      obtain ⟨rfl, rfl⟩ := qubitPauliUnitary_eq_iff.mp (Subtype.ext_iff.mp heq); rfl
    · rintro ⟨g, hg⟩
      obtain ⟨u, hu, v, hv, rfl⟩ := (mem_cssStabilizerGroup_iff hC).mp hg
      exact ⟨(⟨u, hu⟩, ⟨v, hv⟩), rfl⟩
  have hc2 : Nat.card C₂ = 2 ^ Module.finrank (ZMod 2) C₂ := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  have hc1 : Nat.card (Submodule.euclideanDual C₁) =
      2 ^ Module.finrank (ZMod 2) (Submodule.euclideanDual C₁) := by
    rw [Module.natCard_eq_pow_finrank (K := ZMod 2), Nat.card_zmod]
  rw [← Nat.card_congr (Equiv.ofBijective f hbij), Nat.card_prod, hc2, hc1, ← pow_add]
  congr 1
  have hsum := Submodule.finrank_add_finrank_euclideanDual C₁
  have hle := Submodule.finrank_mono hC
  rw [Fintype.card_fin] at hsum; omega

private lemma commute_with_pauli_iff {n : ℕ} {x : qubitPauliGroup n} {r : ZMod 4}
    {a b : Fin n → ZMod 2}
    (hx : (x.1 : Matrix (Fin n → Unit → ZMod 2) (Fin n → Unit → ZMod 2) ℂ) =
      (Matrix.quditHalfPhase 2 ^ r.val) • qubitPauliOp n a b) (u v : Fin n → ZMod 2) :
    qubitPauliUnitary n u v * x = x * qubitPauliUnitary n u v ↔ u ⬝ᵥ b + v ⬝ᵥ a = 0 := by
  constructor
  · intro hcomm
    have hmat := congrArg (fun z : qubitPauliGroup n ↦
      (z.1 : Matrix (Fin n → Unit → ZMod 2) (Fin n → Unit → ZMod 2) ℂ)) hcomm
    change qubitPauliOp n u v * (x.1 : Matrix _ _ ℂ) =
      (x.1 : Matrix _ _ ℂ) * qubitPauliOp n u v at hmat
    rw [hx, mul_smul_comm, smul_mul_assoc] at hmat
    exact (qubitPauliOp_mul_comm n u v a b).mp
      ((smul_right_inj (quditHalfPhase_two_pow_ne_zero r)).mp hmat)
  · intro horth
    apply Subtype.ext; apply Subtype.ext
    change qubitPauliOp n u v * (x.1 : Matrix _ _ ℂ) = (x.1 : Matrix _ _ ℂ) * qubitPauliOp n u v
    rw [hx, mul_smul_comm, smul_mul_assoc]; congr 1
    exact (qubitPauliOp_mul_comm n u v a b).mpr horth

/-- Explicit characterization of the Pauli normalizer `N(cssStabilizerGroup C₁ C₂)`. -/
theorem mem_pauliNormalizer_cssStabilizerGroup_iff {n : ℕ}
    {C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : C₂ ≤ C₁)
    {x : qubitPauliGroup n} :
    x ∈ pauliNormalizer (cssStabilizerGroup C₁ C₂) ↔
      ∃ (r : ZMod 4) (a : Fin n → ZMod 2) (b : Fin n → ZMod 2),
        a ∈ C₁ ∧ b ∈ Submodule.euclideanDual C₂ ∧
        (x.1 : Matrix (Fin n → Unit → ZMod 2) (Fin n → Unit → ZMod 2) ℂ) =
          (Matrix.quditHalfPhase 2 ^ r.val) • qubitPauliOp n a b := by
  obtain ⟨r, a, b, hx⟩ := mem_qubitPauliGroup_iff.mp x.2
  rw [mem_pauliNormalizer_iff]
  refine ⟨fun hnorm ↦ ⟨r, a, b, ?_, ?_, hx⟩, ?_⟩
  · rw [← Submodule.euclideanDual_euclideanDual C₁, Submodule.mem_euclideanDual']
    intro v hv
    have hg : qubitPauliUnitary n 0 v ∈ cssStabilizerGroup C₁ C₂ :=
      (mem_cssStabilizerGroup_iff hC).mpr ⟨0, C₂.zero_mem, v, hv, rfl⟩
    have hva : v ⬝ᵥ a = 0 := by simpa using (commute_with_pauli_iff hx 0 v).mp (hnorm _ hg)
    rwa [dotProduct_comm] at hva
  · rw [Submodule.mem_euclideanDual]; intro u hu
    have hg : qubitPauliUnitary n u 0 ∈ cssStabilizerGroup C₁ C₂ :=
      (mem_cssStabilizerGroup_iff hC).mpr ⟨u, hu, 0, (Submodule.euclideanDual C₁).zero_mem, rfl⟩
    simpa using (commute_with_pauli_iff hx u 0).mp (hnorm _ hg)
  · rintro ⟨r', a', b', ha', hb', hx'⟩ g hg
    obtain ⟨u, hu, v, hv, rfl⟩ := (mem_cssStabilizerGroup_iff hC).mp hg
    refine (commute_with_pauli_iff hx' u v).mpr ?_
    rw [(Submodule.mem_euclideanDual.mp hb') u hu,
      (Submodule.mem_euclideanDual'.mp hv) a' ha', add_zero]

private lemma mem_sup_center_iff {G : Type*} [Group G] (K : Subgroup G) (x : G) :
    x ∈ Subgroup.center G ⊔ K ↔ ∃ c ∈ Subgroup.center G, ∃ g ∈ K, c * g = x := by
  let H : Subgroup G :=
    { carrier := { y | ∃ c ∈ Subgroup.center G, ∃ g ∈ K, c * g = y }
      one_mem' := ⟨1, one_mem _, 1, one_mem _, mul_one 1⟩
      mul_mem' := by
        rintro _ _ ⟨c₁, hc₁, g₁, hg₁, rfl⟩ ⟨c₂, hc₂, g₂, hg₂, rfl⟩
        refine ⟨c₁ * c₂, mul_mem hc₁ hc₂, g₁ * g₂, mul_mem hg₁ hg₂, ?_⟩
        rw [mul_assoc, ← mul_assoc c₂, ← Subgroup.mem_center_iff.mp hc₂ g₁, mul_assoc, mul_assoc]
      inv_mem' := by
        rintro _ ⟨c, hc, g, hg, rfl⟩
        refine ⟨c⁻¹, inv_mem hc, g⁻¹, inv_mem hg, ?_⟩
        rw [_root_.mul_inv_rev, Subgroup.mem_center_iff.mp (inv_mem hc) g⁻¹] }
  have hle : Subgroup.center G ⊔ K ≤ H :=
    sup_le (fun c hc ↦ ⟨c, hc, 1, one_mem _, mul_one c⟩)
      (fun g hg ↦ ⟨1, one_mem _, g, hg, one_mul g⟩)
  refine ⟨fun hx ↦ hle hx, ?_⟩
  rintro ⟨c, hc, g, hg, rfl⟩
  exact mul_mem (Subgroup.mem_sup_left hc) (Subgroup.mem_sup_right hg)

private lemma mem_sup_center_cssStabilizerGroup_iff {n : ℕ}
    {C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : C₂ ≤ C₁)
    {x : qubitPauliGroup n} :
    x ∈ Subgroup.center (qubitPauliGroup n) ⊔ cssStabilizerGroup C₁ C₂ ↔
      ∃ (r : ZMod 4) (u : Fin n → ZMod 2) (v : Fin n → ZMod 2),
        u ∈ C₂ ∧ v ∈ Submodule.euclideanDual C₁ ∧
        (x.1 : Matrix (Fin n → Unit → ZMod 2) (Fin n → Unit → ZMod 2) ℂ) =
          (Matrix.quditHalfPhase 2 ^ r.val) • qubitPauliOp n u v := by
  rw [mem_sup_center_iff]
  constructor
  · rintro ⟨c, hc, g, hg, rfl⟩
    obtain ⟨r, hr⟩ := mem_center_qubitPauliGroup_iff.mp hc
    obtain ⟨u, hu, v, hv, rfl⟩ := (mem_cssStabilizerGroup_iff hC).mp hg
    refine ⟨r, u, v, hu, hv, ?_⟩
    change (c.1 : Matrix _ _ ℂ) * qubitPauliOp n u v = _; rw [hr, smul_mul_assoc, one_mul]
  · rintro ⟨r, u, v, hu, hv, hx⟩
    refine ⟨qubitPhaseUnitary n r, mem_center_qubitPauliGroup_iff.mpr ⟨r, rfl⟩,
      qubitPauliUnitary n u v, (mem_cssStabilizerGroup_iff hC).mpr ⟨u, hu, v, hv, rfl⟩, ?_⟩
    apply Subtype.ext; apply Subtype.ext
    change (Matrix.quditHalfPhase 2 ^ r.val) • (1 : Matrix _ _ ℂ) * qubitPauliOp n u v = _
    rw [smul_mul_assoc, one_mul, hx]

private lemma qubitPauliUnitary_not_mem_sup_center_css {n : ℕ}
    {C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : C₂ ≤ C₁)
    {a b : Fin n → ZMod 2} (hab : ¬(a ∈ C₂ ∧ b ∈ Submodule.euclideanDual C₁)) :
    qubitPauliUnitary n a b ∉ Subgroup.center (qubitPauliGroup n) ⊔ cssStabilizerGroup C₁ C₂ := by
  intro hsup
  obtain ⟨r, u, v, hu, hv, hmat⟩ := (mem_sup_center_cssStabilizerGroup_iff hC).mp hsup
  rw [coe_qubitPauliUnitary] at hmat
  have hmat' : (Matrix.quditHalfPhase 2 ^ (0 : ZMod 4).val) • qubitPauliOp n a b =
      (Matrix.quditHalfPhase 2 ^ r.val) • qubitPauliOp n u v := by simpa using hmat
  obtain ⟨_, rfl, rfl⟩ := qubitPauli_phase_decomp_unique hmat'
  exact hab ⟨hu, hv⟩

/-- CSS minimum distance formula (Theorem 2.5, Equation (3)):
for `C₂ < C₁`, the minimum distance of `cssStabilizerGroup C₁ C₂` equals
`min (relMinWeight C₁ C₂) (relMinWeight C₂⊥ C₁⊥)`. -/
theorem cssStabilizerMinDist_eq {n : ℕ}
    {C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : C₂ < C₁) :
    stabilizerMinDist (cssStabilizerGroup C₁ C₂)
        (Module.finrank (ZMod 2) C₁ - Module.finrank (ZMod 2) C₂) =
      min (relMinWeight (C₁ : Set (Fin n → ZMod 2)) (C₂ : Set (Fin n → ZMod 2)))
        (relMinWeight (Submodule.euclideanDual C₂ : Set (Fin n → ZMod 2))
          (Submodule.euclideanDual C₁ : Set (Fin n → ZMod 2))) := by
  have hpos : 0 < Module.finrank (ZMod 2) C₁ - Module.finrank (ZMod 2) C₂ :=
    Nat.sub_pos_of_lt (Submodule.finrank_lt_finrank_of_lt hC)
  rw [stabilizerMinDist_def, ite_eq_left_iff.mpr fun h ↦ (h hpos).elim]
  let S := { w | ∃ g ∈ pauliNormalizer (cssStabilizerGroup C₁ C₂),
    g ∉ Subgroup.center (qubitPauliGroup n) ⊔ cssStabilizerGroup C₁ C₂ ∧ pauliWeight g = w }
  obtain ⟨a₀, ha₀₁, ha₀₂, hwta⟩ :=
    exists_hammingNorm_eq_relMinWeight (fun h ↦ not_le_of_gt hC h)
  have ha₀_mem : hammingNorm a₀ ∈ S :=
    ⟨qubitPauliUnitary n a₀ 0,
      (mem_pauliNormalizer_cssStabilizerGroup_iff hC.le).mpr
        ⟨0, a₀, 0, ha₀₁, (Submodule.euclideanDual C₂).zero_mem, by simp⟩,
      qubitPauliUnitary_not_mem_sup_center_css hC.le (fun h ↦ ha₀₂ h.1),
      pauliWeight_qubitPauliUnitary_zero_right n a₀⟩
  apply le_antisymm
  · refine le_min (hwta ▸ Nat.sInf_le ha₀_mem) ?_
    have hdual_lt : Submodule.euclideanDual C₁ < Submodule.euclideanDual C₂ :=
      lt_of_le_of_ne (Submodule.euclideanDual_antitone hC.le) fun heq ↦
        hC.ne (Submodule.euclideanDual_injective heq.symm)
    obtain ⟨b₀, hb₀₂, hb₀₁, hwtb⟩ :=
      exists_hammingNorm_eq_relMinWeight (fun h ↦ not_le_of_gt hdual_lt h)
    rw [← hwtb]
    exact Nat.sInf_le ⟨qubitPauliUnitary n 0 b₀,
      (mem_pauliNormalizer_cssStabilizerGroup_iff hC.le).mpr
        ⟨0, 0, b₀, C₁.zero_mem, hb₀₂, by simp⟩,
      qubitPauliUnitary_not_mem_sup_center_css hC.le (fun h ↦ hb₀₁ h.2),
      pauliWeight_qubitPauliUnitary_zero_left n b₀⟩
  · refine le_csInf ⟨hammingNorm a₀, ha₀_mem⟩ ?_
    rintro w ⟨g, hg_norm, hg_not_sup, rfl⟩
    obtain ⟨r, a, b, ha, hb, hgmat⟩ :=
      (mem_pauliNormalizer_cssStabilizerGroup_iff hC.le).mp hg_norm
    have hnot_both : ¬(a ∈ C₂ ∧ b ∈ Submodule.euclideanDual C₁) := fun ⟨ha₂, hb₁⟩ ↦
      hg_not_sup ((mem_sup_center_cssStabilizerGroup_iff hC.le).mpr ⟨r, a, b, ha₂, hb₁, hgmat⟩)
    rw [pauliWeight_eq_card_of_eq g r a b hgmat]
    by_cases ha₂ : a ∈ C₂
    · have hb₁ : b ∉ Submodule.euclideanDual C₁ := fun hb₁ ↦ hnot_both ⟨ha₂, hb₁⟩
      refine le_trans (min_le_right _ _) ((relMinWeight_le hb hb₁).trans ?_)
      rw [hammingNorm]
      exact Finset.card_le_card fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact Or.inr hj
    · refine le_trans (min_le_left _ _) ((relMinWeight_le ha ha₂).trans ?_)
      rw [hammingNorm]
      exact Finset.card_le_card fun j hj ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢; exact Or.inl hj

/-- Theorem 2.5: for nested binary linear codes `C₂ < C₁` of length `n` with
dimensions `k₂ = Module.finrank (ZMod 2) C₂` and `k₁ = Module.finrank (ZMod 2) C₁`, the CSS
stabilizer group `cssStabilizerGroup C₁ C₂` defines an `[[n, k₁ - k₂, d]]_2` binary quantum
stabilizer code with `d = min (relMinWeight C₁ C₂) (relMinWeight C₂⊥ C₁⊥)`. -/
theorem css_isQuantumStabilizerCode {n : ℕ}
    {C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : C₂ < C₁) :
    IsQuantumStabilizerCode (cssStabilizerGroup C₁ C₂)
      (Module.finrank (ZMod 2) C₁ - Module.finrank (ZMod 2) C₂)
      (min (relMinWeight (C₁ : Set (Fin n → ZMod 2)) (C₂ : Set (Fin n → ZMod 2)))
        (relMinWeight (Submodule.euclideanDual C₂ : Set (Fin n → ZMod 2))
          (Submodule.euclideanDual C₁ : Set (Fin n → ZMod 2)))) :=
  have h1 : Module.finrank (ZMod 2) C₁ ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C₁
  { le_length := by omega
    isCommutative := cssStabilizerGroup_isCommutative hC.le
    avoidsNontrivialScalars := cssStabilizerGroup_avoidsNontrivialScalars hC.le
    card_eq := natCard_cssStabilizerGroup hC.le
    finrank_codeSpace := finrank_stabilizerCodeSpace_eq (cssStabilizerGroup C₁ C₂) (by omega)
      (cssStabilizerGroup_avoidsNontrivialScalars hC.le) (natCard_cssStabilizerGroup hC.le)
    minDist_eq := cssStabilizerMinDist_eq hC }

private lemma exists_nonzero_mem_hammingNorm_lt {n d : ℕ}
    {C : Submodule (ZMod 2) (Fin n → ZMod 2)} (hC : C ≠ ⊥)
    (hlt : Set.hammingMinDist (C : Set (Fin n → ZMod 2)) < d) :
    ∃ x ∈ C, x ≠ 0 ∧ hammingNorm x < d := by
  have hne : C.toAddSubgroup ≠ ⊥ := fun hbot ↦
    hC (Submodule.ext fun x ↦ AddSubgroup.ext_iff.mp hbot x)
  obtain ⟨x, hx, hx0, hwt⟩ :=
    Set.exists_hammingNorm_eq_hammingMinDist (E := C.toAddSubgroup) hne
  have hwt' : hammingNorm x = Set.hammingMinDist (C : Set (Fin n → ZMod 2)) := hwt
  exact ⟨x, hx, hx0, hwt' ▸ hlt⟩

/-- CSS degeneracy criterion (line 282): if `min (Set.hammingMinDist C₁) (Set.hammingMinDist C₂⊥)`
is strictly smaller than `d = min (relMinWeight C₁ C₂) (relMinWeight C₂⊥ C₁⊥)`, then the CSS
stabilizer code is degenerate. -/
theorem isDegenerateStabilizer_css {n : ℕ}
    {C₁ C₂ : TauCeti.LinearCode (ZMod 2) (Fin n)} (hC : C₂ ≤ C₁)
    (hdeg : min (Set.hammingMinDist (C₁ : Set (Fin n → ZMod 2)))
        (Set.hammingMinDist (Submodule.euclideanDual C₂ : Set (Fin n → ZMod 2))) <
      min (relMinWeight (C₁ : Set (Fin n → ZMod 2)) (C₂ : Set (Fin n → ZMod 2)))
        (relMinWeight (Submodule.euclideanDual C₂ : Set (Fin n → ZMod 2))
          (Submodule.euclideanDual C₁ : Set (Fin n → ZMod 2)))) :
    IsDegenerateStabilizer (cssStabilizerGroup C₁ C₂)
      (min (relMinWeight (C₁ : Set (Fin n → ZMod 2)) (C₂ : Set (Fin n → ZMod 2)))
        (relMinWeight (Submodule.euclideanDual C₂ : Set (Fin n → ZMod 2))
          (Submodule.euclideanDual C₁ : Set (Fin n → ZMod 2)))) := by
  let d := min (relMinWeight (C₁ : Set (Fin n → ZMod 2)) (C₂ : Set (Fin n → ZMod 2)))
    (relMinWeight (Submodule.euclideanDual C₂ : Set (Fin n → ZMod 2))
      (Submodule.euclideanDual C₁ : Set (Fin n → ZMod 2)))
  have hd_pos : 0 < d := Nat.lt_of_le_of_lt (Nat.zero_le _) hdeg
  obtain hlt1 | hlt2 := min_lt_iff.mp hdeg
  · have hC₁_ne : C₁ ≠ ⊥ := by
      rintro rfl; have hC₂_bot : C₂ = ⊥ := le_bot_iff.mp hC
      simp [d, hC₂_bot, relMinWeight_eq_zero_of_subset] at hd_pos
    obtain ⟨u, hu₁, hu0, hwt⟩ := exists_nonzero_mem_hammingNorm_lt hC₁_ne hlt1
    have hu₂ : u ∈ C₂ := by
      by_contra hu₂
      have : d ≤ hammingNorm u := le_trans (min_le_left _ _) (relMinWeight_le hu₁ hu₂)
      omega
    exact ⟨qubitPauliUnitary n u 0,
      (mem_cssStabilizerGroup_iff hC).mpr ⟨u, hu₂, 0, (Submodule.euclideanDual C₁).zero_mem, rfl⟩,
      fun h1 ↦ hu0 (qubitPauliUnitary_eq_one_iff.mp h1).1,
      pauliWeight_qubitPauliUnitary_zero_right n u ▸ hwt⟩
  · have hC₂d_ne : Submodule.euclideanDual C₂ ≠ ⊥ := by
      intro hbot
      have hC₁d_bot : Submodule.euclideanDual C₁ = ⊥ :=
        le_bot_iff.mp ((Submodule.euclideanDual_antitone hC).trans (le_of_eq hbot))
      simp [d, hbot, hC₁d_bot, relMinWeight_eq_zero_of_subset] at hd_pos
    obtain ⟨v, hv₂, hv0, hwt⟩ := exists_nonzero_mem_hammingNorm_lt hC₂d_ne hlt2
    have hv₁ : v ∈ Submodule.euclideanDual C₁ := by
      by_contra hv₁
      have : d ≤ hammingNorm v := le_trans (min_le_right _ _) (relMinWeight_le hv₂ hv₁)
      omega
    exact ⟨qubitPauliUnitary n 0 v,
      (mem_cssStabilizerGroup_iff hC).mpr ⟨0, C₂.zero_mem, v, hv₁, rfl⟩,
      fun h1 ↦ hv0 (qubitPauliUnitary_eq_one_iff.mp h1).2,
      pauliWeight_qubitPauliUnitary_zero_left n v ▸ hwt⟩

end CSSConstruction

end Papers.arxiv_2407_07753
